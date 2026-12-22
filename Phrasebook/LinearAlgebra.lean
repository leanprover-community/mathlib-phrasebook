/-
Copyright (c) 2024-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Thrane Christiansen, Anne Baanen
-/

import VersoManual
import Phrasebook.Meta.Lean
import Mathlib

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean


open Phrasebook

set_option pp.rawOnError true



#doc (Manual) "Linear algebra" =>

This chapter explains how to express common concepts in linear algebra using the definitions in Mathlib.
We assume basic knowledge of both Lean and linear algebra.

# Modules and vector spaces

Vector spaces and modules are [covered in Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/C10_Linear_Algebra.html#vector-spaces-and-linear-maps);
this section assumes you have read the linked section.
As a complement to MiL, this section of the phrasebook discusses:

* more details on modules and semi-modules
* common examples of modules and vector spaces
* semilinear maps

::: leanSection
```lean -show
variable {x y z : ℤ} {v w : Fin 2 → ℤ}
```

Recall from Mathematics in Lean that
Mathlib has one typeclass called {name}`Module` that can be used in combination with other classes
to express semimodules, modules and vector spaces in a uniform way.
The defining characteristic shared between modules and vector spaces is the properties of their scalar multiplication.
Scalar multiplication is written `(· • ·)` (`\bu`) and called `smul` in declaration names,
so for example associativity of multiplication is written {lean}`(x * y) • v = x • (y • v)` (see {name}`mul_smul`).

To say `V` is a vector space over the field `K`, write:

```lean
variable {K V : Type*}
  [Field K] [AddCommGroup V] [Module K V]
```
:::

To say `M` is a module over the ring `R`, write:

::: leanSection
```lean
variable {R M : Type*}
  [Ring R] [AddCommGroup M] [Module R M]
```
:::

To say `M` is a semimodule over the semiring `R`, write:

::: leanSection
```lean
variable {R M : Type*}
  [Semiring R] [AddCommMonoid M] [Module R M]
```

The {lean}`Module R M` parameter specifies the behaviour of scalar multiplication, while {lean}`AddCommMonoid M` (and its descendants) and {lean}`Semiring R` (and its descendants) specify behaviour of operations that stay within {lean}`M` and {lean}`R` respectively, such as `(· + ·)` and `(· * ·)` respectively.

In this document, we'll use "module" to mean "semimodule, module, or vector space" and "ring" to mean "semiring, ring, or field" if the distinction between those does not matter.
:::

::: leanSection
```lean -show
variable {R M : Type*}
```

Lean *cannot* automatically infer that {lean}`M` has negation if {lean}`R` has,
because a priori it cannot guess the correct {lean}`R` given an arbitrary {lean}`M`.
So if we declare variables like:
```lean
variable [Ring R] [AddCommMonoid M] [Module R M]
```
then trying to negate elements of {lean}`M` will fail.

```lean +error (name := negError)
#check fun x : M => -x
```
```leanOutput negError
failed to synthesize instance of type class
  Neg M

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```
The solution is to either declare \[{lean}`AddCommGroup M`\] in your variables,
or to add the instance inline using {lean}`Module.addCommMonoidToAddCommGroup`.

:::

## Examples of modules

```lean -show
variable {i j : Type} {n : ℕ} {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {x : M}
```

The {lean}`n`-dimensional free module over the ring {lean}`R` is written {lean}`Fin n → R`.
Mathlib provides a module structure on the function type {lean}`i → R` for any type `i`.
It is generally a good idea to use {lean}`i → R` instead of {lean}`Fin n → R`,
unless the order of the indexing elements matters.

The _direct sum_ of copies of `R` is written {lean}`i →₀ R`,
and the linear equivalence with {lean}`i → R` in the finite case is called {name}`Finsupp.linearEquivFunOnFinite`.

A ring is a module over itself, with scalar multiplication equal to multiplication.
This module structure is found by typeclass inference. Use {name}`smul_eq_mul` to state this equality.

Finally, an additive monoid {lean}`M` is a module over the natural numbers,
with the scalar multiplication {lean}`n • x` defined as `x + x + ... + x`, {lean}`n` times.
Analogously, additive groups are modules over the integers.
These module structures are found by typeclass inference.

## Linear maps and semilinear maps

```lean -show
variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] {M₂ : Type*} [AddCommGroup M₂] [Module R M₂]
```

Recall from [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/C10_Linear_Algebra.html#linear-maps) the definition of a linear map in Mathlib:
For two {lean}`R`-modules {lean}`M₁`, {lean}`M₂`,
the type {lean}`M₁ →ₗ[R] M₂` (called {name}`LinearMap` in declaration names)
contains the bundled {lean}`R`-linear maps from {lean}`M₁` to {lean}`M₂`.
These are maps that preserve zero (see {name}`map_zero`), addition (see {name}`map_add`) and scalar multiplication (see {name}`map_smul`).
The type {lean}`M₁ ≃ₗ[R] M₂` (called {name}`LinearEquiv`) contains the bundled {lean}`R`-linear equivalences
between {lean}`M₁` and {lean}`M₂`: these are the invertible linear maps.

```lean -show
variable {S N : Type*} [Ring S] [AddCommGroup N] [Module S N] (σ : R →+* S) (σ' : S →+* R) (f : M →ₛₗ[σ] N)
```
In Mathlib, the types {name}`LinearMap` and {name}`LinearEquiv` actually denote _semi_linear maps and equivalences.
If {lean}`N` is an {lean}`S`-module and {lean}`(σ : R →+* S)` is a ring homomorphism, then
a semilinear map `(f : M →ₛₗ[σ] N)` preserves scalar multiplication only up to {lean}`σ`:

```lean (name := map_smulSL)
#check map_smulₛₗ f
```
```leanOutput map_smulSL
map_smulₛₗ f : ∀ (c : R) (x : M), f (c • x) = σ c • f x
```
The notation {lean}`M₁ →ₗ[R] M₂` stands for {lean}`M₁ →ₛₗ[RingHom.id R] M₂`.
Since {name}`LinearMap` can denote both linear and semilinear map,
it is clearer to always use the `→ₗ` and `→ₛₗ` notation.

```lean -show
variable {T : Type*} [Ring T] (τ : S →+* T)

open ComplexConjugate
```
Composing a {lean}`σ`-semilinear and a {lean}`τ`-semilinear map requires Lean to
figure out the composition of {lean}`σ` with {lean}`τ`.
In order to do so, you need to have declared an instance of {lean}`RingHomCompTriple σ τ _`.
For example, that two conjugate-linear maps compose to form a linear map would be expressed
by an instance of type {lean}`RingHomCompTriple conj conj (RingHom.id ℂ)`.

Semilinear equivalences are the analogous generalization of linear equivalences,
also requiring that the ring homomorphism {lean}`σ` be invertible.
The {name}`RingHomInvPair` class expresses this condition.
If you use a ring homomorphism without further assumptions, you will see an error like:
```lean (name := semiLinearEquiv_error) +error
example (σ : R →+* S)
    (e : M ≃ₛₗ[σ] N) : N ≃ₛₗ[σ] M := e.symm
```
```leanOutput semiLinearEquiv_error
failed to synthesize instance of type class
  RingHomInvPair σ ?m.25

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```

The fix is to add the inverse map {lean}`(σ' : S →+* R)` and two {name}`RingHomInvPair` instances to the context.
The inverse map will be automatically picked up by {name}`LinearEquiv.symm`.
```lean
example (σ : R →+* S) (σ' : S →+* R)
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (e : M ≃ₛₗ[σ] N) : N ≃ₛₗ[σ'] M := e.symm
```

Note that there is no automatic {name}`RingHomInvPair` instance for ring isomorphisms:
```lean +error
example (σ : R ≃+* S) (e : M ≃ₛₗ[σ.toRingHom] N) :
    N ≃ₛₗ[σ.symm.toRingHom] M := e.symm
```
```lean -show
variable (σ : R ≃+* S)
```
Instead, define instances for specific values of {lean}`σ`.
Beware that an instance of the form {lean}`RingHomInvPair σ.toRingHom σ.symm.toRingHom` where `σ` is a variable
will result in `e.symm.symm` getting the type `M ≃ₛₗ[σ.symm.symm] N` instead of the expected `M ≃ₛₗ[σ] N`.

Background reading on semilinear maps in Mathlib is available in the article [Frédéric Dupuis, Robert Y. Lewis, and Heather Macbeth. Formalized functional analysis with semilinear maps. In ITP 2022](https://doi.org/10.4230/LIPIcs.ITP.2022.10).

## Linear independence, spans and bases

This section is a summary of [Mathematics in Lean, section 10.4.2](https://leanprover-community.github.io/mathematics_in_lean/C10_Linear_Algebra.html#bases).

```lean -show
open Module

variable (ι : Type*) (f : ι → M) (s : Set M) (B : Module.Basis ι R M)
```

The proposition that a family of vectors {lean}`(f : ι → M)` is linear independent over {lean}`R`
is written {lean}`LinearIndependent R f`. To express that a set {lean}`(s : Set M)` is linear
independent, we view it as a family indexed by itself, written as
{lean}`LinearIndependent R ((↑) : s → M)`.

The span of a set {lean}`s` of vectors is written as {lean}`Submodule.span R s`.
For a family {lean}`f` of vectors, we write the span as {lean}`Submodule.span R (Set.range f)`.

The type {lean}`Module.Basis ι R M` of {lean}`R`-bases of {lean}`M` indexed by {lean}`ι`
is defined under the hood as the type of isomorphisms between {lean}`M` and the direct sum
of {lean}`ι` copies of {lean}`R`, that is: {lean}`ι →₀ R`.
Given a basis {lean}`B`, this isomorphism is called {lean}`(B.repr : M ≃ₗ[R] (ι →₀ R))`.
To construct a basis given a family of vectors that is linear independent and spans the whole space,
use {name}`Module.Basis.mk`.

## Dimension

This section is a summary of [Mathematics in Lean, section 10.4.3](https://leanprover-community.github.io/mathematics_in_lean/C10_Linear_Algebra.html#dimension).

The concept of dimension of a vector space is generalized in Mathlib to the rank of a module.
The rank of {lean}`M` over {lean}`R`, given as a cardinal, is written {lean}`Module.rank R M`.
This is the supremum of the cardinalities of all linear independent subsets.
The rank of a linear map {name}`LinearMap.rank` is defined as the rank of its image.

To instead get the rank as a natural number, use {lean}`Module.finrank R M`.
By convention, the {name}`finrank` is equal to 0 if the rank is infinite.

# Matrices

:::: leanSection
This section is a summary of [Mathematics in Lean, section 10.4.1](https://leanprover-community.github.io/mathematics_in_lean/C10_Linear_Algebra.html#matrices).

```lean -show
variable (m n α : Type*)
```

Matrices with entries in the type {lean}`α` are represented by {lean}`Matrix m n α`,
where columns are indexed by {lean}`m` and rows indexed by {lean}`n`.
::: leanSection
```lean -show
variable (m n : ℕ)
```
If you want to specify the dimensions of a matrix as natural numbers {lean}`(m : ℕ)` {lean}`(n : ℕ)`, you can use {lean}`Fin m` and {lean}`Fin n` as index types.
:::

:::leanSection
A matrix is constructed by giving the map from indices to entries: {lean}`Matrix.of (fun (i : m) (j : n) ↦ (_ : α))`.
Under the hood, {lean}`Matrix m n α` and {lean}`m → n → α` are definitionally equal types,
but you should not rely on this equality since the types have different instances.
```lean -show
variable (a b c d : α) (M N : Matrix m n α) (i : m) (j : n) [Add α]
```
For matrices indexed by numbers, you can also use specialized notation: {lean}`(!![a, b, c; b, c,
  d] : Matrix (Fin 2) (Fin 3) α)`.
To get an entry of the matrix {lean}`(M : Matrix m n α)` at row {lean}`(i : m)` and column {lean}`(j
  : n)`,
you can apply {lean}`M` to the indices: {lean}`(M i j : α)`.
Note that this will insert a {name}`DFunLike.coe` to avoid defeq abuse.
Lemmas about the entries of a matrix typically end in `_apply`, for example {lean}`(Matrix.add_apply
  M N i j : (M + N) i j = M i j + N i j)`.

Matrix multiplication and transpose have notation that is made available by the command `open scoped Matrix`.
Multiplication of matrices is denoted using `(· * ·)` as usual. The infix operator `(· ⬝ᵥ ·)` stands
for {name}`dotProduct`,
and a postfix operator `(·ᵀ)` stands for {name}`Matrix.transpose`.
:::

:::leanSection

```lean -show
variable (m n : Type*) [Fintype m] [Fintype n] (M : Matrix m n R) (v : m → R) (w : n → R)

open Matrix
```

When working with matrices, a _vector_ means a function {lean}`m → α` for an arbitrary (usually
finite) type {lean}`m`.
These have a module (or vector space) structure consisting of pointwise addition and multiplication.
The distinction between row and column vectors is only made by the choice of function.
For example, {lean}`Matrix.mulVec M w` (denoted {lean}`M *ᵥ w`) multiplies a matrix with a column
vector {lean}`(w : n → R)` and {lean}`Matrix.vecMul v M` (denoted {lean}`v ᵥ* M`) multiplies a row
vector {lean}`(v : m → R)` with a matrix.
If you use {name}`mulVec` and {name}`vecMul` a lot, you might want to consider using a linear map instead (see
above).
:::

The matrix associated with a permutation is written using {name}`Equiv.Perm.permMatrix`.

The determinant of a matrix is {name}`Matrix.det`.

```lean -show
variable (m R : Type*) [CommRing R] [Fintype m] [DecidableEq m] (M : Matrix m m R)
```
The adjugate and inverse for square matrices are written {name}`Matrix.adjugate` and {lean}`M⁻¹`.
These require the index type {lean}`m` to have {name}`Fintype` and {name}`DecidableEq` instances.

The type {lean}`Matrix.SpecialLinearGroup m R` is the group of `m` by `m` matrices with determinant `1`.
::::

## Matrices and linear maps

::: leanSection
```lean -show
variable (m n R : Type*) [CommRing R]
```

The equivalence between matrices and linear maps is formalized in {name}`Matrix.toLin`.
{name}`Matrix.toLin'` shows that {name}`Matrix.mulVec` is a linear equivalence between {lean}`Matrix
m n R` and {lean}`(n → R) →ₗ[R] (m → R)`.
In addition, {name}`LinearMap.toMatrix` takes a basis `ι` for `M₁` and `κ` for `M₂`
and gives the equivalence between `R`-linear maps between `M₁` and `M₂` and `Matrix ι κ R`.
If you have an explicit basis for your maps, this equivalence allows you to do calculations such as getting the determinant.

The difference between matrices and linear maps is that matrices are in their essence an array of entries
(which incidentally allows actions such as {name}`Matrix.mulVec`),
while linear maps are in their essence an action on vectors
(which incidentally can be represented by a matrix if we have a finite basis).
If you want to do computations, a matrix is a better choice.
If you want to do proofs without computations, a linear map is a better choice.
:::

## Miscellaneous constructions

```lean -show
variable (n M R : Type*) [CommRing R] [AddCommGroup M] [Module R M] (I : R →+* R)
```
The type {lean}`LinearMap.GeneralLinearGroup R M` is the group of invertible {lean}`R`-linear maps
from {lean}`M` to itself.
{lean}`LinearMap.GeneralLinearGroup.generalLinearEquiv R M` is the equivalence between
{name}`LinearMap.GeneralLinearGroup` and {lean}`M ≃ₗ[R] M`.
{name}`Matrix.SpecialLinearGroup.toGL` is the embedding from the special linear group (of matrices) to the general linear group (of linear maps).

The dual space, consisting of linear maps {lean}`M →ₗ[R] R`, is defined as {name}`Module.Dual`.

# Bilinear, Sesquilinear and Quadratic Forms

For an {lean}`R`-module {lean}`M`, the type {lean}`LinearMap.BilinForm R M` is the type of maps
{lean}`M → M → R` that are linear in both arguments.
This is an abbreviation for {lean}`LinearMap.BilinMap R M M`.
A matrix `M` corresponds to a bilinear form that maps vectors `v` and `w` to `row v ⬝ M ⬝ col w`.
The equivalence between {lean}`LinearMap.BilinForm R (n → R)` and {lean}`Matrix n n R` is called
{name}`LinearMap.BilinForm.toMatrix`.

:::leanSection
```lean -show
variable (f : M →ₗ[R] M →ₛₗ[I] R)
```
For an {lean}`R`-module {lean}`M` and {lean}`(I : R →+* R)`, the type {lean}`M →ₗ[R] M →ₛₗ[I] R` is the type of maps `M → M → R` that are linear in the first argument
and that in the second argument are {lean}`I`-semilinear.
Semilinearity of {lean}`f` with respect to a ring homomorphism {lean}`I` means the following
equation holds: {lean}`∀ a x y, f x (a • y) = I a * f x y`.
:::

:::leanSection
```lean -show
open LinearMap QuadraticMap
variable (f : QuadraticForm R M) (g : LinearMap.BilinForm R M) [Invertible (2 : R)]
```
For an {lean}`R`-module {lean}`M`, the type {lean}`QuadraticForm R M` is the type of maps
{lean}`(f : M → R)` such that {lean}`∀ (a : R) (x : M), f (a • x) = a * a * f x` and
{lean}`fun x y ↦ f (x + y) - f x - f y` (called {lean}`polar f`) is a bilinear map. Like
{name}`LinearMap.BilinForm`, {lean}`QuadraticForm R M` is an abbreviation for
{lean}`QuadraticMap R M R`.

Up to a factor `2`, the theory of quadratic and bilinear forms is equivalent.
{lean}`LinearMap.BilinMap.toQuadraticMap g` is the quadratic form given by {lean}`fun x ↦ g x x`.
{lean}`QuadraticMap.associatedHom R f` is the bilinear form given by
{lean}`fun x y ↦ ⅟2 * (f (x + y) - f x - f y)` (if there is a multiplicative inverse of `2`,
expressed as an instance of {lean}`Invertible (2 : R)`).
{name}`QuadraticForm.toMatrix'` and {name}`Matrix.toQuadraticForm'` are the conversions between
quadratic forms and matrices.
:::
