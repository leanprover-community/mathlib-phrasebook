/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

import VersoManual
import Phrasebook.Meta.Lean
import Mathlib

open Verso.Genre Manual

open Verso.Genre.Manual.InlineLean

open Phrasebook

set_option pp.rawOnError true

#doc (Manual) "Probability" =>

We describe Mathlib's basic tools for probability theory in the sections below.
Common probability distributions can be found in the folder
[`Mathlib/Probability/Distributions`](https://github.com/leanprover-community/mathlib4/tree/d2686569a7d0d5ca44363542c6426a988443c157/Mathlib/Probability/Distributions).
The phrasebook will describe these in more details in the future.

# Probability space

To introduce a measurable space equipped with a probability measure (for an overview of measure
theory, see [the relevant chapter of Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/C13_Integration_and_Measure_Theory.html)), here is what one should do:
```lean
open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
```
Note that the `σ`-algebra {lean}`mΩ` should be introduced as an implicit argument
(with `{}` binders) rather than as a typeclass argument (with `[]` binders).

# Random variables
%%%
tag := "random-variables"
%%%

Consider a measurable space:
```lean
variable {𝓧 : Type*} [MeasurableSpace 𝓧]
```
To define an {lean}`𝓧`-valued random variable over the space {lean}`Ω`, one should write
```lean
variable {X : Ω → 𝓧} (hX : AEMeasurable X P)
```
This means that `X` is a function from `Ω` to `𝓧` that is almost surely equal to a measurable
function.

# Law of a random variable

The law of the random variable {lean}`X` is the pushforward of the underlying probability measure
{lean}`P` by the map {lean}`X`, and can be spelled as {lean}`P.map X`.

Assume now that {lean}`𝓧` is endowed with a measure `μ`.
```lean
variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}
  {μ : Measure 𝓧} {X : Ω → 𝓧}
```
To state that the law of {lean}`X` is given by {lean}`μ`, write
{lean}`HasLaw X μ P`. This bundles the measurability assumption on {lean}`X`
and the fact that the pushforward measure is equal to {lean}`μ`, as follows:
```lean
example (hX : HasLaw X μ P) :
    AEMeasurable X P := hX.aemeasurable

example (hX : HasLaw X μ P) :
    P.map X = μ := hX.map_eq
```

# Expectation of a random variable
%%%
tag := "expectation"
%%%

Consider a function taking values in a normed space.
```lean
variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  (X : Ω → E)
```
The expectation of `X` is simply the integral of `X` against `P`, i.e. {lean}`∫ ω, X ω ∂P`.
There is notation scoped in the `ProbabilityTheory` namespace:
```lean
open scoped ProbabilityTheory

#check P[X]
```

Similarly, if one wants to compute the expectation of $`f(X)`, here is what one should write:
```lean
variable {𝓧 : Type*} [MeasurableSpace 𝓧]
  (X : Ω → 𝓧) (f : 𝓧 → E)

#check ∫ ω, f (X ω) ∂P
#check P[f ∘ X]
```

Assume now that {lean}`X` has law `μ`.
```lean
variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}
  {μ : Measure 𝓧}
  {X : Ω → 𝓧} (hX : HasLaw X μ P) {f : 𝓧 → E}
```
Under some measurability assumptions, the expectation of $`f(X)` is given by the integral of `f`.
```lean
example (hf : AEStronglyMeasurable f μ) :
    P[f ∘ X] = ∫ x, f x ∂μ := hX.integral_comp hf
```

# Variance and covariance of random variables
%%%
tag := "variance-covariance"
%%%

Consider two real-valued functions.
```lean
variable (X Y : Ω → ℝ)
```
The variance of `Y` is given by {lean}`variance X P`. The covariance of {lean}`X` and {lean}`Y`
is given by {lean}`covariance X Y P`.
There is notation scoped in the `ProbabilityTheory` namespace:
```lean
open scoped ProbabilityTheory

#check Var[X; P]
#check cov[X, Y; P]
```
The usual integral expressions for the variance and covariance can be obtained as follows:
```lean
example (hX : AEMeasurable X P) :
    Var[X; P] = ∫ ω, (X ω - P[X]) ^ 2 ∂P :=
  variance_eq_integral hX

example (hX : MemLp X 2 P) :
    Var[X; P] = P[X ^ 2] - P[X] ^ 2 :=
  variance_eq_sub hX

-- This is the definition
example (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    cov[X, Y; P] = ∫ ω, (X ω - P[X]) * (Y ω - P[Y]) ∂P :=
  rfl

example (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] = P[X * Y] - P[X] * P[Y] :=
  covariance_eq_sub hX hY
```

Similarly, if one wants to compute the variance of $`f(X)`, or the covariance of $`f(X)`
and $`g(Y)`, here is what one should write:
```lean
variable {𝓧 𝓨 : Type*}
  [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
  (X : Ω → 𝓧) (Y : Ω → 𝓨) (f : 𝓧 → ℝ) (g : 𝓨 → ℝ)

#check Var[f ∘ X; P]
#check cov[f ∘ X, g ∘ Y; P]
```

# Independence of functions

In `Mathlib`, independence is defined as a predicate over functions, without any measurability
hypotheses.

Consider two functions `X` and `Y` defined on a common probability space {lean}`Ω`.
```lean
variable {𝓧 𝓨 : Type*}
  [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
  (X : Ω → 𝓧) (Y : Ω → 𝓨)
```
To state that they are independent, one should write {lean}`IndepFun X Y P`.
Adding
```lean
open scoped ProbabilityTheory
```
allows to use notation to write {lean}`X ⟂ᵢ[P] Y`. The definition of independence is
accessible through {name}`indepFun_iff_measure_inter_preimage_eq_mul`:
```lean
example : X ⟂ᵢ[P] Y ↔ ∀ (s : Set 𝓧) (t : Set 𝓨),
    MeasurableSet s → MeasurableSet t →
      P (X ⁻¹' s ∩ Y ⁻¹' t) = P (X ⁻¹' s) * P (Y ⁻¹' t) :=
  indepFun_iff_measure_inter_preimage_eq_mul
```

If two random variables are independent, then the {ref "expectation"}[expectation]
of their product is the product of their expectations.
```lean
example {𝕜 : Type*} [RCLike 𝕜] {f : 𝓧 → 𝕜} {g : 𝓨 → 𝕜}
    (hXY : X ⟂ᵢ[P] Y)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hf : AEStronglyMeasurable f (P.map X))
    (hg : AEStronglyMeasurable g (P.map Y)) :
    P[(f ∘ X) * (g ∘ Y)] = P[f ∘ X] * P[g ∘ Y] :=
  hXY.integral_comp_mul_comp hX hY hf hg
```
If two random variables are independent, then their {ref "variance-covariance"}[covariance] is
zero and the variance of their sum is the sum of their variances.
```lean
example {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] = 0 :=
  hXY.covariance_eq_zero hX hY

example {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Var[X + Y; P] = Var[X; P] + Var[Y; P] :=
  hXY.variance_add hX hY
```

Consider now a family of functions defined over {lean}`Ω`.
```lean
variable {ι : Type*} {𝓧 : ι → Type*}
  [∀ i, MeasurableSpace (𝓧 i)] (X : (i : ι) → Ω → 𝓧 i)
```
To state that they are independent, one should write {lean}`iIndepFun X P`. The definition of
independence is accessible through {name}`iIndepFun_iff_measure_inter_preimage_eq_mul`:
```lean
example : iIndepFun X P ↔
    ∀ (I : Finset ι) (s : (i : ι) → Set (𝓧 i)),
      (∀ i ∈ I, MeasurableSet (s i)) →
      P (⋂ i ∈ I, X i ⁻¹' s i) = ∏ i ∈ I, P (X i ⁻¹' s i) :=
  iIndepFun_iff_measure_inter_preimage_eq_mul
```
If random variables are independent, then the {ref "expectation"}[expectation]
of their product is the product of their expectations.
```lean
example [Fintype ι]
    {𝕜 : Type*} [RCLike 𝕜] {f : (i : ι) → 𝓧 i → 𝕜}
    (hX : iIndepFun X P) (mX : ∀ i, AEMeasurable (X i) P)
    (hf : ∀ i, AEStronglyMeasurable (f i) (P.map (X i))) :
    P[∏ i, f i ∘ X i] = ∏ i, P[f i ∘ X i] :=
  hX.integral_prod_comp mX hf
```
If random variables are pairwise independent, then the {ref "variance-covariance"}[variance] of
their sum is the sum of their variances.
```lean
example {X : ι → Ω → ℝ} {s : Finset ι}
    (hs : ∀ i ∈ s, MemLp (X i) 2 P)
    (h : Set.Pairwise s (fun i j ↦ X i ⟂ᵢ[P] X j)) :
    Var[∑ i ∈ s, X i; P] = ∑ i ∈ s, Var[X i; P] :=
  IndepFun.variance_sum hs h
```

# Stochastic processes

A stochastic process is simply an indexed family of {ref "random-variables"}[random variables].
```lean
variable {𝓧 ι : Type*} [MeasurableSpace 𝓧]
  {X : ι → Ω → 𝓧} (hX : ∀ i, AEMeasurable (X i) P)
```
