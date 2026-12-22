/-
Copyright (c) 2026 Anne Baanen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anne Baanen
-/

import VersoManual
import Phrasebook.Meta.Lean
import Mathlib

-- This gets access to most of the manual genre (which is also useful for textbooks)
open Verso.Genre Manual

-- This gets access to Lean code that's in code blocks, elaborated in the same process and
-- environment as Verso
-- Write a code block with ```savedLean ... ``` to save it to an external file.
open Verso.Genre.Manual.InlineLean
open Verso.Code.External

open Phrasebook

set_option pp.rawOnError true

#doc (Manual) "How to work with sets using Mathlib" =>

This is a brief introduction to sets in Mathlib, which needs expansion and updating to a more modern
style. A much more thorough explanation can be found in
[Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/C04_Sets_and_Functions.html),
Chapter 4 (Sets and Functions).

```lean -show
variable {α : Type*} {n : ℕ} (s : Set α)
namespace Phrasebook.Sets
```

# Set-like objects

## Lists

{lean}`List α` is the type of lists of elements of type {lean}`α`. Lists are finite and ordered, and
can contain duplicates. Lists can only contain elements of the same type. Lists are constructed
using the cons function, which appends an element of {lean}`α` to the top of a list. Lists are
discussed in more detail in [TPIL, chapter 7.5](https://leanprover.github.io/theorem_proving_in_lean4/Inductive-Types/#other-recursive-data-types).

```lean
example : [1, 1, 2, 4] ≠ [1, 2, 1, 4] := by decide

example : [1, 2, 1, 4] ≠ [1, 2, 4] := by decide
```

## Multisets

{lean}`Multiset α` is the type of multisets of elements of type {lean}`α`. Multisets are finite and
can contain duplicates, but are not ordered. They are defined as the quotient of lists over the
{name}`List.Perm` equivalence relation. Multisets can only contain elements of the same type.

```lean
example : ({1, 1, 2, 4} : Multiset ℕ) = {1, 2, 1, 4} := by
  decide

example : ({1, 1, 2, 4} : Multiset ℕ) ≠ {1, 2, 4} := by
  decide
```

## Finsets

{lean}`Finset α` is the type of unordered lists of distinct elements of type {lean}`α`. A finset is constructed from a multiset and a proof that the multiset contains no duplicates. Finsets are finite. Finsets can only contain elements of the same type.

```lean
example : ({1, 1, 2, 4} : Finset ℕ) = {1, 2, 1, 4} := by
  decide

example : ({1, 1, 2, 4} : Finset ℕ) = {1, 2, 4} := by
  decide
```

# Sets and subtypes

{lean}`Set α` is the type of subsets of the type {lean}`α`. A set is defined as a predicate, i.e. a
function {lean}`α → Prop`. The notation used is {lean}`{n : ℕ | 4 ≤ n}` for the set of naturals
greater than or equal to 4. Sets can be infinite, and can only contain elements of the same type.

A subtype is similar to a set in that it is defined by a predicate. The notation used is
{lean}`{n : ℕ // 4 ≤ n}` for the type of naturals greater than or equal to 4. However, a subtype is
a type rather than a set, and the elements the aforementioned subtype do not have type {lean}`ℕ`,
they have type {lean}`{n : ℕ // 4 ≤ n}`. This means that addition is not defined on this type, and
equality between naturals and this type is also undefined. However it is possible to coerce an
element of this subtype back into a natural, in the same way that a natural can be coerced into an
integer, and then addition and equality behave as normal (see [TPIL, chapter 6.8](https://leanprover.github.io/theorem_proving_in_lean4/Interacting-with-Lean/#coercions)
for more on coercions). To construct an element of a subtype of α, you need an element of α and a
proof that it satisfies the predicate, `4` and `le_refl 4` in the example below.

```lean
def x : {n : ℕ // 4 ≤ n} := ⟨4, le_refl 4⟩
example : (x : ℕ) + 6 = 10 := rfl
```

Any set can be used where a type is expected, in which case the set will be coerced into the corresponding subtype.

```lean
def S : Set ℕ := {n : ℕ | 4 ≤ n}
example : ∀ n : S, 4 ≤ (n : ℕ) := fun ⟨n, hn⟩ ↦ hn
```

It is useful to use a subtype rather than a set when you need to define functions on subtypes, or when using the cardinal of a subtype.

# Finite types

{lean}`Fintype α` means that a type {lean}`α` is finite. It is constructed from a {name}`Finset` containing all elements of a type.

```lean
class Fintype' (α : Type*) where
  /--
  The `Finset` containing all elements of a `Fintype`
  -/
  elems : Finset α
  /--
  A proof that `elems` contains every element of the type
  -/
  complete : ∀ x : α, x ∈ elems
```

{lean}`Fintype α` is not a proposition, because it contains data, however it is a subsingleton,
meaning that any two elements of type {lean}`Fintype α` are equal.

{name}`Finset.univ` is the finset containing all elements of a type, given a {lean}`Fintype α`
instance.

## Finite sets

The definition of a finite set, distinct from a {lean}`Finset` is that corresponding type is in
bijection with {lean}`Fin n` for some {lean}`(n : ℕ)`.
This means when the set is coerced into a subtype, the type {lean}`Fintype s` is nonempty.
Using {name}`Classical.choose`, you can produce an object of type {lean}`Fintype s` from a proof
of {lean}`Finite s`. There is a function {name}`Set.Finite.toFinset` which produces a finset from a
finite set.

## Cardinals

There are three functions {name}`Finset.card`, {name}`Fintype.card` and {name}`Multiset.card`, which
refer to the sizes of finsets, finite types and multisets. For finite cardinals of sets,
{name}`Fintype.card` can be used, given a proof that the set is finite.

```lean
example : ∀ n : ℕ, Fintype.card (Fin n) = n :=
  Fintype.card_fin
example : ∀ n : ℕ, Finset.card (Finset.range n) = n :=
  Finset.card_range
```

Here, {lean}`Fin n` is the type of naturals less than n, and {lean}`Finset.range n` is the finset of
naturals less than {lean}`n`.
