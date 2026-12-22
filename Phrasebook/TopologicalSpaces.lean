/-
Copyright (c) 2026 The Mathlib Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Mathlib Community
-/

import VersoManual
import Phrasebook.Meta.Lean
import Mathlib

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

open Phrasebook

set_option pp.rawOnError true

#doc (Manual) "Topological spaces" =>
%%%
tag := "topological-spaces"
%%%

The goal of this chapter is to give an introduction to the language of topology in Mathlib
that requires minimal background. In particular, we do not assume the reader is familiar with
filters. For an in depth tutorial of topology in Mathlib,
see the topology chapter of [Mathematics in
Lean](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html).

For an introduction to filters and how they are used to describe limits and convergence; see
{ref "filters-tendsto"}[Limit statements] and {ref "filters-proving"}[Proving limits].

# Basic language

To say "Let `X` be a topological space", we write

:::: leanSection
```lean
variable (X : Type*) [TopologicalSpace X]
```
```lean -show
open Set Filter Topology
variable {Y : Type*} [TopologicalSpace Y]
variable {s t : Set X} {x : X} {f : X → Y}
```

This comes with a predicate {name}`IsOpen` on {lean}`Set X` telling us which subsets of `X` are open.

```lean
#check IsOpen
```

So to state that the union of two open subsets is open, we would write
```lean
example (hs : IsOpen s) (ht : IsOpen t) : IsOpen (s ∪ t) :=
  IsOpen.union hs ht
```

Some other common properties of subsets are:

::: table +header

* * Mathematics
  * Mathlib

* * `s` is closed / clopen
  * {lean}`IsClosed s` / {lean}`IsClopen s`

* * interior / closure of `s`
  * {lean}`interior s` / {lean}`closure s`

* * `s` is dense
  * {lean}`Dense s`

:::

Note that there are two ways of formalizing the axiom that an arbitrary union of open sets is open:
one could either ask that given a set of open sets, their union is open, or one could ask that given
a function from some index set `I` to the set of open sets, the union of the values of the function
is open. Mathlib goes for the first one, so the axiom is

```lean (name := isOpen_sUnion)
#check @isOpen_sUnion
```
```leanOutput isOpen_sUnion
@isOpen_sUnion : ∀ {X : Type u_3} [inst : TopologicalSpace X] {s : Set (Set X)}, (∀ t ∈ s, IsOpen t) → IsOpen (⋃₀ s)
```

and then the index set version is a lemma:

```lean (name := isOpen_biUnion)
#check @isOpen_biUnion
```
```leanOutput isOpen_biUnion
@isOpen_biUnion : ∀ {X : Type u_3} {α : Type u_4} [inst : TopologicalSpace X] {s : Set α} {f : α → Set X},
  (∀ i ∈ s, IsOpen (f i)) → IsOpen (⋃ i ∈ s, f i)
```

Note the naming conventions, standard across mathlib, that `sUnion` is a union over sets and
`biUnion` is a union over the image of a function on an indexing set. The capital U's are to
indicate a union of arbitrary size, as opposed to `union`, which indicates a union of two sets, as
in {name}`IsOpen.union` mentioned above.

The predicate {name}`IsClosed`, and functions {name}`interior`, {name}`closure`, and
{name}`frontier` (closure minus interior, sometimes called boundary in mathematics) are defined, and
basic properties about them are proved. For example

```lean
open TopologicalSpace
variable {X : Type} [TopologicalSpace X]
variable {U V C D Y Z : Set X}

example : IsClosed C → IsClosed D → IsClosed (C ∪ D) :=
  IsClosed.union

example : IsOpen Cᶜ ↔ IsClosed C :=
  isOpen_compl_iff

example : IsOpen U → IsClosed C → IsOpen (U \ C) :=
  IsOpen.sdiff

example : interior Y = Y ↔ IsOpen Y :=
  interior_eq_iff_isOpen

example : Y ⊆ Z → interior Y ⊆ interior Z :=
  interior_mono

example : IsOpen Y ↔ ∀ x ∈ Y, ∃ U ⊆ Y, IsOpen U ∧ x ∈ U :=
  isOpen_iff_forall_mem_open

example : closure Y = Y ↔ IsClosed Y :=
  closure_eq_iff_isClosed

example : closure Y = (interior Yᶜ)ᶜ :=
  closure_eq_compl_interior_compl
```

::::

# Continuous maps

::: leanSection
```lean -show
open Set Topology
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {s : Set X} {x : X} {f : X → Y} {g : Y → Z}
```

If {lean}`f` is a function from {lean}`X` to {lean}`Y`, then to say "`f` is continuous", we write

```lean
#check Continuous f
```

Note that {name}`Continuous` is unbundled, as opposed to how many types of functions are implemented
in Mathlib, such as {name}`LinearMap`.

```lean
example (hf : Continuous f) (hg : Continuous g) :
    Continuous (g ∘ f) :=
  hg.comp hf
```

For routine continuity goals, try `fun_prop`:
```lean
example : Continuous (fun p : X × Y => (p.2, p.1)) := by
  fun_prop

example : Continuous (fun x : ℝ => x^2 + 1) := by
  fun_prop
```

To state that a function is a homeomorphism, use {name}`IsHomeomorph`.

```lean
#check IsHomeomorph
```

The bundled versions of continous maps and homeomorphisms are {name}`ContinuousMap` (which can be
written using the notation {lean}`C(X, Y)`) and {name}`Homeomorph` (which can be written as {lean}`X ≃ₜ Y`).
These are useful when you want to put some structure on the collection of all continuous maps.
For example, the vector space structure on {lean}`C(ℝ, ℝ)`.

```lean
#synth Module ℝ C(ℝ, ℝ)
```

```lean -show
variable (hf : Continuous f)
```

The proof that a {name}`ContinuousMap` is continuous is {name}`map_continuous`. Given
a function {lean}`f` and a proof it is continuous {lean}`(hf : Continuous f)`, you can construct the corresponding
{lean}`ContinuousMap` as {lean}`ContinuousMap.mk f hf` or simply `⟨f, hf⟩`.

```lean
#check (⟨f, hf⟩ : C(X, Y))
```

```lean -show
variable (hf : IsHomeomorph f)
```

```lean -show
variable (hf : IsHomeomorph f)
```

{name}`Homeomorph` is a bit different as it bundles together both the function and its inverse, so
there is more data contained here than just a function and a proof of {name}`IsHomeomorph`.
To upgrade an {name}`Equiv` to a {name}`Homeomorph`, use
{name}`Equiv.toHomeomorph`. This is the prefered way of constructing homeomorphisms.
Given a proof of {lean}`(hf : IsHomeomorph f)`, you can construct the corresponding {name}`Homeomorph`
as {lean}`hf.homeomorph` but this should only be done when you don't have a constructive way of
defining the inverse of {lean}`f`. To go from a {name}`Homeomorph` to a {name}`ContinuousMap`, use
{name}`map_continuous`.

Some other function properties are {name}`IsOpenMap`, {name}`IsClosedMap`,
{name}`Topology.IsEmbedding`, {name}`Topology.IsOpenEmbedding`,
{name}`Topology.IsClosedEmbedding`, and {name}`Topology.IsQuotientMap`.
:::

# Properties of Topological Spaces

```lean -show
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
```

Some properties have both a form for sets as well as the whole space. For example,
{name}`IsCompact` is a predicate on {lean}`Set X` while {name}`CompactSpace` states that
{lean}`X` itself is compact. Note that {name}`CompactSpace` is a typeclass while {name}`IsCompact` is not.


Some other common properties that follow this are:

* {name}`IsConnected` and {name}`ConnectedSpace`;
* {name}`IsPathConnected` and {name}`PathConnectedSpace`;

Unlike some textbook conventions, {name}`IsConnected` includes nonemptiness. Use
{name}`IsPreconnected` when the empty set should count.

Some common separation properties are:

* Hausdorff and locally compact: {name}`T2Space` and {name}`LocallyCompactSpace`;
* first/second countable: {name}`FirstCountableTopology` and {name}`SecondCountableTopology`;
* separable and discrete: {name}`TopologicalSpace.SeparableSpace` and {name}`DiscreteTopology`.

As an example using some of these properties, lets look at the proof that a continuous function from
a compact space to a Hausdorff space is closed.

```lean
example {f : X → Y} (hf : Continuous f)
    [CompactSpace X] [T2Space Y] :
    IsClosedMap f := by
  intro s hs
  have : IsCompact s := hs.isCompact
  have : IsCompact (f '' s) := this.image hf
  exact this.isClosed
```

In a Hausdorff space, limits are unique:
```lean (name := tendsto_nhds_unique)
#check tendsto_nhds_unique
```
```leanOutput tendsto_nhds_unique
tendsto_nhds_unique.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [TopologicalSpace X] [T2Space X] {f : Y → X} {l : Filter Y}
  {a b : X} [l.NeBot] (ha : Filter.Tendsto f l (nhds a)) (hb : Filter.Tendsto f l (nhds b)) : a = b
```

Note that actually this statement is more general than the classical statement that if a sequence tends to two limits in a Hausdorff space then the limits are the same, because it applies to any non-trivial filter on any set rather than just the cofinite filter on the natural numbers.

## Compactness with filters

```lean -show
open Filter
```

As a consequence of the filter-centric approach, some definitions in mathlib look rather strange to
a mathematician who is not used to this approach. In the {ref "filters-tendsto"}[chapter on
filters], we have already seen a definition using filters for what it means for a sequence to tend
to a limit. The definition of compactness is also written in filter-theoretic terms:

```lean
/-- A set `s` is compact if for every nontrivial filter `f`
that contains `s`, there exists `a ∈ s` such that every set
of `f` meets every neighborhood of `a`. -/
def IsCompact' (s : Set X) :=
  ∀ ⦃f⦄ [NeBot f], f ≤ 𝓟 s → ∃ x ∈ s, ClusterPt x f
```

Translated, this says that a subset `Y` of a topological space `X` is compact if for every proper
filter `F` on `X`, if `Y` is an element of `F` then there's an element `y` of `Y` such that the
smallest filter containing both F and the neighborhood filter of `y` is not the filter of all
subsets of `X` either. This should be thought of as being the correct general analogue of the
Bolzano-Weierstrass theorem, that in a compact subspace of $`ℝ^n`, any sequence has a convergent
subsequence.

One might ask why this definition of compactness has been chosen, rather than the standard one about open covers having finite subcovers. The reasons for this are in some sense computer-scientific rather than mathematical -- the issue should not be what definition is ultimately chosen (indeed the developers should feel free to choose whatever definition they like as long as it is logically equivalent to the usual one, and they might have reasons related to non-mathematical points such as running times), the issue should be how to prove that the inbuilt definition is equivalent to the one you want to use in practice. And fortunately, we have

```lean
example (Y : Set X) :
    IsCompact Y ↔ ∀ {ι : Type u_1} (U : ι → Set X),
      (∀ i, IsOpen (U i)) → (Y ⊆ ⋃ i, U i) →
        ∃ t : Finset ι, Y ⊆ ⋃ i ∈ t, U i :=
  isCompact_iff_finite_subcover
```

so the Lean definition is equivalent to the standard one.

# Bases for topologies

```lean -show
variable {X : Type*} [TopologicalSpace X] (S : Set (Set X))
open TopologicalSpace
```

If `X` is a _set_, and `S` is a collection of subsets of `X`, then one can
consider the topology "generated by" `S`, which (as is typical in these
situations) can be defined in two ways: firstly as the intersection
of all the topologies on `X` containing `S` (where we are here identifying
a topology with the underlying collection of open sets), or more constructively
as the sets "generated by" `S` using the axioms of a topological space.
Unsurprisingly, it is this latter definition which is used in Lean, as the
open sets are naturally an inductive type; the open sets are called
{lean}`GenerateOpen S` and the topology is {lean}`generateFrom S`.

The definition of a basis for a topology in mathlib includes an axiom
that the topology is generated from the basis in the sense above, which may make
it hard to prove for an end user that a given set satisfies the definition
directly. However again we have a theorem which reduces us to checking
the two usual axioms for a basis:

```lean
example (B : Set (Set X)) (h_open : ∀ V ∈ B, IsOpen V)
  (h_nhds : ∀ (x : X) (U : Set X), x ∈ U → IsOpen U →
    ∃ V ∈ B, x ∈ V ∧ V ⊆ U) :
    IsTopologicalBasis B :=
  isTopologicalBasis_of_isOpen_of_nhds h_open h_nhds
```
