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

# Probability space

To introduce a measurable space equipped with a probability measure, here is what one should do:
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

# Stochastic processes

A stochastic process is simply an indexed family of {ref "random-variables"}[random variables].
```lean
variable {𝓧 ι : Type*} [MeasurableSpace 𝓧]
  {X : ι → Ω → 𝓧} (hX : ∀ i, AEMeasurable (X i) P)
```
