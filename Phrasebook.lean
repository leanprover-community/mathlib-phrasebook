/-
Copyright (c) 2024-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

import VersoManual
import Phrasebook.Meta.Lean
import Phrasebook.Meta.MathlibCommit
import Phrasebook.Meta.Now
import Phrasebook.Meta.VersionString

-- When adding new pages, add them to the `import` statements here,
-- and to the `{include 1 ...}` lines below.
import Phrasebook.AdditiveCombinatorics
import Phrasebook.Asymptotics
import Phrasebook.CategoryTheory
import Phrasebook.CliffordExterior
import Phrasebook.CoveringSpaces
import Phrasebook.DifferentialCalculus
import Phrasebook.DifferentialGeometry
import Phrasebook.ErgodicMaps
import Phrasebook.Filters
import Phrasebook.GroupActions
import Phrasebook.Groups
import Phrasebook.HaarMeasure
import Phrasebook.HausdorffMeasure
import Phrasebook.HSpaces
import Phrasebook.LieAlgebras
import Phrasebook.LinearAlgebra
import Phrasebook.NaturalNumbers
import Phrasebook.NumberFields
import Phrasebook.Polynomials
import Phrasebook.RingExtensions
import Phrasebook.RootSystems
import Phrasebook.Schemes
import Phrasebook.Sets
import Phrasebook.TopologicalSpaces
import Phrasebook.TrigonometricFunctions
import Phrasebook.TVS
-- You can use `Phrasebook.Template` as a starting point for your own entry.
-- import Phrasebook.Template

open Verso.Genre Manual

open Phrasebook

#doc (Manual) "Mathlib Phrasebook" =>

%%%
authors := ["the Mathlib community"]
%%%

{index}[example]
The Mathlib phrasebook tells you the answer to questions of the form "How do I say ... using Mathlib?"
When you have a Lean formalization project you are working on or just getting started with,
the phrasebook tells you the idiomatic way to translate from mathematics to Mathlib.

The phrasebook is aimed at readers who are familiar with the mathematical subject and who know some Lean.
We recommend first having finished [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/) before using the phrasebook.
This textbook is an excellent resource for getting started and explains its contents at a gentler pace.
More learning resources are available [on the community-maintained learning resources page](https://leanprover-community.github.io/learn.html).

The phrasebook is best consulted with a question in your mind, of the form "How do I ...?".
To get an answer to your question, use the table of contents on the left of the page to navigate to the page corresponding to your topic.
Alternatively, if you want to get an impression of Mathlib's coverage of a particular subject, you can also read the corresponding chapter from top to bottom.

This document has been last updated at *{now}[]* using Lean *{versionString}[]* and Mathlib commit {mathlibCommit}[].

{include 1 Phrasebook.AdditiveCombinatorics}

{include 1 Phrasebook.Asymptotics}

{include 1 Phrasebook.CategoryTheory}

{include 1 Phrasebook.CliffordExterior}

{include 1 Phrasebook.CoveringSpaces}

{include 1 Phrasebook.DifferentialGeometry}

{include 1 Phrasebook.DifferentialCalculus}

{include 1 Phrasebook.ErgodicMaps}

{include 1 Phrasebook.Filters}

{include 1 Phrasebook.GroupActions}

{include 1 Phrasebook.Groups}

{include 1 Phrasebook.HaarMeasure}

{include 1 Phrasebook.HausdorffMeasure}

{include 1 Phrasebook.HSpaces}

{include 1 Phrasebook.LieAlgebras}

{include 1 Phrasebook.LinearAlgebra}

{include 1 Phrasebook.NaturalNumbers}

{include 1 Phrasebook.NumberFields}

{include 1 Phrasebook.Polynomials}

{include 1 Phrasebook.RingExtensions}

{include 1 Phrasebook.RootSystems}

{include 1 Phrasebook.Schemes}

{include 1 Phrasebook.Sets}

{include 1 Phrasebook.TopologicalSpaces}

{include 1 Phrasebook.TVS}

{include 1 Phrasebook.TrigonometricFunctions}

# Index
%%%
number := false
tag := "index"
%%%

{theIndex}
