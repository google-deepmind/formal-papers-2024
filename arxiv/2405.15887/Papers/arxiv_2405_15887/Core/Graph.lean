/-
Copyright (c) 2026 Jeffrey Arnold. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Arnold
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vydhourie Thiyageswaran, Tyler McCormick,
   Jennifer Brennan, "Data-adaptive exposure thresholds for the Horvitz-Thompson estimator of the
   Average Treatment Effect in experiments with network interference", arXiv:2405.15887 (v2),
   https://arxiv.org/abs/2405.15887. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15887.Causalean.Experimentation.DesignBased.Designs.Bernoulli

/-!
# Interaction graphs

Finite undirected graphs on the units, as symmetric and irreflexive neighborhood sets.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Finset

/-- For a finite population of units, an undirected interaction graph
given by each unit's neighborhood, which is symmetric and never contains the unit itself. -/
structure Graph (U : Type*) [DecidableEq U] where
  /-- The neighbors of each unit. -/
  N : U → Finset U
  /-- Neighborhoods are symmetric. -/
  symm : ∀ i j, j ∈ N i ↔ i ∈ N j
  /-- No unit is its own neighbor. -/
  irrefl : ∀ i, i ∉ N i

variable {U C : Type*} [Fintype U] [DecidableEq U] [DecidableEq C]

end Papers.arxiv_2405_15887
