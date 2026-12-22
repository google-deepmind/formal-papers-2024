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
public import Papers.arxiv_2405_15887.Causalean.Stat.FiniteDesign.DesignCore
public import Papers.arxiv_2405_15887.Causalean.Stat.FiniteDesign.Product
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance

/-!
# The constant-probability Bernoulli design

`bernUniform`: the Bernoulli design with the same probability `p` for every unit.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased

namespace Statistics.DesignBased

/-! ### Constant-probability Bernoulli design -/

section Bernoulli

variable (U : Type*) [Fintype U] [DecidableEq U] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- The Bernoulli design on a finite set of units that treats each unit
independently with a common probability `p ∈ [0, 1]`. -/
noncomputable abbrev bernUniform : FiniteDesign (U → Bool) :=
  bernoulliDesign (fun _ : U => p) (fun _ => hp0) (fun _ => hp1)

variable {U}

end Bernoulli

end Statistics.DesignBased

end Papers.arxiv_2405_15887
