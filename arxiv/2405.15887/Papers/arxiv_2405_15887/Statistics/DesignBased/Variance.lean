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

public import Papers.arxiv_2405_15887.Causalean.Experimentation.DesignBased.EdgeVarianceBound
public import Papers.arxiv_2405_15887.Causalean.Stat.FiniteDesign.DesignCore
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Probability.Moments.Variance
import PaperLib.Statistics.Dependence.Correlation

/-!
# Positive variance under a finite design

`Var_pos_of_ne`: a statistic that differs at two assignments of positive probability has positive
variance.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Causalean.Experimentation.DesignBased

namespace Statistics.DesignBased

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

/-- A statistic that takes different values at two assignments of positive
probability has positive variance. -/
theorem Var_pos_of_ne (X : Ω → ℝ) {z₀ z₁ : Ω} (h₀ : 0 < D.p z₀) (h₁ : 0 < D.p z₁)
    (hne : X z₀ ≠ X z₁) : 0 < D.Var X := by
  classical
  unfold FiniteDesign.Var FiniteDesign.E
  have hnn : ∀ z, 0 ≤ D.p z * (X z - ∑ z', D.p z' * X z') ^ 2 :=
    fun z => mul_nonneg (D.p_nonneg z) (sq_nonneg _)
  by_cases h : X z₀ = ∑ z', D.p z' * X z'
  · have hne' : X z₁ - ∑ z', D.p z' * X z' ≠ 0 := by
      intro h'; exact hne (by linarith)
    exact lt_of_lt_of_le (mul_pos h₁ (pow_pos (abs_pos.2 hne') 2 |>.trans_eq (sq_abs _)))
      (Finset.single_le_sum (fun z _ => hnn z) (Finset.mem_univ z₁))
  · have hne' : X z₀ - ∑ z', D.p z' * X z' ≠ 0 := sub_ne_zero.2 h
    exact lt_of_lt_of_le (mul_pos h₀ (pow_pos (abs_pos.2 hne') 2 |>.trans_eq (sq_abs _)))
      (Finset.single_le_sum (fun z _ => hnn z) (Finset.mem_univ z₀))

end Statistics.DesignBased

end Papers.arxiv_2405_15887
