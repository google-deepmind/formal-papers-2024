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

public import Papers.arxiv_2405_15887.Cluster
public import Papers.arxiv_2405_15887.CycleUnit
public import Papers.arxiv_2405_15887.Selection
public import Papers.arxiv_2405_15887.WitnessApplied

/-!
# Data-adaptive exposure thresholds: index of results by the paper's numbering

Thiyageswaran, McCormick, and Brennan, "Data-adaptive exposure thresholds for the Horvitz-Thompson
estimator of the Average Treatment Effect in experiments with network interference"
(arXiv:2405.15887v2). Where the printed statement is false, the alias names the counterexample and,
where there is one, the repair. `README.md` explains each difference.

Not formalized:
* Proposition 5 (see note 8 of `README.md`).
* The concentration bounds of Theorem 1 and Corollary 1, that is, their second inequalities
  (unspecified constants). Only the first inequalities and steps of the proofs are formalized.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

namespace TMB
namespace Paper

/-! ### §2: the model and the estimator -/

/-- Eq. (1): potential outcomes `α + g(zᵢ) + f(eᵢ) + εᵢ` of the fractional exposure. -/
alias eq1 := outcome

/-- Eq. (3): the linear model `α + βᵢzᵢ + γᵢeᵢ + εᵢ`. -/
alias eq3 := linOutcome

/-- Eq. (4)–(6): the ATE contrasts everyone treated with no one treated, and equals
`(1/n)∑ᵢ(βᵢ + γᵢ)` under the linear model. -/
alias eq4 := gate_linOutcome

/-- Eq. (7): the threshold-`h` HT estimator with events `{zᵢ = 1, eᵢ ≥ h}` and
`{zᵢ = 0, eᵢ ≤ 1 − h}`. -/
alias eq7 := htH

/-- Eq. (9): the MSE-optimal threshold minimizes `Bias² + Var` of `τ̂_h` over the candidates. -/
alias eq9 := IsMSEOptimal

/-! ### §2.1 and Appendix A.7: the power-cycle examples -/

/-- Proposition 1: the printed "absolute bias" `γ(ρ_l − 1)` is the signed bias; the absolute
bias is `|γ|(1 − ρ_l)`. -/
alias prop_1 := abs_cycleBias_eq

/-- Proposition 1: the printed value is the signed bias `E τ̂_h − τ`, for every `l ≤ 2k`. -/
alias prop_1_signed := cycleBias_eq

/-- Proposition 1: at `k = 1`, `l = 0`, `γ = 1` the printed "absolute bias" is `−1`. -/
alias prop_1_counterexample := prop1_counterexample

/-- Proposition 2 is false: the printed bound is identically `0` at `k = 1`, `h = 1/2`,
`α = 0`, `β = −1`, `γ = 2`, while the variance is positive for every `n ≥ 3`. -/
alias prop_2_counterexample := prop2_counterexample

/-- The formula of Proposition 3 fails at one instance: with clusters of three on the 6-cycle at
`h = 1/2` the bias is `−γ/3`, not `2γ(h − 1) = −γ`. -/
alias prop_3_counterexample := prop3_counterexample

/-- Proposition 4's display is false at `h = 0`: its left side is a positive multiple of `1/n`
and its right side is `0`. This refutes the display's arithmetic, not a design variance. -/
alias prop_4_counterexample := prop4_counterexample

/-! ### §4: assumptions and threshold selection -/

/-- Assumption 1 (positivity): each unit has both assignments with positive probability. -/
alias assumption1 := Positivity

/-- Assumption 2: `e ↦ ψ(z, e)` has bounded variation on `[0, 1]` for each `z`. -/
alias assumption2 := BoundedVariationPsi

/-- Assumption 3: the closed neighborhoods have uniformly bounded size. -/
alias assumption3 := BoundedFirstOrder

/-- Assumption 3 holds for the empty graphs on `Fin (n + 1)`: every closed neighborhood has
size `1`. -/
alias assumption3_witness := WitnessApplied.boundedFirstOrder_model

/-- Theorem 1, first inequality, with `≥ Δ/2` in place of the printed `> Δ/2`. -/
alias thm_1_union_bound := selection_error_le

/-- Theorem 1, first inequality as printed, when the boundary events have probability zero. -/
alias thm_1_union_bound_strict := selection_error_le_strict

/-- Theorem 1, proof step 3 (squared-bias deviation) holds. -/
alias thm_1_step_3 := bias_sq_event_subset

/-- Theorem 1, proof step 4: the pointwise reduction to the regression slope fails. -/
alias thm_1_step_4_fails := step_slope_counterexample

/-- Corollary 1, first inequality with `≥ Δ/2`, centered at the true criterion `M**`. -/
alias cor_1_union_bound := cor1_selection_error_le

/-- Corollary 1: outcomes within `δ` give biases within `4δ`. -/
alias cor_1_bias := abs_bias_sub_le

/-- Corollary 1: `|b*² − b**²| ≤ 16δ² + 8δU*`. -/
alias cor_1_sq_bias := abs_sq_sub_sq_le_deltaTilde

/-- Corollary 1: the triangle step `|M̂ − M**| > Δ/2 ⇒ |M̂ − M*| > Δ/2 − δ̃`. -/
alias cor_1_triangle := event_subset_of_close

end Paper
end TMB

end Papers.arxiv_2405_15887
