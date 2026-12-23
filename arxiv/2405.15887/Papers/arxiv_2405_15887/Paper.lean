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
public import Papers.arxiv_2405_15887.ClusterBias
public import Papers.arxiv_2405_15887.CycleUnit
public import Papers.arxiv_2405_15887.CycleVariance
public import Papers.arxiv_2405_15887.Proposition5
public import Papers.arxiv_2405_15887.Selection
public import Papers.arxiv_2405_15887.Theorem1
public import Papers.arxiv_2405_15887.WitnessApplied
public import Papers.arxiv_2405_15887.WitnessTheorem1

/-!
# Data-adaptive exposure thresholds: index of results by the paper's numbering

Thiyageswaran, McCormick, and Brennan, "Data-adaptive exposure thresholds for the Horvitz-Thompson
estimator of the Average Treatment Effect in experiments with network interference"
(arXiv:2405.15887v2). Where the printed statement is false, the alias names the counterexample and,
where there is one, the repair. `README.md` explains each difference.

Two results are formalized in a reading that the reader should know about. The constants in
Theorem 1 and Corollary 1 are unspecified in the source; here they depend on the outcome function,
the bound on the residuals, `p`, and the degree or cluster bounds, and on nothing else (note 6 of
`README.md`). Proposition 5 is proved for a finite set of thresholds, where it holds trivially
(note 8).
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

/-- Proposition 2, corrected: with `d = 2k` and `h = l/d`,
`Var(τ̂_h) ≤ 4(d+1)²(|α|+|β|+|γ|)²/(n p^{dh})`. -/
alias prop_2_corrected := cycleVar_le

/-- Proposition 2 as printed, when the bracket of the printed bound is not zero. -/
alias prop_2_of_bracket_ne_zero := cycleVar_isBigO_prop2Bound

/-- The formula of Proposition 3 fails at one instance: with clusters of three on the 6-cycle at
`h = 1/2` the bias is `−γ/3`, not `2γ(h − 1) = −γ`. -/
alias prop_3_counterexample := prop3_counterexample

/-- Proposition 3, corrected: the bias at `h = l/(2k)` is `−γ t(t+1)/(2k(2k+1))` with
`t = min(k, 2k − l)`, for every `k ≥ 1`, `l ≤ 2k` and number of clusters `m ≥ 2`. -/
alias prop_3_corrected := clusterCycleBias_eq

/-- Proposition 3, corrected, for `h ≥ 1/2`: the bias is `−γ(1 − h)(d(1 − h) + 1)/(d + 1)`. -/
alias prop_3_corrected_of_half_le := clusterCycleBias_eq_of_half_le

/-- Proposition 3: `2γ(h − 1)` is at least twice the bias in absolute value. -/
alias prop_3_factor_two := two_mul_abs_clusterCycleBias_le

/-- Proposition 3: for `1/2 ≤ h < 1` and `γ ≠ 0` the printed value differs from the bias by at least
`|γ|(1 − h)`, whatever the number of clusters. -/
alias prop_3_not_approx := prop3_not_approx

/-- Proposition 4's display is false at `h = 0`: its left side is a positive multiple of `1/n`
and its right side is `0`. This refutes the display's arithmetic, not a design variance. -/
alias prop_4_counterexample := prop4_counterexample

/-- Proposition 4's formula omits `α`: at `β = γ = 0` it is zero, while the variance is positive
when `α ≠ 0`. -/
alias prop_4_variance_counterexample := prop4_variance_counterexample

/-- Proposition 4, corrected: `Var(τ̂_h) ≤ 4(2d+1)(|α|+|β|+|γ|)²/(n p²)`, linear in the degree. -/
alias prop_4_corrected := clusterCycleVar_le

/-- Proposition 4's display holds as an order in `n`, with `d` and the other parameters fixed, for
`0 < h ≤ 1` and `β ≠ 0`, unless `h = 1` and `γ = −β`. -/
alias prop_4_display := prop4_display_isTheta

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

/-- Theorem 1, both inequalities, under unit-level Bernoulli randomization. -/
alias thm_1_unit := theorem1_unit

/-- Theorem 1, both inequalities, under cluster-level Bernoulli randomization, for clusters of
bounded size. -/
alias thm_1_cluster := theorem1_cluster

/-- Theorem 1 applied to two units joined by an edge, so its hypotheses can hold together. -/
alias thm_1_unit_applied := WitnessTheorem1.theorem1_unit_applied

/-- The cluster-level form of Theorem 1 applied to the same instance, each unit its own cluster. -/
alias thm_1_cluster_applied := WitnessTheorem1.theorem1_cluster_applied

/-- Corollary 1, first inequality with `≥ Δ/2`, centered at the true criterion `M**`. -/
alias cor_1_union_bound := cor1_selection_error_le

/-- Corollary 1: outcomes within `δ` give biases within `4δ`. -/
alias cor_1_bias := abs_bias_sub_le

/-- Corollary 1: `|b*² − b**²| ≤ 16δ² + 8δU*`. -/
alias cor_1_sq_bias := abs_sq_sub_sq_le_deltaTilde

/-- Corollary 1: the triangle step `|M̂ − M**| > Δ/2 ⇒ |M̂ − M*| > Δ/2 − δ̃`. -/
alias cor_1_triangle := event_subset_of_close

/-- Corollary 1, both inequalities, under unit-level Bernoulli randomization. -/
alias cor_1_unit := corollary1_unit

/-- Corollary 1, both inequalities, under cluster-level Bernoulli randomization, for clusters of
bounded size. -/
alias cor_1_cluster := corollary1_cluster

/-- Corollary 1 applied to two units joined by an edge, with `δ = 0`. -/
alias cor_1_unit_applied := WitnessTheorem1.corollary1_unit_applied

/-- The cluster-level form of Corollary 1 applied to the same instance, each unit its own
cluster. -/
alias cor_1_cluster_applied := WitnessTheorem1.corollary1_cluster_applied

/-! ### Appendix: Proposition 5 -/

/-- Proposition 5 for a finite set of thresholds, where the range of the supremum is empty for small
`δ`. -/
alias prop_5_finite := prop5_finite

/-- The range of the supremum in Proposition 5 is empty for small `δ` when `H` is finite. -/
alias prop_5_range := prop5_range_empty

end Paper
end TMB

end Papers.arxiv_2405_15887
