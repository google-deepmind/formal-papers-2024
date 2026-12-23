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

public import Papers.arxiv_2405_15887.Setting
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Propositions 3 and 4: the power cycle under cluster randomization

Cluster-level Bernoulli(1/2) randomization on the `k`-th power cycle with clusters of `2k + 1`
consecutive units, linear outcomes `Yᵢ = α + βzᵢ + γeᵢ` (Appendix A.7 of the paper).

## Main definitions

* `clusterDesign`: the uniform design on the two cluster coins of the 6-cycle (`k = 1`, clusters
  `{0, 1, 2}` and `{3, 4, 5}`); `clusterAssign` maps the coins to units.
* `prop4Lhs`, `prop4Rhs`: the two sides of Proposition 4's display.

## Main results

* `prop3_counterexample`: on the 6-cycle with two clusters of three at `h = 1/2`, the bias of
  `τ̂_h` is `−γ/3`, while Proposition 3 gives `2γ(h − 1) = −γ`.
* `prop4_counterexample`: at `h = 0` the left side of Proposition 4's display is a positive
  multiple of `1/n` and the right side is `0`, so the `Θ` equality fails.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Finset Filter Asymptotics Causalean.Experimentation.DesignBased

namespace TMB

/-! ### Proposition 3 -/

/-- The unit assignment induced by the two cluster coins of the 6-cycle: units
`0, 1, 2` take the first coin and units `3, 4, 5` the second. -/
def clusterAssign (ω : Bool × Bool) (i : Fin 6) : Bool := if i.val < 3 then ω.1 else ω.2

/-- The cluster-level Bernoulli(1/2) design on two clusters: each of the four coin
pairs has probability `1/4`. -/
noncomputable def clusterDesign : FiniteDesign (Bool × Bool) where
  p _ := 1 / 4
  p_nonneg _ := by norm_num
  p_sum := by simp [Fintype.card_prod, Fintype.card_bool]

/-- The threshold-`h` HT estimator on the 6-cycle under the cluster design, with
linear outcomes and threshold `h`. -/
noncomputable def clusterHT (h α β γ : ℝ) : Bool × Bool → ℝ :=
  htH clusterDesign clusterAssign (powerCycle 6 1) h
    (linOutcome (powerCycle 6 1) α (fun _ => β) (fun _ => γ) (fun _ => 0))

/-- The bias `E τ̂_h − τ` of `clusterHT` (parameters). -/
noncomputable def clusterBias (h α β γ : ℝ) : ℝ :=
  clusterDesign.E (clusterHT h α β γ)
    - ate (linOutcome (powerCycle 6 1) α (fun _ => β) (fun _ => γ) (fun _ => 0))

lemma nbrCount_cluster (ω : Bool × Bool) (i : Fin 6) :
    nbrCount (powerCycle 6 1) true (clusterAssign ω) i =
      if i = 1 ∨ i = 4 then 2 * (if clusterAssign ω i then 1 else 0)
      else (if ω.1 then 1 else 0) + (if ω.2 then 1 else 0) := by
  revert ω i
  decide

lemma expo_cluster (ω : Bool × Bool) (i : Fin 6) :
    expo (powerCycle 6 1) (clusterAssign ω) i =
      ((if i = 1 ∨ i = 4 then 2 * (if clusterAssign ω i then 1 else 0)
        else (if ω.1 then 1 else 0) + (if ω.2 then 1 else 0) : ℕ) : ℝ) / 2 := by
  unfold expo
  rw [nbrCount_cluster]
  unfold Graph.deg
  rw [card_powerCycle_N (by norm_num)]
  norm_num

/-- **The formula of Proposition 3 fails at one instance.** On the 6-cycle (`k = 1`) with two
clusters of three consecutive units, cluster Bernoulli(1/2) randomization, `h = 1/2` and
`Yᵢ = α + βzᵢ + γeᵢ`, the bias of `τ̂_h` is `−γ/3`, while Proposition 3 gives `2γ(h − 1) = −γ`;
they differ whenever `γ ≠ 0`. -/
theorem prop3_counterexample (α β γ : ℝ) :
    clusterBias (1 / 2) α β γ = -γ / 3 ∧
      (γ ≠ 0 → clusterBias (1 / 2) α β γ ≠ 2 * γ * (1 / 2 - 1)) := by
  have hdeg : ∀ i, 0 < (powerCycle 6 1).deg i := fun i => by
    unfold Graph.deg; rw [card_powerCycle_N (by norm_num)]; norm_num
  have key : clusterBias (1 / 2) α β γ = -γ / 3 := by
    unfold clusterBias clusterHT htH
    rw [E_htExp_eq, gate_linOutcome _ hdeg]
    simp only [expInd, expProb, FiniteDesign.Pr, FiniteDesign.E, FiniteDesign.ind, clusterDesign,
      Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_six, treatEvt, ctrlEvt, expo_cluster,
      linOutcome, clusterAssign]
    norm_num
    ring
  refine ⟨key, fun hγ => ?_⟩
  rw [key]
  intro h
  apply hγ
  linarith

/-! ### Proposition 4 -/

/-- The left side of Proposition 4's display,
`(1/(np²))(3d + 1 − 2dh)[(β + γh)² + (γ(1 − h))²]`, as a function of `n`, for
fixed `d`, `p`, `h`, `β`, `γ`. -/
noncomputable def prop4Lhs (d p h β γ : ℝ) (n : ℕ) : ℝ :=
  1 / (n * p ^ 2) * (3 * d + 1 - 2 * d * h) * ((β + γ * h) ^ 2 + (γ * (1 - h)) ^ 2)

/-- The right side of Proposition 4's display, `β²h²/(np^{2h})`, as a function of
`n`, for fixed `p`, `h`, `β`. -/
noncomputable def prop4Rhs (p h β : ℝ) (n : ℕ) : ℝ := β ^ 2 * h ^ 2 / (n * p ^ (2 * h))

/-- **The display of Proposition 4 fails at `h = 0`.** At `d = 2`, `p = 1/2`, `h = 0` (`l = 0` is
admissible), `β = 1`, `γ = 0`, the left side of the display is not `Θ` of the right side as
`n → ∞`: the left side is `28/n > 0` and the right side is `0`. -/
theorem prop4_counterexample :
    ¬ (prop4Lhs 2 (1 / 2) 0 1 0) =Θ[atTop] (prop4Rhs (1 / 2) 0 1) := by
  have hzero : prop4Rhs (1 / 2) 0 1 = fun _ => 0 := by
    funext n; simp [prop4Rhs]
  rw [hzero, isTheta_zero_right]
  intro h
  obtain ⟨n, hn⟩ := (h.and (eventually_gt_atTop 0)).exists
  have : (0 : ℝ) < n := by exact_mod_cast hn.2
  have h1 := hn.1
  simp only [prop4Lhs, Pi.zero_apply] at h1
  have : (0 : ℝ) < 1 / (n * (1 / 2) ^ 2) := by positivity
  nlinarith

end TMB

end Papers.arxiv_2405_15887
