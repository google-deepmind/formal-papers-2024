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

public import Papers.arxiv_2405_15887.ClusterBias
public import Papers.arxiv_2405_15887.Theorem1

/-!
# An instance of Theorem 1 and Corollary 1

Two units joined by an edge, treated independently with probability `1/2`, with the outcomes
`Yᵢ = eᵢ`, and the candidate thresholds `H = {0, 1}`. The mean squared errors of `τ̂_0` and `τ̂_1`
are `5/2` and `3`, so the gap condition holds with `Δ = 1/2`, and `h* = 0`. The theorems are applied
to this instance, so their hypotheses can all hold at once.

## Main results

* `mse_pair_zero`, `mse_pair_one`: the two mean squared errors.
* `theorem1_unit_applied`, `theorem1_cluster_applied`, `corollary1_unit_applied`,
  `corollary1_cluster_applied`: the four theorems at this instance.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased Statistics.DesignBased

namespace TMB.WitnessTheorem1

/-- Two units joined by an edge. -/
abbrev pairG : Graph (Fin 2) := powerCycle 2 1

/-- Independent fair coins for the two units. -/
noncomputable abbrev pairD : FiniteDesign (Fin 2 → Bool) :=
  bernUniform (Fin 2) (1 / 2) (by norm_num) (by norm_num)

/-- The outcomes `Yᵢ = eᵢ`. -/
noncomputable abbrev pairY : Fin 2 → (Fin 2 → Bool) → ℝ :=
  outcome pairG 0 (fun _ => 0) (fun e => e) fun _ => 0

lemma pair_deg : ∀ i, pairG.deg i = 1 := by decide

lemma pair_nbrCount : ∀ (z : Fin 2 → Bool) (i : Fin 2),
    nbrCount pairG true z i = if z (i + 1) then 1 else 0 := by decide

lemma pair_expo (z : Fin 2 → Bool) (i : Fin 2) :
    expo pairG z i = if z (i + 1) then 1 else 0 := by
  unfold expo
  rw [pair_nbrCount, pair_deg]
  split_ifs <;> simp

lemma pairY_eq (i : Fin 2) (z : Fin 2 → Bool) : pairY i z = if z (i + 1) then 1 else 0 := by
  simp only [pairY, outcome, pair_expo]
  ring

/-- The expectation of a function of the two coins. -/
lemma pair_E (F : Bool → Bool → ℝ) : pairD.E (fun ω => F (ω 0) (ω 1))
    = (F true true + F true false + F false true + F false false) / 4 :=
  E_two_coins (by decide) F

lemma pair_slope : slopeStar pairD id pairG pairY = 1 := by
  have e1 := pair_E fun x y =>
    1 / 2 * ((if y then 1 else 0) * (if y then 1 else 0)
      + (if x then 1 else 0) * (if x then 1 else 0))
  have e2 := pair_E fun x y => 1 / 2 * ((if y then 1 else 0) + (if x then 1 else 0))
  have e3 := pair_E fun x y => 1 / 2 * ((if y then 1 else 0) ^ 2 + (if x then 1 else 0) ^ 2)
  unfold slopeStar avg
  simp only [pair_expo, pairY_eq, Fin.sum_univ_two, Fintype.card_fin, id, zero_add,
    show (1 : Fin 2) + 1 = 0 from rfl, Nat.cast_ofNat]
  rw [e1, e2, e3]
  norm_num

lemma pair_fit : fitOutcome pairD id pairG 0 (fun _ => 0) (fun e => e) (fun _ => 0) = pairY := by
  unfold fitOutcome
  rw [pair_slope]
  simp only [one_mul]

lemma pair_ate : ate pairY = 1 := by
  simp [ate, gate, pairY_eq]

/-- The estimator as a function of the two coins, at a threshold where the treated and control
events have probability `π` and select the outcomes `u` and `v` of the other coin. -/
lemma pair_mse_of {h : ℝ} (F : Bool → Bool → ℝ)
    (hF : ∀ ω, htH pairD id pairG h pairY ω = F (ω 0) (ω 1)) :
    mse pairD id pairG pairY h
      = ((F true true + F true false + F false true + F false false) / 4 - 1) ^ 2
        + (F true true ^ 2 + F true false ^ 2 + F false true ^ 2 + F false false ^ 2) / 4
        - ((F true true + F true false + F false true + F false false) / 4) ^ 2 := by
  have h1 : htH pairD id pairG h pairY = fun ω => F (ω 0) (ω 1) := funext hF
  unfold mse FiniteDesign.Var
  rw [h1, pair_ate, pair_E, pair_E fun x y => (F x y - _) ^ 2]
  ring

lemma pair_probs_zero (i : Fin 2) : expProb pairD id (treatEvt pairG 0) i = 1 / 2 ∧
    expProb pairD id (ctrlEvt pairG 0) i = 1 / 2 := by
  have hne : i + 1 ≠ i := by revert i; decide
  have e1 := E_two_coins hne fun x _ => if x = true then 1 else 0
  have e2 := E_two_coins hne fun x _ => if x = false then 1 else 0
  constructor
  · refine (congrArg pairD.E (funext fun ω => ?_)).trans (e1.trans (by norm_num))
    have : treatEvt pairG 0 i (id ω) ↔ ω i = true := by
      unfold treatEvt; rw [pair_expo]; simp only [id]
      exact ⟨fun h => h.1, fun h => ⟨h, by split_ifs <;> norm_num⟩⟩
    simp only [FiniteDesign.ind, this]
  · refine (congrArg pairD.E (funext fun ω => ?_)).trans (e2.trans (by norm_num))
    have : ctrlEvt pairG 0 i (id ω) ↔ ω i = false := by
      unfold ctrlEvt; rw [pair_expo]; simp only [id]
      exact ⟨fun h => h.1, fun h => ⟨h, by split_ifs <;> norm_num⟩⟩
    simp only [FiniteDesign.ind, this]

lemma pair_probs_one (i : Fin 2) : expProb pairD id (treatEvt pairG 1) i = 1 / 4 ∧
    expProb pairD id (ctrlEvt pairG 1) i = 1 / 4 := by
  have hne : i + 1 ≠ i := by revert i; decide
  have e1 := E_two_coins hne fun x y => if x = true ∧ y = true then 1 else 0
  have e2 := E_two_coins hne fun x y => if x = false ∧ y = false then 1 else 0
  constructor
  · refine (congrArg pairD.E (funext fun ω => ?_)).trans (e1.trans (by norm_num))
    have : treatEvt pairG 1 i (id ω) ↔ ω i = true ∧ ω (i + 1) = true := by
      unfold treatEvt; rw [pair_expo]; simp only [id]
      by_cases hb : ω (i + 1) = true <;> simp [hb]
    simp only [FiniteDesign.ind, this]
  · refine (congrArg pairD.E (funext fun ω => ?_)).trans (e2.trans (by norm_num))
    have : ctrlEvt pairG 1 i (id ω) ↔ ω i = false ∧ ω (i + 1) = false := by
      unfold ctrlEvt; rw [pair_expo]; simp only [id]
      by_cases hb : ω (i + 1) = true <;> simp [hb]
    simp only [FiniteDesign.ind, this]

/-- The mean squared error of `τ̂_0` is `5/2`. -/
theorem mse_pair_zero : mse pairD id pairG pairY 0 = 5 / 2 := by
  rw [pair_mse_of fun x y => (if x then 1 else -1) * (if y then 1 else 0)
    + (if y then 1 else -1) * (if x then 1 else 0)]
  · norm_num
  · intro ω
    unfold htH htExp
    simp only [(pair_probs_zero _).1, (pair_probs_zero _).2, expInd, FiniteDesign.ind, treatEvt,
      ctrlEvt, pair_expo, pairY_eq, Fin.sum_univ_two, Fintype.card_fin, id, zero_add,
      show (1 : Fin 2) + 1 = 0 from rfl]
    cases ω 0 <;> cases ω 1 <;> norm_num

/-- The mean squared error of `τ̂_1` is `3`. -/
theorem mse_pair_one : mse pairD id pairG pairY 1 = 3 := by
  rw [pair_mse_of fun x y => if x = true ∧ y = true then 4 else 0]
  · norm_num
  · intro ω
    unfold htH htExp
    simp only [(pair_probs_one _).1, (pair_probs_one _).2, expInd, FiniteDesign.ind, treatEvt,
      ctrlEvt, pair_expo, pairY_eq, Fin.sum_univ_two, Fintype.card_fin, id, zero_add,
      show (1 : Fin 2) + 1 = 0 from rfl]
    cases ω 0 <;> cases ω 1 <;> norm_num

/-! ### The hypotheses at this instance -/

/-- `M*` at this instance; it equals `M**`, since the outcomes are linear in the exposure. -/
lemma pair_mseStar (h : ℝ) :
    mseStar pairD id pairG 0 (fun _ => 0) (fun e => e) (fun _ => 0) h
      = mse pairD id pairG pairY h := by
  unfold mseStar; rw [pair_fit]

lemma pair_gap : ∀ h ∈ ({0, 1} : Finset ℝ), ∀ h' ∈ ({0, 1} : Finset ℝ), h ≠ h' →
    1 / 2 ≤ |mse pairD id pairG pairY h - mse pairD id pairG pairY h'| := by
  intro h hh h' hh' hne
  simp only [mem_insert, mem_singleton] at hh hh'
  rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl
  · exact absurd rfl hne
  · rw [mse_pair_zero, mse_pair_one]; norm_num
  · rw [mse_pair_zero, mse_pair_one]; norm_num
  · exact absurd rfl hne

lemma pair_opt : ∀ h ∈ ({0, 1} : Finset ℝ),
    mse pairD id pairG pairY 0 ≤ mse pairD id pairG pairY h := by
  intro h hh
  simp only [mem_insert, mem_singleton] at hh
  rcases hh with rfl | rfl
  · exact le_rfl
  · rw [mse_pair_zero, mse_pair_one]; norm_num

lemma pair_bv : BoundedVariationPsi fun (_ : Bool) (e : ℝ) => (0 : ℝ) + e := by
  intro z
  have hm : MonotoneOn (fun e : ℝ => (0 : ℝ) + e) (Set.Icc 0 1) := fun x _ y _ h => by
    simpa using h
  have h := hm.eVariationOn_eq (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one)
  rw [Set.inter_self] at h
  unfold BoundedVariationOn
  rw [h]
  exact ENNReal.ofReal_ne_top

/-- A common bound on finitely many biases. -/
lemma pair_bound (b : ℝ → ℝ) : ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ h ∈ ({0, 1} : Finset ℝ), |b h| ≤ U₀ := by
  refine ⟨|b 0| + |b 1| + 1, by positivity, fun h hh => ?_⟩
  simp only [mem_insert, mem_singleton] at hh
  rcases hh with rfl | rfl <;> linarith [abs_nonneg (b 0), abs_nonneg (b 1)]

/-- A minimizer of the estimated criterion. -/
lemma pair_hhat (Mhat : ℝ → (Fin 2 → Bool) → ℝ) : ∃ hhat : (Fin 2 → Bool) → ℝ,
    (∀ z, hhat z ∈ ({0, 1} : Finset ℝ)) ∧
      ∀ z, ∀ h ∈ ({0, 1} : Finset ℝ), Mhat (hhat z) z ≤ Mhat h z := by
  have h := fun z => exists_min_image ({0, 1} : Finset ℝ) (fun h => Mhat h z) ⟨0, by simp⟩
  choose hhat h1 h2 using h
  exact ⟨hhat, h1, h2⟩

lemma pair_nontrivial : ({0, 1} : Finset ℝ).Nontrivial :=
  ⟨0, by simp, 1, by simp, by norm_num⟩

lemma pair_le_one : ∀ h ∈ ({0, 1} : Finset ℝ), h ≤ 1 := by
  intro h hh
  simp only [mem_insert, mem_singleton] at hh
  rcases hh with rfl | rfl <;> norm_num

lemma pair_cross : ∀ i, crossEdges pairG id i + 1 ≤ 2 := by decide

/-- **Theorem 1 at this instance, unit-level randomization.** -/
theorem theorem1_unit_applied : ∃ (c U₀ : ℝ) (hhat : (Fin 2 → Bool) → ℝ), 0 < c ∧ 0 < U₀ ∧
    pairD.Pr (fun z => hhat z ≠ 0) ≤ selectionBound 2 (1 / 2) U₀ 0 2 (1 / 2) c 1 1 1 1 := by
  obtain ⟨c, hc, H⟩ := theorem1_unit.{0} (p := 1 / 2) (by norm_num) (by norm_num) (dmax := 1)
    one_pos 0 (fun _ => 0) (fun e => e) pair_bv 0
  obtain ⟨U₀, hU, hbU⟩ := pair_bound
    (biasStar pairD id pairG 0 (fun _ => 0) (fun e => e) fun _ => 0)
  obtain ⟨hhat, hh1, hh2⟩ := pair_hhat (mseHat pairD id pairG pairY)
  have h := H (Fin 2) pairG (fun i => by rw [pair_deg]; exact one_pos) (fun i => (pair_deg i).le)
    (fun _ => 0) (fun _ => by simp) {0, 1} pair_le_one pair_nontrivial (1 / 2) U₀ (by norm_num) hU
    hbU (fun h hh h' hh' hne => by rw [pair_mseStar, pair_mseStar]; exact pair_gap h hh h' hh' hne)
    0 hhat (by simp) hh1 (fun h hh => by rw [pair_mseStar, pair_mseStar]; exact pair_opt h hh) hh2
    2 1 1 1 (by simp)
  refine ⟨c, U₀, hhat, hc, hU, (h.1.trans h.2).trans (le_of_eq ?_)⟩
  simp

/-- **Theorem 1 at this instance, with each unit its own cluster.** -/
theorem theorem1_cluster_applied : ∃ (c U₀ : ℝ) (hhat : (Fin 2 → Bool) → ℝ), 0 < c ∧ 0 < U₀ ∧
    pairD.Pr (fun z => hhat z ≠ 0) ≤ selectionBound 2 (1 / 2) U₀ 0 2 (1 / 2) c 1 2 1 1 := by
  obtain ⟨c, hc, H⟩ := theorem1_cluster.{0, 0} (p := 1 / 2) (by norm_num) (by norm_num)
    (smax := 2) (κ := 1) two_pos 0 (fun _ => 0) (fun e => e) pair_bv 0
  obtain ⟨U₀, hU, hbU⟩ := pair_bound
    (biasStar pairD id pairG 0 (fun _ => 0) (fun e => e) fun _ => 0)
  obtain ⟨hhat, hh1, hh2⟩ := pair_hhat (mseHat pairD id pairG pairY)
  have h := H (Fin 2) (Fin 2) pairG id (fun i => by rw [pair_deg]; exact one_pos) (by decide)
    pair_cross (fun _ => 0) (fun _ => by simp) {0, 1} pair_le_one pair_nontrivial (1 / 2) U₀
    (by norm_num) hU hbU
    (fun h hh h' hh' hne => (pair_gap h hh h' hh' hne).trans_eq
      (by rw [← pair_mseStar, ← pair_mseStar]; rfl))
    0 hhat (by simp) hh1
    (fun h hh => by
      have := pair_opt h hh
      rw [← pair_mseStar, ← pair_mseStar] at this
      exact this) hh2 2 1 1 1 (by simp)
  refine ⟨c, U₀, hhat, hc, hU, (h.1.trans h.2).trans (le_of_eq ?_)⟩
  simp

/-- **Corollary 1 at this instance, unit-level randomization**, with `δ = 0`. -/
theorem corollary1_unit_applied : ∃ (c U₀ : ℝ) (hhat : (Fin 2 → Bool) → ℝ), 0 < c ∧ 0 < U₀ ∧
    pairD.Pr (fun z => hhat z ≠ 0) ≤ selectionBound 2 (1 / 2) U₀ 0 2 (1 / 2) c 1 1 1 1 := by
  obtain ⟨c, hc, H⟩ := corollary1_unit.{0} (p := 1 / 2) (by norm_num) (by norm_num) (dmax := 1)
    one_pos 0 (fun _ => 0) (fun e => e) pair_bv 0
  obtain ⟨U₀, hU, hbU⟩ := pair_bound
    (biasStar pairD id pairG 0 (fun _ => 0) (fun e => e) fun _ => 0)
  obtain ⟨Us, -, hbUs⟩ := pair_bound
    (biasTrue pairD id pairG 0 (fun _ => 0) (fun e => e) fun _ => 0)
  obtain ⟨hhat, hh1, hh2⟩ := pair_hhat (mseHat pairD id pairG pairY)
  have h := H (Fin 2) pairG (fun i => by rw [pair_deg]; exact one_pos) (fun i => (pair_deg i).le)
    (fun _ => 0) (fun _ => by simp) {0, 1} pair_le_one pair_nontrivial (1 / 2) U₀ Us 0
    (by norm_num) hU hbU hbUs (fun e _ => by rw [pair_slope]; simp) pair_gap 0 hhat (by simp) hh1
    pair_opt hh2 2 1 1 1 (by simp)
  refine ⟨c, U₀, hhat, hc, hU, (h.1.trans h.2).trans (le_of_eq ?_)⟩
  simp

/-- **Corollary 1 at this instance, with each unit its own cluster**, with `δ = 0`. -/
theorem corollary1_cluster_applied : ∃ (c U₀ : ℝ) (hhat : (Fin 2 → Bool) → ℝ), 0 < c ∧ 0 < U₀ ∧
    pairD.Pr (fun z => hhat z ≠ 0) ≤ selectionBound 2 (1 / 2) U₀ 0 2 (1 / 2) c 1 2 1 1 := by
  obtain ⟨c, hc, H⟩ := corollary1_cluster.{0, 0} (p := 1 / 2) (by norm_num) (by norm_num)
    (smax := 2) (κ := 1) two_pos 0 (fun _ => 0) (fun e => e) pair_bv 0
  obtain ⟨U₀, hU, hbU⟩ := pair_bound
    (biasStar pairD id pairG 0 (fun _ => 0) (fun e => e) fun _ => 0)
  obtain ⟨Us, -, hbUs⟩ := pair_bound
    (biasTrue pairD id pairG 0 (fun _ => 0) (fun e => e) fun _ => 0)
  obtain ⟨hhat, hh1, hh2⟩ := pair_hhat (mseHat pairD id pairG pairY)
  have h := H (Fin 2) (Fin 2) pairG id (fun i => by rw [pair_deg]; exact one_pos) (by decide)
    pair_cross (fun _ => 0) (fun _ => by simp) {0, 1} pair_le_one pair_nontrivial (1 / 2) U₀ Us 0
    (by norm_num) hU hbU hbUs
    (fun e _ => by
      have : slopeStar pairD (coinAssign id) pairG pairY = 1 := pair_slope
      rw [this]; simp) pair_gap 0 hhat (by simp) hh1 pair_opt hh2 2 1 1 1 (by simp)
  refine ⟨c, U₀, hhat, hc, hU, (h.1.trans h.2).trans (le_of_eq ?_)⟩
  simp

end TMB.WitnessTheorem1

end Papers.arxiv_2405_15887
