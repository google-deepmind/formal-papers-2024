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
public import Papers.arxiv_2405_15887.Statistics.DesignBased.Variance
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Propositions 1 and 2: the `k`-th power cycle under unit randomization

Unit-level Bernoulli(1/2) randomization on the `k`-th power of the `n`-cycle, with the linear
outcomes `Yᵢ = α + βzᵢ + γeᵢ` of §2.1 of the paper.

## Main results

* `cycleBias_eq`: for `n ≥ 2k + 1` and `h = l/(2k)`, `E τ̂_h − τ = γ(ρ_l − 1)` with
  `ρ_l = ∑_{r ≥ l}(r/k − 1)C(2k, r)/∑_{r ≥ l} C(2k, r)`: Proposition 1's value is the signed bias.
* `abs_cycleBias_eq`: the absolute bias is `|γ|(1 − ρ_l)`.
* `prop1_counterexample`: at `k = 1`, `l = 0`, `γ = 1` the printed "absolute bias" is `−1`.
* `cycleVar_pos`: at `k = 1`, `h = 1/2`, `α = 0`, `β = −1`, `γ = 2` the variance of `τ̂_h` is
  positive for every `n ≥ 3`.
* `prop2_counterexample`: there the bound of Proposition 2 is identically zero, so the variance
  is not `O` of it.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Finset Filter Asymptotics Causalean.Experimentation.DesignBased
open Statistics.DesignBased

namespace TMB

/-- The unit-level Bernoulli(1/2) design on `n` units. -/
noncomputable abbrev fair (n : ℕ) : FiniteDesign (Fin n → Bool) :=
  bernUniform (Fin n) (1 / 2) (by norm_num) (by norm_num)

/-- The homogeneous linear outcomes `Yᵢ = α + βzᵢ + γeᵢ` on the `k`-th power of the
`n`-cycle, with coefficients and no residual. -/
noncomputable def linY (n k : ℕ) (α β γ : ℝ) : Fin n → (Fin n → Bool) → ℝ :=
  linOutcome (powerCycle n k) α (fun _ => β) (fun _ => γ) (fun _ => 0)

/-- The threshold-`h` HT estimator on the `k`-th power of the `n`-cycle
under unit Bernoulli(1/2) randomization, with linear outcomes and threshold
`h`. -/
noncomputable def cycleHT (n k : ℕ) (h α β γ : ℝ) : (Fin n → Bool) → ℝ :=
  htH (fair n) id (powerCycle n k) h (linY n k α β γ)

/-- The bias `E τ̂_h − τ` of `cycleHT` (parameters). -/
noncomputable def cycleBias (n k : ℕ) (h α β γ : ℝ) : ℝ :=
  (fair n).E (cycleHT n k h α β γ) - ate (linY n k α β γ)

/-- The ratio `ρ_l = ∑_{r=l}^{2k}(r/k − 1)C(2k, r) / ∑_{r=l}^{2k} C(2k, r)` of
Proposition 1 (`k`, `l`). -/
noncomputable def prop1Ratio (k l : ℕ) : ℝ :=
  (∑ r ∈ Icc l (2 * k), ((r : ℝ) / k - 1) * ((2 * k).choose r : ℝ)) /
    ∑ r ∈ Icc l (2 * k), ((2 * k).choose r : ℝ)

/-- Proposition 1's printed value `γ[ρ_l − 1]` (`k`, `l`,
`γ`). -/
noncomputable def prop1Printed (k l : ℕ) (γ : ℝ) : ℝ := γ * (prop1Ratio k l - 1)

section Count

variable {n k : ℕ}

/-- The number of treated neighbors of unit `i` in the power cycle. -/
abbrev cnt (n k : ℕ) (z : Fin n → Bool) (i : Fin n) : ℕ :=
  ((powerCycle n k).N i |>.filter fun j => z j = true).card

lemma expo_powerCycle (hn : 2 * k + 1 ≤ n) (z : Fin n → Bool) (i : Fin n) :
    expo (powerCycle n k) z i = (cnt n k z i : ℝ) / (2 * k : ℕ) := by
  unfold expo nbrCount Graph.deg
  rw [card_powerCycle_N hn]

/-- The fair-coin law of `(zᵢ, cnt)` in the power cycle. -/
lemma fair_E_cnt (hn : 2 * k + 1 ≤ n) (i : Fin n) (F : Bool → ℕ → ℝ) :
    (fair n).E (fun z => F (z i) (cnt n k z i))
      = (1 / 2) ^ (2 * k + 1) *
          ∑ m ∈ range (2 * k + 1), ((2 * k).choose m : ℝ) * (F true m + F false m) := by
  rw [bernUniform_half_E_unit_count i _ ((powerCycle n k).irrefl i) F, card_powerCycle_N hn]

lemma treatEvt_iff (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) (l : ℕ) (z : Fin n → Bool) (i : Fin n) :
    treatEvt (powerCycle n k) ((l : ℝ) / (2 * k : ℕ)) i z ↔ z i = true ∧ l ≤ cnt n k z i := by
  unfold treatEvt
  rw [expo_powerCycle hn]
  have hpos : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 0 < 2 * k)
  rw [div_le_div_iff_of_pos_right hpos, Nat.cast_le]

lemma ctrlEvt_iff (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) {l : ℕ} (hl : l ≤ 2 * k) (z : Fin n → Bool)
    (i : Fin n) :
    ctrlEvt (powerCycle n k) ((l : ℝ) / (2 * k : ℕ)) i z ↔
      z i = false ∧ cnt n k z i ≤ 2 * k - l := by
  unfold ctrlEvt
  rw [expo_powerCycle hn]
  have hpos : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 0 < 2 * k)
  have : (1 : ℝ) - (l : ℝ) / (2 * k : ℕ) = ((2 * k - l : ℕ) : ℝ) / (2 * k : ℕ) := by
    rw [Nat.cast_sub hl]; field_simp
  rw [this, div_le_div_iff_of_pos_right hpos, Nat.cast_le]

end Count

/-- Reflection of a binomial sum: the terms `m ≤ N − l` with `φ(m)` are the terms `r ≥ l` with
`φ(N − r)`. -/
lemma sum_choose_reflect (N l : ℕ) (hl : l ≤ N) (φ : ℕ → ℝ) :
    ∑ m ∈ range (N + 1), (N.choose m : ℝ) * (if m ≤ N - l then φ m else 0)
      = ∑ r ∈ Icc l N, (N.choose r : ℝ) * φ (N - r) := by
  rw [← sum_range_reflect]
  have : Icc l N = (range (N + 1)).filter (l ≤ ·) := by
    ext r; simp only [mem_Icc, mem_filter, mem_range]; omega
  rw [this, sum_filter]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show N + 1 - 1 - j = N - j by omega, Nat.choose_symm hj']
  by_cases h : l ≤ j
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h, mul_zero]

lemma sum_range_ite_eq_Icc (N l : ℕ) (g : ℕ → ℝ) :
    ∑ m ∈ range (N + 1), (if l ≤ m then g m else 0) = ∑ r ∈ Icc l N, g r := by
  rw [← sum_filter]
  congr 1
  ext r; simp only [mem_Icc, mem_filter, mem_range]; omega

/-- Each unit's term of `E τ̂_h`: `E[1_A Y]/π¹ − E[1_B Y]/π⁰ = β + γρ_l`. -/
lemma unit_term {n k l : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) (hl : l ≤ 2 * k) (α β γ : ℝ)
    (i : Fin n) :
    (fair n).E (fun z => expInd id (treatEvt (powerCycle n k) ((l : ℝ) / (2 * k : ℕ))) i z *
          linY n k α β γ i (id z)) /
        expProb (fair n) id (treatEvt (powerCycle n k) ((l : ℝ) / (2 * k : ℕ))) i
      - (fair n).E (fun z => expInd id (ctrlEvt (powerCycle n k) ((l : ℝ) / (2 * k : ℕ))) i z *
          linY n k α β γ i (id z)) /
        expProb (fair n) id (ctrlEvt (powerCycle n k) ((l : ℝ) / (2 * k : ℕ))) i
      = β + γ * prop1Ratio k l := by
  have hT : ∀ z, treatEvt (powerCycle n k) ((l : ℝ) / (2 * k : ℕ)) i z ↔
      z i = true ∧ l ≤ cnt n k z i := fun z => treatEvt_iff hk hn l z i
  have hC : ∀ z, ctrlEvt (powerCycle n k) ((l : ℝ) / (2 * k : ℕ)) i z ↔
      z i = false ∧ cnt n k z i ≤ 2 * k - l := fun z => ctrlEvt_iff hk hn hl z i
  have hY : ∀ z, linY n k α β γ i z = α + β * (if z i = true then 1 else 0)
      + γ * ((cnt n k z i : ℝ) / (2 * k : ℕ)) := by
    intro z; simp only [linY, linOutcome, expo_powerCycle hn, add_zero]
  have E1 : (fair n).E (fun z => expInd id (treatEvt (powerCycle n k) ((l : ℝ) / (2 * k : ℕ)))
        i z * linY n k α β γ i (id z)) = (1 / 2) ^ (2 * k + 1) * ∑ m ∈ range (2 * k + 1),
        ((2 * k).choose m : ℝ) * (if l ≤ m then α + β + γ * ((m : ℝ) / (2 * k : ℕ)) else 0) := by
    have : (fun z => expInd id (treatEvt (powerCycle n k) ((l : ℝ) / (2 * k : ℕ))) i z *
        linY n k α β γ i (id z)) = fun z => (fun (b : Bool) (m : ℕ) =>
          if b = true ∧ l ≤ m then α + β + γ * ((m : ℝ) / (2 * k : ℕ)) else 0)
          (z i) (cnt n k z i) := by
      funext z
      simp only [expInd, FiniteDesign.ind, id]
      by_cases hA : z i = true ∧ l ≤ cnt n k z i
      · rw [ite_eq_left ((hT z).2 hA), ite_eq_left hA, hY z, ite_eq_left hA.1]; ring
      · rw [ite_eq_right (fun h => hA ((hT z).1 h)), ite_eq_right hA, zero_mul]
    rw [this, fair_E_cnt hn i (fun (b : Bool) (m : ℕ) =>
      if b = true ∧ l ≤ m then α + β + γ * ((m : ℝ) / (2 * k : ℕ)) else 0)]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : l ≤ m <;> simp [hm]
  have P1 : expProb (fair n) id (treatEvt (powerCycle n k) ((l : ℝ) / (2 * k : ℕ))) i
      = (1 / 2) ^ (2 * k + 1) * ∑ m ∈ range (2 * k + 1),
        ((2 * k).choose m : ℝ) * (if l ≤ m then (1 : ℝ) else 0) := by
    unfold expProb FiniteDesign.Pr
    have : FiniteDesign.ind (fun ω => treatEvt (powerCycle n k) ((l : ℝ) / (2 * k : ℕ)) i (id ω))
        = fun z => (fun (b : Bool) (m : ℕ) => if b = true ∧ l ≤ m then (1 : ℝ) else 0)
          (z i) (cnt n k z i) := by
      funext z
      simp only [FiniteDesign.ind, id]
      by_cases hA : z i = true ∧ l ≤ cnt n k z i
      · rw [ite_eq_left ((hT z).2 hA), ite_eq_left hA]
      · rw [ite_eq_right (fun h => hA ((hT z).1 h)), ite_eq_right hA]
    rw [this, fair_E_cnt hn i (fun (b : Bool) (m : ℕ) =>
      if b = true ∧ l ≤ m then (1 : ℝ) else 0)]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : l ≤ m <;> simp [hm]
  have E0 : (fair n).E (fun z => expInd id (ctrlEvt (powerCycle n k) ((l : ℝ) / (2 * k : ℕ)))
        i z * linY n k α β γ i (id z)) = (1 / 2) ^ (2 * k + 1) * ∑ m ∈ range (2 * k + 1),
        ((2 * k).choose m : ℝ) *
          (if m ≤ 2 * k - l then α + γ * ((m : ℝ) / (2 * k : ℕ)) else 0) := by
    have : (fun z => expInd id (ctrlEvt (powerCycle n k) ((l : ℝ) / (2 * k : ℕ))) i z *
        linY n k α β γ i (id z)) = fun z => (fun (b : Bool) (m : ℕ) =>
          if b = false ∧ m ≤ 2 * k - l then α + γ * ((m : ℝ) / (2 * k : ℕ)) else 0)
          (z i) (cnt n k z i) := by
      funext z
      simp only [expInd, FiniteDesign.ind, id]
      by_cases hA : z i = false ∧ cnt n k z i ≤ 2 * k - l
      · rw [ite_eq_left ((hC z).2 hA), ite_eq_left hA, hY z, hA.1]; simp
      · rw [ite_eq_right (fun h => hA ((hC z).1 h)), ite_eq_right hA, zero_mul]
    rw [this, fair_E_cnt hn i (fun (b : Bool) (m : ℕ) =>
      if b = false ∧ m ≤ 2 * k - l then α + γ * ((m : ℝ) / (2 * k : ℕ)) else 0)]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : m ≤ 2 * k - l <;> simp [hm]
  have P0 : expProb (fair n) id (ctrlEvt (powerCycle n k) ((l : ℝ) / (2 * k : ℕ))) i
      = (1 / 2) ^ (2 * k + 1) * ∑ m ∈ range (2 * k + 1),
        ((2 * k).choose m : ℝ) * (if m ≤ 2 * k - l then (1 : ℝ) else 0) := by
    unfold expProb FiniteDesign.Pr
    have : FiniteDesign.ind (fun ω => ctrlEvt (powerCycle n k) ((l : ℝ) / (2 * k : ℕ)) i (id ω))
        = fun z => (fun (b : Bool) (m : ℕ) => if b = false ∧ m ≤ 2 * k - l then (1 : ℝ) else 0)
          (z i) (cnt n k z i) := by
      funext z
      simp only [FiniteDesign.ind, id]
      by_cases hA : z i = false ∧ cnt n k z i ≤ 2 * k - l
      · rw [ite_eq_left ((hC z).2 hA), ite_eq_left hA]
      · rw [ite_eq_right (fun h => hA ((hC z).1 h)), ite_eq_right hA]
    rw [this, fair_E_cnt hn i (fun (b : Bool) (m : ℕ) =>
      if b = false ∧ m ≤ 2 * k - l then (1 : ℝ) else 0)]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : m ≤ 2 * k - l <;> simp [hm]
  have s1 : ∑ m ∈ range (2 * k + 1), ((2 * k).choose m : ℝ) *
      (if l ≤ m then α + β + γ * ((m : ℝ) / (2 * k : ℕ)) else 0)
      = ∑ r ∈ Icc l (2 * k), ((2 * k).choose r : ℝ) * (α + β + γ * ((r : ℝ) / (2 * k : ℕ))) := by
    rw [← sum_range_ite_eq_Icc]
    exact sum_congr rfl fun m _ => by split_ifs <;> simp
  have s2 : ∑ m ∈ range (2 * k + 1), ((2 * k).choose m : ℝ) * (if l ≤ m then (1 : ℝ) else 0)
      = ∑ r ∈ Icc l (2 * k), ((2 * k).choose r : ℝ) := by
    rw [← sum_range_ite_eq_Icc]
    exact sum_congr rfl fun m _ => by split_ifs <;> simp
  have s3 := sum_choose_reflect (2 * k) l hl (fun m => α + γ * ((m : ℝ) / (2 * k : ℕ)))
  have s4 := sum_choose_reflect (2 * k) l hl (fun _ => (1 : ℝ))
  simp only [mul_one] at s4
  rw [E1, E0, P1, P0, s1, s2, s3, s4]
  set S := ∑ r ∈ Icc l (2 * k), ((2 * k).choose r : ℝ) with hSdef
  have hS : 0 < S :=
    sum_pos (fun r hr => by exact_mod_cast Nat.choose_pos (mem_Icc.mp hr).2)
      ⟨2 * k, mem_Icc.mpr ⟨hl, le_rfl⟩⟩
  have hc : (0 : ℝ) < (1 / 2) ^ (2 * k + 1) := by positivity
  rw [mul_div_mul_left _ _ hc.ne', mul_div_mul_left _ _ hc.ne', div_sub_div_same,
    ← sum_sub_distrib]
  have hnum : ∑ r ∈ Icc l (2 * k), (((2 * k).choose r : ℝ) * (α + β + γ * ((r : ℝ) / (2 * k : ℕ)))
      - ((2 * k).choose r : ℝ) * (α + γ * (((2 * k - r : ℕ) : ℝ) / (2 * k : ℕ))))
      = β * S + γ * ∑ r ∈ Icc l (2 * k), ((r : ℝ) / k - 1) * ((2 * k).choose r : ℝ) := by
    rw [hSdef, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    have hr' : r ≤ 2 * k := (mem_Icc.mp hr).2
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    rw [Nat.cast_sub hr']
    push_cast
    field_simp
    ring
  rw [hnum, prop1Ratio, ← hSdef, add_div, mul_div_cancel_right₀ _ hS.ne', mul_div_assoc]

/-- **Proposition 1, as the signed bias.** On the `k`-th power of the `n`-cycle
under unit Bernoulli(1/2) randomization, with `h = l/(2k)` and linear outcomes
`Yᵢ = α + βzᵢ + γeᵢ`, `E τ̂_h − τ = γ(ρ_l − 1)`, the printed value. -/
theorem cycleBias_eq {n k l : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) (hl : l ≤ 2 * k)
    (α β γ : ℝ) :
    cycleBias n k ((l : ℝ) / (2 * k : ℕ)) α β γ = prop1Printed k l γ := by
  have hdeg : ∀ i, 0 < (powerCycle n k).deg i := fun i => by
    unfold Graph.deg; rw [card_powerCycle_N hn]; omega
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold cycleBias cycleHT htH
  rw [E_htExp_eq, sum_congr rfl fun i _ => unit_term hk hn hl α β γ i,
    show ate (linY n k α β γ) = _ from
      gate_linOutcome _ hdeg α (fun _ => β) (fun _ => γ) (fun _ => 0)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, prop1Printed]
  field_simp
  ring

lemma prop1Ratio_le_one {k l : ℕ} (hk : 1 ≤ k) (hl : l ≤ 2 * k) : prop1Ratio k l ≤ 1 := by
  unfold prop1Ratio
  have hS : 0 < ∑ r ∈ Icc l (2 * k), ((2 * k).choose r : ℝ) :=
    sum_pos (fun r hr => by exact_mod_cast Nat.choose_pos (mem_Icc.mp hr).2)
      ⟨2 * k, mem_Icc.mpr ⟨hl, le_rfl⟩⟩
  rw [div_le_one hS]
  refine sum_le_sum fun r hr => ?_
  have hr' : (r : ℝ) ≤ 2 * k := by exact_mod_cast (mem_Icc.mp hr).2
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : (r : ℝ) / k - 1 ≤ 1 := by rw [div_sub_one hk'.ne', div_le_one hk']; linarith
  nlinarith [show (0 : ℝ) ≤ ((2 * k).choose r : ℝ) from Nat.cast_nonneg _]

/-- **Proposition 1, corrected.** The absolute bias is `|γ|(1 − ρ_l)` (under the
hypotheses of `cycleBias_eq`); the printed `γ(ρ_l − 1)` is the signed bias. -/
theorem abs_cycleBias_eq {n k l : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) (hl : l ≤ 2 * k)
    (α β γ : ℝ) :
    |cycleBias n k ((l : ℝ) / (2 * k : ℕ)) α β γ| = |γ| * (1 - prop1Ratio k l) := by
  rw [cycleBias_eq hk hn hl, prop1Printed, abs_mul,
    abs_of_nonpos (show prop1Ratio k l - 1 ≤ 0 by linarith [prop1Ratio_le_one hk hl])]
  ring

/-- **Proposition 1 as printed is false.** On the triangle (`n = 3`, `k = 1`) at `l = 0`
(`h = 0`) with `γ = 1`, the printed "absolute bias" is `−1` while the absolute bias is
`1`. -/
theorem prop1_counterexample (α β : ℝ) :
    prop1Printed 1 0 1 = -1 ∧ |cycleBias 3 1 ((0 : ℕ) / (2 * 1 : ℕ)) α β 1| = 1 := by
  have hr : prop1Ratio 1 0 = 0 := by
    unfold prop1Ratio
    simp [Finset.sum_Icc_succ_top, Nat.choose]
    norm_num
  refine ⟨by rw [prop1Printed, hr]; norm_num, ?_⟩
  rw [abs_cycleBias_eq le_rfl le_rfl (by norm_num), hr]
  norm_num

/-! ### Proposition 2 -/

/-- The variance of `τ̂_h` in the `k`-th power of the `n`-cycle under unit
Bernoulli(1/2) randomization (parameters). -/
noncomputable def cycleVar (n k : ℕ) (h α β γ : ℝ) : ℝ := (fair n).Var (cycleHT n k h α β γ)

/-- Proposition 2's bound
`(1/(n p^{dh}))[(α + β + γdh)² + (α + β + γd(1 − h))² − 2γh(1 − h)d]`, `d = 2k`, for
its parameters. -/
noncomputable def prop2Bound (n k : ℕ) (p h α β γ : ℝ) : ℝ :=
  let d : ℝ := 2 * k
  1 / (n * p ^ (d * h)) *
    ((α + β + γ * d * h) ^ 2 + (α + β + γ * d * (1 - h)) ^ 2 - 2 * γ * h * (1 - h) * d)

lemma design_pos_of {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (A : Ω → Prop)
    [DecidablePred A] (ω : Ω) (hω : A ω) : D.p ω ≤ D.Pr A := by
  unfold FiniteDesign.Pr FiniteDesign.E
  calc D.p ω = D.p ω * FiniteDesign.ind A ω := by simp [FiniteDesign.ind, hω]
    _ ≤ ∑ z, D.p z * FiniteDesign.ind A z :=
      single_le_sum (f := fun z => D.p z * FiniteDesign.ind A z)
        (fun z _ => mul_nonneg (D.p_nonneg z) (by unfold FiniteDesign.ind; split_ifs <;> norm_num))
        (mem_univ ω)

/-- In the counterexample to Proposition 2 (`k = 1`, `h = 1/2`, `α = 0`, `β = −1`, `γ = 2`),
the variance of `τ̂_h` is positive for every `n ≥ 3`: `τ̂_h > 0` when everyone
is treated and `τ̂_h = 0` when no one is. -/
theorem cycleVar_pos {n : ℕ} (hn : 3 ≤ n) : 0 < cycleVar n 1 (1 / 2) 0 (-1) 2 := by
  have : NeZero n := ⟨by omega⟩
  have hn' : 2 * 1 + 1 ≤ n := by omega
  have hdeg : ∀ i, (powerCycle n 1).deg i = 2 := fun i => by
    unfold Graph.deg; rw [card_powerCycle_N hn']
  have hpos : ∀ z, 0 < (fair n).p z := fun z => by
    rw [bernUniform_half_p, Fintype.card_fin]; positivity
  have hexpo1 : ∀ i, expo (powerCycle n 1) (fun _ => true) i = 1 := fun i => by
    have h1 : nbrCount (powerCycle n 1) true (fun _ => true) i = (powerCycle n 1).deg i := by
      unfold nbrCount Graph.deg; simp
    unfold expo; rw [h1, hdeg]; norm_num
  have hexpo0 : ∀ i, expo (powerCycle n 1) (fun _ => false) i = 0 := fun i => by
    unfold expo nbrCount; simp
  have hT1 : ∀ i, treatEvt (powerCycle n 1) (1 / 2) i (fun _ => true) := fun i =>
    ⟨rfl, by rw [hexpo1]; norm_num⟩
  have hC1 : ∀ i, ¬ ctrlEvt (powerCycle n 1) (1 / 2) i (fun _ => true) := fun i h =>
    absurd h.1 (by simp)
  have hT0 : ∀ i, ¬ treatEvt (powerCycle n 1) (1 / 2) i (fun _ => false) := fun i h =>
    absurd h.1 (by simp)
  have hC0 : ∀ i, ctrlEvt (powerCycle n 1) (1 / 2) i (fun _ => false) := fun i =>
    ⟨rfl, by rw [hexpo0]; norm_num⟩
  have hπ : ∀ i, 0 < expProb (fair n) id (treatEvt (powerCycle n 1) (1 / 2)) i := fun i =>
    lt_of_lt_of_le (hpos _) (design_pos_of _ _ (fun _ => true) (hT1 i))
  have hval1 : cycleHT n 1 (1 / 2) 0 (-1) 2 (fun _ => true)
      = (1 / (n : ℝ)) * ∑ i, 1 / expProb (fair n) id (treatEvt (powerCycle n 1) (1 / 2)) i := by
    unfold cycleHT htH htExp
    simp only [Fintype.card_fin]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [expInd, FiniteDesign.ind, id]
    rw [ite_eq_left (hT1 i), ite_eq_right (hC1 i)]
    simp only [linY, linOutcome, hexpo1]
    norm_num
  have hval0 : cycleHT n 1 (1 / 2) 0 (-1) 2 (fun _ => false) = 0 := by
    unfold cycleHT htH htExp
    refine mul_eq_zero_of_right _ (sum_eq_zero fun i _ => ?_)
    simp only [linY, linOutcome]
    simp [hexpo0]
  have hne : cycleHT n 1 (1 / 2) 0 (-1) 2 (fun _ => true)
      ≠ cycleHT n 1 (1 / 2) 0 (-1) 2 (fun _ => false) := by
    rw [hval1, hval0]
    have h0 : (0 : ℝ) < 1 / (n : ℝ) := by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity
    have := sum_pos (fun i _ => one_div_pos.mpr (hπ i)) (univ_nonempty (α := Fin n))
    exact (mul_pos h0 this).ne'
  exact Var_pos_of_ne _ _ (hpos _) (hpos _) hne

/-- **Proposition 2 is false.** At `k = 1`, `p = h = 1/2`, `α = 0`, `β = −1`, `γ = 2` the
printed bound is identically zero (its bracket is `1 + 1 − 2`), while the variance of `τ̂_h` is
positive for every `n ≥ 3`, so the variance is not `O` of the bound as `n → ∞`. The
sequence is indexed by `m`, with `n = m + 3` units. -/
theorem prop2_counterexample :
    ¬ (fun m : ℕ => cycleVar (m + 3) 1 (1 / 2) 0 (-1) 2)
        =O[atTop] (fun m : ℕ => prop2Bound (m + 3) 1 (1 / 2) (1 / 2) 0 (-1) 2) := by
  have hzero : (fun m : ℕ => prop2Bound (m + 3) 1 (1 / 2) (1 / 2) 0 (-1) 2) = fun _ => 0 := by
    funext m; unfold prop2Bound; norm_num
  rw [hzero, isBigO_zero_right_iff]
  intro h
  obtain ⟨m, hm⟩ := h.exists
  exact (cycleVar_pos (n := m + 3) (by omega)).ne' hm

end TMB

end Papers.arxiv_2405_15887
