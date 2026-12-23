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

public import Papers.arxiv_2405_15887.VarianceBounds
public import Papers.arxiv_2405_15887.Statistics.DesignBased.FairCoinCount

/-!
# Proposition 3: the exact bias under cluster randomization

The `k`-th power of the cycle on `m(2k + 1)` nodes, split into `m ≥ 2` clusters of `2k + 1`
consecutive nodes that are treated independently with probability `1/2`, with the outcomes
`Yᵢ = α + βzᵢ + γeᵢ`.

A node at distance `r` from the center of its cluster has `2k − r` neighbors in its own cluster and
`r` in one adjacent cluster (`own_count`, `cluster_nbrs`), so its exposure is a function of two
independent coins.

## Main results

* `clusterCycleBias_eq`: at `h = l/(2k)` the bias is `−γ t(t + 1)/(2k(2k + 1))`, with
  `t = min(k, 2k − l)`, for every `l ≤ 2k`.
* `clusterCycleBias_eq_of_half_le`: for `h ≥ 1/2` and `d = 2k` this is
  `−γ(1 − h)(d(1 − h) + 1)/(d + 1)`.
* `two_mul_abs_clusterCycleBias_le`: Proposition 3's `2γ(h − 1)` is at least twice the bias in
  absolute value.
* `prop3_not_approx`: the two differ by a fixed amount for every number of clusters.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased Statistics.DesignBased

namespace TMB

/-- The distance of a node from the center of its cluster. -/
def centerDist (k : ℕ) (j : ℕ) : ℕ := (j - k) + (k - j)

variable {m k : ℕ}

/-- The neighbors of a node lie in its own cluster or in one other cluster. -/
lemma cluster_nbrs (hm : 2 ≤ m) {w : ℕ} (hw : w = 2 * k + 1) (i : Fin (m * w)) :
    ∃ q' : Fin m, q' ≠ i.divNat ∧
      ∀ j ∈ (powerCycle (m * w) k).N i, j.divNat = i.divNat ∨ j.divNat = q' := by
  have hw0 : 0 < w := by omega
  have hi := Nat.div_add_mod i.val w
  have hJ := Nat.mod_lt i.val hw0
  have hQ : i.val / w < m := i.divNat.isLt
  set Q := i.val / w with hQdef
  set J := i.val % w with hJdef
  have hn : w * m = m * w := Nat.mul_comm _ _
  have hlast : w * (m - 1) + w = m * w := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have hval : ∀ j : Fin (m * w), ∀ x : Fin m, w * x.val ≤ j.val → j.val < w * x.val + w →
      j.divNat = x := fun j x h1 h2 => Fin.ext (by
    rw [Fin.coe_divNat]
    exact Nat.div_eq_of_lt_le (by rw [mul_comm x.val w]; exact h1)
      (by rw [add_mul, one_mul, mul_comm x.val w]; exact h2))
  have hmem : ∀ j, j ∈ (powerCycle (m * w) k).N i →
      (j.val ≤ i.val + k ∧ i.val ≤ j.val + k) ∨ m * w + i.val ≤ j.val + k
        ∨ m * w + j.val ≤ i.val + k := by
    intro j hj
    simp only [powerCycle, mem_filter, mem_univ, true_and, val_sub_fin] at hj
    have := i.isLt; have := j.isLt
    obtain ⟨-, h⟩ := hj
    split_ifs at h <;> omega
  have hown : i.divNat = (⟨Q, hQ⟩ : Fin m) := rfl
  have hQm : w * Q + w ≤ m * w := by
    calc w * Q + w = w * (Q + 1) := by ring
      _ ≤ w * m := Nat.mul_le_mul_left _ hQ
      _ = m * w := hn
  rcases Nat.lt_or_ge J k with hJk | hJk
  · -- the other neighbors are in the previous cluster
    rcases Nat.eq_zero_or_pos Q with h0 | hpos
    · refine ⟨⟨m - 1, by omega⟩, fun h => ?_, fun j hj => ?_⟩
      · have := congrArg Fin.val (h.trans hown); simp only at this; omega
      · have h0' : w * Q = 0 := by rw [h0, mul_zero]
        have hjlt := j.isLt
        rcases hmem j hj with h | h | h
        · exact Or.inl (hown ▸ hval j ⟨Q, hQ⟩ (by simp only; omega) (by simp only; omega))
        · exact Or.inr (hval j _ (by simp only; omega) (by simp only; omega))
        · omega
    · refine ⟨⟨Q - 1, by omega⟩, fun h => ?_, fun j hj => ?_⟩
      · have := congrArg Fin.val (h.trans hown); simp only at this; omega
      · have h1 : w * (Q - 1) + w = w * Q := by
          obtain ⟨Q', hQ'⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
          rw [hQ']; simp only [Nat.add_sub_cancel]; ring
        have hjlt := j.isLt
        rcases hmem j hj with h | h | h
        · rcases Nat.lt_or_ge j.val (w * Q) with h2 | h2
          · exact Or.inr (hval j _ (by simp only; omega) (by simp only; omega))
          · exact Or.inl (hown ▸ hval j ⟨Q, hQ⟩ (by simp only; omega) (by simp only; omega))
        · omega
        · omega
  · -- the other neighbors are in the next cluster
    rcases Nat.lt_or_ge (Q + 1) m with hlt | hge
    · refine ⟨⟨Q + 1, hlt⟩, fun h => ?_, fun j hj => ?_⟩
      · have := congrArg Fin.val (h.trans hown); simp only at this; omega
      · have h1 : w * (Q + 1) = w * Q + w := by ring
        have h2 : w * (Q + 1) + w ≤ m * w := by
          calc w * (Q + 1) + w = w * (Q + 2) := by ring
            _ ≤ w * m := Nat.mul_le_mul_left _ hlt
            _ = m * w := hn
        have hjlt := j.isLt
        rcases hmem j hj with h | h | h
        · rcases Nat.lt_or_ge j.val (w * Q + w) with h3 | h3
          · exact Or.inl (hown ▸ hval j ⟨Q, hQ⟩ (by simp only; omega) (by simp only; omega))
          · exact Or.inr (hval j _ (by simp only; omega) (by simp only; omega))
        · omega
        · omega
    · refine ⟨⟨0, by omega⟩, fun h => ?_, fun j hj => ?_⟩
      · have := congrArg Fin.val (h.trans hown); simp only at this; omega
      · have h1 : w * Q + w = m * w := by
          rw [show Q = m - 1 by omega]; exact hlast
        have hjlt := j.isLt
        rcases hmem j hj with h | h | h
        · exact Or.inl (hown ▸ hval j ⟨Q, hQ⟩ (by simp only; omega) (by simp only; omega))
        · omega
        · exact Or.inr (hval j _ (by simp only; omega) (by simp only; omega))

/-- A node at distance `r` from the center of its cluster has `2k − r` neighbors in the cluster. -/
lemma own_count (hm : 2 ≤ m) {w : ℕ} (hw : w = 2 * k + 1) (i : Fin (m * w)) :
    (((powerCycle (m * w) k).N i).filter fun j => j.divNat = i.divNat).card
      + centerDist k (i.val % w) = 2 * k := by
  have hw0 : 0 < w := by omega
  have hi := Nat.div_add_mod i.val w
  have hJ := Nat.mod_lt i.val hw0
  have h2w : 2 * w ≤ m * w := Nat.mul_le_mul_right _ hm
  set J := i.val % w with hJdef
  have hcard : (((powerCycle (m * w) k).N i).filter fun j => j.divNat = i.divNat).card
      = ((Icc (J - k) (min (J + k) (2 * k))).erase J).card := by
    refine card_bij (fun j _ => j.val % w) (fun j hj => ?_) (fun j hj j' hj' h => ?_)
      fun x hx => ?_
    · obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
      have hd : j.val / w = i.val / w := congrArg Fin.val hj2
      have hj3 := Nat.div_add_mod j.val w
      have hj4 := Nat.mod_lt j.val hw0
      rw [hd] at hj3
      simp only [powerCycle, mem_filter, mem_univ, true_and, val_sub_fin] at hj1
      obtain ⟨hne, h⟩ := hj1
      have hne' : j.val ≠ i.val := fun e => hne (Fin.ext e)
      rw [mem_erase, mem_Icc]
      split_ifs at h <;> omega
    · have hd : j.val / w = j'.val / w :=
        (congrArg Fin.val (mem_filter.mp hj).2).trans (congrArg Fin.val (mem_filter.mp hj').2).symm
      have h1 := Nat.div_add_mod j.val w
      have h2 := Nat.div_add_mod j'.val w
      rw [hd, h] at h1
      exact Fin.ext (h1.symm.trans h2)
    · rw [mem_erase, mem_Icc] at hx
      have hxw : x < w := by omega
      have hlt : w * (i.val / w) + x < m * w := by
        have hQ : i.val / w < m := i.divNat.isLt
        calc w * (i.val / w) + x < w * (i.val / w + 1) := by rw [mul_add, mul_one]; omega
          _ ≤ w * m := Nat.mul_le_mul_left _ hQ
          _ = m * w := Nat.mul_comm _ _
      have hdiv : (w * (i.val / w) + x) / w = i.val / w := by
        rw [Nat.mul_add_div hw0, Nat.div_eq_of_lt hxw, add_zero]
      refine ⟨⟨w * (i.val / w) + x, hlt⟩, mem_filter.mpr ⟨?_, Fin.ext hdiv⟩, ?_⟩
      · simp only [powerCycle, mem_filter, mem_univ, true_and, val_sub_fin]
        refine ⟨fun e => ?_, ?_⟩
        · have := congrArg Fin.val e; simp only at this; omega
        · split_ifs <;> omega
      · simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hxw]
  rw [hcard, card_erase_of_mem (by rw [mem_Icc]; omega), Nat.card_Icc]
  unfold centerDist
  omega

/-- The exposure of a node at distance `r` from the center of its cluster is
`((2k − r)a + r b)/(2k)`, with `a` and `b` the coins of its own and of one other cluster. -/
lemma expo_cluster_cycle (hm : 2 ≤ m) (i : Fin (m * (2 * k + 1))) :
    ∃ q' : Fin m, q' ≠ i.divNat ∧ ∀ ω : Fin m → Bool,
      expo (powerCycle (m * (2 * k + 1)) k) (coinAssign Fin.divNat ω) i
        = (((2 * k - centerDist k (i.val % (2 * k + 1)) : ℕ) : ℝ) * (if ω i.divNat then 1 else 0)
          + (centerDist k (i.val % (2 * k + 1)) : ℝ) * (if ω q' then 1 else 0)) / (2 * k : ℕ) := by
  obtain ⟨q', hne, hq'⟩ := cluster_nbrs hm rfl i
  refine ⟨q', hne, fun ω => ?_⟩
  set r := centerDist k (i.val % (2 * k + 1)) with hr
  set G := powerCycle (m * (2 * k + 1)) k with hG
  have hown := own_count hm rfl i
  rw [← hr, ← hG] at hown
  have hn : 2 * k + 1 ≤ m * (2 * k + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hdeg : (G.N i).card = 2 * k := card_powerCycle_N hn i
  have hoth : ((G.N i).filter fun j => ¬ j.divNat = i.divNat).card = r := by
    have := card_filter_add_card_filter_not (s := G.N i) (fun j => j.divNat = i.divNat)
    omega
  have hcount : nbrCount G true (coinAssign Fin.divNat ω) i
      = (2 * k - r) * (if ω i.divNat then 1 else 0) + r * (if ω q' then 1 else 0) := by
    unfold nbrCount coinAssign
    rw [← card_filter_add_card_filter_not
      (s := (G.N i).filter fun j => ω j.divNat = true) (fun j => j.divNat = i.divNat),
      filter_filter, filter_filter]
    congr 1
    · by_cases ha : ω i.divNat = true
      · rw [ite_eq_left ha, mul_one, show 2 * k - r
          = ((G.N i).filter fun j => j.divNat = i.divNat).card by omega]
        congr 1
        refine filter_congr fun j _ => ⟨fun h => h.2, fun h => ⟨by rw [h]; exact ha, h⟩⟩
      · rw [ite_eq_right ha, mul_zero, card_eq_zero, filter_eq_empty_iff]
        rintro j - ⟨h1, h2⟩
        exact ha (h2 ▸ h1)
    · by_cases hb : ω q' = true
      · rw [ite_eq_left hb, mul_one, ← hoth]
        congr 1
        refine filter_congr fun j hj => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        rw [(hq' j hj).resolve_left h]; exact hb
      · rw [ite_eq_right hb, mul_zero, card_eq_zero, filter_eq_empty_iff]
        rintro j hj ⟨h1, h2⟩
        exact hb ((hq' j hj).resolve_left h2 ▸ h1)
  unfold expo Graph.deg
  rw [hcount, hdeg]
  push_cast
  ring

/-- The expectation of a function of two distinct fair coins. -/
lemma E_two_coins {C : Type*} [Fintype C] [DecidableEq C] {a b : C} (hab : b ≠ a)
    (F : Bool → Bool → ℝ) :
    (bernUniform C (1 / 2) (by norm_num) (by norm_num)).E (fun ω => F (ω a) (ω b))
      = (F true true + F true false + F false true + F false false) / 4 := by
  have h := bernUniform_half_E_unit_count a {b} (by simpa using hab.symm)
    fun x y => F x (decide (y = 1))
  have e : (fun ω : C → Bool => F (ω a) (ω b))
      = fun ω => F (ω a) (decide ((({b} : Finset C).filter fun j => ω j = true).card = 1)) := by
    funext ω
    congr 1
    by_cases hb : ω b = true <;> simp [filter_singleton, hb]
  rw [e, h]
  simp [sum_range_succ]
  ring

/-! ### The bias -/

/-- The linear outcomes `Yᵢ = α + βzᵢ + γeᵢ` on the power cycle with `m` clusters. -/
noncomputable def clusterY (m k : ℕ) (α β γ : ℝ) :
    Fin (m * (2 * k + 1)) → (Fin (m * (2 * k + 1)) → Bool) → ℝ :=
  linOutcome (powerCycle (m * (2 * k + 1)) k) α (fun _ => β) (fun _ => γ) (fun _ => 0)

/-- The threshold-`h` Horvitz-Thompson estimator on the `k`-th power of the cycle with `m` clusters
of `2k + 1` consecutive nodes, under cluster Bernoulli(`1/2`) randomization. -/
noncomputable def clusterCycleHT (m k : ℕ) (h α β γ : ℝ) : (Fin m → Bool) → ℝ :=
  htH (bernUniform (Fin m) (1 / 2) (by norm_num) (by norm_num)) (coinAssign Fin.divNat)
    (powerCycle (m * (2 * k + 1)) k) h (clusterY m k α β γ)

/-- The bias `E τ̂_h − τ` of `clusterCycleHT`. -/
noncomputable def clusterCycleBias (m k : ℕ) (h α β γ : ℝ) : ℝ :=
  (bernUniform (Fin m) (1 / 2) (by norm_num) (by norm_num)).E (clusterCycleHT m k h α β γ)
    - ate (clusterY m k α β γ)

lemma linOutcome_eq_outcome {U : Type*} [DecidableEq U] (G : Graph U) (α β γ : ℝ) :
    linOutcome G α (fun _ => β) (fun _ => γ) (fun _ => 0)
      = outcome G α (fun b => β * if b then 1 else 0) (fun e => γ * e) fun _ => 0 := rfl

/-- One node's contribution to the bias: `−γ r/(2k)` when its distance `r` from the center is at
most `2k − l`, and `0` otherwise. -/
lemma cluster_unit_term (hk : 1 ≤ k) (hm : 2 ≤ m) {l : ℕ} (hl : l ≤ 2 * k) (γ : ℝ)
    (i : Fin (m * (2 * k + 1))) :
    let D := bernUniform (Fin m) (1 / 2) (by norm_num) (by norm_num)
    let G := powerCycle (m * (2 * k + 1)) k
    let h : ℝ := (l : ℝ) / (2 * k : ℕ)
    let a : (Fin m → Bool) → Fin (m * (2 * k + 1)) → Bool := coinAssign Fin.divNat
    expProb D a (treatEvt G h) i ≠ 0 ∧ expProb D a (ctrlEvt G h) i ≠ 0 ∧
    D.E (fun ω => expInd a (treatEvt G h) i ω * (γ * expo G (a ω) i)) / expProb D a (treatEvt G h) i
      - D.E (fun ω => expInd a (ctrlEvt G h) i ω * (γ * expo G (a ω) i))
        / expProb D a (ctrlEvt G h) i - (γ * 1 - γ * 0)
      = -(γ / (2 * k)) * (if centerDist k (i.val % (2 * k + 1)) ≤ 2 * k - l then
          (centerDist k (i.val % (2 * k + 1)) : ℝ) else 0) := by
  intro D G h a
  obtain ⟨q', hne, he⟩ := expo_cluster_cycle (k := k) hm i
  set r := centerDist k (i.val % (2 * k + 1)) with hr
  have hrk : r ≤ k := by
    have := Nat.mod_lt i.val (by omega : 0 < 2 * k + 1)
    rw [hr]; unfold centerDist; omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 0 < 2 * k)
  have hd2 : ((2 * k : ℕ) : ℝ) = 2 * k := by push_cast; ring
  have hrc : ((2 * k - r : ℕ) : ℝ) = 2 * k - r := by rw [Nat.cast_sub (by omega), hd2]
  have hrR : (r : ℝ) ≤ k := by exact_mod_cast hrk
  have hlR : (l : ℝ) ≤ 2 * k := by rw [← hd2]; exact_mod_cast hl
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  -- exposure as a function of the two coins
  let E : Bool → Bool → ℝ := fun x y =>
    ((2 * k - r) * (if x then 1 else 0) + r * (if y then 1 else 0)) / (2 * k)
  have hE : ∀ ω, expo G (a ω) i = E (ω i.divNat) (ω q') := fun ω => by
    rw [he ω, hrc, hd2]
  let T : Bool → Bool → ℝ := fun x y => if x = true ∧ (l : ℝ) / (2 * k) ≤ E x y then 1 else 0
  let K : Bool → Bool → ℝ := fun x y => if x = false ∧ E x y ≤ 1 - (l : ℝ) / (2 * k) then 1 else 0
  have hh : h = (l : ℝ) / (2 * k) := by simp only [h, hd2]
  have hT : ∀ ω, expInd a (treatEvt G h) i ω = T (ω i.divNat) (ω q') := fun ω => by
    simp only [expInd, FiniteDesign.ind, treatEvt, hE, hh, T]
    rfl
  have hK : ∀ ω, expInd a (ctrlEvt G h) i ω = K (ω i.divNat) (ω q') := fun ω => by
    simp only [expInd, FiniteDesign.ind, ctrlEvt, hE, hh, K]
    rfl
  have e1 : expProb D a (treatEvt G h) i
      = (T true true + T true false + T false true + T false false) / 4 := by
    rw [← E_two_coins hne T]
    exact congrArg D.E (funext hT)
  have e2 : expProb D a (ctrlEvt G h) i
      = (K true true + K true false + K false true + K false false) / 4 := by
    rw [← E_two_coins hne K]
    exact congrArg D.E (funext hK)
  have e3 := E_two_coins hne fun x y => T x y * (γ * E x y)
  have e4 := E_two_coins hne fun x y => K x y * (γ * E x y)
  have e3' : D.E (fun ω => expInd a (treatEvt G h) i ω * (γ * expo G (a ω) i)) = _ :=
    (congrArg D.E (funext fun ω => by rw [hT, hE])).trans e3
  have e4' : D.E (fun ω => expInd a (ctrlEvt G h) i ω * (γ * expo G (a ω) i)) = _ :=
    (congrArg D.E (funext fun ω => by rw [hK, hE])).trans e4
  -- the values of the two events
  have E11 : E true true = 1 := by simp only [E, ite_true]; field_simp; ring
  have E10 : E true false = (2 * k - r) / (2 * k) := by simp [E]
  have E01 : E false true = r / (2 * k) := by simp [E]
  have E00 : E false false = 0 := by simp [E]
  have T11 : T true true = 1 := by
    simp only [T, E11, true_and]
    rw [ite_eq_left]; rw [div_le_one (by positivity)]; exact hlR
  have T0 : ∀ y, T false y = 0 := fun y => by simp [T]
  have K1 : ∀ y, K true y = 0 := fun y => by simp [K]
  have K00 : K false false = 1 := by
    simp only [K, E00, true_and]
    rw [ite_eq_left]; rw [sub_nonneg, div_le_one (by positivity)]; exact hlR
  have hcond : (r ≤ 2 * k - l) ↔ (l : ℝ) ≤ 2 * k - r := by
    rw [← hrc, Nat.cast_le]; omega
  have T10 : T true false = if r ≤ 2 * k - l then 1 else 0 := by
    simp only [T, E10, true_and, hcond]
    simp only [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * k)]
  have K01 : K false true = if r ≤ 2 * k - l then 1 else 0 := by
    simp only [K, E01, true_and, hcond]
    rw [one_sub_div (by positivity)]
    simp only [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * k)]
    split_ifs <;> first | rfl | (exfalso; linarith)
  rw [e3', e4', e1, e2, E11, E10, E01, E00, T11, T0, T0, K1, K1, K00, T10, K01]
  split_ifs with hc
  · refine ⟨by norm_num, by norm_num, ?_⟩
    field_simp
    ring
  · refine ⟨by norm_num, by norm_num, ?_⟩
    field_simp
    ring

/-- The sum over a cluster of the distances from the center that are at most `T`. -/
lemma sum_centerDist (k T : ℕ) :
    ∑ j ∈ range (2 * k + 1), (if centerDist k j ≤ T then (centerDist k j : ℝ) else 0)
      = (min k T : ℕ) * ((min k T : ℕ) + 1) := by
  induction k with
  | zero => simp [centerDist]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, sum_range_succ, sum_range_succ']
    have hmid : ∀ j, centerDist (k + 1) (j + 1) = centerDist k j := fun j => by
      unfold centerDist; omega
    have h0 : centerDist (k + 1) 0 = k + 1 := by unfold centerDist; omega
    have h1 : centerDist k (2 * k + 1) = k + 1 := by unfold centerDist; omega
    simp only [hmid, h0, h1, ih]
    split_ifs with h
    · rw [min_eq_left (by omega : k ≤ T), min_eq_left h]; push_cast; ring
    · rw [min_eq_right (by omega : T ≤ k), min_eq_right (by omega : T ≤ k + 1)]; ring

/-- **Proposition 3, corrected.** On the `k`-th power of the cycle with `m ≥ 2` clusters of `2k + 1`
consecutive nodes, under cluster Bernoulli(`1/2`) randomization and `Yᵢ = α + βzᵢ + γeᵢ`, the bias
of `τ̂_h` at `h = l/(2k)` is `−γ t(t + 1)/(2k(2k + 1))` with `t = min(k, 2k − l)`. -/
theorem clusterCycleBias_eq (hk : 1 ≤ k) (hm : 2 ≤ m) {l : ℕ} (hl : l ≤ 2 * k) (α β γ : ℝ) :
    clusterCycleBias m k ((l : ℝ) / (2 * k : ℕ)) α β γ
      = -(γ * ((min k (2 * k - l) : ℕ) * ((min k (2 * k - l) : ℕ) + 1))
          / (2 * k * (2 * k + 1))) := by
  have hn : 2 * k + 1 ≤ m * (2 * k + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hdeg : ∀ i, 0 < (powerCycle (m * (2 * k + 1)) k).deg i := fun i => by
    unfold Graph.deg; rw [card_powerCycle_N hn]; omega
  have hterm := cluster_unit_term (m := m) hk hm hl γ
  unfold clusterCycleBias clusterCycleHT clusterY
  rw [linOutcome_eq_outcome, bias_outcome _ _ _ hdeg _ (fun i => (hterm i).1)
    (fun i => (hterm i).2.1)]
  unfold avg
  rw [sum_congr rfl fun i _ => (hterm i).2.2, ← mul_sum, Fintype.card_fin]
  have hsum : ∑ i : Fin (m * (2 * k + 1)),
      (if centerDist k (i.val % (2 * k + 1)) ≤ 2 * k - l then
        (centerDist k (i.val % (2 * k + 1)) : ℝ) else 0)
      = m * ((min k (2 * k - l) : ℕ) * ((min k (2 * k - l) : ℕ) + 1)) := by
    rw [← sum_centerDist k (2 * k - l), ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have : ∀ x : Fin m, ∑ y : Fin (2 * k + 1),
        (if centerDist k ((finProdFinEquiv (x, y)).val % (2 * k + 1)) ≤ 2 * k - l then
          (centerDist k ((finProdFinEquiv (x, y)).val % (2 * k + 1)) : ℝ) else 0)
        = ∑ j ∈ range (2 * k + 1),
          (if centerDist k j ≤ 2 * k - l then (centerDist k j : ℝ) else 0) := by
      intro x
      rw [← Fin.sum_univ_eq_sum_range
        (fun j => if centerDist k j ≤ 2 * k - l then (centerDist k j : ℝ) else 0)]
      refine sum_congr rfl fun y _ => ?_
      have : (finProdFinEquiv (x, y)).val % (2 * k + 1) = y.val := by
        simp [finProdFinEquiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.isLt]
      rw [this]
    rw [sum_congr rfl fun x _ => this x, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  push_cast
  field_simp

/-- **Proposition 3, corrected, for `h ≥ 1/2`.** With `d = 2k` and `h = l/d ≥ 1/2`, the bias is
`−γ(1 − h)(d(1 − h) + 1)/(d + 1)`, where the paper has "approximately `2γ(h − 1)`". -/
theorem clusterCycleBias_eq_of_half_le (hk : 1 ≤ k) (hm : 2 ≤ m) {l : ℕ} (hkl : k ≤ l)
    (hl : l ≤ 2 * k) (α β γ : ℝ) :
    let d : ℝ := (2 * k : ℕ)
    let h : ℝ := (l : ℝ) / d
    clusterCycleBias m k h α β γ = -(γ * (1 - h) * (d * (1 - h) + 1) / (d + 1)) := by
  intro d h
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [h, d]
  rw [clusterCycleBias_eq hk hm hl, min_eq_right (by omega), Nat.cast_sub hl]
  push_cast
  field_simp

/-- The formula of Proposition 3 is at least twice the bias in absolute value, for every `k`, every
number of clusters and every `h = l/(2k) ≥ 1/2`. -/
theorem two_mul_abs_clusterCycleBias_le (hk : 1 ≤ k) (hm : 2 ≤ m) {l : ℕ} (hkl : k ≤ l)
    (hl : l ≤ 2 * k) (α β γ : ℝ) :
    let h : ℝ := (l : ℝ) / (2 * k : ℕ)
    2 * |clusterCycleBias m k h α β γ| ≤ |2 * γ * (h - 1)| := by
  intro h
  have hd : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 0 < 2 * k)
  have hh1 : h ≤ 1 := by
    simp only [h]; rw [div_le_one hd]; exact_mod_cast hl
  have hh0 : 0 ≤ h := by positivity
  have e := clusterCycleBias_eq_of_half_le hk hm hkl hl α β γ
  simp only at e
  change 2 * |clusterCycleBias m k ((l : ℝ) / ((2 * k : ℕ) : ℝ)) α β γ| ≤ _
  rw [e]
  set d : ℝ := ((2 * k : ℕ) : ℝ) with hddef
  change 2 * |-(γ * (1 - h) * (d * (1 - h) + 1) / (d + 1))| ≤ _
  have e2 : γ * (1 - h) * (d * (1 - h) + 1) / (d + 1)
      = γ * ((1 - h) * ((d * (1 - h) + 1) / (d + 1))) := by ring
  have h3 : (d * (1 - h) + 1) / (d + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have h4 : 0 ≤ (d * (1 - h) + 1) / (d + 1) :=
    div_nonneg (by nlinarith) (by positivity)
  rw [abs_neg, e2, abs_mul, abs_of_nonneg (mul_nonneg (by linarith) h4),
    show 2 * γ * (h - 1) = -(2 * (γ * (1 - h))) by ring, abs_neg, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (by linarith : 0 ≤ 1 - h)]
  have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - h)
  rw [mul_one] at h5
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (abs_nonneg γ)) (by norm_num)

/-- **No number of clusters rescues the approximation in Proposition 3.** For `1/2 ≤ h < 1` and
`γ ≠ 0`, the difference between `2γ(h − 1)` and the bias is at least `|γ|(1 − h) > 0` for every
`m ≥ 2`. -/
theorem prop3_not_approx (hk : 1 ≤ k) {l : ℕ} (hkl : k ≤ l) (hl : l < 2 * k) (α β : ℝ) {γ : ℝ}
    (hγ : γ ≠ 0) :
    let h : ℝ := (l : ℝ) / (2 * k : ℕ)
    0 < |γ| * (1 - h) ∧
      ∀ m : ℕ, 2 ≤ m → |γ| * (1 - h) ≤ |2 * γ * (h - 1) - clusterCycleBias m k h α β γ| := by
  intro h
  have hd : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 0 < 2 * k)
  have hh1 : h < 1 := by
    simp only [h]; rw [div_lt_one hd]; exact_mod_cast hl
  refine ⟨mul_pos (abs_pos.mpr hγ) (by linarith), fun m hm => ?_⟩
  have h1 := two_mul_abs_clusterCycleBias_le hk hm hkl hl.le α β γ
  simp only at h1
  have h2 := abs_sub_abs_le_abs_sub (2 * γ * (h - 1)) (clusterCycleBias m k h α β γ)
  have h3 : |2 * γ * (h - 1)| = 2 * (|γ| * (1 - h)) := by
    rw [show 2 * γ * (h - 1) = -(2 * (γ * (1 - h))) by ring, abs_neg, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by linarith : 0 < 1 - h)]
  change 2 * |clusterCycleBias m k h α β γ| ≤ |2 * γ * (h - 1)| at h1
  linarith

end TMB

end Papers.arxiv_2405_15887
