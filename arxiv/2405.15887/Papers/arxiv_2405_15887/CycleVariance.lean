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
public import Papers.arxiv_2405_15887.Theorem1

/-!
# Propositions 2 and 4: the order of the variance

Bounds on the variance of `τ̂_h` on the `k`-th power of the cycle, for the outcomes
`Yᵢ = α + βzᵢ + γeᵢ` and fair coins, with explicit constants. Write `d = 2k` and `h = l/d`.

## Main results

* `cycleVar_le`: under unit randomization `Var(τ̂_h) ≤ 4(d+1)²(|α|+|β|+|γ|)²/(n p^{dh})`. This is
  Proposition 2 with its bracket replaced by `(|α|+|β|+|γ|)²`.
* `cycleVar_isBigO_prop2Bound`: Proposition 2 as printed, when its bracket is not zero.
* `clusterCycleVar_le`: under cluster randomization
  `Var(τ̂_h) ≤ 4(2d+1)(|α|+|β|+|γ|)²/(n p²)`, linear in the degree as the paper says.
* `prop4_variance_counterexample`: Proposition 4's formula for the variance omits `α`. For
  `β = γ = 0` it is zero, and the variance is positive when `α ≠ 0`.
* `prop4_display_isTheta`: for fixed `d`, `p`, `h`, `β`, `γ` the two sides of Proposition 4's
  display are of the same order in `n` when `0 < h ≤ 1` and `β ≠ 0`, unless `h = 1` and `γ = −β`.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Asymptotics Filter Finset Causalean.Experimentation.DesignBased Statistics.DesignBased

namespace TMB

/-! ### A variance bound with one inverse probability -/

section General

variable {U C : Type*} [DecidableEq U] [DecidableEq C] [Fintype U] [Fintype C] [Nonempty U]

/-- If both exposure probabilities of every unit are at least `r > 0`, the outcomes are bounded by
`B`, and every unit shares a coin with at most `K` units, then `Var(τ̂_h) ≤ 2KB²/(rn)`. -/
theorem Var_htH_le_of_floor {G : Graph U} {c : U → C} {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {h r B : ℝ} {K : ℕ} (hr : 0 < r)
    (h1 : ∀ i, r ≤ expProb (bernUniform C p hp0 hp1) (coinAssign c) (treatEvt G h) i)
    (h0 : ∀ i, r ≤ expProb (bernUniform C p hp0 hp1) (coinAssign c) (ctrlEvt G h) i)
    (μ : U → (U → Bool) → ℝ) (hμ : ∀ i, ReadsOnly (reads G c i) fun ω => μ i (coinAssign c ω))
    (hB : ∀ i z, |μ i z| ≤ B)
    (hK : ∀ i, (univ.filter fun j => ¬ Disjoint (reads G c i) (reads G c j)).card ≤ K) :
    (bernUniform C p hp0 hp1).Var (htH (bernUniform C p hp0 hp1) (coinAssign c) G h μ)
      ≤ K * (2 * B ^ 2 / r) / Fintype.card U := by
  set D := bernUniform C p hp0 hp1 with hD
  refine Var_avg_le (reads G c) (fun _ => coinDesign p hp0 hp1)
    (fun i ω => (expInd (coinAssign c) (treatEvt G h) i ω
        / expProb D (coinAssign c) (treatEvt G h) i
      - expInd (coinAssign c) (ctrlEvt G h) i ω / expProb D (coinAssign c) (ctrlEvt G h) i)
        * μ i (coinAssign c ω)) (fun i ω ω' hω => ?_) (fun i => ?_) hK
  · have e1 := treatEvt_readsOnly G c h i ω ω' hω
    have e2 := ctrlEvt_readsOnly G c h i ω ω' hω
    have e3 := hμ i ω ω' hω
    simp only at e1 e2 e3
    simp only [expInd, FiniteDesign.ind, e1, e2, e3]
  · set π1 := expProb D (coinAssign c) (treatEvt G h) i with hπ1
    set π0 := expProb D (coinAssign c) (ctrlEvt G h) i with hπ0
    have hp1' : 0 < π1 := hr.trans_le (h1 i)
    have hp0' : 0 < π0 := hr.trans_le (h0 i)
    have hpt : ∀ ω, ((expInd (coinAssign c) (treatEvt G h) i ω / π1
        - expInd (coinAssign c) (ctrlEvt G h) i ω / π0) * μ i (coinAssign c ω)) ^ 2
        ≤ B ^ 2 / π1 ^ 2 * expInd (coinAssign c) (treatEvt G h) i ω
          + B ^ 2 / π0 ^ 2 * expInd (coinAssign c) (ctrlEvt G h) i ω := by
      intro ω
      have hY : μ i (coinAssign c ω) ^ 2 ≤ B ^ 2 :=
        sq_le_sq' (abs_le.mp (hB i _)).1 (abs_le.mp (hB i _)).2
      simp only [expInd, FiniteDesign.ind]
      by_cases ht : treatEvt G h i (coinAssign c ω)
      · have hc : ¬ ctrlEvt G h i (coinAssign c ω) := fun hc => by
          have := ht.1.symm.trans hc.1; simp at this
        rw [ite_eq_left ht, ite_eq_right hc]
        have : ((1 / π1 - 0 / π0) * μ i (coinAssign c ω)) ^ 2
            = μ i (coinAssign c ω) ^ 2 / π1 ^ 2 := by ring
        rw [this, mul_one, mul_zero, add_zero]
        exact div_le_div_of_nonneg_right hY (by positivity)
      · rw [ite_eq_right ht]
        by_cases hc : ctrlEvt G h i (coinAssign c ω)
        · rw [ite_eq_left hc]
          have : ((0 / π1 - 1 / π0) * μ i (coinAssign c ω)) ^ 2
              = μ i (coinAssign c ω) ^ 2 / π0 ^ 2 := by ring
          rw [this, mul_one, mul_zero, zero_add]
          exact div_le_div_of_nonneg_right hY (by positivity)
        · rw [ite_eq_right hc]
          simp
    refine (FiniteDesign.E_mono D hpt).trans ?_
    have hE : D.E (fun ω => B ^ 2 / π1 ^ 2 * expInd (coinAssign c) (treatEvt G h) i ω
        + B ^ 2 / π0 ^ 2 * expInd (coinAssign c) (ctrlEvt G h) i ω)
        = B ^ 2 / π1 ^ 2 * π1 + B ^ 2 / π0 ^ 2 * π0 := by
      rw [hπ1, hπ0]
      unfold expProb FiniteDesign.Pr FiniteDesign.E expInd
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun ω _ => by ring
    rw [hE]
    have e1 : B ^ 2 / π1 ^ 2 * π1 = B ^ 2 / π1 := by field_simp
    have e0 : B ^ 2 / π0 ^ 2 * π0 = B ^ 2 / π0 := by field_simp
    have l1 : B ^ 2 / π1 ≤ B ^ 2 / r := div_le_div_of_nonneg_left (sq_nonneg B) hr (h1 i)
    have l0 : B ^ 2 / π0 ≤ B ^ 2 / r := div_le_div_of_nonneg_left (sq_nonneg B) hr (h0 i)
    rw [e1, e0, show 2 * B ^ 2 / r = B ^ 2 / r + B ^ 2 / r by ring]
    exact add_le_add l1 l0

omit [Fintype U] [Nonempty U] in
/-- The linear outcomes are bounded by `|α| + |β| + |γ|`. -/
lemma abs_linOutcome_le (G : Graph U) (α β γ : ℝ) (i : U) (z : U → Bool) :
    |linOutcome G α (fun _ => β) (fun _ => γ) (fun _ => 0) i z| ≤ |α| + |β| + |γ| := by
  unfold linOutcome
  rw [add_zero]
  have h1 : |β * (if z i then 1 else 0)| ≤ |β| := by split_ifs <;> simp
  have h2 : |γ * expo G z i| ≤ |γ| := by
    rw [abs_mul, abs_of_nonneg (expo_nonneg G z i)]
    exact mul_le_of_le_one_right (abs_nonneg _) (expo_le_one G z i)
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add_right h1 _)) h2)

end General

/-! ### Proposition 2 -/

/-- Under unit randomization with fair coins, both exposure probabilities at `h = l/(2k)` are at
least `(1/2)^{l+1}`: it is enough that the unit and `l` of its neighbors agree. -/
lemma pow_le_cycle_prob {n k l : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) (hl : l ≤ 2 * k)
    (i : Fin n) :
    (1 / 2 : ℝ) ^ (l + 1)
        ≤ expProb (fair n) id (treatEvt (powerCycle n k) ((l : ℝ) / (2 * k : ℕ))) i ∧
      (1 / 2 : ℝ) ^ (l + 1)
        ≤ expProb (fair n) id (ctrlEvt (powerCycle n k) ((l : ℝ) / (2 * k : ℕ))) i := by
  have hcard := card_powerCycle_N hn i
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (hcard.symm ▸ hl : l ≤ ((powerCycle n k).N i).card)
  have hiT : i ∉ T := fun h => (powerCycle n k).irrefl i (hT h)
  have hS : (insert i T).card = l + 1 := by rw [card_insert_of_notMem hiT, hTc]
  have hcoin : ∀ (_ : Fin n) (b : Bool), (1 / 2 : ℝ)
      ≤ (coinDesign (1 / 2) (by norm_num) (by norm_num)).p b := fun _ b =>
    coin_floor le_rfl (by norm_num) b
  constructor
  · rw [← hS]
    refine pow_le_Pr_of_agree (fun _ => coinDesign (1 / 2) (by norm_num) (by norm_num))
      (by norm_num) hcoin (insert i T) (fun _ => true) _ fun ω h => ?_
    refine (treatEvt_iff hk hn l ω i).mpr ⟨h i (mem_insert_self _ _), ?_⟩
    rw [← hTc]
    exact card_le_card fun j hj => mem_filter.mpr ⟨hT hj, h j (mem_insert_of_mem hj)⟩
  · rw [← hS]
    refine pow_le_Pr_of_agree (fun _ => coinDesign (1 / 2) (by norm_num) (by norm_num))
      (by norm_num) hcoin (insert i T) (fun _ => false) _ fun ω h => ?_
    refine (ctrlEvt_iff hk hn hl ω i).mpr ⟨h i (mem_insert_self _ _), ?_⟩
    have h1 : cnt n k ω i ≤ ((powerCycle n k).N i \ T).card := by
      refine card_le_card fun j hj => ?_
      obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
      refine mem_sdiff.mpr ⟨hj1, fun hjT => ?_⟩
      rw [h j (mem_insert_of_mem hjT)] at hj2
      exact Bool.false_ne_true hj2
    rwa [card_sdiff_of_subset hT, hcard, hTc] at h1

/-- **Proposition 2, corrected.** With `d = 2k`, `h = l/d` and `p = 1/2`, under unit
randomization `Var(τ̂_h) ≤ 4(d+1)²(|α|+|β|+|γ|)²/(n p^{dh})` for every `n ≥ d + 1`. -/
theorem cycleVar_le {n k l : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) (hl : l ≤ 2 * k) (α β γ : ℝ) :
    cycleVar n k ((l : ℝ) / (2 * k : ℕ)) α β γ
      ≤ 4 * (2 * k + 1) ^ 2 * (|α| + |β| + |γ|) ^ 2 / (n * (1 / 2) ^ l) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hdeg : ∀ i, (powerCycle n k).deg i = 2 * k := fun i => card_powerCycle_N hn i
  have hloc := isLocal_unit (powerCycle n k) (d := 2 * k) (fun i => by rw [hdeg]; omega)
    fun i => (hdeg i).le
  have h := Var_htH_le_of_floor (G := powerCycle n k) (c := (id : Fin n → Fin n)) (p := 1 / 2)
    (hp0 := by norm_num) (hp1 := by norm_num) (r := (1 / 2 : ℝ) ^ (l + 1)) (by positivity)
    (fun i => (pow_le_cycle_prob hk hn hl i).1) (fun i => (pow_le_cycle_prob hk hn hl i).2)
    (linY n k α β γ)
    (outcome_readsOnly _ _ α (fun b => β * if b then 1 else 0) (fun e => γ * e) fun _ => 0)
    (abs_linOutcome_le _ α β γ)
    (card_not_disjoint_le (reads (powerCycle n k) id) hloc.reads_card hloc.readers_card)
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_fin, pow_succ]
  push_cast
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp
  ring

/-- **Proposition 2 as printed, when its bracket is not zero.** For fixed `k ≥ 1`, `h = l/(2k)` and
coefficients for which the bracket
`(α + β + γdh)² + (α + β + γd(1 − h))² − 2γh(1 − h)d` is not zero, the variance is `O` of the
printed bound as `n → ∞`. The sequence is indexed by `m`, with `n = m + 2k + 1` units. -/
theorem cycleVar_isBigO_prop2Bound {k l : ℕ} (hk : 1 ≤ k) (hl : l ≤ 2 * k) {α β γ : ℝ}
    (hne : let d : ℝ := 2 * k
      let h : ℝ := (l : ℝ) / (2 * k : ℕ)
      (α + β + γ * d * h) ^ 2 + (α + β + γ * d * (1 - h)) ^ 2 - 2 * γ * h * (1 - h) * d ≠ 0) :
    (fun m : ℕ => cycleVar (m + (2 * k + 1)) k ((l : ℝ) / (2 * k : ℕ)) α β γ)
      =O[atTop] fun m : ℕ =>
        prop2Bound (m + (2 * k + 1)) k (1 / 2) ((l : ℝ) / (2 * k : ℕ)) α β γ := by
  simp only at hne
  set h : ℝ := (l : ℝ) / (2 * k : ℕ) with hh
  set b := (α + β + γ * (2 * k) * h) ^ 2 + (α + β + γ * (2 * k) * (1 - h)) ^ 2
    - 2 * γ * h * (1 - h) * (2 * k) with hb
  set A := 4 * (2 * (k : ℝ) + 1) ^ 2 * (|α| + |β| + |γ|) ^ 2 with hA
  have hb0 : 0 < |b| := abs_pos.mpr hne
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hdh : (2 * (k : ℝ)) * h = l := by rw [hh]; push_cast; field_simp
  refine IsBigO.of_bound (A / |b|) (Eventually.of_forall fun m => ?_)
  have hv0 : 0 ≤ cycleVar (m + (2 * k + 1)) k h α β γ :=
    sum_nonneg fun ω _ => mul_nonneg (FiniteDesign.p_nonneg _ ω) (sq_nonneg _)
  have hn0 : (0 : ℝ) < (m + (2 * k + 1) : ℕ) := by positivity
  rw [Real.norm_of_nonneg hv0]
  refine (cycleVar_le hk (by omega) hl α β γ).trans (le_of_eq ?_)
  unfold prop2Bound
  simp only
  have hq : (0 : ℝ) < 1 / ((m + (2 * k + 1) : ℕ) * (1 / 2) ^ l) := by positivity
  rw [hdh, Real.rpow_natCast, ← hb, Real.norm_eq_abs, abs_mul, abs_of_pos hq, ← hA]
  field_simp

/-! ### Proposition 4 -/

variable {m k : ℕ}

/-- The variance of `clusterCycleHT`. -/
noncomputable def clusterCycleVar (m k : ℕ) (h α β γ : ℝ) : ℝ :=
  (bernUniform (Fin m) (1 / 2) (by norm_num) (by norm_num)).Var (clusterCycleHT m k h α β γ)

/-- A unit's assignment and exposure depend on the coins of at most two clusters. -/
lemma cluster_reads_card (hm : 2 ≤ m) (i : Fin (m * (2 * k + 1))) :
    (reads (powerCycle (m * (2 * k + 1)) k) Fin.divNat i).card ≤ 2 := by
  obtain ⟨q', -, hq'⟩ := cluster_nbrs hm rfl i
  refine (card_le_card fun x hx => ?_).trans (card_le_two (a := i.divNat) (b := q'))
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
  rw [mem_insert, mem_singleton]
  rcases mem_insert.mp hj with rfl | hj
  · exact Or.inl rfl
  · exact hq' j hj

/-- The units within distance `k` of a cluster: at most `4k + 1`. -/
lemma cluster_readers_card {w : ℕ} (hw : w = 2 * k + 1) (q : Fin m) :
    (readers (reads (powerCycle (m * w) k) Fin.divNat) q).card ≤ 4 * k + 1 := by
  have hw0 : 0 < w := by omega
  have ha : w * q.val + w ≤ m * w := by
    calc w * q.val + w = (q.val + 1) * w := by ring
      _ ≤ m * w := Nat.mul_le_mul_right _ q.isLt
  set n := m * w with hn
  set a := w * q.val with hadef
  let φ : Fin n → ℕ := fun i =>
    if i.val + k < a then i.val + k + n - a
    else if a + n ≤ i.val + k then i.val + k - a - n else i.val + k - a
  rw [← card_range (4 * k + 1)]
  refine card_le_card_of_injOn φ (fun i hi => ?_) fun i _ i' _ h => ?_
  · obtain ⟨j, hj, hjq⟩ := mem_image.mp (mem_filter.mp hi).2
    have h1 : j.val / w = q.val := congrArg Fin.val hjq
    have h2 := Nat.div_add_mod j.val w
    have h3 := Nat.mod_lt j.val hw0
    rw [h1, ← hadef] at h2
    have hi' := i.isLt
    have hj' := j.isLt
    have hd : j.val = i.val ∨ (j.val ≤ i.val + k ∧ i.val ≤ j.val + k) ∨ n + i.val ≤ j.val + k
        ∨ n + j.val ≤ i.val + k := by
      rcases mem_insert.mp hj with rfl | hj
      · exact Or.inl rfl
      · simp only [powerCycle, mem_filter, mem_univ, true_and, val_sub_fin] at hj
        obtain ⟨-, h⟩ := hj
        split_ifs at h <;> omega
    have : φ i < 4 * k + 1 := by
      simp only [φ]
      split_ifs <;> omega
    simpa using this
  · have hi := i.isLt
    have hi' := i'.isLt
    simp only [φ] at h
    apply Fin.ext
    split_ifs at h <;> omega

/-- **Proposition 4, corrected.** With `d = 2k`, `h = l/d` and `p = 1/2`, under randomization of
`m ≥ 2` clusters of `d + 1` consecutive nodes,
`Var(τ̂_h) ≤ 4(2d+1)(|α|+|β|+|γ|)²/(n p²)` with `n = m(d + 1)`: of order `d/n`, for every `h`. -/
theorem clusterCycleVar_le (hk : 1 ≤ k) (hm : 2 ≤ m) {l : ℕ} (hl : l ≤ 2 * k) (α β γ : ℝ) :
    clusterCycleVar m k ((l : ℝ) / (2 * k : ℕ)) α β γ
      ≤ 4 * (4 * k + 1) * (|α| + |β| + |γ|) ^ 2 / ((m * (2 * k + 1) : ℕ) * (1 / 2) ^ 2) := by
  have hn : 2 * k + 1 ≤ m * (2 * k + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have : Nonempty (Fin (m * (2 * k + 1))) := ⟨⟨0, by omega⟩⟩
  have hd : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 0 < 2 * k)
  have hh : (l : ℝ) / (2 * k : ℕ) ≤ 1 := by rw [div_le_one hd]; exact_mod_cast hl
  have hloc : IsLocal (powerCycle (m * (2 * k + 1)) k) Fin.divNat 2 (4 * k + 1) :=
    { deg_pos := fun i => by unfold Graph.deg; rw [card_powerCycle_N hn]; omega
      reads_card := cluster_reads_card hm
      readers_card := cluster_readers_card rfl }
  have h := Var_htH_le_of_floor (G := powerCycle (m * (2 * k + 1)) k)
    (c := (Fin.divNat : Fin (m * (2 * k + 1)) → Fin m)) (p := 1 / 2)
    (hp0 := by norm_num) (hp1 := by norm_num) (r := (1 / 2 : ℝ) ^ 2) (by positivity)
    (pow_le_treat hloc (by norm_num) le_rfl (by norm_num) hh)
    (pow_le_ctrl hloc (by norm_num) le_rfl (by norm_num) hh) (clusterY m k α β γ)
    (outcome_readsOnly _ _ α (fun b => β * if b then 1 else 0) (fun e => γ * e) fun _ => 0)
    (abs_linOutcome_le _ α β γ)
    (card_not_disjoint_le (reads (powerCycle (m * (2 * k + 1)) k) Fin.divNat) hloc.reads_card
      hloc.readers_card)
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_fin]
  have hn0 : ((m * (2 * k + 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega)
  field_simp
  push_cast
  ring

/-- **Proposition 4's formula for the variance omits `α`.** For `β = γ = 0` the printed expression
is zero for every `n`, `d`, `p` and `h`, while for `α ≠ 0` the variance is positive for every
`k ≥ 1`, `m ≥ 2` and `h = l/(2k)`. So the variance is not proportional to the expression. -/
theorem prop4_variance_counterexample (hk : 1 ≤ k) (hm : 2 ≤ m) {l : ℕ} (hl : l ≤ 2 * k) {α : ℝ}
    (hα : α ≠ 0) :
    0 < clusterCycleVar m k ((l : ℝ) / (2 * k : ℕ)) α 0 0 ∧
      ∀ (d p h : ℝ) (n : ℕ), prop4Lhs d p h 0 0 n = 0 := by
  refine ⟨?_, fun d p h n => by unfold prop4Lhs; ring⟩
  have hn : 2 * k + 1 ≤ m * (2 * k + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hne : Nonempty (Fin (m * (2 * k + 1))) := ⟨⟨0, by omega⟩⟩
  have hd : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 0 < 2 * k)
  set h : ℝ := (l : ℝ) / (2 * k : ℕ) with hh'
  have hh : h ≤ 1 := by rw [hh', div_le_one hd]; exact_mod_cast hl
  set G := powerCycle (m * (2 * k + 1)) k with hG
  set D := bernUniform (Fin m) (1 / 2) (by norm_num) (by norm_num) with hD
  have hdeg : ∀ i, 0 < G.deg i := fun i => by
    unfold Graph.deg; rw [hG, card_powerCycle_N hn]; omega
  have hpos : ∀ z, 0 < D.p z := fun z => by
    rw [hD, bernUniform_half_p]; positivity
  have hloc : IsLocal G (Fin.divNat : Fin (m * (2 * k + 1)) → Fin m) 2 (4 * k + 1) :=
    { deg_pos := hdeg
      reads_card := cluster_reads_card hm
      readers_card := cluster_readers_card rfl }
  have hπ1 : ∀ i, 0 < expProb D (coinAssign Fin.divNat) (treatEvt G h) i := fun i =>
    lt_of_lt_of_le (by norm_num) (pow_le_treat hloc (q := 1 / 2) (by norm_num) le_rfl
      (by norm_num) hh i)
  have hπ0 : ∀ i, 0 < expProb D (coinAssign Fin.divNat) (ctrlEvt G h) i := fun i =>
    lt_of_lt_of_le (by norm_num) (pow_le_ctrl hloc (q := 1 / 2) (by norm_num) le_rfl
      (by norm_num) hh i)
  have hY : ∀ i z, clusterY m k α 0 0 i z = α := fun i z => by
    unfold clusterY linOutcome; ring
  have hN : (0 : ℝ) < 1 / (Fintype.card (Fin (m * (2 * k + 1))) : ℝ) := by
    have : (0 : ℝ) < Fintype.card (Fin (m * (2 * k + 1))) := by exact_mod_cast Fintype.card_pos
    positivity
  have hval1 : clusterCycleHT m k h α 0 0 (fun _ => true)
      = (1 / (Fintype.card (Fin (m * (2 * k + 1))) : ℝ)
        * ∑ i, 1 / expProb D (coinAssign Fin.divNat) (treatEvt G h) i) * α := by
    unfold clusterCycleHT htH htExp
    rw [mul_assoc, sum_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have t : treatEvt G h i (coinAssign Fin.divNat fun _ => true) :=
      ⟨rfl, hh.trans (expo_all_true G (hdeg i)).ge⟩
    have c : ¬ ctrlEvt G h i (coinAssign Fin.divNat fun _ => true) := fun h =>
      absurd h.1 (by simp [coinAssign])
    simp only [expInd, FiniteDesign.ind]
    rw [ite_eq_left t, ite_eq_right c, hY, zero_div, sub_zero]
  have hval0 : clusterCycleHT m k h α 0 0 (fun _ => false)
      = -((1 / (Fintype.card (Fin (m * (2 * k + 1))) : ℝ)
        * ∑ i, 1 / expProb D (coinAssign Fin.divNat) (ctrlEvt G h) i) * α) := by
    unfold clusterCycleHT htH htExp
    rw [mul_assoc, sum_mul, ← mul_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have c : ctrlEvt G h i (coinAssign Fin.divNat fun _ => false) :=
      ⟨rfl, (expo_all_false G i).le.trans (sub_nonneg.mpr hh)⟩
    have t : ¬ treatEvt G h i (coinAssign Fin.divNat fun _ => false) := fun h =>
      absurd h.1 (by simp [coinAssign])
    simp only [expInd, FiniteDesign.ind]
    rw [ite_eq_left c, ite_eq_right t, hY]
    ring
  have s1 := mul_pos hN (sum_pos (fun i _ => one_div_pos.mpr (hπ1 i)) univ_nonempty)
  have s0 := mul_pos hN (sum_pos (fun i _ => one_div_pos.mpr (hπ0 i)) univ_nonempty)
  refine Var_pos_of_ne D _ (hpos fun _ => true) (hpos fun _ => false) ?_
  rw [hval1, hval0]
  intro e
  have e' : (1 / (Fintype.card (Fin (m * (2 * k + 1))) : ℝ)
        * ∑ i, 1 / expProb D (coinAssign Fin.divNat) (treatEvt G h) i
      + 1 / (Fintype.card (Fin (m * (2 * k + 1))) : ℝ)
        * ∑ i, 1 / expProb D (coinAssign Fin.divNat) (ctrlEvt G h) i) * α = 0 := by
    linear_combination e
  rcases mul_eq_zero.mp e' with e' | e'
  · linarith
  · exact hα e'

/-- **The display of Proposition 4 away from its edge cases.** For `d ≥ 0`, `p > 0`, `0 < h ≤ 1` and
`β ≠ 0`, the two sides of the display are of the same order as `n → ∞`, unless `h = 1` and
`γ = −β`, when the left side is zero. The other parameters are fixed: both sides are constants times
`1/n`, and the statement says nothing about the dependence on `d`. -/
theorem prop4_display_isTheta {d p h β γ : ℝ} (hd : 0 ≤ d) (hp : 0 < p) (h0 : 0 < h) (h1 : h ≤ 1)
    (hβ : β ≠ 0) (hne : ¬ (h = 1 ∧ γ = -β)) : prop4Lhs d p h β γ =Θ[atTop] prop4Rhs p h β := by
  have hbr : (β + γ * h) ^ 2 + (γ * (1 - h)) ^ 2 ≠ 0 := by
    intro e
    have e1 : β + γ * h = 0 := by nlinarith [sq_nonneg (β + γ * h), sq_nonneg (γ * (1 - h))]
    have e2 : γ * (1 - h) = 0 := by nlinarith [sq_nonneg (β + γ * h), sq_nonneg (γ * (1 - h))]
    rcases mul_eq_zero.mp e2 with e3 | e3
    · rw [e3, zero_mul, add_zero] at e1; exact hβ e1
    · have h1' : h = 1 := by linarith
      rw [h1', mul_one] at e1
      exact hne ⟨h1', by linarith⟩
  have hc : 1 / p ^ 2 * (3 * d + 1 - 2 * d * h) * ((β + γ * h) ^ 2 + (γ * (1 - h)) ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) (by nlinarith)) hbr
  have hc' : β ^ 2 * h ^ 2 / p ^ (2 * h) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hβ) (by positivity)) (Real.rpow_pos_of_pos hp _).ne'
  have e1 : prop4Lhs d p h β γ = fun n : ℕ =>
      1 / p ^ 2 * (3 * d + 1 - 2 * d * h) * ((β + γ * h) ^ 2 + (γ * (1 - h)) ^ 2)
        * (n : ℝ)⁻¹ := by
    funext n
    unfold prop4Lhs
    rw [one_div_mul_eq_div, one_div_mul_eq_div]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have e2 : prop4Rhs p h β = fun n : ℕ => β ^ 2 * h ^ 2 / p ^ (2 * h) * (n : ℝ)⁻¹ := by
    funext n
    unfold prop4Rhs
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [e1, e2, isTheta_const_mul_left hc, isTheta_const_mul_right hc']
  exact isTheta_refl _ _

end TMB

end Papers.arxiv_2405_15887
