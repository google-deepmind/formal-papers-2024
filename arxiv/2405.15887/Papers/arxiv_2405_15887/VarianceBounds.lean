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

public import Papers.arxiv_2405_15887.LocalDesign

/-!
# The variance terms are of order `1/n`, and the bias of `τ̂_h`

## Main results

* `Var_htH_le`: `Var(τ̂_h) ≤ s L (B/q^s)² / n`.
* `abs_varEst_le`: `|v̂(τ̂_h)| ≤ 8 s L (B/q^s)² / n`, for every assignment.
* `bias_outcome`: the bias of `τ̂_h` depends only on the exposure effect `f`.
* `bias_linear`: for `f(e) = γe` the bias is `−γ E W_h`, with `W_h` the weight of the bias signal.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased Statistics.DesignBased

namespace TMB

variable {U C : Type*} [DecidableEq U] [DecidableEq C] [Fintype U] [Fintype C]
  {G : Graph U} {c : U → C} {s L : ℕ} {p q : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}

/-! ### Elementary bounds -/

lemma div_mem_of_floor {I π r : ℝ} (hI : 0 ≤ I ∧ I ≤ 1) (hr : 0 < r) (hπ : r ≤ π) :
    0 ≤ I / π ∧ I / π ≤ r⁻¹ := by
  have hπ0 := hr.trans_le hπ
  refine ⟨div_nonneg hI.1 hπ0.le, ?_⟩
  rw [div_eq_mul_inv]
  calc I * π⁻¹ ≤ 1 * r⁻¹ :=
        mul_le_mul hI.2 (inv_anti₀ hr hπ) (by positivity) zero_le_one
    _ = r⁻¹ := one_mul _

lemma diag_term_le {I Y π r B n : ℝ} (hI : 0 ≤ I ∧ I ≤ 1) (hY : |Y| ≤ B) (hr : 0 < r)
    (hr1 : r ≤ 1) (hπ : r ≤ π) :
    |I * Y ^ 2 / (n ^ 2 * π) * (1 / π - 1)| ≤ (B / r) ^ 2 / n ^ 2 := by
  have hπ0 := hr.trans_le hπ
  have h1 := div_mem_of_floor hI hr hπ
  have hR : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr1
  have h2 : |1 / π - 1| ≤ r⁻¹ := by
    have h3 := div_mem_of_floor (I := 1) ⟨zero_le_one, le_rfl⟩ hr hπ
    rw [abs_le]; constructor <;> linarith [h3.1, h3.2]
  have hY2 : Y ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.mp hY).1 (abs_le.mp hY).2
  have e : I * Y ^ 2 / (n ^ 2 * π) * (1 / π - 1) = (I / π) * (1 / π - 1) * Y ^ 2 / n ^ 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_div, mul_comm π]
    ring
  rw [e, abs_div, abs_mul, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg (sq_nonneg Y),
    abs_of_nonneg (sq_nonneg n)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg n)
  calc I / π * |1 / π - 1| * Y ^ 2 ≤ r⁻¹ * r⁻¹ * B ^ 2 := by
        gcongr
        exact h1.2
    _ = (B / r) ^ 2 := by rw [div_pow, div_eq_mul_inv, ← inv_pow]; ring

/-- The common bound on a cross term of two units. -/
lemma cross_term_le {I J Y Z π π' ρ r B : ℝ} (hI : 0 ≤ I ∧ I ≤ 1) (hJ : 0 ≤ J ∧ J ≤ 1)
    (hY : |Y| ≤ B) (hZ : |Z| ≤ B) (hr : 0 < r) (hπ : r ≤ π) (hπ' : r ≤ π') (hρ : r ^ 2 ≤ ρ) :
    |I * J * Y * Z * (1 / (π * π') - 1 / ρ)| ≤ (B / r) ^ 2 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hY
  have h1 : 0 ≤ 1 / (π * π') ∧ 1 / (π * π') ≤ (r ^ 2)⁻¹ :=
    div_mem_of_floor ⟨zero_le_one, le_rfl⟩ (by positivity)
      (by rw [sq]; exact mul_le_mul hπ hπ' hr.le (hr.trans_le hπ).le)
  have h2 : 0 ≤ 1 / ρ ∧ 1 / ρ ≤ (r ^ 2)⁻¹ :=
    div_mem_of_floor ⟨zero_le_one, le_rfl⟩ (by positivity) hρ
  have h3 : |1 / (π * π') - 1 / ρ| ≤ (r ^ 2)⁻¹ := by
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hI.1, abs_of_nonneg hJ.1]
  calc I * J * |Y| * |Z| * |1 / (π * π') - 1 / ρ| ≤ 1 * 1 * B * B * (r ^ 2)⁻¹ := by
        have := hI.1; have := hJ.1
        gcongr
        exacts [hI.2, hJ.2]
    _ = (B / r) ^ 2 := by rw [div_pow, div_eq_mul_inv]; ring

omit [Fintype C] in
/-- A double sum whose terms vanish for units that read disjoint coins. -/
lemma abs_double_sum_le {K : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ i, (univ.filter fun j => ¬ Disjoint (reads G c i) (reads G c j)).card ≤ K)
    (P : U → Finset U) (F : U → U → ℝ)
    (h0 : ∀ i, ∀ j ∈ P i, Disjoint (reads G c i) (reads G c j) → F i j = 0)
    (h1 : ∀ i, ∀ j ∈ P i, ¬ Disjoint (reads G c i) (reads G c j) → |F i j| ≤ M) :
    |∑ i, ∑ j ∈ P i, F i j| ≤ Fintype.card U * (K * M) := by
  classical
  have hrow : ∀ i, |∑ j ∈ P i, F i j| ≤ K * M := by
    intro i
    calc |∑ j ∈ P i, F i j| ≤ ∑ j ∈ P i, |F i j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ P i, if ¬ Disjoint (reads G c i) (reads G c j) then M else 0 := by
          refine sum_le_sum fun j hj => ?_
          split_ifs with hd
          · rw [h0 i j hj hd, abs_zero]
          · exact h1 i j hj hd
      _ ≤ ∑ j, if ¬ Disjoint (reads G c i) (reads G c j) then M else 0 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by
            split_ifs <;> [exact le_rfl; exact hM]
      _ = (univ.filter fun j => ¬ Disjoint (reads G c i) (reads G c j)).card * M := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ K * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hK i) hM
  calc |∑ i, ∑ j ∈ P i, F i j| ≤ ∑ i, |∑ j ∈ P i, F i j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : U, (K : ℝ) * M := sum_le_sum fun i _ => hrow i
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-! ### The variance of `τ̂_h` -/

/-- **The variance of `τ̂_h` is of order `1/n`.** Under Bernoulli(`p`) coins with `q ≤ p ≤ 1 − q`,
outcomes bounded by `B` that depend on the coins a unit reads, and `h ≤ 1`,
`Var(τ̂_h) ≤ s L (B/q^s)² / n`. -/
theorem Var_htH_le [Nonempty U] (hG : IsLocal G c s L) (hq0 : 0 < q) (hqp : q ≤ p)
    (hqp' : q ≤ 1 - p) {h : ℝ} (hh : h ≤ 1) (μ : U → (U → Bool) → ℝ) {B : ℝ}
    (hμ : ∀ i, ReadsOnly (reads G c i) fun ω => μ i (coinAssign c ω)) (hB : ∀ i z, |μ i z| ≤ B) :
    (bernUniform C p hp0 hp1).Var (htH (bernUniform C p hp0 hp1) (coinAssign c) G h μ)
      ≤ (s * L : ℕ) * (B / q ^ s) ^ 2 / Fintype.card U := by
  set D := bernUniform C p hp0 hp1 with hD
  have hr : 0 < q ^ s := by positivity
  refine Var_avg_le (reads G c) (fun _ => coinDesign p hp0 hp1)
    (fun i ω => (expInd (coinAssign c) (treatEvt G h) i ω
        / expProb D (coinAssign c) (treatEvt G h) i
      - expInd (coinAssign c) (ctrlEvt G h) i ω / expProb D (coinAssign c) (ctrlEvt G h) i)
        * μ i (coinAssign c ω)) (fun i ω ω' hω => ?_) (fun i => ?_)
    (card_not_disjoint_le (reads G c) hG.reads_card hG.readers_card)
  · have h1 := treatEvt_readsOnly G c h i ω ω' hω
    have h2 := ctrlEvt_readsOnly G c h i ω ω' hω
    have h3 := hμ i ω ω' hω
    simp only at h1 h2 h3
    simp only [expInd, FiniteDesign.ind, h1, h2, h3]
  · have hbound : ∀ ω, ((expInd (coinAssign c) (treatEvt G h) i ω
        / expProb D (coinAssign c) (treatEvt G h) i
        - expInd (coinAssign c) (ctrlEvt G h) i ω / expProb D (coinAssign c) (ctrlEvt G h) i)
        * μ i (coinAssign c ω)) ^ 2 ≤ (B / q ^ s) ^ 2 := by
      intro ω
      have h1 := div_mem_of_floor (expInd_mem (coinAssign c) (treatEvt G h) i ω) hr
        (pow_le_treat (hp0 := hp0) (hp1 := hp1) hG hq0 hqp hqp' hh i)
      have h2 := div_mem_of_floor (expInd_mem (coinAssign c) (ctrlEvt G h) i ω) hr
        (pow_le_ctrl (hp0 := hp0) (hp1 := hp1) hG hq0 hqp hqp' hh i)
      have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB i (coinAssign c ω))
      rw [sq_le_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ B / q ^ s),
        div_eq_inv_mul B]
      refine mul_le_mul ?_ (hB i _) (abs_nonneg _) (by positivity)
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    calc _ ≤ (prodDesign fun _ : C => coinDesign p hp0 hp1).E fun _ => (B / q ^ s) ^ 2 :=
          FiniteDesign.E_mono _ hbound
      _ = _ := E_const _ _

/-! ### The variance estimator -/

/-- **`v̂(τ̂_h)` is of order `1/n` for every assignment.** Under the hypotheses of `Var_htH_le`,
`|v̂(τ̂_h)| ≤ 8 s L (B/q^s)² / n` whatever the realized assignment. -/
theorem abs_varEst_le [Nonempty U] (hG : IsLocal G c s L) (hq0 : 0 < q) (hqp : q ≤ p)
    (hqp' : q ≤ 1 - p) {h : ℝ} (hh : h ≤ 1) (μ : U → (U → Bool) → ℝ) {B : ℝ}
    (hB : ∀ i z, |μ i z| ≤ B) (ω : C → Bool) :
    |varEst (bernUniform C p hp0 hp1) (coinAssign c) G h μ ω|
      ≤ 8 * (s * L : ℕ) * (B / q ^ s) ^ 2 / Fintype.card U := by
  set D := bernUniform C p hp0 hp1 with hD
  set n : ℝ := (Fintype.card U : ℝ) with hndef
  have hn : 0 < n := by simp only [hndef]; exact_mod_cast Fintype.card_pos
  have hq1 : q ≤ 1 := by linarith
  have hr : 0 < q ^ s := by positivity
  have hr1 : q ^ s ≤ 1 := pow_le_one₀ hq0.le hq1
  set M := (B / q ^ s) ^ 2 with hMdef
  have hM : 0 ≤ M := sq_nonneg _
  have hK := card_not_disjoint_le (reads G c) hG.reads_card hG.readers_card
  have hK1 : (1 : ℝ) ≤ (s * L : ℕ) := by
    obtain ⟨i⟩ := ‹Nonempty U›
    have : 0 < (univ.filter fun j => ¬ Disjoint (reads G c i) (reads G c j)).card :=
      card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, fun hd =>
        (reads_nonempty G c i).ne_empty (disjoint_self.mp hd)⟩⟩
    exact_mod_cast this.trans_le (hK i)
  have hT := fun i => pow_le_treat (hp0 := hp0) (hp1 := hp1) hG hq0 hqp hqp' hh i
  have hC := fun i => pow_le_ctrl (hp0 := hp0) (hp1 := hp1) hG hq0 hqp hqp' hh i
  have rT := treatEvt_readsOnly G c h
  have rC := ctrlEvt_readsOnly G c h
  have allT : ∀ i, treatEvt G h i (coinAssign c fun _ => true) := fun i =>
    ⟨rfl, by change h ≤ expo G (fun _ => true) i; rwa [expo_all_true G (hG.deg_pos i)]⟩
  have allC : ∀ i, ctrlEvt G h i (coinAssign c fun _ => false) := fun i =>
    ⟨rfl, by change expo G (fun _ => false) i ≤ 1 - h; rw [expo_all_false]; linarith⟩
  have h11 : ∀ i j, (q ^ s) ^ 2 ≤ jointProb D (coinAssign c) (treatEvt G h) (treatEvt G h) i j :=
    fun i j => by
      rw [← pow_mul, mul_comm]
      exact jointProb_floor hG hq0 hqp hqp' rT rT (fun _ => true) (allT i) (allT j)
  have h00 : ∀ i j, (q ^ s) ^ 2 ≤ jointProb D (coinAssign c) (ctrlEvt G h) (ctrlEvt G h) i j :=
    fun i j => by
      rw [← pow_mul, mul_comm]
      exact jointProb_floor hG hq0 hqp hqp' rC rC (fun _ => false) (allC i) (allC j)
  have h10 : ∀ i j, 0 < jointProb D (coinAssign c) (treatEvt G h) (ctrlEvt G h) i j →
      (q ^ s) ^ 2 ≤ jointProb D (coinAssign c) (treatEvt G h) (ctrlEvt G h) i j := by
    intro i j hpos
    have : ∃ ω₀, treatEvt G h i (coinAssign c ω₀) ∧ ctrlEvt G h j (coinAssign c ω₀) := by
      by_contra hne
      push Not at hne
      refine hpos.ne' ?_
      unfold jointProb FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
      exact sum_eq_zero fun ω _ => by
        rw [ite_eq_right (fun hx => hne ω hx.1 hx.2), mul_zero]
    obtain ⟨ω₀, h1, h2⟩ := this
    rw [← pow_mul, mul_comm]
    exact jointProb_floor hG hq0 hqp hqp' rT rC ω₀ h1 h2
  -- rewrite of the off-diagonal terms
  have hoff : ∀ {I J Y Z π π' ρ : ℝ}, 0 < ρ →
      I * J * Y * Z / (n ^ 2 * ρ) * (ρ / (π * π') - 1)
        = I * J * Y * Z * (1 / (π * π') - 1 / ρ) / n ^ 2 := by
    intro I J Y Z π π' ρ hρ
    have : ρ / (π * π') = ρ * (1 / (π * π')) := by ring
    rw [this]
    field_simp
  have hr2 : 0 < (q ^ s) ^ 2 := by positivity
  unfold varEst
  simp only
  -- the six sums
  have t1 : |∑ i, expInd (coinAssign c) (treatEvt G h) i ω * μ i (coinAssign c ω) ^ 2 /
      (n ^ 2 * expProb D (coinAssign c) (treatEvt G h) i)
        * (1 / expProb D (coinAssign c) (treatEvt G h) i - 1)| ≤ n * (M / n ^ 2) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
      diag_term_le (expInd_mem _ _ i ω) (hB i _) hr hr1 (hT i)).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  have t3 : |∑ i, expInd (coinAssign c) (ctrlEvt G h) i ω * μ i (coinAssign c ω) ^ 2 /
      (n ^ 2 * expProb D (coinAssign c) (ctrlEvt G h) i)
        * (1 / expProb D (coinAssign c) (ctrlEvt G h) i - 1)| ≤ n * (M / n ^ 2) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
      diag_term_le (expInd_mem _ _ i ω) (hB i _) hr hr1 (hC i)).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  have hM2 : 0 ≤ M / n ^ 2 := by positivity
  have t2 := abs_double_sum_le (M := M / n ^ 2) hM2 hK (fun i => univ.filter (· ≠ i))
    (fun i j => expInd (coinAssign c) (treatEvt G h) i ω * expInd (coinAssign c) (treatEvt G h) j ω
      * μ i (coinAssign c ω) * μ j (coinAssign c ω)
      / (n ^ 2 * jointProb D (coinAssign c) (treatEvt G h) (treatEvt G h) i j)
      * (jointProb D (coinAssign c) (treatEvt G h) (treatEvt G h) i j
        / (expProb D (coinAssign c) (treatEvt G h) i * expProb D (coinAssign c) (treatEvt G h) j)
          - 1))
    (fun i j _ hd => by
      rw [jointProb_of_disjoint rT rT hd, div_self (mul_pos (hr.trans_le (hT i))
        (hr.trans_le (hT j))).ne', sub_self, mul_zero])
    (fun i j _ _ => by
      rw [hoff (hr2.trans_le (h11 i j)), abs_div, abs_of_pos (by positivity : 0 < n ^ 2)]
      exact div_le_div_of_nonneg_right (cross_term_le (expInd_mem _ _ i ω) (expInd_mem _ _ j ω)
        (hB i _) (hB j _) hr (hT i) (hT j) (h11 i j)) (by positivity))
  have t4 := abs_double_sum_le (M := M / n ^ 2) hM2 hK (fun i => univ.filter (· ≠ i))
    (fun i j => expInd (coinAssign c) (ctrlEvt G h) i ω * expInd (coinAssign c) (ctrlEvt G h) j ω
      * μ i (coinAssign c ω) * μ j (coinAssign c ω)
      / (n ^ 2 * jointProb D (coinAssign c) (ctrlEvt G h) (ctrlEvt G h) i j)
      * (jointProb D (coinAssign c) (ctrlEvt G h) (ctrlEvt G h) i j
        / (expProb D (coinAssign c) (ctrlEvt G h) i * expProb D (coinAssign c) (ctrlEvt G h) j)
          - 1))
    (fun i j _ hd => by
      rw [jointProb_of_disjoint rC rC hd, div_self (mul_pos (hr.trans_le (hC i))
        (hr.trans_le (hC j))).ne', sub_self, mul_zero])
    (fun i j _ _ => by
      rw [hoff (hr2.trans_le (h00 i j)), abs_div, abs_of_pos (by positivity : 0 < n ^ 2)]
      exact div_le_div_of_nonneg_right (cross_term_le (expInd_mem _ _ i ω) (expInd_mem _ _ j ω)
        (hB i _) (hB j _) hr (hC i) (hC j) (h00 i j)) (by positivity))
  have t5 := abs_double_sum_le hM hK
    (fun i => univ.filter fun j =>
      0 < jointProb D (coinAssign c) (treatEvt G h) (ctrlEvt G h) i j)
    (fun i j => expInd (coinAssign c) (treatEvt G h) i ω * expInd (coinAssign c) (ctrlEvt G h) j ω
      * μ i (coinAssign c ω) * μ j (coinAssign c ω)
      * (1 / (expProb D (coinAssign c) (treatEvt G h) i * expProb D (coinAssign c) (ctrlEvt G h) j)
        - 1 / jointProb D (coinAssign c) (treatEvt G h) (ctrlEvt G h) i j))
    (fun i j _ hd => by rw [jointProb_of_disjoint rT rC hd, sub_self, mul_zero])
    (fun i j hj _ => cross_term_le (expInd_mem _ _ i ω) (expInd_mem _ _ j ω)
        (hB i _) (hB j _) hr (hT i) (hC j) (h10 i j (mem_filter.mp hj).2))
  have t6 := abs_double_sum_le hM hK
    (fun i => univ.filter fun j =>
      jointProb D (coinAssign c) (treatEvt G h) (ctrlEvt G h) i j = 0)
    (fun i j => expInd (coinAssign c) (treatEvt G h) i ω * μ i (coinAssign c ω) ^ 2
        / (2 * expProb D (coinAssign c) (treatEvt G h) i)
      + expInd (coinAssign c) (ctrlEvt G h) j ω * μ j (coinAssign c ω) ^ 2
        / (2 * expProb D (coinAssign c) (ctrlEvt G h) j))
    (fun i j hj hd => absurd (mem_filter.mp hj).2 (by
      rw [jointProb_of_disjoint rT rC hd]
      exact (mul_pos (hr.trans_le (hT i)) (hr.trans_le (hC j))).ne'))
    (fun i j _ _ => by
      have half : ∀ {I Y π : ℝ}, 0 ≤ I ∧ I ≤ 1 → |Y| ≤ B → q ^ s ≤ π →
          0 ≤ I * Y ^ 2 / (2 * π) ∧ I * Y ^ 2 / (2 * π) ≤ M / 2 := by
        intro I Y π hI hY hπ
        have h1 := div_mem_of_floor hI hr hπ
        have hY2 : Y ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.mp hY).1 (abs_le.mp hY).2
        have e : I * Y ^ 2 / (2 * π) = (I / π) * Y ^ 2 / 2 := by
          have := hr.trans_le hπ
          field_simp
        rw [e]
        have hR : 1 ≤ (q ^ s)⁻¹ := (one_le_inv₀ hr).mpr hr1
        refine ⟨by have := h1.1; positivity, div_le_div_of_nonneg_right ?_ (by norm_num)⟩
        calc I / π * Y ^ 2 ≤ (q ^ s)⁻¹ * B ^ 2 :=
              mul_le_mul h1.2 hY2 (sq_nonneg _) (by positivity)
          _ ≤ (q ^ s)⁻¹ * ((q ^ s)⁻¹ * B ^ 2) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hR) (by positivity)
          _ = M := by rw [hMdef, div_pow, div_eq_mul_inv, ← inv_pow]; ring
      have a1 := half (expInd_mem (coinAssign c) (treatEvt G h) i ω) (hB i (coinAssign c ω)) (hT i)
      have a2 := half (expInd_mem (coinAssign c) (ctrlEvt G h) j ω) (hB j (coinAssign c ω)) (hC j)
      rw [abs_of_nonneg (add_nonneg a1.1 a2.1)]
      linarith [a1.2, a2.2])
  set K : ℝ := ((s * L : ℕ) : ℝ) with hKdef
  rw [← hndef] at t2 t4 t5 t6
  have h2n : 0 ≤ 2 / n ^ 2 := by positivity
  have t5' := mul_le_mul_of_nonneg_left t5 h2n
  have t6' := mul_le_mul_of_nonneg_left t6 h2n
  have hsum : ∀ {x1 x2 x3 x4 x5 x6 : ℝ}, |x1| ≤ n * (M / n ^ 2) → |x2| ≤ n * (K * (M / n ^ 2)) →
      |x3| ≤ n * (M / n ^ 2) → |x4| ≤ n * (K * (M / n ^ 2)) →
      2 / n ^ 2 * |x5| ≤ 2 / n ^ 2 * (n * (K * M)) → 2 / n ^ 2 * |x6| ≤ 2 / n ^ 2 * (n * (K * M)) →
      |x1 + x2 + x3 + x4 - 2 / n ^ 2 * x5 + 2 / n ^ 2 * x6| ≤ 8 * K * M / n := by
    intro x1 x2 x3 x4 x5 x6 h1 h2 h3 h4 h5 h6
    have e1 : n * (M / n ^ 2) = M / n := by field_simp
    have e2 : n * (K * (M / n ^ 2)) = K * (M / n) := by field_simp
    have e3 : 2 / n ^ 2 * (n * (K * M)) = 2 * (K * (M / n)) := by field_simp
    have e4 : 8 * K * M / n = 8 * (K * (M / n)) := by ring
    rw [e1] at h1 h3
    rw [e2] at h2 h4
    rw [e3] at h5 h6
    rw [e4]
    have h5' : |2 / n ^ 2 * x5| ≤ 2 * (K * (M / n)) := by rwa [abs_mul, abs_of_nonneg h2n]
    have h6' : |2 / n ^ 2 * x6| ≤ 2 * (K * (M / n)) := by rwa [abs_mul, abs_of_nonneg h2n]
    clear h5 h6
    have hMn : M / n ≤ K * (M / n) := le_mul_of_one_le_left (by positivity) hK1
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5'.1, h5'.2,
      h6'.1, h6'.2]
  exact hsum t1 t2 t3 t4 t5' t6'

/-! ### The bias of `τ̂_h` -/

section Bias

variable {Ω : Type*} [Fintype Ω]

/-- **The bias of `τ̂_h` depends only on the exposure effect.** For the outcomes
`α + g(zᵢ) + f(eᵢ) + εᵢ`, positive exposure probabilities and no isolated unit, the bias is
`(1/n)∑ᵢ (E[f(eᵢ); treated event]/π¹ᵢ − E[f(eᵢ); control event]/π⁰ᵢ − (f(1) − f(0)))`. -/
theorem bias_outcome (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : Graph U)
    (hdeg : ∀ i, 0 < G.deg i) (h : ℝ) (hπ1 : ∀ i, expProb D a (treatEvt G h) i ≠ 0)
    (hπ0 : ∀ i, expProb D a (ctrlEvt G h) i ≠ 0) (α : ℝ) (g : Bool → ℝ) (f : ℝ → ℝ) (ε : U → ℝ) :
    D.E (htH D a G h (outcome G α g f ε)) - ate (outcome G α g f ε)
      = avg fun i =>
        D.E (fun ω => expInd a (treatEvt G h) i ω * f (expo G (a ω) i))
            / expProb D a (treatEvt G h) i
          - D.E (fun ω => expInd a (ctrlEvt G h) i ω * f (expo G (a ω) i))
            / expProb D a (ctrlEvt G h) i - (f 1 - f 0) := by
  unfold htH ate gate avg
  rw [E_htExp_eq, ← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have e1 : D.E (fun ω => expInd a (treatEvt G h) i ω * outcome G α g f ε i (a ω))
      = (α + g true + ε i) * expProb D a (treatEvt G h) i
        + D.E (fun ω => expInd a (treatEvt G h) i ω * f (expo G (a ω) i)) := by
    unfold expProb FiniteDesign.Pr
    rw [← D.E_const_mul, ← D.E_add]
    congr 1
    funext ω
    simp only [expInd, FiniteDesign.ind, outcome]
    by_cases hA : treatEvt G h i (a ω)
    · rw [ite_eq_left hA, hA.1]; ring
    · rw [ite_eq_right hA]; ring
  have e0 : D.E (fun ω => expInd a (ctrlEvt G h) i ω * outcome G α g f ε i (a ω))
      = (α + g false + ε i) * expProb D a (ctrlEvt G h) i
        + D.E (fun ω => expInd a (ctrlEvt G h) i ω * f (expo G (a ω) i)) := by
    unfold expProb FiniteDesign.Pr
    rw [← D.E_const_mul, ← D.E_add]
    congr 1
    funext ω
    simp only [expInd, FiniteDesign.ind, outcome]
    by_cases hA : ctrlEvt G h i (a ω)
    · rw [ite_eq_left hA, hA.1]; ring
    · rw [ite_eq_right hA]; ring
  rw [e1, e0, add_div, add_div, mul_div_cancel_right₀ _ (hπ1 i), mul_div_cancel_right₀ _ (hπ0 i)]
  simp only [outcome, expo_all_true G (hdeg i), expo_all_false]
  ring

/-- **The bias for a linear exposure effect.** For `f(e) = γe` the bias of `τ̂_h` is `−γ E W_h`,
where `γ̂ W_h` is the paper's absolute bias signal. -/
theorem bias_linear (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : Graph U)
    (hdeg : ∀ i, 0 < G.deg i) (h : ℝ) (hπ1 : ∀ i, expProb D a (treatEvt G h) i ≠ 0)
    (hπ0 : ∀ i, expProb D a (ctrlEvt G h) i ≠ 0) (α : ℝ) (g : Bool → ℝ) (γ : ℝ) (ε : U → ℝ) :
    D.E (htH D a G h (outcome G α g (fun e => γ * e) ε)) - ate (outcome G α g (fun e => γ * e) ε)
      = -(γ * D.E (biasWeight D a G h)) := by
  rw [bias_outcome D a G hdeg h hπ1 hπ0]
  unfold biasWeight avg
  rw [D.E_const_mul, D.E_sum, mul_left_comm, ← mul_neg]
  congr 1
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e1 : D.E (fun ω => expInd a (treatEvt G h) i ω * (γ * expo G (a ω) i))
      = γ * D.E (fun ω => expo G (a ω) i * expInd a (treatEvt G h) i ω) := by
    rw [← D.E_const_mul]; congr 1; funext ω; ring
  have e0 : D.E (fun ω => expInd a (ctrlEvt G h) i ω * (γ * expo G (a ω) i))
      = γ * D.E (fun ω => expo G (a ω) i * expInd a (ctrlEvt G h) i ω) := by
    rw [← D.E_const_mul]; congr 1; funext ω; ring
  have e2 : D.E (fun ω => (1 - expo G (a ω) i) * expInd a (treatEvt G h) i ω
        / expProb D a (treatEvt G h) i
      + expo G (a ω) i * expInd a (ctrlEvt G h) i ω / expProb D a (ctrlEvt G h) i)
      = 1 - D.E (fun ω => expo G (a ω) i * expInd a (treatEvt G h) i ω)
          / expProb D a (treatEvt G h) i
        + D.E (fun ω => expo G (a ω) i * expInd a (ctrlEvt G h) i ω)
          / expProb D a (ctrlEvt G h) i := by
    have h1 : D.E (expInd a (treatEvt G h) i) * (expProb D a (treatEvt G h) i)⁻¹ = 1 :=
      mul_inv_cancel₀ (hπ1 i)
    have hf : (fun ω => (1 - expo G (a ω) i) * expInd a (treatEvt G h) i ω
          / expProb D a (treatEvt G h) i
        + expo G (a ω) i * expInd a (ctrlEvt G h) i ω / expProb D a (ctrlEvt G h) i)
        = fun ω => (expInd a (treatEvt G h) i ω * (expProb D a (treatEvt G h) i)⁻¹
          - expo G (a ω) i * expInd a (treatEvt G h) i ω * (expProb D a (treatEvt G h) i)⁻¹)
          + expo G (a ω) i * expInd a (ctrlEvt G h) i ω * (expProb D a (ctrlEvt G h) i)⁻¹ := by
      funext ω; ring
    rw [hf, D.E_add, D.E_sub, D.E_mul_const, D.E_mul_const, D.E_mul_const, h1]
    ring
  beta_reduce
  rw [e1, e0, e2]
  ring

end Bias

end TMB

end Papers.arxiv_2405_15887
