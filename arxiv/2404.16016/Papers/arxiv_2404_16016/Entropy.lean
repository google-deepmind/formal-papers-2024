module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Jacob Fox, Xiaoyu He, Dhruv
   Mubayi, Huy Tuan Pham, Andrew Suk, Jacques Verstraëte, "A question of Erdős and Graham on
   Egyptian fractions", arXiv:2404.16016 (v2), https://arxiv.org/abs/2404.16016. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16016.Defs
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting Through Entropy (Section 2)

Formalization of Section 2 of `arXiv:2404.16016v2`:

* `lem_B_E`: non-i.i.d. Berry–Esseen inequality (Lemma 3), proved from `PaperLib`'s
  `ProbabilityTheory.sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_div`.
* `lem_opt_dis_unique`: existence and uniqueness of the Lagrange parameter `c_{x,n} > 0`
  satisfying `∑_{m=1}^n p_m / m = x` for `0 < x < (1 / 2) ∑_{m=1}^n 1 / m` (Lemma 2).
* `lem_opt_dis_max`: optimality of `P(x)` maximizing `∑_{m=1}^n h(p_m)` subject to
  `∑_{m=1}^n p_m / m ≤ x` (Lemma 2).
* `lem_main_ent_upper`: upper bound `egyptianCountLe n x ≤ 2 ^ optEnt c n` (Lemma 1).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2404_16016

/-- **Lemma 3 (`lem:B-E`)**: Berry–Esseen bound for independent centered random variables,
derived from `PaperLib`'s
`ProbabilityTheory.sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_div` with `C = 27`. -/
theorem lem_B_E {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : ℕ → Ω → ℝ} (hX : ∀ j < n, AEMeasurable (X j) P)
    (hind : iIndepFun ((Finset.range n).restrict X) P)
    (hint3 : ∀ j < n, Integrable (fun ω ↦ |X j ω| ^ 3) P)
    (hmean : ∀ j < n, ∫ ω, X j ω ∂P = 0)
    (hB : 0 < ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P) :
    sSup (Set.range fun y : ℝ ↦
        |P.real {ω | (√(∑ j ∈ Finset.range n, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ *
          ∑ j ∈ Finset.range n, X j ω ≤ y} - cdf (gaussianReal 0 1) y|) ≤
      27 * (∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P) /
        (√(∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P)) ^ 3 :=
  ProbabilityTheory.sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_div
    hX hind hint3 hmean hB

private lemma binEntropy_le_cross {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Real.binEntropy p ≤ Real.binEntropy q - (p - q) * Real.log (q / (1 - q)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  by_cases hp_eq0 : p = 0
  · subst hp_eq0
    simp only [Real.binEntropy_zero, zero_sub, neg_mul]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.log_div hq0.ne' h1q.ne']
    simp only [Real.negMulLog_def]
    have hlogq : Real.log q ≤ 0 := Real.log_nonpos hq0.le hq1.le
    have hlog1q : Real.log (1 - q) ≤ 0 := Real.log_nonpos h1q.le (by linarith)
    nlinarith
  · by_cases hp_eq1 : p = 1
    · subst hp_eq1
      simp only [Real.binEntropy_one]
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.log_div hq0.ne' h1q.ne']
      simp only [Real.negMulLog_def]
      have hlogq : Real.log q ≤ 0 := Real.log_nonpos hq0.le hq1.le
      have hlog1q : Real.log (1 - q) ≤ 0 := Real.log_nonpos h1q.le (by linarith)
      nlinarith
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_eq0)
      have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hp_eq1)
      have hdiv1 : Real.log (q / p) ≤ q / p - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hq0 hp_pos)
      have hdiv2 : Real.log ((1 - q) / (1 - p)) ≤ (1 - q) / (1 - p) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos h1q h1p_pos)
      have hmul1 : p * Real.log (q / p) ≤ q - p := by
        have h := mul_le_mul_of_nonneg_left hdiv1 hp_pos.le
        have : p * (q / p - 1) = q - p := by field_simp [hp_pos.ne']
        linarith
      have hmul2 : (1 - p) * Real.log ((1 - q) / (1 - p)) ≤ (1 - q) - (1 - p) := by
        have h := mul_le_mul_of_nonneg_left hdiv2 h1p_pos.le
        have : (1 - p) * ((1 - q) / (1 - p) - 1) = (1 - q) - (1 - p) := by
          field_simp [h1p_pos.ne']
        linarith
      have hsum : p * Real.log (q / p) + (1 - p) * Real.log ((1 - q) / (1 - p)) ≤ 0 := by
        linarith
      rw [Real.log_div hq0.ne' hp_pos.ne', Real.log_div h1q.ne' h1p_pos.ne'] at hsum
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.log_div hq0.ne' h1q.ne']
      simp only [Real.negMulLog_def]
      linarith

/-- `binEnt2` is monotone increasing on `[0, 1 / 2]`. -/
theorem binEnt2_monoOn_half : MonotoneOn binEnt2 (Set.Icc 0 (1 / 2)) := by
  intro p hp q hq hpq
  rw [binEnt2_def, binEnt2_def]
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
  rcases eq_or_lt_of_le hq.2 with hq_half | hq_lt
  · have h_half : Real.binEntropy (1 / 2) = Real.log 2 := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      norm_num [Real.negMulLog_def]
      rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
      ring
    rw [hq_half, h_half]
    exact Real.binEntropy_le_log_two
  · by_cases hq0 : q = 0
    · have hp0 : p = 0 := le_antisymm (hpq.trans hq0.le) hp.1
      rw [hp0, hq0]
    · have hq_pos : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm hq0)
      have h1q : 0 < 1 - q := by linarith
      have hratio_lt : q / (1 - q) < 1 := (div_lt_one h1q).mpr (by linarith)
      have hlog_neg : Real.log (q / (1 - q)) ≤ 0 :=
        Real.log_nonpos (div_pos hq_pos h1q).le hratio_lt.le
      have hcross := binEntropy_le_cross hp.1 (by linarith [hp.2]) hq_pos (by linarith)
      have hmul : 0 ≤ (p - q) * Real.log (q / (1 - q)) :=
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hpq) hlog_neg
      linarith

/-- **Lemma 2 (`lem:opt-dis`), uniqueness and existence**: for `n ≥ 1` and
`0 < x < (1 / 2) * ∑_{m=1}^n 1 / m`, there is a unique `c > 0` such that
`∑_{m=1}^n optProb c m n / m = x`. -/
theorem lem_opt_dis_unique {n : ℕ} (hn : 0 < n) {x : ℝ} (hx0 : 0 < x)
    (hx_hi : x < (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / m) :
    ∃! c : ℝ, 0 < c ∧ ∑ m ∈ Finset.Icc 1 n, optProb c m n / m = x := by
  let f : ℝ → ℝ := fun c ↦ ∑ m ∈ Finset.Icc 1 n, optProb c m n / m
  have hf_cont : Continuous f := by
    have hterm_cont : ∀ m : ℕ, Continuous (fun c : ℝ ↦ optProb c m n / m) := by
      intro m
      simp_rw [optProb_def]
      refine Continuous.div_const (Continuous.div continuous_const ?_ fun c ↦ by positivity) _
      exact continuous_const.add (Real.continuous_exp.comp
        ((continuous_id.mul continuous_const).div_const _))
    dsimp only [f]
    classical
    induction (Finset.Icc 1 n) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert m s hm ih =>
      simp_rw [Finset.sum_insert hm]
      exact (hterm_cont m).add ih
  have hf_anti : StrictAnti f := by
    intro a b hab
    refine Finset.sum_lt_sum (fun m hm ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩, ?_⟩
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
      refine div_le_div_of_nonneg_right ?_ hm_pos.le
      rw [optProb_def, optProb_def]
      gcongr
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      simp only [Nat.cast_one, div_one, optProb_def]
      rw [one_div_lt_one_div (by positivity) (by positivity)]
      gcongr
  have hf0 : f 0 = (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / m := by
    simp only [f, optProb_def, zero_mul, zero_div, Real.exp_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hf_lim : Tendsto f Filter.atTop (𝓝 0) := by
    have hterm_lim : ∀ m : ℕ, 0 < m →
        Tendsto (fun c : ℝ ↦ optProb c m n / m) Filter.atTop (𝓝 0) := by
      intro m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hmul : Tendsto (fun c : ℝ ↦ c * n / m) Filter.atTop Filter.atTop :=
        (tendsto_id.atTop_mul_const hn_pos).atTop_div_const hm_pos
      have hexp : Tendsto (fun c : ℝ ↦ 1 + Real.exp (c * n / m)) Filter.atTop Filter.atTop :=
        tendsto_const_nhds.add_atTop (Real.tendsto_exp_atTop.comp hmul)
      have hinv : Tendsto (fun c : ℝ ↦ optProb c m n) Filter.atTop (𝓝 0) := by
        simp_rw [optProb_def, one_div]
        exact tendsto_inv_atTop_zero.comp hexp
      simpa [zero_div] using hinv.div_const (m : ℝ)
    have hsum_lim : ∀ s : Finset ℕ, (∀ m ∈ s, 0 < m) →
        Tendsto (fun c : ℝ ↦ ∑ m ∈ s, optProb c m n / m) Filter.atTop (𝓝 0) := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert m s hm ih =>
        simp_rw [Finset.sum_insert hm]
        simpa using (hterm_lim m (hs m (Finset.mem_insert_self m s))).add
          (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
    exact hsum_lim (Finset.Icc 1 n) fun m hm ↦ (Finset.mem_Icc.mp hm).1
  obtain ⟨B, hB0, hBx⟩ : ∃ B : ℝ, 0 < B ∧ f B < x := by
    obtain ⟨B0, hB0⟩ := (hf_lim.eventually (gt_mem_nhds hx0)).exists_forall_of_atTop
    exact ⟨max 1 B0, by positivity, hB0 (max 1 B0) (le_max_right _ _)⟩
  have hivt := intermediate_value_Icc' hB0.le hf_cont.continuousOn
    ⟨hBx.le, by rw [hf0]; exact hx_hi.le⟩
  obtain ⟨c, ⟨hc0, _⟩, hfc⟩ := hivt
  have hc_pos : 0 < c := by
    refine lt_of_le_of_ne hc0 ?_
    rintro rfl
    linarith [hf0, hx_hi]
  refine ⟨c, ⟨hc_pos, hfc⟩, fun c' ⟨_, hfc'⟩ ↦ ?_⟩
  exact hf_anti.injective (hfc'.trans hfc.symm)

/-- **Lemma 2 (`lem:opt-dis`), optimality**: if `0 < c` and `∑_{m=1}^n optProb c m n / m = x`,
then `optEnt c n` maximizes `∑_{m=1}^n h(p_m)` over all `p : ℕ → ℝ` with `p_m ∈ [0, 1]` and
`∑_{m=1}^n p_m / m ≤ x`. -/
theorem lem_opt_dis_max {n : ℕ} {c x : ℝ} (hc : 0 < c)
    (hmean : ∑ m ∈ Finset.Icc 1 n, optProb c m n / m = x)
    {p : ℕ → ℝ} (hp : ∀ m ∈ Finset.Icc 1 n, 0 ≤ p m ∧ p m ≤ 1)
    (hp_mean : ∑ m ∈ Finset.Icc 1 n, p m / m ≤ x) :
    ∑ m ∈ Finset.Icc 1 n, binEnt2 (p m) ≤ optEnt c n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm : ∀ m ∈ Finset.Icc 1 n,
      Real.binEntropy (p m) ≤ Real.binEntropy (optProb c m n) -
        (p m - optProb c m n) * (- (c * n / m)) := by
    intro m hm
    have hq0 := optProb_pos c m n
    have hq1 := optProb_lt_one c m n
    have hcross := binEntropy_le_cross (hp m hm).1 (hp m hm).2 hq0 hq1
    have hratio : Real.log (optProb c m n / (1 - optProb c m n)) = -(c * n / m) := by
      rw [optProb_def]
      have hexp : 0 < Real.exp (c * n / m) := Real.exp_pos _
      have h1 : 1 - 1 / (1 + Real.exp (c * n / m)) =
          Real.exp (c * n / m) / (1 + Real.exp (c * n / m)) := by
        field_simp
        ring
      rw [h1, div_div_div_cancel_right₀ (by positivity)]
      rw [one_div, Real.log_inv, Real.log_exp]
    rwa [hratio] at hcross
  have hsum : ∑ m ∈ Finset.Icc 1 n, Real.binEntropy (p m) ≤
      ∑ m ∈ Finset.Icc 1 n, Real.binEntropy (optProb c m n) +
        c * n * (∑ m ∈ Finset.Icc 1 n, p m / m - ∑ m ∈ Finset.Icc 1 n, optProb c m n / m) := by
    calc
      ∑ m ∈ Finset.Icc 1 n, Real.binEntropy (p m)
        ≤ ∑ m ∈ Finset.Icc 1 n,
            (Real.binEntropy (optProb c m n) + c * n * (p m / m - optProb c m n / m)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have h := hterm m hm
          linarith [show -(p m - optProb c m n) * -(c * n / m) =
              c * n * (p m / m - optProb c m n / m) by ring]
      _ = ∑ m ∈ Finset.Icc 1 n, Real.binEntropy (optProb c m n) +
            c * n * (∑ m ∈ Finset.Icc 1 n, p m / m - ∑ m ∈ Finset.Icc 1 n, optProb c m n / m) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hnonpos :
      c * n * (∑ m ∈ Finset.Icc 1 n, p m / m - ∑ m ∈ Finset.Icc 1 n, optProb c m n / m) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    linarith
  have hbin : ∑ m ∈ Finset.Icc 1 n, Real.binEntropy (p m) ≤
      ∑ m ∈ Finset.Icc 1 n, Real.binEntropy (optProb c m n) := by linarith
  rw [optEnt_def]
  simp_rw [binEnt2_def]
  rw [← Finset.sum_div, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right hbin hlog2.le

/-- **Lemma 1 (`lem:main-ent`), upper bound**: if `0 < c` and `∑_{m=1}^n optProb c m n / m = x`,
then the number of subsets `A ⊆ [n]` with `s(A) ≤ x` is at most `2 ^ optEnt c n`. -/
theorem lem_main_ent_upper {n : ℕ} {c x : ℝ} (hc : 0 < c)
    (hmean : ∑ m ∈ Finset.Icc 1 n, optProb c m n / m = x) :
    (egyptianCountLe n x : ℝ) ≤ (2 : ℝ) ^ optEnt c n := by
  let w : Finset ℕ → ℝ := fun A ↦
    (∏ m ∈ A, optProb c m n) * ∏ m ∈ Finset.Icc 1 n \ A, (1 - optProb c m n)
  have hw_nonneg : ∀ A, 0 ≤ w A := fun A ↦
    mul_nonneg (Finset.prod_nonneg fun m _ ↦ (optProb_pos c m n).le)
      (Finset.prod_nonneg fun m _ ↦ sub_nonneg.mpr (optProb_lt_one c m n).le)
  have hw_sum : ∑ A ∈ (Finset.Icc 1 n).powerset, w A = 1 := by
    have hprod : ∑ A ∈ (Finset.Icc 1 n).powerset, w A =
        ∏ m ∈ Finset.Icc 1 n, (optProb c m n + (1 - optProb c m n)) := by
      rw [Finset.prod_add]
    rw [hprod]
    simp
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hw_lb : ∀ A ∈ (Finset.Icc 1 n).powerset.filter fun A ↦ egyptianSum A ≤ x,
      (2 : ℝ) ^ (-optEnt c n) ≤ w A := by
    intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    rcases hA with ⟨hAsub, hAsum⟩
    have hw_pos : 0 < w A := by
      refine mul_pos (Finset.prod_pos fun m _ ↦ optProb_pos c m n)
        (Finset.prod_pos fun m _ ↦ sub_pos.mpr (optProb_lt_one c m n))
    rw [Real.rpow_def_of_pos two_pos, ← Real.log_le_log_iff (Real.exp_pos _) hw_pos, Real.log_exp]
    have hlog_w : Real.log (w A) =
        ∑ m ∈ A, Real.log (optProb c m n / (1 - optProb c m n)) +
          ∑ m ∈ Finset.Icc 1 n, Real.log (1 - optProb c m n) := by
      have hmul : w A =
          (∏ m ∈ A, (optProb c m n / (1 - optProb c m n))) *
            ∏ m ∈ Finset.Icc 1 n, (1 - optProb c m n) := by
        have hpart := Finset.prod_sdiff hAsub (f := fun m ↦ 1 - optProb c m n)
        rw [← hpart]
        dsimp only [w]
        have hdiv : (∏ m ∈ A, optProb c m n / (1 - optProb c m n)) *
            ((∏ m ∈ Finset.Icc 1 n \ A, (1 - optProb c m n)) *
              (∏ m ∈ A, (1 - optProb c m n))) =
            (∏ m ∈ A, optProb c m n) * ∏ m ∈ Finset.Icc 1 n \ A, (1 - optProb c m n) := by
          rw [Finset.prod_div_distrib]
          have hne : ∏ m ∈ A, (1 - optProb c m n) ≠ 0 :=
            (Finset.prod_pos fun m _ ↦ sub_pos.mpr (optProb_lt_one c m n)).ne'
          field_simp
        exact hdiv.symm
      rw [hmul, Real.log_mul
        (Finset.prod_pos fun m _ ↦
          div_pos (optProb_pos c m n) (sub_pos.mpr (optProb_lt_one c m n))).ne'
        (Finset.prod_pos fun m _ ↦ sub_pos.mpr (optProb_lt_one c m n)).ne',
        Real.log_prod fun m _ ↦
          (div_pos (optProb_pos c m n) (sub_pos.mpr (optProb_lt_one c m n))).ne',
        Real.log_prod fun m _ ↦ (sub_pos.mpr (optProb_lt_one c m n)).ne']
    have hlog_ratio : ∀ m : ℕ, Real.log (optProb c m n / (1 - optProb c m n)) = -(c * n / m) := by
      intro m
      rw [optProb_def]
      have hexp : 0 < Real.exp (c * n / m) := Real.exp_pos _
      have h1 : 1 - 1 / (1 + Real.exp (c * n / m)) =
          Real.exp (c * n / m) / (1 + Real.exp (c * n / m)) := by
        field_simp
        ring
      rw [h1, div_div_div_cancel_right₀ (by positivity), one_div, Real.log_inv, Real.log_exp]
    have hlog_ent : Real.log 2 * -optEnt c n =
        -(c * n * x) + ∑ m ∈ Finset.Icc 1 n, Real.log (1 - optProb c m n) := by
      have h1 : Real.log 2 * optEnt c n =
          ∑ m ∈ Finset.Icc 1 n, Real.binEntropy (optProb c m n) := by
        rw [optEnt_def]
        simp_rw [binEnt2_def]
        rw [← Finset.sum_div, mul_div_cancel₀ _ hlog2.ne']
      have h2 : ∑ m ∈ Finset.Icc 1 n, Real.binEntropy (optProb c m n) =
          ∑ m ∈ Finset.Icc 1 n,
            (optProb c m n * (c * n / m) - Real.log (1 - optProb c m n)) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        simp only [Real.negMulLog_def]
        have hr := hlog_ratio m
        rw [Real.log_div (optProb_pos c m n).ne' (sub_pos.mpr (optProb_lt_one c m n)).ne'] at hr
        have hr' : optProb c m n * (Real.log (optProb c m n) - Real.log (1 - optProb c m n)) =
            optProb c m n * -(c * n / m) := congrArg (optProb c m n * ·) hr
        linarith
      have h3 : ∑ m ∈ Finset.Icc 1 n, optProb c m n * (c * n / m) = c * n * x := by
        rw [← hmean, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [mul_neg, h1, h2, Finset.sum_sub_distrib, h3]
      ring
    rw [hlog_w, hlog_ent]
    simp_rw [hlog_ratio]
    have hAsum' : ∑ m ∈ A, -(c * n / m) = -(c * n * egyptianSum A) := by
      rw [egyptianSum_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hAsum']
    have hle : -(c * n * x) ≤ -(c * n * egyptianSum A) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hAsum (by positivity))
    exact add_le_add_left hle _
  have hcount : (egyptianCountLe n x : ℝ) * (2 : ℝ) ^ (-optEnt c n) ≤ 1 := by
    calc
      (egyptianCountLe n x : ℝ) * (2 : ℝ) ^ (-optEnt c n)
        = ∑ _A ∈ (Finset.Icc 1 n).powerset.filter fun A ↦ egyptianSum A ≤ x,
            (2 : ℝ) ^ (-optEnt c n) := by
          rw [egyptianCountLe_def, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ A ∈ (Finset.Icc 1 n).powerset.filter fun A ↦ egyptianSum A ≤ x, w A :=
          Finset.sum_le_sum hw_lb
      _ ≤ ∑ A ∈ (Finset.Icc 1 n).powerset, w A :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A _ _ ↦ hw_nonneg A
      _ = 1 := hw_sum
  calc
    (egyptianCountLe n x : ℝ)
      = (egyptianCountLe n x : ℝ) * (2 : ℝ) ^ (-optEnt c n) * (2 : ℝ) ^ optEnt c n := by
        rw [mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ 1 * (2 : ℝ) ^ optEnt c n := by
        gcongr
    _ = (2 : ℝ) ^ optEnt c n := one_mul _

/-- Universal upper bound `c ≤ 1 / x` whenever `0 < c` and `∑_{m=1}^n optProb c m n / m = x`:
follows from `1 + exp(c n / m) ≥ c n / m`. -/
theorem lem_opt_dis_c_le_inv {n : ℕ} (hn : 0 < n) {c x : ℝ} (hc : 0 < c)
    (hmean : ∑ m ∈ Finset.Icc 1 n, optProb c m n / m = x) : c ≤ 1 / x := by
  have hx_pos : 0 < x := by
    rw [← hmean]
    exact Finset.sum_pos (fun m hm ↦ div_pos (optProb_pos c m n)
      (Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1)) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩⟩
  have hle : x ≤ 1 / c := by
    rw [← hmean]
    calc
      ∑ m ∈ Finset.Icc 1 n, optProb c m n / m
        ≤ ∑ _m ∈ Finset.Icc 1 n, 1 / (c * n) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          rw [optProb_def]
          have hexp : c * n / m ≤ 1 + Real.exp (c * n / m) := by
            linarith [Real.add_one_le_exp (c * n / m)]
          have h1 : 1 / (1 + Real.exp (c * n / m)) ≤ 1 / (c * n / m) :=
            one_div_le_one_div_of_le (by positivity) hexp
          have h2 : 1 / (c * n / m) / m = 1 / (c * n) := by
            field_simp [hm_pos.ne', hn_pos.ne', hc.ne']
          calc
            1 / (1 + Real.exp (c * n / m)) / m ≤ 1 / (c * n / m) / m :=
              div_le_div_of_nonneg_right h1 hm_pos.le
            _ = 1 / (c * n) := h2
      _ = (n : ℝ) * (1 / (c * n)) := by
          rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul]
      _ = 1 / c := by
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          field_simp [hn_pos.ne', hc.ne']
  exact (le_div_iff₀ hx_pos).mpr (by
    have := mul_le_mul_of_nonneg_left hle hc.le
    rwa [mul_one_div_cancel hc.ne'] at this)

private lemma limitMean_integrand_le {lam y : ℝ} (hlam : 0 < lam) (hy : 0 < y) :
    1 / (y * (1 + Real.exp (lam / y))) ≤ 2 * y / lam ^ 2 := by
  have hsq : (lam / y) ^ 2 / 2 ≤ 1 + Real.exp (lam / y) := by
    have h0 : 0 ≤ lam / y := by positivity
    have h := Real.quadratic_le_exp_of_nonneg h0
    linarith
  have hmul : lam ^ 2 / (2 * y) ≤ y * (1 + Real.exp (lam / y)) := by
    calc
      lam ^ 2 / (2 * y) = y * ((lam / y) ^ 2 / 2) := by field_simp [hy.ne']
      _ ≤ y * (1 + Real.exp (lam / y)) := mul_le_mul_of_nonneg_left hsq hy.le
  calc
    1 / (y * (1 + Real.exp (lam / y))) ≤ 1 / (lam ^ 2 / (2 * y)) :=
      one_div_le_one_div_of_le (by positivity) hmul
    _ = 2 * y / lam ^ 2 := by field_simp

/-- For `λ > 0`, the integrand `y ↦ 1 / (y (1 + exp (λ / y)))` is interval integrable
on `[0, 1]`. -/
theorem limitMean_intervalIntegrable {lam : ℝ} (hlam : 0 < lam) :
    IntervalIntegrable (fun y : ℝ ↦ 1 / (y * (1 + Real.exp (lam / y)))) volume 0 1 := by
  let g : ℝ → ℝ := fun y ↦ if y ≤ 0 then 0 else 1 / (y * (1 + Real.exp (lam / y)))
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · rw [ContinuousWithinAt, show g 0 = 0 by simp [g]]
      have hbound : ∀ᶠ z in 𝓝[Set.Icc 0 1] (0 : ℝ), 0 ≤ g z ∧ g z ≤ 2 * z / lam ^ 2 := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        dsimp only [g]
        split_ifs with hz0
        · have hz_eq : z = 0 := le_antisymm hz0 hz.1
          subst hz_eq
          simp
        · have hz_pos : 0 < z := lt_of_not_ge hz0
          exact ⟨by positivity, limitMean_integrand_le hlam hz_pos⟩
      have hlim2 : Tendsto (fun z : ℝ ↦ 2 * z / lam ^ 2) (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
        have hc : Continuous (fun z : ℝ ↦ 2 * z / lam ^ 2) :=
          (continuous_const.mul continuous_id).div_const _
        have hc0 := (hc.continuousWithinAt (s := Set.Icc 0 1) (x := 0)).tendsto
        simpa using hc0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2
        (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
    · have hg_at : ContinuousAt g y := by
        have hev : g =ᶠ[𝓝 y] fun z ↦ 1 / (z * (1 + Real.exp (lam / z))) := by
          filter_upwards [lt_mem_nhds hy0] with z hz
          simp [g, not_le.mpr hz]
        refine ContinuousAt.congr ?_ hev.symm
        have hmul : ContinuousAt (fun z ↦ z * (1 + Real.exp (lam / z))) y := by
          refine continuousAt_id.mul (continuousAt_const.add
            (Real.continuous_exp.continuousAt.comp ?_))
          exact continuousAt_const.div continuousAt_id hy0.ne'
        exact continuousAt_const.div hmul (by positivity)
      exact hg_at.continuousWithinAt
  have hint_g : IntervalIntegrable g volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le zero_le_one]
  refine hint_g.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hy' : 0 < y := (Set.mem_Ioc.mp (by simpa using hy)).1
  simp [g, not_le.mpr hy']

/-- For `λ > 0`, the entropy integrand `y ↦ binEnt2 (1 / (1 + exp (λ / y)))` is interval
integrable on `[0, 1]`. -/
theorem limitConst_intervalIntegrable {lam : ℝ} (hlam : 0 < lam) :
    IntervalIntegrable (fun y : ℝ ↦ binEnt2 (1 / (1 + Real.exp (lam / y)))) volume 0 1 := by
  let g : ℝ → ℝ := fun y ↦ if y ≤ 0 then 0 else binEnt2 (1 / (1 + Real.exp (lam / y)))
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · rw [ContinuousWithinAt, show g 0 = 0 by simp [g]]
      have hp_lim : Tendsto (fun z : ℝ ↦ if z ≤ 0 then 0 else 1 / (1 + Real.exp (lam / z)))
          (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
        have hbound : ∀ᶠ z in 𝓝[Set.Icc 0 1] (0 : ℝ),
            0 ≤ (if z ≤ 0 then 0 else 1 / (1 + Real.exp (lam / z))) ∧
            (if z ≤ 0 then 0 else 1 / (1 + Real.exp (lam / z))) ≤ z / lam := by
          filter_upwards [self_mem_nhdsWithin] with z hz
          split_ifs with hz0
          · have hz_eq : z = 0 := le_antisymm hz0 hz.1
            subst hz_eq
            simp
          · have hz_pos : 0 < z := lt_of_not_ge hz0
            refine ⟨by positivity, ?_⟩
            have h1 : lam / z ≤ 1 + Real.exp (lam / z) := by
              linarith [Real.add_one_le_exp (lam / z)]
            calc
              1 / (1 + Real.exp (lam / z)) ≤ 1 / (lam / z) :=
                one_div_le_one_div_of_le (by positivity) h1
              _ = z / lam := by field_simp
        have hlim2 : Tendsto (fun z : ℝ ↦ z / lam) (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
          have hc0 := ((continuous_id.div_const lam).continuousWithinAt
            (s := Set.Icc 0 1) (x := 0)).tendsto
          simpa using hc0
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2
          (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
      have hbin_cont : Continuous binEnt2 := by
        have h1 : binEnt2 = fun p ↦ (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2 := by
          ext p
          rw [binEnt2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        rw [h1]
        exact (Real.continuous_negMulLog.add
          (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).div_const _
      have hcomp := hbin_cont.continuousAt.tendsto.comp hp_lim
      rw [binEnt2_zero] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z _
      dsimp only [Function.comp_def, g]
      split_ifs with hz0
      · exact binEnt2_zero
      · rfl
    · have hg_at : ContinuousAt g y := by
        have hev : g =ᶠ[𝓝 y] fun z ↦ binEnt2 (1 / (1 + Real.exp (lam / z))) := by
          filter_upwards [lt_mem_nhds hy0] with z hz
          simp [g, not_le.mpr hz]
        refine ContinuousAt.congr ?_ hev.symm
        have hbin_cont : Continuous binEnt2 := by
          have h1 : binEnt2 = fun p ↦ (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2 := by
            ext p
            rw [binEnt2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
          rw [h1]
          exact (Real.continuous_negMulLog.add
            (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).div_const _
        refine ContinuousAt.comp hbin_cont.continuousAt ?_
        refine continuousAt_const.div (continuousAt_const.add
          (Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hy0.ne')))
          (by positivity)
      exact hg_at.continuousWithinAt
  have hint_g : IntervalIntegrable g volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le zero_le_one]
  refine hint_g.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hy' : 0 < y := (Set.mem_Ioc.mp (by simpa using hy)).1
  simp [g, not_le.mpr hy']

/-- `limitMean` is strictly decreasing on `(0, ∞)`. -/
theorem limitMean_strictAntiOn : StrictAntiOn limitMean (Set.Ioi 0) := by
  intro a ha b hb hab
  rw [limitMean_def, limitMean_def]
  have hint_a := limitMean_intervalIntegrable ha
  have hint_b := limitMean_intervalIntegrable hb
  have hlt : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      y ∈ Set.Ioc (1 / 2 : ℝ) 1 →
      1 / (y * (1 + Real.exp (b / y))) < 1 / (y * (1 + Real.exp (a / y))) := by
    intro y _ hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    gcongr
  have hle : ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      1 / (y * (1 + Real.exp (b / y))) ≤ 1 / (y * (1 + Real.exp (a / y))) := by
    intro y hy
    have hy0 : 0 < y := hy.1
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hint_b1 : IntervalIntegrable
      (fun y : ℝ ↦ 1 / (y * (1 + Real.exp (b / y)))) volume 0 (1 / 2) :=
    hint_b.mono_set (Set.uIcc_subset_uIcc_left (by norm_num))
  have hint_a1 : IntervalIntegrable
      (fun y : ℝ ↦ 1 / (y * (1 + Real.exp (a / y)))) volume 0 (1 / 2) :=
    hint_a.mono_set (Set.uIcc_subset_uIcc_left (by norm_num))
  have hint_b2 : IntervalIntegrable
      (fun y : ℝ ↦ 1 / (y * (1 + Real.exp (b / y)))) volume (1 / 2) 1 :=
    hint_b.mono_set (Set.uIcc_subset_uIcc_right (by norm_num))
  have hint_a2 : IntervalIntegrable
      (fun y : ℝ ↦ 1 / (y * (1 + Real.exp (a / y)))) volume (1 / 2) 1 :=
    hint_a.mono_set (Set.uIcc_subset_uIcc_right (by norm_num))
  have h1 : ∫ y in (0 : ℝ)..(1 / 2), 1 / (y * (1 + Real.exp (b / y))) ≤
      ∫ y in (0 : ℝ)..(1 / 2), 1 / (y * (1 + Real.exp (a / y))) :=
    intervalIntegral.integral_mono_on (by norm_num) hint_b1 hint_a1 fun y hy ↦ by
      rcases eq_or_lt_of_le hy.1 with rfl | hy0
      · simp
      · exact hle y ⟨hy0, by linarith [hy.2]⟩
  have h2 : ∫ y in (1 / 2 : ℝ)..1, 1 / (y * (1 + Real.exp (b / y))) <
      ∫ y in (1 / 2 : ℝ)..1, 1 / (y * (1 + Real.exp (a / y))) := by
    have hcont : ContinuousOn
        (fun y : ℝ ↦ 1 / (y * (1 + Real.exp (a / y))) - 1 / (y * (1 + Real.exp (b / y))))
        (Set.Icc (1 / 2) 1) := by
      intro y hy
      have hy0 : (y : ℝ) ≠ 0 := by linarith [hy.1]
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.sub ?_ ?_
      · refine continuousAt_const.div (continuousAt_id.mul (continuousAt_const.add
          (Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hy0))))
          (mul_pos (by linarith [hy.1]) (by positivity)).ne'
      · refine continuousAt_const.div (continuousAt_id.mul (continuousAt_const.add
          (Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hy0))))
          (mul_pos (by linarith [hy.1]) (by positivity)).ne'
    have hpos := intervalIntegral.integral_pos (by norm_num : (1 / 2 : ℝ) < 1) hcont
      (fun y hy ↦ sub_nonneg.mpr (hle y ⟨by linarith [hy.1], hy.2⟩))
      ⟨3 / 4, by norm_num, sub_pos.mpr (hlt (3 / 4) (by norm_num) (by norm_num))⟩
    rw [intervalIntegral.integral_sub hint_a2 hint_b2] at hpos
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_b1 hint_b2,
    ← intervalIntegral.integral_add_adjacent_intervals hint_a1 hint_a2]
  linarith

private lemma binEntropy_strictMono_half {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p < q) (hq : q < 1 / 2) :
    Real.binEntropy p < Real.binEntropy q := by
  have hq0 : 0 < q := lt_of_le_of_lt hp0 hpq
  have hq1 : q < 1 := by linarith
  have hcross := binEntropy_le_cross hp0 (by linarith) hq0 hq1
  have hratio : q / (1 - q) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlog : Real.log (q / (1 - q)) < 0 := Real.log_neg (div_pos hq0 (by linarith)) hratio
  have hprod : (p - q) * Real.log (q / (1 - q)) > 0 := mul_pos_of_neg_of_neg (by linarith) hlog
  linarith

/-- `limitConst` is strictly decreasing on `(0, ∞)`. -/
theorem limitConst_strictAntiOn : StrictAntiOn limitConst (Set.Ioi 0) := by
  intro a ha b hb hab
  rw [limitConst_def, limitConst_def]
  have hint_a := limitConst_intervalIntegrable ha
  have hint_b := limitConst_intervalIntegrable hb
  have hle : ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      binEnt2 (1 / (1 + Real.exp (b / y))) ≤ binEnt2 (1 / (1 + Real.exp (a / y))) := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have hlt_p : 1 / (1 + Real.exp (b / y)) < 1 / (1 + Real.exp (a / y)) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]
      gcongr
    have ha_lt : 1 / (1 + Real.exp (a / y)) < 1 / 2 := by
      rw [one_div_lt_one_div (by positivity) (by norm_num)]
      have : 1 < Real.exp (a / y) := Real.one_lt_exp_iff.mpr (div_pos ha hy0)
      linarith
    have hbin := binEntropy_strictMono_half (by positivity) hlt_p ha_lt
    simp_rw [binEnt2_def]
    exact (div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)).mpr hbin.le
  have hlt : ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      binEnt2 (1 / (1 + Real.exp (b / y))) < binEnt2 (1 / (1 + Real.exp (a / y))) := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have hlt_p : 1 / (1 + Real.exp (b / y)) < 1 / (1 + Real.exp (a / y)) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]
      gcongr
    have ha_lt : 1 / (1 + Real.exp (a / y)) < 1 / 2 := by
      rw [one_div_lt_one_div (by positivity) (by norm_num)]
      have : 1 < Real.exp (a / y) := Real.one_lt_exp_iff.mpr (div_pos ha hy0)
      linarith
    have hbin := binEntropy_strictMono_half (by positivity) hlt_p ha_lt
    simp_rw [binEnt2_def]
    exact div_lt_div_of_pos_right hbin (Real.log_pos one_lt_two)
  have hint_b1 : IntervalIntegrable
      (fun y : ℝ ↦ binEnt2 (1 / (1 + Real.exp (b / y)))) volume 0 (1 / 2) :=
    hint_b.mono_set (Set.uIcc_subset_uIcc_left (by norm_num))
  have hint_a1 : IntervalIntegrable
      (fun y : ℝ ↦ binEnt2 (1 / (1 + Real.exp (a / y)))) volume 0 (1 / 2) :=
    hint_a.mono_set (Set.uIcc_subset_uIcc_left (by norm_num))
  have hint_b2 : IntervalIntegrable
      (fun y : ℝ ↦ binEnt2 (1 / (1 + Real.exp (b / y)))) volume (1 / 2) 1 :=
    hint_b.mono_set (Set.uIcc_subset_uIcc_right (by norm_num))
  have hint_a2 : IntervalIntegrable
      (fun y : ℝ ↦ binEnt2 (1 / (1 + Real.exp (a / y)))) volume (1 / 2) 1 :=
    hint_a.mono_set (Set.uIcc_subset_uIcc_right (by norm_num))
  have h1 : ∫ y in (0 : ℝ)..(1 / 2), binEnt2 (1 / (1 + Real.exp (b / y))) ≤
      ∫ y in (0 : ℝ)..(1 / 2), binEnt2 (1 / (1 + Real.exp (a / y))) :=
    intervalIntegral.integral_mono_on (by norm_num) hint_b1 hint_a1 fun y hy ↦ by
      rcases eq_or_lt_of_le hy.1 with rfl | hy0
      · simp
      · exact hle y ⟨hy0, by linarith [hy.2]⟩
  have h2 : ∫ y in (1 / 2 : ℝ)..1, binEnt2 (1 / (1 + Real.exp (b / y))) <
      ∫ y in (1 / 2 : ℝ)..1, binEnt2 (1 / (1 + Real.exp (a / y))) := by
    have hcont : ContinuousOn
        (fun y : ℝ ↦ binEnt2 (1 / (1 + Real.exp (a / y))) -
          binEnt2 (1 / (1 + Real.exp (b / y))))
        (Set.Icc (1 / 2) 1) := by
      have hbin_cont : Continuous binEnt2 := by
        have h1 : binEnt2 = fun p ↦ (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2 := by
          ext p
          rw [binEnt2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        rw [h1]
        exact (Real.continuous_negMulLog.add
          (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).div_const _
      intro y hy
      have hy0 : (y : ℝ) ≠ 0 := by linarith [hy.1]
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.sub ?_ ?_
      · refine hbin_cont.continuousAt.comp (continuousAt_const.div (continuousAt_const.add
          (Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hy0)))
          (by positivity))
      · refine hbin_cont.continuousAt.comp (continuousAt_const.div (continuousAt_const.add
          (Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hy0)))
          (by positivity))
    have hpos := intervalIntegral.integral_pos (by norm_num : (1 / 2 : ℝ) < 1) hcont
      (fun y hy ↦ sub_nonneg.mpr (hle y ⟨by linarith [hy.1], hy.2⟩))
      ⟨3 / 4, by norm_num, sub_pos.mpr (hlt (3 / 4) (by norm_num))⟩
    rw [intervalIntegral.integral_sub hint_a2 hint_b2] at hpos
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_b1 hint_b2,
    ← intervalIntegral.integral_add_adjacent_intervals hint_a1 hint_a2]
  linarith

/-- Continuity of `limitMean` on `(0, ∞)`. -/
theorem limitMean_continuousOn : ContinuousOn limitMean (Set.Ioi 0) := by
  intro lam₀ hlam₀
  have hlam₀_pos : 0 < lam₀ := hlam₀
  rw [ContinuousWithinAt]
  have hbound : IntervalIntegrable (fun y : ℝ ↦ 2 * y / (lam₀ / 2) ^ 2) volume 0 1 :=
    ((continuous_const.mul continuous_id).div_const _).intervalIntegrable 0 1
  have h_eq : limitMean = fun lam ↦ ∫ y in (0 : ℝ)..1, 1 / (y * (1 + Real.exp (lam / y))) :=
    funext limitMean_def
  rw [h_eq]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun lam y ↦ 1 / (y * (1 + Real.exp (lam / y))))
    (f := fun y ↦ 1 / (y * (1 + Real.exp (lam₀ / y))))
    (l := 𝓝[Set.Ioi 0] lam₀)
    (bound := fun y ↦ 2 * y / (lam₀ / 2) ^ 2) ?_ ?_ hbound ?_
  · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (by linarith : lam₀ / 2 < lam₀))] with lam hlam
    have hlam_pos : 0 < lam := by linarith
    rw [Set.uIoc_of_le zero_le_one]
    exact (limitMean_intervalIntegrable hlam_pos).1.aestronglyMeasurable
  · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (by linarith : lam₀ / 2 < lam₀))] with lam hlam
    filter_upwards with y hy
    have hy' : 0 < y := (Set.mem_Ioc.mp (by rwa [Set.uIoc_of_le zero_le_one] at hy)).1
    have hlam_pos : 0 < lam := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      1 / (y * (1 + Real.exp (lam / y))) ≤ 2 * y / lam ^ 2 := limitMean_integrand_le hlam_pos hy'
      _ ≤ 2 * y / (lam₀ / 2) ^ 2 := by gcongr
  · filter_upwards with y hy
    have hy' : 0 < y := (Set.mem_Ioc.mp (by rwa [Set.uIoc_of_le zero_le_one] at hy)).1
    have hc : ContinuousAt (fun lam : ℝ ↦ 1 / (y * (1 + Real.exp (lam / y)))) lam₀ := by
      refine continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add
        (Real.continuous_exp.continuousAt.comp (continuousAt_id.div_const y)))) (by positivity)
    exact hc.continuousWithinAt.tendsto

/-- For every `x > 0`, there is a unique `λ > 0` with `limitMean λ = x` (`thm:main-count`). -/
theorem exists_unique_limitParam {x : ℝ} (hx : 0 < x) :
    ∃! lam : ℝ, 0 < lam ∧ limitMean lam = x := by
  let b : ℝ := max 1 (2 / x)
  have hb_pos : 0 < b := by positivity
  have hb_le : limitMean b ≤ x := by
    rw [limitMean_def]
    have hint_b := limitMean_intervalIntegrable hb_pos
    have hconst : IntervalIntegrable (fun _ : ℝ ↦ 1 / b) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    calc
      ∫ y in (0 : ℝ)..1, 1 / (y * (1 + Real.exp (b / y)))
        ≤ ∫ _y in (0 : ℝ)..1, 1 / b := by
          refine intervalIntegral.integral_mono_on zero_le_one hint_b hconst fun y hy ↦ ?_
          rcases eq_or_lt_of_le hy.1 with rfl | hy0
          · simp only [zero_mul, one_div, inv_zero]
            positivity
          · have h1 : b / y ≤ 1 + Real.exp (b / y) := by
              linarith [Real.add_one_le_exp (b / y)]
            have h2 : b ≤ y * (1 + Real.exp (b / y)) := by
              calc
                b = y * (b / y) := by field_simp [hy0.ne']
                _ ≤ y * (1 + Real.exp (b / y)) := mul_le_mul_of_nonneg_left h1 hy0.le
            exact one_div_le_one_div_of_le hb_pos h2
      _ = 1 / b := by simp
      _ ≤ 1 / (2 / x) := one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
      _ = x / 2 := by field_simp
      _ ≤ x := by linarith
  let a : ℝ := min (1 / 2) (Real.exp (-4 * (x + 1)))
  have ha_pos : 0 < a := lt_min (by norm_num) (Real.exp_pos _)
  have ha_lt_b : a < b := by
    have : a ≤ 1 / 2 := min_le_left _ _
    have : 1 ≤ b := le_max_left _ _
    linarith
  have ha_le1 : a ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have ha_ge : x ≤ limitMean a := by
    rw [limitMean_def]
    have hint_a := limitMean_intervalIntegrable ha_pos
    have hint_a1 : IntervalIntegrable (fun y : ℝ ↦ 1 / (y * (1 + Real.exp (a / y)))) volume 0 a :=
      hint_a.mono_set (by
        rw [Set.uIcc_of_le ha_pos.le, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_right ha_le1)
    have hint_a2 : IntervalIntegrable (fun y : ℝ ↦ 1 / (y * (1 + Real.exp (a / y)))) volume a 1 :=
      hint_a.mono_set (by
        rw [Set.uIcc_of_le ha_le1, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_left ha_pos.le)
    have h0 : 0 ≤ ∫ y in (0 : ℝ)..a, 1 / (y * (1 + Real.exp (a / y))) :=
      intervalIntegral.integral_nonneg ha_pos.le fun y hy ↦
        div_nonneg zero_le_one (mul_nonneg hy.1 (by positivity))
    have hint_inv : IntervalIntegrable (fun y : ℝ ↦ (1 / 4 : ℝ) * y⁻¹) volume a 1 :=
      (continuousOn_const.mul (continuousOn_inv₀.mono fun y hy ↦ by
        have hy_a : a ≤ y := (Set.mem_Icc.mp (by rwa [Set.uIcc_of_le ha_le1] at hy)).1
        exact (lt_of_lt_of_le ha_pos hy_a).ne')).intervalIntegrable
    have h2 : (1 / 4 : ℝ) * (-Real.log a) ≤ ∫ y in a..1, 1 / (y * (1 + Real.exp (a / y))) := by
      have hlog : ∫ y in a..1, (1 / 4 : ℝ) * y⁻¹ = (1 / 4 : ℝ) * (-Real.log a) := by
        rw [intervalIntegral.integral_const_mul,
          integral_inv_of_pos ha_pos zero_lt_one,
          Real.log_div one_ne_zero ha_pos.ne', Real.log_one, zero_sub]
      rw [← hlog]
      refine intervalIntegral.integral_mono_on ha_le1 hint_inv hint_a2 fun y hy ↦ ?_
      have hay : a ≤ y := hy.1
      have hy0 : 0 < y := lt_of_lt_of_le ha_pos hay
      have hdiv : a / y ≤ 1 := (div_le_one hy0).mpr hay
      have hexp : 1 + Real.exp (a / y) ≤ 4 := by
        have h1 : Real.exp (a / y) ≤ Real.exp 1 := Real.exp_le_exp.mpr hdiv
        linarith [Real.exp_one_lt_d9]
      calc
        (1 / 4 : ℝ) * y⁻¹ = 1 / (y * 4) := by ring
        _ ≤ 1 / (y * (1 + Real.exp (a / y))) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hexp hy0.le)
    have hlog_a : -Real.log a ≥ 4 * (x + 1) := by
      have hle : a ≤ Real.exp (-4 * (x + 1)) := min_le_right _ _
      have := Real.log_le_log ha_pos hle
      rw [Real.log_exp] at this
      linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_a1 hint_a2]
    linarith
  have hcont_Icc : ContinuousOn limitMean (Set.Icc a b) :=
    limitMean_continuousOn.mono fun z hz ↦ lt_of_lt_of_le ha_pos hz.1
  obtain ⟨lam, ⟨hlam_a, _⟩, hlam_eq⟩ :=
    intermediate_value_Icc' ha_lt_b.le hcont_Icc ⟨hb_le, ha_ge⟩
  refine ⟨lam, ⟨lt_of_lt_of_le ha_pos hlam_a, hlam_eq⟩, fun lam' ⟨hlam'0, hlam'_eq⟩ ↦ ?_⟩
  exact limitMean_strictAntiOn.injOn hlam'0 (lt_of_lt_of_le ha_pos hlam_a)
    (hlam'_eq.trans hlam_eq.symm)

private lemma continuous_binEnt2 : Continuous binEnt2 := by
  have h1 : binEnt2 = fun p ↦ (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2 := by
    ext p
    rw [binEnt2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [h1]
  exact (Real.continuous_negMulLog.add
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).div_const _

private lemma binEnt2_nonneg_of_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc 0 1) : 0 ≤ binEnt2 p := by
  rw [binEnt2_def]
  exact div_nonneg (Real.binEntropy_nonneg hp.1 hp.2) (Real.log_pos one_lt_two).le

private lemma binEnt2_pos_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : 0 < binEnt2 p := by
  rw [binEnt2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have h1 : 0 < Real.negMulLog p := by
    rw [Real.negMulLog_def]
    exact mul_pos_of_neg_of_neg (by linarith [hp.1]) (Real.log_neg hp.1 hp.2)
  have h2 : 0 < Real.negMulLog (1 - p) := by
    rw [Real.negMulLog_def]
    exact mul_pos_of_neg_of_neg (by linarith [hp.2])
      (Real.log_neg (by linarith [hp.2]) (by linarith [hp.1]))
  exact div_pos (add_pos h1 h2) (Real.log_pos one_lt_two)

private lemma binEnt2_one_half : binEnt2 (1 / 2) = 1 := by
  rw [binEnt2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only
  norm_num [Real.log_div one_ne_zero two_ne_zero, Real.log_one]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp
  ring

private lemma binEnt2_lt_one_of_lt_half {p : ℝ} (hp0 : 0 ≤ p) (hp_half : p < 1 / 2) :
    binEnt2 p < 1 := by
  rw [binEnt2_def, div_lt_one (Real.log_pos one_lt_two)]
  have h := Real.binEntropy_strictMonoOn ⟨hp0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hp_half
  have hhalf : Real.binEntropy (1 / 2) = Real.log 2 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only
    norm_num [Real.log_div one_ne_zero two_ne_zero, Real.log_one]
    ring
  rwa [hhalf] at h

/-- For every `λ > 0`, `0 < limitConst λ < 1`. -/
theorem limitConst_pos {lam : ℝ} (hlam : 0 < lam) : 0 < limitConst lam := by
  rw [limitConst_def]
  have hcont : ContinuousOn (fun y : ℝ ↦ binEnt2 (1 / (1 + Real.exp (lam / y))))
      (Set.Icc (1 / 2) 1) := by
    intro y hy
    have hy0 : y ≠ 0 := by linarith [hy.1]
    exact (continuous_binEnt2.continuousAt.comp (continuousAt_const.div (continuousAt_const.add
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hy0)))
      (add_pos one_pos (Real.exp_pos _)).ne')).continuousWithinAt
  have hpos : ∀ y ∈ Set.Ioc (1 / 2 : ℝ) 1, 0 ≤ binEnt2 (1 / (1 + Real.exp (lam / y))) := by
    intro y _
    exact binEnt2_nonneg_of_mem_Icc ⟨by positivity,
      div_le_one_of_le₀ (by linarith [Real.exp_pos (lam / y)]) (by positivity)⟩
  have h34 : 0 < binEnt2 (1 / (1 + Real.exp (lam / (3 / 4)))) := by
    refine binEnt2_pos_of_mem_Ioo ⟨div_pos one_pos (by positivity), ?_⟩
    rw [div_lt_one (by positivity)]
    linarith [Real.exp_pos (lam / (3 / 4))]
  have hint := limitConst_intervalIntegrable hlam
  have h1 : 0 ≤ ∫ y in (0 : ℝ)..(1 / 2), binEnt2 (1 / (1 + Real.exp (lam / y))) :=
    intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦
      binEnt2_nonneg_of_mem_Icc ⟨by positivity,
        div_le_one_of_le₀ (by linarith [Real.exp_pos (lam / y)]) (by positivity)⟩
  have h2 : 0 < ∫ y in (1 / 2 : ℝ)..1, binEnt2 (1 / (1 + Real.exp (lam / y))) :=
    intervalIntegral.integral_pos (by norm_num : (1 / 2 : ℝ) < 1) hcont hpos
      ⟨3 / 4, by norm_num, h34⟩
  have ha := hint.mono_set (by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right (by norm_num))
  have hb := hint.mono_set (by
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_left (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals ha hb]
  linarith

theorem limitConst_lt_one {lam : ℝ} (hlam : 0 < lam) : limitConst lam < 1 := by
  rw [limitConst_def]
  have hint := limitConst_intervalIntegrable hlam
  have ha := hint.mono_set (by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right (by norm_num))
  have hb := hint.mono_set (by
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_left (by norm_num))
  have h1 : ∫ y in (0 : ℝ)..(1 / 2), binEnt2 (1 / (1 + Real.exp (lam / y))) ≤ 1 / 2 := by
    have hle : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2),
        binEnt2 (1 / (1 + Real.exp (lam / y))) ≤ 1 := fun y _ ↦ binEnt2_le_one _
    calc
      ∫ y in (0 : ℝ)..(1 / 2), binEnt2 (1 / (1 + Real.exp (lam / y)))
        ≤ ∫ _y in (0 : ℝ)..(1 / 2), (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num) ha intervalIntegrable_const hle
      _ = 1 / 2 := by simp
  have h2 : ∫ y in (1 / 2 : ℝ)..1, binEnt2 (1 / (1 + Real.exp (lam / y))) < 1 / 2 := by
    let g : ℝ → ℝ := fun y ↦ 1 - binEnt2 (1 / (1 + Real.exp (lam / y)))
    have hcont : ContinuousOn g (Set.Icc (1 / 2) 1) := by
      intro y hy
      have hy0 : y ≠ 0 := by linarith [hy.1]
      exact (continuousAt_const.sub (continuous_binEnt2.continuousAt.comp (continuousAt_const.div
        (continuousAt_const.add (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.div continuousAt_id hy0)))
        (add_pos one_pos (Real.exp_pos _)).ne'))).continuousWithinAt
    have hpos : ∀ y ∈ Set.Ioc (1 / 2 : ℝ) 1, 0 ≤ g y := fun y _ ↦ by
      have : binEnt2 (1 / (1 + Real.exp (lam / y))) ≤ 1 := binEnt2_le_one _
      dsimp only [g]; linarith
    have h34 : 0 < g (3 / 4) := by
      have hlt : 1 / (1 + Real.exp (lam / (3 / 4))) < 1 / 2 := by
        have hexp : 1 < Real.exp (lam / (3 / 4)) := Real.one_lt_exp_iff.mpr (by positivity)
        rw [div_lt_div_iff₀ (add_pos one_pos (Real.exp_pos _)) (by norm_num)]
        linarith
      have hb34 := binEnt2_lt_one_of_lt_half (by positivity) hlt
      dsimp only [g]; linarith
    have hpos_int := intervalIntegral.integral_pos (by norm_num : (1 / 2 : ℝ) < 1) hcont hpos
      ⟨3 / 4, by norm_num, h34⟩
    have hg_sub : ∫ y in (1 / 2 : ℝ)..1, g y =
        (∫ _y in (1 / 2 : ℝ)..1, (1 : ℝ)) -
          ∫ y in (1 / 2 : ℝ)..1, binEnt2 (1 / (1 + Real.exp (lam / y))) :=
      intervalIntegral.integral_sub intervalIntegrable_const hb
    rw [hg_sub] at hpos_int
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hpos_int
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals ha hb]
  linarith

/-- Continuity of `limitConst` on `(0, ∞)`. -/
theorem limitConst_continuousOn : ContinuousOn limitConst (Set.Ioi 0) := by
  intro lam₀ hlam₀
  have hlam₀_pos : 0 < lam₀ := hlam₀
  rw [ContinuousWithinAt]
  have hbound : IntervalIntegrable (fun _y : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have h_eq : limitConst = fun lam ↦ ∫ y in (0 : ℝ)..1, binEnt2 (1 / (1 + Real.exp (lam / y))) :=
    funext limitConst_def
  rw [h_eq]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun lam y ↦ binEnt2 (1 / (1 + Real.exp (lam / y))))
    (f := fun y ↦ binEnt2 (1 / (1 + Real.exp (lam₀ / y))))
    (l := 𝓝[Set.Ioi 0] lam₀)
    (bound := fun _y ↦ (1 : ℝ)) ?_ ?_ hbound ?_
  · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (by linarith : lam₀ / 2 < lam₀))] with lam hlam
    rw [Set.uIoc_of_le zero_le_one]
    exact (limitConst_intervalIntegrable (by linarith)).1.aestronglyMeasurable
  · filter_upwards with lam
    filter_upwards with y hy
    have hp : 1 / (1 + Real.exp (lam / y)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith [Real.exp_pos (lam / y)]) (by positivity)⟩
    rw [Real.norm_of_nonneg (binEnt2_nonneg_of_mem_Icc hp)]
    exact binEnt2_le_one _
  · filter_upwards with y hy
    have hy' : 0 < y := (Set.mem_Ioc.mp (by rwa [Set.uIoc_of_le zero_le_one] at hy)).1
    have hc : ContinuousAt (fun lam : ℝ ↦ binEnt2 (1 / (1 + Real.exp (lam / y)))) lam₀ :=
      continuous_binEnt2.continuousAt.comp (continuousAt_const.div (continuousAt_const.add
        (Real.continuous_exp.continuousAt.comp (continuousAt_id.div_const y))) (by positivity))
    exact hc.continuousWithinAt.tendsto

/-- As `λ → 0⁺`, `limitConst λ → 1`. -/
theorem limitConst_tendsto_one_atZero : Tendsto limitConst (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le1 : δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hcont_half : ContinuousAt (fun p : ℝ ↦ binEnt2 (1 / (1 + Real.exp p))) 0 :=
    continuous_binEnt2.continuousAt.comp
      (continuousAt_const.div (continuousAt_const.add Real.continuous_exp.continuousAt)
        (by positivity))
  have h0_val : binEnt2 (1 / (1 + Real.exp (0 : ℝ))) = 1 := by
    rw [Real.exp_zero, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, binEnt2_one_half]
  rw [Metric.continuousAt_iff] at hcont_half
  obtain ⟨η, hη_pos, hη_bound⟩ := hcont_half (ε / 2) (by linarith)
  refine ⟨η * δ, mul_pos hη_pos hδ_pos, fun lam hlam_pos hlam_dist ↦ ?_⟩
  have hlam0 : 0 < lam := hlam_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hlam0] at hlam_dist
  have hlt1 : limitConst lam < 1 := limitConst_lt_one hlam0
  rw [Real.dist_eq, abs_of_neg (by linarith), neg_sub]
  have hlb : 1 - ε < limitConst lam := by
    have hint := limitConst_intervalIntegrable hlam0
    have h1 : 0 ≤ ∫ y in (0 : ℝ)..δ, binEnt2 (1 / (1 + Real.exp (lam / y))) :=
      intervalIntegral.integral_nonneg hδ_pos.le fun y _ ↦
        binEnt2_nonneg_of_mem_Icc ⟨by positivity,
          div_le_one_of_le₀ (by linarith [Real.exp_pos (lam / y)]) (by positivity)⟩
    have h2 : (1 - ε / 2) * (1 - δ) ≤ ∫ y in δ..1, binEnt2 (1 / (1 + Real.exp (lam / y))) := by
      have hmono : ∀ y ∈ Set.Icc δ 1, 1 - ε / 2 ≤ binEnt2 (1 / (1 + Real.exp (lam / y))) := by
        intro y hy
        have hy_pos : 0 < y := lt_of_lt_of_le hδ_pos hy.1
        have hdiv : lam / y ≤ lam / δ := div_le_div_of_nonneg_left hlam0.le hδ_pos hy.1
        have hlt_η : dist (lam / y) 0 < η := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
          calc
            lam / y ≤ lam / δ := hdiv
            _ < (η * δ) / δ := div_lt_div_of_pos_right hlam_dist hδ_pos
            _ = η := mul_div_cancel_right₀ η hδ_pos.ne'
        have hclose := hη_bound hlt_η
        rw [h0_val, Real.dist_eq, abs_sub_lt_iff] at hclose
        linarith
      have hb := hint.mono_set (by
        rw [Set.uIcc_of_le hδ_le1, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_left hδ_pos.le)
      calc
        (1 - ε / 2) * (1 - δ) = ∫ _y in δ..1, (1 - ε / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in δ..1, binEnt2 (1 / (1 + Real.exp (lam / y))) :=
          intervalIntegral.integral_mono_on hδ_le1 intervalIntegrable_const hb hmono
    have ha := hint.mono_set (by
      rw [Set.uIcc_of_le hδ_pos.le, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_right hδ_le1)
    have hb := hint.mono_set (by
      rw [Set.uIcc_of_le hδ_le1, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_left hδ_pos.le)
    rw [limitConst_def, ← intervalIntegral.integral_add_adjacent_intervals ha hb]
    have hδ_half : δ ≤ ε / 2 := min_le_right _ _
    nlinarith
  linarith

/-- As `λ → ∞`, `limitConst λ → 0`. -/
theorem limitConst_tendsto_zero_atTop : Tendsto limitConst atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont_zero : ContinuousAt binEnt2 0 := continuous_binEnt2.continuousAt
  rw [Metric.continuousAt_iff] at hcont_zero
  obtain ⟨η, hη_pos, hη_bound⟩ := hcont_zero (ε / 2) (by linarith)
  refine ⟨max 1 (-Real.log η), fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hlam)
  have hpos : 0 < limitConst lam := limitConst_pos hlam_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos, limitConst_def]
  have hbound : ∀ᵐ y ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      binEnt2 (1 / (1 + Real.exp (lam / y))) ≤ ε / 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy0 : 0 < y := hy.1
    have hy1 : y ≤ 1 := hy.2
    have hp_lt : 1 / (1 + Real.exp (lam / y)) < η := by
      have hdiv : lam ≤ lam / y := le_div_self hlam_pos.le hy0 hy1
      have hexp_ge : 1 / η ≤ Real.exp (lam / y) := by
        have : -Real.log η ≤ lam := le_trans (le_max_right _ _) hlam
        calc
          1 / η = Real.exp (-Real.log η) := by rw [Real.exp_neg, Real.exp_log hη_pos, one_div]
          _ ≤ Real.exp lam := Real.exp_le_exp.mpr this
          _ ≤ Real.exp (lam / y) := Real.exp_le_exp.mpr hdiv
      calc
        1 / (1 + Real.exp (lam / y)) < 1 / Real.exp (lam / y) :=
          one_div_lt_one_div_of_lt (Real.exp_pos _) (by linarith)
        _ ≤ 1 / (1 / η) := one_div_le_one_div_of_le (by positivity) hexp_ge
        _ = η := one_div_one_div η
    have hdist : dist (1 / (1 + Real.exp (lam / y))) 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      exact hp_lt
    have hclose := hη_bound hdist
    have hb0 : binEnt2 0 = 0 := by simp [binEnt2_def]
    rw [hb0, Real.dist_eq, sub_zero, abs_of_nonneg (binEnt2_nonneg_of_mem_Icc ⟨by positivity,
      div_le_one_of_le₀ (by linarith [Real.exp_pos (lam / y)]) (by positivity)⟩)] at hclose
    exact hclose.le
  have hint := limitConst_intervalIntegrable hlam_pos
  have hle : ∫ y in (0 : ℝ)..1, binEnt2 (1 / (1 + Real.exp (lam / y))) ≤ ε / 2 := by
    calc
      ∫ y in (0 : ℝ)..1, binEnt2 (1 / (1 + Real.exp (lam / y)))
        ≤ ∫ _y in (0 : ℝ)..1, (ε / 2 : ℝ) := by
          rw [intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_of_le zero_le_one]
          exact MeasureTheory.integral_mono_ae hint.1
            (intervalIntegrable_const (a := (0 : ℝ)) (b := 1)).1 hbound
      _ = ε / 2 := by simp
  linarith

/-- For `λ > 0`, `0 < limitMean λ ≤ 1 / λ^2`. -/
theorem limitMean_le_inv_sq {lam : ℝ} (hlam : 0 < lam) : limitMean lam ≤ 1 / lam ^ 2 := by
  rw [limitMean_def]
  have hint := limitMean_intervalIntegrable hlam
  have hmono : ∀ y ∈ Set.Icc (0 : ℝ) 1, 1 / (y * (1 + Real.exp (lam / y))) ≤ 2 * y / lam ^ 2 := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · simp
    · exact limitMean_integrand_le hlam hy0
  calc
    ∫ y in (0 : ℝ)..1, 1 / (y * (1 + Real.exp (lam / y)))
      ≤ ∫ y in (0 : ℝ)..1, 2 * y / lam ^ 2 :=
        intervalIntegral.integral_mono_on zero_le_one hint
          (((continuous_const.mul continuous_id).div_const _).intervalIntegrable 0 1) hmono
    _ = 1 / lam ^ 2 := by
        have h : (fun y : ℝ ↦ 2 * y / lam ^ 2) = fun y ↦ (1 / lam ^ 2) * (2 * y) := by
          ext y; ring
        rw [h, intervalIntegral.integral_const_mul]
        have hint2 : ∫ y in (0 : ℝ)..1, 2 * y = 1 := by
          have : ∫ y in (0 : ℝ)..1, (2 : ℝ) * y = 2 * ∫ y in (0 : ℝ)..1, y :=
            intervalIntegral.integral_const_mul 2 _
          rw [this, integral_id]
          norm_num
        rw [hint2, mul_one]

/-- The unique parameter `λ(x) > 0` satisfying `limitMean (λ(x)) = x` for `x > 0`. -/
noncomputable def limitParam (x : ℝ) : ℝ :=
  if hx : 0 < x then (exists_unique_limitParam hx).exists.choose else 1

theorem limitParam_pos {x : ℝ} (hx : 0 < x) : 0 < limitParam x := by
  rw [limitParam]
  split_ifs
  exact (exists_unique_limitParam hx).exists.choose_spec.1

theorem limitMean_limitParam {x : ℝ} (hx : 0 < x) : limitMean (limitParam x) = x := by
  rw [limitParam]
  split_ifs
  exact (exists_unique_limitParam hx).exists.choose_spec.2

/-- `x ↦ limitParam x` is strictly decreasing on `(0, ∞)`. -/
theorem limitParam_strictAntiOn : StrictAntiOn limitParam (Set.Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  by_contra hle
  push Not at hle
  have hmean := limitMean_strictAntiOn.antitoneOn (limitParam_pos hx₁) (limitParam_pos hx₂) hle
  rw [limitMean_limitParam hx₁, limitMean_limitParam hx₂] at hmean
  linarith

/-- `x ↦ limitConst (limitParam x)` is strictly increasing on `(0, ∞)`. -/
theorem limitConst_limitParam_strictMonoOn :
    StrictMonoOn (fun x ↦ limitConst (limitParam x)) (Set.Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  exact limitConst_strictAntiOn (limitParam_pos hx₂) (limitParam_pos hx₁)
    (limitParam_strictAntiOn hx₁ hx₂ hlt)

/-- For `λ > 0`, `0 < limitMean λ`. -/
theorem limitMean_pos {lam : ℝ} (hlam : 0 < lam) : 0 < limitMean lam := by
  rw [limitMean_def]
  have hint := limitMean_intervalIntegrable hlam
  have ha := hint.mono_set (by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right (by norm_num))
  have hb := hint.mono_set (by
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_left (by norm_num))
  have h1 : 0 ≤ ∫ y in (0 : ℝ)..(1 / 2), 1 / (y * (1 + Real.exp (lam / y))) :=
    intervalIntegral.integral_nonneg (by norm_num) fun y hy ↦
      div_nonneg zero_le_one (mul_nonneg hy.1 (by positivity))
  have h2 : (1 / 2 : ℝ) * (1 / (1 + Real.exp (2 * lam))) ≤
      ∫ y in (1 / 2 : ℝ)..1, 1 / (y * (1 + Real.exp (lam / y))) := by
    have hmono : ∀ y ∈ Set.Icc (1 / 2 : ℝ) 1,
        1 / (1 + Real.exp (2 * lam)) ≤ 1 / (y * (1 + Real.exp (lam / y))) := by
      intro y hy
      have hy0 : 0 < y := by linarith [hy.1]
      have hdiv : lam / y ≤ 2 * lam := by
        rw [div_le_iff₀ hy0]
        nlinarith [hy.1, hlam]
      have hexp : 1 + Real.exp (lam / y) ≤ 1 + Real.exp (2 * lam) := by gcongr
      have hmul : y * (1 + Real.exp (lam / y)) ≤ 1 * (1 + Real.exp (2 * lam)) :=
        mul_le_mul hy.2 hexp (by positivity) (by norm_num)
      exact one_div_le_one_div_of_le (mul_pos hy0 (by positivity)) (by linarith)
    calc
      (1 / 2 : ℝ) * (1 / (1 + Real.exp (2 * lam)))
        = ∫ _y in (1 / 2 : ℝ)..1, (1 / (1 + Real.exp (2 * lam))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ y in (1 / 2 : ℝ)..1, 1 / (y * (1 + Real.exp (lam / y))) :=
          intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hb hmono
  rw [← intervalIntegral.integral_add_adjacent_intervals ha hb]
  have hpos_rhs : 0 < (1 / 2 : ℝ) * (1 / (1 + Real.exp (2 * lam))) := by positivity
  linarith

/-- As `x → 0⁺`, `limitParam x → ∞`. -/
theorem limitParam_tendsto_atTop_atZero : Tendsto limitParam (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  let B := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB_ge : M ≤ B := le_max_left _ _
  have hmeanB_pos : 0 < limitMean B := limitMean_pos hB_pos
  rw [eventually_nhdsWithin_iff]
  filter_upwards [gt_mem_nhds hmeanB_pos] with x hx_lt hx_pos
  have hx0 : 0 < x := hx_pos
  have hlam : B < limitParam x := by
    by_contra hle
    push Not at hle
    have h1 := limitMean_strictAntiOn.antitoneOn (limitParam_pos hx0) hB_pos hle
    rw [limitMean_limitParam hx0] at h1
    linarith
  linarith

/-- As `x → ∞`, `limitParam x → 0⁺`. -/
theorem limitParam_tendsto_zero_atTop : Tendsto limitParam atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, eventually_atTop.mpr ⟨1, fun x hx ↦ limitParam_pos (by linarith)⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := limitMean (ε / 2) + 1
  refine ⟨M, fun x hx ↦ ?_⟩
  have hM_pos : 0 < M := by
    have : 0 ≤ limitMean (ε / 2) := by
      rw [limitMean_def]
      exact intervalIntegral.integral_nonneg zero_le_one fun y hy ↦
        div_nonneg zero_le_one (mul_nonneg hy.1 (by positivity))
    linarith
  have hx_pos : 0 < x := lt_of_lt_of_le hM_pos hx
  have hlt : limitParam x < ε / 2 := by
    by_contra hle
    push Not at hle
    have h1 :=
      limitMean_strictAntiOn.antitoneOn (by linarith : 0 < ε / 2) (limitParam_pos hx_pos) hle
    rw [limitMean_limitParam hx_pos] at h1
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos (limitParam_pos hx_pos)]
  linarith

/-- As `x → 0⁺`, `c_x = limitConst (limitParam x) → 0`. -/
theorem limitConst_limitParam_tendsto_zero :
    Tendsto (fun x ↦ limitConst (limitParam x)) (𝓝[>] 0) (𝓝 0) :=
  limitConst_tendsto_zero_atTop.comp limitParam_tendsto_atTop_atZero

/-- As `x → ∞`, `c_x = limitConst (limitParam x) → 1`. -/
theorem limitConst_limitParam_tendsto_one :
    Tendsto (fun x ↦ limitConst (limitParam x)) atTop (𝓝 1) :=
  limitConst_tendsto_one_atZero.comp limitParam_tendsto_zero_atTop

private lemma riemannSum_tendsto_integral {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ m ∈ Finset.Icc 1 n, g ((m : ℝ) / n))
      atTop (𝓝 (∫ y in (0 : ℝ)..1, g y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn g (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_delta : (1 : ℝ) / n < δ := (div_lt_comm₀ hδ_pos hn_pos).mp
    (lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left _ _) hn))
  have hint_g : IntervalIntegrable g volume 0 1 := by
    refine hg.intervalIntegrable_of_Icc zero_le_one
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) / n
  have hf_sub : ∀ k ∈ Finset.range n,
      IntervalIntegrable g volume (f k) (f (k + 1)) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    refine hint_g.mono_set ?_
    rw [Set.uIcc_of_le (by dsimp [f]; gcongr; exact Nat.le_succ k), Set.uIcc_of_le zero_le_one]
    refine Set.Icc_subset_Icc (by dsimp [f]; positivity) ?_
    dsimp [f]
    rw [div_le_one hn_pos]
    exact_mod_cast hk_lt
  have hsplit : ∫ y in (0 : ℝ)..1, g y =
      ∑ k ∈ Finset.range n, ∫ y in f k..f (k + 1), g y := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := f) (n := n)
      fun k hk ↦ hf_sub k (Finset.mem_range.mpr hk)
    have hf0 : f 0 = 0 := by simp [f]
    have hfn : f n = 1 := by simp [f, div_self hn_pos.ne']
    rw [hf0, hfn] at h
    exact h.symm
  have hsum_eq : (1 / (n : ℝ)) * ∑ m ∈ Finset.Icc 1 n, g ((m : ℝ) / n) =
      ∑ k ∈ Finset.range n, ∫ _y in f k..f (k + 1), g (f (k + 1)) := by
    have h1 : ∀ k ∈ Finset.range n,
        ∫ _y in f k..f (k + 1), g (f (k + 1)) = (1 / (n : ℝ)) * g (f (k + 1)) := by
      intro k _
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hsub : f (k + 1) - f k = 1 / (n : ℝ) := by
        dsimp [f]; push_cast; ring
      rw [hsub, mul_comm]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      exact Finset.mem_range.mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ h
      rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have : m - 1 + 1 = m := by omega
      simp [f, this]
  rw [hsum_eq, hsplit, Real.dist_eq, ← Finset.sum_sub_distrib]
  have hpiece : ∀ k ∈ Finset.range n,
      ‖(∫ _y in f k..f (k + 1), g (f (k + 1))) - ∫ y in f k..f (k + 1), g y‖ ≤
        (ε / 2) * (1 / (n : ℝ)) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hle_fk : f k ≤ f (k + 1) := by dsimp [f]; gcongr; exact Nat.le_succ k
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hf_sub k hk)]
    have hbound : ∀ y ∈ Set.Icc (f k) (f (k + 1)), ‖g (f (k + 1)) - g y‖ ≤ ε / 2 := by
      intro y hy
      have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨le_trans (by dsimp [f]; positivity) hy.1, le_trans hy.2 ?_⟩
        dsimp [f]; rw [div_le_one hn_pos]; exact_mod_cast hk_lt
      have hk01 : f (k + 1) ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by dsimp [f]; positivity, ?_⟩
        dsimp [f]; rw [div_le_one hn_pos]; exact_mod_cast hk_lt
      have hdist : dist (f (k + 1)) y < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.2)]
        have hsub : f (k + 1) - f k = 1 / (n : ℝ) := by dsimp [f]; push_cast; ring
        linarith [hy.1]
      exact (hδ (f (k + 1)) hk01 y hy01 hdist).le
    calc
      ‖∫ y in f k..f (k + 1), (g (f (k + 1)) - g y)‖
        ≤ (ε / 2) * |f (k + 1) - f k| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
            rw [Set.uIoc_of_le hle_fk] at hy
            exact hbound y ⟨hy.1.le, hy.2⟩
      _ = (ε / 2) * (1 / (n : ℝ)) := by
          have hsub : f (k + 1) - f k = 1 / (n : ℝ) := by dsimp [f]; push_cast; ring
          rw [hsub, abs_of_nonneg (by positivity)]
  calc
    |∑ k ∈ Finset.range n, ((∫ _y in f k..f (k + 1), g (f (k + 1))) -
        ∫ y in f k..f (k + 1), g y)|
      ≤ ∑ k ∈ Finset.range n, ‖(∫ _y in f k..f (k + 1), g (f (k + 1))) -
          ∫ y in f k..f (k + 1), g y‖ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, (ε / 2) * (1 / (n : ℝ)) := Finset.sum_le_sum hpiece
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hn_pos.ne']
    _ < ε := by linarith

/-- For fixed `λ > 0`, `optEnt λ n / n → limitConst λ` as `n → ∞`. -/
theorem limitConst_riemannSum_tendsto {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦ optEnt lam n / n) atTop (𝓝 (limitConst lam)) := by
  let g : ℝ → ℝ := fun y ↦ if y ≤ 0 then 0 else binEnt2 (1 / (1 + Real.exp (lam / y)))
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · rw [ContinuousWithinAt, show g 0 = 0 by simp [g]]
      have hp_lim : Tendsto (fun z : ℝ ↦ if z ≤ 0 then 0 else 1 / (1 + Real.exp (lam / z)))
          (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
        have hbound : ∀ᶠ z in 𝓝[Set.Icc 0 1] (0 : ℝ),
            0 ≤ (if z ≤ 0 then (0 : ℝ) else 1 / (1 + Real.exp (lam / z))) ∧
            (if z ≤ 0 then (0 : ℝ) else 1 / (1 + Real.exp (lam / z))) ≤ z / lam := by
          filter_upwards [self_mem_nhdsWithin] with z hz
          split_ifs with hz0
          · have hz_eq : z = 0 := le_antisymm hz0 hz.1
            subst hz_eq; simp
          · have hz_pos : 0 < z := lt_of_not_ge hz0
            refine ⟨by positivity, ?_⟩
            have h1 : lam / z ≤ 1 + Real.exp (lam / z) := by
              linarith [Real.add_one_le_exp (lam / z)]
            calc
              1 / (1 + Real.exp (lam / z)) ≤ 1 / (lam / z) :=
                one_div_le_one_div_of_le (by positivity) h1
              _ = z / lam := one_div_div lam z
        have hlim2 : Tendsto (fun z : ℝ ↦ z / lam) (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
          have hc : Continuous (fun z : ℝ ↦ z / lam) := continuous_id.div_const _
          simpa using (hc.continuousWithinAt (s := Set.Icc 0 1) (x := 0)).tendsto
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2
          (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
      have hbin := (continuous_binEnt2.continuousAt.tendsto).comp hp_lim
      have hb0 : binEnt2 0 = 0 := by simp [binEnt2_def]
      rw [hb0] at hbin
      refine hbin.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z _
      dsimp only [g, Function.comp_apply]
      split_ifs with hz0 <;> simp [binEnt2_def]
    · have hg_at : ContinuousAt g y := by
        have hev : g =ᶠ[𝓝 y] fun z ↦ binEnt2 (1 / (1 + Real.exp (lam / z))) := by
          filter_upwards [lt_mem_nhds hy0] with z hz
          simp [g, not_le.mpr hz]
        refine ContinuousAt.congr ?_ hev.symm
        exact continuous_binEnt2.continuousAt.comp (continuousAt_const.div (continuousAt_const.add
          (Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hy0.ne')))
          (add_pos one_pos (Real.exp_pos _)).ne')
      exact hg_at.continuousWithinAt
  have hriem := riemannSum_tendsto_integral hg_cont
  have hint_eq : ∫ y in (0 : ℝ)..1, g y = limitConst lam := by
    rw [limitConst_def]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with y hy
    have hy' : 0 < y := (Set.mem_Ioc.mp (by rwa [Set.uIoc_of_le zero_le_one] at hy)).1
    simp [g, not_le.mpr hy']
  rw [hint_eq] at hriem
  refine hriem.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [optEnt_def, div_eq_mul_inv, mul_comm, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hdiv_pos : 0 < (m : ℝ) / n := div_pos hm_pos hn_pos
  dsimp only [g]
  split_ifs with h
  · linarith
  · rw [optProb_def]
    congr 2
    field_simp [hm_pos.ne', hn_pos.ne']

/-- For fixed `λ > 0`, `∑_{m=1}^n optProb λ m n / m → limitMean λ` as `n → ∞`. -/
theorem limitMean_riemannSum_tendsto {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦ ∑ m ∈ Finset.Icc 1 n, optProb lam m n / m)
      atTop (𝓝 (limitMean lam)) := by
  let g : ℝ → ℝ := fun y ↦ if y ≤ 0 then 0 else 1 / (y * (1 + Real.exp (lam / y)))
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · rw [ContinuousWithinAt, show g 0 = 0 by simp [g]]
      have hbound : ∀ᶠ z in 𝓝[Set.Icc 0 1] (0 : ℝ), 0 ≤ g z ∧ g z ≤ 2 * z / lam ^ 2 := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        dsimp only [g]
        split_ifs with hz0
        · have hz_eq : z = 0 := le_antisymm hz0 hz.1
          subst hz_eq; simp
        · have hz_pos : 0 < z := lt_of_not_ge hz0
          exact ⟨by positivity, limitMean_integrand_le hlam hz_pos⟩
      have hlim2 : Tendsto (fun z : ℝ ↦ 2 * z / lam ^ 2) (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
        have hc : Continuous (fun z : ℝ ↦ 2 * z / lam ^ 2) :=
          (continuous_const.mul continuous_id).div_const _
        simpa using (hc.continuousWithinAt (s := Set.Icc 0 1) (x := 0)).tendsto
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2
        (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
    · have hg_at : ContinuousAt g y := by
        have hev : g =ᶠ[𝓝 y] fun z ↦ 1 / (z * (1 + Real.exp (lam / z))) := by
          filter_upwards [lt_mem_nhds hy0] with z hz
          simp [g, not_le.mpr hz]
        refine ContinuousAt.congr ?_ hev.symm
        have hmul : ContinuousAt (fun z ↦ z * (1 + Real.exp (lam / z))) y :=
          continuousAt_id.mul (continuousAt_const.add (Real.continuous_exp.continuousAt.comp
            (continuousAt_const.div continuousAt_id hy0.ne')))
        exact continuousAt_const.div hmul (mul_pos hy0 (add_pos one_pos (Real.exp_pos _))).ne'
      exact hg_at.continuousWithinAt
  have hriem := riemannSum_tendsto_integral hg_cont
  have hint_eq : ∫ y in (0 : ℝ)..1, g y = limitMean lam := by
    rw [limitMean_def]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with y hy
    have hy' : 0 < y := (Set.mem_Ioc.mp (by rwa [Set.uIoc_of_le zero_le_one] at hy)).1
    simp [g, not_le.mpr hy']
  rw [hint_eq] at hriem
  refine hriem.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hdiv_pos : 0 < (m : ℝ) / n := div_pos hm_pos hn_pos
  dsimp only [g]
  split_ifs with h
  · linarith
  · rw [optProb_def]
    field_simp [hm_pos.ne', hn_pos.ne']

/-- Asymptotic upper bound on `egyptianCountLe n x` for every `x > 0`:
for every `ε > 0`, for all sufficiently large `n`,
`egyptianCountLe n x ≤ 2 ^ ((limitConst (limitParam x) + ε) * n)`. -/
theorem egyptianCountLe_upper_asymptotic {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (egyptianCountLe n x : ℝ) ≤ (2 : ℝ) ^ ((limitConst (limitParam x) + ε) * n) := by
  let lam := limitParam x
  have hlam : 0 < lam := limitParam_pos hx
  have hcont : ContinuousWithinAt limitConst (Set.Ioi 0) lam := limitConst_continuousOn lam hlam
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (ε / 2) (by linarith)
  let lam' : ℝ := max (lam / 2) (lam - δ / 2)
  have hlam'_pos : 0 < lam' := lt_of_lt_of_le (half_pos hlam) (le_max_left _ _)
  have hlam'_lt : lam' < lam := max_lt (by linarith) (by linarith)
  have hlam'_dist : dist lam' lam < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith), neg_sub]
    have : lam - δ / 2 ≤ lam' := le_max_right _ _
    linarith
  have hconst_close : limitConst lam' < limitConst lam + ε / 2 := by
    have h := hδ hlam'_pos hlam'_dist
    rw [Real.dist_eq, abs_sub_lt_iff] at h
    linarith
  have hmean_gt : x < limitMean lam' := by
    rw [← limitMean_limitParam hx]
    exact limitMean_strictAntiOn hlam'_pos hlam hlam'_lt
  have hmean_ev : ∀ᶠ n : ℕ in atTop, x ≤ ∑ m ∈ Finset.Icc 1 n, optProb lam' m n / m := by
    have h := (limitMean_riemannSum_tendsto hlam'_pos).eventually (lt_mem_nhds hmean_gt)
    exact h.mono fun n hn ↦ hn.le
  have hent_ev : ∀ᶠ n : ℕ in atTop, optEnt lam' n / n < limitConst lam + ε / 2 := by
    have h := (limitConst_riemannSum_tendsto hlam'_pos).eventually (gt_mem_nhds hconst_close)
    exact h
  filter_upwards [hmean_ev, hent_ev, eventually_ge_atTop 1] with n hn_mean hn_ent hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let xn : ℝ := ∑ m ∈ Finset.Icc 1 n, optProb lam' m n / m
  have hle_count : egyptianCountLe n x ≤ egyptianCountLe n xn := by
    rw [egyptianCountLe_def, egyptianCountLe_def]
    refine Finset.card_le_card fun A hA ↦ ?_
    rw [Finset.mem_filter] at hA ⊢
    exact ⟨hA.1, hA.2.trans hn_mean⟩
  have hupper := lem_main_ent_upper (n := n) (c := lam') (x := xn) hlam'_pos rfl
  have hexp_le : optEnt lam' n ≤ (limitConst lam + ε) * n := by
    have h1 : optEnt lam' n < (limitConst lam + ε / 2) * n := (div_lt_iff₀ hn_pos).mp hn_ent
    nlinarith
  calc
    (egyptianCountLe n x : ℝ) ≤ (egyptianCountLe n xn : ℝ) := by exact_mod_cast hle_count
    _ ≤ (2 : ℝ) ^ optEnt lam' n := hupper
    _ ≤ (2 : ℝ) ^ ((limitConst lam + ε) * n) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le

end Papers.arxiv_2404_16016
