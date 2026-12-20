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
public import Papers.arxiv_2404_16016.Entropy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Entropy Lower Bound (`lem:main-ent`, Section 2)

Formalization of the lower bound half of Lemma 1 (`lem:main-ent`, `conlon_2025.tex:154-307`):

* `lem_main_ent_lower`: for any `c > 0` and `ε > 0`, for all sufficiently large `n` and every
  `U ⊆ Finset.Icc 1 n`, the number of subsets `A ⊆ Finset.Icc 1 n \ U` with
  `egyptianSum A ≤ ∑ m ∈ Finset.Icc 1 n, optProb c m n / m` is at least
  `2 ^ (optEnt c n - U.card - ε * n)`, proved via `lem_B_E` (Berry–Esseen).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2404_16016

private noncomputable def coordBern (c : ℝ) (n : ℕ) (j : Fin n) : Measure Bool :=
  ENNReal.ofReal (optProb c (j.1 + 1) n) • Measure.dirac true +
    ENNReal.ofReal (1 - optProb c (j.1 + 1) n) • Measure.dirac false

private instance (c : ℝ) (n : ℕ) (j : Fin n) : IsProbabilityMeasure (coordBern c n j) := by
  constructor
  rw [coordBern, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, ← ENNReal.ofReal_add (optProb_pos c (j.1 + 1) n).le
      (sub_nonneg.mpr (optProb_lt_one c (j.1 + 1) n).le),
    add_sub_cancel, ENNReal.ofReal_one]

private noncomputable def prodBern (c : ℝ) (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi (coordBern c n)

private instance (c : ℝ) (n : ℕ) : IsProbabilityMeasure (prodBern c n) := by
  dsimp [prodBern]; infer_instance

private lemma integral_coordBern (c : ℝ) (n : ℕ) (j : Fin n) (f : Bool → ℝ) :
    ∫ b, f b ∂(coordBern c n j) =
      optProb c (j.1 + 1) n * f true + (1 - optProb c (j.1 + 1) n) * f false := by
  rw [coordBern, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (optProb_pos c (j.1 + 1) n).le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (optProb_lt_one c (j.1 + 1) n).le),
    smul_eq_mul, smul_eq_mul]
  · exact Integrable.smul_measure Integrable.of_finite (by simp)
  · exact Integrable.smul_measure Integrable.of_finite (by simp)

private lemma coordBern_real_singleton (c : ℝ) (n : ℕ) (j : Fin n) (b : Bool) :
    (coordBern c n j).real {b} =
      if b then optProb c (j.1 + 1) n else 1 - optProb c (j.1 + 1) n := by
  rw [Measure.real_def, coordBern, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  cases b
  · simp [ENNReal.toReal_ofReal (sub_nonneg.mpr (optProb_lt_one c (j.1 + 1) n).le)]
  · simp [ENNReal.toReal_ofReal (optProb_pos c (j.1 + 1) n).le]

private lemma cdf_gaussianReal_zero : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
  rw [cdf_eq_real]
  have hsym : Measure.map Neg.neg (gaussianReal 0 1) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg]
    simp
  have hIic : (gaussianReal 0 1).real (Set.Iic 0) = (gaussianReal 0 1).real (Set.Ici 0) := by
    conv_lhs => rw [← hsym]
    rw [Measure.real_def, Measure.map_apply measurable_neg measurableSet_Iic,
      show Neg.neg ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 by ext x; simp, Measure.real_def]
  have h0 : (gaussianReal 0 1).real {0} = 0 := by
    rw [Measure.real_def, gaussianReal_of_var_ne_zero 0 one_ne_zero]
    simp
  have hunion : Set.Iic (0 : ℝ) ∪ Set.Ici 0 = Set.univ := by
    ext x; simp
  have hinter : Set.Iic (0 : ℝ) ∩ Set.Ici 0 = {0} := by
    ext x; simp [le_antisymm_iff]
  have hadd := measureReal_union_add_inter (μ := gaussianReal 0 1) measurableSet_Ici
    (s := Set.Iic 0) (t := Set.Ici 0)
  rw [hunion, hinter, h0, add_zero, Measure.real_def, measure_univ, ENNReal.toReal_one,
    ← hIic] at hadd
  linarith

private lemma cdf_gaussianReal_neg_three_le : cdf (gaussianReal 0 1) (-3) ≤ 1 / 9 := by
  rw [cdf_eq_real]
  have hsub : Set.Iic (-3 : ℝ) ⊆ {x : ℝ | 3 ≤ |x|} := by
    intro x hx
    rw [Set.mem_Iic] at hx
    rw [Set.mem_ofPred_eq, abs_of_nonpos (by linarith)]
    linarith
  have hm := measureReal_mono hsub (μ := gaussianReal 0 1)
  have hcheb : (9 : ℝ) * (gaussianReal 0 1).real {x : ℝ | 3 ≤ |x|} ≤
      ∫ x, x ^ 2 ∂(gaussianReal 0 1) := by
    have hmul := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1)
      (f := fun x : ℝ ↦ x ^ 2) (ae_of_all _ fun x ↦ sq_nonneg x)
      (memLp_id_gaussianReal 2).integrable_sq 9
    have hset : {x : ℝ | 3 ≤ |x|} = {x : ℝ | 9 ≤ x ^ 2} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, sq_le_sq, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [← hset] at hmul
    simp only [Measure.real_def] at hmul ⊢
    exact hmul
  have hint : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
    have hmean : ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
    dsimp [id] at hvar
    rw [hmean, zero_pow two_ne_zero, sub_zero] at hvar
    simpa using hvar
  linarith

private lemma sum_inv_sq_le_two_sub {K : ℕ} (hK : 1 ≤ K) :
    ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 - 1 / (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    have hsplit : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hstep : (1 : ℝ) / ((K + 1 : ℕ) : ℝ) ^ 2 ≤
        1 / (K : ℝ) - 1 / ((K + 1 : ℕ) : ℝ) := by
      push_cast
      have : 1 / (K : ℝ) - 1 / ((K : ℝ) + 1) = 1 / ((K : ℝ) * (K + 1)) := by
        field_simp [hKpos.ne']
        ring
      rw [this]
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      nlinarith
    linarith

private lemma prodBern_weight_eq_subset_weight (c : ℝ) (n : ℕ) (ω : Fin n → Bool) :
    let A : Finset ℕ := (Finset.univ.filter fun j : Fin n ↦ ω j).image (fun j ↦ j.1 + 1)
    (prodBern c n).real {ω} =
      (∏ m ∈ A, optProb c m n) * ∏ m ∈ Finset.Icc 1 n \ A, (1 - optProb c m n) := by
  intro A
  have hsing : ({ω} : Set (Fin n → Bool)) = Set.pi Set.univ fun j ↦ ({ω j} : Set Bool) := by
    ext ω'; simp [funext_iff]
  rw [Measure.real_def, hsing, prodBern, Measure.pi_pi]
  simp only [ENNReal.toReal_prod]
  have hcoord : ∀ j : Fin n, ((coordBern c n j) {ω j}).toReal =
      if ω j then optProb c (j.1 + 1) n else 1 - optProb c (j.1 + 1) n := fun j ↦ by
    simpa [Measure.real_def] using coordBern_real_singleton c n j (ω j)
  simp_rw [hcoord]
  rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun j ↦ ω j)]
  congr 1
  · refine Finset.prod_bij (fun j _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
    · intro j₁ _ j₂ _ h; ext; omega
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
    · intro j hj
      have hj' : ω j = true := (Finset.mem_filter.mp hj).2
      simp [hj']
  · refine Finset.prod_bij (fun j _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_sdiff, Finset.mem_Icc]
      refine ⟨⟨by omega, j.2⟩, ?_⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j', hj', heq⟩
      have : j' = j := Fin.ext (by omega)
      subst this
      exact hj.2 (Finset.mem_filter.mp hj').2
    · intro j₁ _ j₂ _ h; ext; omega
    · intro m hm
      rw [Finset.mem_sdiff, Finset.mem_Icc] at hm
      let j : Fin n := ⟨m - 1, by omega⟩
      have hj_not : ¬ ω j := by
        intro htrue
        apply hm.2
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, htrue⟩,
          by dsimp [j]; omega⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_not⟩, by dsimp [j]; omega⟩
    · intro j hj
      have hj' : ¬ ω j := (Finset.mem_filter.mp hj).2
      simp [hj']

private lemma subset_weight_le_of_sum_ge {n : ℕ} {c x : ℝ} (hc : 0 < c)
    (hmean : ∑ m ∈ Finset.Icc 1 n, optProb c m n / m = x)
    {A : Finset ℕ} (hAsub : A ⊆ Finset.Icc 1 n) {Δ : ℝ} (hΔ : x - Δ ≤ egyptianSum A) :
    (∏ m ∈ A, optProb c m n) * ∏ m ∈ Finset.Icc 1 n \ A, (1 - optProb c m n) ≤
      (2 : ℝ) ^ (-optEnt c n + (c * n / Real.log 2) * Δ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let w : ℝ := (∏ m ∈ A, optProb c m n) * ∏ m ∈ Finset.Icc 1 n \ A, (1 - optProb c m n)
  have hw_pos : 0 < w := mul_pos (Finset.prod_pos fun m _ ↦ optProb_pos c m n)
    (Finset.prod_pos fun m _ ↦ sub_pos.mpr (optProb_lt_one c m n))
  rw [Real.rpow_def_of_pos two_pos, ← Real.log_le_log_iff hw_pos (Real.exp_pos _), Real.log_exp]
  have hmul : w = (∏ m ∈ A, (optProb c m n / (1 - optProb c m n))) *
      ∏ m ∈ Finset.Icc 1 n, (1 - optProb c m n) := by
    have hpart := Finset.prod_sdiff hAsub (f := fun m ↦ 1 - optProb c m n)
    dsimp only [w]
    rw [← hpart]
    have hdiv : (∏ m ∈ A, optProb c m n / (1 - optProb c m n)) *
        (∏ m ∈ A, (1 - optProb c m n)) = ∏ m ∈ A, optProb c m n := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      exact div_mul_cancel₀ _ (sub_pos.mpr (optProb_lt_one c m n)).ne'
    calc
      (∏ m ∈ A, optProb c m n) * ∏ m ∈ Finset.Icc 1 n \ A, (1 - optProb c m n)
        = ((∏ m ∈ A, optProb c m n / (1 - optProb c m n)) * ∏ m ∈ A, (1 - optProb c m n)) *
            ∏ m ∈ Finset.Icc 1 n \ A, (1 - optProb c m n) := by rw [hdiv]
      _ = (∏ m ∈ A, optProb c m n / (1 - optProb c m n)) *
            ((∏ m ∈ Finset.Icc 1 n \ A, (1 - optProb c m n)) *
              ∏ m ∈ A, (1 - optProb c m n)) := by ring
  have hlog_w : Real.log w =
      ∑ m ∈ A, Real.log (optProb c m n / (1 - optProb c m n)) +
        ∑ m ∈ Finset.Icc 1 n, Real.log (1 - optProb c m n) := by
    rw [hmul, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun m _ ↦ div_ne_zero
      (optProb_pos c m n).ne' (sub_pos.mpr (optProb_lt_one c m n)).ne')
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ (sub_pos.mpr (optProb_lt_one c m n)).ne'),
      Real.log_prod (fun m _ ↦ div_ne_zero (optProb_pos c m n).ne'
        (sub_pos.mpr (optProb_lt_one c m n)).ne'),
      Real.log_prod (fun m _ ↦ (sub_pos.mpr (optProb_lt_one c m n)).ne')]
  have hratio : ∀ m : ℕ, Real.log (optProb c m n / (1 - optProb c m n)) = -(c * n / m) := by
    intro m
    rw [optProb_def]
    have h1 : 1 - 1 / (1 + Real.exp (c * n / m)) =
        Real.exp (c * n / m) / (1 + Real.exp (c * n / m)) := by
      have hexp : 0 < Real.exp (c * n / m) := Real.exp_pos _
      field_simp
      ring
    rw [h1, div_div_div_cancel_right₀ (by positivity), one_div, Real.log_inv, Real.log_exp]
  have hsum_A : ∑ m ∈ A, Real.log (optProb c m n / (1 - optProb c m n)) =
      -(c * n) * egyptianSum A := by
    simp_rw [hratio]
    rw [egyptianSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have h_ent_eq : optEnt c n * Real.log 2 =
      c * n * x - ∑ m ∈ Finset.Icc 1 n, Real.log (1 - optProb c m n) := by
    rw [optEnt_def]
    simp_rw [binEnt2_def]
    rw [← Finset.sum_div, div_mul_cancel₀ _ hlog2.ne']
    have hterm : ∀ m ∈ Finset.Icc 1 n, Real.binEntropy (optProb c m n) =
        c * n * (optProb c m n / m) - Real.log (1 - optProb c m n) := by
      intro m _
      have hp0 := optProb_pos c m n
      have hp1 := optProb_lt_one c m n
      have h1p0 : 0 < 1 - optProb c m n := sub_pos.mpr hp1
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
      dsimp only
      have hlog_p : Real.log (optProb c m n) = -(c * n / m) + Real.log (1 - optProb c m n) := by
        have := hratio m
        rw [Real.log_div hp0.ne' h1p0.ne'] at this
        linarith
      rw [hlog_p]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean]
  have hmul_le : -(c * n) * egyptianSum A ≤ -(c * n) * (x - Δ) := by
    nlinarith [show 0 ≤ c * n by positivity]
  have h2 : (-optEnt c n + (c * n / Real.log 2) * Δ) * Real.log 2 =
      -(optEnt c n * Real.log 2) + c * n * Δ := by
    field_simp [hlog2.ne']
  rw [hlog_w, hsum_A, mul_comm (Real.log 2) _, h2, h_ent_eq]
  linarith

private noncomputable def bernRV (c : ℝ) (n : ℕ) (j : ℕ) (ω : Fin n → Bool) : ℝ :=
  if hj : j < n then ((if ω ⟨j, hj⟩ then (1 : ℝ) else 0) - optProb c (j + 1) n) / (j + 1)
  else 0

private noncomputable def bernSum (c : ℝ) (n : ℕ) (ω : Fin n → Bool) : ℝ :=
  ∑ j ∈ Finset.range n, bernRV c n j ω

private lemma bern_prob_mid {c B : ℝ} {n : ℕ} (hB_pos : 0 < B)
    (hBE_y : ∀ y : ℝ,
      |(prodBern c n).real {ω | B⁻¹ * bernSum c n ω ≤ y} - cdf (gaussianReal 0 1) y| ≤ 1 / 18) :
    (1 / 4 : ℝ) ≤ (prodBern c n).real {ω | -3 * B < bernSum c n ω ∧ bernSum c n ω ≤ 0} := by
  have hP_le0 : 1 / 2 - 1 / 18 ≤ (prodBern c n).real {ω | bernSum c n ω ≤ 0} := by
    have h := hBE_y 0
    rw [cdf_gaussianReal_zero, abs_sub_le_iff] at h
    have heq : {ω | B⁻¹ * bernSum c n ω ≤ 0} = {ω | bernSum c n ω ≤ 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun hle ↦ by nlinarith [inv_pos.mpr hB_pos],
        fun hle ↦ mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hB_pos.le) hle⟩
    rw [heq] at h
    linarith
  have hP_le3B : (prodBern c n).real {ω | bernSum c n ω ≤ -3 * B} ≤ 1 / 9 + 1 / 18 := by
    have h := hBE_y (-3)
    rw [abs_sub_le_iff] at h
    have heq : {ω | B⁻¹ * bernSum c n ω ≤ -3} = {ω | bernSum c n ω ≤ -3 * B} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun hle ↦ by nlinarith [mul_inv_cancel₀ hB_pos.ne'],
        fun hle ↦ by nlinarith [inv_pos.mpr hB_pos, mul_inv_cancel₀ hB_pos.ne']⟩
    rw [heq] at h
    linarith [cdf_gaussianReal_neg_three_le]
  have hset_eq : {ω | -3 * B < bernSum c n ω ∧ bernSum c n ω ≤ 0} =
      {ω | bernSum c n ω ≤ 0} \ {ω | bernSum c n ω ≤ -3 * B} := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_le, and_comm]
  have hsub : {ω | bernSum c n ω ≤ -3 * B} ⊆ {ω | bernSum c n ω ≤ 0} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  rw [hset_eq, measureReal_sdiff hsub MeasurableSet.of_discrete]
  linarith

private lemma bern_pow_card_ge {E : ℝ} {M : ℕ}
    (h : (1 / 4 : ℝ) ≤ (M : ℝ) * (2 : ℝ) ^ (-E)) :
    (2 : ℝ) ^ (E - 2) ≤ (M : ℝ) := by
  have hpow_pos : 0 < (2 : ℝ) ^ (-E) := Real.rpow_pos_of_pos two_pos _
  have hdiv : (1 / 4 : ℝ) / (2 : ℝ) ^ (-E) ≤ (M : ℝ) := (div_le_iff₀ hpow_pos).mpr h
  have heq : (1 / 4 : ℝ) / (2 : ℝ) ^ (-E) = (2 : ℝ) ^ (E - 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg two_pos.le, neg_neg, show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ)
      by norm_num, ← Real.rpow_add two_pos]
    congr 1
    ring
  rwa [heq] at hdiv

private lemma lem_main_ent_lower_core {c ε : ℝ} {n : ℕ} (hc : 0 < c) (_hε : 0 < ε) (hn6 : 6 ≤ n)
    (hbe_small : 27 * ((2 + 8 / c ^ 3) * (Real.log n) ^ 3 / (n : ℝ) ^ 2) /
      (√((1 / (6 * (1 + Real.exp (2 * c)))) / n)) ^ 3 ≤ 1 / 18)
    (hexp_small : (3 * c / Real.log 2) *
      √((2 + 4 / c ^ 2) * (Real.log n) ^ 2 / n) + 2 / (n : ℝ) ≤ ε)
    (U : Finset ℕ) (_hU_sub : U ⊆ Finset.Icc 1 n) :
    (2 : ℝ) ^ (optEnt c n - U.card - ε * n) ≤
      ((((Finset.Icc 1 n \ U).powerset.filter fun A ↦
        egyptianSum A ≤ ∑ m ∈ Finset.Icc 1 n, optProb c m n / m).card : ℕ) : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let cLow : ℝ := 1 / (6 * (1 + Real.exp (2 * c)))
  have hcLow_pos : 0 < cLow := by positivity
  let cM : ℝ := 2 + 8 / c ^ 3
  let cB : ℝ := 2 + 4 / c ^ 2
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn_ge1 : 1 ≤ Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact (Real.log_le_log (Real.exp_pos 1) (lt_of_lt_of_le hexp1 h3).le).trans'
      (by rw [Real.log_exp])
  let x_n : ℝ := ∑ m ∈ Finset.Icc 1 n, optProb c m n / m
  let X' : ℕ → (Fin n → Bool) → ℝ := bernRV c n
  have hX'_meas : ∀ j < n, AEMeasurable (X' j) (prodBern c n) := fun _ _ ↦
    (Measurable.of_discrete).aemeasurable
  have hX'_indep : iIndepFun ((Finset.range n).restrict X') (prodBern c n) := by
    have hpi : iIndepFun (fun (j : Fin n) (ω : Fin n → Bool) ↦ ω j) (prodBern c n) :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    let g : Fin n → Bool → ℝ := fun j b ↦
      ((if b then (1 : ℝ) else 0) - optProb c (j.1 + 1) n) / (j.1 + 1)
    have hcomp : iIndepFun (fun (j : Fin n) (ω : Fin n → Bool) ↦ g j (ω j)) (prodBern c n) :=
      hpi.comp g fun j ↦ Measurable.of_discrete
    let e : Fin n ≃ Finset.range n :=
      { toFun := fun j ↦ ⟨j.1, Finset.mem_range.mpr j.2⟩
        invFun := fun i ↦ ⟨i.1, Finset.mem_range.mp i.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hpre := hcomp.precomp e.symm.injective
    refine hpre.congr fun i ↦ ae_of_all _ fun ω ↦ ?_
    dsimp [Finset.restrict, X', bernRV, g, e]
    have hi : i.1 < n := Finset.mem_range.mp i.2
    simp [hi]
  have hX'_int3 : ∀ j < n, Integrable (fun ω ↦ |X' j ω| ^ 3) (prodBern c n) := fun _ _ ↦
    Integrable.of_finite
  have hX'_eval : ∀ (j : Fin n) (f : Bool → ℝ),
      ∫ ω, f (ω j) ∂(prodBern c n) = ∫ b, f b ∂(coordBern c n j) := fun j f ↦ by
    have hmap : Measure.map (Function.eval j) (prodBern c n) = coordBern c n j :=
      (measurePreserving_eval (coordBern c n) j).map_eq
    rw [← hmap, integral_map (measurable_pi_apply j).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  have hX'_mean : ∀ j < n, ∫ ω, X' j ω ∂(prodBern c n) = 0 := fun j hj ↦ by
    have hfun : (fun ω : Fin n → Bool ↦ X' j ω) =
        fun ω ↦ (((if ω ⟨j, hj⟩ then (1 : ℝ) else 0) - optProb c (j + 1) n) / (j + 1)) := by
      ext ω; simp [X', bernRV, hj]
    rw [hfun, hX'_eval ⟨j, hj⟩
      (fun b ↦ ((if b then (1 : ℝ) else 0) - optProb c (j + 1) n) / (j + 1)), integral_coordBern]
    simp only [ite_true]
    dsimp
    ring
  have hX'_var : ∀ j < n, ∫ ω, X' j ω ^ 2 ∂(prodBern c n) =
      optProb c (j + 1) n * (1 - optProb c (j + 1) n) / ((j + 1 : ℕ) : ℝ) ^ 2 := fun j hj ↦ by
    have hfun : (fun ω : Fin n → Bool ↦ X' j ω ^ 2) =
        fun ω ↦ (((if ω ⟨j, hj⟩ then (1 : ℝ) else 0) - optProb c (j + 1) n) / (j + 1)) ^ 2 := by
      ext ω; simp [X', bernRV, hj]
    rw [hfun, hX'_eval ⟨j, hj⟩
      (fun b ↦ (((if b then (1 : ℝ) else 0) - optProb c (j + 1) n) / (j + 1)) ^ 2),
      integral_coordBern]
    simp only [ite_true]
    dsimp
    push_cast
    field_simp
    ring
  have hX'_mom3 : ∀ j < n, ∫ ω, |X' j ω| ^ 3 ∂(prodBern c n) ≤
      optProb c (j + 1) n / ((j + 1 : ℕ) : ℝ) ^ 3 := fun j hj ↦ by
    have hfun : (fun ω : Fin n → Bool ↦ |X' j ω| ^ 3) =
        fun ω ↦ |((if ω ⟨j, hj⟩ then (1 : ℝ) else 0) - optProb c (j + 1) n) / (j + 1)| ^ 3 := by
      ext ω; simp [X', bernRV, hj]
    rw [hfun, hX'_eval ⟨j, hj⟩
      (fun b ↦ |((if b then (1 : ℝ) else 0) - optProb c (j + 1) n) / (j + 1)| ^ 3),
      integral_coordBern]
    simp only [ite_true]
    dsimp
    let p := optProb c (j + 1) n
    have hp0 : 0 < p := optProb_pos c (j + 1) n
    have hp1 := optProb_lt_one c (j + 1) n
    have h1p0 : 0 < 1 - p := sub_pos.mpr hp1
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have ha1 : |((1 : ℝ) - p) / ((j : ℝ) + 1)| = (1 - p) / ((j : ℝ) + 1) :=
      abs_of_nonneg (div_nonneg h1p0.le hj_pos.le)
    have ha2 : |((0 : ℝ) - p) / ((j : ℝ) + 1)| = p / ((j : ℝ) + 1) := by
      rw [zero_sub, neg_div, abs_neg, abs_of_nonneg (div_nonneg hp0.le hj_pos.le)]
    change p * |((1 : ℝ) - p) / ((j : ℝ) + 1)| ^ 3 +
        (1 - p) * |((0 : ℝ) - p) / ((j : ℝ) + 1)| ^ 3 ≤ p / ((j + 1 : ℕ) : ℝ) ^ 3
    rw [ha1, ha2]
    have hcalc : p * ((1 - p) / (j + 1)) ^ 3 + (1 - p) * (p / (j + 1)) ^ 3 =
        (p * (1 - p) * ((1 - p) ^ 2 + p ^ 2)) / ((j + 1 : ℕ) : ℝ) ^ 3 := by
      push_cast; field_simp
    rw [hcalc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hsq : (1 - p) ^ 2 + p ^ 2 ≤ 1 := by nlinarith
    nlinarith
  let B2 : ℝ := ∑ j ∈ Finset.range n, ∫ ω, X' j ω ^ 2 ∂(prodBern c n)
  let B : ℝ := √B2
  let M3 : ℝ := ∑ j ∈ Finset.range n, ∫ ω, |X' j ω| ^ 3 ∂(prodBern c n)
  have hB2_eq : B2 = ∑ m ∈ Finset.Icc 1 n,
      optProb c m n * (1 - optProb c m n) / (m : ℝ) ^ 2 := by
    dsimp only [B2]
    rw [Finset.sum_congr rfl fun j hj ↦ hX'_var j (Finset.mem_range.mp hj)]
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩
    · intro j₁ _ j₂ _ h; omega
    · intro m hm; rw [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hB2_low : cLow / n ≤ B2 := by
    rw [hB2_eq]
    let S : Finset ℕ := Finset.Icc (n / 2 + 1) n
    have hS_sub : S ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_left (by omega)
    have hS_le : ∑ m ∈ S, optProb c m n * (1 - optProb c m n) / (m : ℝ) ^ 2 ≤
        ∑ m ∈ Finset.Icc 1 n, optProb c m n * (1 - optProb c m n) / (m : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun m _ _ ↦
        div_nonneg (mul_nonneg (optProb_pos c m n).le (sub_nonneg.mpr (optProb_lt_one c m n).le))
          (sq_nonneg _)
    have hterm : ∀ m ∈ S, (1 / (3 * (1 + Real.exp (2 * c)))) / (n : ℝ) ^ 2 ≤
        optProb c m n * (1 - optProb c m n) / (m : ℝ) ^ 2 := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hm_ge : (n : ℝ) / 2 ≤ m := by
        have : n ≤ 2 * m := by omega
        linarith [show (n : ℝ) ≤ 2 * m by exact_mod_cast this]
      have hdiv : c * n / m ≤ 2 * c := by
        rw [div_le_iff₀ hm_pos]
        nlinarith
      have hexp : 1 + Real.exp (c * n / m) ≤ 1 + Real.exp (2 * c) := by gcongr
      have hp_lb : 1 / (1 + Real.exp (2 * c)) ≤ optProb c m n := by
        rw [optProb_def]
        exact one_div_le_one_div_of_le (by positivity) hexp
      have hp_half : optProb c m n ≤ 1 / 2 := by
        rw [optProb_def]
        refine one_div_le_one_div_of_le (by norm_num) ?_
        have : 1 ≤ Real.exp (c * n / m) := Real.one_le_exp (by positivity)
        linarith
      have h1p_lb : 1 / 2 ≤ 1 - optProb c m n := by linarith
      have hm_le : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
        have : (m : ℝ) ≤ n := by exact_mod_cast hm.2
        gcongr
      calc
        (1 / (3 * (1 + Real.exp (2 * c)))) / (n : ℝ) ^ 2
          ≤ (1 / (2 * (1 + Real.exp (2 * c)))) / (n : ℝ) ^ 2 := by
            gcongr; norm_num
        _ = (1 / (1 + Real.exp (2 * c)) * (1 / 2)) / (n : ℝ) ^ 2 := by field_simp
        _ ≤ (optProb c m n * (1 - optProb c m n)) / (m : ℝ) ^ 2 := by
            have hnum : 1 / (1 + Real.exp (2 * c)) * (1 / 2) ≤
                optProb c m n * (1 - optProb c m n) :=
              mul_le_mul hp_lb h1p_lb (by norm_num) (optProb_pos c m n).le
            exact div_le_div₀ (mul_nonneg (optProb_pos c m n).le (by linarith))
              hnum (sq_pos_of_pos hm_pos) hm_le
    have hS_card : (n : ℝ) / 2 ≤ S.card := by
      have hcard : S.card = n - n / 2 := by simp [S]
      rw [hcard]
      have : n ≤ 2 * (n - n / 2) := by omega
      linarith [show (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) by exact_mod_cast this]
    calc
      cLow / n = ((n : ℝ) / 2) * ((1 / (3 * (1 + Real.exp (2 * c)))) / (n : ℝ) ^ 2) := by
          dsimp [cLow]; field_simp [hn_pos.ne']; ring
      _ ≤ (S.card : ℝ) * ((1 / (3 * (1 + Real.exp (2 * c)))) / (n : ℝ) ^ 2) := by gcongr
      _ = ∑ _m ∈ S, (1 / (3 * (1 + Real.exp (2 * c)))) / (n : ℝ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ S, optProb c m n * (1 - optProb c m n) / (m : ℝ) ^ 2 := Finset.sum_le_sum hterm
      _ ≤ ∑ m ∈ Finset.Icc 1 n, optProb c m n * (1 - optProb c m n) / (m : ℝ) ^ 2 := hS_le
  have hB2_pos : 0 < B2 := lt_of_lt_of_le (by positivity) hB2_low
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hB2_pos
  -- Upper bounds on B2 and M3 via cutoff K = min n ⌊c * n / (2 * log n)⌋₊
  let K : ℕ := min n ⌊c * n / (2 * Real.log n)⌋₊
  have hK_le : K ≤ n := min_le_left _ _
  have hlow_prob : ∀ m ∈ Finset.Icc 1 K, optProb c m n ≤ 1 / (n : ℝ) ^ 2 := by
    intro m hm
    have hmK : m ≤ K := (Finset.mem_Icc.mp hm).2
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hm_fl : (m : ℝ) ≤ c * n / (2 * Real.log n) :=
      le_trans (by exact_mod_cast hmK.trans (min_le_right _ _)) (Nat.floor_le (by positivity))
    have hlog_le : 2 * Real.log n ≤ c * n / m := by
      rw [le_div_iff₀ hm_pos]
      have h1 := (le_div_iff₀ (by positivity : 0 < 2 * Real.log n)).mp hm_fl
      linarith
    have hexp_ge : (n : ℝ) ^ 2 ≤ Real.exp (c * n / m) := by
      have h2 : (n : ℝ) ^ 2 = Real.exp (2 * Real.log n) := by
        calc
          (n : ℝ) ^ 2 = (Real.exp (Real.log n)) ^ 2 := by rw [Real.exp_log hn_pos]
          _ = Real.exp ((2 : ℕ) * Real.log n) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (2 * Real.log n) := by norm_num
      rw [h2]
      exact Real.exp_le_exp.mpr hlog_le
    rw [optProb_def]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hsplit_sum : ∀ f : ℕ → ℝ,
      ∑ m ∈ Finset.Icc 1 n, f m =
        ∑ m ∈ Finset.Icc 1 K, f m + ∑ m ∈ Finset.Icc (K + 1) n, f m := fun f ↦ by
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) n) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rw [Finset.mem_Icc] at hm1 hm2
      omega
    have hunion : Finset.Icc 1 K ∪ Finset.Icc (K + 1) n = Finset.Icc 1 n := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj]
  have hB2_upper : B2 ≤ cB * (Real.log n) ^ 2 / n := by
    rw [hB2_eq]
    have hle1 : ∑ m ∈ Finset.Icc 1 n, optProb c m n * (1 - optProb c m n) / (m : ℝ) ^ 2 ≤
        ∑ m ∈ Finset.Icc 1 n, optProb c m n / (m : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (optProb_pos c m n).le (by linarith [optProb_pos c m n]))
        (sq_nonneg _)
    rw [hsplit_sum (fun m ↦ optProb c m n / (m : ℝ) ^ 2)] at hle1
    have hhead : ∑ m ∈ Finset.Icc 1 K, optProb c m n / (m : ℝ) ^ 2 ≤ 2 / (n : ℝ) ^ 2 := by
      by_cases hK0 : K = 0
      · rw [hK0]
        simp only [Order.lt_one_iff, Finset.Icc_eq_empty_of_lt, Finset.sum_empty]
        positivity
      · have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK0
        calc
          ∑ m ∈ Finset.Icc 1 K, optProb c m n / (m : ℝ) ^ 2
            ≤ ∑ m ∈ Finset.Icc 1 K, (1 / (n : ℝ) ^ 2) / (m : ℝ) ^ 2 :=
              Finset.sum_le_sum fun m hm ↦ div_le_div_of_nonneg_right (hlow_prob m hm) (sq_nonneg _)
          _ = (1 / (n : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ by ring
          _ ≤ (1 / (n : ℝ) ^ 2) * 2 := by
              gcongr
              linarith [sum_inv_sq_le_two_sub hK1, show (0 : ℝ) < 1 / (K : ℝ) by positivity]
          _ = 2 / (n : ℝ) ^ 2 := by ring
    have htail : ∑ m ∈ Finset.Icc (K + 1) n, optProb c m n / (m : ℝ) ^ 2 ≤
        (4 / c ^ 2) * (Real.log n) ^ 2 / n := by
      have hterm : ∀ m ∈ Finset.Icc (K + 1) n,
          optProb c m n / (m : ℝ) ^ 2 ≤ (4 / c ^ 2) * (Real.log n) ^ 2 / (n : ℝ) ^ 2 := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hm_gt : c * n / (2 * Real.log n) < m := by
          have hmK : K < m := by omega
          have hnot : ¬ m ≤ ⌊c * n / (2 * Real.log n)⌋₊ := by
            intro hle
            have : m ≤ K := le_min hm.2 hle
            omega
          exact (Nat.floor_lt (by positivity)).mp (lt_of_not_ge hnot)
        have hinv : (1 : ℝ) / m ≤ 2 * Real.log n / (c * n) := by
          have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * Real.log n)).mp hm_gt
          rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < m)) (by positivity)]
          linarith
        calc
          optProb c m n / (m : ℝ) ^ 2 ≤ 1 / (m : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (optProb_lt_one c m n).le (sq_nonneg _)
          _ = ((1 : ℝ) / m) ^ 2 := by ring
          _ ≤ (2 * Real.log n / (c * n)) ^ 2 := by gcongr
          _ = (4 / c ^ 2) * (Real.log n) ^ 2 / (n : ℝ) ^ 2 := by ring
      calc
        ∑ m ∈ Finset.Icc (K + 1) n, optProb c m n / (m : ℝ) ^ 2
          ≤ ∑ _m ∈ Finset.Icc (K + 1) n, (4 / c ^ 2) * (Real.log n) ^ 2 / (n : ℝ) ^ 2 :=
            Finset.sum_le_sum hterm
        _ = ((Finset.Icc (K + 1) n).card : ℝ) *
              ((4 / c ^ 2) * (Real.log n) ^ 2 / (n : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * ((4 / c ^ 2) * (Real.log n) ^ 2 / (n : ℝ) ^ 2) := by
            gcongr
            exact_mod_cast show (Finset.Icc (K + 1) n).card ≤ n by simp
        _ = (4 / c ^ 2) * (Real.log n) ^ 2 / n := by
            field_simp [hn_pos.ne']
    have hhead2 : 2 / (n : ℝ) ^ 2 ≤ 2 * (Real.log n) ^ 2 / n := by
      have h1 : (1 : ℝ) ≤ (Real.log n) ^ 2 := by nlinarith
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      nlinarith
    calc
      ∑ m ∈ Finset.Icc 1 n, optProb c m n * (1 - optProb c m n) / (m : ℝ) ^ 2
        ≤ ∑ m ∈ Finset.Icc 1 K, optProb c m n / (m : ℝ) ^ 2 +
            ∑ m ∈ Finset.Icc (K + 1) n, optProb c m n / (m : ℝ) ^ 2 := hle1
      _ ≤ 2 / (n : ℝ) ^ 2 + (4 / c ^ 2) * (Real.log n) ^ 2 / n := by linarith
      _ ≤ 2 * (Real.log n) ^ 2 / n + (4 / c ^ 2) * (Real.log n) ^ 2 / n := by linarith
      _ = cB * (Real.log n) ^ 2 / n := by dsimp [cB]; ring
  have hM3_upper : M3 ≤ cM * (Real.log n) ^ 3 / (n : ℝ) ^ 2 := by
    have hM3_le : M3 ≤ ∑ m ∈ Finset.Icc 1 n, optProb c m n / (m : ℝ) ^ 3 := by
      dsimp only [M3]
      calc
        ∑ j ∈ Finset.range n, ∫ ω, |X' j ω| ^ 3 ∂(prodBern c n)
          ≤ ∑ j ∈ Finset.range n, optProb c (j + 1) n / ((j + 1 : ℕ) : ℝ) ^ 3 :=
            Finset.sum_le_sum fun j hj ↦ hX'_mom3 j (Finset.mem_range.mp hj)
        _ = ∑ m ∈ Finset.Icc 1 n, optProb c m n / (m : ℝ) ^ 3 := by
            refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩
            · intro j₁ _ j₂ _ h; omega
            · intro m hm; rw [Finset.mem_Icc] at hm
              exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro _ _; rfl
    rw [hsplit_sum (fun m ↦ optProb c m n / (m : ℝ) ^ 3)] at hM3_le
    have hhead : ∑ m ∈ Finset.Icc 1 K, optProb c m n / (m : ℝ) ^ 3 ≤ 2 / (n : ℝ) ^ 2 := by
      by_cases hK0 : K = 0
      · rw [hK0]
        simp only [Order.lt_one_iff, Finset.Icc_eq_empty_of_lt, Finset.sum_empty]
        positivity
      · have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK0
        calc
          ∑ m ∈ Finset.Icc 1 K, optProb c m n / (m : ℝ) ^ 3
            ≤ ∑ m ∈ Finset.Icc 1 K, (1 / (n : ℝ) ^ 2) / (m : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
              have hm3 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith
              calc
                optProb c m n / (m : ℝ) ^ 3 ≤ (1 / (n : ℝ) ^ 2) / (m : ℝ) ^ 3 :=
                  div_le_div_of_nonneg_right (hlow_prob m hm) (by positivity)
                _ ≤ (1 / (n : ℝ) ^ 2) / (m : ℝ) ^ 2 :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hm3
          _ = (1 / (n : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ by ring
          _ ≤ (1 / (n : ℝ) ^ 2) * 2 := by
              gcongr
              linarith [sum_inv_sq_le_two_sub hK1, show (0 : ℝ) < 1 / (K : ℝ) by positivity]
          _ = 2 / (n : ℝ) ^ 2 := by ring
    have htail : ∑ m ∈ Finset.Icc (K + 1) n, optProb c m n / (m : ℝ) ^ 3 ≤
        (8 / c ^ 3) * (Real.log n) ^ 3 / (n : ℝ) ^ 2 := by
      have hterm : ∀ m ∈ Finset.Icc (K + 1) n,
          optProb c m n / (m : ℝ) ^ 3 ≤ (8 / c ^ 3) * (Real.log n) ^ 3 / (n : ℝ) ^ 3 := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hm_gt : c * n / (2 * Real.log n) < m := by
          have hmK : K < m := by omega
          have hnot : ¬ m ≤ ⌊c * n / (2 * Real.log n)⌋₊ := by
            intro hle
            have : m ≤ K := le_min hm.2 hle
            omega
          exact (Nat.floor_lt (by positivity)).mp (lt_of_not_ge hnot)
        have hinv : (1 : ℝ) / m ≤ 2 * Real.log n / (c * n) := by
          have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * Real.log n)).mp hm_gt
          rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < m)) (by positivity)]
          linarith
        calc
          optProb c m n / (m : ℝ) ^ 3 ≤ 1 / (m : ℝ) ^ 3 :=
            div_le_div_of_nonneg_right (optProb_lt_one c m n).le (by positivity)
          _ = ((1 : ℝ) / m) ^ 3 := by ring
          _ ≤ (2 * Real.log n / (c * n)) ^ 3 := by gcongr
          _ = (8 / c ^ 3) * (Real.log n) ^ 3 / (n : ℝ) ^ 3 := by ring
      calc
        ∑ m ∈ Finset.Icc (K + 1) n, optProb c m n / (m : ℝ) ^ 3
          ≤ ∑ _m ∈ Finset.Icc (K + 1) n, (8 / c ^ 3) * (Real.log n) ^ 3 / (n : ℝ) ^ 3 :=
            Finset.sum_le_sum hterm
        _ = ((Finset.Icc (K + 1) n).card : ℝ) *
              ((8 / c ^ 3) * (Real.log n) ^ 3 / (n : ℝ) ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * ((8 / c ^ 3) * (Real.log n) ^ 3 / (n : ℝ) ^ 3) := by
            gcongr
            exact_mod_cast show (Finset.Icc (K + 1) n).card ≤ n by simp
        _ = (8 / c ^ 3) * (Real.log n) ^ 3 / (n : ℝ) ^ 2 := by
            field_simp [hn_pos.ne']
    have hhead2 : 2 / (n : ℝ) ^ 2 ≤ 2 * (Real.log n) ^ 3 / (n : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (Real.log n) ^ 3 := by nlinarith [sq_nonneg (Real.log n)]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc
      M3 ≤ 2 / (n : ℝ) ^ 2 + (8 / c ^ 3) * (Real.log n) ^ 3 / (n : ℝ) ^ 2 := by linarith
      _ ≤ 2 * (Real.log n) ^ 3 / (n : ℝ) ^ 2 +
            (8 / c ^ 3) * (Real.log n) ^ 3 / (n : ℝ) ^ 2 := by linarith
      _ = cM * (Real.log n) ^ 3 / (n : ℝ) ^ 2 := by dsimp [cM]; ring
  -- Apply lem_B_E at y = 0 and y = -3
  have hBE := lem_B_E hX'_meas hX'_indep hX'_int3 hX'_mean hB2_pos
  have herr_le : 27 * M3 / B ^ 3 ≤ 1 / 18 := by
    have hB_ge : √(cLow / n) ≤ B := Real.sqrt_le_sqrt hB2_low
    have hB3_ge : (√(cLow / n)) ^ 3 ≤ B ^ 3 := by gcongr
    calc
      27 * M3 / B ^ 3
        ≤ 27 * (cM * (Real.log n) ^ 3 / (n : ℝ) ^ 2) / (√(cLow / n)) ^ 3 :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hB3_ge
      _ ≤ 1 / 18 := hbe_small
  let S_sum : (Fin n → Bool) → ℝ := bernSum c n
  have hS_eq : ∀ ω : Fin n → Bool,
      let A : Finset ℕ := (Finset.univ.filter fun j : Fin n ↦ ω j).image (fun j ↦ j.1 + 1)
      S_sum ω = egyptianSum A - x_n := fun ω ↦ by
    intro A
    dsimp only [S_sum, bernSum, bernRV]
    have h1 : ∑ j ∈ Finset.range n,
        (if hj : j < n then ((if ω ⟨j, hj⟩ then (1 : ℝ) else 0) - optProb c (j + 1) n) / (j + 1)
          else 0) =
        ∑ j : Fin n, ((if ω j then (1 : ℝ) else 0) - optProb c (j.1 + 1) n) / (j.1 + 1) := by
      refine Finset.sum_bij (fun j hj ↦ ⟨j, Finset.mem_range.mp hj⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact congrArg Fin.val h
      · intro j _; exact ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩
      · intro j hj
        have hj' : j < n := Finset.mem_range.mp hj
        simp [hj']
    rw [h1]
    simp_rw [sub_div, Finset.sum_sub_distrib]
    congr 1
    · rw [egyptianSum_def]
      have h2 : ∑ x : Fin n, (if ω x = true then (1 : ℝ) else 0) / (↑↑x + 1) =
          ∑ x ∈ Finset.univ.filter (fun j : Fin n ↦ ω j), (1 : ℝ) / (↑↑x + 1) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      rw [h2]
      refine Finset.sum_bij (fun j _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
      · intro j₁ _ j₂ _ h; ext; omega
      · intro m hm
        rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
        exact ⟨j, hj, rfl⟩
      · intro j _; push_cast; rfl
    · refine Finset.sum_bij (fun j _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, j.2⟩
      · intro j₁ _ j₂ _ h; ext; omega
      · intro m hm
        rw [Finset.mem_Icc] at hm
        exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro j _; push_cast; rfl
  have hBE_y : ∀ y : ℝ,
      |(prodBern c n).real {ω | B⁻¹ * S_sum ω ≤ y} - cdf (gaussianReal 0 1) y| ≤ 1 / 18 := by
    intro y
    have hbdd : BddAbove (Set.range fun z : ℝ ↦
        |(prodBern c n).real {ω | B⁻¹ * S_sum ω ≤ z} - cdf (gaussianReal 0 1) z|) := by
      refine ⟨2, fun _ ⟨z, hz⟩ ↦ ?_⟩
      rw [← hz, abs_sub_le_iff]
      constructor <;>
        linarith [measureReal_le_one (μ := prodBern c n) (s := {ω | B⁻¹ * S_sum ω ≤ z}),
          cdf_le_one (gaussianReal 0 1) z,
          measureReal_nonneg (μ := prodBern c n) (s := {ω | B⁻¹ * S_sum ω ≤ z}),
          cdf_nonneg (gaussianReal 0 1) z]
    exact le_trans (le_csSup hbdd ⟨y, rfl⟩) (hBE.trans herr_le)
  let GoodMid : Finset (Fin n → Bool) :=
    Finset.univ.filter fun ω ↦ -3 * B < S_sum ω ∧ S_sum ω ≤ 0
  have hGoodMid_prob : (1 / 4 : ℝ) ≤ ∑ ω ∈ GoodMid, (prodBern c n).real {ω} := by
    have hsum_eq : ∑ ω ∈ GoodMid, (prodBern c n).real {ω} =
        (prodBern c n).real (GoodMid : Set (Fin n → Bool)) :=
      sum_measureReal_singleton GoodMid
    rw [hsum_eq]
    have hset_eq : (GoodMid : Set (Fin n → Bool)) =
        {ω | -3 * B < bernSum c n ω ∧ bernSum c n ω ≤ 0} := by
      ext ω
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, GoodMid, S_sum,
        Set.mem_ofPred_eq]
    rw [hset_eq]
    exact bern_prob_mid hB_pos hBE_y
  have hB_exp : (c * n / Real.log 2) * (3 * B) + 2 ≤ ε * n := by
    have hB_ub : B ≤ √(cB * (Real.log n) ^ 2 / n) := Real.sqrt_le_sqrt hB2_upper
    calc
      (c * n / Real.log 2) * (3 * B) + 2
        = ((3 * c / Real.log 2) * B + 2 / (n : ℝ)) * n := by
          field_simp [hn_pos.ne', hlog2.ne']
      _ ≤ ((3 * c / Real.log 2) * √(cB * (Real.log n) ^ 2 / n) + 2 / (n : ℝ)) * n := by
          gcongr
      _ ≤ ε * n := by gcongr
  have hGoodMid_w : ∀ ω ∈ GoodMid,
      (prodBern c n).real {ω} ≤ (2 : ℝ) ^ (-optEnt c n + (c * n / Real.log 2) * (3 * B)) := by
    intro ω hω
    rw [Finset.mem_filter] at hω
    let A : Finset ℕ := (Finset.univ.filter fun j : Fin n ↦ ω j).image (fun j ↦ j.1 + 1)
    have hAsub : A ⊆ Finset.Icc 1 n := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
      exact Finset.mem_Icc.mpr ⟨by omega, j.2⟩
    have hS_ω := hS_eq ω
    dsimp only at hS_ω
    have hΔ : x_n - 3 * B ≤ egyptianSum A := by linarith [hω.2.1]
    rw [prodBern_weight_eq_subset_weight c n ω]
    exact subset_weight_le_of_sum_ge hc rfl hAsub hΔ
  have hGoodMid_card : (2 : ℝ) ^ (optEnt c n - (c * n / Real.log 2) * (3 * B) - 2) ≤
      (GoodMid.card : ℝ) := by
    have h1 : (1 / 4 : ℝ) ≤
        (GoodMid.card : ℝ) * (2 : ℝ) ^ (-(optEnt c n - (c * n / Real.log 2) * (3 * B))) := by
      have heq_exp : -(optEnt c n - (c * n / Real.log 2) * (3 * B)) =
          -optEnt c n + (c * n / Real.log 2) * (3 * B) := by ring
      rw [heq_exp]
      calc
        (1 / 4 : ℝ) ≤ ∑ ω ∈ GoodMid, (prodBern c n).real {ω} := hGoodMid_prob
        _ ≤ ∑ _ω ∈ GoodMid, (2 : ℝ) ^ (-optEnt c n + (c * n / Real.log 2) * (3 * B)) :=
            Finset.sum_le_sum hGoodMid_w
        _ = (GoodMid.card : ℝ) * (2 : ℝ) ^ (-optEnt c n + (c * n / Real.log 2) * (3 * B)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    exact bern_pow_card_ge h1
  let Good : Finset (Finset ℕ) :=
    (Finset.Icc 1 n).powerset.filter fun A ↦ egyptianSum A ≤ x_n
  have hGood_ge : GoodMid.card ≤ Good.card := by
    refine Finset.card_le_card_of_injOn
      (fun ω ↦ (Finset.univ.filter fun j : Fin n ↦ ω j).image (fun j ↦ j.1 + 1)) ?_ ?_
    · intro ω hω
      rw [Finset.mem_coe, Finset.mem_filter] at hω
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun m hm ↦ ?_, ?_⟩
      · rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
        exact Finset.mem_Icc.mpr ⟨by omega, j.2⟩
      · have hS_ω := hS_eq ω
        dsimp only at hS_ω
        linarith [hω.2.2]
    · intro ω₁ _ ω₂ _ heq
      ext j
      have hj : (j.1 + 1 ∈ (Finset.univ.filter fun k : Fin n ↦ ω₁ k).image (fun k ↦ k.1 + 1)) ↔
          (j.1 + 1 ∈ (Finset.univ.filter fun k : Fin n ↦ ω₂ k).image (fun k ↦ k.1 + 1)) := by
        simp only [heq]
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Bool.eq_iff_iff]
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · rcases hj.mp ⟨j, h1, rfl⟩ with ⟨k, hk, hjk⟩
        have : k = j := Fin.ext (by omega)
        rwa [← this]
      · rcases hj.mpr ⟨j, h2, rfl⟩ with ⟨k, hk, hjk⟩
        have : k = j := Fin.ext (by omega)
        rwa [← this]
  let Target : Finset (Finset ℕ) :=
    (Finset.Icc 1 n \ U).powerset.filter fun A ↦ egyptianSum A ≤ x_n
  have hTarget_mul : Good.card ≤ 2 ^ U.card * Target.card := by
    have hmap : Good ⊆ Target.biUnion fun A' ↦ U.powerset.image fun B ↦ A' ∪ B := by
      intro A hA
      rw [Finset.mem_filter, Finset.mem_powerset] at hA
      rw [Finset.mem_biUnion]
      refine ⟨A \ U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩
      · intro m hm
        rw [Finset.mem_sdiff] at hm ⊢
        exact ⟨hA.1 hm.1, hm.2⟩
      · have hle : egyptianSum (A \ U) ≤ egyptianSum A := by
          rw [egyptianSum_def, egyptianSum_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ by positivity
        exact hle.trans hA.2
      · rw [Finset.mem_image]
        refine ⟨A ∩ U, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
        exact Finset.sdiff_union_inter A U
    calc
      Good.card ≤ (Target.biUnion fun A' ↦ U.powerset.image fun B ↦ A' ∪ B).card :=
          Finset.card_le_card hmap
      _ ≤ ∑ A' ∈ Target, (U.powerset.image fun B ↦ A' ∪ B).card := Finset.card_biUnion_le
      _ ≤ ∑ _A' ∈ Target, U.powerset.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = Target.card * 2 ^ U.card := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powerset]
      _ = 2 ^ U.card * Target.card := mul_comm _ _
  have hTarget_R : (2 : ℝ) ^ U.card * (Target.card : ℝ) ≥
      (2 : ℝ) ^ (optEnt c n - ε * n) := by
    calc
      (2 : ℝ) ^ (optEnt c n - ε * n)
        ≤ (2 : ℝ) ^ (optEnt c n - (c * n / Real.log 2) * (3 * B) - 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ (GoodMid.card : ℝ) := hGoodMid_card
      _ ≤ (Good.card : ℝ) := by exact_mod_cast hGood_ge
      _ ≤ (2 : ℝ) ^ U.card * (Target.card : ℝ) := by exact_mod_cast hTarget_mul
  have h2U_pos : (0 : ℝ) < (2 : ℝ) ^ U.card := by positivity
  have hdiv := (div_le_iff₀' h2U_pos).mpr hTarget_R
  refine le_trans (le_of_eq ?_) hdiv
  rw [div_eq_mul_inv, ← Real.rpow_natCast (2 : ℝ) U.card, ← Real.rpow_neg two_pos.le,
    ← Real.rpow_add two_pos]
  congr 1
  ring

/-- **Lemma 1 (`lem:main-ent`), lower bound (`conlon_2025.tex:154-307`)**:
for any `c > 0` and `ε > 0`, for all sufficiently large `n` and every `U ⊆ Finset.Icc 1 n`,
the number of subsets `A ⊆ Finset.Icc 1 n \ U` with
`egyptianSum A ≤ ∑ m ∈ Finset.Icc 1 n, optProb c m n / m` is at least
`2 ^ (optEnt c n - U.card - ε * n)`, proved via `lem_B_E` (Berry–Esseen). -/
theorem lem_main_ent_lower {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ U ⊆ Finset.Icc 1 n,
      (2 : ℝ) ^ (optEnt c n - U.card - ε * n) ≤
        ((((Finset.Icc 1 n \ U).powerset.filter fun A ↦
          egyptianSum A ≤ ∑ m ∈ Finset.Icc 1 n, optProb c m n / m).card : ℕ) : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_bound : ∀ {r : ℝ}, 0 < r → ∀ {x : ℝ}, 1 ≤ x →
      Real.log x ≤ x ^ r / r := by
    intro r hr x hx
    have h1 : Real.log (x ^ r) ≤ x ^ r - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_rpow (by linarith)] at h1
    nlinarith [div_mul_cancel₀ (x ^ r) hr.ne']
  have hlog3_sqrt : Tendsto (fun n : ℕ ↦ (Real.log n) ^ 3 / √(n : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (12 : ℝ) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hlb := hlog_bound (by norm_num : (0 : ℝ) < 1 / 12) hn1
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hpow : ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 = (n : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 12)) 3, ← Real.rpow_mul hn_pos.le]
      norm_num
    have hdiv : (n : ℝ) ^ ((1 : ℝ) / 4) / √(n : ℝ) = 1 / (n : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
      norm_num
      rw [Real.rpow_neg hn_pos.le, one_div]
    calc
      (Real.log n) ^ 3 / √(n : ℝ)
        ≤ ((12 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 / √(n : ℝ) := by gcongr; linarith
      _ = (12 : ℝ) ^ 3 * ((n : ℝ) ^ ((1 : ℝ) / 4) / √(n : ℝ)) := by rw [mul_pow, hpow]; ring
      _ = (12 : ℝ) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 4) := by rw [hdiv]; ring
  have hlog_sqrt : Tendsto (fun n : ℕ ↦ Real.log n / √(n : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (4 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hlb := hlog_bound (by norm_num : (0 : ℝ) < 1 / 4) hn1
    have hdiv : (n : ℝ) ^ ((1 : ℝ) / 4) / √(n : ℝ) = 1 / (n : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
      norm_num
      rw [Real.rpow_neg hn_pos.le, one_div]
    calc
      Real.log n / √(n : ℝ)
        ≤ (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) / √(n : ℝ) := by gcongr; linarith
      _ = 4 * ((n : ℝ) ^ ((1 : ℝ) / 4) / √(n : ℝ)) := by ring
      _ = 4 / (n : ℝ) ^ ((1 : ℝ) / 4) := by rw [hdiv]; ring
  let cLow : ℝ := 1 / (6 * (1 + Real.exp (2 * c)))
  have hcLow_pos : 0 < cLow := by positivity
  let cM : ℝ := 2 + 8 / c ^ 3
  let cB : ℝ := 2 + 4 / c ^ 2
  have hcB_pos : 0 < cB := by positivity
  have hratio_tendsto :
      Tendsto (fun n : ℕ ↦ 27 * (cM * (Real.log n) ^ 3 / (n : ℝ) ^ 2) /
        (√(cLow / n)) ^ 3) atTop (𝓝 0) := by
    have h_eq : (fun n : ℕ ↦ 27 * (cM * (Real.log n) ^ 3 / (n : ℝ) ^ 2) /
        (√(cLow / n)) ^ 3) =ᶠ[atTop]
        fun n : ℕ ↦ (27 * cM / (√cLow) ^ 3) * ((Real.log n) ^ 3 / √(n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Real.sqrt_div hcLow_pos.le, div_pow]
      have hsq : (√(n : ℝ)) ^ 3 = (n : ℝ) * √(n : ℝ) := by
        rw [pow_succ, Real.sq_sqrt hn_pos.le]
      rw [hsq]
      field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hcLow_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne']
      rw [Real.sq_sqrt hn_pos.le]
    have h0 := (tendsto_const_nhds (x := 27 * cM / (√cLow) ^ 3)).mul hlog3_sqrt
    rw [mul_zero] at h0
    exact h0.congr' h_eq.symm
  have hB_err_tendsto :
      Tendsto (fun n : ℕ ↦ (3 * c / Real.log 2) * √(cB * (Real.log n) ^ 2 / n) + 2 / (n : ℝ))
        atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (3 * c / Real.log 2) * √cB * (Real.log n / √(n : ℝ)) +
        2 / (n : ℝ)) atTop (𝓝 0) := by
      have hA := (tendsto_const_nhds (x := (3 * c / Real.log 2) * √cB)).mul hlog_sqrt
      have hB : Tendsto (fun n : ℕ ↦ 2 / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using hA.add hB
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    rw [Real.sqrt_div (mul_nonneg hcB_pos.le (sq_nonneg _)), Real.sqrt_mul hcB_pos.le,
      Real.sqrt_sq hlog_nn]
    ring
  have h_be_small : ∀ᶠ n : ℕ in atTop,
      27 * (cM * (Real.log n) ^ 3 / (n : ℝ) ^ 2) / (√(cLow / n)) ^ 3 ≤ 1 / 18 :=
    (hratio_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 18))).mono
      fun _ h ↦ h.le
  have h_exp_small : ∀ᶠ n : ℕ in atTop,
      (3 * c / Real.log 2) * √(cB * (Real.log n) ^ 2 / n) + 2 / (n : ℝ) ≤ ε :=
    (hB_err_tendsto.eventually (gt_mem_nhds hε)).mono fun _ h ↦ h.le
  filter_upwards [eventually_ge_atTop 6, h_be_small, h_exp_small]
    with n hn6 hbe_small hexp_small U hU_sub
  exact lem_main_ent_lower_core hc hε hn6 hbe_small hexp_small U hU_sub

/-- Uniform range version of `lem_main_ent_lower` for `(n : ℝ) ^ (-(1 / 24 : ℝ)) ≤ c ≤ c_max`. -/
theorem lem_main_ent_lower_range {c_max ε : ℝ} (hc_max : 0 < c_max) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℝ, (n : ℝ) ^ (-(1 / 24 : ℝ)) ≤ c → c ≤ c_max →
      ∀ U ⊆ Finset.Icc 1 n,
        (2 : ℝ) ^ (optEnt c n - U.card - ε * n) ≤
          ((((Finset.Icc 1 n \ U).powerset.filter fun A ↦
            egyptianSum A ≤ ∑ m ∈ Finset.Icc 1 n, optProb c m n / m).card : ℕ) : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_bound : ∀ {r : ℝ}, 0 < r → ∀ {x : ℝ}, 1 ≤ x →
      Real.log x ≤ x ^ r / r := by
    intro r hr x hx
    have h1 : Real.log (x ^ r) ≤ x ^ r - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_rpow (by linarith)] at h1
    nlinarith [div_mul_cancel₀ (x ^ r) hr.ne']
  let cLow0 : ℝ := 1 / (6 * (1 + Real.exp (2 * c_max)))
  have hcLow0_pos : 0 < cLow0 := by positivity
  have hbe_unif : ∀ᶠ n : ℕ in atTop,
      (270 / (√cLow0) ^ 3) * ((Real.log n) ^ 3 / (n : ℝ) ^ (3 / 8 : ℝ)) ≤ 1 / 18 := by
    have hlim : Tendsto (fun n : ℕ ↦ (Real.log n) ^ 3 / (n : ℝ) ^ (3 / 8 : ℝ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (12 : ℝ) ^ 3 / (n : ℝ) ^ (1 / 8 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun n ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < n := by linarith
      have hlb := hlog_bound (by norm_num : (0 : ℝ) < 1 / 12) hn1
      have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
      have hpow : ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 = (n : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 12)) 3, ← Real.rpow_mul hn_pos.le]
        norm_num
      have hdiv : (n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ) ^ (3 / 8 : ℝ) =
          1 / (n : ℝ) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_sub hn_pos]
        norm_num
        rw [Real.rpow_neg hn_pos.le, one_div]
      calc
        (Real.log n) ^ 3 / (n : ℝ) ^ (3 / 8 : ℝ)
          ≤ ((12 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 / (n : ℝ) ^ (3 / 8 : ℝ) := by gcongr; linarith
        _ = (12 : ℝ) ^ 3 * ((n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ) ^ (3 / 8 : ℝ)) := by
            rw [mul_pow, hpow]; ring
        _ = (12 : ℝ) ^ 3 / (n : ℝ) ^ (1 / 8 : ℝ) := by rw [hdiv]; ring
    have hmul := (tendsto_const_nhds (x := 270 / (√cLow0) ^ 3)).mul hlim
    rw [mul_zero] at hmul
    exact (hmul.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 18))).mono fun _ h ↦ h.le
  have hexp_unif : ∀ᶠ n : ℕ in atTop,
      (3 * c_max / Real.log 2) * √6 * (Real.log n / (n : ℝ) ^ (11 / 24 : ℝ)) +
        2 / (n : ℝ) ≤ ε := by
    have hlim : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ (11 / 24 : ℝ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (4 : ℝ) / (n : ℝ) ^ (5 / 24 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 24)).comp tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun n ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < n := by linarith
      have hlb := hlog_bound (by norm_num : (0 : ℝ) < 1 / 4) hn1
      have hdiv : (n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ) ^ (11 / 24 : ℝ) =
          1 / (n : ℝ) ^ (5 / 24 : ℝ) := by
        rw [← Real.rpow_sub hn_pos, show (1 : ℝ) / 4 - 11 / 24 = -(5 / 24 : ℝ) by norm_num,
          Real.rpow_neg hn_pos.le, one_div]
      calc
        Real.log n / (n : ℝ) ^ (11 / 24 : ℝ)
          ≤ (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) / (n : ℝ) ^ (11 / 24 : ℝ) := by gcongr; linarith
        _ = 4 * ((n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ) ^ (11 / 24 : ℝ)) := by ring
        _ = 4 / (n : ℝ) ^ (5 / 24 : ℝ) := by rw [hdiv]; ring
    have hmul := ((tendsto_const_nhds (x := (3 * c_max / Real.log 2) * √6)).mul hlim).add
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [mul_zero, add_zero] at hmul
    exact (hmul.eventually (gt_mem_nhds hε)).mono fun _ h ↦ h.le
  filter_upwards [eventually_ge_atTop 6, hbe_unif, hexp_unif]
    with n hn6 hbe_n hexp_n c hc_lb hc_ub U hU_sub
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hc : 0 < c := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hc_lb
  have hinv_le : 1 / c ≤ (n : ℝ) ^ (1 / 24 : ℝ) := by
    rw [one_div]
    rw [Real.rpow_neg hn_pos.le] at hc_lb
    exact inv_le_of_inv_le₀ (by positivity) hc_lb
  have hbe_small : 27 * ((2 + 8 / c ^ 3) * (Real.log n) ^ 3 / (n : ℝ) ^ 2) /
      (√((1 / (6 * (1 + Real.exp (2 * c)))) / n)) ^ 3 ≤ 1 / 18 := by
    have hcM_le : 2 + 8 / c ^ 3 ≤ 10 * (n : ℝ) ^ (1 / 8 : ℝ) := by
      have hpow : (1 / c) ^ 3 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
        calc
          (1 / c) ^ 3 ≤ ((n : ℝ) ^ (1 / 24 : ℝ)) ^ 3 := by gcongr
          _ = (n : ℝ) ^ (1 / 8 : ℝ) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 24 : ℝ)) 3, ← Real.rpow_mul hn_pos.le]
              norm_num
      have hn8 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
      calc
        2 + 8 / c ^ 3 = 2 + 8 * (1 / c) ^ 3 := by ring
        _ ≤ 2 * (n : ℝ) ^ (1 / 8 : ℝ) + 8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
            have h8 : 8 * (1 / c) ^ 3 ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) := by gcongr
            linarith [hn8, h8]
        _ = 10 * (n : ℝ) ^ (1 / 8 : ℝ) := by ring
    have hcLow_ge : cLow0 ≤ 1 / (6 * (1 + Real.exp (2 * c))) := by
      dsimp [cLow0]
      gcongr
    have hden_ge :
        (√cLow0 / √(n : ℝ)) ^ 3 ≤ (√((1 / (6 * (1 + Real.exp (2 * c)))) / n)) ^ 3 := by
      rw [Real.sqrt_div (by positivity : 0 ≤ 1 / (6 * (1 + Real.exp (2 * c))))]
      have hcLow_sqrt : √cLow0 ≤ √(1 / (6 * (1 + Real.exp (2 * c)))) :=
        Real.sqrt_le_sqrt hcLow_ge
      have hsq : √cLow0 / √(n : ℝ) ≤ √(1 / (6 * (1 + Real.exp (2 * c)))) / √(n : ℝ) :=
        div_le_div_of_nonneg_right hcLow_sqrt (Real.sqrt_nonneg _)
      exact pow_le_pow_left₀ (by positivity) hsq 3
    have h_eq : (27 * ((10 * (n : ℝ) ^ (1 / 8 : ℝ)) * (Real.log n) ^ 3 / (n : ℝ) ^ 2)) /
        (√cLow0 / √(n : ℝ)) ^ 3 =
        (270 / (√cLow0) ^ 3) * ((Real.log n) ^ 3 / (n : ℝ) ^ (3 / 8 : ℝ)) := by
      rw [div_pow,
        show (√(n : ℝ)) ^ 3 = (n : ℝ) * √(n : ℝ) by rw [pow_succ, Real.sq_sqrt hn_pos.le]]
      have h_pow_eq : (n : ℝ) ^ (1 / 8 : ℝ) * √(n : ℝ) / (n : ℝ) =
          1 / (n : ℝ) ^ (3 / 8 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
        have h1 : (n : ℝ) ^ (1 / 8 + 1 / 2 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(3 / 8 : ℝ)) := by
          conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_sub hn_pos]
          norm_num
        rw [h1, Real.rpow_neg hn_pos.le, one_div]
      calc
        27 * (10 * (n : ℝ) ^ (1 / 8 : ℝ) * (Real.log n) ^ 3 / (n : ℝ) ^ 2) /
            ((√cLow0) ^ 3 / ((n : ℝ) * √(n : ℝ)))
          = (270 / (√cLow0) ^ 3) * ((Real.log n) ^ 3 *
              ((n : ℝ) ^ (1 / 8 : ℝ) * √(n : ℝ) / (n : ℝ))) := by
              field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hcLow0_pos).ne']; ring
        _ = (270 / (√cLow0) ^ 3) * ((Real.log n) ^ 3 / (n : ℝ) ^ (3 / 8 : ℝ)) := by
              rw [h_pow_eq]; ring
    calc
      27 * ((2 + 8 / c ^ 3) * (Real.log n) ^ 3 / (n : ℝ) ^ 2) /
          (√((1 / (6 * (1 + Real.exp (2 * c)))) / n)) ^ 3
        ≤ 27 * ((10 * (n : ℝ) ^ (1 / 8 : ℝ)) * (Real.log n) ^ 3 / (n : ℝ) ^ 2) /
            (√cLow0 / √(n : ℝ)) ^ 3 := by
          exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hden_ge
      _ = (270 / (√cLow0) ^ 3) * ((Real.log n) ^ 3 / (n : ℝ) ^ (3 / 8 : ℝ)) := h_eq
      _ ≤ 1 / 18 := hbe_n
  have hexp_small : (3 * c / Real.log 2) *
      √((2 + 4 / c ^ 2) * (Real.log n) ^ 2 / n) + 2 / (n : ℝ) ≤ ε := by
    have hcB_le : 2 + 4 / c ^ 2 ≤ 6 * (n : ℝ) ^ (1 / 12 : ℝ) := by
      have hpow : (1 / c) ^ 2 ≤ (n : ℝ) ^ (1 / 12 : ℝ) := by
        calc
          (1 / c) ^ 2 ≤ ((n : ℝ) ^ (1 / 24 : ℝ)) ^ 2 := by gcongr
          _ = (n : ℝ) ^ (1 / 12 : ℝ) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 24 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
              norm_num
      have hn12 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 12 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
      calc
        2 + 4 / c ^ 2 = 2 + 4 * (1 / c) ^ 2 := by ring
        _ ≤ 2 * (n : ℝ) ^ (1 / 12 : ℝ) + 4 * (n : ℝ) ^ (1 / 12 : ℝ) := by
            have h4 : 4 * (1 / c) ^ 2 ≤ 4 * (n : ℝ) ^ (1 / 12 : ℝ) := by gcongr
            linarith [hn12, h4]
        _ = 6 * (n : ℝ) ^ (1 / 12 : ℝ) := by ring
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hsqrt_le : √((2 + 4 / c ^ 2) * (Real.log n) ^ 2 / n) ≤
        √6 * (Real.log n / (n : ℝ) ^ (11 / 24 : ℝ)) := by
      have h1 : √((2 + 4 / c ^ 2) * (Real.log n) ^ 2 / n) ≤
          √(6 * (n : ℝ) ^ (1 / 12 : ℝ) * (Real.log n) ^ 2 / n) := by
        apply Real.sqrt_le_sqrt
        gcongr
      have h2 : √(6 * (n : ℝ) ^ (1 / 12 : ℝ) * (Real.log n) ^ 2 / n) =
          √6 * (Real.log n / (n : ℝ) ^ (11 / 24 : ℝ)) := by
        have h_pow : (n : ℝ) ^ (1 / 12 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(11 / 12 : ℝ)) := by
          calc
            (n : ℝ) ^ (1 / 12 : ℝ) / (n : ℝ)
              = (n : ℝ) ^ (1 / 12 : ℝ) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ (1 / 12 - 1 : ℝ) := (Real.rpow_sub hn_pos _ _).symm
            _ = (n : ℝ) ^ (-(11 / 12 : ℝ)) := by norm_num
        rw [show 6 * (n : ℝ) ^ (1 / 12 : ℝ) * (Real.log n) ^ 2 / n =
            6 * ((n : ℝ) ^ (1 / 12 : ℝ) / n) * (Real.log n) ^ 2 by ring,
          h_pow, mul_assoc,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq hlog_nn, Real.sqrt_eq_rpow ((n : ℝ) ^ (-(11 / 12 : ℝ))),
          ← Real.rpow_mul hn_pos.le]
        norm_num
        rw [Real.rpow_neg hn_pos.le]
        ring
      exact h1.trans h2.le
    calc
      (3 * c / Real.log 2) * √((2 + 4 / c ^ 2) * (Real.log n) ^ 2 / n) + 2 / (n : ℝ)
        ≤ (3 * c_max / Real.log 2) * (√6 * (Real.log n / (n : ℝ) ^ (11 / 24 : ℝ))) +
            2 / (n : ℝ) := by gcongr
      _ = (3 * c_max / Real.log 2) * √6 * (Real.log n / (n : ℝ) ^ (11 / 24 : ℝ)) +
            2 / (n : ℝ) := by ring
      _ ≤ ε := hexp_n
  exact lem_main_ent_lower_core hc hε hn6 hbe_small hexp_small U hU_sub

end Papers.arxiv_2404_16016
