module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasmi Ayoub, Azroul El Houssine, Shimi
   Mohammed, "On a novel fractional Caputo-derivative Orlicz space", arXiv:2408.01842v1,
   https://arxiv.org/abs/2408.01842. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrliczSobolev.Duality
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Normed.Lp.ProdLp

import Papers.arxiv_2408_01842.Preliminaries

/-!
# Interval Measure and Uniform Convexity of Orlicz Spaces

This module defines the restricted Lebesgue measure `intervalMeasure T` on `(0, T]` and proves
uniform convexity of `MeasureTheory.OrliczSpace ℝ G μ` under the global $\Delta_2$-condition and
convexity of `s ↦ G (Real.sqrt s)` on `[0, ∞)` (Musielak 1983, Theorem 11.6, used in Lemma 3.1 of
`arXiv:2408.01842v1`), uniform convexity of $\ell^2$ products
(`uniformConvexSpace_withLp_two_prod`), and disproof of uniform convexity for the $\ell^1$ product
Orlicz space (`not_uniformConvexSpace_withLp_one_orlicz_prod`).

## Main declarations
- `Papers.«arxiv-2408.01842».intervalMeasure`: restricted Lebesgue measure on `(0, T]`.
- `Papers.«arxiv-2408.01842».orliczSpace_uniformConvexSpace`: uniform convexity of
  `MeasureTheory.OrliczSpace ℝ G μ` when `G` satisfies $\Delta_2$ and `s ↦ G (Real.sqrt s)` is
  convex on `[0, ∞)`.
- `Papers.«arxiv-2408.01842».uniformConvexSpace_withLp_two_prod`: uniform convexity of `WithLp 2`
  products of uniformly convex spaces.
- `Papers.«arxiv-2408.01842».not_uniformConvexSpace_withLp_one_orlicz_prod`: counterexample showing
  `WithLp 1 (OrliczSpace ℝ G (intervalMeasure T) × OrliczSpace ℝ G (intervalMeasure T))` is not
  uniformly convex for `0 < T`.

## Source correspondence
- `main.tex` (`sec2`, lines 154–158; `sec3`, lines 322–326):
  equation `(2.8)` and Lemma 3.1.

## Formalization notes
- In Lemma 3.1 (`main.tex` line 326), the $\ell^1$ product norm on
  $L^G(\Lambda) \times L^G(\Lambda)$ is claimed to be uniformly convex; refuted directly on
  `WithLp 1 (OrliczSpace ℝ G (intervalMeasure T) × OrliczSpace ℝ G (intervalMeasure T))` in
  `not_uniformConvexSpace_withLp_one_orlicz_prod`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_01842

section IntervalMeasure

/-- Restricted Lebesgue measure on `(0, T]`, a.e.-equivalent to Lebesgue measure on `[0, T]`. -/
@[expose] noncomputable def intervalMeasure (T : ℝ) : Measure ℝ :=
  volume.restrict (Ioc 0 T)

lemma intervalMeasure_def (T : ℝ) :
    intervalMeasure T = volume.restrict (Ioc 0 T) := by
  rw [intervalMeasure]

theorem intervalMeasure_eq_restrict_Icc (T : ℝ) :
    intervalMeasure T = volume.restrict (Icc 0 T) := by
  rw [intervalMeasure_def]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc

theorem isFiniteMeasure_intervalMeasure (T : ℝ) :
    IsFiniteMeasure (intervalMeasure T) := by
  rw [intervalMeasure_def]
  infer_instance

theorem sigmaFinite_intervalMeasure (T : ℝ) :
    SigmaFinite (intervalMeasure T) := by
  have := isFiniteMeasure_intervalMeasure T
  infer_instance

end IntervalMeasure

section UniformConvexity

/-- **Musielak (1983), Theorem 11.6** (cited in `main.tex` line 326): if `G` is an $N$-function
satisfying the global $\Delta_2$-condition and `s ↦ G (Real.sqrt s)` is convex on `[0, ∞)`, then
`MeasureTheory.OrliczSpace ℝ G μ` is uniformly convex. -/
theorem orliczSpace_uniformConvexSpace {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (G : ℝ → ℝ) [hG : Fact (IsNFunction G)]
    (hΔ2 : SatisfiesDelta2 (toYoungFunction G))
    (hconv : ConvexOn ℝ (Ici 0) (fun s : ℝ ↦ G (Real.sqrt s))) :
    UniformConvexSpace (OrliczSpace ℝ G μ) := by
  have hG' : IsNFunction G := hG.out
  obtain ⟨K₀, hK₀⟩ := (satisfiesDelta2_iff (Φ := toYoungFunction G)).1 hΔ2
  set K : ℝ := max (K₀ : ℝ) 2
  have hK_ge2 : 2 ≤ K := le_max_right _ _
  have hK_pos : 0 < K := by linarith
  have hK_step : ∀ t : ℝ, G (2 * t) ≤ K * G t := by
    intro t
    have h1 := hK₀ ‖t‖₊
    simp only [toYoungFunction_apply, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm] at h1
    have h2 : ENNReal.ofReal (G (2 * |t|)) ≤ ENNReal.ofReal ((K₀ : ℝ) * G |t|) := by
      rwa [ENNReal.ofReal_mul K₀.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg K₀.coe_nonneg (hG'.nonneg _))] at h2
    rw [← hG'.abs (2 * t), ← hG'.abs t, abs_mul, abs_of_pos zero_lt_two]
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hG'.nonneg _))
  have hK_pow : ∀ (n : ℕ) (t : ℝ), G ((2 : ℝ) ^ n * t) ≤ K ^ n * G t := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [pow_succ', mul_assoc]
      calc G (2 * ((2 : ℝ) ^ n * t))
          ≤ K * G ((2 : ℝ) ^ n * t) := hK_step _
        _ ≤ K * (K ^ n * G t) := mul_le_mul_of_nonneg_left (ih t) hK_pos.le
        _ = K ^ (n + 1) * G t := by ring
  have hint_norm_le_one : ∀ w : OrliczSpace ℝ G μ, ‖w‖ ≤ 1 →
      Integrable (fun x ↦ G (w x)) μ ∧ ∫ x, G (w x) ∂μ ≤ 1 := by
    intro w hw
    have hae_w := OrliczSpace.aestronglyMeasurable w
    have hae : AEStronglyMeasurable (fun x ↦ G (w x)) μ :=
      hG'.continuous.comp_aestronglyMeasurable hae_w
    have he1 : eLuxemburgNorm (toYoungFunction G) w μ ≤ 1 := by
      have hne := OrliczSpace.eLuxemburgNorm_ne_top w
      rw [OrliczSpace.norm_def, luxemburgNorm_def] at hw
      exact (ENNReal.toReal_le_toReal hne ENNReal.one_ne_top).1 hw
    have hmod := (eLuxemburgNorm_le_one_iff hG'.isYoungFunction hae_w).1 he1
    rw [orliczModular_def] at hmod
    have hlint : ∫⁻ x, ENNReal.ofReal (G (w x)) ∂μ ≤ 1 := by
      refine (lintegral_mono fun x ↦ ?_).trans hmod
      rw [toYoungFunction_apply, coe_nnNorm, Real.norm_eq_abs, hG'.abs (w x)]
    have hint : Integrable (fun x ↦ G (w x)) μ :=
      (lintegral_ofReal_ne_top_iff_integrable hae (Eventually.of_forall fun _ ↦ hG'.nonneg _)).1
        (lt_of_le_of_lt hlint ENNReal.one_lt_top).ne
    have hle : ∫ x, G (w x) ∂μ ≤ 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ hG'.nonneg _) hae]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top hlint).trans_eq ENNReal.toReal_one
    exact ⟨hint, hle⟩
  refine ⟨fun ε hε ↦ ?_⟩
  let n : ℕ := Nat.ceil (2 / ε)
  have hn_bound : 2 ≤ (2 : ℝ) ^ n * ε := by
    have h1 : 2 / ε ≤ (n : ℝ) := Nat.le_ceil _
    have h2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
      have hnat : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
      exact_mod_cast hnat
    have h3 : 2 / ε ≤ (2 : ℝ) ^ n := by linarith
    rwa [div_le_iff₀ hε] at h3
  set η : ℝ := 1 / (2 * K ^ (n + 1))
  have hη_pos : 0 < η := by positivity
  have hη_lt_half : η < 1 / 2 := by
    have hKp : 2 ≤ K ^ (n + 1) :=
      le_trans hK_ge2 (le_self_pow₀ (by linarith) (Nat.succ_ne_zero n))
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    linarith
  set θ : ℝ := min (1 / 2) (η / K)
  have hθ_pos : 0 < θ := lt_min one_half_pos (div_pos hη_pos hK_pos)
  have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_le_etaK : θ ≤ η / K := min_le_right _ _
  set r : ℝ := 1 / (1 + θ)
  have hr_pos : 0 < r := by positivity
  have hr_lt_one : r < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  refine ⟨2 * (1 - r), by linarith, fun u hu v hv huv ↦ ?_⟩
  obtain ⟨hint_u, hle_u⟩ := hint_norm_le_one u hu.le
  obtain ⟨hint_v, hle_v⟩ := hint_norm_le_one v hv.le
  have hint_mid : Integrable (fun x ↦ G (((1 / 2 : ℝ) • (u + v)) x)) μ := by
    have h_eq : (fun x ↦ G (((1 / 2 : ℝ) • (u + v)) x)) =ᵐ[μ]
        fun x ↦ G ((u x + v x) / 2) := by
      filter_upwards [OrliczSpace.coeFn_smul (1 / 2 : ℝ) (u + v),
        OrliczSpace.coeFn_add u v] with x hx1 hx2
      simp only [hx1, hx2, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring_nf
    refine Integrable.congr ?_ h_eq.symm
    refine Integrable.mono' ((hint_u.add hint_v).div_const 2)
      (hG'.continuous.comp_aestronglyMeasurable
        ((continuous_id.div_const 2).comp_aestronglyMeasurable
          ((OrliczSpace.aestronglyMeasurable u).add (OrliczSpace.aestronglyMeasurable v))))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hG'.nonneg _)]
    have hc := hG'.convexOn.2 (mem_univ (u x)) (mem_univ (v x))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, Pi.add_apply] at hc ⊢
    rw [show 1 / 2 * u x + 1 / 2 * v x = (u x + v x) / 2 by ring] at hc
    linarith
  have hint_diff : Integrable (fun x ↦ G (((1 / 2 : ℝ) • (u - v)) x)) μ := by
    have h_eq : (fun x ↦ G (((1 / 2 : ℝ) • (u - v)) x)) =ᵐ[μ]
        fun x ↦ G ((u x - v x) / 2) := by
      filter_upwards [OrliczSpace.coeFn_smul (1 / 2 : ℝ) (u - v),
        OrliczSpace.coeFn_sub u v] with x hx1 hx2
      simp only [hx1, hx2, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring_nf
    refine Integrable.congr ?_ h_eq.symm
    refine Integrable.mono' ((hint_u.add hint_v).div_const 2)
      (hG'.continuous.comp_aestronglyMeasurable
        ((continuous_id.div_const 2).comp_aestronglyMeasurable
          ((OrliczSpace.aestronglyMeasurable u).sub (OrliczSpace.aestronglyMeasurable v))))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hG'.nonneg _)]
    have hc := hG'.convexOn.2 (mem_univ (u x)) (mem_univ (-v x))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, hG'.map_neg, Pi.add_apply] at hc ⊢
    rw [show 1 / 2 * u x + 1 / 2 * -v x = (u x - v x) / 2 by ring] at hc
    linarith
  have hclark : ∫ x, G (((1 / 2 : ℝ) • (u + v)) x) ∂μ +
      ∫ x, G (((1 / 2 : ℝ) • (u - v)) x) ∂μ ≤ 1 := by
    rw [← integral_add hint_mid hint_diff]
    have hae : (fun x ↦ G (((1 / 2 : ℝ) • (u + v)) x) + G (((1 / 2 : ℝ) • (u - v)) x)) =ᵐ[μ]
        fun x ↦ G ((u x + v x) / 2) + G ((u x - v x) / 2) := by
      filter_upwards [OrliczSpace.coeFn_smul (1 / 2 : ℝ) (u + v),
        OrliczSpace.coeFn_add u v, OrliczSpace.coeFn_smul (1 / 2 : ℝ) (u - v),
        OrliczSpace.coeFn_sub u v] with x h1 h2 h3 h4
      simp only [h1, h2, h3, h4, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      ring_nf
    rw [integral_congr_ae hae]
    calc ∫ x, (G ((u x + v x) / 2) + G ((u x - v x) / 2)) ∂μ
        ≤ ∫ x, (G (u x) + G (v x)) / 2 ∂μ :=
          integral_mono ((hint_mid.add hint_diff).congr hae) ((hint_u.add hint_v).div_const 2)
            fun x ↦ midpoint_add_sub_le_of_convex_sqrt hG' hconv (u x) (v x)
      _ = (∫ x, G (u x) ∂μ + ∫ x, G (v x) ∂μ) / 2 := by
          rw [integral_div, integral_add hint_u hint_v]
      _ ≤ 1 := by linarith
  have hdiff_gt_one : 1 < ‖(2 : ℝ) ^ (n + 1) • ((1 / 2 : ℝ) • (u - v))‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), pow_succ']
    have hcalc : 2 * (2 : ℝ) ^ n * ((1 / 2) * ‖u - v‖) = (2 : ℝ) ^ n * ‖u - v‖ := by ring
    rw [hcalc]
    have hmul := mul_le_mul_of_nonneg_left huv (by positivity : 0 ≤ (2 : ℝ) ^ n)
    linarith
  have hdiff_mod_gt : 1 < ∫ x, G (((2 : ℝ) ^ (n + 1) • ((1 / 2 : ℝ) • (u - v))) x) ∂μ := by
    by_contra hle1; push Not at hle1
    have hae_w2 := OrliczSpace.aestronglyMeasurable ((2 : ℝ) ^ (n + 1) • ((1 / 2 : ℝ) • (u - v)))
    have hae_g : AEStronglyMeasurable
        (fun x ↦ G (((2 : ℝ) ^ (n + 1) • ((1 / 2 : ℝ) • (u - v))) x)) μ :=
      hG'.continuous.comp_aestronglyMeasurable hae_w2
    have hlint : ∫⁻ x, toYoungFunction G
        ‖((2 : ℝ) ^ (n + 1) • ((1 / 2 : ℝ) • (u - v))) x‖₊ ∂μ ≤ 1 := by
      have hcongr : (fun x ↦ toYoungFunction G
          ‖((2 : ℝ) ^ (n + 1) • ((1 / 2 : ℝ) • (u - v))) x‖₊) =
          fun x ↦ ENNReal.ofReal (G (((2 : ℝ) ^ (n + 1) • ((1 / 2 : ℝ) • (u - v))) x)) := by
        ext x
        rw [toYoungFunction_apply, coe_nnNorm, Real.norm_eq_abs, hG'.abs]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal]
      · exact (ENNReal.ofReal_le_ofReal hle1).trans_eq ENNReal.ofReal_one
      · refine (lintegral_ofReal_ne_top_iff_integrable hae_g
          (Eventually.of_forall fun _ ↦ hG'.nonneg _)).1 ?_
        have hdom : Integrable (fun x ↦ K ^ (n + 1) * G (((1 / 2 : ℝ) • (u - v)) x)) μ :=
          hint_diff.const_mul _
        have hdom_lt := (lintegral_ofReal_ne_top_iff_integrable
          hdom.aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (hG'.nonneg _))).2 hdom
        refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.2 hdom_lt))
        filter_upwards [OrliczSpace.coeFn_smul ((2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) • (u - v))]
          with x hx
        rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (hG'.nonneg _))]
        simp only [hx, Pi.smul_apply, smul_eq_mul]
        exact hK_pow (n + 1) _
      · exact Eventually.of_forall fun _ ↦ hG'.nonneg _
    have he1 := (eLuxemburgNorm_le_one_iff hG'.isYoungFunction hae_w2).2
      (by rwa [orliczModular_def])
    rw [OrliczSpace.norm_def, luxemburgNorm_def] at hdiff_gt_one
    have hto : (eLuxemburgNorm (toYoungFunction G)
        ((2 : ℝ) ^ (n + 1) • ((1 / 2 : ℝ) • (u - v))) μ).toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top he1).trans_eq ENNReal.toReal_one
    linarith
  have hdiff_lower : 2 * η ≤ ∫ x, G (((1 / 2 : ℝ) • (u - v)) x) ∂μ := by
    have hstep1 : ∫ x, G (((2 : ℝ) ^ (n + 1) • ((1 / 2 : ℝ) • (u - v))) x) ∂μ ≤
        K ^ (n + 1) * ∫ x, G (((1 / 2 : ℝ) • (u - v)) x) ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ hG'.nonneg _)
        (hint_diff.const_mul _) ?_
      filter_upwards [OrliczSpace.coeFn_smul ((2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) • (u - v))]
        with x hx
      simp only [hx, Pi.smul_apply, smul_eq_mul]
      exact hK_pow (n + 1) _
    have hprod : 2 * η * K ^ (n + 1) = 1 := by
      dsimp [η]; field_simp [hK_pos.ne']
    nlinarith [pow_pos hK_pos (n + 1)]
  have hmid_le : ∫ x, G (((1 / 2 : ℝ) • (u + v)) x) ∂μ ≤ 1 - 2 * η := by linarith
  have hscale : ∫ x, G (‖((1 / 2 : ℝ) • (u + v)) x‖ / r) ∂μ ≤ 1 := by
    have h1r : ∀ t : ℝ, 0 ≤ t → G (t / r) ≤ (1 + θ * K) * G t := by
      intro t ht
      have hdiv : t / r = (1 - θ) * t + θ * (2 * t) := by
        dsimp [r]; rw [one_div, div_inv_eq_mul]; ring
      rw [hdiv]
      have hc := hG'.convexOn.2 (mem_univ t) (mem_univ (2 * t))
        (by linarith) hθ_pos.le (sub_add_cancel 1 θ)
      simp only [smul_eq_mul] at hc
      have h2t := hK_step t
      nlinarith [hG'.nonneg t]
    have hcongr_g : (fun x ↦ G (‖((1 / 2 : ℝ) • (u + v)) x‖ / r)) =
        fun x ↦ G (|((1 / 2 : ℝ) • (u + v)) x| / r) := by
      ext x; rw [Real.norm_eq_abs]
    have hcongr_abs : (fun x ↦ G (|((1 / 2 : ℝ) • (u + v)) x|)) =
        fun x ↦ G (((1 / 2 : ℝ) • (u + v)) x) := by
      ext x; rw [hG'.abs]
    calc ∫ x, G (‖((1 / 2 : ℝ) • (u + v)) x‖ / r) ∂μ
        = ∫ x, G (|((1 / 2 : ℝ) • (u + v)) x| / r) ∂μ := by rw [hcongr_g]
      _ ≤ ∫ x, (1 + θ * K) * G (|((1 / 2 : ℝ) • (u + v)) x|) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ hG'.nonneg _)
            ((hint_mid.congr (Eventually.of_forall fun x ↦ (hG'.abs _).symm)).const_mul _)
            (Eventually.of_forall fun x ↦ h1r _ (abs_nonneg _))
      _ = (1 + θ * K) * ∫ x, G (((1 / 2 : ℝ) • (u + v)) x) ∂μ := by
          rw [integral_const_mul, hcongr_abs]
      _ ≤ (1 + η) * (1 - 2 * η) := by
          have hθK : θ * K ≤ η := (le_div_iff₀ hK_pos).1 hθ_le_etaK
          have hnonneg : 0 ≤ ∫ x, G (((1 / 2 : ℝ) • (u + v)) x) ∂μ :=
            integral_nonneg fun _ ↦ hG'.nonneg _
          nlinarith
      _ ≤ 1 := by nlinarith
  have hmid_norm_le : ‖(1 / 2 : ℝ) • (u + v)‖ ≤ r := by
    let rnn : ℝ≥0 := ⟨r, hr_pos.le⟩
    have hae_m := OrliczSpace.aestronglyMeasurable ((1 / 2 : ℝ) • (u + v))
    have hlint_r : ∫⁻ x, toYoungFunction G
        (‖((1 / 2 : ℝ) • (u + v)) x‖₊ / rnn) ∂μ ≤ 1 := by
      have hcongr : (fun x ↦ toYoungFunction G (‖((1 / 2 : ℝ) • (u + v)) x‖₊ / rnn)) =
          fun x ↦ ENNReal.ofReal (G (‖((1 / 2 : ℝ) • (u + v)) x‖ / r)) := by
        ext x; rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm]; rfl
      have hint_sc : Integrable (fun x ↦ G (‖((1 / 2 : ℝ) • (u + v)) x‖ / r)) μ := by
        refine Integrable.mono'
          ((hint_mid.congr (Eventually.of_forall fun x ↦ (hG'.abs _).symm)).const_mul (1 + θ * K))
          (hG'.continuous.comp_aestronglyMeasurable
            ((continuous_id.div_const r).comp_aestronglyMeasurable hae_m.norm))
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (hG'.nonneg _), Real.norm_eq_abs]
        have hdiv : |((1 / 2 : ℝ) • (u + v)) x| / r =
            (1 - θ) * |((1 / 2 : ℝ) • (u + v)) x| + θ * (2 * |((1 / 2 : ℝ) • (u + v)) x|) := by
          dsimp [r]; field_simp [show (1 : ℝ) + θ ≠ 0 by linarith]; ring
        rw [hdiv]
        have hc := hG'.convexOn.2
          (mem_univ (|((1 / 2 : ℝ) • (u + v)) x|))
          (mem_univ (2 * |((1 / 2 : ℝ) • (u + v)) x|))
          (by linarith) hθ_pos.le (sub_add_cancel 1 θ)
        simp only [smul_eq_mul] at hc
        have h2t := hK_step (|((1 / 2 : ℝ) • (u + v)) x|)
        nlinarith [hG'.nonneg (|((1 / 2 : ℝ) • (u + v)) x|)]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_sc
        (Eventually.of_forall fun _ ↦ hG'.nonneg _)]
      exact (ENNReal.ofReal_le_ofReal hscale).trans_eq ENNReal.ofReal_one
    have he_le := (eLuxemburgNorm_le_coe_iff hG'.isYoungFunction hae_m hr_pos).2 hlint_r
    rw [OrliczSpace.norm_def, luxemburgNorm_def]
    have hto := ENNReal.toReal_mono ENNReal.coe_ne_top he_le
    rwa [ENNReal.coe_toReal] at hto
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hmid_norm_le
  linarith

private lemma uniformConvex_coord_step {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (u v : H) {ε₀ δ : ℝ} (hε₀ : 0 < ε₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hu1 : ‖u‖ ≤ 1) (hv1 : ‖v‖ ≤ 1) (huv : ε₀ / 2 ≤ ‖u - v‖)
    (hball : ∀ ⦃a b : H⦄, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ε₀ / 2 ≤ ‖a - b‖ → ‖a + b‖ ≤ 2 * 1 - δ) :
    ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) - (δ * (ε₀ / 4) / 4) ^ 2 := by
  set r : ℝ := max ‖u‖ ‖v‖
  have hr_le1 : r ≤ 1 := max_le hu1 hv1
  have hr_ge : ε₀ / 4 ≤ r := by
    have htri : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
    have h1 : ‖u‖ ≤ r := le_max_left _ _
    have h2 : ‖v‖ ≤ r := le_max_right _ _
    linarith
  set η₀ : ℝ := δ * (ε₀ / 4) / 4
  have hη₀_pos : 0 < η₀ := by dsimp [η₀]; positivity
  by_cases hdiff : η₀ ≤ |‖u‖ - ‖v‖|
  · have hsq1 : η₀ ^ 2 ≤ (‖u‖ - ‖v‖) ^ 2 := by
      have := (sq_le_sq₀ hη₀_pos.le (abs_nonneg _)).2 hdiff
      rwa [sq_abs] at this
    have htri_sq : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (norm_add_le u v)
    nlinarith
  · push Not at hdiff
    have habs := abs_lt.1 hdiff
    have hru : r - η₀ ≤ ‖u‖ := by
      dsimp [r]; rcases le_total ‖u‖ ‖v‖ with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have hrv : r - η₀ ≤ ‖v‖ := by
      dsimp [r]; rcases le_total ‖u‖ ‖v‖ with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have hr_sub_nonneg : 0 ≤ r - η₀ := by
      have hη_le : η₀ ≤ ε₀ / 4 := by dsimp [η₀]; nlinarith
      linarith
    have hu_sq : (r - η₀) ^ 2 ≤ ‖u‖ ^ 2 := (sq_le_sq₀ hr_sub_nonneg (norm_nonneg u)).2 hru
    have hv_sq : (r - η₀) ^ 2 ≤ ‖v‖ ^ 2 := (sq_le_sq₀ hr_sub_nonneg (norm_nonneg v)).2 hrv
    have hsum_ball : ‖u + v‖ ≤ (2 - δ) * r := by
      have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_ge
      have hu_sc : ‖r⁻¹ • u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le), inv_mul_le_iff₀ hr_pos,
          mul_one]
        exact le_max_left ‖u‖ ‖v‖
      have hv_sc : ‖r⁻¹ • v‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le), inv_mul_le_iff₀ hr_pos,
          mul_one]
        exact le_max_right ‖u‖ ‖v‖
      have huv_sc : ε₀ / 2 ≤ ‖r⁻¹ • u - r⁻¹ • v‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le),
          le_inv_mul_iff₀ hr_pos]
        exact (mul_le_of_le_one_left (by positivity) hr_le1).trans huv
      have hb := hball hu_sc hv_sc huv_sc
      rw [← smul_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le),
        inv_mul_le_iff₀ hr_pos] at hb
      nlinarith
    have hsum_sq : ‖u + v‖ ^ 2 ≤ ((2 - δ) * r) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (by positivity))).2 hsum_ball
    have hη_sq : η₀ ^ 2 ≤ δ * (ε₀ / 4) ^ 2 := by dsimp [η₀]; nlinarith [sq_nonneg (ε₀ / 4)]
    have hr_sq_ge : (ε₀ / 4) ^ 2 ≤ r ^ 2 := (sq_le_sq₀ (by positivity) (by positivity)).2 hr_ge
    have h4_sub : 4 * (r - η₀) ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by linarith
    have h8_le : 8 * r * η₀ ≤ 2 * δ * r ^ 2 := by
      have h8 : 8 * η₀ ≤ 2 * δ * r := by dsimp [η₀]; nlinarith
      nlinarith [hr_ge, hε₀]
    have hδr : δ * (ε₀ / 4) ^ 2 ≤ δ * r ^ 2 := mul_le_mul_of_nonneg_left hr_sq_ge hδ0.le
    calc ‖u + v‖ ^ 2
        ≤ ((2 - δ) * r) ^ 2 := hsum_sq
      _ = 4 * r ^ 2 - 4 * δ * r ^ 2 + δ ^ 2 * r ^ 2 := by ring
      _ ≤ 4 * r ^ 2 - 3 * δ * r ^ 2 := by nlinarith [sq_nonneg r]
      _ ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) + 8 * r * η₀ - 3 * δ * r ^ 2 := by nlinarith [sq_nonneg η₀]
      _ ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) - δ * r ^ 2 := by linarith
      _ ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) - η₀ ^ 2 := by linarith

/-- Uniform convexity of the $\ell^2$ product `WithLp 2 (E × F)` of uniformly convex real normed
spaces. -/
theorem uniformConvexSpace_withLp_two_prod {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [UniformConvexSpace F] :
    UniformConvexSpace (WithLp 2 (E × F)) := by
  refine ⟨fun ε hε ↦ ?_⟩
  set ε₀ : ℝ := min ε 2
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_two
  obtain ⟨δ₁_raw, hδ₁_raw, hE⟩ :=
    exists_forall_closed_ball_dist_add_le_two_mul_sub E (half_pos hε₀_pos) 1
  obtain ⟨δ₂_raw, hδ₂_raw, hF⟩ :=
    exists_forall_closed_ball_dist_add_le_two_mul_sub F (half_pos hε₀_pos) 1
  set δ₁ : ℝ := min δ₁_raw 1
  set δ₂ : ℝ := min δ₂_raw 1
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₁_raw zero_lt_one
  have hδ₂_pos : 0 < δ₂ := lt_min hδ₂_raw zero_lt_one
  set η : ℝ := min (δ₁ * (ε₀ / 4) / 4) (δ₂ * (ε₀ / 4) / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  set c : ℝ := min (η ^ 2) 3
  have hc_pos : 0 < c := lt_min (sq_pos_of_pos hη_pos) (by norm_num)
  have hc_le3 : c ≤ 3 := min_le_right _ _
  refine ⟨2 - Real.sqrt (4 - c), ?_, fun x hx y hy hxy ↦ ?_⟩
  · have hlt : Real.sqrt (4 - c) < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    linarith
  · have hx_sq : ‖(WithLp.ofLp x).1‖ ^ 2 + ‖(WithLp.ofLp x).2‖ ^ 2 = 1 := by
      have h := WithLp.prod_norm_sq_eq_of_L2 x; rw [hx, one_pow] at h; exact h.symm
    have hy_sq : ‖(WithLp.ofLp y).1‖ ^ 2 + ‖(WithLp.ofLp y).2‖ ^ 2 = 1 := by
      have h := WithLp.prod_norm_sq_eq_of_L2 y; rw [hy, one_pow] at h; exact h.symm
    have hxy_sq : ε₀ ^ 2 ≤
        ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ^ 2 +
          ‖(WithLp.ofLp x).2 - (WithLp.ofLp y).2‖ ^ 2 := by
      have h := WithLp.prod_norm_sq_eq_of_L2 (x - y)
      change ‖x - y‖ ^ 2 = ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ^ 2 +
        ‖(WithLp.ofLp x).2 - (WithLp.ofLp y).2‖ ^ 2 at h
      rw [← h]
      exact (sq_le_sq₀ hε₀_pos.le (norm_nonneg (x - y))).2 ((min_le_left ε 2).trans hxy)
    have hsum_sq : ‖x + y‖ ^ 2 ≤ 4 - c := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(WithLp.ofLp x).1 + (WithLp.ofLp y).1‖ ^ 2 +
        ‖(WithLp.ofLp x).2 + (WithLp.ofLp y).2‖ ^ 2 ≤ 4 - c
      have h1_other : ‖(WithLp.ofLp x).1 + (WithLp.ofLp y).1‖ ^ 2 ≤
          2 * (‖(WithLp.ofLp x).1‖ ^ 2 + ‖(WithLp.ofLp y).1‖ ^ 2) := by
        have := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2
          (norm_add_le (WithLp.ofLp x).1 (WithLp.ofLp y).1)
        nlinarith [sq_nonneg (‖(WithLp.ofLp x).1‖ - ‖(WithLp.ofLp y).1‖)]
      have h2_other : ‖(WithLp.ofLp x).2 + (WithLp.ofLp y).2‖ ^ 2 ≤
          2 * (‖(WithLp.ofLp x).2‖ ^ 2 + ‖(WithLp.ofLp y).2‖ ^ 2) := by
        have := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2
          (norm_add_le (WithLp.ofLp x).2 (WithLp.ofLp y).2)
        nlinarith [sq_nonneg (‖(WithLp.ofLp x).2‖ - ‖(WithLp.ofLp y).2‖)]
      rcases le_total (‖(WithLp.ofLp x).2 - (WithLp.ofLp y).2‖ ^ 2)
          (‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ^ 2) with hdom | hdom
      · have hsq_half : (ε₀ / 2) ^ 2 ≤ ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ^ 2 := by
          nlinarith [sq_nonneg ε₀]
        have hlin : ε₀ / 2 ≤ ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ := by
          nlinarith [norm_nonneg ((WithLp.ofLp x).1 - (WithLp.ofLp y).1)]
        have hb1 := uniformConvex_coord_step (WithLp.ofLp x).1 (WithLp.ofLp y).1
          hε₀_pos hδ₁_pos (min_le_right _ _)
          (by nlinarith [sq_nonneg ‖(WithLp.ofLp x).2‖])
          (by nlinarith [sq_nonneg ‖(WithLp.ofLp y).2‖])
          hlin (fun a b ha hb hab ↦ (hE ha hb hab).trans (by linarith [min_le_left δ₁_raw 1]))
        have hη_le : c ≤ (δ₁ * (ε₀ / 4) / 4) ^ 2 :=
          (min_le_left _ _).trans ((sq_le_sq₀ hη_pos.le (by positivity)).2 (min_le_left _ _))
        linarith
      · have hsq_half : (ε₀ / 2) ^ 2 ≤ ‖(WithLp.ofLp x).2 - (WithLp.ofLp y).2‖ ^ 2 := by
          nlinarith [sq_nonneg ε₀]
        have hlin : ε₀ / 2 ≤ ‖(WithLp.ofLp x).2 - (WithLp.ofLp y).2‖ := by
          nlinarith [norm_nonneg ((WithLp.ofLp x).2 - (WithLp.ofLp y).2)]
        have hb2 := uniformConvex_coord_step (WithLp.ofLp x).2 (WithLp.ofLp y).2
          hε₀_pos hδ₂_pos (min_le_right _ _)
          (by nlinarith [sq_nonneg ‖(WithLp.ofLp x).1‖])
          (by nlinarith [sq_nonneg ‖(WithLp.ofLp y).1‖])
          hlin (fun a b ha hb hab ↦ (hF ha hb hab).trans (by linarith [min_le_left δ₂_raw 1]))
        have hη_le : c ≤ (δ₂ * (ε₀ / 4) / 4) ^ 2 :=
          (min_le_left _ _).trans ((sq_le_sq₀ hη_pos.le (by positivity)).2 (min_le_right _ _))
        linarith
    have hsqrt := Real.sqrt_le_sqrt hsum_sq
    rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
    linarith

/-- **Counterexample to Lemma 3.1 (`main.tex` line 326) $\ell^1$ product uniform convexity**:
for any `0 < T` and any $N$-function `G`, the $\ell^1$ direct sum
`WithLp 1 (OrliczSpace ℝ G (intervalMeasure T) × OrliczSpace ℝ G (intervalMeasure T))` is not
uniformly convex. -/
theorem not_uniformConvexSpace_withLp_one_orlicz_prod {T : ℝ} (hT : 0 < T) (G : ℝ → ℝ)
    [Fact (IsNFunction G)] :
    ¬ UniformConvexSpace
      (WithLp 1 (OrliczSpace ℝ G (intervalMeasure T) × OrliczSpace ℝ G (intervalMeasure T))) := by
  have := isFiniteMeasure_intervalMeasure T
  let c : OrliczSpace ℝ G (intervalMeasure T) :=
    OrliczSpace.indicatorConst MeasurableSet.univ (measure_ne_top _ _) (1 : ℝ)
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hae1 : (1 : ℝ → ℝ) =ᵐ[intervalMeasure T] 0 := by
      have hae_c := OrliczSpace.coeFn_indicatorConst (E := ℝ) (Φ := G) (μ := intervalMeasure T)
        MeasurableSet.univ (measure_ne_top _ _) (1 : ℝ)
      have hae_z : (c : ℝ → ℝ) =ᵐ[intervalMeasure T] 0 := by
        rw [hc0]; exact OrliczSpace.coeFn_zero
      filter_upwards [hae_c, hae_z] with x hcx hzx
      change (1 : ℝ) = (0 : ℝ → ℝ) x
      simpa only [Set.indicator_univ] using hcx.symm.trans hzx
    have hmeas0 : intervalMeasure T univ = 0 := by
      have hsub : (univ : Set ℝ) ⊆ {x | (1 : ℝ) ≠ 0} := fun _ _ ↦ one_ne_zero
      exact measure_mono_null hsub (ae_iff.1 hae1)
    have hpos : 0 < intervalMeasure T univ := by
      rw [intervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_pos.2 hT
    exact hpos.ne' hmeas0
  have hc_norm_pos : 0 < ‖c‖ := norm_pos_iff.2 hc_ne
  let u : OrliczSpace ℝ G (intervalMeasure T) := ‖c‖⁻¹ • c
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc_norm_pos.ne']
  intro hUC
  obtain ⟨δ, hδ_pos, hδ⟩ := hUC.uniform_convex zero_lt_two
  let x : WithLp 1 (OrliczSpace ℝ G (intervalMeasure T) × OrliczSpace ℝ G (intervalMeasure T)) :=
    WithLp.toLp 1 (u, 0)
  let y : WithLp 1 (OrliczSpace ℝ G (intervalMeasure T) × OrliczSpace ℝ G (intervalMeasure T)) :=
    WithLp.toLp 1 (0, u)
  have hx : ‖x‖ = 1 := by
    rw [WithLp.prod_norm_eq_of_L1]; simp [x, hu_norm]
  have hy : ‖y‖ = 1 := by
    rw [WithLp.prod_norm_eq_of_L1]; simp [y, hu_norm]
  have hxy_sub : 2 ≤ ‖x - y‖ := by
    rw [WithLp.prod_norm_eq_of_L1]; simp [x, y, hu_norm]; norm_num
  have hxy_add := hδ hx hy hxy_sub
  have hsum : ‖x + y‖ = 2 := by
    rw [WithLp.prod_norm_eq_of_L1]; simp [x, y, hu_norm]; norm_num
  linarith

end UniformConvexity

end Papers.arxiv_2408_01842
