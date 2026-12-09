module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Barski, Rafał Łochowski, "Affine
   term structure models driven by independent L\'evy processes", arXiv:2402.07503,
   https://arxiv.org/abs/2402.07503. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07503.Prerequisites.Probability.AffineTermStructure.Stationary
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2402_07503.MomentTruncatedGronwall

import PaperLib.Analysis.Asymptotics.KaramataInverse
import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Fractional Moments, Fat Tails, and Stationary Limit Laws of $\mathbb{A}_g$ Models

Completes Section 3.2 of Barski–Łochowski (`arXiv:2402.07503v1`) in
standard Lean axioms:
1. **Fractional moments (Proposition 3.6, Remark 3.7)**:
   `integrable_rpow_of_lt`, `integral_rpow_eq_laplace_of_isAgProcess`,
   `moment_le_exp_mul_of_momentODESolution`, `moment_le_exp_mul_momentODESolution`,
   `moments_r_le_exp_mul_momentMajorant`, `exists_const_moments_r_le_exp_of_pos`,
   `limsup_moments_r_le_autonomousRoot`.
2. **Fat tails (Proposition 3.8, Remark 3.9)**:
   `not_integrable_rpow_of_ge`, `not_integrable_rpow_of_gt` (including $p = \alpha_g$).
3. **Stationary limits and tail asymptotics (Proposition 3.10)**:
   `stationary_limit_iff`, `stationary_limit_dirac_zero`, `stationary_limit_mean_eq`,
   `stationary_limit_tail_asymptotic`.

## Source correspondence

Corresponds to Propositions 3.6, 3.8, 3.10 and Remarks 3.7, 3.9 in Section 3.2 of
`CIR_independent_new12022024.tex` (`arXiv:2402.07503v1`).
See `README.md#formalization-notes` for Peano non-uniqueness at $r_0 = 0, b > 0$.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped Asymptotics BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2402_07503

/-! ### 1. Fractional Moments (Proposition 3.6 & Remark 3.7) -/

private lemma rpow_le_one_add_rpow {θ p z : ℝ} (hθ0 : 0 ≤ θ) (hθp : θ ≤ p) (hz : 0 ≤ z) :
    z ^ θ ≤ 1 + z ^ p := by
  rcases le_or_gt z 1 with hz1 | hz1
  · linarith [Real.rpow_le_one hz hz1 hθ0, Real.rpow_nonneg hz p]
  · linarith [Real.rpow_le_rpow_of_exponent_le hz1.le hθp]

/-- Finiteness of the $p$-th moment $\mathbb{E}_{r_0}[R(t)^p] < \infty$ for every canonical
$\mathbb{A}_g$ short-rate process when $p \in (0, \alpha_g)$ and $r_0 \ge 0$. -/
theorem integrable_rpow_of_lt (P : AgParams) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hAg : IsAgProcess P ℱ Prob R) {r₀ p : ℝ} (hr₀ : 0 ≤ r₀)
    (hp : p ∈ Ioo 0 (P.α P.lastIdx)) (t : ℝ≥0) :
    Integrable (fun ω ↦ R t ω ^ p) (Prob r₀) := by
  by_cases hp1 : 1 < p
  · exact (integrable_rpow_of_lt_one_two P hAg hr₀ ⟨hp1, hp.2⟩ t).1
  · have hCBI := isAgProcess_iff.mp hAg
    let _ : IsProbabilityMeasure (Prob r₀) := hCBI.markov.isProbabilityMeasure hr₀
    have hm_t : Measurable (R t) := ((hCBI.markov.stronglyAdapted t).mono (ℱ.le t)).measurable
    refine ((integrable_const (1 : ℝ)).add (integrable_rate_of_isAgProcess P hAg hr₀ t)).mono'
      (hm_t.pow_const p).aestronglyMeasurable ?_
    filter_upwards [hCBI.markov.ae_nonneg hr₀] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hω t) p)]
    simpa only [Pi.add_apply, Real.rpow_one] using
      rpow_le_one_add_rpow hp.1.le (not_lt.mp hp1) (hω t)

/-- Exact compensated Laplace integral formula for the $p$-th moment of a canonical $\mathbb{A}_g$
short-rate process when $p \in (1, \alpha_g)$ and $r_0 \ge 0$. -/
theorem integral_rpow_eq_laplace_of_isAgProcess (P : AgParams) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω}
    {R : ℝ≥0 → Ω → ℝ} (hAg : IsAgProcess P ℱ Prob R) {r₀ p : ℝ} (hr₀ : 0 ≤ r₀)
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) (t : ℝ≥0) :
    IntegrableOn (fun lam : ℝ ↦
        ((∫ ω, Real.exp (-lam * R t ω) ∂(Prob r₀)) - 1 + lam * P.meanRate r₀ (t : ℝ)) *
          lam ^ (-1 - p)) (Ioi 0) volume ∧
      ∫ ω, R t ω ^ p ∂(Prob r₀) = cp p * ∫ lam in Ioi (0 : ℝ),
        ((∫ ω, Real.exp (-lam * R t ω) ∂(Prob r₀)) - 1 + lam * P.meanRate r₀ (t : ℝ)) *
          lam ^ (-1 - p) := by
  have hCBI := isAgProcess_iff.mp hAg
  let _ : IsProbabilityMeasure (Prob r₀) := hCBI.markov.isProbabilityMeasure hr₀
  have hp12 : p ∈ Ioo 1 2 := ⟨hp.1, hp.2.trans_le (P.hα_mem P.lastIdx).2⟩
  have h := integral_rpow_eq_laplace_of_integrable hp12
    ((hCBI.markov.stronglyAdapted t).mono (ℱ.le t)).measurable
    ((hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ hω t)
    (integrable_rate_of_isAgProcess P hAg hr₀ t)
    (integrable_rpow_of_lt_one_two P hAg hr₀ hp t).1
  rwa [integral_rate_eq_meanRate P hAg hr₀ t] at h

private lemma integrable_genLaplaceComb_prod_zero (P : AgParams) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hAg : IsAgProcess P ℱ Prob R) {r₀ p : ℝ} (hr₀ : 0 ≤ r₀)
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) (T : ℝ≥0)
    (hm_RT : Measurable (Function.uncurry fun (u : ℝ) (ω : Ω) ↦
      max 0 (R (min u.toNNReal T) ω))) :
    Integrable (fun q : ℝ × (ℝ × Ω) ↦
      genLaplaceComb P q.1 (max 0 (R (min q.2.1.toNNReal T) q.2.2)) * q.1 ^ (-1 - p))
      ((volume.restrict (Ioi 0)).prod ((volume.restrict (Ioc 0 (T : ℝ))).prod (Prob r₀))) := by
  have hCBI := isAgProcess_iff.mp hAg
  let _ : IsProbabilityMeasure (Prob r₀) := hCBI.markov.isProbabilityMeasure hr₀
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  have hp2 : p < 2 := hp.2.trans_le (P.hα_mem P.lastIdx).2
  have hcp_pos := cp_pos ⟨hp.1, hp2⟩
  let K_gron : ℝ := (exists_uniform_gronwall_const_truncRpow P hp).choose
  have hK_gron := (exists_uniform_gronwall_const_truncRpow P hp).choose_spec
  let w : Fin P.g → ℝ := fun k ↦
    if P.α k = 2 then (cp p)⁻¹ * (p * (p - 1)) else Real.Gamma (P.α k - p)
  have hw_nn : ∀ k : Fin P.g, 0 ≤ w k := fun k ↦ by
    dsimp [w]; split_ifs
    · exact mul_nonneg (inv_pos.mpr hcp_pos).le (mul_nonneg hp0.le (by linarith [hp.1]))
    · exact (Real.Gamma_pos_of_pos (by linarith [hp.2.trans_le (P.last_le_α k)])).le
  let c₁ : ℝ := |P.a| * (cp p)⁻¹ * p; let c₂ : ℝ := P.b * (cp p)⁻¹ * p
  have hc₁_nn : 0 ≤ c₁ := mul_nonneg (mul_nonneg (abs_nonneg _) (inv_pos.mpr hcp_pos).le) hp0.le
  have hc₂_nn : 0 ≤ c₂ := mul_nonneg (mul_nonneg P.hb (inv_pos.mpr hcp_pos).le) hp0.le
  let C_b : ℝ := c₁ + c₂ + ∑ k : Fin P.g, P.η k * w k
  have hCb_nn : 0 ≤ C_b := add_nonneg (add_nonneg hc₁_nn hc₂_nn)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (P.hη_pos k).le (hw_nn k))
  have hinner_bd : ∀ z ≥ (0 : ℝ),
      ∫⁻ lam in Ioi (0 : ℝ), ‖genLaplaceComb P lam z * lam ^ (-1 - p)‖ₑ ≤
        ENNReal.ofReal (C_b * (1 + z ^ p)) := fun z hz ↦ by
    let g_z : ℝ → ℝ := fun lam ↦
      (|P.a| * z + P.b) * (lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p)) +
        ∑ k : Fin P.g, P.η k * (z * Real.exp (-lam * z) * lam ^ (P.α k - 1 - p))
    have hg_int : IntegrableOn g_z (Ioi 0) volume :=
      ((integrableOn_laplace_weight_one_sub_exp hp.1 hp2 hz).const_mul _).add
        (MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦
          integrableOn_genTerm3_comp P hp hz k)
    have hpt : ∀ lam ∈ Ioi (0 : ℝ), ‖genLaplaceComb P lam z * lam ^ (-1 - p)‖ₑ ≤
        ENNReal.ofReal (g_z lam) := fun lam (hlam : 0 < lam) ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ?_
      have hsum : (∑ k : Fin P.g, P.η k * lam ^ P.α k) * z * Real.exp (-lam * z) *
          lam ^ (-1 - p) =
          ∑ k : Fin P.g, P.η k * (z * Real.exp (-lam * z) * lam ^ (P.α k - 1 - p)) := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show P.η k * lam ^ P.α k * z * Real.exp (-lam * z) * lam ^ (-1 - p) =
            P.η k * (z * Real.exp (-lam * z) * (lam ^ P.α k * lam ^ (-1 - p))) by ring,
          ← Real.rpow_add hlam, show P.α k + (-1 - p) = P.α k - 1 - p by ring]
      have hrew : genLaplaceComb P lam z * lam ^ (-1 - p) =
          (P.a * z) * (lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p)) +
          P.b * (lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p)) +
          ∑ k : Fin P.g, P.η k * (z * Real.exp (-lam * z) * lam ^ (P.α k - 1 - p)) := by
        rw [genLaplaceComb_def, add_mul, add_mul, hsum]; ring
      have hw_nn1 : 0 ≤ lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p) := mul_nonneg
        (mul_nonneg hlam.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))))
        (Real.rpow_nonneg hlam.le _)
      have hw_nn2 : 0 ≤ ∑ k : Fin P.g,
          P.η k * (z * Real.exp (-lam * z) * lam ^ (P.α k - 1 - p)) := Finset.sum_nonneg
        fun k _ ↦ mul_nonneg (P.hη_pos k).le
          (mul_nonneg (mul_nonneg hz (Real.exp_nonneg _)) (Real.rpow_nonneg hlam.le _))
      rw [hrew]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _)
        (abs_of_nonneg hw_nn2).le)).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hz, abs_of_nonneg hw_nn1,
        abs_mul, abs_of_nonneg P.hb, abs_of_nonneg hw_nn1]
      dsimp only [g_z]; linarith
    have hg_nn : ∀ lam ∈ Ioi (0 : ℝ), 0 ≤ g_z lam := fun lam hlam ↦
      add_nonneg (mul_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) hz) P.hb)
        (mul_nonneg (mul_nonneg hlam.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (by nlinarith [show (0 : ℝ) < lam from hlam])))) (Real.rpow_nonneg hlam.le _)))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (P.hη_pos k).le (mul_nonneg
          (mul_nonneg hz (Real.exp_nonneg _)) (Real.rpow_nonneg hlam.le _)))
    have hg_le : ∫ lam in Ioi (0 : ℝ), g_z lam ≤ C_b * (1 + z ^ p) := by
      have hw1 : ∫ lam in Ioi (0 : ℝ), lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p) =
          (cp p)⁻¹ * p * z ^ (p - 1) := by
        have h := laplace_weight_one_sub_exp hp.1 hp2 hz; rw [← cp_def] at h
        rw [← inv_mul_cancel_left₀ hcp_pos.ne' (∫ lam in Ioi (0 : ℝ), _), h]; ring
      have hz_m1 : z * z ^ (p - 1) = z ^ p := by
        rcases hz.eq_or_lt with rfl | hz_pos
        · simp [Real.zero_rpow hp0.ne']
        · rw [← Real.rpow_one_add' hz_pos.le (by linarith [hp.1] : 1 + (p - 1) ≠ 0),
            show 1 + (p - 1) = p by ring]
      have hzp1_bd : z ^ (p - 1) ≤ 1 + z ^ p :=
        rpow_le_one_add_rpow (by linarith [hp.1]) (by linarith) hz
      have hsum_eq : ∫ lam in Ioi (0 : ℝ),
            ∑ k : Fin P.g, P.η k * (z * Real.exp (-lam * z) * lam ^ (P.α k - 1 - p)) ≤
          (∑ k : Fin P.g, P.η k * w k) * (1 + z ^ p) := by
        rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦
          integrableOn_genTerm3_comp P hp hz k, Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ ↦ ?_; rw [MeasureTheory.integral_const_mul]
        by_cases hk : P.α k = 2
        · have h := laplace_weight_mul_exp_one_sub_p hp.1 hp2 hz; rw [← cp_def] at h
          have hint_k : ∫ lam in Ioi (0 : ℝ), z * Real.exp (-lam * z) * lam ^ (P.α k - 1 - p) =
              w k * z ^ (p - 1) := by
            rw [hk, show (2 : ℝ) - 1 - p = 1 - p by ring]
            dsimp only [w]; rw [ite_eq_left hk,
              ← inv_mul_cancel_left₀ hcp_pos.ne' (∫ lam in Ioi (0 : ℝ), _), h]; ring
          rw [hint_k, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hzp1_bd (mul_nonneg (P.hη_pos k).le (hw_nn k))
        · have hk_lt : P.α k < 2 := lt_of_le_of_ne (P.hα_mem k).2 hk
          have h := laplace_weight_mul_exp_alpha_sub_one_sub_p hp.1
            (hp.2.trans_le (P.last_le_α k)) hk_lt hz
          rw [← cp_def] at h
          have hint_k : ∫ lam in Ioi (0 : ℝ), z * Real.exp (-lam * z) * lam ^ (P.α k - 1 - p) =
              w k * z ^ (p + 1 - P.α k) := by
            dsimp only [w]; rw [ite_eq_right hk,
              ← inv_mul_cancel_left₀ hcp_pos.ne' (∫ lam in Ioi (0 : ℝ), _), h,
              ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hcp_pos.ne', one_mul]
          rw [hint_k, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (rpow_le_one_add_rpow (by linarith [hp.1, hk_lt])
            (by linarith [(P.hα_mem k).1]) hz) (mul_nonneg (P.hη_pos k).le (hw_nn k))
      rw [integral_add ((integrableOn_laplace_weight_one_sub_exp hp.1 hp2 hz).const_mul _)
        (MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦
          integrableOn_genTerm3_comp P hp hz k),
        MeasureTheory.integral_const_mul, hw1]
      have h1 : (|P.a| * z + P.b) * ((cp p)⁻¹ * p * z ^ (p - 1)) ≤ (c₁ + c₂) * (1 + z ^ p) := by
        rw [show (|P.a| * z + P.b) * ((cp p)⁻¹ * p * z ^ (p - 1)) =
            c₁ * (z * z ^ (p - 1)) + c₂ * z ^ (p - 1) by dsimp [c₁, c₂]; ring, hz_m1]
        linarith [mul_le_mul_of_nonneg_left (by linarith : z ^ p ≤ 1 + z ^ p) hc₁_nn,
          mul_le_mul_of_nonneg_left hzp1_bd hc₂_nn]
      dsimp only [C_b]; linarith
    refine (setLIntegral_mono' measurableSet_Ioi fun lam hlam ↦ hpt lam hlam).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int
      ((ae_restrict_mem measurableSet_Ioi).mono hg_nn)]
    exact ENNReal.ofReal_le_ofReal hg_le
  let RT : ℝ → Ω → ℝ := fun u ω ↦ max 0 (R (min u.toNNReal T) ω)
  have hm_F : Measurable (fun q : ℝ × (ℝ × Ω) ↦
      genLaplaceComb P q.1 (RT q.2.1 q.2.2) * q.1 ^ (-1 - p)) :=
    measurable_genLaplaceComb_mul_rpow P p hm_RT
  refine ⟨hm_F.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hm_F.eNorm.aemeasurable]
  let B : ℝ := C_b * (1 + ((1 + r₀ ^ p) * Real.exp (K_gron * (T : ℝ)) - 1))
  have hm_f : Measurable (fun x : ℝ × Ω ↦ ENNReal.ofReal (C_b * (1 + RT x.1 x.2 ^ p))) :=
    (((hm_RT.pow_const p).const_add 1).const_mul C_b).ennreal_ofReal
  have hprod_bd : ∫⁻ x : ℝ × Ω,
        (∫⁻ lam in Ioi (0 : ℝ), ‖genLaplaceComb P lam (RT x.1 x.2) * lam ^ (-1 - p)‖ₑ)
        ∂((volume.restrict (Ioc 0 (T : ℝ))).prod (Prob r₀)) ≤
      ∫⁻ _ in Ioc (0 : ℝ) (T : ℝ), ENNReal.ofReal B := by
    refine (lintegral_mono fun x : ℝ × Ω ↦ hinner_bd (RT x.1 x.2) (le_max_left 0 _)).trans ?_
    rw [lintegral_prod _ hm_f.aemeasurable]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
    have h_ae : (fun ω ↦ ENNReal.ofReal (C_b * (1 + RT u ω ^ p))) =ᵐ[Prob r₀]
        fun ω ↦ ENNReal.ofReal (C_b * (1 + R u.toNNReal ω ^ p)) :=
      (hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ by
        dsimp only [RT]; rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hu.2),
          max_eq_right (hω u.toNNReal)]
    have hint_u := integrable_rpow_of_lt_one_two P hAg hr₀ hp u.toNNReal
    have hint_f : Integrable (fun ω ↦ C_b * (1 + R u.toNNReal ω ^ p)) (Prob r₀) :=
      ((integrable_const 1).add hint_u.1).const_mul C_b
    rw [lintegral_congr_ae h_ae, ← ofReal_integral_eq_lintegral_ofReal hint_f
      ((hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦
        mul_nonneg hCb_nn (by linarith [Real.rpow_nonneg (hω u.toNNReal) p])),
      MeasureTheory.integral_const_mul, integral_add (integrable_const 1) hint_u.1,
      integral_const, probReal_univ, one_smul]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hCb_nn)
    exact hint_u.2.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by rw [Real.coe_toNNReal u hu.1.le]; exact hu.2) hK_gron.1))
      (by linarith [Real.rpow_nonneg hr₀ p])) 1)
  refine hprod_bd.trans_lt ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma integral_autonomousMomentField_le (P : AgParams) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hAg : IsAgProcess P ℱ Prob R) {r₀ p : ℝ} (hr₀ : 0 ≤ r₀)
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) (u : ℝ≥0) :
    Integrable (fun ω ↦ P.autonomousMomentField p (R u ω ^ p)) (Prob r₀) ∧
      ∫ ω, P.autonomousMomentField p (R u ω ^ p) ∂(Prob r₀) ≤
        P.autonomousMomentField p (∫ ω, R u ω ^ p ∂(Prob r₀)) := by
  have hCBI := isAgProcess_iff.mp hAg
  let _ : IsProbabilityMeasure (Prob r₀) := hCBI.markov.isProbabilityMeasure hr₀
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  let Zp : Ω → ℝ := fun ω ↦ R u ω ^ p
  have hm_Zp : Measurable Zp :=
    (((hCBI.markov.stronglyAdapted u).mono (ℱ.le u)).measurable).pow_const p
  have hZp_nn : ∀ᵐ ω ∂(Prob r₀), 0 ≤ Zp ω :=
    (hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ Real.rpow_nonneg (hω u) p
  have hZp_int : Integrable Zp (Prob r₀) := (integrable_rpow_of_lt_one_two P hAg hr₀ hp u).1
  have hE_nn : 0 ≤ ∫ ω, Zp ω ∂(Prob r₀) := integral_nonneg_of_ae hZp_nn
  have hjensen : ∀ {θ : ℝ}, θ ∈ Ioo 0 1 → Integrable (fun ω ↦ Zp ω ^ θ) (Prob r₀) ∧
        ∫ ω, Zp ω ^ θ ∂(Prob r₀) ≤ (∫ ω, Zp ω ∂(Prob r₀)) ^ θ := fun {θ} hθ ↦ by
    have hθ_int : Integrable (fun ω ↦ Zp ω ^ θ) (Prob r₀) := by
      refine ((integrable_const (1 : ℝ)).add hZp_int).mono'
        (hm_Zp.pow_const θ).aestronglyMeasurable ?_
      filter_upwards [hZp_nn] with ω hω
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hω θ)]
      simpa only [Pi.add_apply, Real.rpow_one] using rpow_le_one_add_rpow hθ.1.le hθ.2.le hω
    exact ⟨hθ_int, (Real.concaveOn_rpow hθ.1.le hθ.2.le).le_map_integral
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hθ.1.le) isClosed_Ici
      (hZp_nn.mono fun _ h ↦ h) hZp_int hθ_int⟩
  let θ₀ : ℝ := (p - 1) / p
  have hθ₀ : θ₀ ∈ Ioo 0 1 := ⟨div_pos (by linarith [hp.1]) hp0, (div_lt_one hp0).mpr (by linarith)⟩
  let s : Finset (Fin P.g) := Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2)
  let θ_k : Fin P.g → ℝ := fun k ↦ (p + 1 - P.α k) / p
  have hθ_k : ∀ k ∈ s, θ_k k ∈ Ioo 0 1 := fun k hk ↦
    ⟨div_pos (by linarith [hp.1, (Finset.mem_filter.mp hk).2]) hp0,
      (div_lt_one hp0).mpr (by linarith [(P.hα_mem k).1])⟩
  let f₁ : Ω → ℝ := fun ω ↦ P.a * p * Zp ω
  let f₂ : Ω → ℝ := fun ω ↦ (P.diffCoeff * (p - 1) + P.b) * p * Zp ω ^ θ₀
  let f₃ : Ω → ℝ := fun ω ↦ ∑ k ∈ s, P.momentCoeff p k * Zp ω ^ θ_k k
  have hf₁ : Integrable f₁ (Prob r₀) := hZp_int.const_mul _
  have hf₂ : Integrable f₂ (Prob r₀) := (hjensen hθ₀).1.const_mul _
  have hf₃ : Integrable f₃ (Prob r₀) :=
    MeasureTheory.integrable_finsetSum _ fun k hk ↦ (hjensen (hθ_k k hk)).1.const_mul _
  have hf₁₂ : Integrable (fun ω ↦ f₁ ω + f₂ ω) (Prob r₀) := hf₁.add hf₂
  have hrew : (fun ω ↦ P.autonomousMomentField p (Zp ω)) =ᵐ[Prob r₀] fun ω ↦
      (f₁ ω + f₂ ω) + f₃ ω :=
    hZp_nn.mono fun ω hω ↦ by dsimp only; rw [P.autonomousMomentField_def, max_eq_right hω]
  refine ⟨(hf₁₂.add hf₃).congr hrew.symm, ?_⟩
  rw [integral_congr_ae hrew, integral_add hf₁₂ hf₃, integral_add hf₁ hf₂,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ fun k hk ↦ (hjensen (hθ_k k hk)).1.const_mul _,
    P.autonomousMomentField_def, max_eq_right hE_nn]
  have h1 : (P.diffCoeff * (p - 1) + P.b) * p * ∫ ω, Zp ω ^ θ₀ ∂(Prob r₀) ≤
      (P.diffCoeff * (p - 1) + P.b) * p * (∫ ω, Zp ω ∂(Prob r₀)) ^ θ₀ :=
    mul_le_mul_of_nonneg_left (hjensen hθ₀).2
      (mul_nonneg (add_nonneg (mul_nonneg P.diffCoeff_nonneg (by linarith [hp.1])) P.hb) hp0.le)
  have h2 : ∑ k ∈ s, ∫ ω, P.momentCoeff p k * Zp ω ^ θ_k k ∂(Prob r₀) ≤
      ∑ k ∈ s, P.momentCoeff p k * (∫ ω, Zp ω ∂(Prob r₀)) ^ θ_k k := by
    refine Finset.sum_le_sum fun k hk ↦ ?_; rw [MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hjensen (hθ_k k hk)).2
      (P.momentCoeff_pos hp.1 (hp.2.trans_le (P.last_le_α k))).le
  dsimp only [s] at h2 ⊢; linarith

private lemma moment_rpow_continuousOn_and_ineq (P : AgParams) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hAg : IsAgProcess P ℱ Prob R) {r₀ p : ℝ} (hr₀ : 0 ≤ r₀)
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) :
    ContinuousOn (fun u : ℝ ↦ ∫ ω, R u.toNNReal ω ^ p ∂(Prob r₀)) (Ici 0) ∧
      ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
        (∫ ω, R t.toNNReal ω ^ p ∂(Prob r₀)) - (∫ ω, R s.toNNReal ω ^ p ∂(Prob r₀)) ≤
          ∫ u in s..t, P.autonomousMomentField p (∫ ω, R u.toNNReal ω ^ p ∂(Prob r₀)) := by
  have hCBI := isAgProcess_iff.mp hAg
  let _ : IsProbabilityMeasure (Prob r₀) := hCBI.markov.isProbabilityMeasure hr₀
  let ℰ_p : ℝ → ℝ := fun u ↦ ∫ ω, R u.toNNReal ω ^ p ∂(Prob r₀)
  have h_prep : ∀ T : ℝ≥0, ∃ g_T : ℝ → ℝ, IntervalIntegrable g_T volume 0 (T : ℝ) ∧
      (∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ (T : ℝ) → ℰ_p t - ℰ_p s = ∫ u in s..t, g_T u) ∧
      (∀ u ∈ Icc (0 : ℝ) (T : ℝ), g_T u ≤ P.autonomousMomentField p (ℰ_p u)) := by
    intro T; have hm_RT := measurable_RT hAg T
    let RT : ℝ → Ω → ℝ := fun u ω ↦ max 0 (R (min u.toNNReal T) ω)
    have hint_0T := integrable_genLaplaceComb_prod_zero P hAg hr₀ hp T hm_RT
    let g_T : ℝ → ℝ := fun u ↦ cp p * ∫ ω, (∫ lam in Ioi (0 : ℝ),
      genLaplaceComb P lam (RT u ω) * lam ^ (-1 - p)) ∂(Prob r₀)
    refine ⟨g_T, (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr
        ((hint_0T.integral_prod_right.integral_prod_left).const_mul (cp p)),
      fun {s t} hs hst htT ↦ cp_diff_eq_prod P hAg hr₀ le_rfl hm_RT hs hst htT
        (Φ := fun z : ℝ ↦ z ^ p)
        (fun u₀ ↦ (integral_rpow_eq_laplace_of_isAgProcess P hAg hr₀ hp u₀).2)
        (fun u₀ ↦ (integral_rpow_eq_laplace_of_isAgProcess P hAg hr₀ hp u₀).1)
        (hint_0T.mono_measure (Measure.prod_mono le_rfl
          (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc hs htT) le_rfl) le_rfl))),
      fun u hu ↦ ?_⟩
    have hae : (fun ω ↦ cp p * ∫ lam in Ioi (0 : ℝ),
          genLaplaceComb P lam (RT u ω) * lam ^ (-1 - p)) =ᵐ[Prob r₀]
        fun ω ↦ P.autonomousMomentField p (R u.toNNReal ω ^ p) :=
      (hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ by
        dsimp only [RT]; rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hu.2),
          max_eq_right (hω u.toNNReal), (cp_integral_genLaplaceComb_eq P hp (hω u.toNNReal)).2]
    dsimp only [g_T]; rw [← MeasureTheory.integral_const_mul, integral_congr_ae hae]
    exact (integral_autonomousMomentField_le P hAg hr₀ hp u.toNNReal).2
  have hcont_on : ContinuousOn ℰ_p (Ici 0) := fun t₀ (ht₀ : 0 ≤ t₀) ↦ by
    let T : ℝ≥0 := (t₀ + 1).toNNReal
    have htT : t₀ < (T : ℝ) := by rw [Real.coe_toNNReal _ (by linarith)]; linarith
    obtain ⟨g_T, hint_g, hdiff, _⟩ := h_prep T
    have hcont_T : ContinuousOn ℰ_p (Icc 0 (T : ℝ)) :=
      ((continuousOn_const (c := ℰ_p 0)).add (uIcc_of_le T.coe_nonneg ▸
        intervalIntegral.continuousOn_primitive_interval' (a := 0) hint_g
          (by rw [uIcc_of_le T.coe_nonneg]; exact left_mem_Icc.mpr T.coe_nonneg))).congr
        fun u hu ↦ by dsimp only [Pi.add_apply]; linarith [hdiff le_rfl hu.1 hu.2]
    exact (hcont_T t₀ ⟨ht₀, htT.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio (T : ℝ), isOpen_Iio, mem_Iio.mpr htT, fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩)
  refine ⟨hcont_on, fun s t hs hst ↦ ?_⟩
  let T : ℝ≥0 := t.toNNReal; have htT : t ≤ (T : ℝ) := by rw [Real.coe_toNNReal t (hs.trans hst)]
  obtain ⟨g_T, hint_g, hdiff, hle⟩ := h_prep T
  rw [hdiff hs hst htT]
  exact intervalIntegral.integral_mono_on hst (hint_g.mono_set (by
    rw [uIcc_of_le hst, uIcc_of_le T.coe_nonneg]; exact Icc_subset_Icc hs htT))
    (((P.continuous_autonomousMomentField hp).comp_continuousOn (hcont_on.mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs)))).intervalIntegrable_of_Icc hst)
    fun u hu ↦ hle u ⟨hs.trans hu.1, hu.2.trans htT⟩

/-- Proposition 3.6: for any canonical $\mathbb{A}_g$ short-rate process,
$p \in (1, \alpha_g)$, and $r_0 \ge 0$, $\mathbb{E}_{r_0}[R(t)^p] \le e^{a p t} I_p(t)$ for every
global solution $I_p$ of `P.momentODEField p` with $I_p(0) = r_0^p$ satisfying
$r_0 > 0 \vee b = 0 \vee \forall t > 0,\, 0 < I_p(t)$. -/
theorem moment_le_exp_mul_of_momentODESolution (P : AgParams) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω}
    {R : ℝ≥0 → Ω → ℝ} (hAg : IsAgProcess P ℱ Prob R) {r₀ p : ℝ} (hr₀ : 0 ≤ r₀)
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) {I_p : ℝ → ℝ}
    (hIp : ODE.IsGlobalODESolutionIci (P.momentODEField p) (r₀ ^ p) I_p)
    (hcond : 0 < r₀ ∨ P.b = 0 ∨ ∀ t > 0, 0 < I_p t) :
    ∀ t ≥ (0 : ℝ), ∫ ω, R t.toNNReal ω ^ p ∂(Prob r₀) ≤ Real.exp (P.a * p * t) * I_p t := by
  have hCBI := isAgProcess_iff.mp hAg
  let _ : IsProbabilityMeasure (Prob r₀) := hCBI.markov.isProbabilityMeasure hr₀
  let ℰ_p : ℝ → ℝ := fun u ↦ ∫ ω, R u.toNNReal ω ^ p ∂(Prob r₀)
  obtain ⟨hcont, hineq⟩ := moment_rpow_continuousOn_and_ineq P hAg hr₀ hp
  have hℰ0 : ℰ_p 0 ≤ r₀ ^ p := by
    have hae : (fun ω ↦ R (0 : ℝ).toNNReal ω ^ p) =ᵐ[Prob r₀] fun _ ↦ r₀ ^ p :=
      (hCBI.markov.ae_init hr₀).mono fun ω hω ↦ by simp only [Real.toNNReal_zero, hω]
    dsimp [ℰ_p]; rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hcond' : 0 < r₀ ∨ (P.b = 0 ∧ ∀ t ≥ 0, ℰ_p t = 0) ∨ ∀ t > 0, 0 < I_p t := by
    rcases hcond with h1 | hb0 | h3
    · exact Or.inl h1
    · rcases hr₀.eq_or_lt with rfl | hr₀_pos
      · refine Or.inr (Or.inl ⟨hb0, fun t _ ↦ ?_⟩)
        have hae0 : R t.toNNReal =ᵐ[Prob 0] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae ((hCBI.markov.ae_nonneg le_rfl).mono
            fun _ hω ↦ hω t.toNNReal) (integrable_rate_of_isAgProcess P hAg le_rfl _)).mp
            (by rw [integral_rate_eq_meanRate P hAg le_rfl t.toNNReal, P.meanRate_def, hb0]; ring)
        have haep : (fun ω ↦ R t.toNNReal ω ^ p) =ᵐ[Prob 0] fun _ ↦ 0 :=
          hae0.mono fun ω hω ↦ by simp [hω, Real.zero_rpow (zero_lt_one.trans hp.1).ne']
        dsimp [ℰ_p]; rw [integral_congr_ae haep, integral_zero]
      · exact Or.inl hr₀_pos
    · exact Or.inr (Or.inr h3)
  exact P.moment_le_exp_mul_of_integral_ineq hr₀ hp hIp hcont hℰ0 hineq hcond'

/-- Proposition 3.6 (maximal positive solution form): unconditionally for
$r_0 \ge 0$ and $p \in (1, \alpha_g)$, there exists a global solution $I_p$ of `P.momentODEField p`
with $I_p(0) = r_0^p$, strictly positive on $(0, \infty)$, satisfying
$\mathbb{E}_{r_0}[R(t)^p] \le e^{a p t} I_p(t)$ for all $t \ge 0$. -/
theorem moment_le_exp_mul_momentODESolution (P : AgParams) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω}
    {R : ℝ≥0 → Ω → ℝ} (hAg : IsAgProcess P ℱ Prob R) {r₀ p : ℝ} (hr₀ : 0 ≤ r₀)
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) :
    ∃ I_p : ℝ → ℝ,
      ODE.IsGlobalODESolutionIci (P.momentODEField p) (r₀ ^ p) I_p ∧
      (∀ t > 0, 0 < I_p t) ∧ (0 < r₀ → ∀ t ≥ 0, 0 < I_p t) ∧
      ∀ t ≥ (0 : ℝ), ∫ ω, R t.toNNReal ω ^ p ∂(Prob r₀) ≤ Real.exp (P.a * p * t) * I_p t := by
  obtain ⟨I_p, hIp_sol, hIp_pos, hIp_r0, _⟩ := P.exists_pos_momentODESolution hr₀ hp
  exact ⟨I_p, hIp_sol, hIp_pos, hIp_r0,
    moment_le_exp_mul_of_momentODESolution P hAg hr₀ hp hIp_sol (Or.inr (Or.inr hIp_pos))⟩

/-- Remark 3.7 ($a \ge 0$): for $a \ge 0$, $p \in (1, \alpha_g)$, and
$r_0 \ge 0$, $\mathbb{E}_{r_0}[R(t)^p] \le e^{a p t}\,\mathrm{momentMajorant}(r_0, p, t)$ for all
$t \ge 0$ (uniformly $O(e^{a p t})$ when $a > 0$ and $O(t^{p / (\alpha_g - 1)})$ when $a = 0$). -/
theorem moments_r_le_exp_mul_momentMajorant (P : AgParams) (ha : 0 ≤ P.a) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω}
    {R : ℝ≥0 → Ω → ℝ} (hAg : IsAgProcess P ℱ Prob R) {r₀ p : ℝ} (hr₀ : 0 ≤ r₀)
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) :
    ∀ t ≥ (0 : ℝ),
      ∫ ω, R t.toNNReal ω ^ p ∂(Prob r₀) ≤ Real.exp (P.a * p * t) * P.momentMajorant r₀ p t := by
  obtain ⟨I_p, hIp_sol, _, _, hbd⟩ := moment_le_exp_mul_momentODESolution P hAg hr₀ hp
  exact fun t ht ↦ (hbd t ht).trans (mul_le_mul_of_nonneg_left
    (P.momentODESolution_le_momentMajorant ha hr₀ hp hIp_sol t ht) (Real.exp_nonneg _))

/-- Remark 3.7 ($a > 0$ exponential growth bound): for $a > 0$,
$p \in (1, \alpha_g)$, and $r_0 \ge 0$, there exists a constant $C > 0$ independent of $t$ such
that $\mathbb{E}_{r_0}[R(t)^p] \le C e^{a p t}$ for all $t \ge 0$. -/
theorem exists_const_moments_r_le_exp_of_pos (P : AgParams) (ha : 0 < P.a) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω}
    {R : ℝ≥0 → Ω → ℝ} (hAg : IsAgProcess P ℱ Prob R) {r₀ p : ℝ} (hr₀ : 0 ≤ r₀)
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) :
    ∃ C > 0, ∀ t ≥ (0 : ℝ),
      ∫ ω, R t.toNNReal ω ^ p ∂(Prob r₀) ≤ C * Real.exp (P.a * p * t) := by
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  have hαg : 1 < P.α P.lastIdx := (P.hα_mem P.lastIdx).1
  let θ_gap : ℝ := (P.α P.lastIdx - 1) / p
  have hθ_gap_pos : 0 < θ_gap := div_pos (by linarith) hp0
  let M : ℝ := (P.diffCoeff * (p - 1) + P.b) * p +
    ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2), P.momentCoeff p k
  have hM_nn : 0 ≤ M := add_nonneg
    (mul_nonneg (add_nonneg (mul_nonneg P.diffCoeff_nonneg (by linarith [hp.1])) P.hb) hp0.le)
    (Finset.sum_nonneg fun k _ ↦ (P.momentCoeff_pos hp.1 (hp.2.trans_le (P.last_le_α k))).le)
  let β : ℝ := P.a * (1 - P.α P.lastIdx)
  have hβ_neg : β < 0 := mul_neg_of_pos_of_neg ha (by linarith)
  have hbase_pos : 0 < (max (r₀ ^ p) 1) ^ θ_gap - θ_gap * (M / β) := by
    have h1 : 1 ≤ (max (r₀ ^ p) 1) ^ θ_gap := Real.one_le_rpow (le_max_right _ _) hθ_gap_pos.le
    have h2 : θ_gap * (M / β) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hθ_gap_pos.le (div_nonpos_of_nonneg_of_nonpos hM_nn hβ_neg.le)
    linarith
  refine ⟨((max (r₀ ^ p) 1) ^ θ_gap - θ_gap * (M / β)) ^ (θ_gap⁻¹),
    Real.rpow_pos_of_pos hbase_pos _, fun t ht ↦ ?_⟩
  have h1 := moments_r_le_exp_mul_momentMajorant P ha.le hAg hr₀ hp t ht
  have h2 := P.momentMajorant_le_const_of_pos (r₀ := r₀) ha hp t ht
  exact h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _))

/-- Remark 3.7 ($a < 0$): for $a < 0$, $p \in (1, \alpha_g)$, and
$r_0 \ge 0$, $\limsup_{t \to +\infty} \mathbb{E}_{r_0}[R(t)^p] \le e_p$, where $e_p > 0$ is the
unique positive root of `P.autonomousMomentField p`. -/
theorem limsup_moments_r_le_autonomousRoot (P : AgParams) (ha : P.a < 0) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω}
    {R : ℝ≥0 → Ω → ℝ} (hAg : IsAgProcess P ℱ Prob R) {r₀ p : ℝ} (hr₀ : 0 ≤ r₀)
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) :
    ∃ ep : ℝ, 0 < ep ∧ P.autonomousMomentField p ep = 0 ∧
      limsup (fun t : ℝ ↦ ∫ ω, R t.toNNReal ω ^ p ∂(Prob r₀)) atTop ≤ ep := by
  have hCBI := isAgProcess_iff.mp hAg
  let _ : IsProbabilityMeasure (Prob r₀) := hCBI.markov.isProbabilityMeasure hr₀
  obtain ⟨I_p, hIp_sol, hIp_pos, _, hbd⟩ := moment_le_exp_mul_momentODESolution P hAg hr₀ hp
  obtain ⟨ep, hep_pos, hep_root, hlim⟩ :=
    P.tendsto_autonomousMomentSolution_atTop ha hr₀ hp hIp_sol hIp_pos
  refine ⟨ep, hep_pos, hep_root, ?_⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ (limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le atTop fun t : ℝ ↦ integral_nonneg_of_ae
      ((hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ Real.rpow_nonneg (hω t.toNNReal) p))
    (a := ep + ε / 2) ?_).trans_lt (by linarith)
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    hlim.eventually (Iic_mem_nhds (lt_add_of_pos_right ep (half_pos hε)))] with t ht hgt
  exact (hbd t ht).trans hgt

/-! ### 2. Fat Tails (Proposition 3.8 & Remark 3.9) -/

/-- Proposition 3.8 & Remark 3.9: if $\alpha_g < 2$,
$r_0 \ge 0$ with $r_0 > 0 \vee b > 0$, and $t > 0$, then $\mathbb{E}_{r_0}[R(t)^p] = +\infty$ for
every $p \ge \alpha_g$ (including $p = \alpha_g$), proved unconditionally under standard axioms. -/
theorem not_integrable_rpow_of_ge (P : AgParams) (hα_lt : P.α P.lastIdx < 2) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω}
    {R : ℝ≥0 → Ω → ℝ} (hAg : IsAgProcess P ℱ Prob R) {r₀ p : ℝ} (hr₀ : 0 ≤ r₀)
    (hpos : 0 < r₀ ∨ 0 < P.b) {t : ℝ≥0} (ht : 0 < t) (hp : P.α P.lastIdx ≤ p) :
    ¬ Integrable (fun ω ↦ R t ω ^ p) (Prob r₀) := by
  have hCBI := isAgProcess_iff.mp hAg
  let _ : IsProbabilityMeasure (Prob r₀) := hCBI.markov.isProbabilityMeasure hr₀
  have hm_t : Measurable (R t) := ((hCBI.markov.stronglyAdapted t).mono (ℱ.le t)).measurable
  let p₀ : ℝ := P.α P.lastIdx
  have hp₀ : p₀ ∈ Ioo 1 2 := ⟨(P.hα_mem P.lastIdx).1, hα_lt⟩
  have hstep1 : ¬ Integrable (fun ω ↦ R t ω ^ p₀) (Prob r₀) := by
    intro hInt_p₀
    have hlap_int := (integral_rpow_eq_laplace_of_integrable hp₀ hm_t
      ((hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ hω t)
      (integrable_rate_of_isAgProcess P hAg hr₀ t) hInt_p₀).1
    rw [integral_rate_eq_meanRate P hAg hr₀ t] at hlap_int
    obtain ⟨u₀, hu₀_pos, C, hC_pos, hpsi_bd⟩ := riccati_exp_sub_psi_ge P (t : ℝ)
    let c₀ : ℝ := P.b * (C * ((t : ℝ) ^ 2 / 2)) + r₀ * (C * (t : ℝ))
    have hc₀_pos : 0 < c₀ := by
      have ht_pos : 0 < (t : ℝ) := ht
      rcases hpos with hr | hb
      · exact add_pos_of_nonneg_of_pos (mul_nonneg P.hb (by positivity)) (by positivity)
      · exact add_pos_of_pos_of_nonneg (mul_pos hb (by positivity)) (by positivity)
    have hlow : ∀ lam ∈ Ioc (0 : ℝ) u₀,
        c₀ * lam⁻¹ ≤ ((∫ ω, Real.exp (-lam * R t ω) ∂(Prob r₀)) - 1 +
          lam * P.meanRate r₀ (t : ℝ)) * lam ^ (-1 - p₀) := fun lam hlam ↦ by
      obtain ⟨ψ, _, hψ_ode, hψ_pos, _⟩ :=
        ProbabilityTheory.exists_unique_riccati_psi_pos P.toCBIParams hlam.1
      let L_lam : ℝ := (∫ s in (0 : ℝ)..(t : ℝ), P.toCBIParams.immigrationMechanism (ψ s)) +
        ψ (t : ℝ) * r₀
      have hlap_eq : ∫ ω, Real.exp (-lam * R t ω) ∂(Prob r₀) = Real.exp (-L_lam) := by
        simpa only [zero_mul, neg_zero, zero_sub, zero_add, neg_mul, L_lam, neg_add, sub_eq_add_neg]
          using hCBI.laplacePricing le_rfl hlam.1.le ψ (by simpa only [zero_add] using hψ_ode)
            (fun _ hs ↦ (hψ_pos hs).le) hr₀ t
      have hdiff_ge : lam * P.meanRate r₀ (t : ℝ) - L_lam ≤
          (∫ ω, Real.exp (-lam * R t ω) ∂(Prob r₀)) - 1 + lam * P.meanRate r₀ (t : ℝ) := by
        rw [hlap_eq]; linarith [Real.add_one_le_exp (-L_lam)]
      have hexp_eq : lam * P.meanRate r₀ (t : ℝ) - L_lam =
          P.b * (∫ s in (0 : ℝ)..(t : ℝ), (lam * Real.exp (P.a * s) - ψ s)) +
            r₀ * (lam * Real.exp (P.a * (t : ℝ)) - ψ (t : ℝ)) := by
        have himm : ∫ s in (0 : ℝ)..(t : ℝ), P.toCBIParams.immigrationMechanism (ψ s) =
            P.b * ∫ s in (0 : ℝ)..(t : ℝ), ψ s := by
          simp_rw [P.immigrationMechanism_toCBIParams, P.immigrationMech_def,
            intervalIntegral.integral_const_mul]
        dsimp [L_lam]
        rw [P.meanRate_def, himm, intervalIntegral.integral_sub
          ((Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ)).const_mul lam)
          ((hψ_ode.continuousOn_Icc (t : ℝ)).intervalIntegrable_of_Icc t.coe_nonneg),
          intervalIntegral.integral_const_mul]
        ring
      have hint_ge : C * ((t : ℝ) ^ 2 / 2) * lam ^ p₀ ≤
          ∫ s in (0 : ℝ)..(t : ℝ), (lam * Real.exp (P.a * s) - ψ s) := by
        rw [show C * ((t : ℝ) ^ 2 / 2) * lam ^ p₀ =
            ∫ s in (0 : ℝ)..(t : ℝ), (C * lam ^ p₀) * s by
          rw [intervalIntegral.integral_const_mul]; simp; ring]
        exact intervalIntegral.integral_mono_on t.coe_nonneg
          (Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ))
          ((Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ)).sub
            ((hψ_ode.continuousOn_Icc (t : ℝ)).intervalIntegrable_of_Icc t.coe_nonneg))
          fun s hs ↦ by
            rw [mul_right_comm]; exact hpsi_bd lam hlam ψ hψ_ode (fun _ hr ↦ hψ_pos hr) s hs
      have hpt_ge : C * (t : ℝ) * lam ^ p₀ ≤ lam * Real.exp (P.a * (t : ℝ)) - ψ (t : ℝ) :=
        hpsi_bd lam hlam ψ hψ_ode (fun _ hr ↦ hψ_pos hr) (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
      have hcomb : c₀ * lam ^ p₀ ≤ lam * P.meanRate r₀ (t : ℝ) - L_lam := by
        rw [hexp_eq]; dsimp only [c₀]
        linarith [mul_le_mul_of_nonneg_left hint_ge P.hb, mul_le_mul_of_nonneg_left hpt_ge hr₀]
      calc c₀ * lam⁻¹ = (c₀ * lam ^ p₀) * lam ^ (-1 - p₀) := by
            rw [mul_assoc, ← Real.rpow_add hlam.1, show p₀ + (-1 - p₀) = -1 by ring,
              Real.rpow_neg_one]
        _ ≤ (lam * P.meanRate r₀ (t : ℝ) - L_lam) * lam ^ (-1 - p₀) :=
            mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg hlam.1.le _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hdiff_ge (Real.rpow_nonneg hlam.1.le _)
    have h_inv_int : IntegrableOn (fun lam : ℝ ↦ lam ^ (-1 : ℝ)) (Ioo 0 u₀) volume := by
      have hsub : IntegrableOn (fun lam : ℝ ↦ c₀ * lam⁻¹) (Ioc 0 u₀) volume :=
        (hlap_int.mono_set Ioc_subset_Ioi_self).mono'
          (measurable_inv.const_mul c₀).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioc).mono fun lam hlam ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg hc₀_pos.le (inv_nonneg.mpr hlam.1.le))]
            exact hlow lam hlam)
      have hIoo : IntegrableOn (fun lam : ℝ ↦ c₀⁻¹ * (c₀ * lam⁻¹)) (Ioo 0 u₀) volume :=
        (hsub.mono_set Ioo_subset_Ioc_self).const_mul c₀⁻¹
      exact hIoo.congr_fun
        (fun lam _ ↦ by rw [Real.rpow_neg_one]; field_simp [hc₀_pos.ne']) measurableSet_Ioo
    exact lt_irrefl (-1 : ℝ) ((intervalIntegral.integrableOn_Ioo_rpow_iff hu₀_pos).mp h_inv_int)
  intro hInt_p
  refine hstep1 (((integrable_const (1 : ℝ)).add hInt_p).mono'
    (hm_t.pow_const p₀).aestronglyMeasurable ?_)
  filter_upwards [hCBI.markov.ae_nonneg hr₀] with ω hω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hω t) p₀)]
  exact rpow_le_one_add_rpow (zero_lt_one.trans hp₀.1).le hp (hω t)

/-- Proposition 3.8: if $\alpha_g < 2$, $r_0 \ge 0$ with $r_0 > 0 \vee b > 0$,
and $t > 0$, then $\mathbb{E}_{r_0}[R(t)^p] = +\infty$ for every $p > \alpha_g$. -/
theorem not_integrable_rpow_of_gt (P : AgParams) (hα_lt : P.α P.lastIdx < 2) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω}
    {R : ℝ≥0 → Ω → ℝ} (hAg : IsAgProcess P ℱ Prob R) {r₀ p : ℝ} (hr₀ : 0 ≤ r₀)
    (hpos : 0 < r₀ ∨ 0 < P.b) {t : ℝ≥0} (ht : 0 < t) (hp : P.α P.lastIdx < p) :
    ¬ Integrable (fun ω ↦ R t ω ^ p) (Prob r₀) :=
  not_integrable_rpow_of_ge P hα_lt hAg hr₀ hpos ht hp.le

/-! ### 3. Stationary Limit Laws and Tail Asymptotics (Proposition 3.10) -/

private lemma sum_eta_mul_rpow_eq (P : AgParams) {lam : ℝ} (hlam : 0 < lam) :
    ∑ k : Fin P.g, P.η k * lam ^ P.α k = lam * ∑ k : Fin P.g, P.η k * lam ^ (P.α k - 1) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_left_comm, ← Real.rpow_one_add' hlam.le
    (by linarith [(P.hα_mem k).1] : 1 + (P.α k - 1) ≠ 0),
    show 1 + (P.α k - 1) = P.α k by ring]

private lemma tendsto_rpow_pos_nhdsWithin_zero {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun lam : ℝ ↦ lam ^ γ) (𝓝[>] 0) (𝓝 0) := by
  have hc := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
    (Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto
  rwa [Real.zero_rpow hγ.ne'] at hc

private lemma tendsto_sum_eta_rpow_sub_one (P : AgParams) :
    Tendsto (fun lam : ℝ ↦ ∑ k : Fin P.g, P.η k * lam ^ (P.α k - 1)) (𝓝[>] 0) (𝓝 0) := by
  rw [show (0 : ℝ) = ∑ _ : Fin P.g, 0 by simp]
  refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
  simpa using (tendsto_rpow_pos_nhdsWithin_zero (by linarith [(P.hα_mem k).1])).const_mul (P.η k)

private lemma branchingMech_lt_zero_iff (P : AgParams) :
    (∀ ⦃lam : ℝ⦄, 0 < lam → P.branchingMech lam < 0) ↔ P.a ≤ 0 := by
  constructor
  · intro h
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_sum_eta_rpow_sub_one P)
      (eventually_mem_nhdsWithin.mono fun lam (hlam : 0 < lam) ↦ ?_)
    have h1 := h hlam
    rw [P.branchingMech_def, sub_neg, sum_eta_mul_rpow_eq P hlam] at h1
    nlinarith [hlam]
  · intro ha lam hlam
    rw [P.branchingMech_def]
    have hsum_pos : 0 < ∑ k : Fin P.g, P.η k * lam ^ P.α k :=
      Finset.sum_pos (fun k _ ↦ mul_pos (P.hη_pos k) (Real.rpow_pos_of_pos hlam _))
        ⟨P.firstIdx, Finset.mem_univ _⟩
    linarith [mul_nonpos_of_nonpos_of_nonneg ha hlam.le]

private lemma imm_div_branch_eq (P : AgParams) {lam : ℝ} (hlam : 0 < lam) :
    P.toCBIParams.immigrationMechanism lam / P.toCBIParams.branchingMechanism lam =
      -(P.b / (-P.a + ∑ k : Fin P.g, P.η k * lam ^ (P.α k - 1))) := by
  rw [P.immigrationMechanism_toCBIParams, P.immigrationMech_def,
    P.branchingMechanism_toCBIParams hlam.le, P.branchingMech_def, sum_eta_mul_rpow_eq P hlam,
    show P.a * lam - lam * ∑ k : Fin P.g, P.η k * lam ^ (P.α k - 1) =
      -(lam * (-P.a + ∑ k : Fin P.g, P.η k * lam ^ (P.α k - 1))) by ring]
  field_simp [hlam.ne']

private lemma tendsto_marginalProbMeasure_dirac_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : ProbabilityTheory.IsNonnegCadlagMarkovFamily ℱ Prob R) {x : ℝ} (hx : 0 ≤ x)
    (hlap : Tendsto (fun t : ℝ≥0 ↦ ∫ ω, Real.exp (-R t ω) ∂(Prob x)) atTop (𝓝 1)) :
    Tendsto (ProbabilityTheory.marginalProbMeasure hM hx) atTop
      (𝓝 (Measure.dirac (0 : ℝ)).toProbabilityMeasure) := by
  let _ : IsProbabilityMeasure (Prob x) := hM.isProbabilityMeasure hx
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro g
  change Tendsto (fun t : ℝ≥0 ↦ ∫ y, g y ∂((Prob x).map (R t))) atTop
    (𝓝 (∫ y, g y ∂((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ)))
  rw [Measure.coe_toProbabilityMeasure, integral_dirac, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := 0))
    (ε / 2) (half_pos hε)
  let d : ℝ := 1 - Real.exp (-δ)
  have hd_pos : 0 < d := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ_pos))
  let M : ℝ := max (2 * ‖g‖) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdm_pos : 0 < d * (ε / (3 * M)) := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlap.eventually (Ioi_mem_nhds
    (show 1 - d * (ε / (3 * M)) < 1 by linarith)))
  refine ⟨T, fun t ht ↦ ?_⟩
  have hm_t : Measurable (R t) := ((hM.stronglyAdapted t).mono (ℱ.le t)).measurable
  have h_ae : ∀ᵐ ω ∂(Prob x), |g (R t ω) - g 0| ≤ ε / 2 + (M / d) * (1 - Real.exp (-R t ω)) :=
    (hM.ae_nonneg hx).mono fun ω hω ↦ by
      by_cases hlt : R t ω < δ
      · have hg_lt := hδ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (hω t)]; exact hlt)
        rw [Real.dist_eq] at hg_lt
        have hnn : 0 ≤ (M / d) * (1 - Real.exp (-R t ω)) := mul_nonneg
          (div_nonneg hM_pos.le hd_pos.le)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hω t))))
        linarith
      · have hexp_le : d ≤ 1 - Real.exp (-R t ω) := by
          dsimp [d]; linarith [Real.exp_le_exp.mpr (neg_le_neg (not_lt.mp hlt))]
        have hbd_g : |g (R t ω) - g 0| ≤ M := (abs_sub _ _).trans (by
          have h1 := g.norm_coe_le_norm (R t ω); have h2 := g.norm_coe_le_norm 0
          rw [Real.norm_eq_abs] at h1 h2; linarith [le_max_left (2 * ‖g‖) 1])
        calc |g (R t ω) - g 0| ≤ M := hbd_g
          _ = (M / d) * d := by field_simp [hd_pos.ne']
          _ ≤ (M / d) * (1 - Real.exp (-R t ω)) :=
              mul_le_mul_of_nonneg_left hexp_le (div_nonneg hM_pos.le hd_pos.le)
          _ ≤ _ := by linarith
  have hint_g : Integrable (fun ω ↦ g (R t ω)) (Prob x) := Integrable.of_bound
    (g.continuous.measurable.comp hm_t).aestronglyMeasurable ‖g‖
    (ae_of_all _ fun _ ↦ g.norm_coe_le_norm _)
  have hint_exp : Integrable (fun ω ↦ Real.exp (-R t ω)) (Prob x) := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul hm_t
      ((hM.ae_nonneg hx).mono fun ω hω ↦ hω t) zero_le_one
  have hint_1m : Integrable (fun ω ↦ 1 - Real.exp (-R t ω)) (Prob x) :=
    (integrable_const 1).sub hint_exp
  have hint_sub : |∫ ω, g (R t ω) ∂(Prob x) - g 0| ≤ ∫ ω, |g (R t ω) - g 0| ∂(Prob x) := by
    rw [show ∫ ω, g (R t ω) ∂(Prob x) - g 0 = ∫ ω, (g (R t ω) - g 0) ∂(Prob x) by
      rw [integral_sub hint_g (integrable_const _), integral_const, probReal_univ, one_smul],
      ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_eq_abs _))
  have hint_ub : ∫ ω, (ε / 2 + (M / d) * (1 - Real.exp (-R t ω))) ∂(Prob x) =
      ε / 2 + (M / d) * (1 - ∫ ω, Real.exp (-R t ω) ∂(Prob x)) := by
    rw [integral_add (integrable_const _) (hint_1m.const_mul _), integral_const, probReal_univ,
      one_smul, MeasureTheory.integral_const_mul, integral_sub (integrable_const 1) hint_exp,
      integral_const, probReal_univ, one_smul]
  have hmul : (M / d) * (1 - ∫ ω, Real.exp (-R t ω) ∂(Prob x)) < ε / 3 := by
    calc (M / d) * (1 - ∫ ω, Real.exp (-R t ω) ∂(Prob x))
        < (M / d) * (d * (ε / (3 * M))) :=
            mul_lt_mul_of_pos_left (by linarith [hT t ht]) (div_pos hM_pos hd_pos)
      _ = ε / 3 := by field_simp [hd_pos.ne', hM_pos.ne']
  rw [Real.dist_eq, integral_map hm_t.aemeasurable g.continuous.aestronglyMeasurable]
  linarith [hint_sub.trans ((integral_mono_ae (hint_g.sub (integrable_const _)).abs
    ((integrable_const _).add (hint_1m.const_mul _)) h_ae).trans_eq hint_ub)]

/-- Proposition 3.10 (existence iff): a canonical $\mathbb{A}_g$ short-rate
process converges in distribution as $t \to +\infty$ to a stationary probability law $\nu_\infty$ on
$[0, \infty)$ for all initial states $x \ge 0$ if and only if
(i) $b = 0 \wedge a \le 0$, or (ii) $b > 0 \wedge a < 0$, or
(iii) $b > 0 \wedge a = 0 \wedge \alpha_g < 2$. -/
theorem stationary_limit_iff (P : AgParams) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hAg : IsAgProcess P ℱ Prob R) :
    (∃ ν_inf : ProbabilityMeasure ℝ, (ν_inf : Measure ℝ) (Iio 0) = 0 ∧
      ∀ (x : ℝ) (hx : 0 ≤ x),
        Tendsto (ProbabilityTheory.marginalProbMeasure (isAgProcess_iff.mp hAg).markov hx)
          atTop (𝓝 ν_inf)) ↔
    ((P.b = 0 ∧ P.a ≤ 0) ∨ (0 < P.b ∧ P.a < 0) ∨
      (0 < P.b ∧ P.a = 0 ∧ P.α P.lastIdx < 2)) := by
  have hCBI := isAgProcess_iff.mp hAg
  by_cases hb0 : P.b = 0
  · have hlap0 : ∀ {u : ℝ} (_hu : 0 ≤ u) {ψ : ℝ → ℝ},
        ODE.IsGlobalODESolutionIci (fun _ y ↦ P.toCBIParams.branchingMechanism y) u ψ →
        (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ ψ t) →
        ∀ {x : ℝ}, 0 ≤ x → ∀ t : ℝ≥0,
          ∫ ω, Real.exp (-u * R t ω) ∂(Prob x) = Real.exp (-ψ (t : ℝ) * x) :=
      fun {u} hu {ψ} hψ hψ_nn {x} hx t ↦ by
        have hl := hCBI.laplacePricing le_rfl hu ψ (by simpa only [zero_add] using hψ) hψ_nn hx t
        have hint0 : ∫ s in (0 : ℝ)..(t : ℝ), P.toCBIParams.immigrationMechanism (ψ s) = 0 := by
          simp only [P.immigrationMechanism_toCBIParams, P.immigrationMech_def, hb0, zero_mul,
            intervalIntegral.integral_zero]
        simpa only [zero_mul, neg_zero, zero_sub, hint0, zero_add, neg_mul] using hl
    constructor
    · rintro ⟨ν_inf, _, hν_tend⟩
      refine Or.inl ⟨hb0, ?_⟩
      by_contra ha_gt; push Not at ha_gt
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
        ((tendsto_sum_eta_rpow_sub_one P) (Iio_mem_nhds (half_pos ha_gt)))
      let u₀ : ℝ := δ / 2; have hu₀_pos : 0 < u₀ := half_pos hδ_pos
      have hR_pos_Ioc : ∀ lam ∈ Ioc (0 : ℝ) u₀, 0 < P.branchingMech lam := fun lam hlam ↦ by
        have hsum_lt : ∑ k : Fin P.g, P.η k * lam ^ (P.α k - 1) < P.a / 2 :=
          hδ ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hlam.1]
                 exact hlam.2.trans_lt (half_lt_self hδ_pos), hlam.1⟩
        rw [P.branchingMech_def, sum_eta_mul_rpow_eq P hlam.1]; nlinarith [hlam.1]
      obtain ⟨ψ, _, hψ_ode, hψ_pos, _⟩ :=
        ProbabilityTheory.exists_unique_riccati_psi_pos P.toCBIParams hu₀_pos
      have hψ_ge : ∀ t ≥ (0 : ℝ), u₀ ≤ ψ t := fun t ht ↦ by
        by_contra hlt; push Not at hlt
        let S : Set ℝ := {s ∈ Icc 0 t | u₀ ≤ ψ s}
        have hS_closed : IsClosed S := by
          rw [show S = Icc 0 t ∩ ψ ⁻¹' Ici u₀ by ext s; simp [S]]
          exact (hψ_ode.continuousOn_Icc t).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        let s₀ : ℝ := sSup S
        have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht⟩, hψ_ode.apply_zero.ge⟩
          ⟨t, fun _ h ↦ h.1.2⟩
        have hs₀_lt : s₀ < t :=
          lt_of_le_of_ne hs₀_mem.1.2 fun hEq ↦ not_le_of_gt hlt (hEq ▸ hs₀_mem.2)
        have hmono : MonotoneOn ψ (Icc s₀ t) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ t)
            ((hψ_ode.continuousOn_Icc t).mono (Icc_subset_Icc_left hs₀_mem.1.1))
            (fun r hr ↦ by
              have hr' : r ∈ Ioo s₀ t := by rwa [interior_Icc] at hr
              exact (hψ_ode.hasDerivAt (hs₀_mem.1.1.trans_lt hr'.1)).differentiableAt
                |>.differentiableWithinAt) fun r hr ↦ ?_
          rw [interior_Icc] at hr
          have hr_not : r ∉ S := fun hmem ↦ hr.1.not_ge (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ hmem)
          have hlt_u₀ : ψ r < u₀ := lt_of_not_ge fun hge ↦
            hr_not ⟨⟨hs₀_mem.1.1.trans hr.1.le, hr.2.le⟩, hge⟩
          rw [(hψ_ode.hasDerivAt (hs₀_mem.1.1.trans_lt hr.1)).deriv,
            P.branchingMechanism_toCBIParams (hψ_pos (hs₀_mem.1.1.trans_lt hr.1).le).le]
          exact (hR_pos_Ioc (ψ r) ⟨hψ_pos (hs₀_mem.1.1.trans_lt hr.1).le, hlt_u₀.le⟩).le
        linarith [hs₀_mem.2, hmono ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le]
      let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
        ⟨fun y : ℝ ↦ Real.exp (-u₀ * max y 0), by fun_prop⟩ 1 fun x y ↦ by
          have hb : ∀ z : ℝ, Real.exp (-u₀ * max z 0) ∈ Icc (0 : ℝ) 1 := fun z ↦
            ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [le_max_right z 0])⟩
          simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
          exact ⟨by linarith [(hb x).1, (hb y).2], by linarith [(hb x).2, (hb y).1]⟩
      have hg_eq : ∀ {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0),
          ∫ y, g y ∂((Prob x).map (R t)) = ∫ ω, Real.exp (-u₀ * R t ω) ∂(Prob x) :=
        fun {x} hx t ↦ by
          have hm_t : Measurable (R t) := ((hCBI.markov.stronglyAdapted t).mono (ℱ.le t)).measurable
          rw [integral_map hm_t.aemeasurable g.continuous.aestronglyMeasurable]
          exact integral_congr_ae ((hCBI.markov.ae_nonneg hx).mono fun ω hω ↦ by
            simp [g, max_eq_left (hω t)])
      have hval1 : ∫ y, g y ∂(ν_inf : Measure ℝ) = 1 := tendsto_nhds_unique
        ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hν_tend 0 le_rfl)) g)
        (tendsto_const_nhds.congr fun t ↦ by
          rw [ProbabilityTheory.coe_marginalProbMeasure, hg_eq le_rfl t,
            hlap0 hu₀_pos.le hψ_ode (fun _ hs ↦ (hψ_pos hs).le) le_rfl t]; simp)
      have hval_le : ∫ y, g y ∂(ν_inf : Measure ℝ) ≤ Real.exp (-u₀) := le_of_tendsto
        ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hν_tend 1 zero_le_one)) g)
        (Eventually.of_forall fun t ↦ by
          rw [ProbabilityTheory.coe_marginalProbMeasure, hg_eq zero_le_one t,
            hlap0 hu₀_pos.le hψ_ode (fun _ hs ↦ (hψ_pos hs).le) zero_le_one t, mul_one]
          exact Real.exp_le_exp.mpr (neg_le_neg (hψ_ge (t : ℝ) t.coe_nonneg)))
      linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu₀_pos)]
    · rintro (⟨_, ha⟩ | ⟨_, _⟩ | ⟨_, _⟩)
      · refine ⟨(Measure.dirac (0 : ℝ)).toProbabilityMeasure, ?_, fun x hx ↦ ?_⟩
        · rw [Measure.coe_toProbabilityMeasure, Measure.dirac_apply' _ measurableSet_Iio,
            indicator_of_notMem (by simp)]
        obtain ⟨ψ, _, hψ_ode, hψ_pos, _⟩ :=
          ProbabilityTheory.exists_unique_riccati_psi_pos P.toCBIParams one_pos
        have hsub : ∀ ⦃lam : ℝ⦄, 0 < lam → P.toCBIParams.branchingMechanism lam < 0 :=
          fun lam hlam ↦ (P.branchingMechanism_toCBIParams hlam.le).symm ▸
            (branchingMech_lt_zero_iff P).mpr ha hlam
        obtain ⟨_, _, htend0⟩ := ProbabilityTheory.riccati_pos_strictAnti_tendsto_zero
          P.toCBIParams hsub one_pos hψ_ode (fun _ ht ↦ (hψ_pos ht).le)
        refine tendsto_marginalProbMeasure_dirac_zero hCBI.markov hx ?_
        have heq_t (t : ℝ≥0) :
            ∫ ω, Real.exp (-R t ω) ∂(Prob x) = Real.exp (-ψ (t : ℝ) * x) := by
          simpa only [neg_one_mul] using
            hlap0 (u := 1) zero_le_one hψ_ode (fun _ hs ↦ (hψ_pos hs).le) hx t
        simp_rw [heq_t]
        have hψ_nn_lim : Tendsto (fun t : ℝ≥0 ↦ ψ (t : ℝ)) atTop (𝓝 0) :=
          htend0.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
        simpa [Function.comp_def, neg_mul] using
          Real.continuous_exp.continuousAt.tendsto.comp (hψ_nn_lim.neg.mul_const x)
      · linarith
      · linarith
  · have hb_pos : 0 < P.b := lt_of_le_of_ne P.hb (Ne.symm hb0)
    have hF_pos : 0 < P.toCBIParams.immigrationMechanism 1 := by
      simp [P.immigrationMech_def, hb_pos]
    rw [ProbabilityTheory.keller_ressel_mijatovic_stationary_iff hCBI one_pos hF_pos]
    have hsub_iff : (∀ ⦃lam : ℝ⦄, 0 < lam → P.toCBIParams.branchingMechanism lam < 0) ↔
        P.a ≤ 0 := by
      rw [← branchingMech_lt_zero_iff P]
      exact ⟨fun h lam hl ↦ (P.branchingMechanism_toCBIParams hl.le) ▸ h hl,
        fun h lam hl ↦ (P.branchingMechanism_toCBIParams hl.le).symm ▸ h hl⟩
    let q : ℝ → ℝ := fun lam ↦
      P.toCBIParams.immigrationMechanism lam / |P.toCBIParams.branchingMechanism lam|
    have hq_cont : P.a ≤ 0 → ContinuousOn q (Ioc 0 1) := fun ha ↦
      (P.toCBIParams.continuousOn_immigrationMechanism.mono
        (fun (_ : ℝ) (h : _ ∈ Ioc (0 : ℝ) 1) ↦ h.1.le)).div
        (P.toCBIParams.continuousOn_branchingMechanism.abs.mono
          (fun (_ : ℝ) (h : _ ∈ Ioc (0 : ℝ) 1) ↦ h.1.le))
        fun _ h ↦ abs_ne_zero.mpr (hsub_iff.mpr ha h.1).ne
    have hq_rew : ∀ {lam : ℝ}, 0 < lam → P.a ≤ 0 →
        q lam = P.b / (-P.a + ∑ k : Fin P.g, P.η k * lam ^ (P.α k - 1)) := fun {lam} hlam ha ↦ by
      dsimp only [q]
      rw [abs_of_neg (hsub_iff.mpr ha hlam), div_neg, imm_div_branch_eq P hlam, neg_neg]
    constructor
    · rintro ⟨hsub, hint⟩
      have ha : P.a ≤ 0 := hsub_iff.mp hsub
      rcases ha.lt_or_eq with ha_lt | ha_eq
      · exact Or.inr (Or.inl ⟨hb_pos, ha_lt⟩)
      · refine Or.inr (Or.inr ⟨hb_pos, ha_eq, ?_⟩)
        by_contra hge; push Not at hge
        have hα_last : P.α P.lastIdx = 2 := le_antisymm (P.hα_mem P.lastIdx).2 hge
        have hα_all : ∀ k : Fin P.g, P.α k = 2 := fun k ↦
          le_antisymm (P.hα_mem k).2 (hα_last ▸ P.last_le_α k)
        let Cη : ℝ := ∑ k : Fin P.g, P.η k
        have hCη_pos : 0 < Cη :=
          Finset.sum_pos (fun k _ ↦ P.hη_pos k) ⟨P.firstIdx, Finset.mem_univ _⟩
        have h_inv_int : IntegrableOn (fun lam : ℝ ↦ lam ^ (-1 : ℝ)) (Ioo 0 1) volume := by
          have hIoo : IntegrableOn (fun lam : ℝ ↦ (Cη / P.b) * q lam) (Ioo 0 1) volume :=
            (hint.mono_set Ioo_subset_Ioc_self).const_mul (Cη / P.b)
          refine hIoo.congr_fun (fun lam hlam ↦ ?_) measurableSet_Ioo
          dsimp only; rw [hq_rew hlam.1 ha, ha_eq, neg_zero, zero_add]
          have hsum_eq : ∑ k : Fin P.g, P.η k * lam ^ (P.α k - 1) = Cη * lam := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hα_all k, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
          rw [hsum_eq, Real.rpow_neg_one]; field_simp [hb_pos.ne', hCη_pos.ne', hlam.1.ne']
        exact lt_irrefl (-1 : ℝ)
          ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp h_inv_int)
    · rintro (⟨hb0', _⟩ | ⟨_, ha_lt⟩ | ⟨_, ha_eq, hα_lt⟩)
      · exact absurd hb0' hb0
      · refine ⟨hsub_iff.mpr ha_lt.le, ?_⟩
        refine (integrableOn_const (C := P.b / (-P.a)) (hs := measure_Ioc_lt_top.ne)).mono'
          ((hq_cont ha_lt.le).aestronglyMeasurable measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hlam
        change ‖q lam‖ ≤ P.b / (-P.a); rw [hq_rew hlam.1 ha_lt.le]
        have hden : -P.a ≤ -P.a + ∑ k : Fin P.g, P.η k * lam ^ (P.α k - 1) :=
          le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦
            mul_nonneg (P.hη_pos k).le (Real.rpow_nonneg hlam.1.le (P.α k - 1)))
        rw [Real.norm_of_nonneg (div_nonneg P.hb ((neg_pos.mpr ha_lt).le.trans hden))]
        exact div_le_div_of_nonneg_left P.hb (neg_pos.mpr ha_lt) hden
      · refine ⟨hsub_iff.mpr ha_eq.le, ?_⟩
        have hrpow_int : IntegrableOn (fun lam : ℝ ↦ (P.b / P.η P.lastIdx) *
            lam ^ (1 - P.α P.lastIdx)) (Ioc 0 1) volume := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          exact (intervalIntegral.intervalIntegrable_rpow'
            (by linarith : -1 < 1 - P.α P.lastIdx)).const_mul _
        refine hrpow_int.mono' ((hq_cont ha_eq.le).aestronglyMeasurable measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hlam
        change ‖q lam‖ ≤ P.b / P.η P.lastIdx * lam ^ (1 - P.α P.lastIdx)
        rw [hq_rew hlam.1 ha_eq.le, ha_eq, neg_zero, zero_add]
        have hden_ge : P.η P.lastIdx * lam ^ (P.α P.lastIdx - 1) ≤
            ∑ k : Fin P.g, P.η k * lam ^ (P.α k - 1) :=
          Finset.single_le_sum (fun k _ ↦ mul_nonneg (P.hη_pos k).le
            (Real.rpow_nonneg hlam.1.le (P.α k - 1))) (Finset.mem_univ P.lastIdx)
        have hden_pos : 0 < P.η P.lastIdx * lam ^ (P.α P.lastIdx - 1) :=
          mul_pos (P.hη_pos P.lastIdx) (Real.rpow_pos_of_pos hlam.1 _)
        rw [Real.norm_of_nonneg (div_nonneg P.hb (hden_pos.le.trans hden_ge))]
        refine (div_le_div_of_nonneg_left P.hb hden_pos hden_ge).trans_eq ?_
        rw [Real.rpow_sub hlam.1, Real.rpow_sub hlam.1, Real.rpow_one]
        field_simp [(P.hη_pos P.lastIdx).ne', hlam.1.ne']

/-- Proposition 3.10 (case i): when $b = 0$ and $a \le 0$, the stationary limit
law $\nu_\infty$ is the Dirac mass at $0$, $\nu_\infty = \delta_0$ ($\nu_\infty(\{0\}) = 1$). -/
theorem stationary_limit_dirac_zero (P : AgParams) (hb : P.b = 0) (_ha : P.a ≤ 0)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ} (hAg : IsAgProcess P ℱ Prob R)
    {ν_inf : ProbabilityMeasure ℝ} (_hν_supp : (ν_inf : Measure ℝ) (Iio 0) = 0)
    (hν_tend : ∀ (x : ℝ) (hx : 0 ≤ x),
      Tendsto (ProbabilityTheory.marginalProbMeasure (isAgProcess_iff.mp hAg).markov hx)
        atTop (𝓝 ν_inf)) :
    (ν_inf : Measure ℝ) = Measure.dirac 0 ∧ (ν_inf : Measure ℝ) {0} = 1 := by
  have hCBI := isAgProcess_iff.mp hAg
  let _ : IsProbabilityMeasure (Prob 0) := hCBI.markov.isProbabilityMeasure le_rfl
  have hconst : ProbabilityTheory.marginalProbMeasure hCBI.markov le_rfl =
      fun _ ↦ (Measure.dirac (0 : ℝ)).toProbabilityMeasure := funext fun t ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityTheory.coe_marginalProbMeasure, Measure.coe_toProbabilityMeasure]
    have hae0 : R t =ᵐ[Prob 0] fun _ ↦ 0 :=
      (integral_eq_zero_iff_of_nonneg_ae ((hCBI.markov.ae_nonneg le_rfl).mono fun _ hω ↦ hω t)
        (integrable_rate_of_isAgProcess P hAg le_rfl t)).mp
        (by rw [integral_rate_eq_meanRate P hAg le_rfl t, P.meanRate_def, hb]; ring)
    rw [Measure.map_congr hae0, Measure.map_const, measure_univ, one_smul]
  have hcoe : (ν_inf : Measure ℝ) = Measure.dirac 0 := by
    rw [tendsto_nhds_unique (hν_tend 0 le_rfl) (hconst ▸ tendsto_const_nhds),
      Measure.coe_toProbabilityMeasure]
  exact ⟨hcoe, by rw [hcoe, Measure.dirac_apply_of_mem (mem_singleton 0)]⟩

private lemma krm_one_sub_laplace_eq (P : AgParams) (hb : 0 < P.b)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ} (hAg : IsAgProcess P ℱ Prob R)
    {ν_inf : ProbabilityMeasure ℝ} (hν_supp : (ν_inf : Measure ℝ) (Iio 0) = 0)
    (hν_tend : ∀ (x : ℝ) (hx : 0 ≤ x),
      Tendsto (ProbabilityTheory.marginalProbMeasure (isAgProcess_iff.mp hAg).markov hx)
        atTop (𝓝 ν_inf)) {u : ℝ} (hu : 0 < u) :
    1 - ∫ y, Real.exp (-u * y) ∂(ν_inf : Measure ℝ) =
      1 - Real.exp (-(∫ lam in (0 : ℝ)..u,
        P.b / (-P.a + ∑ k : Fin P.g, P.η k * lam ^ (P.α k - 1)))) := by
  have hCBI := isAgProcess_iff.mp hAg
  have hF_pos : 0 < P.toCBIParams.immigrationMechanism 1 := by simp [P.immigrationMech_def, hb]
  rw [(ProbabilityTheory.keller_ressel_mijatovic_laplace_eq hCBI one_pos hF_pos
    hν_supp hν_tend hu.le).2]
  congr 2
  rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hu.le,
    intervalIntegral.integral_of_le hu.le]
  exact setIntegral_congr_fun measurableSet_Ioc fun lam hlam ↦ imm_div_branch_eq P hlam.1

private lemma tendsto_one_sub_exp_neg_div {I d : ℝ → ℝ} {L : ℝ}
    (hI_lim : Tendsto (fun u ↦ I u / d u) (𝓝[>] 0) (𝓝 L))
    (hd_zero : Tendsto d (𝓝[>] 0) (𝓝 0))
    (hI_nn : ∀ u > (0 : ℝ), 0 ≤ I u) (hd_pos : ∀ u > (0 : ℝ), 0 < d u) :
    Tendsto (fun u : ℝ ↦ (1 - Real.exp (-I u)) / d u) (𝓝[>] 0) (𝓝 L) := by
  have hI_zero : Tendsto I (𝓝[>] 0) (𝓝 0) := by
    simpa using (hI_lim.mul hd_zero).congr'
      (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ by
        field_simp [(hd_pos u hu).ne'])
  have hlow_lim : Tendsto (fun u ↦ (I u / d u) * (1 - I u / 2)) (𝓝[>] 0) (𝓝 L) := by
    simpa using hI_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hI_zero.div_const 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hI_lim ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  · exact le_trans (le_of_eq (by ring))
      (div_le_div_of_nonneg_right (one_sub_exp_neg_bounds (hI_nn u hu)).1 (hd_pos u hu).le)
  · exact div_le_div_of_nonneg_right (one_sub_exp_neg_bounds (hI_nn u hu)).2 (hd_pos u hu).le

/-- Proposition 3.10 (case ii): when $b > 0$ and $a < 0$, the stationary limit
law $\nu_\infty$ has finite first moment equal to $\mathbb{E}[R_\infty] = -b / a$. -/
theorem stationary_limit_mean_eq (P : AgParams) (hb : 0 < P.b) (ha : P.a < 0)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ} (hAg : IsAgProcess P ℱ Prob R)
    {ν_inf : ProbabilityMeasure ℝ} (hν_supp : (ν_inf : Measure ℝ) (Iio 0) = 0)
    (hν_tend : ∀ (x : ℝ) (hx : 0 ≤ x),
      Tendsto (ProbabilityTheory.marginalProbMeasure (isAgProcess_iff.mp hAg).markov hx)
        atTop (𝓝 ν_inf)) :
    Integrable id (ν_inf : Measure ℝ) ∧ ∫ y, y ∂(ν_inf : Measure ℝ) = -P.b / P.a := by
  let _ : IsProbabilityMeasure (ν_inf : Measure ℝ) := ν_inf.2
  refine integrable_id_and_integral_eq_of_tendsto_laplace hν_supp
    (div_nonneg_of_nonpos (neg_nonpos.mpr P.hb) ha.le) ?_
  let q : ℝ → ℝ := fun lam ↦ P.b / (-P.a + ∑ k : Fin P.g, P.η k * lam ^ (P.α k - 1))
  have hq_cont : ContinuousOn q (Ici 0) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_finsetSum Finset.univ fun k _ ↦
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith [(P.hα_mem k).1])).const_mul _))
      fun lam (hlam : 0 ≤ lam) ↦ by
        have hnn := Finset.sum_nonneg (s := Finset.univ) fun k _ ↦
          mul_nonneg (P.hη_pos k).le (Real.rpow_nonneg hlam (P.α k - 1))
        linarith
  have hq0 : q 0 = -P.b / P.a := by
    dsimp [q]
    have hsum0 : ∑ k : Fin P.g, P.η k * (0 : ℝ) ^ (P.α k - 1) = 0 := Finset.sum_eq_zero fun k _ ↦ by
      rw [Real.zero_rpow (by linarith [(P.hα_mem k).1]), mul_zero]
    rw [hsum0, add_zero, div_neg, neg_div]
  have hI_lim : Tendsto (fun u : ℝ ↦ (∫ lam in (0 : ℝ)..u, q lam) / u)
      (𝓝[>] 0) (𝓝 (-P.b / P.a)) := by
    rw [← hq0, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hq_cont 0 le_rfl) (ε / 2)
      (half_pos hε)
    refine ⟨δ, hδ_pos, fun u hu_pos hu_ball ↦ ?_⟩
    have hu_lt : u < δ := by simpa [Real.dist_eq, abs_of_pos hu_pos] using hu_ball
    have hint_q : IntervalIntegrable q volume 0 u :=
      (hq_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hu_pos.le
    have hdiff : |(∫ lam in (0 : ℝ)..u, q lam) / u - q 0| ≤
        (∫ lam in (0 : ℝ)..u, |q lam - q 0|) / u := by
      have h1 : (∫ lam in (0 : ℝ)..u, q lam) / u - q 0 =
          (∫ lam in (0 : ℝ)..u, (q lam - q 0)) / u := by
        rw [intervalIntegral.integral_sub hint_q intervalIntegrable_const,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, sub_div,
          mul_div_cancel_left₀ _ hu_pos.ne']
      rw [h1, abs_div, abs_of_pos hu_pos, ← Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right ((intervalIntegral.norm_integral_le_integral_norm
        hu_pos.le).trans_eq (intervalIntegral.integral_congr fun lam _ ↦ Real.norm_eq_abs _))
        hu_pos.le
    have hbd_int : ∫ lam in (0 : ℝ)..u, |q lam - q 0| ≤ (ε / 2) * u := by
      have hint_diff : IntervalIntegrable (fun lam ↦ |q lam - q 0|) volume 0 u :=
        ((hq_cont.mono Icc_subset_Ici_self).sub continuousOn_const).abs.intervalIntegrable_of_Icc
          hu_pos.le
      refine (intervalIntegral.integral_mono_on hu_pos.le hint_diff
        (intervalIntegrable_const (μ := volume) (c := ε / 2)) fun lam hl ↦ ?_).trans_eq ?_
      · exact (hδ hl.1 (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hl.1]; exact hl.2.trans_lt hu_lt)).le
      · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm u]
    rw [Real.dist_eq]
    refine (hdiff.trans (div_le_div_of_nonneg_right hbd_int hu_pos.le)).trans_lt ?_
    rw [mul_div_cancel_right₀ _ hu_pos.ne']; exact half_lt_self hε
  have hI_nn : ∀ u > (0 : ℝ), 0 ≤ ∫ lam in (0 : ℝ)..u, q lam := fun u hu ↦
    intervalIntegral.integral_nonneg hu.le fun lam hlam ↦ div_nonneg P.hb
      (add_nonneg (neg_nonneg.mpr ha.le) (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (P.hη_pos k).le (Real.rpow_nonneg hlam.1 _)))
  refine (tendsto_one_sub_exp_neg_div (I := fun u ↦ ∫ lam in (0 : ℝ)..u, q lam) (d := id) hI_lim
    (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)) hI_nn fun _ hu ↦ hu).congr'
    (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_)
  dsimp only [id]; rw [krm_one_sub_laplace_eq P hb hAg hν_supp hν_tend hu]

private lemma exp_neg_sub_laplace_eq_tail_integral {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_supp : ν (Iio 0) = 0) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) * ν.real (Ioi t)) (Ioi 0) volume ∧
      1 - ∫ y, Real.exp (-u * y) ∂ν =
        u * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * ν.real (Ioi t) := by
  let μI : Measure ℝ := volume.restrict (Ioi 0)
  let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if p.1 < p.2 then ENNReal.ofReal (u * Real.exp (-u * p.1)) else 0
  have hG_m : Measurable G := Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    (ENNReal.continuous_ofReal.measurable.comp
      ((Real.continuous_exp.measurable.comp (measurable_fst.const_mul (-u))).const_mul u))
    measurable_const
  have hswap := MeasureTheory.lintegral_lintegral_swap (f := fun t y ↦ G (t, y))
    (μ := μI) (ν := ν) hG_m.aemeasurable
  have h_ae_nn : ∀ᵐ y ∂ν, 0 ≤ y :=
    ae_iff.mpr (measure_mono_null (fun _ hy ↦ lt_of_not_ge hy) hν_supp)
  have h_row : ∫⁻ y, ∫⁻ t, G (t, y) ∂μI ∂ν = ENNReal.ofReal (1 - ∫ y, Real.exp (-u * y) ∂ν) := by
    have hy_val : ∀ y ≥ (0 : ℝ), ∫⁻ t, G (t, y) ∂μI = ENNReal.ofReal (1 - Real.exp (-u * y)) :=
      fun y hy ↦ by
        have hrew : (fun t : ℝ ↦ G (t, y)) = (Iio y).indicator
            (fun t ↦ ENNReal.ofReal (u * Real.exp (-u * t))) := funext fun t ↦ by
          dsimp [G]; split_ifs with hty <;> simp [hty]
        have hderiv : ∀ t ∈ uIcc (0 : ℝ) y,
            HasDerivAt (fun t : ℝ ↦ -Real.exp (-u * t)) (u * Real.exp (-u * t)) t :=
          fun t _ ↦ (((hasDerivAt_id' t).const_mul (-u)).exp.neg).congr_deriv (by ring)
        have hint_u : IntervalIntegrable (fun t : ℝ ↦ u * Real.exp (-u * t)) volume 0 y :=
          Continuous.intervalIntegrable (by fun_prop) 0 y
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_u
        rw [hrew, lintegral_indicator measurableSet_Iio,
          Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi,
          restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp hint_u)
            ((ae_restrict_mem measurableSet_Ioc).mono fun t _ ↦
              mul_nonneg hu.le (Real.exp_nonneg _)),
          ← intervalIntegral.integral_of_le hy, hftc]
        congr 1; simp only [mul_zero, Real.exp_zero]; ring
    have hint_exp : Integrable (fun y : ℝ ↦ Real.exp (-u * y)) ν :=
      integrable_exp_neg_mul measurable_id h_ae_nn hu.le
    have hint_1m : Integrable (fun y : ℝ ↦ 1 - Real.exp (-u * y)) ν :=
      (integrable_const 1).sub hint_exp
    rw [lintegral_congr_ae (h_ae_nn.mono fun y hy ↦ hy_val y hy),
      ← ofReal_integral_eq_lintegral_ofReal hint_1m (h_ae_nn.mono fun y hy ↦
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) hy))),
      integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ, one_smul]
  have h_col : ∫⁻ t, ∫⁻ y, G (t, y) ∂ν ∂μI =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (u * Real.exp (-u * t) * ν.real (Ioi t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hrew : (fun y : ℝ ↦ G (t, y)) =
        (Ioi t).indicator (fun _ ↦ ENNReal.ofReal (u * Real.exp (-u * t))) := funext fun y ↦ by
      dsimp [G]; split_ifs with hty <;> simp [hty]
    rw [hrew, lintegral_indicator measurableSet_Ioi, lintegral_const, Measure.restrict_apply_univ,
      ENNReal.ofReal_mul (mul_nonneg hu.le (Real.exp_nonneg _)),
      Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have h_anti : Antitone (fun t : ℝ ↦ ν.real (Ioi t)) := fun _ _ hst ↦
    measureReal_mono (Ioi_subset_Ioi hst)
  have hm_tail : Measurable (fun t : ℝ ↦ Real.exp (-u * t) * ν.real (Ioi t)) :=
    (Real.continuous_exp.measurable.comp (measurable_id.const_mul (-u))).mul h_anti.measurable
  have hm_utail : Measurable (fun t : ℝ ↦ u * Real.exp (-u * t) * ν.real (Ioi t)) :=
    ((Real.continuous_exp.measurable.comp (measurable_id.const_mul (-u))).const_mul u).mul
      h_anti.measurable
  have hint_tail : IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) * ν.real (Ioi t))
      (Ioi 0) volume := by
    refine ⟨hm_tail.aestronglyMeasurable, ?_⟩
    have h_eq : ∫⁻ t in Ioi (0 : ℝ), ‖Real.exp (-u * t) * ν.real (Ioi t)‖ₑ =
        ENNReal.ofReal u⁻¹ *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (u * Real.exp (-u * t) * ν.real (Ioi t)) := by
      rw [← lintegral_const_mul _ hm_utail.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_nonneg _) measureReal_nonneg),
        ← ENNReal.ofReal_mul (inv_pos.mpr hu).le]
      congr 1; field_simp [hu.ne']
    rw [HasFiniteIntegral, h_eq, ← h_col, hswap, h_row]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨hint_tail, ?_⟩
  have h_eq_enn : ENNReal.ofReal (u * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * ν.real (Ioi t)) =
      ENNReal.ofReal (1 - ∫ y, Real.exp (-u * y) ∂ν) := by
    rw [← MeasureTheory.integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      (hint_tail.const_mul u) ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦
        mul_nonneg hu.le (mul_nonneg (Real.exp_nonneg _) measureReal_nonneg))]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans
      (h_col.symm.trans (hswap.trans h_row))
    rw [← mul_assoc]
  have h1m_nn : 0 ≤ 1 - ∫ y, Real.exp (-u * y) ∂ν := sub_nonneg.mpr <| by
    simpa [probReal_univ] using integral_mono_ae
      (integrable_exp_neg_mul measurable_id h_ae_nn hu.le) (integrable_const 1)
      (h_ae_nn.mono fun y hy ↦ Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) hy))
  exact (ENNReal.ofReal_eq_ofReal_iff h1m_nn (mul_nonneg hu.le (setIntegral_nonneg
    measurableSet_Ioi fun t _ ↦ mul_nonneg (Real.exp_nonneg _) measureReal_nonneg))).mp
    h_eq_enn.symm

/-- Proposition 3.10 (case iii): when $b > 0$, $a = 0$, and $\alpha_g < 2$, the
right tail of the stationary limit law $\nu_\infty$ satisfies $\nu_\infty((r, \infty)) \sim$
$\frac{b}{\eta_g (2 - \alpha_g) \Gamma(\alpha_g - 1)} r^{-(2 - \alpha_g)}$ as $r \to +\infty$. -/
theorem stationary_limit_tail_asymptotic (P : AgParams) (hb : 0 < P.b) (ha : P.a = 0)
    (hα : P.α P.lastIdx < 2) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hAg : IsAgProcess P ℱ Prob R) {ν_inf : ProbabilityMeasure ℝ}
    (hν_supp : (ν_inf : Measure ℝ) (Iio 0) = 0)
    (hν_tend : ∀ (x : ℝ) (hx : 0 ≤ x),
      Tendsto (ProbabilityTheory.marginalProbMeasure (isAgProcess_iff.mp hAg).markov hx)
        atTop (𝓝 ν_inf)) :
    (fun r : ℝ ↦ (ν_inf : Measure ℝ).real (Ioi r)) ~[atTop]
      (fun r : ℝ ↦
        (P.b / (P.η P.lastIdx * (2 - P.α P.lastIdx) * Real.Gamma (P.α P.lastIdx - 1))) /
          r ^ (2 - P.α P.lastIdx)) := by
  have hCBI := isAgProcess_iff.mp hAg
  let ν : Measure ℝ := (ν_inf : Measure ℝ); let _ : IsProbabilityMeasure ν := ν_inf.2
  have hF_pos : 0 < P.toCBIParams.immigrationMechanism 1 := by simp [P.immigrationMech_def, hb]
  let αg : ℝ := P.α P.lastIdx; have hα1 : 1 < αg := (P.hα_mem P.lastIdx).1
  let C : ℝ := P.b / (P.η P.lastIdx * (2 - αg))
  have hC_pos : 0 < C := div_pos hb (mul_pos (P.hη_pos P.lastIdx) (by linarith))
  let q : ℝ → ℝ := fun lam ↦ P.b / ∑ k : Fin P.g, P.η k * lam ^ (P.α k - 1)
  have hq_asymp : Tendsto (fun lam : ℝ ↦ q lam / ((P.b / P.η P.lastIdx) * lam ^ (1 - αg)))
      (𝓝[>] 0) (𝓝 1) := by
    let den : ℝ → ℝ := fun lam ↦
      1 + ∑ k ∈ Finset.univ.erase P.lastIdx, (P.η k / P.η P.lastIdx) * lam ^ (P.α k - αg)
    have hden_lim : Tendsto den (𝓝[>] 0) (𝓝 1) := by
      have hsum0 : Tendsto (fun lam : ℝ ↦ ∑ k ∈ Finset.univ.erase P.lastIdx,
          (P.η k / P.η P.lastIdx) * lam ^ (P.α k - αg)) (𝓝[>] 0) (𝓝 0) := by
        rw [show (0 : ℝ) = ∑ _ ∈ Finset.univ.erase P.lastIdx, 0 by simp]
        refine tendsto_finsetSum _ fun k hk ↦ ?_
        have hlt : k < P.lastIdx := Fin.lt_def.mpr (Nat.lt_of_le_of_ne
          (Nat.le_sub_one_of_lt k.2) fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h))
        simpa using (tendsto_rpow_pos_nhdsWithin_zero
          (sub_pos.mpr (P.hα_anti hlt))).const_mul (P.η k / P.η P.lastIdx)
      simpa [den] using tendsto_const_nhds.add hsum0
    refine (by simpa using hden_lim.inv₀ one_ne_zero :
      Tendsto (fun lam : ℝ ↦ (den lam)⁻¹) (𝓝[>] 0) (𝓝 1)).congr'
      (eventually_mem_nhdsWithin.mono fun lam (hlam : 0 < lam) ↦ ?_)
    have hsum_split : ∑ k : Fin P.g, P.η k * lam ^ (P.α k - 1) =
        P.η P.lastIdx * lam ^ (αg - 1) * den lam := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P.lastIdx), mul_add, mul_one, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show P.η P.lastIdx * lam ^ (αg - 1) * ((P.η k / P.η P.lastIdx) * lam ^ (P.α k - αg)) =
          P.η k * (lam ^ (αg - 1) * lam ^ (P.α k - αg)) by
        field_simp [(P.hη_pos P.lastIdx).ne'], ← Real.rpow_add hlam,
        show (αg - 1) + (P.α k - αg) = P.α k - 1 by ring]
    have hden_pos : 0 < den lam := add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (div_nonneg (P.hη_pos k).le
        (P.hη_pos P.lastIdx).le) (Real.rpow_nonneg hlam.le _))
    have hpow_neg : lam ^ (1 - αg) = (lam ^ (αg - 1))⁻¹ := by
      rw [← Real.rpow_neg hlam.le, show -(αg - 1) = 1 - αg by ring]
    dsimp only [q]; rw [hsum_split, hpow_neg]
    field_simp [hb.ne', (P.hη_pos P.lastIdx).ne', (Real.rpow_pos_of_pos hlam (αg - 1)).ne',
      hden_pos.ne']
  have hI_lim : Tendsto (fun u : ℝ ↦ (∫ lam in (0 : ℝ)..u, q lam) / (C * u ^ (2 - αg)))
      (𝓝[>] 0) (𝓝 1) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    let ε' : ℝ := min (ε / 2) (1 / 2); have hε'_pos : 0 < ε' := lt_min (half_pos hε) one_half_pos
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hq_asymp ε' hε'_pos
    refine ⟨δ, hδ_pos, fun u hu_pos hu_ball ↦ ?_⟩
    have hu_lt : u < δ := by simpa [Real.dist_eq, abs_of_pos hu_pos] using hu_ball
    have hint_q : IntervalIntegrable q volume 0 u := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu_pos.le]
      refine (ProbabilityTheory.keller_ressel_mijatovic_laplace_eq hCBI one_pos hF_pos
        hν_supp hν_tend hu_pos.le).1.congr_fun (fun lam hlam ↦ ?_) measurableSet_Ioc
      dsimp only; rw [div_neg, imm_div_branch_eq P hlam.1, neg_neg, ha, neg_zero, zero_add]
    have hint_pow : IntervalIntegrable (fun lam : ℝ ↦ (P.b / P.η P.lastIdx) * lam ^ (1 - αg))
        volume 0 u :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - αg)).const_mul _
    have hpow_val : ∫ lam in (0 : ℝ)..u, (P.b / P.η P.lastIdx) * lam ^ (1 - αg) =
        C * u ^ (2 - αg) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < 1 - αg)),
        show 1 - αg + 1 = 2 - αg by ring, Real.zero_rpow (by linarith : 2 - αg ≠ 0), sub_zero]
      dsimp only [C]; field_simp [(P.hη_pos P.lastIdx).ne', (by linarith : 2 - αg ≠ 0)]
    have hpt_bd : ∀ lam ∈ Ioc (0 : ℝ) u,
        (1 - ε') * ((P.b / P.η P.lastIdx) * lam ^ (1 - αg)) ≤ q lam ∧
          q lam ≤ (1 + ε') * ((P.b / P.η P.lastIdx) * lam ^ (1 - αg)) := fun lam hlam ↦ by
      have hd : dist lam 0 < δ := by
        simpa [Real.dist_eq, abs_of_pos hlam.1] using hlam.2.trans_lt hu_lt
      have hmem := abs_lt.mp (by simpa [Real.dist_eq] using hδ hlam.1 hd)
      have hpos_m : 0 < (P.b / P.η P.lastIdx) * lam ^ (1 - αg) :=
        mul_pos (div_pos hb (P.hη_pos P.lastIdx)) (Real.rpow_pos_of_pos hlam.1 _)
      exact ⟨(le_div_iff₀ hpos_m).mp (by linarith [hmem.1]),
        (div_le_iff₀ hpos_m).mp (by linarith [hmem.2])⟩
    have hden_pos : 0 < C * u ^ (2 - αg) := mul_pos hC_pos (Real.rpow_pos_of_pos hu_pos _)
    have hlo : 1 - ε' ≤ (∫ lam in (0 : ℝ)..u, q lam) / (C * u ^ (2 - αg)) := by
      refine (le_div_iff₀ hden_pos).mpr ?_
      rw [← hpow_val, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hu_pos.le, intervalIntegral.integral_of_le hu_pos.le]
      exact setIntegral_mono_on (hint_pow.1.const_mul _) hint_q.1 measurableSet_Ioc
        fun lam hl ↦ (hpt_bd lam hl).1
    have hhi : (∫ lam in (0 : ℝ)..u, q lam) / (C * u ^ (2 - αg)) ≤ 1 + ε' := by
      refine (div_le_iff₀ hden_pos).mpr ?_
      rw [← hpow_val, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hu_pos.le, intervalIntegral.integral_of_le hu_pos.le]
      exact setIntegral_mono_on hint_q.1 (hint_pow.1.const_mul _) measurableSet_Ioc
        fun lam hl ↦ (hpt_bd lam hl).2
    rw [Real.dist_eq, abs_lt]
    have hε'_lt : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    exact ⟨by linarith, by linarith⟩
  have h1m_lim : Tendsto (fun u : ℝ ↦ (1 - ∫ y, Real.exp (-u * y) ∂ν) / (C * u ^ (2 - αg)))
      (𝓝[>] 0) (𝓝 1) := by
    have hI_nn : ∀ u > (0 : ℝ), 0 ≤ ∫ lam in (0 : ℝ)..u, q lam := fun u hu ↦
      intervalIntegral.integral_nonneg hu.le fun lam hlam ↦ div_nonneg hb.le
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (P.hη_pos k).le (Real.rpow_nonneg hlam.1 _))
    refine (tendsto_one_sub_exp_neg_div hI_lim
      (by simpa using (tendsto_rpow_pos_nhdsWithin_zero (by linarith : 0 < 2 - αg)).const_mul C)
      hI_nn fun _ hu ↦ mul_pos hC_pos (Real.rpow_pos_of_pos hu _)).congr'
      (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_)
    have hq := krm_one_sub_laplace_eq P hb hAg hν_supp hν_tend hu
    simp only [q, ha, neg_zero, zero_add] at hq ⊢; dsimp only [ν]; rw [hq]
  let f : ℝ → ℝ := fun t ↦ ν.real (Ioi t)
  have hf_anti : Antitone f := fun _ _ hst ↦ measureReal_mono (Ioi_subset_Ioi hst)
  have hf_loc : LocallyIntegrableOn f (Ici 0) volume :=
    (hf_anti.locallyIntegrable).locallyIntegrableOn (Ici 0)
  have hlap_eq : (fun s : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t) ~[𝓝[>] 0]
      (fun s ↦ C * s ^ (-(αg - 1)) * 1) := by
    refine Asymptotics.isEquivalent_of_tendsto_one
      (h1m_lim.congr' (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ ?_))
    dsimp only [Pi.div_apply, f, ν]
    rw [(exp_neg_sub_laplace_eq_tail_integral hν_supp hs).2, mul_one,
      show -(αg - 1) = (2 - αg) + (-1) by ring, Real.rpow_add hs, Real.rpow_neg_one]
    field_simp [hs.ne', hC_pos.ne', (Real.rpow_pos_of_pos hs (2 - αg)).ne']
  have htaub :=
    (Asymptotics.isSlowlyVarying_const one_pos).isEquivalent_integral_of_isEquivalent_laplace
      (by linarith : 0 ≤ αg - 1) hC_pos hf_loc
      (fun s hs ↦ (exp_neg_sub_laplace_eq_tail_integral hν_supp hs).1)
      (fun _ _ ↦ measureReal_nonneg) hlap_eq
  have hmd :=
    (Asymptotics.isSlowlyVarying_const one_pos).isEquivalent_of_integral_isEquivalent_of_monotone
      (x₀ := 0) (div_pos hC_pos (Real.Gamma_pos_of_pos (by linarith))) (by linarith : 0 < αg - 1)
      (Or.inr (hf_anti.antitoneOn (Ici 0))) hf_loc htaub
  refine hmd.trans (Filter.EventuallyEq.isEquivalent ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r (hr : 0 < r)
  have hpow : r ^ (αg - 1 - 1) = (r ^ (2 - αg))⁻¹ := by rw [← Real.rpow_neg hr.le]; congr 1; ring
  rw [mul_one, hpow, Real.Gamma_add_one (by linarith : αg - 1 ≠ 0)]; dsimp only [C, αg]
  field_simp [(by linarith : P.α P.lastIdx - 1 ≠ 0),
    (Real.Gamma_pos_of_pos (by linarith : 0 < P.α P.lastIdx - 1)).ne',
    (P.hη_pos P.lastIdx).ne', (by linarith : 2 - P.α P.lastIdx ≠ 0)]

end Papers.arxiv_2402_07503
