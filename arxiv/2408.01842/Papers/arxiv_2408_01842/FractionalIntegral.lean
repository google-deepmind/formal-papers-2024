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

public import Papers.arxiv_2408_01842.Preliminaries
public import Papers.arxiv_2408_01842.UniformConvexity
public import PaperLib.Analysis.OrliczSobolev.WeakGradient
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Boundedness of the Riemann–Liouville Fractional Integral in Orlicz Spaces

This module formalizes Proposition 3.2 of Kasmi, Azroul, and Shimi (`arXiv:2408.01842v1`):
the left-sided Riemann–Liouville fractional integral $\mathbf{I}_{0^+}^\alpha$ maps
`OrliczSpace ℝ G (intervalMeasure T)` continuously into itself with sharp operator norm bound
`T ^ α / Real.Gamma (α + 1)`.

## Main declarations
- `Papers.arxiv_2408_01842.memOrlicz_rlIntegralLeft`: `MemOrlicz` membership and sharp Luxemburg
  norm bound for `rlIntegralLeft α 0 w`.
- `Papers.arxiv_2408_01842.ae_riemannLiouvilleIntegrable`: almost-everywhere integrability of the
  Riemann–Liouville kernel against `w ∈ OrliczSpace ℝ G (intervalMeasure T)`.
- `Papers.arxiv_2408_01842.rlIntegralLeftOrlicz`: continuous linear operator
  $\mathbf{I}_{0^+}^\alpha : L^G(\Lambda) \to L^G(\Lambda)$ with operator norm at most
  `T ^ α / Real.Gamma (α + 1)` (Proposition 3.2).

## Source correspondence
- `main.tex` (`sec3`, lines 414–437): Proposition 3.2.

## Formalization notes
- In `main.tex` lines 415–437 (Proposition 3.2), the modular inequality
  $\rho_G^0(\mathbf{I}_{0^+}^\alpha v) \le \frac{T^\alpha}{\Gamma(\alpha+1)} \rho_G^0(v)$ holds
  under $T^\alpha \le \Gamma(\alpha+1)$; we prove the unconditional sharp linear Luxemburg norm
  estimate `‖rlIntegralLeftOrlicz α T G w‖ ≤ (T ^ α / Real.Gamma (α + 1)) * ‖w‖` for all
  `0 < α` and `0 < T`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_01842

section FractionalBoundedness

private lemma ae_mem_Ioc_intervalMeasure (T : ℝ) :
    ∀ᵐ x ∂(intervalMeasure T), x ∈ Ioc 0 T := by
  rw [intervalMeasure_def]
  exact ae_restrict_mem measurableSet_Ioc

private lemma integrable_coeFn_intervalMeasure {T : ℝ} {G : ℝ → ℝ} [hG : Fact (IsNFunction G)]
    (w : OrliczSpace ℝ G (intervalMeasure T)) :
    Integrable (w : ℝ → ℝ) (intervalMeasure T) := by
  have h := OrliczSpace.integrableOn_of_measure_ne_top (s := Ioc 0 T) w measurableSet_Ioc
    (by rw [intervalMeasure_def, Measure.restrict_apply' measurableSet_Ioc]; simp)
  have h1 : IntegrableOn (w : ℝ → ℝ) (Ioc 0 T) (volume.restrict (Ioc 0 T)) := by
    convert h using 1
    exact intervalMeasure_def T
  rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc, inter_self] at h1
  convert h1 using 1
  exact (intervalMeasure_def T).symm

private lemma lintegral_Ioc_rpow_sub_le {α t T : ℝ} (hα0 : 0 < α) (ht : 0 ≤ t) (htT : t ≤ T) :
    ∫⁻ x in Ioc 0 T, ENNReal.ofReal (if t < x then (x - t) ^ (α - 1) / Real.Gamma α else 0) ≤
      ENNReal.ofReal (T ^ α / Real.Gamma (α + 1)) := by
  have hGamma_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hGamma1 : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα0.ne'
  have hGamma1_pos : 0 < Real.Gamma (α + 1) := by rw [hGamma1]; positivity
  have hsub : Ioo t T ⊆ Ioc 0 T := fun x hx ↦ ⟨lt_of_le_of_lt ht hx.1, hx.2.le⟩
  have hint_eq : ∫ x in Ioo t T, (x - t) ^ (α - 1) / Real.Gamma α =
      (T - t) ^ α / Real.Gamma (α + 1) := by
    have h1 := MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub
      α t T (fun _ ↦ (1 : ℝ)) t
    rw [MeasureTheory.riemannLiouvilleIntegralRight_def] at h1
    have h2 := MeasureTheory.riemannLiouvilleIntegral_const hα0 htT (1 : ℝ)
    rw [show t + T - t = T by ring] at h1
    simp only [smul_eq_mul, mul_one] at h1 h2
    exact h1.trans h2
  have hnonneg : ∀ x, 0 ≤ if t < x then (x - t) ^ (α - 1) / Real.Gamma α else 0 := by
    intro x; split_ifs with htx
    · exact div_nonneg (Real.rpow_nonneg (sub_nonneg.2 htx.le) _) hGamma_pos.le
    · exact le_rfl
  have hint_full : IntegrableOn
      (fun x ↦ if t < x then (x - t) ^ (α - 1) / Real.Gamma α else 0) (Ioc 0 T) volume := by
    have hint_ioo : IntegrableOn (fun x ↦ (x - t) ^ (α - 1) / Real.Gamma α) (Ioo t T) volume := by
      have hc := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) hα0
        (continuousOn_const (c := (1 : ℝ)) (s := Icc t T))
      have hright := (MeasureTheory.riemannLiouvilleIntegrableRight_iff_left_comp_sub
        α t T (fun _ ↦ (1 : ℝ)) t).2 (by simpa using hc)
      simpa [smul_eq_mul] using hright
    have hint_ext : IntegrableOn
        ((Ioo t T).indicator fun x ↦ (x - t) ^ (α - 1) / Real.Gamma α) (Ioo 0 T) volume :=
      (hint_ioo.integrable_indicator measurableSet_Ioo).integrableOn
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine hint_ext.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    by_cases htx : t < x
    · have hmem : x ∈ Ioo t T := ⟨htx, hx.2⟩
      simp [htx, hmem]
    · have hnmem : x ∉ Ioo t T := fun hm ↦ htx hm.1
      simp [htx, hnmem]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_full (Eventually.of_forall hnonneg)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hint_val : ∫ x in Ioc 0 T, (if t < x then (x - t) ^ (α - 1) / Real.Gamma α else 0) =
      (T - t) ^ α / Real.Gamma (α + 1) := by
    have hsub' : Ioo t T ⊆ Ioo 0 T := fun x hx ↦ ⟨lt_of_le_of_lt ht hx.1, hx.2⟩
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← hint_eq]
    conv_rhs => rw [← inter_eq_right.2 hsub', ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    by_cases htx : t < x
    · simp [htx, hx.2]
    · have hnmem : x ∉ Ioo t T := fun hm ↦ htx hm.1
      simp [htx, hnmem]
  rw [hint_val]
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (sub_nonneg.2 htT) (sub_le_self T ht) hα0.le) hGamma1_pos.le

private lemma ae_rlIntegrable_helper {α T : ℝ} (hα0 : 0 < α) (_hT : 0 < T)
    {G : ℝ → ℝ} [hG : Fact (IsNFunction G)] (w : OrliczSpace ℝ G (intervalMeasure T)) :
    Integrable (w : ℝ → ℝ) (intervalMeasure T) ∧
      ∀ᵐ x ∂(intervalMeasure T),
        IntegrableOn (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) * (w : ℝ → ℝ) t)
          (Ioo 0 x) volume := by
  let wf : ℝ → ℝ := (w : ℝ → ℝ)
  have hGamma_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hGamma1 : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα0.ne'
  have hGamma1_pos : 0 < Real.Gamma (α + 1) := by rw [hGamma1]; positivity
  set C₀ : ℝ := T ^ α / Real.Gamma (α + 1)
  have hw_int : Integrable wf (intervalMeasure T) := integrable_coeFn_intervalMeasure w
  have hmeas_w : Measurable wf := (OrliczSpace.stronglyMeasurable w).measurable
  let K : ℝ × ℝ → ℝ := fun p ↦
    if p.2 < p.1 then (p.1 - p.2) ^ (α - 1) / Real.Gamma α * |wf p.2| else 0
  have hmeas_K : Measurable K := by
    refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
    exact (((measurable_fst.sub measurable_snd).pow_const (α - 1)).div_const _).mul
      (hmeas_w.norm.comp measurable_snd)
  have := isFiniteMeasure_intervalMeasure T
  have htonelli :
      ∫⁻ x, ∫⁻ t, ENNReal.ofReal (K (x, t)) ∂(intervalMeasure T) ∂(intervalMeasure T) < ∞ := by
    rw [lintegral_lintegral_swap hmeas_K.ennreal_ofReal.aemeasurable]
    have hinner : ∀ t ∈ Ioc 0 T,
        ∫⁻ x, ENNReal.ofReal (K (x, t)) ∂(intervalMeasure T) ≤
          ENNReal.ofReal C₀ * ENNReal.ofReal |wf t| := by
      intro t ht
      have hcongr : ∀ x, ENNReal.ofReal (K (x, t)) =
          ENNReal.ofReal (if t < x then (x - t) ^ (α - 1) / Real.Gamma α else 0) *
            ENNReal.ofReal |wf t| := by
        intro x; dsimp [K]; split_ifs with htx
        · rw [ENNReal.ofReal_mul
            (div_nonneg (Real.rpow_nonneg (sub_nonneg.2 htx.le) _) hGamma_pos.le)]
        · simp
      simp_rw [hcongr]
      have hmeas_slice_x : Measurable
          (fun x ↦ ENNReal.ofReal (if t < x then (x - t) ^ (α - 1) / Real.Gamma α else 0)) :=
        (Measurable.ite measurableSet_Ioi
          (((measurable_id.sub_const t).pow_const _).div_const _) measurable_const).ennreal_ofReal
      rw [lintegral_mul_const _ hmeas_slice_x, intervalMeasure_def]
      exact mul_le_mul_of_nonneg_right (lintegral_Ioc_rpow_sub_le hα0 ht.1.le ht.2) bot_le
    have houter : ∫⁻ t, ∫⁻ x, ENNReal.ofReal (K (x, t)) ∂(intervalMeasure T) ∂(intervalMeasure T) ≤
        ENNReal.ofReal C₀ * ∫⁻ t, ENNReal.ofReal |wf t| ∂(intervalMeasure T) := by
      have hmeas_abs : Measurable (fun t ↦ ENNReal.ofReal |wf t|) :=
        (continuous_abs.measurable.comp hmeas_w).ennreal_ofReal
      rw [← lintegral_const_mul _ hmeas_abs, intervalMeasure_def]
      exact setLIntegral_mono' measurableSet_Ioc hinner
    refine lt_of_le_of_lt houter (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    have hw_lint := (lintegral_ofReal_ne_top_iff_integrable hw_int.norm.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ abs_nonneg _)).2 hw_int.norm
    exact lt_top_iff_ne_top.2 hw_lint
  have hae_fin : ∀ᵐ x ∂(intervalMeasure T),
      ∫⁻ t, ENNReal.ofReal (K (x, t)) ∂(intervalMeasure T) < ∞ :=
    ae_lt_top (hmeas_K.ennreal_ofReal.lintegral_prod_right') htonelli.ne
  have hzero : volume
      ({x | ¬IntegrableOn (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) * wf t)
        (Ioo 0 x) volume} ∩ Ioc 0 T) = 0 := by
    rw [ae_iff, intervalMeasure_def, Measure.restrict_apply' measurableSet_Ioc] at hae_fin
    refine measure_mono_null (fun x hx ↦ ?_) hae_fin
    refine ⟨fun hfin ↦ hx.1 ?_, hx.2⟩
    have hmeas_slice : AEStronglyMeasurable
        (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) * wf t) (volume.restrict (Ioo 0 x)) :=
      ((((measurable_const.sub measurable_id).pow_const (α - 1)).div_const _).mul
        hmeas_w).aestronglyMeasurable
    have hlint_ioo :
        ∫⁻ t in Ioo 0 x, ENNReal.ofReal ‖((x - t) ^ (α - 1) / Real.Gamma α) * wf t‖ < ∞ := by
      have hsub : Ioo 0 x ⊆ Ioc 0 T := fun t ht ↦ ⟨ht.1, ht.2.le.trans hx.2.2⟩
      have hle1 : ∫⁻ t in Ioo 0 x, ENNReal.ofReal ‖((x - t) ^ (α - 1) / Real.Gamma α) * wf t‖ ≤
          ∫⁻ t in Ioo 0 x, ENNReal.ofReal (K (x, t)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.2 ht.2.le) _),
          abs_of_pos hGamma_pos]
        simp [K, ht.2]
      exact lt_of_le_of_lt (hle1.trans (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl))
        hfin
    exact ⟨hmeas_slice, (hasFiniteIntegral_norm_iff _).1
      ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ norm_nonneg _)).2 hlint_ioo)⟩
  refine ⟨hw_int, ?_⟩
  have hgoal_eq : (intervalMeasure T)
      {x | ¬IntegrableOn (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) * wf t)
        (Ioo 0 x) volume} = 0 := by
    rw [intervalMeasure_def, Measure.restrict_apply' measurableSet_Ioc]
    exact hzero
  exact ae_iff.2 hgoal_eq

/-- **Proposition 3.2 of `main.tex` — unconditional sharp Luxemburg norm estimate**:
for `0 < α`, `0 < T`, and any $N$-function `G`, the left-sided Riemann–Liouville integral maps
`OrliczSpace ℝ G (intervalMeasure T)` into itself with operator norm at most
`T ^ α / Real.Gamma (α + 1)`. -/
theorem memOrlicz_rlIntegralLeft {α T : ℝ} (hα0 : 0 < α) (hT : 0 < T)
    {G : ℝ → ℝ} [hG : Fact (IsNFunction G)] (w : OrliczSpace ℝ G (intervalMeasure T)) :
    MemOrlicz (toYoungFunction G) (rlIntegralLeft α 0 (w : ℝ → ℝ)) (intervalMeasure T) ∧
      luxemburgNorm G (rlIntegralLeft α 0 (w : ℝ → ℝ)) (intervalMeasure T) ≤
        T ^ α / Real.Gamma (α + 1) * ‖w‖ := by
  have hG' : IsNFunction G := hG.out
  let wf : ℝ → ℝ := (w : ℝ → ℝ)
  have hGamma_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hGamma1 : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα0.ne'
  have hGamma1_pos : 0 < Real.Gamma (α + 1) := by rw [hGamma1]; positivity
  set C₀ : ℝ := T ^ α / Real.Gamma (α + 1)
  have hC₀_pos : 0 < C₀ := div_pos (Real.rpow_pos_of_pos hT α) hGamma1_pos
  have hmeas_w : Measurable wf := (OrliczSpace.stronglyMeasurable w).measurable
  have hae_int := (ae_rlIntegrable_helper hα0 hT w).2
  have := isFiniteMeasure_intervalMeasure T
  have hae_meas_rl : AEStronglyMeasurable (rlIntegralLeft α 0 wf) (intervalMeasure T) := by
    let F : ℝ × ℝ → ℝ := fun p ↦
      if 0 < p.2 ∧ p.2 < p.1 then ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) * wf p.2 else 0
    have hmeas_F : StronglyMeasurable F :=
      (Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))
        ((((measurable_fst.sub measurable_snd).pow_const (α - 1)).div_const _).mul
          (hmeas_w.comp measurable_snd))
        measurable_const).stronglyMeasurable
    have hae_eq : rlIntegralLeft α 0 wf =ᵐ[intervalMeasure T]
        fun x ↦ ∫ t, F (x, t) ∂(intervalMeasure T) := by
      rw [intervalMeasure_def]
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
      have hsub : Ioo 0 x ⊆ Ioc 0 T := fun t ht ↦ ⟨ht.1, ht.2.le.trans hx.2⟩
      rw [rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_def]
      conv_lhs => rw [← inter_eq_right.2 hsub, ← setIntegral_indicator measurableSet_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      by_cases htx : t < x
      · have hmem : t ∈ Ioo 0 x := ⟨ht.1, htx⟩
        simp [F, ht.1, htx, hmem, smul_eq_mul]
      · have hnmem : t ∉ Ioo 0 x := fun hm ↦ htx hm.2
        simp [F, htx, hnmem]
    exact hmeas_F.integral_prod_right'.aestronglyMeasurable.congr hae_eq.symm
  have hmod_scale : ∀ c : ℝ, 0 < c →
      ∫⁻ x, ENNReal.ofReal (G (|rlIntegralLeft α 0 wf x| / c)) ∂(intervalMeasure T) ≤
        ∫⁻ t, ENNReal.ofReal (G (|wf t| / (c / C₀))) ∂(intervalMeasure T) := by
    intro c hc
    have hpoint : ∀ᵐ x ∂(intervalMeasure T),
        ENNReal.ofReal (G (|rlIntegralLeft α 0 wf x| / c)) ≤
          ENNReal.ofReal (α / T ^ α) *
            ∫⁻ t in Ioo 0 x, ENNReal.ofReal ((x - t) ^ (α - 1) * G (|wf t| / (c / C₀))) := by
      filter_upwards [hae_int, ae_mem_Ioc_intervalMeasure T] with x hx_int hx_mem
      have hx0 : 0 < x := hx_mem.1
      have hxT : x ≤ T := hx_mem.2
      have hxα_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
      let dens : ℝ → ℝ := fun t ↦ α * x ^ (-α) * (x - t) ^ (α - 1)
      have hdens_meas : Measurable dens :=
        measurable_const.mul ((measurable_const.sub measurable_id).pow_const _)
      have hdens_enn : Measurable (fun t ↦ ENNReal.ofReal (dens t)) := hdens_meas.ennreal_ofReal
      have hdens_nonneg : ∀ t ∈ Ioo 0 x, 0 ≤ dens t := fun t ht ↦
        mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hx0.le _))
          (Real.rpow_nonneg (sub_nonneg.2 ht.2.le) _)
      have hdens_int : IntegrableOn dens (Ioo 0 x) volume := by
        have hc := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) hα0
          (continuousOn_const (c := α * x ^ (-α) * Real.Gamma α) (s := Icc 0 x))
        rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hc
        refine hc.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
        dsimp [dens]; field_simp [hGamma_pos.ne']
      have hdens_one : ∫ t in Ioo 0 x, dens t = 1 := by
        have h1 := MeasureTheory.riemannLiouvilleIntegral_const hα0 hx0.le (1 : ℝ)
        rw [MeasureTheory.riemannLiouvilleIntegral_def] at h1
        have h2 : ∫ t in Ioo 0 x, (x - t) ^ (α - 1) = x ^ α / α := by
          have h3 : (∫ t in Ioo 0 x, (x - t) ^ (α - 1)) / Real.Gamma α =
              x ^ α / (α * Real.Gamma α) := by
            rw [← integral_div, ← hGamma1]
            simpa [smul_eq_mul] using h1
          rw [div_eq_div_iff hGamma_pos.ne' (mul_ne_zero hα0.ne' hGamma_pos.ne')] at h3
          have h4 : (∫ t in Ioo 0 x, (x - t) ^ (α - 1)) * α = x ^ α :=
            mul_right_cancel₀ hGamma_pos.ne' (by linarith)
          exact (eq_div_iff hα0.ne').2 h4
        dsimp [dens]
        rw [integral_const_mul, h2, Real.rpow_neg hx0.le]
        field_simp [hα0.ne', hxα_pos.ne']
      let ν : Measure ℝ :=
        (volume.restrict (Ioo 0 x)).withDensity (fun t ↦ ENNReal.ofReal (dens t))
      have hν_univ : ν univ = 1 := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal hdens_int
            (ae_restrict_of_forall_mem measurableSet_Ioo hdens_nonneg),
          hdens_one, ENNReal.ofReal_one]
      have : IsProbabilityMeasure ν := ⟨hν_univ⟩
      let f_scaled : ℝ → ℝ := fun t ↦ |wf t| / (c / C₀)
      have hf_meas : AEStronglyMeasurable f_scaled ν :=
        (hmeas_w.norm.div_const _).aestronglyMeasurable
      have hf_int_ν : Integrable f_scaled ν := by
        rw [integrable_withDensity_iff hdens_enn
          (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦ ENNReal.ofReal_lt_top)]
        refine hx_int.norm.const_mul (α * x ^ (-α) * Real.Gamma α / (c / C₀)) |>.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [ENNReal.toReal_ofReal (hdens_nonneg t ht)]
        dsimp [f_scaled, dens, wf]
        rw [abs_mul, abs_div,
          abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.2 ht.2.le) _),
          abs_of_pos hGamma_pos]
        field_simp [hGamma_pos.ne']
      by_cases hGf_int : Integrable (fun t ↦ G (f_scaled t)) ν
      · have hjensen := ConvexOn.map_integral_le hG'.convexOn hG'.continuous.continuousOn
          isClosed_univ (Eventually.of_forall fun _ ↦ mem_univ _) hf_int_ν hGf_int
        have hdom_rl : |rlIntegralLeft α 0 wf x| / c ≤
            (x / T) ^ α * ∫ t, f_scaled t ∂ν := by
          rw [rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_def]
          have h1 : |∫ t in Ioo 0 x, ((x - t) ^ (α - 1) / Real.Gamma α) • wf t| ≤
              ∫ t in Ioo 0 x, ((x - t) ^ (α - 1) / Real.Gamma α) * |wf t| := by
            have hnorm := norm_integral_le_integral_norm
              (μ := volume.restrict (Ioo 0 x))
              (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) • wf t)
            rw [Real.norm_eq_abs] at hnorm
            refine hnorm.trans_eq ?_
            refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
            rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
              abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.2 ht.2.le) _),
              abs_of_pos hGamma_pos]
          have h2 : (x / T) ^ α * ∫ t, f_scaled t ∂ν =
              (∫ t in Ioo 0 x, ((x - t) ^ (α - 1) / Real.Gamma α) * |wf t|) / c := by
            change (x / T) ^ α *
                ∫ t, f_scaled t ∂((volume.restrict (Ioo 0 x)).withDensity
                  (fun t ↦ ENNReal.ofReal (dens t))) = _
            rw [integral_withDensity_eq_integral_toReal_smul hdens_enn
              (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
            have hcongr2 : ∫ t in Ioo 0 x, (ENNReal.ofReal (dens t)).toReal • f_scaled t =
                ∫ t in Ioo 0 x, dens t * f_scaled t := by
              refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
              rw [ENNReal.toReal_ofReal (hdens_nonneg t ht), smul_eq_mul]
            rw [hcongr2, ← integral_div, ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
            dsimp [dens, f_scaled, C₀]
            rw [Real.div_rpow hx0.le hT.le, Real.rpow_neg hx0.le, hGamma1]
            field_simp [hα0.ne', hGamma_pos.ne', hxα_pos.ne', hT.ne', hc.ne']
          rw [h2]
          exact div_le_div_of_nonneg_right h1 hc.le
        have hstep1 : G (|rlIntegralLeft α 0 wf x| / c) ≤
            (x / T) ^ α * ∫ t, G (f_scaled t) ∂ν := by
          have hmon := hG'.strictMonoOn_Ici.monotoneOn
            (show (0 : ℝ) ≤ |rlIntegralLeft α 0 wf x| / c from div_nonneg (abs_nonneg _) hc.le)
            (show (0 : ℝ) ≤ (x / T) ^ α * ∫ t, f_scaled t ∂ν from
              mul_nonneg (Real.rpow_nonneg (div_nonneg hx0.le hT.le) _)
                (integral_nonneg fun t ↦ div_nonneg (abs_nonneg _) (div_nonneg hc.le hC₀_pos.le)))
            hdom_rl
          have hxT_rpow : (x / T) ^ α ≤ 1 :=
            Real.rpow_le_one (div_nonneg hx0.le hT.le) ((div_le_one hT).2 hxT) hα0.le
          have hf_int_nonneg : 0 ≤ ∫ t, f_scaled t ∂ν :=
            integral_nonneg fun t ↦ div_nonneg (abs_nonneg (wf t)) (div_nonneg hc.le hC₀_pos.le)
          have hmul_g := nFunction_mul_le_of_le_one hG'
            (Real.rpow_nonneg (div_nonneg hx0.le hT.le) _) hxT_rpow hf_int_nonneg
          rw [mul_comm] at hmul_g
          exact hmon.trans (hmul_g.trans
            (mul_le_mul_of_nonneg_left hjensen
              (Real.rpow_nonneg (div_nonneg hx0.le hT.le) _)))
        have hstep2 : (x / T) ^ α * ∫ t, G (f_scaled t) ∂ν =
            (α / T ^ α) * ∫ t in Ioo 0 x, (x - t) ^ (α - 1) * G (f_scaled t) := by
          change (x / T) ^ α *
              ∫ t, G (f_scaled t) ∂((volume.restrict (Ioo 0 x)).withDensity
                (fun t ↦ ENNReal.ofReal (dens t))) = _
          rw [integral_withDensity_eq_integral_toReal_smul hdens_enn
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
          have hcongr3 : ∫ t in Ioo 0 x, (ENNReal.ofReal (dens t)).toReal • G (f_scaled t) =
              ∫ t in Ioo 0 x, dens t * G (f_scaled t) := by
            refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
            rw [ENNReal.toReal_ofReal (hdens_nonneg t ht), smul_eq_mul]
          rw [hcongr3, ← integral_const_mul, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
          dsimp [dens]
          rw [Real.div_rpow hx0.le hT.le, Real.rpow_neg hx0.le]
          field_simp [hxα_pos.ne', hT.ne']
        have hhint_ioo :
            IntegrableOn (fun t ↦ (x - t) ^ (α - 1) * G (f_scaled t)) (Ioo 0 x) volume := by
          have hfin_ae : ∀ᵐ t ∂(volume.restrict (Ioo 0 x)),
              ENNReal.ofReal (dens t) < ∞ :=
            ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦ ENNReal.ofReal_lt_top
          rw [integrable_withDensity_iff hdens_enn hfin_ae] at hGf_int
          refine (hGf_int.const_mul (x ^ α / α)).congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [ENNReal.toReal_ofReal (hdens_nonneg t ht)]
          dsimp [dens]
          rw [Real.rpow_neg hx0.le]
          field_simp [hα0.ne', hxα_pos.ne']
        refine (ENNReal.ofReal_le_ofReal (hstep1.trans_eq hstep2)).trans_eq ?_
        rw [ENNReal.ofReal_mul (by positivity),
          ofReal_integral_eq_lintegral_ofReal hhint_ioo
            (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
              mul_nonneg (Real.rpow_nonneg (sub_nonneg.2 ht.2.le) _) (hG'.nonneg _))]
      · have hinf : ∫⁻ t in Ioo 0 x, ENNReal.ofReal ((x - t) ^ (α - 1) * G (f_scaled t)) = ⊤ := by
          by_contra hlt_top
          push Not at hlt_top
          have hfin_int : Integrable (fun t ↦ G (f_scaled t)) ν := by
            have hGf_meas0 : Measurable (fun t ↦ G (f_scaled t)) :=
              hG'.continuous.measurable.comp (hmeas_w.norm.div_const _)
            refine (lintegral_ofReal_ne_top_iff_integrable hGf_meas0.aestronglyMeasurable
              (Eventually.of_forall fun _ ↦ hG'.nonneg _)).1 ?_
            change ∫⁻ t, ENNReal.ofReal (G (f_scaled t))
              ∂((volume.restrict (Ioo 0 x)).withDensity (fun t ↦ ENNReal.ofReal (dens t))) ≠ ∞
            rw [lintegral_withDensity_eq_lintegral_mul _ hdens_enn
              hGf_meas0.ennreal_ofReal]
            have hmeas_g3 : Measurable
                (fun t ↦ ENNReal.ofReal ((x - t) ^ (α - 1) * G (f_scaled t))) :=
              (((measurable_const.sub measurable_id).pow_const _).mul hGf_meas0).ennreal_ofReal
            have hle_lint :
                ∫⁻ t in Ioo 0 x, ENNReal.ofReal (dens t) * ENNReal.ofReal (G (f_scaled t)) ≤
                  ENNReal.ofReal (α * x ^ (-α)) *
                    ∫⁻ t in Ioo 0 x, ENNReal.ofReal ((x - t) ^ (α - 1) * G (f_scaled t)) := by
              rw [← lintegral_const_mul _ hmeas_g3]
              refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
              rw [← ENNReal.ofReal_mul (hdens_nonneg t ht), ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              dsimp [dens]; ring_nf; exact le_rfl
            exact (lt_of_le_of_lt hle_lint
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hlt_top))).ne
          exact hGf_int hfin_int
        rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
        exact le_top
    let K₂ : ℝ × ℝ → ℝ≥0∞ := fun p ↦
      if p.2 < p.1 then
        ENNReal.ofReal ((α / T ^ α) * (p.1 - p.2) ^ (α - 1) * G (|wf p.2| / (c / C₀)))
      else 0
    have hmeas_K₂ : Measurable K₂ := by
      refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
      exact Measurable.ennreal_ofReal
        ((measurable_const.mul ((measurable_fst.sub measurable_snd).pow_const _)).mul
          (hG'.continuous.measurable.comp (hmeas_w.norm.comp measurable_snd |>.div_const _)))
    let F_rhs : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (α / T ^ α) *
      ∫⁻ t in Ioo 0 x, ENNReal.ofReal ((x - t) ^ (α - 1) * G (|wf t| / (c / C₀)))
    let G_rhs : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ t, K₂ (x, t) ∂(intervalMeasure T)
    have hpoint' : ∀ᵐ x ∂(intervalMeasure T),
        ENNReal.ofReal (G (|rlIntegralLeft α 0 wf x| / c)) ≤ F_rhs x := hpoint
    have hstep_a : ∫⁻ x, ENNReal.ofReal (G (|rlIntegralLeft α 0 wf x| / c)) ∂(intervalMeasure T) ≤
        ∫⁻ x, F_rhs x ∂(intervalMeasure T) :=
      lintegral_mono_ae hpoint'
    have hstep_b : ∫⁻ x, F_rhs x ∂(intervalMeasure T) ≤
        ∫⁻ x, G_rhs x ∂(intervalMeasure T) := by
      rw [intervalMeasure_def]
      refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
      dsimp [F_rhs, G_rhs]
      have hmeas_g2 : Measurable
          (fun t ↦ ENNReal.ofReal ((x - t) ^ (α - 1) * G (|wf t| / (c / C₀)))) :=
        (((measurable_const.sub measurable_id).pow_const _).mul
          (hG'.continuous.measurable.comp (hmeas_w.norm.div_const _))).ennreal_ofReal
      rw [← lintegral_const_mul _ hmeas_g2, intervalMeasure_def]
      conv_lhs => rw [← lintegral_indicator measurableSet_Ioo]
      conv_rhs => rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_mono fun t ↦ ?_
      by_cases htx : t < x
      · by_cases ht0 : 0 < t
        · have hmem1 : t ∈ Ioo 0 x := ⟨ht0, htx⟩
          have hmem2 : t ∈ Ioc 0 T := ⟨ht0, htx.le.trans hx.2⟩
          simp only [hmem1, hmem2, indicator_of_mem, K₂, htx, ↓reduceIte]
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
        · have hnmem1 : t ∉ Ioo 0 x := fun hm ↦ ht0 hm.1
          have hnmem2 : t ∉ Ioc 0 T := fun hm ↦ ht0 hm.1
          simp [hnmem1, hnmem2]
      · have hnmem1 : t ∉ Ioo 0 x := fun hm ↦ htx hm.2
        simp [hnmem1, K₂]
    have hstep_c : ∫⁻ t, ∫⁻ x, K₂ (x, t) ∂(intervalMeasure T) ∂(intervalMeasure T) ≤
        ∫⁻ t, ENNReal.ofReal (G (|wf t| / (c / C₀))) ∂(intervalMeasure T) := by
      have hmeas_kern : ∀ t : ℝ, Measurable
          (fun x ↦ ENNReal.ofReal (if t < x then (α / T ^ α) * (x - t) ^ (α - 1) else 0)) :=
        fun t ↦ (Measurable.ite measurableSet_Ioi
          (measurable_const.mul ((measurable_id.sub_const t).pow_const _))
          measurable_const).ennreal_ofReal
      have hinner_t : ∀ t ∈ Ioc 0 T,
          ∫⁻ x, K₂ (x, t) ∂(intervalMeasure T) ≤ ENNReal.ofReal (G (|wf t| / (c / C₀))) := by
        intro t ht
        have hcongr_t : ∀ x, K₂ (x, t) =
            ENNReal.ofReal (if t < x then (α / T ^ α) * (x - t) ^ (α - 1) else 0) *
              ENNReal.ofReal (G (|wf t| / (c / C₀))) := by
          intro x; dsimp [K₂]; split_ifs with htx
          · rw [← ENNReal.ofReal_mul (by positivity)]
          · simp
        simp_rw [hcongr_t]
        rw [lintegral_mul_const _ (hmeas_kern t)]
        have hkern_le : ∫⁻ x,
            ENNReal.ofReal (if t < x then (α / T ^ α) * (x - t) ^ (α - 1) else 0)
              ∂(intervalMeasure T) ≤ 1 := by
          rw [intervalMeasure_def]
          have hmeas_k0 : Measurable
              (fun x ↦ ENNReal.ofReal (if t < x then (x - t) ^ (α - 1) / Real.Gamma α else 0)) :=
            (Measurable.ite measurableSet_Ioi
              (((measurable_id.sub_const t).pow_const _).div_const _)
              measurable_const).ennreal_ofReal
          have hk := lintegral_Ioc_rpow_sub_le hα0 ht.1.le ht.2
          have hmul : ∫⁻ x in Ioc 0 T,
              ENNReal.ofReal (if t < x then (α / T ^ α) * (x - t) ^ (α - 1) else 0) =
              ENNReal.ofReal (α * Real.Gamma α / T ^ α) *
                ∫⁻ x in Ioc 0 T,
                  ENNReal.ofReal (if t < x then (x - t) ^ (α - 1) / Real.Gamma α else 0) := by
            rw [← lintegral_const_mul _ hmeas_k0]
            refine setLIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
            split_ifs with htx
            · rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; field_simp [hGamma_pos.ne']
            · simp
          rw [hmul]
          refine (mul_le_mul_of_nonneg_left hk bot_le).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          have hprod1 : α * Real.Gamma α / T ^ α * C₀ = 1 := by
            dsimp [C₀]; rw [hGamma1]; field_simp [hα0.ne', hGamma_pos.ne', hT.ne']
          rw [hprod1, ENNReal.ofReal_one]
        exact (mul_le_mul_of_nonneg_right hkern_le bot_le).trans_eq (one_mul _)
      rw [intervalMeasure_def]
      exact setLIntegral_mono' measurableSet_Ioc hinner_t
    exact hstep_a.trans
      (hstep_b.trans ((lintegral_lintegral_swap hmeas_K₂.aemeasurable).trans_le hstep_c))
  have hnorm_bound : ∀ c : ℝ, C₀ * ‖w‖ < c →
      eLuxemburgNorm (toYoungFunction G) (rlIntegralLeft α 0 wf) (intervalMeasure T) ≤
        ENNReal.ofReal c := by
    intro c hc
    have hc_pos : 0 < c := lt_of_le_of_lt (mul_nonneg hC₀_pos.le (norm_nonneg w)) hc
    let cnn : ℝ≥0 := ⟨c, hc_pos.le⟩
    have hcC₀_pos : 0 < c / C₀ := div_pos hc_pos hC₀_pos
    let crnn : ℝ≥0 := ⟨c / C₀, hcC₀_pos.le⟩
    have hw_le_cr : eLuxemburgNorm (toYoungFunction G) wf (intervalMeasure T) ≤
        (crnn : ℝ≥0∞) := by
      have hw_lt : ‖w‖ < c / C₀ := (lt_div_iff₀ hC₀_pos).2 (by linarith)
      rw [OrliczSpace.norm_def, luxemburgNorm_def] at hw_lt
      have hne := OrliczSpace.eLuxemburgNorm_ne_top w
      have hle_to : (eLuxemburgNorm (toYoungFunction G) wf (intervalMeasure T)).toReal ≤
          (crnn : ℝ≥0).toReal := hw_lt.le
      exact (ENNReal.toReal_le_toReal hne ENNReal.coe_ne_top).1 hle_to
    have hw_lint := (eLuxemburgNorm_le_coe_iff hG'.isYoungFunction
      (OrliczSpace.aestronglyMeasurable w) hcC₀_pos).1 hw_le_cr
    have hrl_lint : ∫⁻ x, toYoungFunction G
        (‖rlIntegralLeft α 0 wf x‖₊ / cnn) ∂(intervalMeasure T) ≤ 1 := by
      have hcongr1 : (fun x ↦ toYoungFunction G (‖rlIntegralLeft α 0 wf x‖₊ / cnn)) =
          fun x ↦ ENNReal.ofReal (G (|rlIntegralLeft α 0 wf x| / c)) := by
        ext x; rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs]; rfl
      have hcongr2 : (fun t ↦ toYoungFunction G (‖wf t‖₊ / crnn)) =
          fun t ↦ ENNReal.ofReal (G (|wf t| / (c / C₀))) := by
        ext t; rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs]; rfl
      rw [hcongr1]
      refine (hmod_scale c hc_pos).trans ?_
      rwa [← hcongr2]
    have hcoe : (cnn : ℝ≥0∞) = ENNReal.ofReal c := ENNReal.ofReal_coe_nnreal.symm
    rw [← hcoe]
    exact (eLuxemburgNorm_le_coe_iff hG'.isYoungFunction hae_meas_rl hc_pos).2 hrl_lint
  have he_lt_top :
      eLuxemburgNorm (toYoungFunction G) (rlIntegralLeft α 0 wf) (intervalMeasure T) < ∞ :=
    lt_of_le_of_lt (hnorm_bound (C₀ * ‖w‖ + 1) (by linarith)) ENNReal.ofReal_lt_top
  refine ⟨memOrlicz_iff.2 ⟨hae_meas_rl, he_lt_top⟩, ?_⟩
  rw [luxemburgNorm_def]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hle := hnorm_bound (C₀ * ‖w‖ + ε) (by linarith)
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto

/-- For any `w ∈ OrliczSpace ℝ G (intervalMeasure T)`, the fractional integral kernel
`t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) • w t` is integrable on `(0, x)` for
`intervalMeasure T`-a.e. `x`. -/
theorem ae_riemannLiouvilleIntegrable {α T : ℝ} (hα0 : 0 < α) (hT : 0 < T)
    {G : ℝ → ℝ} [hG : Fact (IsNFunction G)] (w : OrliczSpace ℝ G (intervalMeasure T)) :
    ∀ᵐ x ∂(intervalMeasure T),
      IntegrableOn (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) • (w : ℝ → ℝ) t)
        (Ioo 0 x) volume := by
  simp_rw [smul_eq_mul]
  exact (ae_rlIntegrable_helper hα0 hT w).2

private lemma orliczSpace_eq_of_ae_Ioc {T : ℝ} {G : ℝ → ℝ} [hG : Fact (IsNFunction G)]
    {u v : OrliczSpace ℝ G (intervalMeasure T)}
    (h : ∀ᵐ x ∂(volume.restrict (Ioc 0 T)), (u : ℝ → ℝ) x = (v : ℝ → ℝ) x) :
    u = v := by
  apply OrliczSpace.ext
  have hae : ae (intervalMeasure T) = ae (volume.restrict (Ioc 0 T)) :=
    congrArg ae (intervalMeasure_def T)
  change ∀ᶠ x in ae (intervalMeasure T), (u : ℝ → ℝ) x = (v : ℝ → ℝ) x
  rw [hae]
  exact h

private lemma coeFn_toOrliczSpace_Ioc {T : ℝ} {G : ℝ → ℝ} [hG : Fact (IsNFunction G)]
    {f : ℝ → ℝ} (hf : MemOrlicz (toYoungFunction G) f (intervalMeasure T)) :
    (hf.toOrliczSpace f : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] f := by
  have h := OrliczSpace.coeFn_toOrliczSpace hf
  convert h using 1
  exact congrArg ae (intervalMeasure_def T).symm

private lemma coeFn_add_Ioc {T : ℝ} {G : ℝ → ℝ} [hG : Fact (IsNFunction G)]
    (a b : OrliczSpace ℝ G (intervalMeasure T)) :
    ((a + b : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)]
      (a : ℝ → ℝ) + (b : ℝ → ℝ) := by
  have h := OrliczSpace.coeFn_add a b
  convert h using 1
  exact congrArg ae (intervalMeasure_def T).symm

private lemma coeFn_smul_Ioc {T : ℝ} {G : ℝ → ℝ} [hG : Fact (IsNFunction G)]
    (c : ℝ) (a : OrliczSpace ℝ G (intervalMeasure T)) :
    ((c • a : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)]
      c • (a : ℝ → ℝ) := by
  have h := OrliczSpace.coeFn_smul c a
  convert h using 1
  exact congrArg ae (intervalMeasure_def T).symm

private lemma ae_rlIntegrable_Ioc {α T : ℝ} (hα0 : 0 < α) (hT : 0 < T)
    {G : ℝ → ℝ} [hG : Fact (IsNFunction G)] (w : OrliczSpace ℝ G (intervalMeasure T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)),
      IntegrableOn (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) • (w : ℝ → ℝ) t)
        (Ioo 0 x) volume := by
  have h := ae_riemannLiouvilleIntegrable hα0 hT w
  convert h using 1
  exact congrArg ae (intervalMeasure_def T).symm

/-- The left-sided Riemann–Liouville fractional integral as a continuous linear operator on
`OrliczSpace ℝ G (intervalMeasure T)` (`main.tex` Proposition 3.2). -/
noncomputable def rlIntegralLeftOrlicz {α T : ℝ} (hα0 : 0 < α) (hT : 0 < T)
    (G : ℝ → ℝ) [hG : Fact (IsNFunction G)] :
    OrliczSpace ℝ G (intervalMeasure T) →L[ℝ] OrliczSpace ℝ G (intervalMeasure T) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (memOrlicz_rlIntegralLeft hα0 hT w).1.toOrliczSpace _
      map_add' := fun u v ↦ by
        apply orliczSpace_eq_of_ae_Ioc
        set Iu := (memOrlicz_rlIntegralLeft hα0 hT u).1.toOrliczSpace _
        set Iv := (memOrlicz_rlIntegralLeft hα0 hT v).1.toOrliczSpace _
        set Iuv := (memOrlicz_rlIntegralLeft hα0 hT (u + v)).1.toOrliczSpace _
        have h_all : ∀ᵐ x ∂(volume.restrict (Ioc 0 T)), x ∈ Ioc 0 T →
            (Iuv : ℝ → ℝ) x = ((Iu + Iv : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) x := by
          filter_upwards [coeFn_toOrliczSpace_Ioc (memOrlicz_rlIntegralLeft hα0 hT (u + v)).1,
            coeFn_toOrliczSpace_Ioc (memOrlicz_rlIntegralLeft hα0 hT u).1,
            coeFn_toOrliczSpace_Ioc (memOrlicz_rlIntegralLeft hα0 hT v).1,
            coeFn_add_Ioc Iu Iv,
            ae_rlIntegrable_Ioc hα0 hT u,
            ae_rlIntegrable_Ioc hα0 hT v] with x h1 h2 h3 h4 hu_int hv_int hx
          rw [h1, h4, Pi.add_apply, h2, h3, rlIntegralLeft_def, rlIntegralLeft_def,
            rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_def,
            MeasureTheory.riemannLiouvilleIntegral_def,
            MeasureTheory.riemannLiouvilleIntegral_def]
          have hsub : Ioo 0 x ⊆ Ioc 0 T := fun t ht ↦ ⟨ht.1, ht.2.le.trans hx.2⟩
          have huv_ae :
              ((u + v : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 x)]
                (u : ℝ → ℝ) + (v : ℝ → ℝ) :=
            ae_restrict_of_ae_restrict_of_subset hsub (coeFn_add_Ioc u v)
          have hcongr :
              (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) •
                ((u + v : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) t)
              =ᵐ[volume.restrict (Ioo 0 x)]
              fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) • (u : ℝ → ℝ) t +
                ((x - t) ^ (α - 1) / Real.Gamma α) • (v : ℝ → ℝ) t := by
            filter_upwards [huv_ae] with t ht
            rw [ht, Pi.add_apply, smul_add]
          rw [integral_congr_ae hcongr, integral_add hu_int hv_int]
        exact (ae_restrict_mem measurableSet_Ioc).mp (h_all.mono fun _ h hx ↦ h hx)
      map_smul' := fun c w ↦ by
        apply orliczSpace_eq_of_ae_Ioc
        set Iw := (memOrlicz_rlIntegralLeft hα0 hT w).1.toOrliczSpace _
        set Icw := (memOrlicz_rlIntegralLeft hα0 hT (c • w)).1.toOrliczSpace _
        have h_all : ∀ᵐ x ∂(volume.restrict (Ioc 0 T)), x ∈ Ioc 0 T →
            (Icw : ℝ → ℝ) x =
              ((RingHom.id ℝ c • Iw : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) x := by
          filter_upwards [coeFn_toOrliczSpace_Ioc (memOrlicz_rlIntegralLeft hα0 hT (c • w)).1,
            coeFn_toOrliczSpace_Ioc (memOrlicz_rlIntegralLeft hα0 hT w).1,
            coeFn_smul_Ioc c Iw,
            ae_rlIntegrable_Ioc hα0 hT w] with x h1 h2 h3 hw_int hx
          rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, rlIntegralLeft_def, rlIntegralLeft_def,
            MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
          have hsub : Ioo 0 x ⊆ Ioc 0 T := fun t ht ↦ ⟨ht.1, ht.2.le.trans hx.2⟩
          have hcw_ae :
              ((c • w : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 x)]
                c • (w : ℝ → ℝ) :=
            ae_restrict_of_ae_restrict_of_subset hsub (coeFn_smul_Ioc c w)
          have hcongr :
              (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) •
                ((c • w : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) t)
              =ᵐ[volume.restrict (Ioo 0 x)]
              fun t ↦ c • (((x - t) ^ (α - 1) / Real.Gamma α) • (w : ℝ → ℝ) t) := by
            filter_upwards [hcw_ae] with t ht
            rw [ht, Pi.smul_apply, smul_comm]
          rw [integral_congr_ae hcongr, integral_smul]
        exact (ae_restrict_mem measurableSet_Ioc).mp (h_all.mono fun _ h hx ↦ h hx) }
    (T ^ α / Real.Gamma (α + 1))
    (fun w ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [OrliczSpace.norm_toOrliczSpace]
      exact (memOrlicz_rlIntegralLeft hα0 hT w).2)

/-- Definitional unfolding of `rlIntegralLeftOrlicz α T G w`. -/
lemma rlIntegralLeftOrlicz_apply {α T : ℝ} (hα0 : 0 < α) (hT : 0 < T)
    (G : ℝ → ℝ) [hG : Fact (IsNFunction G)] (w : OrliczSpace ℝ G (intervalMeasure T)) :
    rlIntegralLeftOrlicz hα0 hT G w = (memOrlicz_rlIntegralLeft hα0 hT w).1.toOrliczSpace _ := by
  rw [rlIntegralLeftOrlicz]
  rfl

/-- Almost-everywhere evaluation of `rlIntegralLeftOrlicz α T G w`. -/
theorem coeFn_rlIntegralLeftOrlicz {α T : ℝ} (hα0 : 0 < α) (hT : 0 < T)
    (G : ℝ → ℝ) [hG : Fact (IsNFunction G)] (w : OrliczSpace ℝ G (intervalMeasure T)) :
    (rlIntegralLeftOrlicz hα0 hT G w : ℝ → ℝ) =ᵐ[intervalMeasure T]
      rlIntegralLeft α 0 (w : ℝ → ℝ) :=
  OrliczSpace.coeFn_toOrliczSpace (memOrlicz_rlIntegralLeft hα0 hT w).1

/-- Operator norm bound for `rlIntegralLeftOrlicz α T G`. -/
theorem opNorm_rlIntegralLeftOrlicz_le {α T : ℝ} (hα0 : 0 < α) (hT : 0 < T)
    (G : ℝ → ℝ) [hG : Fact (IsNFunction G)] :
    ‖rlIntegralLeftOrlicz hα0 hT G‖ ≤ T ^ α / Real.Gamma (α + 1) := by
  refine ContinuousLinearMap.opNorm_le_bound (rlIntegralLeftOrlicz hα0 hT G)
    (div_nonneg (Real.rpow_nonneg hT.le _)
      (Real.Gamma_pos_of_pos (by linarith)).le) fun u ↦ ?_
  rw [rlIntegralLeftOrlicz_apply, OrliczSpace.norm_toOrliczSpace]
  exact (memOrlicz_rlIntegralLeft hα0 hT u).2

/-- **Proposition 3.2 — sharp linear Luxemburg norm estimate**:
`‖rlIntegralLeftOrlicz α T G w‖ ≤ (T ^ α / Real.Gamma (α + 1)) * ‖w‖`. -/
theorem norm_rlIntegralLeftOrlicz_le {α T : ℝ} (hα0 : 0 < α) (hT : 0 < T)
    (G : ℝ → ℝ) [hG : Fact (IsNFunction G)] (w : OrliczSpace ℝ G (intervalMeasure T)) :
    ‖rlIntegralLeftOrlicz hα0 hT G w‖ ≤ T ^ α / Real.Gamma (α + 1) * ‖w‖ :=
  (ContinuousLinearMap.le_opNorm (rlIntegralLeftOrlicz hα0 hT G) w).trans
    (mul_le_mul_of_nonneg_right (opNorm_rlIntegralLeftOrlicz_le hα0 hT G) (norm_nonneg w))

end FractionalBoundedness

end Papers.arxiv_2408_01842
