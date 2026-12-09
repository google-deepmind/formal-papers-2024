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

public import Papers.arxiv_2408_01842.FractionalIntegral
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Hölder Continuity, Pointwise Bounds, and Arzelà–Ascoli Compactness of $\mathbf{I}_{0^+}^\alpha$

This module formalizes Propositions 3.3, 3.4, and 3.5 of Kasmi, Azroul, and Shimi
(`arXiv:2408.01842v1`), establishing Hölder continuity on $[0, T]$, the pointwise / $L^\infty$
estimate, bounded linear continuity into $C([0, T], \mathbb{R})$, and relative compactness of
bounded images via the Arzelà–Ascoli theorem for the left-sided Riemann–Liouville fractional
integral $\mathbf{I}_{0^+}^\alpha : L^G(0, T) \to C([0, T], \mathbb{R})$, directly under
`HasScalingBounds G gMin gMax` (requiring no continuity of the $N$-function density $g$).

## Main declarations
- `Papers.arxiv_2408_01842.nComplement_le_max_rpow`: conjugate power growth bound
  `nComplement G s ≤ max s (s ^ (gMin / (gMin - 1))) * nComplement G 1`.
- `Papers.arxiv_2408_01842.holderContinuityConst` and
  `Papers.arxiv_2408_01842.abs_rlIntegralLeft_sub_le`: Hölder continuity of
  `rlIntegralLeft α 0 w` on `[0, T]` with sharp exponent `α - 1 / gMin` (Proposition 3.3).
- `Papers.arxiv_2408_01842.rlIntegralLeft_zero`: vanishing at the left endpoint `0`.
- `Papers.arxiv_2408_01842.supBoundConst` and `Papers.arxiv_2408_01842.abs_rlIntegralLeft_le`:
  pointwise bound `|rlIntegralLeft α 0 w x| ≤ supBoundConst α T G gMin * x ^ (α - 1 / gMin) * ‖w‖`
  (Proposition 3.4, eq. `(3.16)`).
- `Papers.arxiv_2408_01842.rlIntegralLeftCont`, `rlIntegralLeftCont_zero`, and
  `norm_rlIntegralLeftCont_le`: bounded linear operator
  `OrliczSpace ℝ G (intervalMeasure T) →L[ℝ] C(Icc (0 : ℝ) T, ℝ)`.
- `Papers.arxiv_2408_01842.isCompact_closure_image_ball_rlIntegralLeftCont`: relative compactness
  of images of bounded balls in `C(Icc (0 : ℝ) T, ℝ)` via Arzelà–Ascoli (Proposition 3.5).

## Source correspondence
- `main.tex` (`sec3`, lines 438–520): Propositions 3.3, 3.4, and 3.5.

## Formalization notes
- In `main.tex` line 409, equation `(3.13)` assumes $(x - \tau)^\alpha < x - \tau$ for all
  $x \in [0, T]$ and $\tau \in [0, x]$ and applies $\overline{G}((t_2 - \tau)^{\alpha - 1}) \le
  \overline{G}(1)(t_2 - \tau)^{\alpha - 1}$ in lines 450–451 and 496, which reverses convexity
  when $t_2 - \tau < 1$. We replace `(3.13)` by the sharp integrability condition `1 < α * gMin`
  ensuring $(x - \tau)^{\alpha - 1} \in L^{\overline{G}}(0, T)$ and obtain Hölder exponent
  `α - 1 / gMin` (which approaches $\alpha / g^+$ only as $g^- \to \infty$).
- All results below assume only `IsNFunction G` and `HasScalingBounds G gMin gMax`, which is
  equivalent to `(2.7)` for any Section 2.1 right-continuous increasing generator
  `IsRightContNFunctionDeriv g` (`Preliminaries.lean`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2408_01842

section ConjugateGrowth

/-- Conjugate power growth bound under scaling bounds: for any $N$-function `G` with
`HasScalingBounds G gMin gMax` and `1 < gMin ≤ gMax`, the conjugate $N$-function satisfies
`nComplement G s ≤ max s (s ^ (gMin / (gMin - 1))) * nComplement G 1` for all `s ≥ 0`. -/
theorem nComplement_le_max_rpow {G : ℝ → ℝ} (hG : IsNFunction G) {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    {s : ℝ} (hs0 : 0 ≤ s) :
    nComplement G s ≤ max s (s ^ (gMin / (gMin - 1))) * nComplement G 1 := by
  have hnonneg1 := hG.nComplement.nonneg 1
  rcases le_total s 1 with hs1 | hs1
  · have h1 := nFunction_mul_le_of_le_one hG.nComplement hs0 hs1 zero_le_one
    rw [one_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg1)
  · have hsc_c := hsc.hasScalingBounds_nComplement hG hgMin1 hgMinMax
    have hq_le : gMax / (gMax - 1) ≤ gMin / (gMin - 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have h1 := ((hasScalingBounds_iff.1 hsc_c) 1 zero_le_one s hs0).2
    rw [one_mul, simonenkoUpper_of_one_le hq_le hs1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg1)

end ConjugateGrowth

section FractionalHolderAndSup

private noncomputable def auxA₁ (α T : ℝ) (G : ℝ → ℝ) (gMin : ℝ) : ℝ :=
  let qMax := gMin / (gMin - 1)
  let p₁ := (α - 1) * qMax + 1
  nComplement G 1 * (T ^ (α - p₁) / α + 1 / p₁)

private noncomputable def auxA₂ (α T : ℝ) (G : ℝ → ℝ) (gMin : ℝ) : ℝ :=
  let qMax := gMin / (gMin - 1)
  let p₁ := (α - 1) * qMax + 1
  nComplement G 1 * (T ^ (α - p₁) / (1 - α) + 1 / ((2 - α) * qMax - 1))

private noncomputable def auxC₁ (α T : ℝ) (G : ℝ → ℝ) (gMin : ℝ) : ℝ :=
  let qMax := gMin / (gMin - 1)
  let p₁ := (α - 1) * qMax + 1
  let A₁ := auxA₁ α T G gMin
  2 * (max 1 (A₁ * T ^ p₁)) ^ (1 / gMin) * A₁ ^ (1 / qMax)

private noncomputable def auxC₂ (α T : ℝ) (G : ℝ → ℝ) (gMin : ℝ) : ℝ :=
  let qMax := gMin / (gMin - 1)
  let p₁ := (α - 1) * qMax + 1
  let A₂ := auxA₂ α T G gMin
  2 * (max 1 (A₂ * T ^ p₁)) ^ (1 / gMin) * A₂ ^ (1 / qMax)

private lemma exponent_facts {α gMin : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hgMin1 : 1 < gMin)
    (hαg : 1 < α * gMin) :
    let qMax := gMin / (gMin - 1)
    let p₁ := (α - 1) * qMax + 1
    1 < qMax ∧ 0 < p₁ ∧ 0 < α - p₁ ∧ 0 < (2 - α) * qMax - 1 ∧
      p₁ / qMax = α - 1 / gMin ∧ 1 / qMax = (gMin - 1) / gMin := by
  have hg1 : 0 < gMin - 1 := by linarith
  have hg0 : gMin ≠ 0 := by linarith
  have hq : 1 < gMin / (gMin - 1) := by rw [lt_div_iff₀ hg1]; linarith
  have hp₁ : 0 < (α - 1) * (gMin / (gMin - 1)) + 1 := by
    rw [show (α - 1) * (gMin / (gMin - 1)) + 1 = (α * gMin - 1) / (gMin - 1) by
      field_simp [hg1.ne']; ring]
    exact div_pos (by linarith) hg1
  have hαp : 0 < α - ((α - 1) * (gMin / (gMin - 1)) + 1) := by
    rw [show α - ((α - 1) * (gMin / (gMin - 1)) + 1) = (1 - α) / (gMin - 1) by
      field_simp [hg1.ne']; ring]
    exact div_pos (by linarith) hg1
  refine ⟨hq, hp₁, hαp, by nlinarith, ?_, ?_⟩ <;> field_simp [hg0, hg1.ne'] ; ring

private lemma auxConsts_pos {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {G : ℝ → ℝ} (hG : IsNFunction G) {gMin : ℝ} (hgMin1 : 1 < gMin)
    (hαg : 1 < α * gMin) :
    0 < auxA₁ α T G gMin ∧ 0 < auxA₂ α T G gMin ∧
      0 < auxC₁ α T G gMin ∧ 0 < auxC₂ α T G gMin := by
  obtain ⟨_, hp₁, _, hp₂, _, _⟩ := exponent_facts hα0 hα1 hgMin1 hαg
  have hcG1 : 0 < nComplement G 1 :=
    hG.nComplement.pos_of_ne_zero one_ne_zero
  have hA₁ : 0 < auxA₁ α T G gMin := by
    dsimp [auxA₁]; exact mul_pos hcG1
      (add_pos (div_pos (Real.rpow_pos_of_pos hT _) hα0) (div_pos (zero_lt_one : (0 : ℝ) < 1) hp₁))
  have hA₂ : 0 < auxA₂ α T G gMin := by
    dsimp [auxA₂]; exact mul_pos hcG1
      (add_pos (div_pos (Real.rpow_pos_of_pos hT _) (by linarith))
        (div_pos (zero_lt_one : (0 : ℝ) < 1) hp₂))
  have hB₁ : 0 < max (1 : ℝ) (auxA₁ α T G gMin * T ^ ((α - 1) * (gMin / (gMin - 1)) + 1)) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB₂ : 0 < max (1 : ℝ) (auxA₂ α T G gMin * T ^ ((α - 1) * (gMin / (gMin - 1)) + 1)) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨hA₁, hA₂, ?_, ?_⟩ <;> dsimp [auxC₁, auxC₂] <;> positivity

private lemma integrableOn_Ioo_sub_rpow {a b γ : ℝ} (hγ : -1 < γ) :
    IntegrableOn (fun τ : ℝ ↦ (b - τ) ^ γ) (Ioo a b) volume := by
  have hβ : 0 < γ + 1 := by linarith
  have hGamma := Real.Gamma_pos_of_pos hβ
  have hc := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) hβ
    (continuousOn_const (c := Real.Gamma (γ + 1)) (s := Icc a b))
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hc
  refine hc.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioo
  simp only [add_sub_cancel_right, smul_eq_mul]; exact div_mul_cancel₀ _ hGamma.ne'

private lemma integral_Ioo_sub_rpow {a b γ : ℝ} (hab : a ≤ b) (hγ : -1 < γ) :
    ∫ τ in Ioo a b, (b - τ) ^ γ = (b - a) ^ (γ + 1) / (γ + 1) := by
  have hβ : 0 < γ + 1 := by linarith
  have hGamma := Real.Gamma_pos_of_pos hβ
  have h1 := MeasureTheory.riemannLiouvilleIntegral_const hβ hab (1 : ℝ)
  rw [MeasureTheory.riemannLiouvilleIntegral_def, Real.Gamma_add_one hβ.ne'] at h1
  simp only [add_sub_cancel_right, smul_eq_mul, mul_one] at h1
  rw [integral_div, div_eq_div_iff hGamma.ne' (mul_ne_zero hβ.ne' hGamma.ne')] at h1
  exact (eq_div_iff hβ.ne').2 (mul_right_cancel₀ hGamma.ne' (by linarith))

private lemma integral_Ioo_sub_rpow_of_lt_neg_one {t₁ δ γ : ℝ} (hδ : 0 < δ) (hδt : δ < t₁)
    (hγ : γ < -1) :
    IntegrableOn (fun τ : ℝ ↦ (t₁ - τ) ^ γ) (Ioo 0 (t₁ - δ)) volume ∧
      ∫ τ in Ioo 0 (t₁ - δ), (t₁ - τ) ^ γ ≤ δ ^ (γ + 1) / (-(γ + 1)) := by
  have hγ1 : 0 < -(γ + 1) := by linarith
  have hcont : ContinuousOn (fun τ : ℝ ↦ (t₁ - τ) ^ γ) (uIcc 0 (t₁ - δ)) := by
    rw [uIcc_of_le (by linarith)]
    exact (continuous_const.sub continuous_id).continuousOn.rpow_const
      fun τ hτ ↦ Or.inl (by dsimp; linarith [hτ.2])
  have hint_ivl : IntervalIntegrable (fun τ : ℝ ↦ (t₁ - τ) ^ γ) volume 0 (t₁ - δ) :=
    hcont.intervalIntegrable
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) (t₁ - δ),
      HasDerivAt (fun s : ℝ ↦ (t₁ - s) ^ (γ + 1) / (-(γ + 1))) ((t₁ - τ) ^ γ) τ := by
    intro τ hτ; rw [uIcc_of_le (by linarith)] at hτ
    refine (((hasDerivAt_id τ).const_sub t₁).rpow_const (p := γ + 1)
      (Or.inl (by linarith [hτ.2] : t₁ - τ ≠ 0))).div_const (-(γ + 1)) |>.congr_deriv ?_
    simp only [add_sub_cancel_right, id_eq]
    rw [neg_one_mul, mul_div_cancel_left₀ _ hγ1.ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ivl
  rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo,
    show t₁ - (t₁ - δ) = δ by ring, sub_zero] at hftc
  have hftc' : ∫ τ in Ioo 0 (t₁ - δ), (t₁ - τ) ^ γ =
      δ ^ (γ + 1) / -(γ + 1) - t₁ ^ (γ + 1) / -(γ + 1) := hftc
  have hnonneg : 0 ≤ t₁ ^ (γ + 1) / -(γ + 1) :=
    div_nonneg (Real.rpow_nonneg (by linarith) _) hγ1.le
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).1 hint_ivl, by linarith⟩

private lemma integral_Ioo_split {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf1 : IntegrableOn f (Ioo a b) volume) (hf2 : IntegrableOn f (Ioo b c) volume) :
    IntegrableOn f (Ioo a c) volume ∧
      ∫ τ in Ioo a c, f τ = (∫ τ in Ioo a b, f τ) + (∫ τ in Ioo b c, f τ) := by
  have h1 : IntegrableOn f (Ioc a b) volume := by
    rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have h2 : IntegrableOn f (Ioc b c) volume := by
    rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hunion : IntegrableOn f (Ioc a c) volume := by
    rw [← Ioc_union_Ioc_eq_Ioc hab hbc]; exact h1.union h2
  refine ⟨by rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc], ?_⟩
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← Ioc_union_Ioc_eq_Ioc hab hbc]
  exact setIntegral_union
    (Set.disjoint_left.2 fun x hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1) measurableSet_Ioc h1 h2

private lemma pairing_indicator_le {T : ℝ} {G : ℝ → ℝ} [hG : Fact (IsNFunction G)]
    {gMin gMax : ℝ} (hsc : HasScalingBounds G gMin gMax)
    (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    {J : Set ℝ} (hJ : MeasurableSet J) (hJ_sub : J ⊆ Ioc 0 T)
    {k : ℝ → ℝ} (hk_meas : Measurable k) {M B : ℝ} (hM0 : 0 ≤ M) (hMB : M ≤ B) (hB1 : 1 ≤ B)
    (hint_c : IntegrableOn (fun τ ↦ nComplement G (|k τ|)) J volume)
    (hint_le : ∫ τ in J, nComplement G (|k τ|) ≤ M)
    (w : OrliczSpace ℝ G (intervalMeasure T)) :
    IntegrableOn (fun τ ↦ k τ * (w : ℝ → ℝ) τ) J volume ∧
      |∫ τ in J, k τ * (w : ℝ → ℝ) τ| ≤
        2 * B ^ (1 / gMin) * M ^ ((gMin - 1) / gMin) * ‖w‖ := by
  have hG' := hG.out
  have hsc_c := hsc.hasScalingBounds_nComplement hG' hgMin1 hgMinMax
  set qMin := gMax / (gMax - 1)
  set qMax := gMin / (gMin - 1)
  have hqMin_pos : 0 < qMin := div_pos (by linarith) (by linarith)
  have hqMax1 : 1 < qMax := by dsimp [qMax]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hqMinMax : qMin ≤ qMax := by
    dsimp [qMin, qMax]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hqMax_inv : 1 / qMax = (gMin - 1) / gMin := by
    dsimp [qMax]; field_simp [show gMin ≠ 0 by linarith, show gMin - 1 ≠ 0 by linarith]
  have h_one_sub : 1 - 1 / qMax = 1 / gMin := by
    rw [hqMax_inv]; field_simp [show gMin ≠ 0 by linarith]; ring
  have hscale_pt : ∀ (c : ℝ), 0 < c → ∀ τ : ℝ,
      nComplement G (|k τ| / c) ≤
        (if 1 ≤ c then c⁻¹ else (c⁻¹) ^ qMax) * nComplement G (|k τ|) := by
    intro c hc τ; rw [div_eq_mul_inv]
    refine ((hasScalingBounds_iff.1 hsc_c) |k τ| (abs_nonneg _) c⁻¹
      (inv_nonneg.2 hc.le)).2.trans (mul_le_mul_of_nonneg_right ?_ (hG'.nComplement.nonneg _))
    split_ifs with hc1
    · have hinv1 := inv_le_one_of_one_le₀ hc1
      rw [simonenkoUpper_of_le_one hqMin_pos hqMinMax (inv_nonneg.2 hc.le) hinv1]
      exact Real.rpow_le_self_of_le_one (inv_nonneg.2 hc.le) hinv1
        (by dsimp [qMin]; rw [le_div_iff₀ (by linarith)]; linarith)
    · push Not at hc1
      rw [simonenkoUpper_of_one_le hqMinMax ((one_le_inv₀ hc).2 hc1.le)]
  let f : ℝ → ℝ := J.indicator k
  have hf_meas : Measurable f := hk_meas.indicator hJ
  have h_eLux_le : ∀ c : ℝ, 0 < c → (if 1 ≤ c then c⁻¹ else (c⁻¹) ^ qMax) * M ≤ 1 →
      eLuxemburgNorm (toYoungFunction (nComplement G)) f (intervalMeasure T) ≤
        ENNReal.ofReal c := by
    intro c hc hγM
    let cnn : ℝ≥0 := ⟨c, hc.le⟩
    have hcnn : (cnn : ℝ≥0∞) = ENNReal.ofReal c := ENNReal.ofReal_coe_nnreal.symm
    rw [← hcnn]
    refine (eLuxemburgNorm_le_coe_iff hG'.nComplement.isYoungFunction
      hf_meas.aestronglyMeasurable hc).2 ?_
    have hcongr : (fun τ ↦ toYoungFunction (nComplement G) (‖f τ‖₊ / cnn)) =
        J.indicator (fun τ ↦ ENNReal.ofReal (nComplement G (|k τ| / c))) := by
      ext τ; by_cases hτ : τ ∈ J
      · simp only [f, hτ, indicator_of_mem, toYoungFunction_apply, NNReal.coe_div, coe_nnNorm,
          Real.norm_eq_abs]; rfl
      · simp [f, hτ, toYoungFunction_apply, hG'.nComplement.map_zero]
    rw [hcongr, intervalMeasure_def, lintegral_indicator hJ,
      Measure.restrict_restrict hJ, inter_eq_left.2 hJ_sub]
    set γ := if 1 ≤ c then c⁻¹ else (c⁻¹) ^ qMax
    have hγ0 : 0 ≤ γ := by dsimp [γ]; split_ifs <;> positivity
    refine (setLIntegral_mono' hJ fun τ _ ↦ ENNReal.ofReal_le_ofReal (hscale_pt c hc τ)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_c.const_mul γ)
      (Eventually.of_forall fun _ ↦ mul_nonneg hγ0 (hG'.nComplement.nonneg _)),
      integral_const_mul]
    exact (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left hint_le hγ0).trans hγM)).trans_eq ENNReal.ofReal_one
  have hf_mem : MemOrlicz (toYoungFunction (nComplement G)) f (intervalMeasure T) := by
    refine memOrlicz_iff.2 ⟨hf_meas.aestronglyMeasurable, ?_⟩
    have hM1 : 0 < M + 1 := by linarith
    refine lt_of_le_of_lt (h_eLux_le (M + 1) hM1 ?_) ENNReal.ofReal_lt_top
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : 1 ≤ M + 1) h), inv_mul_le_iff₀ hM1]
    linarith
  set v : OrliczSpace ℝ (nComplement G) (intervalMeasure T) := hf_mem.toOrliczSpace f
  have hv_norm : ‖v‖ ≤ B ^ (1 / gMin) * M ^ ((gMin - 1) / gMin) := by
    rw [OrliczSpace.norm_toOrliczSpace, luxemburgNorm_def, ← hqMax_inv]
    rcases eq_or_lt_of_le hM0 with rfl | hM_pos
    · have h0 : eLuxemburgNorm (toYoungFunction (nComplement G)) f (intervalMeasure T) = 0 :=
        le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦
          (h_eLux_le (ε : ℝ) (NNReal.coe_pos.2 hε) (by simp)).trans (by simp)) bot_le
      rw [h0, Real.zero_rpow (by positivity), mul_zero, ENNReal.toReal_zero]
    · rcases le_total M 1 with hM1 | hM1
      · set c := M ^ (1 / qMax)
        have hc : 0 < c := Real.rpow_pos_of_pos hM_pos _
        have hc1 : c ≤ 1 := Real.rpow_le_one hM0 hM1 (by positivity)
        have hγM : (if 1 ≤ c then c⁻¹ else (c⁻¹) ^ qMax) * M ≤ 1 := by
          rcases eq_or_lt_of_le hc1 with hc_eq | hc_lt
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc_eq.ge h), hc_eq, inv_one, one_mul]
            exact hM1
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 hc_lt))]
            dsimp [c]; rw [← Real.rpow_neg hM0, ← Real.rpow_mul hM0, neg_mul,
              one_div_mul_cancel (by linarith : qMax ≠ 0), Real.rpow_neg_one,
              inv_mul_cancel₀ hM_pos.ne']
        have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h_eLux_le c hc hγM)
        rw [ENNReal.toReal_ofReal hc.le] at hle
        exact hle.trans (by
          simpa [c] using mul_le_mul_of_nonneg_right
            (Real.one_le_rpow hB1 (by positivity)) hc.le)
      · have hγM : (if 1 ≤ M then M⁻¹ else (M⁻¹) ^ qMax) * M ≤ 1 := by
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hM1 h), inv_mul_cancel₀ hM_pos.ne']
        have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h_eLux_le M hM_pos hγM)
        rw [ENNReal.toReal_ofReal hM0] at hle
        refine hle.trans ?_
        conv_lhs =>
          rw [show M = M ^ (1 / gMin) * M ^ (1 / qMax) by
            rw [← Real.rpow_add hM_pos, ← h_one_sub, sub_add_cancel, Real.rpow_one]]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hM0 hMB (show (0 : ℝ) ≤ 1 / gMin by positivity))
          (Real.rpow_nonneg hM0 _)
  have hcongr_inner : (fun τ ↦ inner ℝ ((w : ℝ → ℝ) τ) ((v : ℝ → ℝ) τ)) =ᵐ[intervalMeasure T]
      J.indicator (fun τ ↦ k τ * (w : ℝ → ℝ) τ) := by
    filter_upwards [OrliczSpace.coeFn_toOrliczSpace hf_mem] with τ hτ
    rw [hτ, RCLike.inner_apply, conj_trivial]; by_cases hmem : τ ∈ J <;> simp [f, hmem]
  have h_eq_int : ∫ τ, inner ℝ ((w : ℝ → ℝ) τ) ((v : ℝ → ℝ) τ) ∂(intervalMeasure T) =
      ∫ τ in J, k τ * (w : ℝ → ℝ) τ := by
    calc ∫ τ, inner ℝ ((w : ℝ → ℝ) τ) ((v : ℝ → ℝ) τ) ∂(intervalMeasure T)
        = ∫ τ, J.indicator (fun τ ↦ k τ * (w : ℝ → ℝ) τ) τ ∂(intervalMeasure T) :=
          integral_congr_ae hcongr_inner
      _ = ∫ τ in Ioc 0 T, J.indicator (fun τ ↦ k τ * (w : ℝ → ℝ) τ) τ := rfl
      _ = ∫ τ in J, k τ * (w : ℝ → ℝ) τ := by
          rw [setIntegral_indicator hJ, inter_eq_right.2 hJ_sub]
  have hbd_J : |∫ τ in J, k τ * (w : ℝ → ℝ) τ| ≤ 2 * ‖w‖ * ‖v‖ := by
    rw [← h_eq_int]; exact OrliczSpace.abs_integral_inner_le w v
  refine ⟨?_, hbd_J.trans ?_⟩
  · have h_ind_int : IntegrableOn (J.indicator (fun τ ↦ k τ * (w : ℝ → ℝ) τ)) (Ioc 0 T) volume :=
      (OrliczSpace.integrable_inner w v).congr hcongr_inner
    rwa [integrableOn_indicator_iff hJ.nullMeasurableSet, inter_eq_left.2 hJ_sub] at h_ind_int
  · calc 2 * ‖w‖ * ‖v‖ = 2 * ‖v‖ * ‖w‖ := by ring
      _ ≤ 2 * (B ^ (1 / gMin) * M ^ ((gMin - 1) / gMin)) * ‖w‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hv_norm zero_le_two) (norm_nonneg w)
      _ = 2 * B ^ (1 / gMin) * M ^ ((gMin - 1) / gMin) * ‖w‖ := by ring

private lemma pairing_Ioo_rpow_bound {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {G : ℝ → ℝ} [hG : Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (w : OrliczSpace ℝ G (intervalMeasure T))
    {a b δ A : ℝ} (ha : 0 ≤ a) (hbT : b ≤ T) (hδ0 : 0 ≤ δ) (hδT : δ ≤ T) (hA : 0 < A)
    {k : ℝ → ℝ} (hk_meas : Measurable k)
    (hint_c : IntegrableOn (fun τ ↦ nComplement G (|k τ|)) (Ioo a b) volume)
    (hint_le : ∫ τ in Ioo a b, nComplement G (|k τ|) ≤
      A * δ ^ ((α - 1) * (gMin / (gMin - 1)) + 1)) :
    IntegrableOn (fun τ ↦ k τ * (w : ℝ → ℝ) τ) (Ioo a b) volume ∧
      |∫ τ in Ioo a b, k τ * (w : ℝ → ℝ) τ| ≤
        let qMax := gMin / (gMin - 1)
        let p₁ := (α - 1) * qMax + 1
        (2 * (max 1 (A * T ^ p₁)) ^ (1 / gMin) * A ^ (1 / qMax)) * ‖w‖ *
          δ ^ (α - 1 / gMin) := by
  obtain ⟨_, hp₁_pos, _, _, hp₁_div, hqMax_inv⟩ := exponent_facts hα0 hα1 hgMin1 hαg
  set qMax := gMin / (gMin - 1)
  set p₁ := (α - 1) * qMax + 1
  have hMB : A * δ ^ p₁ ≤ max 1 (A * T ^ p₁) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ0 hδT hp₁_pos.le) hA.le).trans
      (le_max_right _ _)
  obtain ⟨hint_w, hbd⟩ := pairing_indicator_le hsc hgMin1 hgMinMax measurableSet_Ioo
    (fun τ hτ ↦ ⟨lt_of_le_of_lt ha hτ.1, hτ.2.le.trans hbT⟩)
    hk_meas (mul_nonneg hA.le (Real.rpow_nonneg hδ0 _)) hMB (le_max_left _ _) hint_c hint_le w
  refine ⟨hint_w, hbd.trans ?_⟩
  rw [← hqMax_inv, Real.mul_rpow hA.le (Real.rpow_nonneg hδ0 _),
    ← Real.rpow_mul hδ0, mul_one_div, hp₁_div]
  exact le_of_eq (by ring)

/-- Explicit positive Hölder constant for $\mathbf{I}_{0^+}^\alpha : L^G(0, T) \to C([0, T])$
under `1 < α * gMin` (`main.tex` Proposition 3.3). -/
noncomputable def holderContinuityConst (α T : ℝ) (G : ℝ → ℝ) (gMin : ℝ) : ℝ :=
  (2 * auxC₁ α T G gMin + auxC₂ α T G gMin) / Real.Gamma α

/-- Positivity of `holderContinuityConst α T G gMin` under `1 < α * gMin`. -/
theorem holderContinuityConst_pos {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {G : ℝ → ℝ} (hG : IsNFunction G) {gMin : ℝ} (hgMin1 : 1 < gMin)
    (hαg : 1 < α * gMin) :
    0 < holderContinuityConst α T G gMin := by
  obtain ⟨_, _, hC₁, hC₂⟩ := auxConsts_pos hα0 hα1 hT hG hgMin1 hαg
  have hGamma := Real.Gamma_pos_of_pos hα0
  dsimp [holderContinuityConst]; positivity

private lemma bound_Ioo_dominated_piece {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {G : ℝ → ℝ} [hG : Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (w : OrliczSpace ℝ G (intervalMeasure T))
    {a b δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hba_δ : b - a ≤ δ) (hδT : δ ≤ T)
    {k : ℝ → ℝ} (hk_meas : Measurable k)
    (hk_dom : ∀ τ ∈ Ioo a b, |k τ| ≤ (b - τ) ^ (α - 1)) :
    IntegrableOn (fun τ ↦ k τ * (w : ℝ → ℝ) τ) (Ioo a b) volume ∧
      |∫ τ in Ioo a b, k τ * (w : ℝ → ℝ) τ| ≤
        auxC₁ α T G gMin * ‖w‖ * δ ^ (α - 1 / gMin) := by
  have hG' := hG.out
  obtain ⟨_, hp₁_pos, hα_sub_p₁, _, _, _⟩ := exponent_facts hα0 hα1 hgMin1 hαg
  obtain ⟨hA₁_pos, _, _, _⟩ := auxConsts_pos hα0 hα1 hT hG' hgMin1 hαg
  set qMax := gMin / (gMin - 1)
  set p₁ := (α - 1) * qMax + 1
  set cG1 := nComplement G 1
  have hcG1_pos : 0 < cG1 := hG'.nComplement.pos_of_ne_zero one_ne_zero
  have hδ0 : 0 ≤ δ := (sub_nonneg.2 hab).trans hba_δ
  have hint1 := integrableOn_Ioo_sub_rpow (a := a) (b := b) (γ := α - 1) (by linarith)
  have hint2 := integrableOn_Ioo_sub_rpow (a := a) (b := b) (γ := (α - 1) * qMax) (by linarith)
  have hdom := (hint1.add hint2).const_mul cG1
  have hpt : ∀ τ ∈ Ioo a b, nComplement G |k τ| ≤
      cG1 * ((b - τ) ^ (α - 1) + (b - τ) ^ ((α - 1) * qMax)) := by
    intro τ hτ
    have hmon := hG'.nComplement.strictMonoOn_Ici.monotoneOn
      (abs_nonneg _) (Real.rpow_nonneg (sub_nonneg.2 hτ.2.le) _) (hk_dom τ hτ)
    have hgr := nComplement_le_max_rpow hG' hsc hgMin1 hgMinMax
      (Real.rpow_nonneg (sub_nonneg.2 hτ.2.le) (α - 1))
    rw [← Real.rpow_mul (sub_nonneg.2 hτ.2.le)] at hgr
    have hmax_le : max ((b - τ) ^ (α - 1)) ((b - τ) ^ ((α - 1) * qMax)) ≤
        (b - τ) ^ (α - 1) + (b - τ) ^ ((α - 1) * qMax) :=
      max_le (le_add_of_nonneg_right (Real.rpow_nonneg (sub_nonneg.2 hτ.2.le) _))
        (le_add_of_nonneg_left (Real.rpow_nonneg (sub_nonneg.2 hτ.2.le) _))
    exact hmon.trans (hgr.trans ((mul_le_mul_of_nonneg_right hmax_le hcG1_pos.le).trans_eq
      (mul_comm _ _)))
  have hint_c : IntegrableOn (fun τ ↦ nComplement G |k τ|) (Ioo a b) volume :=
    hdom.mono' ((hG'.nComplement.continuous.measurable.comp hk_meas.norm).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ by
        rw [Real.norm_of_nonneg (hG'.nComplement.nonneg _)]; exact hpt τ hτ)
  have hint_le : ∫ τ in Ioo a b, nComplement G |k τ| ≤ auxA₁ α T G gMin * δ ^ p₁ := by
    have hmono := integral_mono_ae hint_c hdom (ae_restrict_of_forall_mem measurableSet_Ioo hpt)
    rw [integral_const_mul] at hmono
    have hsum : ∫ τ in Ioo a b, ((b - τ) ^ (α - 1) + (b - τ) ^ ((α - 1) * qMax)) =
        (b - a) ^ α / α + (b - a) ^ p₁ / p₁ := by
      rw [integral_add hint1 hint2, integral_Ioo_sub_rpow hab (by linarith),
        integral_Ioo_sub_rpow hab (by linarith), show α - 1 + 1 = α by ring]
    rw [show (∫ τ in Ioo a b, ((fun τ ↦ (b - τ) ^ (α - 1)) +
        fun τ ↦ (b - τ) ^ ((α - 1) * qMax)) τ) =
        ∫ τ in Ioo a b, ((b - τ) ^ (α - 1) + (b - τ) ^ ((α - 1) * qMax)) from rfl,
      hsum] at hmono
    have hlen_le : (b - a) ^ α / α + (b - a) ^ p₁ / p₁ ≤ δ ^ α / α + δ ^ p₁ / p₁ :=
      add_le_add
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow (sub_nonneg.2 hab) hba_δ hα0.le) hα0.le)
        (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (sub_nonneg.2 hab) hba_δ hp₁_pos.le) hp₁_pos.le)
    have hδα_le : δ ^ α ≤ T ^ (α - p₁) * δ ^ p₁ := by
      rw [show δ ^ α = δ ^ (α - p₁) * δ ^ p₁ by
        rw [← Real.rpow_add_of_nonneg hδ0 hα_sub_p₁.le hp₁_pos.le]; ring_nf]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hδ0 hδT hα_sub_p₁.le) (Real.rpow_nonneg hδ0 _)
    refine hmono.trans ((mul_le_mul_of_nonneg_left hlen_le hcG1_pos.le).trans ?_)
    dsimp [auxA₁]; rw [mul_assoc cG1]
    refine mul_le_mul_of_nonneg_left ?_ hcG1_pos.le
    have hdiv : δ ^ α / α ≤ T ^ (α - p₁) / α * δ ^ p₁ := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hδα_le hα0.le
    have hdiv2 : δ ^ p₁ / p₁ = 1 / p₁ * δ ^ p₁ := by ring
    linarith
  exact pairing_Ioo_rpow_bound hα0 hα1 hsc hgMin1 hgMinMax hαg w
    ha hbT hδ0 hδT hA₁_pos hk_meas hint_c hint_le

private lemma bound_Ioo_diff_far_piece {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {G : ℝ → ℝ} [hG : Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (w : OrliczSpace ℝ G (intervalMeasure T))
    {t₁ t₂ : ℝ} (ht₂T : t₂ ≤ T) (hδ : 0 < t₂ - t₁) (hδt : t₂ - t₁ < t₁) :
    IntegrableOn (fun τ ↦ ((t₁ - τ) ^ (α - 1) - (t₂ - τ) ^ (α - 1)) * (w : ℝ → ℝ) τ)
        (Ioo 0 (t₁ - (t₂ - t₁))) volume ∧
      |∫ τ in Ioo 0 (t₁ - (t₂ - t₁)),
        ((t₁ - τ) ^ (α - 1) - (t₂ - τ) ^ (α - 1)) * (w : ℝ → ℝ) τ| ≤
        auxC₂ α T G gMin * ‖w‖ * (t₂ - t₁) ^ (α - 1 / gMin) := by
  have hG' := hG.out
  obtain ⟨_, _, hα_sub_p₁, _, _, _⟩ := exponent_facts hα0 hα1 hgMin1 hαg
  obtain ⟨_, hA₂_pos, _, _⟩ := auxConsts_pos hα0 hα1 hT hG' hgMin1 hαg
  set δ := t₂ - t₁
  set qMax := gMin / (gMin - 1)
  set p₁ := (α - 1) * qMax + 1
  set γ := (α - 2) * qMax
  set cG1 := nComplement G 1
  have hcG1_pos : 0 < cG1 := hG'.nComplement.pos_of_ne_zero one_ne_zero
  have hδT : δ ≤ T := by dsimp only [δ]; linarith
  have hmvt_pt : ∀ τ ∈ Ioo 0 (t₁ - δ),
      |(t₁ - τ) ^ (α - 1) - (t₂ - τ) ^ (α - 1)| ≤ δ * (t₁ - τ) ^ (α - 2) := by
    intro τ hτ
    set u₁ := t₁ - τ; set u₂ := t₂ - τ
    have hu₁_pos : 0 < u₁ := by dsimp [u₁]; linarith [hτ.2]
    have hu₁₂ : u₁ < u₂ := by dsimp [u₁, u₂]; linarith
    rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos hu₁_pos hu₁₂.le (by linarith)))]
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (α - 1)) (Icc u₁ u₂) :=
      continuous_id.continuousOn.rpow_const fun u hu ↦ Or.inl (by dsimp; linarith [hu.1])
    have hderiv : ∀ u ∈ Ioo u₁ u₂,
        HasDerivAt (fun s : ℝ ↦ s ^ (α - 1)) ((α - 1) * u ^ (α - 2)) u := by
      intro u hu
      refine ((hasDerivAt_id u).rpow_const (p := α - 1)
        (Or.inl (by linarith [hu.1] : u ≠ 0))).congr_deriv ?_
      simp only [id_eq, show α - 1 - 1 = α - 2 by ring]; ring
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (α - 1))
      (fun u : ℝ ↦ (α - 1) * u ^ (α - 2)) hu₁₂ hcont hderiv
    rw [show u₂ - u₁ = δ by dsimp [u₁, u₂, δ]; ring, eq_div_iff hδ.ne'] at hslope
    have heq : u₁ ^ (α - 1) - u₂ ^ (α - 1) = (1 - α) * ξ ^ (α - 2) * δ := by
      calc u₁ ^ (α - 1) - u₂ ^ (α - 1)
          = -(u₂ ^ (α - 1) - u₁ ^ (α - 1)) := by ring
        _ = -((α - 1) * ξ ^ (α - 2) * δ) := by rw [← hslope]
        _ = (1 - α) * ξ ^ (α - 2) * δ := by ring
    rw [heq]
    have hrpow_le : ξ ^ (α - 2) ≤ u₁ ^ (α - 2) :=
      Real.rpow_le_rpow_of_nonpos hu₁_pos hξ.1.le (by linarith)
    have hmul := mul_le_mul (show 1 - α ≤ 1 by linarith) hrpow_le
      (Real.rpow_nonneg (hu₁_pos.trans hξ.1).le _) zero_le_one
    rw [one_mul] at hmul
    exact (mul_le_mul_of_nonneg_right hmul hδ.le).trans_eq (mul_comm _ _)
  obtain ⟨hint_a, hle_a⟩ := integral_Ioo_sub_rpow_of_lt_neg_one hδ hδt (by linarith : α - 2 < -1)
  obtain ⟨hint_b, hle_b⟩ := integral_Ioo_sub_rpow_of_lt_neg_one hδ hδt
    (show (α - 2) * qMax < -1 by nlinarith)
  have hdom0 : IntegrableOn
      (cG1 • ((δ • fun τ ↦ (t₁ - τ) ^ (α - 2)) + (δ ^ qMax) • fun τ ↦ (t₁ - τ) ^ γ))
      (Ioo 0 (t₁ - δ)) volume :=
    ((hint_a.const_mul δ).add (hint_b.const_mul (δ ^ qMax))).const_mul cG1
  have hdom : IntegrableOn
      (fun τ ↦ cG1 * (δ * (t₁ - τ) ^ (α - 2) + δ ^ qMax * (t₁ - τ) ^ γ))
      (Ioo 0 (t₁ - δ)) volume :=
    hdom0.congr_fun (fun _ _ ↦ rfl) measurableSet_Ioo
  have hpt : ∀ τ ∈ Ioo 0 (t₁ - δ),
      nComplement G |(t₁ - τ) ^ (α - 1) - (t₂ - τ) ^ (α - 1)| ≤
        cG1 * (δ * (t₁ - τ) ^ (α - 2) + δ ^ qMax * (t₁ - τ) ^ γ) := by
    intro τ hτ
    have ht₁τ : 0 ≤ t₁ - τ := by linarith [hτ.2]
    have hmon := hG'.nComplement.strictMonoOn_Ici.monotoneOn
      (abs_nonneg _) (mul_nonneg hδ.le (Real.rpow_nonneg ht₁τ _)) (hmvt_pt τ hτ)
    have hgr := nComplement_le_max_rpow hG' hsc hgMin1 hgMinMax
      (mul_nonneg hδ.le (Real.rpow_nonneg ht₁τ (α - 2)))
    rw [Real.mul_rpow hδ.le (Real.rpow_nonneg ht₁τ _), ← Real.rpow_mul ht₁τ] at hgr
    have hmax_le : max (δ * (t₁ - τ) ^ (α - 2)) (δ ^ qMax * (t₁ - τ) ^ γ) ≤
        δ * (t₁ - τ) ^ (α - 2) + δ ^ qMax * (t₁ - τ) ^ γ :=
      max_le (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hδ.le _)
        (Real.rpow_nonneg ht₁τ _)))
        (le_add_of_nonneg_left (mul_nonneg hδ.le (Real.rpow_nonneg ht₁τ _)))
    exact hmon.trans (hgr.trans ((mul_le_mul_of_nonneg_right hmax_le hcG1_pos.le).trans_eq
      (mul_comm _ _)))
  have hint_c : IntegrableOn
      (fun τ ↦ nComplement G |(t₁ - τ) ^ (α - 1) - (t₂ - τ) ^ (α - 1)|)
      (Ioo 0 (t₁ - δ)) volume :=
    hdom.mono' ((hG'.nComplement.continuous.measurable.comp
      ((((measurable_const.sub measurable_id).pow_const _).sub
        ((measurable_const.sub measurable_id).pow_const _)).norm)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ by
        rw [Real.norm_of_nonneg (hG'.nComplement.nonneg _)]; exact hpt τ hτ)
  have hint_le : ∫ τ in Ioo 0 (t₁ - δ),
      nComplement G |(t₁ - τ) ^ (α - 1) - (t₂ - τ) ^ (α - 1)| ≤ auxA₂ α T G gMin * δ ^ p₁ := by
    have hmono := integral_mono_ae hint_c hdom (ae_restrict_of_forall_mem measurableSet_Ioo hpt)
    rw [integral_const_mul] at hmono
    have hsum : ∫ τ in Ioo 0 (t₁ - δ), (δ * (t₁ - τ) ^ (α - 2) + δ ^ qMax * (t₁ - τ) ^ γ) =
        δ * (∫ τ in Ioo 0 (t₁ - δ), (t₁ - τ) ^ (α - 2)) +
          δ ^ qMax * (∫ τ in Ioo 0 (t₁ - δ), (t₁ - τ) ^ γ) := by
      rw [integral_add (hint_a.const_mul δ) (hint_b.const_mul (δ ^ qMax)),
        integral_const_mul, integral_const_mul]
    rw [hsum] at hmono
    have hterm1 : δ * ∫ τ in Ioo 0 (t₁ - δ), (t₁ - τ) ^ (α - 2) ≤
        (T ^ (α - p₁) / (1 - α)) * δ ^ p₁ := by
      rw [show α - 2 + 1 = α - 1 by ring, show -(α - 1) = 1 - α by ring] at hle_a
      have h1 := mul_le_mul_of_nonneg_left hle_a hδ.le
      rw [← mul_div_assoc,
        show δ * δ ^ (α - 1) = δ ^ α by
          nth_rw 1 [← Real.rpow_one δ]; rw [← Real.rpow_add hδ]; ring_nf] at h1
      have hδα_le : δ ^ α ≤ T ^ (α - p₁) * δ ^ p₁ := by
        rw [show δ ^ α = δ ^ (α - p₁) * δ ^ p₁ by rw [← Real.rpow_add hδ]; ring_nf]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hδ.le hδT hα_sub_p₁.le) (Real.rpow_nonneg hδ.le _)
      refine h1.trans ?_
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hδα_le (by linarith)
    have hterm2 : δ ^ qMax * ∫ τ in Ioo 0 (t₁ - δ), (t₁ - τ) ^ γ ≤
        (1 / ((2 - α) * qMax - 1)) * δ ^ p₁ := by
      calc δ ^ qMax * ∫ τ in Ioo 0 (t₁ - δ), (t₁ - τ) ^ γ
          ≤ δ ^ qMax * (δ ^ ((α - 2) * qMax + 1) / -((α - 2) * qMax + 1)) :=
            mul_le_mul_of_nonneg_left hle_b (Real.rpow_nonneg hδ.le qMax)
        _ = (δ ^ qMax * δ ^ ((α - 2) * qMax + 1)) / -((α - 2) * qMax + 1) := by ring
        _ = δ ^ p₁ / ((2 - α) * qMax - 1) := by
            rw [← Real.rpow_add hδ,
              show qMax + ((α - 2) * qMax + 1) = p₁ by dsimp [p₁]; ring,
              show -((α - 2) * qMax + 1) = (2 - α) * qMax - 1 by ring]
        _ = (1 / ((2 - α) * qMax - 1)) * δ ^ p₁ := by ring
    refine hmono.trans ?_
    dsimp [auxA₂]; rw [mul_assoc cG1]
    exact mul_le_mul_of_nonneg_left (by linarith) hcG1_pos.le
  exact pairing_Ioo_rpow_bound hα0 hα1 hsc hgMin1 hgMinMax hαg w
    le_rfl (by linarith) hδ.le hδT hA₂_pos
    (((measurable_const.sub measurable_id).pow_const _).sub
      ((measurable_const.sub measurable_id).pow_const _))
    hint_c hint_le

private lemma abs_rlIntegralLeft_sub_le_of_le {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {G : ℝ → ℝ} [hG : Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (w : OrliczSpace ℝ G (intervalMeasure T))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) T) (ht₂ : t₂ ∈ Icc (0 : ℝ) T) (ht₁₂ : t₁ ≤ t₂) :
    |rlIntegralLeft α 0 (w : ℝ → ℝ) t₂ - rlIntegralLeft α 0 (w : ℝ → ℝ) t₁| ≤
      holderContinuityConst α T G gMin * ‖w‖ * (t₂ - t₁) ^ (α - 1 / gMin) := by
  have hβ_pos : 0 < α - 1 / gMin := by rw [sub_pos, div_lt_iff₀ (by linarith)]; linarith
  rcases eq_or_lt_of_le ht₁₂ with rfl | hδ
  · rw [sub_self, abs_zero, sub_self, Real.zero_rpow hβ_pos.ne', mul_zero]
  have hδ_pos : 0 < t₂ - t₁ := sub_pos.2 hδ
  set δ := t₂ - t₁
  have hδT : δ ≤ T := by dsimp only [δ]; linarith [ht₁.1, ht₂.2]
  have hGamma := Real.Gamma_pos_of_pos hα0
  have hmeas_rpow : ∀ b : ℝ, Measurable (fun τ : ℝ ↦ (b - τ) ^ (α - 1)) :=
    fun b ↦ (measurable_const.sub measurable_id).pow_const _
  obtain ⟨hint_12, hbd_12⟩ := bound_Ioo_dominated_piece hα0 hα1 hT hsc hgMin1 hgMinMax
    hαg w ht₁.1 ht₁₂ ht₂.2 le_rfl hδT (hmeas_rpow t₂)
    (fun τ hτ ↦ by rw [abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.2 hτ.2.le) _)])
  obtain ⟨hint_02, _⟩ := bound_Ioo_dominated_piece hα0 hα1 hT hsc hgMin1 hgMinMax
    hαg w le_rfl ht₂.1 ht₂.2 ((sub_zero t₂).le.trans ht₂.2) le_rfl (hmeas_rpow t₂)
    (fun τ hτ ↦ by rw [abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.2 hτ.2.le) _)])
  obtain ⟨hint_01, _⟩ := bound_Ioo_dominated_piece hα0 hα1 hT hsc hgMin1 hgMinMax
    hαg w le_rfl ht₁.1 ht₁.2 ((sub_zero t₁).le.trans ht₁.2) le_rfl (hmeas_rpow t₁)
    (fun τ hτ ↦ by rw [abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.2 hτ.2.le) _)])
  have hint_01_t2 : IntegrableOn (fun τ ↦ (t₂ - τ) ^ (α - 1) * (w : ℝ → ℝ) τ)
      (Ioo 0 t₁) volume :=
    hint_02.mono_set (show Ioo 0 t₁ ⊆ Ioo 0 t₂ from fun τ hτ ↦ ⟨hτ.1, hτ.2.trans hδ⟩)
  have hsplit_02 : ∫ τ in Ioo 0 t₂, (t₂ - τ) ^ (α - 1) * (w : ℝ → ℝ) τ =
      (∫ τ in Ioo 0 t₁, (t₂ - τ) ^ (α - 1) * (w : ℝ → ℝ) τ) +
        (∫ τ in Ioo t₁ t₂, (t₂ - τ) ^ (α - 1) * (w : ℝ → ℝ) τ) :=
    (integral_Ioo_split ht₁.1 ht₁₂ hint_01_t2 hint_12).2
  have hdiff_eq : rlIntegralLeft α 0 (w : ℝ → ℝ) t₂ - rlIntegralLeft α 0 (w : ℝ → ℝ) t₁ =
      (1 / Real.Gamma α) * ((∫ τ in Ioo t₁ t₂, (t₂ - τ) ^ (α - 1) * (w : ℝ → ℝ) τ) -
        (∫ τ in Ioo 0 t₁, ((t₁ - τ) ^ (α - 1) - (t₂ - τ) ^ (α - 1)) * (w : ℝ → ℝ) τ)) := by
    simp only [rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_def, smul_eq_mul]
    have hdiv1 : ∫ τ in Ioo 0 t₂, (t₂ - τ) ^ (α - 1) / Real.Gamma α * (w : ℝ → ℝ) τ =
        (∫ τ in Ioo 0 t₂, (t₂ - τ) ^ (α - 1) * (w : ℝ → ℝ) τ) / Real.Gamma α := by
      rw [← integral_div]; refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by ring
    have hdiv2 : ∫ τ in Ioo 0 t₁, (t₁ - τ) ^ (α - 1) / Real.Gamma α * (w : ℝ → ℝ) τ =
        (∫ τ in Ioo 0 t₁, (t₁ - τ) ^ (α - 1) * (w : ℝ → ℝ) τ) / Real.Gamma α := by
      rw [← integral_div]; refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by ring
    rw [hdiv1, hdiv2, hsplit_02, add_div, add_sub_right_comm, ← sub_div,
      ← integral_sub hint_01_t2 hint_01,
      show ∫ τ in Ioo 0 t₁, ((t₂ - τ) ^ (α - 1) * (w : ℝ → ℝ) τ -
          (t₁ - τ) ^ (α - 1) * (w : ℝ → ℝ) τ) =
          -(∫ τ in Ioo 0 t₁, ((t₁ - τ) ^ (α - 1) - (t₂ - τ) ^ (α - 1)) * (w : ℝ → ℝ) τ) by
        rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by ring]
    ring
  obtain ⟨_, _, _, hC₂_pos⟩ := auxConsts_pos hα0 hα1 hT hG.out hgMin1 hαg
  have hI₂_bd : |∫ τ in Ioo 0 t₁, ((t₁ - τ) ^ (α - 1) - (t₂ - τ) ^ (α - 1)) * (w : ℝ → ℝ) τ| ≤
      (auxC₁ α T G gMin + auxC₂ α T G gMin) * ‖w‖ * δ ^ (α - 1 / gMin) := by
    set m := max 0 (t₁ - δ)
    have hm_t₁ : m ≤ t₁ := max_le ht₁.1 (by linarith)
    have h_sub_le : t₁ - m ≤ δ := by have : t₁ - δ ≤ m := le_max_right _ _; linarith
    obtain ⟨hint_m_t₁, hnear_bd⟩ := bound_Ioo_dominated_piece hα0 hα1 hT hsc
      hgMin1 hgMinMax hαg w (le_max_left _ _) hm_t₁ ht₁.2 h_sub_le hδT
      (k := fun τ ↦ (t₁ - τ) ^ (α - 1) - (t₂ - τ) ^ (α - 1))
      ((hmeas_rpow t₁).sub (hmeas_rpow t₂))
      (fun τ hτ ↦ by
        rw [abs_of_nonneg (sub_nonneg.2
          (Real.rpow_le_rpow_of_nonpos (sub_pos.2 hτ.2) (by linarith) (by linarith)))]
        exact sub_le_self _ (Real.rpow_nonneg (by linarith [hτ.2, hδ_pos]) _))
    rcases le_or_gt t₁ δ with ht₁_le | ht₁_gt
    · rw [max_eq_left (sub_nonpos.2 ht₁_le)] at hnear_bd
      have hC₂_nonneg : 0 ≤ auxC₂ α T G gMin * ‖w‖ * δ ^ (α - 1 / gMin) := by positivity
      linarith
    · have hm_eq : m = t₁ - δ := max_eq_right (sub_nonneg.2 ht₁_gt.le)
      obtain ⟨hint_far, hfar_bd⟩ := bound_Ioo_diff_far_piece hα0 hα1 hT hsc
        hgMin1 hgMinMax hαg w ht₂.2 hδ_pos ht₁_gt
      have hint_far' : IntegrableOn
          (fun τ ↦ ((t₁ - τ) ^ (α - 1) - (t₂ - τ) ^ (α - 1)) * (w : ℝ → ℝ) τ)
          (Ioo 0 m) volume := hm_eq ▸ hint_far
      rw [(integral_Ioo_split (by linarith : (0 : ℝ) ≤ m) hm_t₁ hint_far' hint_m_t₁).2, hm_eq]
      have htri := abs_add_le
        (∫ τ in Ioo 0 (t₁ - δ), ((t₁ - τ) ^ (α - 1) - (t₂ - τ) ^ (α - 1)) * (w : ℝ → ℝ) τ)
        (∫ τ in Ioo (t₁ - δ) t₁, ((t₁ - τ) ^ (α - 1) - (t₂ - τ) ^ (α - 1)) * (w : ℝ → ℝ) τ)
      rw [max_eq_right (sub_nonneg.2 ht₁_gt.le)] at hnear_bd
      linarith
  rw [hdiff_eq, abs_mul, abs_of_pos (one_div_pos.2 hGamma)]
  have htri := abs_sub
    (∫ τ in Ioo t₁ t₂, (t₂ - τ) ^ (α - 1) * (w : ℝ → ℝ) τ)
    (∫ τ in Ioo 0 t₁, ((t₁ - τ) ^ (α - 1) - (t₂ - τ) ^ (α - 1)) * (w : ℝ → ℝ) τ)
  have hbd_12' : |∫ τ in Ioo t₁ t₂, (t₂ - τ) ^ (α - 1) * (w : ℝ → ℝ) τ| ≤
      auxC₁ α T G gMin * ‖w‖ * δ ^ (α - 1 / gMin) := by
    simpa [δ] using hbd_12
  have hsum_bd : |∫ τ in Ioo t₁ t₂, (t₂ - τ) ^ (α - 1) * (w : ℝ → ℝ) τ| +
      |∫ τ in Ioo 0 t₁, ((t₁ - τ) ^ (α - 1) - (t₂ - τ) ^ (α - 1)) * (w : ℝ → ℝ) τ| ≤
      (2 * auxC₁ α T G gMin + auxC₂ α T G gMin) * ‖w‖ * δ ^ (α - 1 / gMin) := by
    calc |∫ τ in Ioo t₁ t₂, (t₂ - τ) ^ (α - 1) * (w : ℝ → ℝ) τ| +
          |∫ τ in Ioo 0 t₁, ((t₁ - τ) ^ (α - 1) - (t₂ - τ) ^ (α - 1)) * (w : ℝ → ℝ) τ|
        ≤ auxC₁ α T G gMin * ‖w‖ * δ ^ (α - 1 / gMin) +
          (auxC₁ α T G gMin + auxC₂ α T G gMin) * ‖w‖ * δ ^ (α - 1 / gMin) :=
          add_le_add hbd_12' hI₂_bd
      _ = (2 * auxC₁ α T G gMin + auxC₂ α T G gMin) * ‖w‖ * δ ^ (α - 1 / gMin) := by ring
  refine (mul_le_mul_of_nonneg_left (htri.trans hsum_bd)
    (one_div_pos.2 hGamma).le).trans_eq ?_
  dsimp [holderContinuityConst, δ]; ring

/-- **Proposition 3.3 of `main.tex` — Hölder continuity of $\mathbf{I}_{0^+}^\alpha$**:
for `0 < α < 1`, `0 < T`, any $N$-function `G` satisfying `HasScalingBounds G gMin gMax` with
`1 < gMin ≤ gMax` (including any Section 2.1 right-continuous generator satisfying `(2.7)`), and
`1 < α * gMin`, the left-sided Riemann–Liouville integral of any `w ∈ L^G(0, T)` is Hölder
continuous on `[0, T]` with exponent `α - 1 / gMin`. -/
theorem abs_rlIntegralLeft_sub_le {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {G : ℝ → ℝ} [hG : Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (w : OrliczSpace ℝ G (intervalMeasure T))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) T) (ht₂ : t₂ ∈ Icc (0 : ℝ) T) :
    |rlIntegralLeft α 0 (w : ℝ → ℝ) t₂ - rlIntegralLeft α 0 (w : ℝ → ℝ) t₁| ≤
      holderContinuityConst α T G gMin * ‖w‖ * |t₂ - t₁| ^ (α - 1 / gMin) := by
  rcases le_total t₁ t₂ with ht₁₂ | ht₂₁
  · rw [abs_of_nonneg (sub_nonneg.2 ht₁₂)]
    exact abs_rlIntegralLeft_sub_le_of_le hα0 hα1 hT hsc hgMin1 hgMinMax hαg w
      ht₁ ht₂ ht₁₂
  · rw [abs_sub_comm (rlIntegralLeft α 0 (w : ℝ → ℝ) t₂), abs_sub_comm t₂ t₁,
      abs_of_nonneg (sub_nonneg.2 ht₂₁)]
    exact abs_rlIntegralLeft_sub_le_of_le hα0 hα1 hT hsc hgMin1 hgMinMax hαg w
      ht₂ ht₁ ht₂₁

/-- The left-sided Riemann–Liouville fractional integral anchored at `0` vanishes at `0`. -/
@[simp] theorem rlIntegralLeft_zero (α : ℝ) (v : ℝ → ℝ) :
    rlIntegralLeft α 0 v 0 = 0 := by
  rw [rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_def, Ioo_self,
    Measure.restrict_empty, integral_zero_measure]

/-- Explicit positive pointwise / $L^\infty$ bound constant for $\mathbf{I}_{0^+}^\alpha$
under `1 < α * gMin` (`main.tex` Proposition 3.4, eq. `(3.16)`). -/
noncomputable def supBoundConst (α T : ℝ) (G : ℝ → ℝ) (gMin : ℝ) : ℝ :=
  auxC₁ α T G gMin / Real.Gamma α

/-- Positivity of `supBoundConst α T G gMin` under `1 < α * gMin`. -/
theorem supBoundConst_pos {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {G : ℝ → ℝ} (hG : IsNFunction G) {gMin : ℝ} (hgMin1 : 1 < gMin)
    (hαg : 1 < α * gMin) :
    0 < supBoundConst α T G gMin := by
  obtain ⟨_, _, hC₁, _⟩ := auxConsts_pos hα0 hα1 hT hG hgMin1 hαg
  have hGamma := Real.Gamma_pos_of_pos hα0
  dsimp [supBoundConst]; positivity

/-- **Proposition 3.4 (eq. `(3.16)`) of `main.tex` — pointwise bound**: for any $N$-function `G`
satisfying `HasScalingBounds G gMin gMax` with `1 < gMin ≤ gMax` and `1 < α * gMin`, every
`w ∈ L^G(0, T)` and `x ∈ [0, T]` satisfy
`|rlIntegralLeft α 0 w x| ≤ supBoundConst α T G gMin * x ^ (α - 1 / gMin) * ‖w‖`. -/
theorem abs_rlIntegralLeft_le {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {G : ℝ → ℝ} [hG : Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (w : OrliczSpace ℝ G (intervalMeasure T))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) T) :
    |rlIntegralLeft α 0 (w : ℝ → ℝ) x| ≤
      supBoundConst α T G gMin * x ^ (α - 1 / gMin) * ‖w‖ := by
  have hGamma := Real.Gamma_pos_of_pos hα0
  obtain ⟨_, hbd⟩ := bound_Ioo_dominated_piece hα0 hα1 hT hsc hgMin1 hgMinMax hαg w
    le_rfl hx.1 hx.2 (by linarith [hx.2]) hx.2
    (k := fun τ ↦ (x - τ) ^ (α - 1)) ((measurable_const.sub measurable_id).pow_const _)
    (fun τ hτ ↦ by rw [abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.2 hτ.2.le) _)])
  rw [rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_def]
  have hdiv : ∫ τ in Ioo 0 x, ((x - τ) ^ (α - 1) / Real.Gamma α) • (w : ℝ → ℝ) τ =
      (∫ τ in Ioo 0 x, (x - τ) ^ (α - 1) * (w : ℝ → ℝ) τ) / Real.Gamma α := by
    rw [← integral_div]; refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by
      rw [smul_eq_mul]; ring
  rw [hdiv, abs_div, abs_of_pos hGamma]
  refine (div_le_div_of_nonneg_right hbd hGamma.le).trans_eq ?_
  dsimp [supBoundConst]; ring

end FractionalHolderAndSup

section OperatorAndCompactness

private lemma integrableOn_rlKernel {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {G : ℝ → ℝ} [hG : Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (w : OrliczSpace ℝ G (intervalMeasure T))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) T) :
    IntegrableOn (fun τ ↦ ((x - τ) ^ (α - 1) / Real.Gamma α) • (w : ℝ → ℝ) τ)
      (Ioo 0 x) volume := by
  obtain ⟨hint, _⟩ := bound_Ioo_dominated_piece hα0 hα1 hT hsc hgMin1 hgMinMax hαg w
    le_rfl hx.1 hx.2 (by linarith [hx.2]) hx.2
    (k := fun τ ↦ (x - τ) ^ (α - 1)) ((measurable_const.sub measurable_id).pow_const _)
    (fun τ hτ ↦ by rw [abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.2 hτ.2.le) _)])
  exact MeasureTheory.IntegrableOn.congr_fun (hint.const_mul (Real.Gamma α)⁻¹)
    (fun τ _ ↦ by rw [smul_eq_mul]; ring) measurableSet_Ioo

private lemma continuous_rlIntegralLeft_Icc {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {G : ℝ → ℝ} [hG : Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (w : OrliczSpace ℝ G (intervalMeasure T)) :
    Continuous (fun x : Icc (0 : ℝ) T ↦ rlIntegralLeft α 0 (w : ℝ → ℝ) x.1) := by
  have hβ_pos : 0 < α - 1 / gMin := by rw [sub_pos, div_lt_iff₀ (by linarith)]; linarith
  have hC_nonneg : 0 ≤ holderContinuityConst α T G gMin * ‖w‖ :=
    mul_nonneg (holderContinuityConst_pos hα0 hα1 hT hG.out hgMin1 hαg).le (norm_nonneg w)
  rw [continuous_iff_continuousAt]; intro x₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hcont_maj : Continuous (fun x : Icc (0 : ℝ) T ↦
      holderContinuityConst α T G gMin * ‖w‖ * (dist x x₀) ^ (α - 1 / gMin)) :=
    continuous_const.mul ((continuous_id.dist continuous_const).rpow_const
      fun _ ↦ Or.inr hβ_pos.le)
  have hlim : Tendsto (fun x : Icc (0 : ℝ) T ↦
      holderContinuityConst α T G gMin * ‖w‖ * (dist x x₀) ^ (α - 1 / gMin))
      (𝓝 x₀) (𝓝 0) := by
    convert hcont_maj.tendsto x₀ using 2
    rw [dist_self, Real.zero_rpow hβ_pos.ne', mul_zero]
  filter_upwards [(Metric.tendsto_nhds.1 hlim) ε hε] with x hx
  rw [Real.dist_eq] at hx ⊢
  rw [sub_zero, abs_of_nonneg (mul_nonneg hC_nonneg (Real.rpow_nonneg dist_nonneg _))] at hx
  have hbd := abs_rlIntegralLeft_sub_le hα0 hα1 hT hsc hgMin1 hgMinMax hαg w x₀.2 x.2
  rw [Subtype.dist_eq, Real.dist_eq] at hx
  exact lt_of_le_of_lt hbd hx

private lemma norm_continuousMap_rl_le {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {G : ℝ → ℝ} [hG : Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (w : OrliczSpace ℝ G (intervalMeasure T)) :
    ‖(⟨fun x : Icc (0 : ℝ) T ↦ rlIntegralLeft α 0 (w : ℝ → ℝ) x.1,
        continuous_rlIntegralLeft_Icc hα0 hα1 hT hsc hgMin1 hgMinMax hαg w⟩ :
        C(Icc (0 : ℝ) T, ℝ))‖ ≤
      supBoundConst α T G gMin * T ^ (α - 1 / gMin) * ‖w‖ := by
  have hβ_pos : 0 < α - 1 / gMin := by rw [sub_pos, div_lt_iff₀ (by linarith)]; linarith
  have hC_pos := supBoundConst_pos hα0 hα1 hT hG.out hgMin1 hαg
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
  rw [ContinuousMap.coe_mk, Real.norm_eq_abs]
  exact (abs_rlIntegralLeft_le hα0 hα1 hT hsc hgMin1 hgMinMax hαg w x.2).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow x.2.1 x.2.2 hβ_pos.le) hC_pos.le)
      (norm_nonneg w))

/-- The left-sided Riemann–Liouville fractional integral as a bounded linear operator
`OrliczSpace ℝ G (intervalMeasure T) →L[ℝ] C(Icc (0 : ℝ) T, ℝ)`
(`main.tex` Propositions 3.3–3.5). -/
noncomputable def rlIntegralLeftCont {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [hG : Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) :
    OrliczSpace ℝ G (intervalMeasure T) →L[ℝ] C(Icc (0 : ℝ) T, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦
        ⟨fun x ↦ rlIntegralLeft α 0 (w : ℝ → ℝ) x.1,
          continuous_rlIntegralLeft_Icc hα0 hα1 hT hsc hgMin1 hgMinMax hαg w⟩
      map_add' := fun u v ↦ by
        ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        rcases eq_or_lt_of_le x.2.1 with hx0 | _
        · simp [← hx0]
        · have hu_int :=
            integrableOn_rlKernel hα0 hα1 hT hsc hgMin1 hgMinMax hαg u x.2
          have hv_int :=
            integrableOn_rlKernel hα0 hα1 hT hsc hgMin1 hgMinMax hαg v x.2
          have h1 :
              ((u + v : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ)
                =ᵐ[volume.restrict (Ioc 0 T)] (u : ℝ → ℝ) + (v : ℝ → ℝ) := by
            convert OrliczSpace.coeFn_add u v using 1
            exact congrArg ae (intervalMeasure_def T)
          have hsub : Ioo (0 : ℝ) x.1 ⊆ Ioc (0 : ℝ) T :=
            fun τ hτ ↦ ⟨hτ.1, hτ.2.le.trans x.2.2⟩
          have hae := ae_restrict_of_ae_restrict_of_subset hsub h1
          simp only [rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_def]
          rw [← integral_add hu_int hv_int]
          refine integral_congr_ae (hae.mono fun τ hτ ↦ ?_)
          dsimp only; rw [hτ, Pi.add_apply, smul_add]
      map_smul' := fun c w ↦ by
        ext x; simp only [ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.smul_apply,
          smul_eq_mul]
        rcases eq_or_lt_of_le x.2.1 with hx0 | _
        · simp [← hx0]
        · have hw_int := integrableOn_rlKernel hα0 hα1 hT hsc hgMin1 hgMinMax hαg w x.2
          have h1 :
              ((c • w : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ)
                =ᵐ[volume.restrict (Ioc 0 T)] c • (w : ℝ → ℝ) := by
            convert OrliczSpace.coeFn_smul c w using 1
            exact congrArg ae (intervalMeasure_def T)
          have hsub : Ioo (0 : ℝ) x.1 ⊆ Ioc (0 : ℝ) T :=
            fun τ hτ ↦ ⟨hτ.1, hτ.2.le.trans x.2.2⟩
          have hae := ae_restrict_of_ae_restrict_of_subset hsub h1
          simp only [rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_def]
          rw [← smul_eq_mul, ← integral_smul]
          refine integral_congr_ae (hae.mono fun τ hτ ↦ ?_)
          dsimp only; rw [hτ, Pi.smul_apply, smul_comm] }
    (supBoundConst α T G gMin * T ^ (α - 1 / gMin))
    (norm_continuousMap_rl_le hα0 hα1 hT hsc hgMin1 hgMinMax hαg)

/-- Pointwise evaluation of `rlIntegralLeftCont`. -/
@[simp] theorem rlIntegralLeftCont_apply {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [hG : Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (w : OrliczSpace ℝ G (intervalMeasure T)) (x : Icc (0 : ℝ) T) :
    rlIntegralLeftCont hα0 hα1 hT G hsc hgMin1 hgMinMax hαg w x =
      rlIntegralLeft α 0 (w : ℝ → ℝ) x.1 := by
  rw [rlIntegralLeftCont]; rfl

/-- Every function in the image of `rlIntegralLeftCont` vanishes at `0`. -/
theorem rlIntegralLeftCont_zero {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [hG : Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (w : OrliczSpace ℝ G (intervalMeasure T)) :
    rlIntegralLeftCont hα0 hα1 hT G hsc hgMin1 hgMinMax hαg w
      ⟨0, ⟨le_rfl, hT.le⟩⟩ = 0 := by
  simp

/-- Supremum norm bound for `rlIntegralLeftCont`. -/
theorem norm_rlIntegralLeftCont_le {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [hG : Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (w : OrliczSpace ℝ G (intervalMeasure T)) :
    ‖rlIntegralLeftCont hα0 hα1 hT G hsc hgMin1 hgMinMax hαg w‖ ≤
      supBoundConst α T G gMin * T ^ (α - 1 / gMin) * ‖w‖ :=
  norm_continuousMap_rl_le hα0 hα1 hT hsc hgMin1 hgMinMax hαg w

/-- **Proposition 3.5 of `main.tex` — Arzelà–Ascoli compactness**: for every `R : ℝ`, the image
under `rlIntegralLeftCont` of `Metric.closedBall (0 : OrliczSpace ℝ G (intervalMeasure T)) R` has
compact closure in `C(Icc (0 : ℝ) T, ℝ)`. Holds for any $N$-function `G` satisfying
`HasScalingBounds G gMin gMax` with `1 < gMin ≤ gMax` and `1 < α * gMin`. -/
theorem isCompact_closure_image_ball_rlIntegralLeftCont {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (G : ℝ → ℝ) [hG : Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (R : ℝ) :
    IsCompact (closure (rlIntegralLeftCont hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ''
      Metric.closedBall 0 R)) := by
  set L := rlIntegralLeftCont hα0 hα1 hT G hsc hgMin1 hgMinMax hαg
  let hHomeo : C(Icc (0 : ℝ) T, ℝ) ≃ₜ ((Icc (0 : ℝ) T) →ᵇ ℝ) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Icc (0 : ℝ) T) ℝ).toHomeomorph
  have hβ_pos : 0 < α - 1 / gMin := by rw [sub_pos, div_lt_iff₀ (by linarith)]; linarith
  have hSup_pos := supBoundConst_pos hα0 hα1 hT hG.out hgMin1 hαg
  have hHold_pos := holderContinuityConst_pos hα0 hα1 hT hG.out hgMin1 hαg
  set R' := max R 0
  set M_R := supBoundConst α T G gMin * T ^ (α - 1 / gMin) * R'
  set K_R := holderContinuityConst α T G gMin * R'
  set A : Set ((Icc (0 : ℝ) T) →ᵇ ℝ) := hHomeo '' (L '' Metric.closedBall 0 R)
  have hA_compact : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) M_R)
      (isCompact_closedBall (0 : ℝ) M_R) A ?_ ?_
    · rintro f x ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      have hw_le : ‖w‖ ≤ R' := by
        rw [Metric.mem_closedBall, dist_zero_right] at hw; exact hw.trans (le_max_left _ _)
      exact (ContinuousMap.norm_coe_le_norm (L w) x).trans
        ((norm_rlIntegralLeftCont_le hα0 hα1 hT G hsc hgMin1 hgMinMax hαg w).trans
          (mul_le_mul_of_nonneg_left hw_le (by positivity)))
    · refine (Metric.uniformEquicontinuous_iff.2 fun ε hε ↦ ?_).equicontinuous
      set δ := min 1 ((ε / (K_R + 1)) ^ (1 / (α - 1 / gMin)))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
      refine ⟨δ, hδ_pos, ?_⟩
      rintro x₁ x₂ hx ⟨f, ⟨_, ⟨w, hw, rfl⟩, rfl⟩⟩
      have hw_le : ‖w‖ ≤ R' := by
        rw [Metric.mem_closedBall, dist_zero_right] at hw; exact hw.trans (le_max_left _ _)
      rw [Subtype.dist_eq, Real.dist_eq] at hx
      have hdist_rpow : |x₁.1 - x₂.1| ^ (α - 1 / gMin) ≤ ε / (K_R + 1) := by
        have h1 := Real.rpow_le_rpow (abs_nonneg _) hx.le hβ_pos.le
        have h2 := Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hβ_pos.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ_pos.ne', Real.rpow_one] at h2
        exact h1.trans h2
      have hK_nonneg : 0 ≤ K_R := mul_nonneg hHold_pos.le (le_max_right _ _)
      calc dist ((hHomeo (L w)) x₁) ((hHomeo (L w)) x₂)
          = |rlIntegralLeft α 0 (w : ℝ → ℝ) x₁.1 - rlIntegralLeft α 0 (w : ℝ → ℝ) x₂.1| := rfl
        _ ≤ holderContinuityConst α T G gMin * ‖w‖ * |x₁.1 - x₂.1| ^ (α - 1 / gMin) :=
            abs_rlIntegralLeft_sub_le hα0 hα1 hT hsc hgMin1 hgMinMax hαg w x₂.2 x₁.2
        _ ≤ K_R * (ε / (K_R + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw_le hHold_pos.le) hdist_rpow
              (Real.rpow_nonneg (abs_nonneg _) _) hK_nonneg
        _ < ε := by
            have hlt : K_R * (ε / (K_R + 1)) < (K_R + 1) * (ε / (K_R + 1)) :=
              mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
            rwa [mul_div_cancel₀ _ (by linarith : K_R + 1 ≠ 0)] at hlt
  rw [← hHomeo.isCompact_image, hHomeo.image_closure]
  exact hA_compact

end OperatorAndCompactness

end Papers.arxiv_2408_01842
