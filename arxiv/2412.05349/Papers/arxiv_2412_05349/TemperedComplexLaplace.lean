module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilyasse Lamrani, Hanaa Zitane, Delfim F. M.
   Torres, "Controllability and observability of tempered fractional differential systems",
   arXiv:2412.05349, https://arxiv.org/abs/2412.05349, DOI:
   https://doi.org/10.1016/j.cnsns.2024.108501. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05349.TemperedLaplace

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Complex-Frequency Laplace Transforms of Tempered Fractional Operators

Formalizes the complex-frequency unilateral Bochner Laplace transform (`s : ℂ`,
$\mathrm{Re}(s) + \rho > 0$) and its action on tempered fractional integrals and Caputo
tempered fractional derivatives from Section 2 (`\label{Sec:2}`, `\label{transf:laplace:tempered}`)
of Ilyasse Lamrani, Hanaa Zitane, and Delfim F. M. Torres, *Controllability and observability of
tempered fractional differential systems* (`arXiv:2412.05349`), bridging directly to
`LaplaceTransform.laplaceTransform` and `bochnerLaplaceTransform`.

## Main declarations

- `Papers.«arxiv-2412.05349».bochnerLaplaceTransformℂ`: unilateral Bochner Laplace transform on
  $(0, \infty)$ for complex frequency `s : ℂ` over any complex normed space `E`, bridged to
  `LaplaceTransform.laplaceTransform` and `bochnerLaplaceTransform`.
- `Papers.«arxiv-2412.05349».bochnerLaplaceTransformℂ_temperedIntegral`,
  `Papers.«arxiv-2412.05349».bochnerLaplaceTransformℂ_caputoTemperedDeriv`: complex Banach-space
  Laplace transform identities for ${}^T I_0^{\alpha, \rho}$ and ${}^T D_0^{\alpha, \rho}$.
- `Papers.«arxiv-2412.05349».laplaceTransform_temperedIntegral`,
  `Papers.«arxiv-2412.05349».laplaceTransform_caputoTemperedDeriv`: canonical
  `LaplaceTransform.laplaceTransform` identities for $s \in \mathbb{C}$ with
  $\mathrm{Re}(s) + \rho > 0$.

## Source correspondence

* `Lamrani-Zitane-Torres-rv.tex` (`\label{Sec:2}`):
  - Laplace transform lemma (`L252–261`): `bochnerLaplaceTransformℂ`,
    `bochnerLaplaceTransformℂ_ofReal_eq`, `bochnerLaplaceTransformℂ_ofReal_real`.
  - `\label{transf:laplace:tempered}` (`L263–273`): `integrableOn_cexp_neg_mul_temperedIntegral`,
    `bochnerLaplaceTransformℂ_temperedIntegral`,
    `integrableOn_cexp_neg_mul_caputoTemperedDeriv`,
    `bochnerLaplaceTransformℂ_caputoTemperedDeriv`, `laplaceTransform_temperedIntegral`,
    `laplaceTransform_caputoTemperedDeriv`.
-/

public section

namespace Papers.arxiv_2412_05349

open Filter MeasureTheory Set
open scoped Topology

section ComplexLaplace

section BasicComplexLaplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Complex-frequency unilateral Bochner Laplace transform on $(0, \infty)$:
$(\mathcal{L} \varphi)(s) = \int_{(0, \infty)} e^{-s t} \varphi(t)\,\mathrm{d}t$ for
$s \in \mathbb{C}$. -/
noncomputable def bochnerLaplaceTransformℂ (φ : ℝ → E) (s : ℂ) : E :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) • φ t

/-- Definitional unfolding of `bochnerLaplaceTransformℂ`. -/
theorem bochnerLaplaceTransformℂ_def (φ : ℝ → E) (s : ℂ) :
    bochnerLaplaceTransformℂ φ s = ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) • φ t := by
  rfl

/-- The complex-frequency unilateral Bochner Laplace transform of `0` vanishes. -/
@[simp, grind =]
theorem bochnerLaplaceTransformℂ_zero (s : ℂ) :
    bochnerLaplaceTransformℂ (0 : ℝ → E) s = 0 := by
  simp [bochnerLaplaceTransformℂ_def]

/-- `bochnerLaplaceTransformℂ` commutes with negation. -/
@[simp, grind =]
theorem bochnerLaplaceTransformℂ_neg (φ : ℝ → E) (s : ℂ) :
    bochnerLaplaceTransformℂ (-φ) s = -bochnerLaplaceTransformℂ φ s := by
  simp [bochnerLaplaceTransformℂ_def, integral_neg]

/-- `bochnerLaplaceTransformℂ` commutes with complex scalar multiplication. -/
@[simp, grind =]
theorem bochnerLaplaceTransformℂ_smul (c : ℂ) (φ : ℝ → E) (s : ℂ) :
    bochnerLaplaceTransformℂ (c • φ) s = c • bochnerLaplaceTransformℂ φ s := by
  rw [bochnerLaplaceTransformℂ_def, bochnerLaplaceTransformℂ_def, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  exact smul_comm _ c (φ t)

/-- Additivity of `bochnerLaplaceTransformℂ` on Laplace-integrable functions. -/
theorem bochnerLaplaceTransformℂ_add {φ ψ : ℝ → E} {s : ℂ}
    (hφ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • φ t) (Ioi 0))
    (hψ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • ψ t) (Ioi 0)) :
    bochnerLaplaceTransformℂ (φ + ψ) s =
      bochnerLaplaceTransformℂ φ s + bochnerLaplaceTransformℂ ψ s := by
  simp only [bochnerLaplaceTransformℂ_def, Pi.add_apply, smul_add]
  exact integral_add hφ hψ

/-- `bochnerLaplaceTransformℂ φ s` depends only on the values of `φ` on `Set.Ioi 0`. -/
theorem bochnerLaplaceTransformℂ_congr {φ ψ : ℝ → E} {s : ℂ} (h : EqOn φ ψ (Ioi 0)) :
    bochnerLaplaceTransformℂ φ s = bochnerLaplaceTransformℂ ψ s :=
  setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [h ht]

/-- Bridge from `LaplaceTransform.laplaceTransform` on real-valued functions to
`bochnerLaplaceTransformℂ` on `fun t ↦ (φ t : ℂ)`. -/
theorem bochnerLaplaceTransformℂ_ofReal_eq (φ : ℝ → ℝ) (s : ℂ) :
    LaplaceTransform.laplaceTransform φ s =
      bochnerLaplaceTransformℂ (fun t : ℝ ↦ (φ t : ℂ)) s := by
  rw [LaplaceTransform.laplaceTransform_def, bochnerLaplaceTransformℂ_def]
  simp_rw [smul_eq_mul]

/-- At real frequencies `(s : ℂ)`, `bochnerLaplaceTransformℂ` of `(φ · : ℂ)` agrees with
`bochnerLaplaceTransform`. -/
theorem bochnerLaplaceTransformℂ_ofReal_real (φ : ℝ → ℝ) (s : ℝ) :
    bochnerLaplaceTransformℂ (fun t : ℝ ↦ (φ t : ℂ)) (s : ℂ) =
      (bochnerLaplaceTransform (E := ℝ) φ s : ℂ) := by
  rw [← bochnerLaplaceTransformℂ_ofReal_eq φ (s : ℂ), ← bochnerLaplaceTransform_ofReal_eq φ s]

end BasicComplexLaplace

section ComplexLaplaceCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Complex-frequency Bochner Laplace transform of an exponentially weighted constant profile: for
$\mathrm{Re}(s + a) > 0$ and $c \in E$,
$\mathcal{L}(t \mapsto e^{-a t} c)(s) = (s + a)^{-1} c$. -/
theorem bochnerLaplaceTransformℂ_exp_neg_mul {a s : ℂ} (hsa : 0 < (s + a).re) (c : E) :
    bochnerLaplaceTransformℂ (fun t : ℝ ↦ Complex.exp (-a * (t : ℂ)) • c) s =
      (s + a)⁻¹ • c := by
  have hne : s + a ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hsa; exact lt_irrefl 0 hsa
  let F : ℝ → E := fun t ↦ (-(s + a)⁻¹ * Complex.exp (-(s + a) * (t : ℂ))) • c
  let f : ℝ → E := fun t ↦ Complex.exp (-s * (t : ℂ)) • (Complex.exp (-a * (t : ℂ)) • c)
  have hf_eq : ∀ t : ℝ, f t = Complex.exp (-(s + a) * (t : ℂ)) • c := fun t ↦ by
    dsimp only [f]
    rw [smul_smul, ← Complex.exp_add]
    congr 2; ring
  have hF_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (f t) t := fun t _ ↦ by
    have ht : HasDerivAt (fun u : ℝ ↦ -(s + a) * (u : ℂ)) (-(s + a)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(s + a))
    have hexp : HasDerivAt (fun u : ℝ ↦ -(s + a)⁻¹ * Complex.exp (-(s + a) * (u : ℂ)))
        (-(s + a)⁻¹ * (Complex.exp (-(s + a) * (t : ℂ)) * -(s + a))) t :=
      ht.cexp.const_mul (-(s + a)⁻¹)
    have hcoeff : -(s + a)⁻¹ * (Complex.exp (-(s + a) * (t : ℂ)) * -(s + a)) =
        Complex.exp (-(s + a) * (t : ℂ)) := by
      calc -(s + a)⁻¹ * (Complex.exp (-(s + a) * (t : ℂ)) * -(s + a))
          = ((s + a)⁻¹ * (s + a)) * Complex.exp (-(s + a) * (t : ℂ)) := by ring
        _ = Complex.exp (-(s + a) * (t : ℂ)) := by rw [inv_mul_cancel₀ hne, one_mul]
    rw [hf_eq t]
    exact (hexp.congr_deriv hcoeff).smul_const c
  have hf_int : IntegrableOn f (Ioi 0) := by
    have hreal : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s + a).re * t) * ‖c‖) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(s + a).re < 0) 0).mul_const ‖c‖
    refine hreal.mono' ?_ ?_
    · have hc : Continuous (fun t : ℝ ↦ Complex.exp (-(s + a) * (t : ℂ)) • c) :=
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).smul continuous_const
      exact (hc.congr fun t ↦ (hf_eq t).symm).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t _
      rw [hf_eq t, norm_smul, Complex.norm_exp]
      simp
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-(s + a).re * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -(s + a).re < 0))
    have hc_lim : Tendsto (fun t : ℝ ↦ Complex.exp (-(s + a) * (t : ℂ))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine hexp_lim.congr fun t ↦ ?_
      rw [Complex.norm_exp]
      congr 1
      simp
    have hm : Tendsto (fun t : ℝ ↦ -(s + a)⁻¹ * Complex.exp (-(s + a) * (t : ℂ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := -(s + a)⁻¹)).mul hc_lim
    simpa [F] using hm.smul_const c
  have hF_cont : ContinuousWithinAt F (Ici 0) 0 := by
    have hc : Continuous (fun t : ℝ ↦ (-(s + a)⁻¹ * Complex.exp (-(s + a) * (t : ℂ))) • c) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).smul continuous_const
    exact hc.continuousWithinAt
  have hibp := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hf_int hF_top
  change ∫ t in Ioi (0 : ℝ), f t = _
  rw [hibp]
  dsimp only [F]
  simp

/-- Complex-frequency Bochner Laplace transform of a derivative: if $h : \mathbb{R} \to E$ is
differentiable on $(0, \infty)$ with right limit $h(0)$ at $0^+$, and both
$t \mapsto e^{-s t} h(t)$ and $t \mapsto e^{-s t} h'(t)$ are integrable on $(0, \infty)$,
then $(\mathcal{L} h')(s) = s (\mathcal{L} h)(s) - h(0)$. -/
theorem bochnerLaplaceTransformℂ_deriv_of_tendsto {s : ℂ} {h : ℝ → E}
    (hdiff : ∀ t > 0, DifferentiableAt ℝ h t)
    (htend : Tendsto h (𝓝[>] 0) (𝓝 (h 0)))
    (hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • h t) (Ioi 0))
    (hderiv_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • deriv h t) (Ioi 0)) :
    bochnerLaplaceTransformℂ (deriv h) s = s • bochnerLaplaceTransformℂ h s - h 0 := by
  let F : ℝ → E := Function.update (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • h t) 0 (h 0)
  have hF_eq : ∀ t : ℝ, F t = Complex.exp (-s * (t : ℂ)) • h t := fun t ↦ by
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [F]
    · simp [F, Function.update_of_ne ht0]
  let F' : ℝ → E := fun t : ℝ ↦
    (-s) • (Complex.exp (-s * (t : ℂ)) • h t) + Complex.exp (-s * (t : ℂ)) • deriv h t
  have hF_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (F' t) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)))
        (Complex.exp (-s * (t : ℂ)) * (-s)) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -s * (u : ℂ)) (-s) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
      exact hlin.cexp
    have hprod := (hexp.smul (hdiff t ht).hasDerivAt).congr_deriv (add_comm _ _)
    refine (hprod.congr_of_eventuallyEq (Eventually.of_forall hF_eq)).congr_deriv ?_
    dsimp only [F']
    rw [smul_smul, mul_comm]
  have hF_int : IntegrableOn F (Ioi 0) :=
    hint.congr_fun (fun t _ ↦ (hF_eq t).symm) measurableSet_Ioi
  have hF'_int : IntegrableOn F' (Ioi 0) := (hint.smul (-s)).add hderiv_int
  have hF_top : Tendsto F atTop (𝓝 0) :=
    MeasureTheory.tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hF_deriv hF'_int hF_int
  have hF_cont : ContinuousWithinAt F (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have htend_exp : Tendsto (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))) (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
      have hc : Continuous (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have htend_F : Tendsto (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • h t)
        (𝓝[>] 0) (𝓝 ((1 : ℂ) • h 0)) := htend_exp.smul htend
    rw [one_smul, show h 0 = F 0 by simp [F]] at htend_F
    exact htend_F.congr fun t ↦ (hF_eq t).symm
  have hibp := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hF'_int hF_top
  rw [show F 0 = h 0 by simp [F], zero_sub] at hibp
  have hsplit : (∫ t in Ioi (0 : ℝ), F' t) =
      -(s • bochnerLaplaceTransformℂ h s) + bochnerLaplaceTransformℂ (deriv h) s := by
    change (∫ t in Ioi (0 : ℝ),
        (-s • (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • h t)) t +
          Complex.exp (-s * (t : ℂ)) • deriv h t) = _
    rw [integral_add (hint.smul (-s)) hderiv_int]
    simp only [Pi.smul_apply, neg_smul, integral_neg, integral_smul, bochnerLaplaceTransformℂ_def]
  rw [hsplit] at hibp
  calc bochnerLaplaceTransformℂ (deriv h) s
      = (-(s • bochnerLaplaceTransformℂ h s) + bochnerLaplaceTransformℂ (deriv h) s) +
          s • bochnerLaplaceTransformℂ h s := by abel
    _ = -h 0 + s • bochnerLaplaceTransformℂ h s := by rw [hibp]
    _ = s • bochnerLaplaceTransformℂ h s - h 0 := by abel

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
/-- Complex-frequency Laplace integral of $w^{\alpha - 1}$ for $\alpha > 0$ and
$\mathrm{Re}(z) > 0$:
$\int_0^\infty e^{-z w} w^{\alpha - 1}\,dw = \Gamma(\alpha) z^{-\alpha}$. -/
theorem integral_cexp_neg_mul_rpow {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : 0 < z.re) :
    (∫ w in Ioi (0 : ℝ), Complex.exp (-z * (w : ℂ)) * ((w ^ (α - 1) : ℝ) : ℂ)) =
      (Real.Gamma α : ℂ) * z ^ (-(α : ℂ)) := by
  let Ω : Set ℂ := {w : ℂ | 0 < w.re}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hΩ_pre : IsPreconnected Ω := (convex_halfSpace_re_gt 0).isPreconnected
  let F : ℂ → ℂ := fun w ↦
    ∫ t in Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * ((t ^ (α - 1) : ℝ) : ℂ)
  let F' : ℂ → ℝ → ℂ := fun w t ↦
    (-(t : ℂ)) * (Complex.exp (-w * (t : ℂ)) * ((t ^ (α - 1) : ℝ) : ℂ))
  have hint_pos : ∀ {r : ℝ}, 0 < r → ∀ {β : ℝ}, 0 < β →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-r * t) * t ^ (β - 1)) (Ioi 0) := by
    intro r hr β hβ
    have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := β - 1) (by linarith) one_pos hr
    refine h0.congr_fun (fun t (_ : 0 < t) ↦ ?_) measurableSet_Ioi
    dsimp only; rw [Real.rpow_one, mul_comm]
  have hF_diff : DifferentiableOn ℂ F Ω := by
    intro w₀ hw₀
    have hw₀_re : 0 < w₀.re := hw₀
    let r : ℝ := w₀.re / 2
    have hr : 0 < r := half_pos hw₀_re
    let bound : ℝ → ℝ := fun t ↦ Real.exp (-r * t) * t ^ ((α + 1) - 1)
    have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) :=
      hint_pos hr (by linarith)
    have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable
        (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * ((t ^ (α - 1) : ℝ) : ℂ))
        (volume.restrict (Ioi (0 : ℝ))) := by
      refine Eventually.of_forall fun w ↦ ?_
      have hm1 : Measurable (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ))) :=
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable)
      have hm2 : Measurable (fun t : ℝ ↦ ((t ^ (α - 1) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const _)
      exact (hm1.mul hm2).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Ioi (0 : ℝ))) := by
      have hm0 : Measurable (fun t : ℝ ↦ -(t : ℂ)) := Complex.continuous_ofReal.measurable.neg
      have hm1 : Measurable (fun t : ℝ ↦ Complex.exp (-w₀ * (t : ℂ))) :=
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable)
      have hm2 : Measurable (fun t : ℝ ↦ ((t ^ (α - 1) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const _)
      exact (hm0.mul (hm1.mul hm2)).aestronglyMeasurable
    have hF_int : Integrable
        (fun t : ℝ ↦ Complex.exp (-w₀ * (t : ℂ)) * ((t ^ (α - 1) : ℝ) : ℂ))
        (volume.restrict (Ioi (0 : ℝ))) := by
      refine (hint_pos hw₀_re hα).mono' (hF_meas.self_of_nhds) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
        with t (ht : 0 < t)
      have ht_nn : 0 ≤ t ^ (α - 1) := Real.rpow_nonneg ht.le _
      rw [norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.norm_real,
        Real.norm_of_nonneg ht_nn, neg_mul]
    have h_deriv : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ Metric.ball w₀ r,
        HasDerivAt (fun z : ℂ ↦ Complex.exp (-z * (t : ℂ)) * ((t ^ (α - 1) : ℝ) : ℂ))
          (F' w t) w := by
      refine Eventually.of_forall fun (t : ℝ) w _ ↦ ?_
      have hd : HasDerivAt (fun z : ℂ ↦ -z * (t : ℂ)) (-(t : ℂ)) w := by
        simpa [one_mul, neg_mul] using ((hasDerivAt_id w).neg).mul_const (t : ℂ)
      exact ((hd.cexp).mul_const ((t ^ (α - 1) : ℝ) : ℂ)).congr_deriv (by
        dsimp only [F']; ring)
    have h_bound : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ Metric.ball w₀ r,
        ‖F' w t‖ ≤ bound t := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
        with t (ht : 0 < t) w hw
      have hw_re : r < w.re := by
        have h1 : ‖w - w₀‖ < r := Complex.dist_eq w w₀ ▸ Metric.mem_ball.mp hw
        have h2 : |w.re - w₀.re| < r := (Complex.abs_re_le_norm (w - w₀)).trans_lt h1
        linarith [(abs_lt.mp h2).1, show w₀.re - r = r by dsimp [r]; ring]
      have ht_nn : 0 ≤ t ^ (α - 1) := Real.rpow_nonneg ht.le _
      have hrpow : t * t ^ (α - 1) = t ^ ((α + 1) - 1) := by
        calc t * t ^ (α - 1) = t ^ (1 : ℝ) * t ^ (α - 1) := by rw [Real.rpow_one]
          _ = t ^ (1 + (α - 1)) := (Real.rpow_add ht _ _).symm
          _ = t ^ ((α + 1) - 1) := by congr 1; ring
      dsimp only [F', bound]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le,
        Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.norm_real, Real.norm_of_nonneg ht_nn,
        ← mul_assoc, mul_comm t (Real.exp (-(w.re * t))), mul_assoc, hrpow, neg_mul]
      gcongr
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hr)
      hF_meas hF_int hF'_meas h_bound hbound_int h_deriv).2.differentiableAt.differentiableWithinAt
  let G : ℂ → ℂ := fun w ↦ (Real.Gamma α : ℂ) * w ^ (-(α : ℂ))
  have hG_diff : DifferentiableOn ℂ G Ω := fun w (hw : 0 < w.re) ↦ by
    have hmem : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    exact ((differentiableAt_id.cpow_const hmem).const_mul _).differentiableWithinAt
  have hF_an : AnalyticOnNhd ℂ F Ω := hF_diff.analyticOnNhd hΩ_open
  have hG_an : AnalyticOnNhd ℂ G Ω := hG_diff.analyticOnNhd hΩ_open
  have hreal : ∀ r : ℝ, 0 < r → F (r : ℂ) = G (r : ℂ) := fun r hr ↦ by
    have hre : (fun t : ℝ ↦ Complex.exp (-(r : ℂ) * (t : ℂ)) * ((t ^ (α - 1) : ℝ) : ℂ)) =
        fun t ↦ ((Real.exp (-r * t) * t ^ (α - 1) : ℝ) : ℂ) := by
      ext t; simp [Complex.ofReal_exp]
    have hI : (∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * t ^ (α - 1)) = Real.Gamma α * r ^ (-α) := by
      have hrw : (∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * t ^ (α - 1)) =
          ∫ t in Ioi (0 : ℝ), t ^ (α - 1) * Real.exp (-(r * t)) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [mul_comm, neg_mul]
      rw [hrw, Real.integral_rpow_mul_exp_neg_mul_Ioi hα hr, one_div, Real.inv_rpow hr.le,
        ← Real.rpow_neg hr.le, mul_comm]
    dsimp only [F, G]
    rw [hre, show (∫ t in Ioi (0 : ℝ), ((Real.exp (-r * t) * t ^ (α - 1) : ℝ) : ℂ)) =
        ((∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * t ^ (α - 1) : ℝ) : ℂ) from integral_ofReal, hI]
    push_cast
    rw [Complex.ofReal_cpow hr.le, Complex.ofReal_neg]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    let r : ℝ := 1 + ε / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_mem : (r : ℂ) ∈ Metric.ball (1 : ℂ) ε ∩ {(1 : ℂ)}ᶜ := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, Complex.dist_eq,
          show (r : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) by dsimp [r]; push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
        linarith
      · intro heq
        have h1 : r = 1 := Complex.ofReal_injective (by simpa using heq)
        dsimp [r] at h1; linarith
    exact ⟨(r : ℂ), hVU ⟨hball hr_mem.1, hr_mem.2⟩, hreal r hr_pos⟩
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hG_an hΩ_pre
    (by norm_num : (0 : ℝ) < (1 : ℂ).re) hfreq hz

private lemma temperedIntegral_laplace_fubiniℂ {α ρ : ℝ} {s : ℂ} {v : ℝ → E}
    (hα : 0 < α) (hsρ : 0 < s.re + ρ)
    (hv : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • v t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • temperedIntegral α ρ 0 v t) (Ioi 0) ∧
      bochnerLaplaceTransformℂ (temperedIntegral α ρ 0 v) s =
        (s + (ρ : ℂ)) ^ (-(α : ℂ)) • bochnerLaplaceTransformℂ v s := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let g : ℝ → E := fun u ↦ Complex.exp (-s * (u : ℂ)) • v u
  have hg : Integrable g μ := hv
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let κ : ℝ × ℝ → ℂ := fun p ↦
    (Real.Gamma α : ℂ)⁻¹ * Complex.exp (-(s + (ρ : ℂ)) * ((p.1 - p.2 : ℝ) : ℂ)) *
      (((p.1 - p.2) ^ (α - 1) : ℝ) : ℂ)
  let K : ℝ × ℝ → E := S.indicator fun p ↦ κ p • g p.2
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  let φ : ℝ → ℂ := fun w ↦
    Complex.exp (-(s + (ρ : ℂ)) * (w : ℂ)) * ((w ^ (α - 1) : ℝ) : ℂ)
  let φ_norm : ℝ → ℝ := fun w ↦ Real.exp (-(s.re + ρ) * w) * w ^ (α - 1)
  have hφ_norm_int : IntegrableOn φ_norm (Ioi 0) := by
    have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := α - 1)
      (by linarith) one_pos hsρ
    refine h0.congr_fun (fun w (_ : 0 < w) ↦ ?_) measurableSet_Ioi
    dsimp only [φ_norm]
    rw [Real.rpow_one, mul_comm]
  have hφ_int : IntegrableOn φ (Ioi 0) := by
    have hm : AEStronglyMeasurable φ (volume.restrict (Ioi (0 : ℝ))) :=
      ((Complex.continuous_exp.measurable.comp
        (measurable_const.mul Complex.continuous_ofReal.measurable)).mul
        (Complex.continuous_ofReal.measurable.comp
          (measurable_id.pow_const _))).aestronglyMeasurable
    refine hφ_norm_int.mono' hm ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
      with w (hw : 0 < w)
    have hwnn : 0 ≤ w ^ (α - 1) := Real.rpow_nonneg hw.le _
    dsimp only [φ, φ_norm]
    rw [norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.norm_real, Real.norm_of_nonneg hwnn, neg_mul]
  have hφ_val : (∫ w in Ioi (0 : ℝ), φ w) = (Real.Gamma α : ℂ) * (s + (ρ : ℂ)) ^ (-(α : ℂ)) :=
    integral_cexp_neg_mul_rpow hα (by simpa using hsρ)
  have hφ_norm_val : (∫ w in Ioi (0 : ℝ), φ_norm w) = Real.Gamma α * (s.re + ρ) ^ (-α) := by
    have hrew : (∫ w in Ioi (0 : ℝ), φ_norm w) =
        ∫ w in Ioi (0 : ℝ), w ^ (α - 1) * Real.exp (-((s.re + ρ) * w)) :=
      setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
        dsimp only [φ_norm]; rw [mul_comm, neg_mul]
    rw [hrew, Real.integral_rpow_mul_exp_neg_mul_Ioi hα hsρ, one_div,
      Real.inv_rpow hsρ.le, ← Real.rpow_neg hsρ.le, mul_comm]
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    refine AEStronglyMeasurable.indicator ?_ hS
    have hsub : Measurable fun p : ℝ × ℝ ↦ ((p.1 - p.2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp (measurable_fst.sub measurable_snd)
    have hm : Measurable κ :=
      (measurable_const.mul
        (Complex.continuous_exp.measurable.comp (measurable_const.mul hsub))).mul
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_fst.sub measurable_snd).pow_const _))
    exact hm.aestronglyMeasurable.smul hg.aestronglyMeasurable.comp_snd
  have hκ_ind_eq : ∀ u : ℝ,
      (Ioi u).indicator (fun t ↦ κ (t, u)) =
        fun t ↦ (Real.Gamma α : ℂ)⁻¹ * (Ioi 0).indicator φ (t - u) := fun u ↦ by
    ext t
    by_cases hut : u < t
    · have htu0 : 0 < t - u := sub_pos.mpr hut
      simp [κ, φ, indicator_of_mem (show t ∈ Ioi u from hut),
        indicator_of_mem (show t - u ∈ Ioi 0 from htu0), mul_assoc]
    · have htu0 : ¬ (t - u ∈ Ioi 0) := fun h ↦ hut (sub_pos.mp h)
      simp [indicator_of_notMem (show ¬ (t ∈ Ioi u) from hut), indicator_of_notMem htu0]
  have hκ_norm_ind_eq : ∀ u : ℝ,
      (Ioi u).indicator (fun t ↦ ‖κ (t, u)‖) =
        fun t ↦ (Real.Gamma α)⁻¹ * (Ioi 0).indicator φ_norm (t - u) := fun u ↦ by
    ext t
    by_cases hut : u < t
    · have htu0 : 0 < t - u := sub_pos.mpr hut
      have hwnn : 0 ≤ (t - u) ^ (α - 1) := Real.rpow_nonneg htu0.le _
      rw [indicator_of_mem (show t ∈ Ioi u from hut),
        indicator_of_mem (show t - u ∈ Ioi 0 from htu0)]
      dsimp only [κ, φ_norm]
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hGα.le,
        Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.norm_real, Real.norm_of_nonneg hwnn, neg_mul, mul_assoc]
    · have htu0 : ¬ (t - u ∈ Ioi 0) := fun h ↦ hut (sub_pos.mp h)
      simp [indicator_of_notMem (show ¬ (t ∈ Ioi u) from hut), indicator_of_notMem htu0]
  have hκ_int_slice : ∀ u : ℝ, IntegrableOn (fun t ↦ κ (t, u)) (Ioi u) := fun u ↦ by
    rw [← integrable_indicator_iff measurableSet_Ioi, hκ_ind_eq u]
    exact (((integrable_indicator_iff measurableSet_Ioi).mpr hφ_int).comp_sub_right u).const_mul _
  have hκ_val_slice : ∀ u : ℝ, (∫ t in Ioi u, κ (t, u)) = (s + (ρ : ℂ)) ^ (-(α : ℂ)) := fun u ↦ by
    calc (∫ t in Ioi u, κ (t, u))
        = ∫ t : ℝ, (Ioi u).indicator (fun t ↦ κ (t, u)) t :=
          (integral_indicator measurableSet_Ioi).symm
      _ = ∫ t : ℝ, (Real.Gamma α : ℂ)⁻¹ * (Ioi 0).indicator φ (t - u) := by rw [hκ_ind_eq u]
      _ = (Real.Gamma α : ℂ)⁻¹ * ∫ t : ℝ, (Ioi 0).indicator φ (t - u) := integral_const_mul _ _
      _ = (Real.Gamma α : ℂ)⁻¹ * ∫ w : ℝ, (Ioi 0).indicator φ w := by
          rw [integral_sub_right_eq_self (fun w ↦ (Ioi 0).indicator φ w) u]
      _ = (Real.Gamma α : ℂ)⁻¹ * ∫ w in Ioi (0 : ℝ), φ w := by
          rw [integral_indicator measurableSet_Ioi]
      _ = (s + (ρ : ℂ)) ^ (-(α : ℂ)) := by
          rw [hφ_val, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hGα.ne'), one_mul]
  have hκ_norm_val_slice : ∀ u : ℝ, (∫ t in Ioi u, ‖κ (t, u)‖) = (s.re + ρ) ^ (-α) := fun u ↦ by
    calc (∫ t in Ioi u, ‖κ (t, u)‖)
        = ∫ t : ℝ, (Ioi u).indicator (fun t ↦ ‖κ (t, u)‖) t :=
          (integral_indicator measurableSet_Ioi).symm
      _ = ∫ t : ℝ, (Real.Gamma α)⁻¹ * (Ioi 0).indicator φ_norm (t - u) := by
          rw [hκ_norm_ind_eq u]
      _ = (Real.Gamma α)⁻¹ * ∫ t : ℝ, (Ioi 0).indicator φ_norm (t - u) := integral_const_mul _ _
      _ = (Real.Gamma α)⁻¹ * ∫ w : ℝ, (Ioi 0).indicator φ_norm w := by
          rw [integral_sub_right_eq_self (fun w ↦ (Ioi 0).indicator φ_norm w) u]
      _ = (Real.Gamma α)⁻¹ * ∫ w in Ioi (0 : ℝ), φ_norm w := by
          rw [integral_indicator measurableSet_Ioi]
      _ = (s.re + ρ) ^ (-α) := by
          rw [hφ_norm_val, ← mul_assoc, inv_mul_cancel₀ hGα.ne', one_mul]
  have hK_slice_u : ∀ u ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ),
      K (t, u) = (Ioi u).indicator (fun t ↦ κ (t, u) • g u) t := fun u _ t _ ↦ by
    by_cases hut : u < t <;> simp [K, S, hut]
  have hK_int : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with u hu
      have hsub : Ioi u ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hu.le
      have hint : Integrable ((Ioi u).indicator fun t ↦ κ (t, u) • g u) μ := by
        rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub]
        exact (hκ_int_slice u).smul_const (g u)
      exact hint.congr (by
        filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
        exact (hK_slice_u u hu t ht).symm)
    · refine (hg.norm.const_mul ((s.re + ρ) ^ (-α))).congr ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with u hu
      have hsub : Ioi u ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hu.le
      have heq_norm : (∫ t, ‖K (t, u)‖ ∂μ) = ∫ t in Ioi u, ‖κ (t, u)‖ * ‖g u‖ := by
        calc (∫ t, ‖K (t, u)‖ ∂μ)
            = ∫ t, (Ioi u).indicator (fun t ↦ ‖κ (t, u)‖ * ‖g u‖) t ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
                with t ht
              rw [hK_slice_u u hu t ht, norm_indicator_eq_indicator_norm]
              by_cases hut : t ∈ Ioi u
              · rw [indicator_of_mem hut, indicator_of_mem hut, norm_smul]
              · simp [indicator_of_notMem hut]
          _ = ∫ t in Ioi u, ‖κ (t, u)‖ * ‖g u‖ := by
              rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset hsub]
      rw [heq_norm, integral_mul_const, hκ_norm_val_slice u, mul_comm]
  have hK_left : ∀ t ∈ Ioi (0 : ℝ),
      (∫ u, K (t, u) ∂μ) = Complex.exp (-s * (t : ℂ)) • temperedIntegral α ρ 0 v t := by
    intro t _
    have hsub : Ioo 0 t ⊆ Ioi (0 : ℝ) := Ioo_subset_Ioi_self
    have hpt : (∫ u, K (t, u) ∂μ) = ∫ u in Ioo 0 t, κ (t, u) • g u := by
      have h1 : (∫ u, K (t, u) ∂μ) =
          ∫ u in Ioi (0 : ℝ), (Ioo 0 t).indicator (fun u ↦ κ (t, u) • g u) u := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        by_cases hut : u < t
        · simp [K, S, hut, indicator_of_mem (show u ∈ Ioo 0 t from ⟨hu, hut⟩)]
        · simp [K, S, hut]
      rw [h1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    rw [hpt, temperedIntegral_eq_integral, ← integral_smul, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    dsimp only [κ, g]
    rw [smul_smul, smul_smul,
      ← Complex.coe_smul ((Real.Gamma α)⁻¹ * (Real.exp (-ρ * (t - u)) * (t - u) ^ (α - 1))) (v u),
      smul_smul]
    congr 1
    have hexp : Complex.exp (-(s + (ρ : ℂ)) * ((t - u : ℝ) : ℂ)) * Complex.exp (-s * (u : ℂ)) =
        Complex.exp (-s * (t : ℂ)) * (Real.exp (-ρ * (t - u)) : ℂ) := by
      rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc (Real.Gamma α : ℂ)⁻¹ * Complex.exp (-(s + (ρ : ℂ)) * ((t - u : ℝ) : ℂ)) *
          (((t - u) ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ))
        = (Real.Gamma α : ℂ)⁻¹ *
            (Complex.exp (-(s + (ρ : ℂ)) * ((t - u : ℝ) : ℂ)) * Complex.exp (-s * (u : ℂ))) *
            (((t - u) ^ (α - 1) : ℝ) : ℂ) := by ring
      _ = Complex.exp (-s * (t : ℂ)) *
            (((Real.Gamma α)⁻¹ * (Real.exp (-ρ * (t - u)) * (t - u) ^ (α - 1)) : ℝ) : ℂ) := by
          rw [hexp]; push_cast; ring
  have hK_right : ∀ u ∈ Ioi (0 : ℝ),
      (∫ t, K (t, u) ∂μ) = (s + (ρ : ℂ)) ^ (-(α : ℂ)) • g u := fun u hu ↦ by
    have hsub : Ioi u ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hu.le
    have h1 : (∫ t, K (t, u) ∂μ) = ∫ t in Ioi u, κ (t, u) • g u := by
      have hpt : (∫ t, K (t, u) ∂μ) =
          ∫ t in Ioi (0 : ℝ), (Ioi u).indicator (fun t ↦ κ (t, u) • g u) t :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hK_slice_u u hu t ht
      rw [hpt, integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset hsub]
    rw [h1, integral_smul_const, hκ_val_slice u]
  have hint_out : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • temperedIntegral α ρ 0 v t) (Ioi 0) :=
    hK_int.integral_prod_left.congr (by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
      exact hK_left t ht)
  refine ⟨hint_out, ?_⟩
  rw [bochnerLaplaceTransformℂ_def, bochnerLaplaceTransformℂ_def, ← integral_smul]
  calc (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) • temperedIntegral α ρ 0 v t)
      = ∫ t, ∫ u, K (t, u) ∂μ ∂μ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (hK_left t ht).symm
    _ = ∫ u, ∫ t, K (t, u) ∂μ ∂μ :=
        integral_integral_swap (f := fun t u ↦ K (t, u)) hK_int
    _ = ∫ u in Ioi (0 : ℝ), (s + (ρ : ℂ)) ^ (-(α : ℂ)) • g u :=
        setIntegral_congr_fun measurableSet_Ioi hK_right

/-- Complex-frequency half-line Laplace integrability of the tempered fractional integral:
for $\alpha > 0$ and $\mathrm{Re}(s) + \rho > 0$, if $t \mapsto e^{-s t} v(t)$ is
integrable on $(0, \infty)$, then so is $t \mapsto e^{-s t} ({}^T I_0^{\alpha, \rho} v)(t)$. -/
theorem integrableOn_cexp_neg_mul_temperedIntegral {α ρ : ℝ} {s : ℂ} {v : ℝ → E}
    (hα : 0 < α) (hsρ : 0 < s.re + ρ)
    (hv : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • v t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • temperedIntegral α ρ 0 v t)
      (Ioi 0) :=
  (temperedIntegral_laplace_fubiniℂ hα hsρ hv).1

/-- **Complex-frequency Laplace transform of the tempered fractional integral**
(`\label{transf:laplace:tempered}`, part 1): for $\alpha > 0$ and $\mathrm{Re}(s) + \rho > 0$,
if $t \mapsto e^{-s t} v(t)$ is integrable on $(0, \infty)$, then
$\mathcal{L}[{}^T I_0^{\alpha, \rho} v](s) = (s + \rho)^{-\alpha} \mathcal{L}[v](s)$. -/
theorem bochnerLaplaceTransformℂ_temperedIntegral {α ρ : ℝ} {s : ℂ} {v : ℝ → E}
    (hα : 0 < α) (hsρ : 0 < s.re + ρ)
    (hv : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • v t) (Ioi 0)) :
    bochnerLaplaceTransformℂ (temperedIntegral α ρ 0 v) s =
      (s + (ρ : ℂ)) ^ (-(α : ℂ)) • bochnerLaplaceTransformℂ v s :=
  (temperedIntegral_laplace_fubiniℂ hα hsρ hv).2

omit [CompleteSpace E] in
private lemma integrableOn_cexp_neg_mul_firstTemperedDeriv {ρ : ℝ} {s : ℂ} {v : ℝ → E}
    (hv_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • v t) (Ioi 0))
    (hv'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • deriv v t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • firstTemperedDeriv ρ v t) (Ioi 0) := by
  have hsum : IntegrableOn
      (fun t : ℝ ↦ ρ • (Complex.exp (-s * (t : ℂ)) • v t) +
        Complex.exp (-s * (t : ℂ)) • deriv v t) (Ioi 0) :=
    (hv_int.smul ρ).add hv'_int
  refine hsum.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [firstTemperedDeriv_def, smul_add, smul_comm _ ρ]

/-- Complex-frequency half-line Laplace integrability of the Caputo tempered fractional
derivative: for $\alpha < 1$ and $\mathrm{Re}(s) + \rho > 0$, if
$t \mapsto e^{-s t} v(t)$ and $t \mapsto e^{-s t} v'(t)$ are integrable on $(0, \infty)$, then
so is $t \mapsto e^{-s t} ({}^T D_0^{\alpha, \rho} v)(t)$. -/
theorem integrableOn_cexp_neg_mul_caputoTemperedDeriv {α ρ : ℝ} {s : ℂ} {v : ℝ → E}
    (hα1 : α < 1) (hsρ : 0 < s.re + ρ)
    (hv_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • v t) (Ioi 0))
    (hv'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • deriv v t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • caputoTemperedDeriv α ρ 0 v t)
      (Ioi 0) := by
  simpa only [caputoTemperedDeriv_def] using
    integrableOn_cexp_neg_mul_temperedIntegral (by linarith) hsρ
      (integrableOn_cexp_neg_mul_firstTemperedDeriv hv_int hv'_int)

/-- **Complex-frequency Laplace transform of the Caputo tempered fractional derivative**
(`\label{transf:laplace:tempered}`, part 2): for $\alpha < 1$ and $\mathrm{Re}(s) + \rho > 0$,
if $v$ is differentiable on $(0, \infty)$ with right limit $v(0)$ at $0^+$, and both
$t \mapsto e^{-s t} v(t)$ and $t \mapsto e^{-s t} v'(t)$ are integrable on $(0, \infty)$, then
$\mathcal{L}[{}^T D_0^{\alpha, \rho} v](s) =
(s + \rho)^\alpha \mathcal{L}[v](s) - (s + \rho)^{\alpha - 1} v(0)$. -/
theorem bochnerLaplaceTransformℂ_caputoTemperedDeriv {α ρ : ℝ} {s : ℂ} {v : ℝ → E}
    (hα1 : α < 1) (hsρ : 0 < s.re + ρ)
    (hv_diff : ∀ t > 0, DifferentiableAt ℝ v t)
    (hv_tend : Tendsto v (𝓝[>] 0) (𝓝 (v 0)))
    (hv_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • v t) (Ioi 0))
    (hv'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • deriv v t) (Ioi 0)) :
    bochnerLaplaceTransformℂ (caputoTemperedDeriv α ρ 0 v) s =
      (s + (ρ : ℂ)) ^ (α : ℂ) • bochnerLaplaceTransformℂ v s -
        (s + (ρ : ℂ)) ^ ((α - 1 : ℝ) : ℂ) • v 0 := by
  have h1α : 0 < 1 - α := by linarith
  have hf_int := integrableOn_cexp_neg_mul_firstTemperedDeriv (ρ := ρ) hv_int hv'_int
  have hL := bochnerLaplaceTransformℂ_temperedIntegral h1α hsρ hf_int
  have hcap : caputoTemperedDeriv α ρ 0 v =
      temperedIntegral (1 - α) ρ 0 (firstTemperedDeriv ρ v) :=
    funext (caputoTemperedDeriv_def α ρ 0 v)
  have hf_eq : firstTemperedDeriv ρ v = (ρ : ℂ) • v + deriv v := by
    ext t; simp [firstTemperedDeriv_def, Complex.coe_smul]
  have hv_smul_int : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • ((ρ : ℂ) • v) t) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hv_int.smul (ρ : ℂ)) (fun t _ ↦ ?_) measurableSet_Ioi
    exact smul_comm (ρ : ℂ) (Complex.exp (-s * (t : ℂ))) (v t)
  rw [hcap, hL, hf_eq, bochnerLaplaceTransformℂ_add hv_smul_int hv'_int,
    bochnerLaplaceTransformℂ_smul,
    bochnerLaplaceTransformℂ_deriv_of_tendsto hv_diff hv_tend hv_int hv'_int,
    show -((1 - α : ℝ) : ℂ) = ((α - 1 : ℝ) : ℂ) by push_cast; ring,
    ← add_sub_assoc, smul_sub, smul_add, smul_smul, smul_smul]
  have hne : s + (ρ : ℂ) ≠ 0 := fun h0 ↦ by
    have hr := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hr
    linarith
  have hpow : (s + (ρ : ℂ)) ^ ((α - 1 : ℝ) : ℂ) * ((ρ : ℂ) + s) =
      (s + (ρ : ℂ)) ^ (α : ℂ) := by
    calc (s + (ρ : ℂ)) ^ ((α - 1 : ℝ) : ℂ) * ((ρ : ℂ) + s)
        = (s + (ρ : ℂ)) ^ ((α - 1 : ℝ) : ℂ) * (s + (ρ : ℂ)) ^ (1 : ℂ) := by
          rw [Complex.cpow_one, add_comm (ρ : ℂ) s]
      _ = (s + (ρ : ℂ)) ^ (((α - 1 : ℝ) : ℂ) + 1) := (Complex.cpow_add _ _ hne).symm
      _ = (s + (ρ : ℂ)) ^ (α : ℂ) := by congr 1; push_cast; ring
  rw [← add_smul, ← mul_add, hpow]

end ComplexLaplaceCalculus

section ScalarComplexLaplace

private lemma temperedIntegral_ofReal_eq (α ρ a : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    temperedIntegral α ρ a (fun x : ℝ ↦ (v x : ℂ)) t =
      Complex.ofReal (temperedIntegral α ρ a v t) := by
  rw [temperedIntegral_eq_integral, temperedIntegral_eq_integral]
  have heq : (fun s : ℝ ↦ (Real.exp (-ρ * (t - s)) * (t - s) ^ (α - 1)) • (v s : ℂ)) =
      fun s : ℝ ↦ Complex.ofReal ((Real.exp (-ρ * (t - s)) * (t - s) ^ (α - 1)) * v s) := by
    ext s
    rw [Complex.real_smul]
    simp
  rw [heq,
    show (∫ s in Ioo a t, Complex.ofReal ((Real.exp (-ρ * (t - s)) * (t - s) ^ (α - 1)) * v s)) =
        Complex.ofReal (∫ s in Ioo a t, (Real.exp (-ρ * (t - s)) * (t - s) ^ (α - 1)) * v s) from
      integral_ofReal]
  simp [Complex.real_smul]

/-- Complex-frequency Laplace transform of the tempered fractional integral on
`LaplaceTransform.laplaceTransform` (`\label{transf:laplace:tempered}`, part 1) for
$s \in \mathbb{C}$ with $\mathrm{Re}(s) + \rho > 0$. -/
theorem laplaceTransform_temperedIntegral {α ρ : ℝ} {s : ℂ} {v : ℝ → ℝ}
    (hα : 0 < α) (hsρ : 0 < s.re + ρ)
    (hv : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (v t : ℂ)) (Ioi 0)) :
    LaplaceTransform.laplaceTransform (temperedIntegral α ρ 0 v) s =
      (s + (ρ : ℂ)) ^ (-(α : ℂ)) * LaplaceTransform.laplaceTransform v s := by
  have hvC : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • (v t : ℂ)) (Ioi 0) := by
    simpa [smul_eq_mul] using hv
  have hL := bochnerLaplaceTransformℂ_temperedIntegral hα hsρ hvC
  have hcongr : bochnerLaplaceTransformℂ (temperedIntegral α ρ 0 fun x : ℝ ↦ (v x : ℂ)) s =
      bochnerLaplaceTransformℂ (fun t : ℝ ↦ Complex.ofReal (temperedIntegral α ρ 0 v t)) s :=
    bochnerLaplaceTransformℂ_congr fun t _ ↦ temperedIntegral_ofReal_eq α ρ 0 v t
  rw [bochnerLaplaceTransformℂ_ofReal_eq, bochnerLaplaceTransformℂ_ofReal_eq, ← hcongr, hL,
    smul_eq_mul]

/-- Complex-frequency Laplace transform of the Caputo tempered fractional derivative on
`LaplaceTransform.laplaceTransform` (`\label{transf:laplace:tempered}`, part 2) for
$s \in \mathbb{C}$ with $\mathrm{Re}(s) + \rho > 0$. -/
theorem laplaceTransform_caputoTemperedDeriv {α ρ : ℝ} {s : ℂ} {v : ℝ → ℝ}
    (hα1 : α < 1) (hsρ : 0 < s.re + ρ)
    (hv_diff : ∀ t > 0, DifferentiableAt ℝ v t)
    (hv_tend : Tendsto v (𝓝[>] 0) (𝓝 (v 0)))
    (hv_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (v t : ℂ)) (Ioi 0))
    (hv'_int : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * Complex.ofReal (deriv v t)) (Ioi 0)) :
    LaplaceTransform.laplaceTransform (caputoTemperedDeriv α ρ 0 v) s =
      (s + (ρ : ℂ)) ^ (α : ℂ) * LaplaceTransform.laplaceTransform v s -
        (s + (ρ : ℂ)) ^ ((α - 1 : ℝ) : ℂ) * (v 0 : ℂ) := by
  let vC : ℝ → ℂ := fun t ↦ (v t : ℂ)
  have hvC_diff : ∀ t > 0, DifferentiableAt ℝ vC t := fun t ht ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hv_diff t ht).hasDerivAt).differentiableAt
  have hvC_tend : Tendsto vC (𝓝[>] 0) (𝓝 (vC 0)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hv_tend
  have hderiv_eq : ∀ t > 0, deriv vC t = Complex.ofReal (deriv v t) := fun t ht ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hv_diff t ht).hasDerivAt).deriv
  have hvC_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • vC t) (Ioi 0) := by
    simpa [vC, smul_eq_mul] using hv_int
  have hvC'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • deriv vC t) (Ioi 0) := by
    refine IntegrableOn.congr_fun hv'_int (fun t ht ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul, hderiv_eq t ht]
  have hL := bochnerLaplaceTransformℂ_caputoTemperedDeriv hα1 hsρ hvC_diff hvC_tend hvC_int hvC'_int
  have hcap_eq : ∀ t ∈ Ioi (0 : ℝ),
      caputoTemperedDeriv α ρ 0 vC t = Complex.ofReal (caputoTemperedDeriv α ρ 0 v t) :=
    fun t _ ↦ by
      rw [caputoTemperedDeriv_def, caputoTemperedDeriv_def, ← temperedIntegral_ofReal_eq,
        temperedIntegral_eq_integral, temperedIntegral_eq_integral]
      refine congrArg ((Real.Gamma (1 - α))⁻¹ • ·)
        (setIntegral_congr_fun (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) t)) fun u hu ↦ ?_)
      simp only [firstTemperedDeriv_def, vC, hderiv_eq u hu.1, Complex.real_smul, smul_eq_mul]
      push_cast; rfl
  have hcongr : bochnerLaplaceTransformℂ (caputoTemperedDeriv α ρ 0 vC) s =
      bochnerLaplaceTransformℂ (fun t : ℝ ↦ Complex.ofReal (caputoTemperedDeriv α ρ 0 v t)) s :=
    bochnerLaplaceTransformℂ_congr hcap_eq
  rw [bochnerLaplaceTransformℂ_ofReal_eq, bochnerLaplaceTransformℂ_ofReal_eq, ← hcongr, hL,
    smul_eq_mul, smul_eq_mul]

end ScalarComplexLaplace

end ComplexLaplace

end Papers.arxiv_2412_05349
