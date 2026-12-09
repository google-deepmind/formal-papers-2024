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

public import PaperLib.Analysis.SpecialFunctions.MatrixMittagLeffler
public import Papers.arxiv_2412_05349.TemperedComplexLaplace

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Tempered Mittag-Leffler Kernels and Duhamel Variation-of-Constants Formula

Formalizes the tempered matrix Mittag-Leffler Laplace transform identities (`\label{nos}`, in both
complex-frequency `s : ℂ` and real-frequency `s : ℝ` forms), resolvent invertibility, the tempered
Duhamel kernel and convolution, and the variation-of-constants formula (`\label{sol25fps}`,
`\label{ygalm}`) from Section 3 (`\label{Sec:3}`) of Ilyasse Lamrani, Hanaa Zitane, and Delfim F. M.
Torres, *Controllability and observability of tempered fractional differential systems*
(`arXiv:2412.05349`).

## Main declarations

- `Papers.arxiv_2412_05349.isUnit_rpow_add_smul_one_sub`,
  `Papers.arxiv_2412_05349.isUnit_rpow_add_smul_one_sub_of_le`,
  `Papers.arxiv_2412_05349.det_rpow_add_smul_one_sub_ne_zero_of_le`,
  `Papers.arxiv_2412_05349.isUnit_cpow_add_smul_one_sub`,
  `Papers.arxiv_2412_05349.isUnit_cpow_add_smul_one_sub_of_le`,
  `Papers.arxiv_2412_05349.det_cpow_add_smul_one_sub_ne_zero_of_le`: resolvent invertibility of
  $(s + \rho)^\alpha I - A$.
- `Papers.arxiv_2412_05349.bochnerLaplaceTransformℂ_exp_neg_mul_mittagLefflerOne`,
  `Papers.arxiv_2412_05349.bochnerLaplaceTransformℂ_exp_neg_mul_rpow_mul_mittagLeffler`,
  `Papers.arxiv_2412_05349.laplaceTransform_exp_neg_mul_mittagLefflerOne`,
  `Papers.arxiv_2412_05349.laplaceTransform_exp_neg_mul_rpow_mul_mittagLeffler`,
  `Papers.arxiv_2412_05349.bochnerLaplaceTransform_exp_neg_mul_mittagLefflerOne`,
  `Papers.arxiv_2412_05349.bochnerLaplaceTransform_exp_neg_mul_rpow_mul_mittagLeffler` (and
  `_of_le` variants): complex- and real-frequency Laplace transforms of
  $e^{-\rho t} E_\alpha(t^\alpha A)$ and $e^{-\rho t} t^{\alpha - 1} E_{\alpha, \alpha}(t^\alpha A)$
  (`\label{nos}`).
- `Papers.arxiv_2412_05349.temperedDuhamelKernel`,
  `Papers.arxiv_2412_05349.temperedDuhamelConvolution`,
  `Papers.arxiv_2412_05349.temperedVariationOfConstants`: Duhamel propagator, forced response,
  and variation-of-constants formula (`\label{sol25fps}`).
- `Papers.arxiv_2412_05349.bochnerLaplaceTransform_temperedDuhamelConvolution`,
  `Papers.arxiv_2412_05349.bochnerLaplaceTransform_temperedVariationOfConstants`: unilateral
  Bochner Laplace transforms of the Duhamel convolution and variation-of-constants formula
  (`\label{ygalm}`).
- `Papers.arxiv_2412_05349.riemannLiouvilleIntegral_rpow_smul_mittagLeffler_mulVec`:
  Riemann-Liouville fractional integral of $r^{\beta - 1} E_{\alpha, \beta}(r^\alpha A) v$.

## Source correspondence

* `Lamrani-Zitane-Torres-rv.tex` (`\label{Sec:3}`):
  - `\label{nos}`: `isUnit_rpow_add_smul_one_sub`, `isUnit_rpow_add_smul_one_sub_of_le`,
    `det_rpow_add_smul_one_sub_ne_zero_of_le`, `isUnit_cpow_add_smul_one_sub`,
    `isUnit_cpow_add_smul_one_sub_of_le`, `det_cpow_add_smul_one_sub_ne_zero_of_le`,
    `integrableOn_exp_neg_mul_mittagLefflerOne`,
    `integrableOn_exp_neg_mul_rpow_mul_mittagLeffler`,
    `bochnerLaplaceTransform_exp_neg_mul_mittagLefflerOne`,
    `bochnerLaplaceTransform_exp_neg_mul_mittagLefflerOne_of_le`,
    `bochnerLaplaceTransform_exp_neg_mul_rpow_mul_mittagLeffler`,
    `bochnerLaplaceTransform_exp_neg_mul_rpow_mul_mittagLeffler_of_le`,
    `integrableOn_cexp_neg_mul_mittagLefflerOne`,
    `integrableOn_cexp_neg_mul_rpow_mul_mittagLeffler`,
    `bochnerLaplaceTransformℂ_exp_neg_mul_mittagLefflerOne`,
    `bochnerLaplaceTransformℂ_exp_neg_mul_mittagLefflerOne_of_le`,
    `bochnerLaplaceTransformℂ_exp_neg_mul_rpow_mul_mittagLeffler`,
    `bochnerLaplaceTransformℂ_exp_neg_mul_rpow_mul_mittagLeffler_of_le`,
    `laplaceTransform_exp_neg_mul_mittagLefflerOne`,
    `laplaceTransform_exp_neg_mul_rpow_mul_mittagLeffler`.
  - `\label{sol25fps}`, `\label{ygalm}`: `temperedDuhamelKernel`, `temperedDuhamelConvolution`,
    `temperedVariationOfConstants`, `bochnerLaplaceTransform_temperedDuhamelConvolution`,
    `bochnerLaplaceTransform_temperedVariationOfConstants`.
-/

public section

namespace Papers.arxiv_2412_05349

open Filter MeasureTheory Set
open scoped Matrix Topology

section Helpers

private noncomputable def mvL {n m : Type*} [Fintype m] (M : Matrix n m ℝ) :
    (m → ℝ) →L[ℝ] (n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := (M *ᵥ ·), map_add' := Matrix.mulVec_add M, map_smul' := Matrix.mulVec_smul M }

private lemma cont_exp (c : ℝ) : Continuous (fun t : ℝ ↦ Real.exp (c * t)) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

private lemma cont_mv {n m : Type*} [Fintype m] :
    Continuous (fun p : Matrix n m ℝ × (m → ℝ) ↦ p.1 *ᵥ p.2) :=
  continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_apply j).comp continuous_snd)

private lemma cont_mmv {n m : Type*} [Fintype n] [Fintype m] (B : Matrix n m ℝ) :
    Continuous (fun p : Matrix n n ℝ × (m → ℝ) ↦ (p.1 * B) *ᵥ p.2) := by
  have h : (fun p : Matrix n n ℝ × (m → ℝ) ↦ (p.1 * B) *ᵥ p.2) = fun p ↦ p.1 *ᵥ (B *ᵥ p.2) :=
    funext fun p ↦ (Matrix.mulVec_mulVec p.2 p.1 B).symm
  rw [h]; exact cont_mv.comp (continuous_fst.prodMk ((mvL B).continuous.comp continuous_snd))

private lemma cont_exp_mlOne {n : Type*} [Fintype n] [DecidableEq n] {α ρ T : ℝ} (hα : 0 < α)
    (A : Matrix n n ℝ) (w : n → ℝ) :
    ContinuousOn (fun t ↦ Real.exp (-ρ * t) • (NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ w))
      (Icc 0 T) := by
  simp only [NormedAlgebra.mittagLefflerOne_def]
  exact (cont_exp (-ρ)).continuousOn.smul (cont_mv.comp_continuousOn
    (((Matrix.continuousOn_mittagLeffler_rpow_smul hα 1 A).mono
      fun _ (h : _ ∈ Icc 0 T) ↦ h.1).prodMk continuousOn_const))

private lemma int_rpow_Ioo {γ t : ℝ} (hγ : -1 < γ) (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ s ^ γ) (Ioo 0 t) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
    (intervalIntegral.intervalIntegrable_rpow' hγ)

private lemma int_sub_rpow_Ioo {γ t : ℝ} (hγ : -1 < γ) (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ γ) (Ioo 0 t) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp (by simpa [sub_self] using
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) hγ).comp_sub_left t).symm)

private lemma int_beta_Ioo {a b u v : ℝ} (hu : -1 < u) (hv : -1 < v) (hab : a ≤ b) :
    IntegrableOn (fun s : ℝ ↦ (b - s) ^ u * (s - a) ^ v) (Ioo a b) :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
    (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := a) (q := b) hv hu)).congr_fun
    (fun _ hs ↦ by
      dsimp only; rw [abs_of_pos (sub_pos.mpr hs.1), abs_of_neg (sub_neg.mpr hs.2), neg_sub,
        mul_comm]) measurableSet_Ioo

private lemma int_rl_rpow {μ γ t : ℝ} (hμ : 0 < μ) (hγ : -1 < γ) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (μ - 1) / Real.Gamma μ * s ^ γ) (Ioo 0 t) ∧
      (∫ s in Ioo 0 t, (t - s) ^ (μ - 1) / Real.Gamma μ * s ^ γ) =
        Real.Gamma (γ + 1) / Real.Gamma (μ + γ + 1) * t ^ (μ + γ) :=
  ⟨IntegrableOn.congr_fun
    ((int_beta_Ioo (by linarith : -1 < μ - 1) hγ ht.le).const_mul (Real.Gamma μ)⁻¹)
    (fun _ _ ↦ by rw [sub_zero, div_eq_mul_inv]; ring) measurableSet_Ioo, by
    simpa only [MeasureTheory.riemannLiouvilleIntegral_def, sub_zero, smul_eq_mul] using
      MeasureTheory.riemannLiouvilleIntegral_sub_rpow hμ hγ ht⟩

private lemma int_Ioo_sub_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (f : ℝ → E) :
    (∫ τ in Ioo 0 r, f (r - τ)) = ∫ w in Ioo 0 r, f w := by
  have hc := intervalIntegral.integral_comp_sub_left f r (a := 0) (b := r)
  simp only [sub_self, sub_zero] at hc
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr, hc,
    intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo]

private lemma ind_Ioi_sub {E : Type*} [Zero E] (φ : ℝ → E) (τ : ℝ) :
    (Ioi τ).indicator (fun t ↦ φ (t - τ)) = fun t ↦ (Ioi 0).indicator φ (t - τ) := by
  ext t; by_cases ht : τ < t <;> simp [sub_pos, ht]

private lemma int_ind_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set ℝ} (hA : MeasurableSet A) (hAB : A ⊆ B) (f : ℝ → E) :
    (∫ x in B, A.indicator f x) = ∫ x in A, f x := by
  rw [integral_indicator hA, Measure.restrict_restrict_of_subset hAB]

section L2Helpers
open scoped Matrix.Norms.L2Operator

private noncomputable def mvR {n : Type*} [Fintype n] (v : n → ℝ) :
    Matrix n n ℝ →L[ℝ] (n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := (· *ᵥ v), map_add' := fun _ _ ↦ Matrix.add_mulVec _ _ _,
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec] }

private lemma norm_mv_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (v : n → ℝ) :
    ‖M *ᵥ v‖ ≤ (Fintype.card n : ℝ) * ‖M‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  calc |∑ j : n, M i j * v j| ≤ ∑ j : n, |M i j| * |v j| := by
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j ↦ M i j * v j) Finset.univ
    _ ≤ ∑ _j : n, ‖M‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ mul_le_mul
        (Matrix.norm_apply_le_l2_opNorm M i j) (norm_le_pi_norm v j) (abs_nonneg _) (norm_nonneg M)
    _ = (Fintype.card n : ℝ) * ‖M‖ * ‖v‖ := by simp [mul_assoc]

private lemma norm_pow_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (k : ℕ) :
    ‖M ^ k‖ ≤ ‖M‖ ^ k := by
  cases k with
  | zero => simpa using Matrix.l2_opNorm_one_le (n := n) (𝕜 := ℝ)
  | succ k => exact norm_pow_le' M (Nat.succ_pos k)

end L2Helpers
end Helpers

section ResolventAndLaplace
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_lt_rpow_add {α ρ s : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (A : Matrix n n ℝ) (hs : ‖A‖ ^ (1 / α) ≤ s) : 0 < s + ρ ∧ ‖A‖ < (s + ρ) ^ α := by
  have hpow : (‖A‖ ^ (1 / α)) ^ α = ‖A‖ := by
    rw [← Real.rpow_mul (norm_nonneg A), one_div_mul_cancel hα.ne', Real.rpow_one]
  refine ⟨by linarith [Real.rpow_nonneg (norm_nonneg A) (1 / α)], ?_⟩
  rw [← hpow]; exact Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg A) _) (by linarith) hα

/-- Resolvent invertibility when $\|A\|_2 < (s + \rho)^\alpha$. -/
theorem isUnit_rpow_add_smul_one_sub {α ρ s : ℝ} (hsρ : 0 < s + ρ) (A : Matrix n n ℝ)
    (hA : ‖A‖ < (s + ρ) ^ α) : IsUnit ((s + ρ) ^ α • (1 : Matrix n n ℝ) - A) :=
  NormedAlgebra.isUnit_rpow_smul_one_sub hsρ A hA

/-- Resolvent invertibility on $s \ge \|A\|_2^{1 / \alpha}$ for $\alpha, \rho > 0$. -/
theorem isUnit_rpow_add_smul_one_sub_of_le {α ρ s : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (A : Matrix n n ℝ) (hs : ‖A‖ ^ (1 / α) ≤ s) :
    IsUnit ((s + ρ) ^ α • (1 : Matrix n n ℝ) - A) :=
  let ⟨hsρ, hA⟩ := norm_lt_rpow_add hα hρ A hs; isUnit_rpow_add_smul_one_sub hsρ A hA

/-- Nonvanishing determinant $\det((s+\rho)^\alpha I - A) \neq 0$ for $s \ge \|A\|_2^{1/\alpha}$. -/
theorem det_rpow_add_smul_one_sub_ne_zero_of_le {α ρ s : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (A : Matrix n n ℝ) (hs : ‖A‖ ^ (1 / α) ≤ s) :
    ((s + ρ) ^ α • (1 : Matrix n n ℝ) - A).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rpow_add_smul_one_sub_of_le hα hρ A hs)).ne_zero

/-- Half-line Bochner Laplace integrability of $e^{-\rho t} E_\alpha(t^\alpha A)$. -/
theorem integrableOn_exp_neg_mul_mittagLefflerOne {α ρ s : ℝ} (hα : 0 < α) (hsρ : 0 < s + ρ)
    (A : Matrix n n ℝ) (hA : ‖A‖ < (s + ρ) ^ α) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) •
      (Real.exp (-ρ * t) • NormedAlgebra.mittagLefflerOne α (t ^ α • A))) (Ioi 0) :=
  (NormedAlgebra.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler hα zero_lt_one hsρ A hA).congr_fun
    (fun t _ ↦ by
      dsimp only
      rw [sub_self, Real.rpow_zero, mul_one, NormedAlgebra.mittagLefflerOne_def, smul_smul,
        ← Real.exp_add, show -s * t + -ρ * t = -(s + ρ) * t by ring]) measurableSet_Ioi

/-- Laplace integrability of $e^{-\rho t} t^{\alpha - 1} E_{\alpha,\alpha}(t^\alpha A)$. -/
theorem integrableOn_exp_neg_mul_rpow_mul_mittagLeffler {α ρ s : ℝ} (hα : 0 < α) (hsρ : 0 < s + ρ)
    (A : Matrix n n ℝ) (hA : ‖A‖ < (s + ρ) ^ α) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) •
      ((Real.exp (-ρ * t) * t ^ (α - 1)) • NormedAlgebra.mittagLeffler α α (t ^ α • A))) (Ioi 0) :=
  (NormedAlgebra.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler hα hα hsρ A hA).congr_fun
    (fun t _ ↦ by
      dsimp only; rw [smul_smul, ← mul_assoc, ← Real.exp_add,
        show -s * t + -ρ * t = -(s + ρ) * t by ring]) measurableSet_Ioi

/-- **Laplace transform of $e^{-\rho t} E_\alpha(t^\alpha A)$**. -/
theorem bochnerLaplaceTransform_exp_neg_mul_mittagLefflerOne {α ρ s : ℝ} (hα : 0 < α)
    (hsρ : 0 < s + ρ) (A : Matrix n n ℝ) (hA : ‖A‖ < (s + ρ) ^ α) :
    bochnerLaplaceTransform
        (fun t : ℝ ↦ Real.exp (-ρ * t) • NormedAlgebra.mittagLefflerOne α (t ^ α • A)) s =
      (s + ρ) ^ (α - 1) • ((s + ρ) ^ α • (1 : Matrix n n ℝ) - A)⁻¹ := by
  rw [bochnerLaplaceTransform_def, ← Matrix.integral_exp_neg_mul_mittagLefflerOne hα hsρ A hA]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [smul_smul, ← Real.exp_add, show -s * t + -ρ * t = -(s + ρ) * t by ring]

/-- Half-line form of `bochnerLaplaceTransform_exp_neg_mul_mittagLefflerOne`. -/
theorem bochnerLaplaceTransform_exp_neg_mul_mittagLefflerOne_of_le {α ρ s : ℝ} (hα : 0 < α)
    (hρ : 0 < ρ) (A : Matrix n n ℝ) (hs : ‖A‖ ^ (1 / α) ≤ s) :
    bochnerLaplaceTransform
        (fun t : ℝ ↦ Real.exp (-ρ * t) • NormedAlgebra.mittagLefflerOne α (t ^ α • A)) s =
      (s + ρ) ^ (α - 1) • ((s + ρ) ^ α • (1 : Matrix n n ℝ) - A)⁻¹ :=
  let ⟨hsρ, hA⟩ := norm_lt_rpow_add hα hρ A hs
  bochnerLaplaceTransform_exp_neg_mul_mittagLefflerOne hα hsρ A hA

/-- **Laplace transform of $e^{-\rho t} t^{\alpha-1} E_{\alpha,\alpha}(t^\alpha A)$**. -/
theorem bochnerLaplaceTransform_exp_neg_mul_rpow_mul_mittagLeffler {α ρ s : ℝ} (hα : 0 < α)
    (hsρ : 0 < s + ρ) (A : Matrix n n ℝ) (hA : ‖A‖ < (s + ρ) ^ α) :
    bochnerLaplaceTransform (fun t : ℝ ↦
        (Real.exp (-ρ * t) * t ^ (α - 1)) • NormedAlgebra.mittagLeffler α α (t ^ α • A)) s =
      ((s + ρ) ^ α • (1 : Matrix n n ℝ) - A)⁻¹ := by
  have hval := Matrix.integral_exp_neg_mul_rpow_mul_mittagLeffler hα hα hsρ A hA
  rw [sub_self, Real.rpow_zero, one_smul] at hval; rw [bochnerLaplaceTransform_def, ← hval]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [smul_smul, ← mul_assoc, ← Real.exp_add, show -s * t + -ρ * t = -(s + ρ) * t by ring]

/-- Half-line form of `bochnerLaplaceTransform_exp_neg_mul_rpow_mul_mittagLeffler`. -/
theorem bochnerLaplaceTransform_exp_neg_mul_rpow_mul_mittagLeffler_of_le {α ρ s : ℝ} (hα : 0 < α)
    (hρ : 0 < ρ) (A : Matrix n n ℝ) (hs : ‖A‖ ^ (1 / α) ≤ s) :
    bochnerLaplaceTransform (fun t : ℝ ↦
        (Real.exp (-ρ * t) * t ^ (α - 1)) • NormedAlgebra.mittagLeffler α α (t ^ α • A)) s =
      ((s + ρ) ^ α • (1 : Matrix n n ℝ) - A)⁻¹ :=
  let ⟨hsρ, hA⟩ := norm_lt_rpow_add hα hρ A hs
  bochnerLaplaceTransform_exp_neg_mul_rpow_mul_mittagLeffler hα hsρ A hA

private lemma l2_opNorm_map_ofReal_le (A : Matrix n n ℝ) :
    ‖A.map Complex.ofReal‖ ≤ ‖A‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  let xr : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ (x i).re)
  let xi : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ (x i).im)
  have hx_sq : ‖x‖ ^ 2 = ‖xr‖ ^ 2 + ‖xi‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hy_re : ∀ i : n, ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (A.map Complex.ofReal) x i).re =
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) A xr i := fun i ↦ by
    change (∑ j : n, (A i j : ℂ) * x.ofLp j).re = ∑ j : n, A i j * xr.ofLp j
    simp [xr, Complex.re_sum]
  have hy_im : ∀ i : n, ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (A.map Complex.ofReal) x i).im =
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) A xi i := fun i ↦ by
    change (∑ j : n, (A i j : ℂ) * x.ofLp j).im = ∑ j : n, A i j * xi.ofLp j
    simp [xi, Complex.im_sum]
  have hy_sq : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (A.map Complex.ofReal) x‖ ^ 2 =
      ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) A xr‖ ^ 2 +
        ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) A xi‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply, hy_re i, hy_im i, sq, sq]
  have hr_bd : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) A xr‖ ≤ ‖A‖ * ‖xr‖ := by
    simpa [← Matrix.cstar_norm_def A] using
      ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) A).le_opNorm xr
  have hi_bd : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) A xi‖ ≤ ‖A‖ * ‖xi‖ := by
    simpa [← Matrix.cstar_norm_def A] using
      ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) A).le_opNorm xi
  have hsq : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (A.map Complex.ofReal) x‖ ^ 2 ≤
      (‖A‖ * ‖x‖) ^ 2 := by
    calc ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (A.map Complex.ofReal) x‖ ^ 2
        = ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) A xr‖ ^ 2 +
            ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) A xi‖ ^ 2 := hy_sq
      _ ≤ (‖A‖ * ‖xr‖) ^ 2 + (‖A‖ * ‖xi‖) ^ 2 :=
          add_le_add (pow_le_pow_left₀ (norm_nonneg _) hr_bd 2)
            (pow_le_pow_left₀ (norm_nonneg _) hi_bd 2)
      _ = ‖A‖ ^ 2 * (‖xr‖ ^ 2 + ‖xi‖ ^ 2) := by ring
      _ = (‖A‖ * ‖x‖) ^ 2 := by rw [← hx_sq]; ring
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg A) (norm_nonneg x))

private lemma cpow_norm_gt_of_re {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : 0 < z.re)
    (A : Matrix n n ℝ) (hA : ‖A‖ < z.re ^ α) :
    z ≠ 0 ∧ ‖(z ^ (α : ℂ))⁻¹ • A.map Complex.ofReal‖ < 1 := by
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hznorm : ‖z ^ (α : ℂ)‖ = ‖z‖ ^ α := by
    rw [Complex.cpow_def_of_ne_zero hz0, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
      Real.rpow_def_of_pos (norm_pos_iff.mpr hz0)]
  have hre_le : z.re ^ α ≤ ‖z‖ ^ α :=
    Real.rpow_le_rpow hz.le (Complex.re_le_norm z) hα.le
  have hzα_pos : 0 < z.re ^ α := Real.rpow_pos_of_pos hz α
  refine ⟨hz0, ?_⟩
  rw [norm_smul, norm_inv, hznorm]
  calc (‖z‖ ^ α)⁻¹ * ‖A.map Complex.ofReal‖
      ≤ (z.re ^ α)⁻¹ * ‖A‖ :=
        mul_le_mul (inv_anti₀ hzα_pos hre_le) (l2_opNorm_map_ofReal_le A)
          (norm_nonneg _) (inv_nonneg.mpr hzα_pos.le)
    _ = ‖A‖ / z.re ^ α := by rw [inv_mul_eq_div]
    _ < 1 := (div_lt_one hzα_pos).mpr hA

/-- Complex-frequency resolvent invertibility when $\mathrm{Re}(s) + \rho > 0$ and
$\|A\|_2 < (\mathrm{Re}(s) + \rho)^\alpha$. -/
theorem isUnit_cpow_add_smul_one_sub {α ρ : ℝ} {s : ℂ} (hα : 0 < α) (hsρ : 0 < s.re + ρ)
    (A : Matrix n n ℝ) (hA : ‖A‖ < (s.re + ρ) ^ α) :
    IsUnit ((s + (ρ : ℂ)) ^ (α : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofReal) := by
  let z : ℂ := s + (ρ : ℂ)
  have hz : 0 < z.re := by simpa [z] using hsρ
  obtain ⟨hz0, hnorm⟩ := cpow_norm_gt_of_re hα hz A hA
  let w : ℂ := z ^ (α : ℂ)
  have hw0 : w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz0)
  let u : (Matrix n n ℂ)ˣ := Units.oneSub (w⁻¹ • A.map Complex.ofReal) hnorm
  have hsc : w⁻¹ • (w • (1 : Matrix n n ℂ) - A.map Complex.ofReal) = u.val := by
    rw [Units.val_oneSub, smul_sub, smul_smul, inv_mul_cancel₀ hw0, one_smul]
  have h1 :
      (w⁻¹ • (↑u⁻¹ : Matrix n n ℂ)) * (w • (1 : Matrix n n ℂ) - A.map Complex.ofReal) = 1 := by
    rw [smul_mul_assoc, ← mul_smul_comm, hsc, u.inv_mul]
  have h2 :
      (w • (1 : Matrix n n ℂ) - A.map Complex.ofReal) * (w⁻¹ • (↑u⁻¹ : Matrix n n ℂ)) = 1 := by
    rw [mul_smul_comm, ← smul_mul_assoc, hsc, u.mul_inv]
  exact ⟨⟨w • (1 : Matrix n n ℂ) - A.map Complex.ofReal, w⁻¹ • ↑u⁻¹, h2, h1⟩, rfl⟩

/-- Complex-frequency resolvent invertibility on $\mathrm{Re}(s) \ge \|A\|_2^{1 / \alpha}$ for
$\alpha, \rho > 0$. -/
theorem isUnit_cpow_add_smul_one_sub_of_le {α ρ : ℝ} {s : ℂ} (hα : 0 < α) (hρ : 0 < ρ)
    (A : Matrix n n ℝ) (hs : ‖A‖ ^ (1 / α) ≤ s.re) :
    IsUnit ((s + (ρ : ℂ)) ^ (α : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofReal) :=
  let ⟨hsρ, hA⟩ := norm_lt_rpow_add hα hρ A hs
  isUnit_cpow_add_smul_one_sub hα hsρ A hA

/-- Nonvanishing complex resolvent determinant $\det((s+\rho)^\alpha I - A) \neq 0$ for
$\mathrm{Re}(s) \ge \|A\|_2^{1/\alpha}$. -/
theorem det_cpow_add_smul_one_sub_ne_zero_of_le {α ρ : ℝ} {s : ℂ} (hα : 0 < α) (hρ : 0 < ρ)
    (A : Matrix n n ℝ) (hs : ‖A‖ ^ (1 / α) ≤ s.re) :
    ((s + (ρ : ℂ)) ^ (α : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofReal).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cpow_add_smul_one_sub_of_le hα hρ A hs)).ne_zero

private noncomputable def mapOfRealCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.map Complex.ofReal
      map_add' := fun M N ↦ by ext i j; simp
      map_smul' := fun c M ↦ by ext i j; simp [Complex.real_smul] }

private noncomputable def entryℂCLM (i j : n) : Matrix n n ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma norm_cpow_matrix_pow_le (M : Matrix n n ℂ) (k : ℕ) : ‖M ^ k‖ ≤ ‖M‖ ^ k := by
  cases k with
  | zero => simpa using Matrix.l2_opNorm_one_le (n := n) (𝕜 := ℂ)
  | succ k => exact norm_pow_le' M (Nat.succ_pos k)

private lemma inverse_cpow_smul_one_sub_hasSum {α : ℝ} {z : ℂ} (hα : 0 < α) (hz : 0 < z.re)
    (A : Matrix n n ℝ) (hA : ‖A‖ < z.re ^ α) :
    HasSum (fun k : ℕ ↦ (z ^ (-(α : ℂ))) ^ k • (A.map Complex.ofReal) ^ k)
      (z ^ (α : ℂ) • (z ^ (α : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹) := by
  obtain ⟨hz0, hnorm⟩ := cpow_norm_gt_of_re hα hz A hA
  let w : ℂ := z ^ (α : ℂ)
  have hw0 : w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz0)
  let x : Matrix n n ℂ := w⁻¹ • A.map Complex.ofReal
  have hnorm_x : ‖x‖ < 1 := hnorm
  let u : (Matrix n n ℂ)ˣ := Units.oneSub x hnorm_x
  have hu : (u : Matrix n n ℂ) = 1 - x := Units.val_oneSub _ _
  have hsum_x : Summable fun k : ℕ ↦ x ^ k :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg x) hnorm_x)
      (norm_cpow_matrix_pow_le x)
  have htele : ∀ N : ℕ, (1 - x) * ∑ k ∈ Finset.range N, x ^ k = 1 - x ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel
  have hxN : Tendsto (fun N : ℕ ↦ x ^ N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (norm_cpow_matrix_pow_le x)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg x) hnorm_x)
  have hone_eq : (1 - x) * (∑' k : ℕ, x ^ k) = 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.mul hsum_x.hasSum.tendsto_sum_nat)
      (by simp_rw [htele]; simpa using tendsto_const_nhds.sub hxN)
  have hSu : (∑' k : ℕ, x ^ k) = (↑u⁻¹ : Matrix n n ℂ) := by
    calc ∑' k : ℕ, x ^ k = ((↑u⁻¹ : Matrix n n ℂ) * (1 - x)) * ∑' k : ℕ, x ^ k := by
          rw [← hu, u.inv_mul, one_mul]
      _ = (↑u⁻¹ : Matrix n n ℂ) := by rw [mul_assoc, hone_eq, mul_one]
  have hgeom : HasSum (fun k : ℕ ↦ x ^ k) (↑u⁻¹ : Matrix n n ℂ) := hSu ▸ hsum_x.hasSum
  have hscale : w • (1 - x) = w • (1 : Matrix n n ℂ) - A.map Complex.ofReal := by
    dsimp only [x]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hw0, one_smul]
  have hunit : IsUnit (w • (1 : Matrix n n ℂ) - A.map Complex.ofReal) := by
    have hsc : w⁻¹ • (w • (1 : Matrix n n ℂ) - A.map Complex.ofReal) = u.val := by
      rw [← hscale, smul_smul, inv_mul_cancel₀ hw0, one_smul]; exact hu.symm
    refine ⟨⟨w • (1 : Matrix n n ℂ) - A.map Complex.ofReal, w⁻¹ • ↑u⁻¹, ?_, ?_⟩, rfl⟩
    · rw [mul_smul_comm, ← smul_mul_assoc, hsc, u.mul_inv]
    · rw [smul_mul_assoc, ← mul_smul_comm, hsc, u.inv_mul]
  obtain ⟨v, hv⟩ := hunit
  have hv_eq : w • (w • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ = (↑u⁻¹ : Matrix n n ℂ) := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hv, Ring.inverse_unit]
    have hprod : (1 - x) * (w • (↑v⁻¹ : Matrix n n ℂ)) = 1 := by
      rw [mul_smul_comm, ← smul_mul_assoc, hscale, ← hv, v.mul_inv]
    calc w • (↑v⁻¹ : Matrix n n ℂ)
        = (↑u⁻¹ * ↑u) * (w • (↑v⁻¹ : Matrix n n ℂ)) := by rw [u.inv_mul, one_mul]
      _ = (↑u⁻¹ : Matrix n n ℂ) := by rw [mul_assoc, hu, hprod, mul_one]
  rw [hv_eq]
  refine hgeom.congr_fun fun k ↦ ?_
  dsimp only [x]
  rw [smul_pow, Complex.cpow_neg]

private noncomputable def mlℂTerm (α β : ℝ) (z : ℂ) (A : Matrix n n ℝ) (k : ℕ) (t : ℝ) :
    Matrix n n ℂ :=
  (Complex.exp (-z * (t : ℂ)) * ((t ^ (α * k + β - 1) / Real.Gamma (α * k + β) : ℝ) : ℂ)) •
    (A.map Complex.ofReal) ^ k

private lemma mlℂTerm_eq_on {α β : ℝ} {z : ℂ} (A : Matrix n n ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    mlℂTerm α β z A k t =
      (Complex.exp (-z * (t : ℂ)) * ((t ^ (β - 1) : ℝ) : ℂ)) •
        mapOfRealCLM ((Real.Gamma (α * k + β))⁻¹ • (t ^ α • A) ^ k) := by
  have hmap_pow : ∀ M : Matrix n n ℝ, ∀ m : ℕ,
      (M ^ m).map Complex.ofReal = (M.map Complex.ofReal) ^ m := by
    intro M m
    induction m with
    | zero => ext i j; simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
    | succ m ih =>
      rw [pow_succ, pow_succ, ← ih]
      ext i j
      simp [Matrix.mul_apply]
  have hpow : (t ^ α • A) ^ k = t ^ (α * (k : ℝ)) • A ^ k := by
    rw [smul_pow, ← Real.rpow_natCast (t ^ α) k, ← Real.rpow_mul ht.le]
  have hrpow : t ^ (β - 1) * ((Real.Gamma (α * k + β))⁻¹ * t ^ (α * k)) =
      t ^ (α * k + β - 1) / Real.Gamma (α * k + β) := by
    rw [mul_left_comm, ← Real.rpow_add ht, div_eq_mul_inv, mul_comm]
    congr 2; ring
  have hmap_apply : mapOfRealCLM (A ^ k) = (A.map Complex.ofReal) ^ k := hmap_pow A k
  dsimp only [mlℂTerm]
  rw [hpow, smul_smul, map_smul, hmap_apply, ← Complex.coe_smul, smul_smul]
  congr 1
  rw [← hrpow]
  push_cast
  ring

private lemma integrableOn_mlℂTerm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℂ} (hz : 0 < z.re)
    (A : Matrix n n ℝ) (k : ℕ) :
    IntegrableOn (mlℂTerm α β z A k) (Ioi 0) := by
  have hpos : 0 < α * (k : ℝ) + β := by positivity
  have hG : 0 < Real.Gamma (α * (k : ℝ) + β) := Real.Gamma_pos_of_pos hpos
  have hsc : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-z * (t : ℂ)) * ((t ^ (α * k + β - 1) / Real.Gamma (α * k + β) : ℝ) : ℂ))
      (Ioi 0) := by
    have hr : IntegrableOn (fun t : ℝ ↦
        Real.exp (-z.re * t) * t ^ (α * k + β - 1) / Real.Gamma (α * k + β)) (Ioi 0) :=
      ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := α * k + β - 1) (by linarith)
        one_pos hz).congr_fun (fun t (_ : 0 < t) ↦ by
          rw [Real.rpow_one, mul_comm, neg_mul]) measurableSet_Ioi).div_const _
    refine hr.mono' ?_ ?_
    · have hm1 : Measurable (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))) :=
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable)
      have hm2 : Measurable (fun t : ℝ ↦
          ((t ^ (α * k + β - 1) / Real.Gamma (α * k + β) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((measurable_id.pow_const _).div_const _)
      exact (hm1.mul hm2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hnn : 0 ≤ t ^ (α * k + β - 1) / Real.Gamma (α * k + β) :=
        div_nonneg (Real.rpow_nonneg ht.le _) hG.le
      rw [norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.norm_real,
        Real.norm_of_nonneg hnn, neg_mul]
      exact le_of_eq (by ring)
  exact hsc.smul_const _

private lemma integral_mlℂTerm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℂ} (hz : 0 < z.re)
    (A : Matrix n n ℝ) (k : ℕ) :
    (∫ t in Ioi (0 : ℝ), mlℂTerm α β z A k t) =
      z ^ (-(β : ℂ)) • ((z ^ (-(α : ℂ))) ^ k • (A.map Complex.ofReal) ^ k) := by
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hpos : 0 < α * (k : ℝ) + β := by positivity
  have hG : 0 < Real.Gamma (α * (k : ℝ) + β) := Real.Gamma_pos_of_pos hpos
  have hrew : (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) *
        ((t ^ (α * k + β - 1) / Real.Gamma (α * k + β) : ℝ) : ℂ)) =
      ((Real.Gamma (α * k + β) : ℂ)⁻¹) *
        ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((t ^ (α * k + β - 1) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    push_cast; rw [div_eq_mul_inv]; ring
  have hcpow : z ^ (-((α * (k : ℝ) + β : ℝ) : ℂ)) =
      z ^ (-(β : ℂ)) * (z ^ (-(α : ℂ))) ^ k := by
    clear hrew hpos hG
    induction k with
    | zero => simp
    | succ k ih =>
      have harg : (-((α * ((k + 1 : ℕ) : ℝ) + β : ℝ) : ℂ)) =
          (-((α * (k : ℝ) + β : ℝ) : ℂ)) + (-(α : ℂ)) := by push_cast; ring
      rw [harg, Complex.cpow_add _ _ hz0, ih, pow_succ]; ring
  dsimp only [mlℂTerm]
  rw [integral_smul_const, hrew, integral_cexp_neg_mul_rpow hpos hz, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hG.ne'), one_mul, hcpow, smul_smul]

private lemma summable_integral_norm_mlℂTerm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℂ}
    (hz : 0 < z.re) (A : Matrix n n ℝ) (hA : ‖A‖ < z.re ^ α) :
    Summable fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖mlℂTerm α β z A k t‖ := by
  have hzα : 0 < z.re ^ α := Real.rpow_pos_of_pos hz α
  have hgeo : Summable fun k : ℕ ↦ z.re ^ (-β) * (‖A‖ / z.re ^ α) ^ k :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hzα).mpr hA)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeo
  have hpos : 0 < α * (k : ℝ) + β := by positivity
  have hG : 0 < Real.Gamma (α * (k : ℝ) + β) := Real.Gamma_pos_of_pos hpos
  have hcon : ∀ t ∈ Ioi (0 : ℝ), ‖mlℂTerm α β z A k t‖ =
      (Real.exp (-z.re * t) * t ^ (α * k + β - 1) / Real.Gamma (α * k + β)) *
        ‖(A.map Complex.ofReal) ^ k‖ := fun t ht ↦ by
    dsimp only [mlℂTerm]
    have hnn : 0 ≤ t ^ (α * k + β - 1) / Real.Gamma (α * k + β) :=
      div_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) hG.le
    rw [norm_smul, norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.norm_real,
      Real.norm_of_nonneg hnn, neg_mul, mul_div_assoc]
  have hreal_int : (∫ t in Ioi (0 : ℝ),
      Real.exp (-z.re * t) * t ^ (α * k + β - 1) / Real.Gamma (α * k + β)) =
      z.re ^ (-β) * (z.re ^ (-α)) ^ k := by
    have hrew : (∫ t in Ioi (0 : ℝ),
        Real.exp (-z.re * t) * t ^ (α * k + β - 1) / Real.Gamma (α * k + β)) =
        (Real.Gamma (α * k + β))⁻¹ *
          ∫ t in Ioi (0 : ℝ), t ^ (α * k + β - 1) * Real.exp (-(z.re * t)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [neg_mul]; ring
    rw [hrew, Real.integral_rpow_mul_exp_neg_mul_Ioi hpos hz, mul_comm ((1 / z.re) ^ _),
      ← mul_assoc, inv_mul_cancel₀ hG.ne', one_mul, one_div, Real.inv_rpow hz.le,
      Real.rpow_add hz, Real.rpow_mul hz.le, Real.rpow_natCast, Real.rpow_neg hz.le,
      Real.rpow_neg hz.le, mul_inv, inv_pow]
    ring
  have hpow_le : ‖(A.map Complex.ofReal) ^ k‖ ≤ ‖A‖ ^ k :=
    (norm_cpow_matrix_pow_le (A.map Complex.ofReal) k).trans
      (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_map_ofReal_le A) k)
  rw [setIntegral_congr_fun measurableSet_Ioi hcon, integral_mul_const, hreal_int]
  calc (z.re ^ (-β) * (z.re ^ (-α)) ^ k) * ‖(A.map Complex.ofReal) ^ k‖
      ≤ (z.re ^ (-β) * (z.re ^ (-α)) ^ k) * ‖A‖ ^ k :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = z.re ^ (-β) * (‖A‖ / z.re ^ α) ^ k := by
        rw [Real.rpow_neg hz.le α, inv_pow, div_pow]; ring

private lemma integrableOn_cexp_neg_mul_rpow_mul_mittagLeffler_aux {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {z : ℂ} (hz : 0 < z.re) (A : Matrix n n ℝ) (hA : ‖A‖ < z.re ^ α) :
    IntegrableOn (fun t : ℝ ↦ (Complex.exp (-z * (t : ℂ)) * ((t ^ (β - 1) : ℝ) : ℂ)) •
        (NormedAlgebra.mittagLeffler α β (t ^ α • A)).map Complex.ofReal) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), (Complex.exp (-z * (t : ℂ)) * ((t ^ (β - 1) : ℝ) : ℂ)) •
          (NormedAlgebra.mittagLeffler α β (t ^ α • A)).map Complex.ofReal) =
        z ^ ((α - β : ℝ) : ℂ) •
          (z ^ (α : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → Matrix n n ℂ := mlℂTerm α β z A
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦ integrableOn_mlℂTerm hα hβ hz A k
  have hsum_norm : Summable fun k : ℕ ↦ ∫ t, ‖F k t‖ ∂μ :=
    summable_integral_norm_mlℂTerm hα hβ hz A hA
  have hsum_pt : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun k : ℕ ↦ F k t)
      ((Complex.exp (-z * (t : ℂ)) * ((t ^ (β - 1) : ℝ) : ℂ)) •
        (NormedAlgebra.mittagLeffler α β (t ^ α • A)).map Complex.ofReal) := fun t ht ↦ by
    have hm := ((Matrix.mittagLeffler_hasSum hα β (t ^ α • A)).mapL mapOfRealCLM).const_smul
      (Complex.exp (-z * (t : ℂ)) * ((t ^ (β - 1) : ℝ) : ℂ))
    exact hm.congr_fun fun k ↦ mlℂTerm_eq_on (α := α) (β := β) (z := z) A ht k
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
      (Complex.exp (-z * (t : ℂ)) * ((t ^ (β - 1) : ℝ) : ℂ)) •
        (NormedAlgebra.mittagLeffler α β (t ^ α • A)).map Complex.ofReal) μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hc1 : ContinuousOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))) (Ioi 0) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    have hc2 : ContinuousOn (fun t : ℝ ↦ ((t ^ (β - 1) : ℝ) : ℂ)) (Ioi 0) :=
      Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne')
    have hc3 : ContinuousOn
        (fun t : ℝ ↦ (NormedAlgebra.mittagLeffler α β (t ^ α • A)).map Complex.ofReal) (Ioi 0) :=
      mapOfRealCLM.continuous.comp_continuousOn
        ((Matrix.continuousOn_mittagLeffler_rpow_smul hα β A).mono Ioi_subset_Ici_self)
    exact (hc1.mul hc2).smul hc3
  have hint : IntegrableOn (fun t : ℝ ↦
      (Complex.exp (-z * (t : ℂ)) * ((t ^ (β - 1) : ℝ) : ℂ)) •
        (NormedAlgebra.mittagLeffler α β (t ^ α • A)).map Complex.ofReal) (Ioi 0) := by
    refine ⟨hmeas, ?_⟩
    have hae : (fun t : ℝ ↦ ‖(Complex.exp (-z * (t : ℂ)) * ((t ^ (β - 1) : ℝ) : ℂ)) •
        (NormedAlgebra.mittagLeffler α β (t ^ α • A)).map Complex.ofReal‖ₑ) ≤ᵐ[μ]
        fun t : ℝ ↦ ∑' k : ℕ, ‖F k t‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← (hsum_pt t ht).tsum_eq]
      exact eNorm_tsum_le_tsum_eNorm
    refine lt_of_le_of_lt (lintegral_mono_ae hae) ?_
    rw [lintegral_tsum fun k ↦ (hF_int k).1.eNorm]
    have hl (k : ℕ) : ∫⁻ t, ‖F k t‖ₑ ∂μ = ‖∫ t, ‖F k t‖ ∂μ‖ₑ := by
      dsimp only [eNorm]
      rw [lintegral_coe_eq_integral _ (hF_int k).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp only [coe_nnNorm]
    simp_rw [hl]
    exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hsum_norm.abs)).lt_top
  refine ⟨hint, ?_⟩
  have htsum := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have hint_eq : (∫ t in Ioi (0 : ℝ), (Complex.exp (-z * (t : ℂ)) * ((t ^ (β - 1) : ℝ) : ℂ)) •
        (NormedAlgebra.mittagLeffler α β (t ^ α • A)).map Complex.ofReal) =
      ∫ t in Ioi (0 : ℝ), (∑' k : ℕ, F k t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (hsum_pt t ht).tsum_eq.symm
  have hgeom := (inverse_cpow_smul_one_sub_hasSum hα hz A hA).const_smul (z ^ (-(β : ℂ)))
  rw [funext (integral_mlℂTerm hα hβ hz A)] at htsum
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hpow_add : z ^ (-(β : ℂ)) * z ^ (α : ℂ) = z ^ ((α - β : ℝ) : ℂ) := by
    rw [← Complex.cpow_add _ _ hz0]; congr 1; push_cast; ring
  rw [hint_eq, htsum.unique hgeom, smul_smul, hpow_add]

/-- Complex-frequency Bochner Laplace integrability of $e^{-\rho t} E_\alpha(t^\alpha A)$. -/
theorem integrableOn_cexp_neg_mul_mittagLefflerOne {α ρ : ℝ} {s : ℂ} (hα : 0 < α)
    (hsρ : 0 < s.re + ρ) (A : Matrix n n ℝ) (hA : ‖A‖ < (s.re + ρ) ^ α) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) •
      ((Real.exp (-ρ * t) : ℂ) •
        (NormedAlgebra.mittagLefflerOne α (t ^ α • A)).map Complex.ofReal)) (Ioi 0) := by
  let z : ℂ := s + (ρ : ℂ)
  have hz : 0 < z.re := by simpa [z] using hsρ
  refine (integrableOn_cexp_neg_mul_rpow_mul_mittagLeffler_aux hα zero_lt_one hz A hA).1.congr_fun
    (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [sub_self, Real.rpow_zero, Complex.ofReal_one, mul_one, NormedAlgebra.mittagLefflerOne_def,
    smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2; dsimp only [z]; push_cast; ring

/-- Complex-frequency Bochner Laplace integrability of
$e^{-\rho t} t^{\alpha - 1} E_{\alpha, \alpha}(t^\alpha A)$. -/
theorem integrableOn_cexp_neg_mul_rpow_mul_mittagLeffler {α ρ : ℝ} {s : ℂ} (hα : 0 < α)
    (hsρ : 0 < s.re + ρ) (A : Matrix n n ℝ) (hA : ‖A‖ < (s.re + ρ) ^ α) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) •
      (((Real.exp (-ρ * t) * t ^ (α - 1) : ℝ) : ℂ) •
        (NormedAlgebra.mittagLeffler α α (t ^ α • A)).map Complex.ofReal)) (Ioi 0) := by
  let z : ℂ := s + (ρ : ℂ)
  have hz : 0 < z.re := by simpa [z] using hsρ
  refine (integrableOn_cexp_neg_mul_rpow_mul_mittagLeffler_aux hα hα hz A hA).1.congr_fun
    (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  have hexp : Complex.exp (-z * (t : ℂ)) =
      Complex.exp (-s * (t : ℂ)) * (Real.exp (-ρ * t) : ℂ) := by
    dsimp only [z]; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [smul_smul, hexp, Complex.ofReal_mul, mul_assoc]

/-- **Complex-frequency Laplace transform of $e^{-\rho t} E_\alpha(t^\alpha A)$** (`\label{nos}`,
part 1) for $s \in \mathbb{C}$ with $\mathrm{Re}(s) + \rho > 0$ and
$\|A\|_2 < (\mathrm{Re}(s) + \rho)^\alpha$. -/
theorem bochnerLaplaceTransformℂ_exp_neg_mul_mittagLefflerOne {α ρ : ℝ} {s : ℂ} (hα : 0 < α)
    (hsρ : 0 < s.re + ρ) (A : Matrix n n ℝ) (hA : ‖A‖ < (s.re + ρ) ^ α) :
    bochnerLaplaceTransformℂ
        (fun t : ℝ ↦ (Real.exp (-ρ * t) : ℂ) •
          (NormedAlgebra.mittagLefflerOne α (t ^ α • A)).map Complex.ofReal) s =
      (s + (ρ : ℂ)) ^ ((α - 1 : ℝ) : ℂ) •
        ((s + (ρ : ℂ)) ^ (α : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ := by
  let z : ℂ := s + (ρ : ℂ)
  have hz : 0 < z.re := by simpa [z] using hsρ
  have hval := (integrableOn_cexp_neg_mul_rpow_mul_mittagLeffler_aux hα zero_lt_one hz A hA).2
  rw [bochnerLaplaceTransformℂ_def, ← hval]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [sub_self, Real.rpow_zero, Complex.ofReal_one, mul_one, NormedAlgebra.mittagLefflerOne_def,
    smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2; dsimp only [z]; push_cast; ring

/-- Half-plane form of `bochnerLaplaceTransformℂ_exp_neg_mul_mittagLefflerOne` for
$\mathrm{Re}(s) \ge \|A\|_2^{1 / \alpha}$. -/
theorem bochnerLaplaceTransformℂ_exp_neg_mul_mittagLefflerOne_of_le {α ρ : ℝ} {s : ℂ}
    (hα : 0 < α) (hρ : 0 < ρ) (A : Matrix n n ℝ) (hs : ‖A‖ ^ (1 / α) ≤ s.re) :
    bochnerLaplaceTransformℂ
        (fun t : ℝ ↦ (Real.exp (-ρ * t) : ℂ) •
          (NormedAlgebra.mittagLefflerOne α (t ^ α • A)).map Complex.ofReal) s =
      (s + (ρ : ℂ)) ^ ((α - 1 : ℝ) : ℂ) •
        ((s + (ρ : ℂ)) ^ (α : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ :=
  let ⟨hsρ, hA⟩ := norm_lt_rpow_add hα hρ A hs
  bochnerLaplaceTransformℂ_exp_neg_mul_mittagLefflerOne hα hsρ A hA

/-- **Complex-frequency Laplace transform of
$e^{-\rho t} t^{\alpha - 1} E_{\alpha, \alpha}(t^\alpha A)$** (`\label{nos}`, part 2) for
$s \in \mathbb{C}$ with $\mathrm{Re}(s) + \rho > 0$ and
$\|A\|_2 < (\mathrm{Re}(s) + \rho)^\alpha$. -/
theorem bochnerLaplaceTransformℂ_exp_neg_mul_rpow_mul_mittagLeffler {α ρ : ℝ} {s : ℂ}
    (hα : 0 < α) (hsρ : 0 < s.re + ρ) (A : Matrix n n ℝ) (hA : ‖A‖ < (s.re + ρ) ^ α) :
    bochnerLaplaceTransformℂ (fun t : ℝ ↦ ((Real.exp (-ρ * t) * t ^ (α - 1) : ℝ) : ℂ) •
          (NormedAlgebra.mittagLeffler α α (t ^ α • A)).map Complex.ofReal) s =
      ((s + (ρ : ℂ)) ^ (α : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ := by
  let z : ℂ := s + (ρ : ℂ)
  have hz : 0 < z.re := by simpa [z] using hsρ
  have hval := (integrableOn_cexp_neg_mul_rpow_mul_mittagLeffler_aux hα hα hz A hA).2
  rw [sub_self, Complex.ofReal_zero, Complex.cpow_zero, one_smul] at hval
  rw [bochnerLaplaceTransformℂ_def, ← hval]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hexp : Complex.exp (-z * (t : ℂ)) =
      Complex.exp (-s * (t : ℂ)) * (Real.exp (-ρ * t) : ℂ) := by
    dsimp only [z]; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [smul_smul, hexp, Complex.ofReal_mul, mul_assoc]

/-- Half-plane form of `bochnerLaplaceTransformℂ_exp_neg_mul_rpow_mul_mittagLeffler` for
$\mathrm{Re}(s) \ge \|A\|_2^{1 / \alpha}$. -/
theorem bochnerLaplaceTransformℂ_exp_neg_mul_rpow_mul_mittagLeffler_of_le {α ρ : ℝ} {s : ℂ}
    (hα : 0 < α) (hρ : 0 < ρ) (A : Matrix n n ℝ) (hs : ‖A‖ ^ (1 / α) ≤ s.re) :
    bochnerLaplaceTransformℂ (fun t : ℝ ↦ ((Real.exp (-ρ * t) * t ^ (α - 1) : ℝ) : ℂ) •
          (NormedAlgebra.mittagLeffler α α (t ^ α • A)).map Complex.ofReal) s =
      ((s + (ρ : ℂ)) ^ (α : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ :=
  let ⟨hsρ, hA⟩ := norm_lt_rpow_add hα hρ A hs
  bochnerLaplaceTransformℂ_exp_neg_mul_rpow_mul_mittagLeffler hα hsρ A hA

/-- Entrywise `LaplaceTransform.laplaceTransform` of $e^{-\rho t} E_\alpha(t^\alpha A)$
(`\label{nos}`, part 1) for $s \in \mathbb{C}$ with $\mathrm{Re}(s) + \rho > 0$ and
$\|A\|_2 < (\mathrm{Re}(s) + \rho)^\alpha$. -/
theorem laplaceTransform_exp_neg_mul_mittagLefflerOne {α ρ : ℝ} {s : ℂ} (hα : 0 < α)
    (hsρ : 0 < s.re + ρ) (A : Matrix n n ℝ) (hA : ‖A‖ < (s.re + ρ) ^ α) (i j : n) :
    LaplaceTransform.laplaceTransform
        (fun t : ℝ ↦ Real.exp (-ρ * t) * NormedAlgebra.mittagLefflerOne α (t ^ α • A) i j) s =
      ((s + (ρ : ℂ)) ^ ((α - 1 : ℝ) : ℂ) •
        ((s + (ρ : ℂ)) ^ (α : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹) i j := by
  have hint := integrableOn_cexp_neg_mul_mittagLefflerOne hα hsρ A hA
  have hcomp : (∫ t in Ioi (0 : ℝ), (Complex.exp (-s * (t : ℂ)) •
        ((Real.exp (-ρ * t) : ℂ) •
          (NormedAlgebra.mittagLefflerOne α (t ^ α • A)).map Complex.ofReal)) i j) =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) • ((Real.exp (-ρ * t) : ℂ) •
        (NormedAlgebra.mittagLefflerOne α (t ^ α • A)).map Complex.ofReal)) i j :=
    (entryℂCLM i j).integral_comp_comm hint
  have hval := congrArg (fun M : Matrix n n ℂ ↦ M i j)
    (bochnerLaplaceTransformℂ_exp_neg_mul_mittagLefflerOne hα hsρ A hA)
  rw [bochnerLaplaceTransformℂ_def] at hval
  rw [bochnerLaplaceTransformℂ_ofReal_eq, bochnerLaplaceTransformℂ_def, ← hval, ← hcomp]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.ofReal_mul]

/-- Entrywise `LaplaceTransform.laplaceTransform` of
$e^{-\rho t} t^{\alpha - 1} E_{\alpha, \alpha}(t^\alpha A)$ (`\label{nos}`, part 2) for
$s \in \mathbb{C}$ with $\mathrm{Re}(s) + \rho > 0$ and
$\|A\|_2 < (\mathrm{Re}(s) + \rho)^\alpha$. -/
theorem laplaceTransform_exp_neg_mul_rpow_mul_mittagLeffler {α ρ : ℝ} {s : ℂ} (hα : 0 < α)
    (hsρ : 0 < s.re + ρ) (A : Matrix n n ℝ) (hA : ‖A‖ < (s.re + ρ) ^ α) (i j : n) :
    LaplaceTransform.laplaceTransform (fun t : ℝ ↦
        (Real.exp (-ρ * t) * t ^ (α - 1)) *
          NormedAlgebra.mittagLeffler α α (t ^ α • A) i j) s =
      (((s + (ρ : ℂ)) ^ (α : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹) i j := by
  have hint := integrableOn_cexp_neg_mul_rpow_mul_mittagLeffler hα hsρ A hA
  have hcomp : (∫ t in Ioi (0 : ℝ), (Complex.exp (-s * (t : ℂ)) •
        (((Real.exp (-ρ * t) * t ^ (α - 1) : ℝ) : ℂ) •
          (NormedAlgebra.mittagLeffler α α (t ^ α • A)).map Complex.ofReal)) i j) =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) •
        (((Real.exp (-ρ * t) * t ^ (α - 1) : ℝ) : ℂ) •
          (NormedAlgebra.mittagLeffler α α (t ^ α • A)).map Complex.ofReal)) i j :=
    (entryℂCLM i j).integral_comp_comm hint
  have hval := congrArg (fun M : Matrix n n ℂ ↦ M i j)
    (bochnerLaplaceTransformℂ_exp_neg_mul_rpow_mul_mittagLeffler hα hsρ A hA)
  rw [bochnerLaplaceTransformℂ_def] at hval
  rw [bochnerLaplaceTransformℂ_ofReal_eq, bochnerLaplaceTransformℂ_def, ← hval, ← hcomp]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]

end ResolventAndLaplace

section DuhamelAndVariation
variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Tempered Duhamel kernel $e^{-\rho t} t^{\alpha - 1} E_{\alpha, \alpha}(t^\alpha A)$. -/
noncomputable def temperedDuhamelKernel (α ρ : ℝ) (A : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  (Real.exp (-ρ * t) * t ^ (α - 1)) • NormedAlgebra.mittagLeffler α α (t ^ α • A)

/-- Definitional unfolding of `temperedDuhamelKernel`. -/
theorem temperedDuhamelKernel_def (α ρ : ℝ) (A : Matrix n n ℝ) (t : ℝ) :
    temperedDuhamelKernel α ρ A t =
      (Real.exp (-ρ * t) * t ^ (α - 1)) • NormedAlgebra.mittagLeffler α α (t ^ α • A) := by rfl

/-- Continuity of `temperedDuhamelKernel α ρ A` on $(0, \infty)$ for $\alpha > 0$. -/
theorem continuousOn_temperedDuhamelKernel {α : ℝ} (hα : 0 < α) (ρ : ℝ) (A : Matrix n n ℝ) :
    ContinuousOn (temperedDuhamelKernel α ρ A) (Ioi 0) :=
  (((cont_exp (-ρ)).continuousOn.mul
    (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne')).smul
    ((Matrix.continuousOn_mittagLeffler_rpow_smul hα α A).mono Ioi_subset_Ici_self)).congr
    fun _ _ ↦ rfl

open scoped Matrix.Norms.L2Operator in
/-- Operator-norm bound on `temperedDuhamelKernel α ρ A t` for $\alpha > 0$ and $t \ge 0$. -/
theorem norm_temperedDuhamelKernel_le {α : ℝ} (hα : 0 < α) (ρ : ℝ) (A : Matrix n n ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖temperedDuhamelKernel α ρ A t‖ ≤
      (Real.exp (-ρ * t) * t ^ (α - 1)) * Real.mittagLeffler α α (t ^ α * ‖A‖) := by
  have hpre : 0 ≤ Real.exp (-ρ * t) * t ^ (α - 1) :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht _)
  have hml := NormedAlgebra.norm_mittagLeffler_le hα hα (t ^ α • A)
  rw [max_eq_left (Matrix.l2_opNorm_one_le (n := n) (𝕜 := ℝ)), one_mul, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg ht _)] at hml
  rw [temperedDuhamelKernel_def, norm_smul, Real.norm_of_nonneg hpre]
  exact mul_le_mul_of_nonneg_left hml hpre

variable [Fintype m]

/-- Duhamel convolution $\int_{(0, t)} (K_{\alpha,\rho,A}(t-\tau) B) u(\tau)\,\mathrm{d}\tau$. -/
noncomputable def temperedDuhamelConvolution (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (u : ℝ → m → ℝ) (t : ℝ) : n → ℝ :=
  ∫ τ in Ioo (0 : ℝ) t, (temperedDuhamelKernel α ρ A (t - τ) * B) *ᵥ u τ

/-- Definitional unfolding of `temperedDuhamelConvolution`. -/
theorem temperedDuhamelConvolution_def (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (u : ℝ → m → ℝ) (t : ℝ) :
    temperedDuhamelConvolution α ρ A B u t =
      ∫ τ in Ioo (0 : ℝ) t, (temperedDuhamelKernel α ρ A (t - τ) * B) *ᵥ u τ := by rfl

/-- Whenever $t \le 0$, `temperedDuhamelConvolution α ρ A B u t = 0`. -/
@[grind =] theorem temperedDuhamelConvolution_of_le {α ρ : ℝ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (u : ℝ → m → ℝ) {t : ℝ} (ht : t ≤ 0) : temperedDuhamelConvolution α ρ A B u t = 0 := by
  rw [temperedDuhamelConvolution_def, Ioo_eq_empty_of_le ht, setIntegral_empty]

/-- At $t = 0$, `temperedDuhamelConvolution α ρ A B u 0 = 0`. -/
@[simp, grind =] theorem temperedDuhamelConvolution_same (α ρ : ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (u : ℝ → m → ℝ) : temperedDuhamelConvolution α ρ A B u 0 = 0 :=
  temperedDuhamelConvolution_of_le A B u le_rfl

/-- `temperedDuhamelConvolution` vanishes on the zero control input. -/
@[simp, grind =] theorem temperedDuhamelConvolution_zero (α ρ : ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (t : ℝ) : temperedDuhamelConvolution α ρ A B 0 t = 0 := by
  simp [temperedDuhamelConvolution_def]

/-- `temperedDuhamelConvolution` commutes with negation of the input. -/
@[simp, grind =] theorem temperedDuhamelConvolution_neg (α ρ : ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (u : ℝ → m → ℝ) (t : ℝ) :
    temperedDuhamelConvolution α ρ A B (-u) t = -temperedDuhamelConvolution α ρ A B u t := by
  simp [temperedDuhamelConvolution_def, Matrix.mulVec_neg, integral_neg]

/-- `temperedDuhamelConvolution` commutes with scalar multiplication of the input. -/
@[simp, grind =] theorem temperedDuhamelConvolution_smul (α ρ c : ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (u : ℝ → m → ℝ) (t : ℝ) :
    temperedDuhamelConvolution α ρ A B (c • u) t = c • temperedDuhamelConvolution α ρ A B u t := by
  simp [temperedDuhamelConvolution_def, Matrix.mulVec_smul, integral_smul]

/-- `temperedDuhamelConvolution α ρ A B u t` depends only on `u` on `Set.Ioo 0 t`. -/
theorem temperedDuhamelConvolution_congr {α ρ : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {u v : ℝ → m → ℝ} {t : ℝ} (h : EqOn u v (Ioo 0 t)) :
    temperedDuhamelConvolution α ρ A B u t = temperedDuhamelConvolution α ρ A B v t :=
  setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by rw [h hτ]

/-- Uniform singular power bound on `(temperedDuhamelKernel α ρ A s * B) *ᵥ v` over `s ∈ Ioc 0 T`.
-/
theorem exists_norm_temperedDuhamelKernel_mul_mulVec_le {α ρ T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    ∃ C ≥ 0, ∀ s ∈ Ioc 0 T, ∀ v : m → ℝ,
      ‖(temperedDuhamelKernel α ρ A s * B) *ᵥ v‖ ≤ C * s ^ (α - 1) * ‖v‖ := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((cont_exp (-ρ)).continuousOn.smul ((Matrix.continuousOn_mittagLeffler_rpow_smul hα α A).mono
      fun _ h ↦ h.1))
  have hK_nn : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, hT⟩)
  refine ⟨(Fintype.card n : ℝ) * ‖mvL B‖ * K, by positivity, fun s hs v ↦ ?_⟩
  have hsr : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs.1.le _
  have h1 : ‖temperedDuhamelKernel α ρ A s‖ ≤ s ^ (α - 1) * K := by
    rw [temperedDuhamelKernel_def, mul_comm (Real.exp _), mul_smul, norm_smul,
      Real.norm_of_nonneg hsr]; exact mul_le_mul_of_nonneg_left (hK s ⟨hs.1.le, hs.2⟩) hsr
  have hBv : ‖B *ᵥ v‖ ≤ ‖mvL B‖ * ‖v‖ := (mvL B).le_opNorm v
  rw [← Matrix.mulVec_mulVec]
  calc ‖temperedDuhamelKernel α ρ A s *ᵥ (B *ᵥ v)‖
      ≤ (Fintype.card n : ℝ) * ‖temperedDuhamelKernel α ρ A s‖ * ‖B *ᵥ v‖ := norm_mv_le _ _
    _ ≤ (Fintype.card n : ℝ) * (s ^ (α - 1) * K) * (‖mvL B‖ * ‖v‖) := by gcongr
    _ = (Fintype.card n : ℝ) * ‖mvL B‖ * K * s ^ (α - 1) * ‖v‖ := by ring

/-- Integrability of the Duhamel convolution integrand on $(0, t)$ for continuous $u$. -/
theorem integrableOn_temperedDuhamelKernel_mulVec_of_continuousOn {α ρ : ℝ} (hα : 0 < α)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {u : ℝ → m → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hu : ContinuousOn u (Icc 0 t)) :
    IntegrableOn (fun τ ↦ (temperedDuhamelKernel α ρ A (t - τ) * B) *ᵥ u τ) (Ioo 0 t) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
    obtain ⟨C, hC_nn, hC⟩ := exists_norm_temperedDuhamelKernel_mul_mulVec_le (ρ := ρ) hα hlt.le A B
    have hcont : ContinuousOn
        (fun τ ↦ (temperedDuhamelKernel α ρ A (t - τ) * B) *ᵥ u τ) (Ioo 0 t) :=
      (cont_mmv B).comp_continuousOn (f := fun τ ↦ (temperedDuhamelKernel α ρ A (t - τ), u τ))
        (((continuousOn_temperedDuhamelKernel hα ρ A).comp (continuousOn_const.sub continuousOn_id)
          fun _ (hτ : _ ∈ Ioo 0 t) ↦ sub_pos.mpr hτ.2).prodMk (hu.mono Ioo_subset_Icc_self))
    refine ((int_sub_rpow_Ioo (by linarith : -1 < α - 1) hlt.le).const_mul (C * M)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hts : 0 < t - τ := sub_pos.mpr hτ.2
    linarith [hC (t - τ) ⟨hts, by linarith [hτ.1]⟩ (u τ),
      mul_le_mul_of_nonneg_left (hM τ (Ioo_subset_Icc_self hτ))
        (mul_nonneg hC_nn (Real.rpow_nonneg hts.le (α - 1)))]

/-- Additivity of `temperedDuhamelConvolution` on Duhamel-integrable inputs. -/
theorem temperedDuhamelConvolution_add {α ρ : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {u v : ℝ → m → ℝ} {t : ℝ}
    (hu : IntegrableOn (fun τ ↦ (temperedDuhamelKernel α ρ A (t - τ) * B) *ᵥ u τ) (Ioo 0 t))
    (hv : IntegrableOn (fun τ ↦ (temperedDuhamelKernel α ρ A (t - τ) * B) *ᵥ v τ) (Ioo 0 t)) :
    temperedDuhamelConvolution α ρ A B (u + v) t =
      temperedDuhamelConvolution α ρ A B u t + temperedDuhamelConvolution α ρ A B v t := by
  simp only [temperedDuhamelConvolution_def, Pi.add_apply, Matrix.mulVec_add]
  exact integral_add hu hv

/-- Subtractivity of `temperedDuhamelConvolution` on Duhamel-integrable inputs. -/
theorem temperedDuhamelConvolution_sub {α ρ : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {u v : ℝ → m → ℝ} {t : ℝ}
    (hu : IntegrableOn (fun τ ↦ (temperedDuhamelKernel α ρ A (t - τ) * B) *ᵥ u τ) (Ioo 0 t))
    (hv : IntegrableOn (fun τ ↦ (temperedDuhamelKernel α ρ A (t - τ) * B) *ᵥ v τ) (Ioo 0 t)) :
    temperedDuhamelConvolution α ρ A B (u - v) t =
      temperedDuhamelConvolution α ρ A B u t - temperedDuhamelConvolution α ρ A B v t := by
  simp only [temperedDuhamelConvolution_def, Pi.sub_apply, Matrix.mulVec_sub]
  exact integral_sub hu hv

/-- Continuity of `temperedDuhamelConvolution α ρ A B u` on $[0, T]$. -/
theorem continuousOn_temperedDuhamelConvolution {α ρ : ℝ} (hα : 0 < α) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {u : ℝ → m → ℝ} {T : ℝ} (hT : 0 ≤ T) (hu : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (temperedDuhamelConvolution α ρ A B u) (Icc 0 T) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp [continuousOn_singleton]
  · let clamp : ℝ → ℝ := fun s ↦ max 0 (min T s)
    have hmem : ∀ s, clamp s ∈ Icc 0 T :=
      fun s ↦ ⟨le_max_left _ _, max_le hT_pos.le (min_le_left _ _)⟩
    let uext : ℝ → m → ℝ := fun s ↦ u (clamp s)
    have huext_c : Continuous uext :=
      hu.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
    have huext_eq : EqOn uext u (Icc 0 T) :=
      fun s hs ↦ by simp [uext, clamp, min_eq_right hs.2, max_eq_right hs.1]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
    have hM_nn : 0 ≤ M := (norm_nonneg (u 0)).trans (hM 0 ⟨le_rfl, hT_pos.le⟩)
    obtain ⟨C, hC_nn, hC⟩ :=
      exists_norm_temperedDuhamelKernel_mul_mulVec_le (ρ := ρ) hα hT_pos.le A B
    let F : ℝ → ℝ → (n → ℝ) := fun t s ↦
      (Ioo 0 t).indicator (fun s ↦ (temperedDuhamelKernel α ρ A s * B) *ᵥ uext (t - s)) s
    have hcont : Continuous fun t ↦ ∫ s in Ioo 0 T, F t s := by
      rw [continuous_iff_continuousAt]; intro t₀
      refine continuousAt_of_dominated (Eventually.of_forall fun t ↦
          (((cont_mmv B).comp_continuousOn
            (f := fun s ↦ (temperedDuhamelKernel α ρ A s, uext (t - s)))
            (((continuousOn_temperedDuhamelKernel hα ρ A).mono Ioo_subset_Ioi_self).prodMk
              (huext_c.comp (continuous_const.sub continuous_id)).continuousOn))
            |>.aestronglyMeasurable (μ := volume) measurableSet_Ioo).indicator measurableSet_Ioo)
        (Eventually.of_forall fun t ↦ ?_)
        ((int_rpow_Ioo (by linarith : -1 < α - 1) hT_pos.le).const_mul (C * M)) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        by_cases hst : s ∈ Ioo 0 t
        · simp only [F, indicator_of_mem hst]
          linarith [hC s ⟨hs.1, hs.2.le⟩ (uext (t - s)), mul_le_mul_of_nonneg_left
            (hM (clamp (t - s)) (hmem _)) (mul_nonneg hC_nn (Real.rpow_nonneg hs.1.le (α - 1)))]
        · simp only [F, indicator_of_notMem hst, norm_zero]
          exact mul_nonneg (mul_nonneg hC_nn hM_nn) (Real.rpow_nonneg hs.1.le _)
      · have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t₀ := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with s hs hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have hc : Continuous (fun t ↦ (temperedDuhamelKernel α ρ A s * B) *ᵥ uext (t - s)) :=
            (mvL _).continuous.comp (huext_c.comp (continuous_id.sub continuous_const))
          refine hc.continuousAt.congr ?_
          filter_upwards [Ioi_mem_nhds hlt] with t ht
          dsimp only [F]; rw [indicator_of_mem (show s ∈ Ioo 0 t from ⟨hs.1, mem_Ioi.mp ht⟩)]
        · refine (continuousAt_const (y := (0 : n → ℝ))).congr ?_
          filter_upwards [Iio_mem_nhds hgt] with t ht
          dsimp only [F]; rw [indicator_of_notMem fun h ↦ by linarith [h.2, mem_Iio.mp ht]]
    refine hcont.continuousOn.congr fun t ht ↦ ?_
    dsimp only [F]; rw [int_ind_sub measurableSet_Ioo (Ioo_subset_Ioo_right ht.2)]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp
    · rw [temperedDuhamelConvolution_def, ← int_Ioo_sub_left ht0.le
        (fun w ↦ (temperedDuhamelKernel α ρ A w * B) *ᵥ uext (t - w))]
      exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
        rw [sub_sub_cancel, huext_eq ⟨hτ.1.le, hτ.2.le.trans ht.2⟩]

/-- Variation-of-constants formula for the linear Caputo tempered fractional system. -/
noncomputable def temperedVariationOfConstants (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (y₀ : n → ℝ) (u : ℝ → m → ℝ) (t : ℝ) : n → ℝ :=
  Real.exp (-ρ * t) • (NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ y₀) +
    temperedDuhamelConvolution α ρ A B u t

/-- Definitional unfolding of `temperedVariationOfConstants`. -/
theorem temperedVariationOfConstants_def (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (y₀ : n → ℝ) (u : ℝ → m → ℝ) (t : ℝ) :
    temperedVariationOfConstants α ρ A B y₀ u t =
      Real.exp (-ρ * t) • (NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ y₀) +
        temperedDuhamelConvolution α ρ A B u t := by rfl

/-- Initial value of `temperedVariationOfConstants` at $t = 0$ for $\alpha \neq 0$. -/
@[simp, grind =] theorem temperedVariationOfConstants_zero {α : ℝ} (hα : α ≠ 0) (ρ : ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (y₀ : n → ℝ) (u : ℝ → m → ℝ) :
    temperedVariationOfConstants α ρ A B y₀ u 0 = y₀ := by
  simp [temperedVariationOfConstants_def, Real.zero_rpow hα]

/-- Zero-initial-state specialization of `temperedVariationOfConstants`. -/
@[simp, grind =] theorem temperedVariationOfConstants_zero_init (α ρ : ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (u : ℝ → m → ℝ) (t : ℝ) :
    temperedVariationOfConstants α ρ A B 0 u t = temperedDuhamelConvolution α ρ A B u t := by
  simp [temperedVariationOfConstants_def]

/-- Zero-control specialization of `temperedVariationOfConstants`. -/
@[simp, grind =] theorem temperedVariationOfConstants_zero_control (α ρ : ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (y₀ : n → ℝ) (t : ℝ) :
    temperedVariationOfConstants α ρ A B y₀ 0 t =
      Real.exp (-ρ * t) • (NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ y₀) := by
  simp [temperedDuhamelConvolution_zero, temperedVariationOfConstants_def]

/-- Additivity of `temperedVariationOfConstants` in `(y₀, u)` on Duhamel-integrable inputs. -/
theorem temperedVariationOfConstants_add {α ρ : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (y₀₁ y₀₂ : n → ℝ) {u₁ u₂ : ℝ → m → ℝ} {t : ℝ}
    (hu₁ : IntegrableOn (fun τ ↦ (temperedDuhamelKernel α ρ A (t - τ) * B) *ᵥ u₁ τ) (Ioo 0 t))
    (hu₂ : IntegrableOn (fun τ ↦ (temperedDuhamelKernel α ρ A (t - τ) * B) *ᵥ u₂ τ) (Ioo 0 t)) :
    temperedVariationOfConstants α ρ A B (y₀₁ + y₀₂) (u₁ + u₂) t =
      temperedVariationOfConstants α ρ A B y₀₁ u₁ t +
        temperedVariationOfConstants α ρ A B y₀₂ u₂ t := by
  simp only [temperedVariationOfConstants_def, Matrix.mulVec_add, smul_add,
    temperedDuhamelConvolution_add hu₁ hu₂]; abel

/-- Scalar homogeneity of `temperedVariationOfConstants` in `(y₀, u)`. -/
@[simp, grind =] theorem temperedVariationOfConstants_smul (α ρ c : ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (y₀ : n → ℝ) (u : ℝ → m → ℝ) (t : ℝ) :
    temperedVariationOfConstants α ρ A B (c • y₀) (c • u) t =
      c • temperedVariationOfConstants α ρ A B y₀ u t := by
  simp only [temperedVariationOfConstants_def, Matrix.mulVec_smul, smul_comm _ c,
    temperedDuhamelConvolution_smul, smul_add]

/-- `temperedVariationOfConstants α ρ A B y₀ u t` depends only on `u` on `Set.Ioo 0 t`. -/
theorem temperedVariationOfConstants_congr {α ρ : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (y₀ : n → ℝ) {u v : ℝ → m → ℝ} {t : ℝ} (h : EqOn u v (Ioo 0 t)) :
    temperedVariationOfConstants α ρ A B y₀ u t =
      temperedVariationOfConstants α ρ A B y₀ v t := by
  simp only [temperedVariationOfConstants_def, temperedDuhamelConvolution_congr h]

/-- Continuity of `temperedVariationOfConstants α ρ A B y₀ u` on $[0, T]$. -/
theorem continuousOn_temperedVariationOfConstants {α ρ : ℝ} (hα : 0 < α) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (y₀ : n → ℝ) {u : ℝ → m → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (temperedVariationOfConstants α ρ A B y₀ u) (Icc 0 T) :=
  ((cont_exp_mlOne (ρ := ρ) hα A y₀).add
    (continuousOn_temperedDuhamelConvolution hα A B hT hu)).congr fun _ _ ↦ rfl

section LaplaceVariation
open scoped Matrix.Norms.L2Operator

private lemma duhamel_laplace_fubini {α ρ s : ℝ} (hα : 0 < α) (hsρ : 0 < s + ρ)
    (A : Matrix n n ℝ) (hA : ‖A‖ < (s + ρ) ^ α) (B : Matrix n m ℝ) {u : ℝ → m → ℝ}
    (hu : IntegrableOn (fun τ ↦ Real.exp (-s * τ) • u τ) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) • temperedDuhamelConvolution α ρ A B u t) (Ioi 0) ∧
      bochnerLaplaceTransform (temperedDuhamelConvolution α ρ A B u) s =
        ((s + ρ) ^ α • (1 : Matrix n n ℝ) - A)⁻¹ *ᵥ (B *ᵥ bochnerLaplaceTransform u s) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let g : ℝ → m → ℝ := fun τ ↦ Real.exp (-s * τ) • u τ
  let M : ℝ → Matrix n n ℝ := fun w ↦ Real.exp (-s * w) • temperedDuhamelKernel α ρ A w
  have hMi : IntegrableOn M (Ioi 0) := integrableOn_exp_neg_mul_rpow_mul_mittagLeffler hα hsρ A hA
  have hMs : ∀ τ : ℝ, IntegrableOn (fun t ↦ M (t - τ)) (Ioi τ) := fun τ ↦ by
    rw [← integrable_indicator_iff measurableSet_Ioi, ind_Ioi_sub]
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr hMi).comp_sub_right τ
  have hMv : ∀ τ : ℝ, (∫ t in Ioi τ, M (t - τ)) = ((s + ρ) ^ α • (1 : Matrix n n ℝ) - A)⁻¹ :=
    fun τ ↦ by
      rw [← integral_indicator measurableSet_Ioi, ind_Ioi_sub,
        integral_sub_right_eq_self (fun w ↦ (Ioi 0).indicator M w) τ,
        integral_indicator measurableSet_Ioi]
      simpa only [M, bochnerLaplaceTransform_def, temperedDuhamelKernel_def] using
        bochnerLaplaceTransform_exp_neg_mul_rpow_mul_mittagLeffler hα hsρ A hA
  let S : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let K : ℝ × ℝ → n → ℝ := S.indicator fun p ↦ (M (p.1 - p.2) * B) *ᵥ g p.2
  have hKm : AEStronglyMeasurable K (μ.prod μ) :=
    ((cont_mmv B).comp_aestronglyMeasurable
      (f := fun p : ℝ × ℝ ↦ (S.indicator (fun q ↦ M (q.1 - q.2)) p, g p.2))
      (((aestronglyMeasurable_indicator_iff hS).mpr
        ((((cont_exp (-s)).continuousOn.smul (continuousOn_temperedDuhamelKernel hα ρ A)).comp
          (continuous_fst.sub continuous_snd).continuousOn fun _ hp ↦ sub_pos.mpr hp)
          |>.aestronglyMeasurable hS)).prodMk hu.aestronglyMeasurable.comp_snd)).congr
      (Eventually.of_forall fun p ↦ by by_cases hp : p ∈ S <;> simp [K, hp])
  have hsl : ∀ τ ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ),
      K (t, τ) = (Ioi τ).indicator (fun t ↦ M (t - τ) *ᵥ (B *ᵥ g τ)) t := fun τ _ t _ ↦ by
    by_cases h : τ < t <;> simp [K, S, h, Matrix.mulVec_mulVec]
  let CB : ℝ := (Fintype.card n : ℝ) * ‖mvL B‖
  have hKi : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff' hKm]; refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hi : Integrable ((Ioi τ).indicator fun t ↦ M (t - τ) *ᵥ (B *ᵥ g τ)) μ := by
        rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
          Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hτ.le)]
        exact (mvR (B *ᵥ g τ)).integrable_comp (hMs τ)
      exact hi.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                         exact (hsl τ hτ t ht).symm)
    · refine (hu.norm.const_mul (CB * ∫ w in Ioi (0 : ℝ), ‖M w‖)).mono'
        hKm.prod_swap.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ by
          rw [hsl τ hτ t ht, norm_indicator_eq_indicator_norm]),
        int_ind_sub measurableSet_Ioi (Ioi_subset_Ioi hτ.le)]
      refine (setIntegral_mono_on ((mvR (B *ᵥ g τ)).integrable_comp (hMs τ)).norm
        ((hMs τ).norm.const_mul (CB * ‖g τ‖)) measurableSet_Ioi fun t _ ↦ ?_).trans_eq ?_
      · change ‖M (t - τ) *ᵥ (B *ᵥ g τ)‖ ≤ _
        calc ‖M (t - τ) *ᵥ (B *ᵥ g τ)‖
            ≤ (Fintype.card n : ℝ) * ‖M (t - τ)‖ * ‖B *ᵥ g τ‖ := norm_mv_le _ _
          _ ≤ (Fintype.card n : ℝ) * ‖M (t - τ)‖ * (‖mvL B‖ * ‖g τ‖) :=
              mul_le_mul_of_nonneg_left ((mvL B).le_opNorm (g τ)) (by positivity)
          _ = CB * ‖g τ‖ * ‖M (t - τ)‖ := by dsimp [CB]; ring
      · rw [integral_const_mul, ← integral_indicator measurableSet_Ioi,
          ind_Ioi_sub (fun w ↦ ‖M w‖) τ,
          integral_sub_right_eq_self (fun w ↦ (Ioi 0).indicator (fun w ↦ ‖M w‖) w) τ,
          integral_indicator measurableSet_Ioi]; ring
  have hKl : ∀ t ∈ Ioi (0 : ℝ), (∫ τ, K (t, τ) ∂μ) =
      Real.exp (-s * t) • temperedDuhamelConvolution α ρ A B u t := fun t _ ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun τ hτ ↦ show K (t, τ) =
          (Ioo 0 t).indicator (fun τ ↦ (M (t - τ) * B) *ᵥ g τ) τ by
          by_cases h : τ < t
          · simp [K, S, h, mem_Ioi.mp hτ]
          · simp [K, S, h]),
      int_ind_sub measurableSet_Ioo Ioo_subset_Ioi_self,
      temperedDuhamelConvolution_def, ← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by
      dsimp only [M, g]; rw [Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_smul,
        smul_smul, ← Real.exp_add]; congr 2; ring
  have hKr : ∀ τ ∈ Ioi (0 : ℝ), (∫ t, K (t, τ) ∂μ) =
      (((s + ρ) ^ α • (1 : Matrix n n ℝ) - A)⁻¹ * B) *ᵥ g τ := fun τ hτ ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioi (hsl τ hτ),
      int_ind_sub measurableSet_Ioi (Ioi_subset_Ioi hτ.le)]
    have hc := (mvR (B *ᵥ g τ)).integral_comp_comm (hMs τ)
    change (∫ x in Ioi τ, M (x - τ) *ᵥ (B *ᵥ g τ)) = (∫ x in Ioi τ, M (x - τ)) *ᵥ _ at hc
    rw [hc, hMv τ, Matrix.mulVec_mulVec]
  refine ⟨hKi.integral_prod_left.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hKl t ht), ?_⟩
  have hcm : (∫ τ in Ioi (0 : ℝ), (((s + ρ) ^ α • (1 : Matrix n n ℝ) - A)⁻¹ * B) *ᵥ g τ) =
      (((s + ρ) ^ α • (1 : Matrix n n ℝ) - A)⁻¹ * B) *ᵥ bochnerLaplaceTransform u s := by
    rw [bochnerLaplaceTransform_def]
    exact (mvL (((s + ρ) ^ α • (1 : Matrix n n ℝ) - A)⁻¹ * B)).integral_comp_comm hu
  rw [bochnerLaplaceTransform_def,
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (hKl t ht).symm,
    integral_integral_swap (f := fun t τ ↦ K (t, τ)) hKi,
    setIntegral_congr_fun measurableSet_Ioi hKr, hcm, Matrix.mulVec_mulVec]

/-- Half-line Bochner Laplace integrability of `temperedDuhamelConvolution α ρ A B u`. -/
theorem integrableOn_exp_neg_mul_temperedDuhamelConvolution {α ρ s : ℝ} (hα : 0 < α)
    (hsρ : 0 < s + ρ) (A : Matrix n n ℝ) (hA : ‖A‖ < (s + ρ) ^ α) (B : Matrix n m ℝ)
    {u : ℝ → m → ℝ} (hu : IntegrableOn (fun τ ↦ Real.exp (-s * τ) • u τ) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) • temperedDuhamelConvolution α ρ A B u t) (Ioi 0) :=
  (duhamel_laplace_fubini hα hsρ A hA B hu).1

/-- **Laplace transform of the Duhamel convolution**. -/
theorem bochnerLaplaceTransform_temperedDuhamelConvolution {α ρ s : ℝ} (hα : 0 < α)
    (hsρ : 0 < s + ρ) (A : Matrix n n ℝ) (hA : ‖A‖ < (s + ρ) ^ α) (B : Matrix n m ℝ)
    {u : ℝ → m → ℝ} (hu : IntegrableOn (fun τ ↦ Real.exp (-s * τ) • u τ) (Ioi 0)) :
    bochnerLaplaceTransform (temperedDuhamelConvolution α ρ A B u) s =
      ((s + ρ) ^ α • (1 : Matrix n n ℝ) - A)⁻¹ *ᵥ (B *ᵥ bochnerLaplaceTransform u s) :=
  (duhamel_laplace_fubini hα hsρ A hA B hu).2

private lemma int_exp_hom {α ρ s : ℝ} (hα : 0 < α) (hsρ : 0 < s + ρ)
    (A : Matrix n n ℝ) (hA : ‖A‖ < (s + ρ) ^ α) (y₀ : n → ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) •
      (Real.exp (-ρ * t) • (NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ y₀))) (Ioi 0) :=
  IntegrableOn.congr_fun ((mvR y₀).integrable_comp
      (integrableOn_exp_neg_mul_mittagLefflerOne hα hsρ A hA))
    (fun _ _ ↦ by
      change (Real.exp _ • (Real.exp _ • _)) *ᵥ y₀ = _; rw [Matrix.smul_mulVec, Matrix.smul_mulVec])
    measurableSet_Ioi

/-- Half-line Bochner Laplace integrability of `temperedVariationOfConstants α ρ A B y₀ u`. -/
theorem integrableOn_exp_neg_mul_temperedVariationOfConstants {α ρ s : ℝ} (hα : 0 < α)
    (hsρ : 0 < s + ρ) (A : Matrix n n ℝ) (hA : ‖A‖ < (s + ρ) ^ α) (B : Matrix n m ℝ)
    (y₀ : n → ℝ) {u : ℝ → m → ℝ} (hu : IntegrableOn (fun τ ↦ Real.exp (-s * τ) • u τ) (Ioi 0)) :
    IntegrableOn
      (fun t ↦ Real.exp (-s * t) • temperedVariationOfConstants α ρ A B y₀ u t) (Ioi 0) :=
  ((int_exp_hom hα hsρ A hA y₀).add
    (integrableOn_exp_neg_mul_temperedDuhamelConvolution hα hsρ A hA B hu)).congr_fun
    (fun _ _ ↦ by simp only [Pi.add_apply, temperedVariationOfConstants_def, smul_add])
    measurableSet_Ioi

/-- **Laplace transform of the variation-of-constants formula**. -/
theorem bochnerLaplaceTransform_temperedVariationOfConstants {α ρ s : ℝ} (hα : 0 < α)
    (hsρ : 0 < s + ρ) (A : Matrix n n ℝ) (hA : ‖A‖ < (s + ρ) ^ α) (B : Matrix n m ℝ)
    (y₀ : n → ℝ) {u : ℝ → m → ℝ} (hu : IntegrableOn (fun τ ↦ Real.exp (-s * τ) • u τ) (Ioi 0)) :
    bochnerLaplaceTransform (temperedVariationOfConstants α ρ A B y₀ u) s =
      (s + ρ) ^ (α - 1) • (((s + ρ) ^ α • (1 : Matrix n n ℝ) - A)⁻¹ *ᵥ y₀) +
        ((s + ρ) ^ α • (1 : Matrix n n ℝ) - A)⁻¹ *ᵥ (B *ᵥ bochnerLaplaceTransform u s) := by
  have hhom : bochnerLaplaceTransform
      (fun t ↦ Real.exp (-ρ * t) • (NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ y₀)) s =
      (s + ρ) ^ (α - 1) • (((s + ρ) ^ α • (1 : Matrix n n ℝ) - A)⁻¹ *ᵥ y₀) := by
    have hc := (mvR y₀).integral_comp_comm (integrableOn_exp_neg_mul_mittagLefflerOne hα hsρ A hA)
    have hL := bochnerLaplaceTransform_exp_neg_mul_mittagLefflerOne hα hsρ A hA
    rw [bochnerLaplaceTransform_def] at hL ⊢; rw [hL] at hc
    change (∫ t in Ioi (0 : ℝ), (Real.exp (-s * t) • (Real.exp (-ρ * t) • _)) *ᵥ y₀) =
      (_ • _) *ᵥ y₀ at hc
    simpa only [Matrix.smul_mulVec] using hc
  rw [show temperedVariationOfConstants α ρ A B y₀ u =
        (fun t ↦ Real.exp (-ρ * t) • (NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ y₀)) +
          temperedDuhamelConvolution α ρ A B u from rfl,
    bochnerLaplaceTransform_add (int_exp_hom hα hsρ A hA y₀)
      (integrableOn_exp_neg_mul_temperedDuhamelConvolution hα hsρ A hA B hu),
    hhom, bochnerLaplaceTransform_temperedDuhamelConvolution hα hsρ A hA B hu]

end LaplaceVariation

/-- **Riemann-Liouville fractional integral of the matrix Mittag-Leffler power kernel**: for
$\mu, \alpha, \beta, t > 0$,
$(I_{0^+}^\mu [r^{\beta - 1} E_{\alpha, \beta}(r^\alpha A) v])(t) =
  t^{\mu + \beta - 1} E_{\alpha, \mu + \beta}(t^\alpha A) v$. -/
theorem riemannLiouvilleIntegral_rpow_smul_mittagLeffler_mulVec {μ α β t : ℝ} (hμ : 0 < μ)
    (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) (A : Matrix n n ℝ) (v : n → ℝ) :
    MeasureTheory.riemannLiouvilleIntegral μ 0
        (fun r ↦ r ^ (β - 1) • (NormedAlgebra.mittagLeffler α β (r ^ α • A) *ᵥ v)) t =
      t ^ (μ + β - 1) • (NormedAlgebra.mittagLeffler α (μ + β) (t ^ α • A) *ᵥ v) := by
  open scoped Matrix.Norms.L2Operator in
  let φ : ℕ → ℝ → ℝ := fun k r ↦
    ((t - r) ^ (μ - 1) / Real.Gamma μ) * (r ^ (α * k + β - 1) / Real.Gamma (α * k + β))
  let F : ℕ → ℝ → (n → ℝ) := fun k r ↦ φ k r • (A ^ k *ᵥ v)
  have hφ : ∀ k : ℕ, IntegrableOn (φ k) (Ioo 0 t) ∧
      (∫ r in Ioo 0 t, φ k r) = t ^ (μ + β - 1 + α * k) / Real.Gamma (α * k + (μ + β)) := by
    intro k
    obtain ⟨hi, hv⟩ := int_rl_rpow hμ
      (by linarith [mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) k)] : -1 < α * (k : ℝ) + β - 1) ht
    have hG : 0 < Real.Gamma (α * k + β) := Real.Gamma_pos_of_pos (by positivity)
    have hrew : φ k = fun r ↦ (Real.Gamma (α * k + β))⁻¹ *
        ((t - r) ^ (μ - 1) / Real.Gamma μ * r ^ (α * k + β - 1)) := by
      ext r; dsimp only [φ]; rw [div_eq_mul_inv]; ring
    refine ⟨by rw [hrew]; exact hi.const_mul _, ?_⟩
    rw [hrew, integral_const_mul, hv, show α * k + β - 1 + 1 = α * k + β by ring,
      show μ + (α * k + β - 1) + 1 = α * k + (μ + β) by ring,
      show μ + (α * k + β - 1) = μ + β - 1 + α * k by ring, ← mul_assoc, ← mul_div_assoc,
      inv_mul_cancel₀ hG.ne', one_div, inv_mul_eq_div]
  have hns : Summable fun k : ℕ ↦ ∫ r in Ioo 0 t, ‖F k r‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((Real.hasSum_mittagLeffler hα (μ + β) (t ^ α * ‖A‖)).summable.mul_left
        (t ^ (μ + β - 1) * ((Fintype.card n : ℝ) * ‖v‖)))
    have hGμ := Real.Gamma_pos_of_pos hμ
    have hGβ : 0 < Real.Gamma (α * k + β) := Real.Gamma_pos_of_pos (by positivity)
    have hcon : (∫ r in Ioo 0 t, ‖F k r‖) = (∫ r in Ioo 0 t, φ k r) * ‖A ^ k *ᵥ v‖ := by
      rw [← integral_mul_const]; refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have htr : 0 < t - r := sub_pos.mpr hr.2; have hr0 : 0 < r := hr.1
      rw [norm_smul, Real.norm_of_nonneg (by dsimp only [φ]; positivity)]
    rw [hcon, (hφ k).2, Real.rpow_add ht]
    have hmv : ‖A ^ k *ᵥ v‖ ≤ (Fintype.card n : ℝ) * ‖A‖ ^ k * ‖v‖ :=
      (norm_mv_le _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_pow_le A k) (Nat.cast_nonneg _)) (norm_nonneg _))
    have : 0 ≤ t ^ (μ + β - 1) * t ^ (α * k) / Real.Gamma (α * k + (μ + β)) :=
      div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le
    calc t ^ (μ + β - 1) * t ^ (α * k) / Real.Gamma (α * k + (μ + β)) * ‖A ^ k *ᵥ v‖
        ≤ t ^ (μ + β - 1) * t ^ (α * k) / Real.Gamma (α * k + (μ + β)) *
            ((Fintype.card n : ℝ) * ‖A‖ ^ k * ‖v‖) := by gcongr
      _ = t ^ (μ + β - 1) * ((Fintype.card n : ℝ) * ‖v‖) *
            ((t ^ α * ‖A‖) ^ k / Real.Gamma (α * k + (μ + β))) := by
          rw [mul_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.le]; ring
  have hl : MeasureTheory.riemannLiouvilleIntegral μ 0
        (fun r ↦ r ^ (β - 1) • (NormedAlgebra.mittagLeffler α β (r ^ α • A) *ᵥ v)) t =
      ∫ r in Ioo 0 t, ∑' k : ℕ, F k r := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hhs : HasSum (fun k : ℕ ↦ ((t - r) ^ (μ - 1) / Real.Gamma μ * r ^ (β - 1)) •
          (((Real.Gamma (α * k + β))⁻¹ • (r ^ α • A) ^ k) *ᵥ v))
        (((t - r) ^ (μ - 1) / Real.Gamma μ * r ^ (β - 1)) •
          (NormedAlgebra.mittagLeffler α β (r ^ α • A) *ᵥ v)) :=
      ((Matrix.mittagLeffler_hasSum hα β (r ^ α • A)).mapL (mvR v)).const_smul _
    rw [smul_smul, ← hhs.tsum_eq]; congr 1; funext k; dsimp only [F, φ]
    rw [smul_pow, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_smul, smul_smul,
      ← Real.rpow_natCast (r ^ α), ← Real.rpow_mul hr.1.le,
      show α * (k : ℝ) + β - 1 = (β - 1) + α * k by ring, Real.rpow_add hr.1, div_eq_mul_inv]
    congr 1; ring
  have hr : HasSum (fun k : ℕ ↦ ∫ r in Ioo 0 t, F k r)
      (t ^ (μ + β - 1) • (NormedAlgebra.mittagLeffler α (μ + β) (t ^ α • A) *ᵥ v)) := by
    have hhs : HasSum (fun k : ℕ ↦ t ^ (μ + β - 1) •
          (((Real.Gamma (α * k + (μ + β)))⁻¹ • (t ^ α • A) ^ k) *ᵥ v))
        (t ^ (μ + β - 1) • (NormedAlgebra.mittagLeffler α (μ + β) (t ^ α • A) *ᵥ v)) :=
      ((Matrix.mittagLeffler_hasSum hα (μ + β) (t ^ α • A)).mapL (mvR v)).const_smul _
    exact hhs.congr_fun fun k ↦ by
      dsimp only [F]; rw [integral_smul_const, (hφ k).2, smul_pow, Matrix.smul_mulVec,
        Matrix.smul_mulVec, smul_smul, smul_smul, ← Real.rpow_natCast (t ^ α),
        ← Real.rpow_mul ht.le, Real.rpow_add ht, div_eq_mul_inv]; ring_nf
  exact hl.trans ((hasSum_integral_of_summable_integral_norm
    (fun k ↦ (hφ k).1.smul_const _) hns).unique hr)

end DuhamelAndVariation

end Papers.arxiv_2412_05349
