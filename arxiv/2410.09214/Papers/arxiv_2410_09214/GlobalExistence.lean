module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.CubeSkeleton
public import Papers.arxiv_2410_09214.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Concentration Boundary Jump Example and Global Divergence Solutions

This module formalizes the boundary-jump concentration example on the unit square (Example 2.13)
and global existence of extended divergence-measure solutions to $-\mathrm{div}\,\mathbf{F} =
\sigma$ on bounded open sets in $\mathbb{R}^n$ (Section 11, Theorem 11.1):

1. **Boundary jump from field concentration** (Example 2.13): the $1$-dimensional Hausdorff
   concentration field along the $x_1$-axis in $\mathbb{R}^2$, which is divergence-free yet has
   normal trace $0$ on $Q = (0, 1)^2$ and $\delta_{(0, 0)} - \delta_{(1, 0)}$ on $\overline{Q}$.
2. **Global existence for $-\mathrm{div}\,\mathbf{F} = \sigma$** (Theorem 11.1): on any bounded
   open $\Omega \subseteq \mathbb{R}^n$ ($n \ge 1$), every finite signed Radon measure $\sigma$
   concentrated on $\Omega$ admits $\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$ with
   $-\mathrm{div}\,\mathbf{F} = \sigma$.

## Main declarations

* `xAxisEmbed`, `concentrationDomain`, `unitSquare`, `concentrationField`,
  `isExtendedDivMeasure_concentrationField`, `hasNormalTraceMeasure_unitSquare_zero`,
  `hasNormalTraceMeasure_closure_unitSquare`, `concentrationJumpMeasure_ne_zero`,
  `not_hasNormalTraceMeasure_closure_unitSquare_exteriorSign`.
* `exists_isExtendedDivMeasure_neg_divMeasure_eq`,
  `exists_isExtendedDivMeasure_integral_gradient_eq`.

## Source correspondence

* Source: `arXiv:2410.09214v1` (`main.tex`).
* Example 2.13 (lines 983–1016): `xAxisEmbed`, `concentrationDomain`,
  `unitSquare`, `concentrationField`, `hasNormalTraceMeasure_unitSquare_zero`,
  `hasNormalTraceMeasure_closure_unitSquare`, `concentrationJumpMeasure_ne_zero`.
* Section 11, Theorem 11.1 (lines 4743–4834):
  `exists_isExtendedDivMeasure_neg_divMeasure_eq`,
  `exists_isExtendedDivMeasure_integral_gradient_eq`.

## Formalization notes

* **Example 2.13 (`main.tex` lines 1005 and 1009, interior vs. exterior normal sign)**:
  Definition 2.4 defines $\langle \mathbf{F} \cdot \nu, \phi
  \rangle_{\partial E}:= -\int_E \nabla\phi \cdot \mathrm{d}\mathbf{F} - \int_E \phi\,
  \mathrm{d}(\mathrm{div}\,\mathbf{F})$, corresponding to the interior unit normal $\nu$
  (Remark 2.5). For $\mathbf{F} = e_1\,\mathcal{H}^1 \mathbin{\llcorner} \{x_2 = 0\}$
  ($\mathrm{div}\,\mathbf{F} = 0$) and $\overline{Q} = [0, 1]^2$, Eq. (2.12) yields $\langle
  \mathbf{F} \cdot \nu, \phi \rangle_{\partial\overline{Q}} = \phi(0, 0) - \phi(1, 0)$ and
  $(\mathbf{F} \cdot \nu)_{\partial\overline{Q}} = \delta_{(0, 0)} - \delta_{(1, 0)} \neq 0
  = (\mathbf{F} \cdot \nu)_{\partial Q}$;
  `not_hasNormalTraceMeasure_closure_unitSquare_exteriorSign` refutes $\delta_{(1, 0)} -
  \delta_{(0, 0)}$ under Definition 2.4 while `concentrationJumpMeasure_ne_zero` preserves the
  jump conclusion.
-/

public section

namespace Papers.arxiv_2410_09214

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff Distributions RealInnerProductSpace CompactlySupported

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

section GradientHelpers
variable {n : ℕ}

private lemma gradient_smul_fun (c : ℝ) (φ : Euc (Fin n) → ℝ) :
    gradient (c • φ) = c • gradient φ := by
  ext x i; rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul ℝ φ]; simp
  · by_cases hd : DifferentiableAt ℝ φ x
    · simp [gradient, fderiv_const_smul hd]
    · have hdc : ¬ DifferentiableAt ℝ (c • φ) x := fun h ↦
        hd (by simpa [smul_smul, inv_mul_cancel₀ hc] using h.const_smul c⁻¹)
      simp [gradient_eq_zero_of_not_differentiableAt hd,
        gradient_eq_zero_of_not_differentiableAt hdc]

private lemma gradient_add_of_contDiff {φ ψ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hψ : ContDiff ℝ 1 ψ) : gradient (φ + ψ) = gradient φ + gradient ψ := by
  ext x i
  simp [gradient, fderiv_add (hφ.differentiable one_ne_zero x) (hψ.differentiable one_ne_zero x)]

private lemma continuous_gradient_of_contDiff {φ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (gradient φ) :=
  (InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)

private lemma tsupport_gradient_subset (φ : Euc (Fin n) → ℝ) :
    tsupport (gradient φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport φ); by_contra hx'
  exact hx (by rw [(notMem_tsupport_iff_eventuallyEq.mp hx').gradient_eq]; simp)

private lemma integrable_gradient_vectorMeasure (F : VecM n) {φ : Euc (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) : F.Integrable (gradient φ) :=
  (continuous_gradient_of_contDiff hφ).integrable_of_hasCompactSupport
    (hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_gradient_subset φ))

private lemma isConcentratedOn_restrict_withDensityᵥ (ν : Measure (Euc (Fin n)))
    {Ω : Set (Euc (Fin n))} (hΩ : MeasurableSet Ω) (f : Euc (Fin n) → Euc (Fin n)) :
    IsConcentratedOn ((ν.restrict Ω).withDensityᵥ f) Ω := by
  rw [isConcentratedOn_iff]
  refine nonpos_iff_eq_zero.mp <| (Measure.variation_withDensityᵥ_le _ _ _).trans ?_
  rw [withDensity_apply _ hΩ.compl, Measure.restrict_restrict hΩ.compl, compl_inter_self,
    setLIntegral_empty]

end GradientHelpers

/-! ### 5. Boundary jump from field concentration (Example 2.13) -/

section ConcentrationJumpExample

/-- Embedding $t \mapsto (t, 0)$ of the $x_1$-axis into $\mathbb{R}^2$ (Example 2.13). -/
noncomputable def xAxisEmbed (t : ℝ) : Euc (Fin 2) := !₂[t, 0]

theorem xAxisEmbed_def (t : ℝ) : xAxisEmbed t = !₂[t, 0] := (rfl)

private lemma xAxisEmbed_eq_smul : xAxisEmbed = fun t : ℝ ↦ t • (!₂[1, 0] : Euc (Fin 2)) := by
  ext t i; fin_cases i <;> simp [xAxisEmbed]

private lemma norm_xAxisEmbed (t : ℝ) : ‖xAxisEmbed t‖ = |t| := by
  rw [xAxisEmbed_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq_eq_abs]

private lemma continuous_xAxisEmbed : Continuous xAxisEmbed := by
  rw [xAxisEmbed_eq_smul]; exact continuous_id.smul continuous_const

private lemma measurableEmbedding_xAxisEmbed : MeasurableEmbedding xAxisEmbed := by
  have hli : Function.LeftInverse (fun v : Euc (Fin 2) ↦ v.ofLp 0) xAxisEmbed := fun _ ↦ rfl
  exact (hli.isClosedEmbedding (PiLp.continuous_apply 2 _ 0)
    continuous_xAxisEmbed).measurableEmbedding

private lemma setIntegral_Ioc_gradient_xAxisEmbed {φ : Euc (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Ioc a b, ⟪gradient φ (xAxisEmbed t), !₂[1, 0]⟫ =
      φ (xAxisEmbed b) - φ (xAxisEmbed a) := by
  rw [← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := φ ∘ xAxisEmbed) (fun t _ ↦ ?_) ?_
  · have hx : HasDerivAt xAxisEmbed !₂[1, 0] t := by
      rw [xAxisEmbed_eq_smul]
      simpa [one_smul] using (hasDerivAt_id t).smul_const (!₂[1, 0] : Euc (Fin 2))
    have hd := (hφ.differentiable one_ne_zero (xAxisEmbed t)).hasFDerivAt.comp_hasDerivAt t hx
    rwa [← inner_gradient_left] at hd
  · exact (continuous_inner.comp (((continuous_gradient_of_contDiff hφ).comp
      continuous_xAxisEmbed).prodMk continuous_const)).intervalIntegrable a b

/-- Bounded open domain $\Omega = (-1, 2)^2 \subseteq \mathbb{R}^2$ for Example 2.13. -/
def concentrationDomain : Set (Euc (Fin 2)) := openCube ![-1, -1] ![2, 2]

theorem concentrationDomain_def : concentrationDomain = openCube ![-1, -1] ![2, 2] := (rfl)

/-- Open unit square $Q = (0, 1)^2 \Subset (-1, 2)^2$ in Example 2.13. -/
def unitSquare : Set (Euc (Fin 2)) := openCube ![0, 0] ![1, 1]

theorem unitSquare_def : unitSquare = openCube ![0, 0] ![1, 1] := (rfl)

theorem isOpen_concentrationDomain : IsOpen concentrationDomain := isOpen_openCube _ _

theorem isOpen_unitSquare : IsOpen unitSquare := isOpen_openCube _ _

theorem isCompactlyContained_unitSquare_concentrationDomain :
    IsCompactlyContained unitSquare concentrationDomain := by
  have hcl : closure unitSquare = closedCube ![0, 0] ![1, 1] :=
    closure_openCube fun i ↦ by fin_cases i <;> norm_num
  rw [isCompactlyContained_iff, hcl]; refine ⟨isCompact_closedCube _ _, fun x hx ↦ ?_⟩
  rw [mem_closedCube] at hx; rw [concentrationDomain_def, mem_openCube]
  intro i; have hxi := hx i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_Icc, mem_Ioo] at hxi ⊢ <;> constructor <;> linarith

/-- The concentration vector measure $\mathbf{F} = e_1\,\mathcal{H}^1 \mathbin{\llcorner}
((-1, 2) \times \{0\})$ on `concentrationDomain` (Example 2.13). -/
noncomputable def concentrationField : VecM 2 :=
  (((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 2)).withDensityᵥ
    (fun _ ↦ (!₂[1, 0] : Euc (Fin 2)))).map xAxisEmbed

theorem concentrationField_def :
    concentrationField = (((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 2)).withDensityᵥ
      (fun _ ↦ (!₂[1, 0] : Euc (Fin 2)))).map xAxisEmbed := (rfl)

private lemma variation_concentrationField :
    concentrationField.variation =
      ((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 2)).map xAxisEmbed := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 2)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hnorm1 : ‖(!₂[1, 0] : Euc (Fin 2))‖ₑ = 1 := by
    have h1 : ‖(!₂[1, 0] : Euc (Fin 2))‖ = 1 := by simpa [xAxisEmbed_def] using norm_xAxisEmbed 1
    rw [← ofReal_norm, h1, ENNReal.ofReal_one]
  rw [concentrationField_def, measurableEmbedding_xAxisEmbed.variation_map,
    Measure.variation_withDensityᵥ (integrable_const _)]; simp [hnorm1]

private lemma preimage_xAxisEmbed_concentrationDomain :
    xAxisEmbed ⁻¹' concentrationDomain = Ioo (-1 : ℝ) 2 := by
  ext t; simp only [mem_preimage, concentrationDomain_def, mem_openCube, Fin.forall_fin_two,
    xAxisEmbed_def, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by norm_num⟩⟩

private lemma integral_concentrationField_eq {g : Euc (Fin 2) → Euc (Fin 2)}
    (hg : concentrationField.Integrable g) :
    ∫ᵛ x, g x ∂[innerSL ℝ; concentrationField] =
      ∫ t in Ioo (-1 : ℝ) 2, ⟪g (xAxisEmbed t), !₂[1, 0]⟫ := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 2)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hg_sub := measurableEmbedding_xAxisEmbed.integrable_map_vectorMeasure.mp hg
  rw [concentrationField_def, measurableEmbedding_xAxisEmbed.integral_map_vectorMeasure]
  change ∫ᵛ t, (g ∘ xAxisEmbed) t ∂[innerSL ℝ;
    ((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 2)).withDensityᵥ (fun _ ↦ !₂[1, 0])] = _
  rw [VectorMeasure.integral_withDensityᵥ (innerSL ℝ) (integrable_const _) hg_sub]; rfl

private lemma isExtendedDivMeasure_and_divMeasure_concentrationField :
    IsExtendedDivMeasure concentrationDomain concentrationField ∧
      divMeasure concentrationDomain concentrationField = 0 := by
  have hconc : IsConcentratedOn concentrationField concentrationDomain := by
    rw [isConcentratedOn_iff, variation_concentrationField,
      Measure.map_apply measurableEmbedding_xAxisEmbed.measurable
        isOpen_concentrationDomain.measurableSet.compl,
      preimage_compl, preimage_xAxisEmbed_concentrationDomain,
      Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
  refine isExtendedDivMeasure_and_divMeasure_eq_of_integral_eq isOpen_concentrationDomain
    hconc (isConcentratedOn_zero _) fun φ hφ hc hsupp ↦ ?_
  rw [VectorMeasure.integral_zero_vectorMeasure, eq_comm, neg_eq_zero,
    integral_concentrationField_eq (integrable_gradient_vectorMeasure _ hφ hc),
    setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_Ioc_gradient_xAxisEmbed hφ (by norm_num)]
  have hnot_mem (t : ℝ) (ht : t ∉ Ioo (-1 : ℝ) 2) : xAxisEmbed t ∉ tsupport φ := fun hmem ↦
    ht (by rw [← preimage_xAxisEmbed_concentrationDomain]; exact hsupp hmem)
  rw [image_eq_zero_of_notMem_tsupport (hnot_mem 2 (by simp)),
    image_eq_zero_of_notMem_tsupport (hnot_mem (-1) (by simp)), sub_self]

/-- `concentrationField` belongs to $\mathcal{DM}^{\mathrm{ext}}(\Omega)$ (Example 2.13). -/
theorem isExtendedDivMeasure_concentrationField :
    IsExtendedDivMeasure concentrationDomain concentrationField :=
  isExtendedDivMeasure_and_divMeasure_concentrationField.1

/-- `concentrationField` has vanishing divergence on `concentrationDomain` (Example 2.13). -/
@[simp] theorem divMeasure_concentrationField :
    divMeasure concentrationDomain concentrationField = 0 :=
  isExtendedDivMeasure_and_divMeasure_concentrationField.2

theorem concentrationField_ne_zero : concentrationField ≠ 0 := fun h0 ↦ by
  have hvar : concentrationField.variation concentrationDomain = 0 := by simp [h0]
  rw [variation_concentrationField, Measure.map_apply measurableEmbedding_xAxisEmbed.measurable
      isOpen_concentrationDomain.measurableSet, preimage_xAxisEmbed_concentrationDomain,
    Measure.restrict_apply_self, Real.volume_Ioo] at hvar
  norm_num at hvar

/-- On $Q = (0, 1)^2$, $\langle \mathbf{F} \cdot \nu, \varphi \rangle_{\partial Q} = 0$
(Example 2.13, line 999). -/
theorem normalTraceC1_unitSquare_eq_zero (φ : Euc (Fin 2) → ℝ) :
    normalTraceC1 concentrationDomain concentrationField unitSquare φ = 0 := by
  rw [normalTraceC1_def, divMeasure_concentrationField, VectorMeasure.integral_zero_vectorMeasure,
    sub_zero, neg_eq_zero, VectorMeasure.integral_indicator isOpen_unitSquare.measurableSet]
  refine VectorMeasure.setIntegral_of_variation_apply_eq_zero _ ?_
  rw [variation_concentrationField,
    Measure.map_apply measurableEmbedding_xAxisEmbed.measurable isOpen_unitSquare.measurableSet]
  have hpre : xAxisEmbed ⁻¹' unitSquare = ∅ := by
    ext t; simp [unitSquare_def, mem_openCube, Fin.forall_fin_two, xAxisEmbed_def]
  simp [hpre]

theorem hasNormalTraceMeasure_unitSquare_zero :
    HasNormalTraceMeasure concentrationDomain concentrationField unitSquare 0 :=
  hasNormalTraceMeasure_iff.mpr ⟨isConcentratedOn_zero _, fun _ _ _ _ ↦ by
    rw [normalTraceC1_unitSquare_eq_zero, VectorMeasure.integral_zero_vectorMeasure]⟩

/-- Repaired evaluation on $\overline{Q} = [0, 1]^2$ under Definition 2.4's interior-normal sign
convention (Example 2.13, line 1005; see Source discrepancies). -/
theorem normalTraceC1_closure_unitSquare_eq {φ : Euc (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    normalTraceC1 concentrationDomain concentrationField (closure unitSquare) φ =
      φ !₂[0, 0] - φ !₂[1, 0] := by
  rw [normalTraceC1_def, divMeasure_concentrationField, VectorMeasure.integral_zero_vectorMeasure,
    sub_zero, integral_concentrationField_eq
      ((integrable_gradient_vectorMeasure _ hφ hc).integrableOn.integrable_indicator
        isClosed_closure.measurableSet)]
  have hcl : closure unitSquare = closedCube ![0, 0] ![1, 1] :=
    closure_openCube fun i ↦ by fin_cases i <;> norm_num
  have hpre : xAxisEmbed ⁻¹' closure unitSquare = Icc (0 : ℝ) 1 := by
    ext t; simp only [mem_preimage, hcl, mem_closedCube, Fin.forall_fin_two,
      xAxisEmbed_def, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by norm_num⟩⟩
  have hind_eq : (fun t ↦ ⟪(closure unitSquare).indicator (gradient φ) (xAxisEmbed t), !₂[1, 0]⟫) =
      (Icc (0 : ℝ) 1).indicator (fun t ↦ ⟪gradient φ (xAxisEmbed t), !₂[1, 0]⟫) := by
    ext t; by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have hmem : xAxisEmbed t ∈ closure unitSquare := by rwa [← mem_preimage, hpre]
      simp [ht, hmem]
    · have hmem : xAxisEmbed t ∉ closure unitSquare := by rwa [← mem_preimage, hpre]
      simp [ht, hmem]
  have hsub_Icc : Icc (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 := fun _ ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hind_eq, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub_Icc,
    integral_Icc_eq_integral_Ioc, setIntegral_Ioc_gradient_xAxisEmbed hφ zero_le_one]
  simp [xAxisEmbed_def]

/-- Boundary jump signed measure $\delta_{(0, 0)} - \delta_{(1, 0)}$ in Example 2.13. -/
noncomputable def concentrationJumpMeasure : SignM 2 :=
  (Measure.dirac !₂[0, 0]).toSignedMeasure - (Measure.dirac !₂[1, 0]).toSignedMeasure

theorem concentrationJumpMeasure_def :
    concentrationJumpMeasure =
      (Measure.dirac !₂[0, 0]).toSignedMeasure - (Measure.dirac !₂[1, 0]).toSignedMeasure := (rfl)

theorem hasNormalTraceMeasure_closure_unitSquare :
    HasNormalTraceMeasure concentrationDomain concentrationField (closure unitSquare)
      concentrationJumpMeasure := by
  have hconc (x : Euc (Fin 2)) (hx : x ∈ concentrationDomain) :
      IsConcentratedOn (Measure.dirac x).toSignedMeasure concentrationDomain := by
    rw [isConcentratedOn_iff, Measure.variation_toSignedMeasure,
      Measure.dirac_apply' x isOpen_concentrationDomain.measurableSet.compl,
      indicator_of_notMem (not_not_intro hx)]
  have h0 : (!₂[0, 0] : Euc (Fin 2)) ∈ concentrationDomain := by
    simp [concentrationDomain_def, mem_openCube, Fin.forall_fin_two]
  have h1 : (!₂[1, 0] : Euc (Fin 2)) ∈ concentrationDomain := by
    simp [concentrationDomain_def, mem_openCube, Fin.forall_fin_two]
  refine hasNormalTraceMeasure_iff.mpr ⟨(hconc _ h0).sub (hconc _ h1), fun φ hφ hc _ ↦ ?_⟩
  rw [normalTraceC1_closure_unitSquare_eq hφ hc, concentrationJumpMeasure_def,
    VectorMeasure.integral_mul_toSignedMeasure_sub
      (hφ.continuous.integrable_of_hasCompactSupport hc)
      (hφ.continuous.integrable_of_hasCompactSupport hc), integral_dirac, integral_dirac]

private lemma concentrationJumpMeasure_apply_origin :
    concentrationJumpMeasure ({!₂[0, 0]} : Set (Euc (Fin 2))) = 1 := by
  have hnot : (!₂[1, 0] : Euc (Fin 2)) ∉ ({!₂[0, 0]} : Set (Euc (Fin 2))) := fun h ↦ by
    have h1 := congrArg (fun v : Euc (Fin 2) ↦ v 0) (mem_singleton_iff.mp h); norm_num at h1
  rw [concentrationJumpMeasure_def, Measure.toSignedMeasure_sub_apply (measurableSet_singleton _),
    Measure.real, Measure.real, Measure.dirac_apply_of_mem (mem_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _), indicator_of_notMem hnot]; norm_num

theorem concentrationJumpMeasure_ne_zero : concentrationJumpMeasure ≠ 0 := fun h0 ↦ by
  have h := concentrationJumpMeasure_apply_origin; simp [h0] at h

/-- Explicit sign-erratum refutation for Example 2.13 (`main.tex` line 1009). -/
theorem not_hasNormalTraceMeasure_closure_unitSquare_exteriorSign :
    ¬ HasNormalTraceMeasure concentrationDomain concentrationField (closure unitSquare)
        ((Measure.dirac !₂[1, 0]).toSignedMeasure - (Measure.dirac !₂[0, 0]).toSignedMeasure) := by
  intro hbad
  have heq : concentrationJumpMeasure = -concentrationJumpMeasure :=
    (hasNormalTraceMeasure_closure_unitSquare.unique isOpen_concentrationDomain hbad).trans
      (by simp [concentrationJumpMeasure_def])
  have heval := congrArg (fun ν : SignM 2 ↦ ν ({!₂[0, 0]} : Set (Euc (Fin 2)))) heq
  simp only [neg_apply, concentrationJumpMeasure_apply_origin] at heval
  norm_num at heval

end ConcentrationJumpExample

/-! ### 6. Global existence of measure solutions to $-\mathrm{div}\,\mathbf{F} = \sigma$
(Section 11, Theorem 11.1) -/

section GlobalExistence
variable {n : ℕ}

private lemma poincare_sup_le_of_tsupport_subset [NeZero n] {Ω : Set (Euc (Fin n))}
    {R : ℝ} (hR : 0 < R) (hΩR : closure Ω ⊆ ball 0 R)
    {φ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ Ω)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x ∈ closure Ω, ‖gradient φ x‖ ≤ B) (x : Euc (Fin n)) :
    |φ x| ≤ 2 * R * B := by
  by_cases hxΩ : x ∈ Ω; swap
  · rw [image_eq_zero_of_notMem_tsupport (fun hx ↦ hxΩ (hsupp hx)), abs_zero]; positivity
  have hx0_lt : |x 0| < R := by
    simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le x 0).trans_lt (mem_ball_zero_iff.mp (hΩR (subset_closure hxΩ)))
  let e₀ : Euc (Fin n) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let γ : ℝ → Euc (Fin n) := fun t ↦ x + (t - x 0) • e₀
  have hγ_deriv (t : ℝ) : HasDerivAt γ e₀ t := by
    simpa [γ, one_smul] using ((hasDerivAt_id t).sub_const (x 0)).smul_const e₀ |>.const_add x
  have hg_deriv (t : ℝ) : HasDerivAt (φ ∘ γ) ⟪gradient φ (γ t), e₀⟫ t := by
    have hd := (hφ.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    rwa [← inner_gradient_left] at hd
  have hg_bound (t : ℝ) : ‖⟪gradient φ (γ t), e₀⟫‖ ≤ B := by
    rw [Real.norm_eq_abs]
    by_cases hγΩ : γ t ∈ Ω
    · exact (abs_real_inner_le_norm _ _).trans
        (by rw [he₀_norm, mul_one]; exact hB (γ t) (subset_closure hγΩ))
    · have h0 : gradient φ (γ t) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hγΩ (hsupp (tsupport_gradient_subset φ hmem))
      simpa [h0] using hB0
  have hle : -R ≤ x 0 := by linarith [abs_lt.mp hx0_lt]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ ∘ γ)
    (fun t _ ↦ (hg_deriv t).differentiableAt)
    (fun t _ ↦ by rw [(hg_deriv t).deriv]; exact hg_bound t)
    (convex_Icc (-R) (x 0)) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
  have hγ_start_out : γ (-R) ∉ Ω := fun hmem ↦ by
    have hb : ‖γ (-R)‖ < R := mem_ball_zero_iff.mp (hΩR (subset_closure hmem))
    have h1 := PiLp.norm_apply_le (γ (-R)) 0
    have hc0 : (γ (-R)) 0 = -R := by simp [γ, e₀]
    rw [hc0, Real.norm_eq_abs, abs_neg, abs_of_pos hR] at h1; linarith
  have hφ_start : φ (γ (-R)) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx ↦ hγ_start_out (hsupp hx)
  have hγ_end : γ (x 0) = x := by simp [γ]
  simp only [Function.comp_apply, hγ_end, hφ_start, sub_zero, Real.norm_eq_abs] at hmvt
  have hlen : |x 0 - (-R)| ≤ 2 * R := by
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith [abs_lt.mp hx0_lt])]; linarith [abs_lt.mp hx0_lt]
  exact hmvt.trans ((mul_le_mul_of_nonneg_left hlen hB0).trans_eq (by ring))

/-- **Theorem 11.1 (`main.tex` lines 4743–4834)**: on any bounded open
set $\Omega \subseteq \mathbb{R}^n$ ($n \ge 1$), every finite signed Radon measure $\sigma$
concentrated on $\Omega$ admits $\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$ solving
$-\mathrm{div}\,\mathbf{F} = \sigma$ in $\mathcal{D}'(\Omega)$. -/
theorem exists_isExtendedDivMeasure_neg_divMeasure_eq [NeZero n]
    {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {σ : SignM n} (hσ : IsConcentratedOn σ Ω) :
    ∃ F : VecM n, IsExtendedDivMeasure Ω F ∧ -divMeasure Ω F = σ := by
  rcases Ω.eq_empty_or_nonempty with rfl | _
  · have hσ0 : σ = 0 := by
      have hvar0 : σ.variation univ = 0 := by simpa using isConcentratedOn_iff.mp hσ
      exact VectorMeasure.ext fun A _ ↦ eNorm_eq_zero.mp <| nonpos_iff_eq_zero.mp <|
        (σ.eNorm_measure_le_variation A).trans ((measure_mono (subset_univ A)).trans_eq hvar0)
    exact ⟨0, isExtendedDivMeasure_zero ∅, by simp [hσ0]⟩
  let K : Set (Euc (Fin n)) := closure Ω
  have hK : IsCompact K :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hbdd.closure⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨R, hR_pos, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
  let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hΩ⟩
  let G : 𝓓(Ω₀, ℝ) →ₗ[ℝ] C(K, Euc (Fin n)) :=
    { toFun := fun φ ↦ ⟨fun y : K ↦ gradient (φ : Euc (Fin n) → ℝ) y.1,
        (continuous_gradient_of_contDiff (φ.contDiff.of_le (by simp))).comp continuous_subtype_val⟩
      map_add' := fun φ ψ ↦ by
        ext y i
        have h1 : ContDiff ℝ 1 (φ : Euc (Fin n) → ℝ) := φ.contDiff.of_le (by simp)
        have h2 : ContDiff ℝ 1 (ψ : Euc (Fin n) → ℝ) := ψ.contDiff.of_le (by simp)
        change (gradient ((φ : Euc (Fin n) → ℝ) + (ψ : Euc (Fin n) → ℝ)) y.1).ofLp i = _
        simp [gradient_add_of_contDiff h1 h2]
      map_smul' := fun c φ ↦ by
        ext y i; change (gradient (c • (φ : Euc (Fin n) → ℝ)) y.1).ofLp i = _
        simp [gradient_smul_fun] }
  let S : 𝓓(Ω₀, ℝ) →ₗ[ℝ] ℝ := (signedMeasureDist Ω₀ σ).toLinearMap
  have hS_apply (φ : 𝓓(Ω₀, ℝ)) : S φ = ∫ᵛ x, φ x ∂[mulRR; σ] := signedMeasureDist_apply Ω₀ σ φ
  let C₀ : ℝ := 2 * R * σ.variation.real univ
  have hS_bound (φ : 𝓓(Ω₀, ℝ)) : ‖S φ‖ ≤ C₀ * ‖G φ‖ := by
    have hpt (x : Euc (Fin n)) : |φ x| ≤ 2 * R * ‖G φ‖ :=
      poincare_sup_le_of_tsupport_subset hR_pos hKR (φ.contDiff.of_le (by simp))
        φ.tsupport_subset (norm_nonneg (G φ))
        (fun y hy ↦ ContinuousMap.norm_coe_le_norm (G φ) ⟨y, hy⟩) x
    have hmul : ‖mulRR‖ ≤ 1 := by simp
    rw [hS_apply]
    exact (VectorMeasure.norm_integral_le_of_norm_le_const
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hpt x))).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by positivity))
        measureReal_nonneg).trans_eq (by ring))
  let W : Submodule ℝ C(K, Euc (Fin n)) := LinearMap.range G
  let pick : W → 𝓓(Ω₀, ℝ) := fun w ↦ w.2.choose
  have hpick (w : W) : G (pick w) = w.1 := w.2.choose_spec
  have hS_well (w : W) (φ : 𝓓(Ω₀, ℝ)) (hφ : G φ = w.1) : S (pick w) = S φ := by
    have hker : G (pick w - φ) = 0 := by rw [map_sub, hpick w, hφ, sub_self]
    have hb := hS_bound (pick w - φ)
    rwa [hker, norm_zero, mul_zero, norm_le_zero_iff, map_sub, sub_eq_zero] at hb
  let L₀_lin : W →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ S (pick w)
      map_add' := fun w₁ w₂ ↦ by
        rw [hS_well (w₁ + w₂) (pick w₁ + pick w₂) (by simp [hpick]), map_add]
      map_smul' := fun c w ↦ by
        rw [hS_well (c • w) (c • pick w) (by simp [hpick]), map_smul, RingHom.id_apply] }
  let L₀ : StrongDual ℝ W := L₀_lin.mkContinuous C₀ fun w ↦
    (hS_bound (pick w)).trans_eq (by rw [hpick w]; rfl)
  obtain ⟨L, hL_ext, -⟩ := exists_extension_norm_eq W L₀
  have hLG (φ : 𝓓(Ω₀, ℝ)) : L (G φ) = S φ :=
    (hL_ext ⟨G φ, ⟨φ, rfl⟩⟩).trans (hS_well ⟨G φ, ⟨φ, rfl⟩⟩ φ rfl)
  let ι (i : Fin n) : C(K, ℝ) →ₗ[ℝ] C(K, Euc (Fin n)) :=
    { toFun := fun u ↦ ⟨fun y ↦ u y • EuclideanSpace.single i 1,
        u.continuous.smul continuous_const⟩
      map_add' := fun _ _ ↦ by ext y j; simp [add_smul]
      map_smul' := fun _ _ ↦ by ext y j; simp [mul_smul] }
  have hι_norm (i : Fin n) (u : C(K, ℝ)) : ‖ι i u‖ ≤ ‖u‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun y ↦ by
      simpa [ι, norm_smul] using ContinuousMap.norm_coe_le_norm u y
  let Λ (i : Fin n) : C_c(K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ L (ι i u.toContinuousMap)
      map_add' := fun u v ↦ by change L (ι i (u.toContinuousMap + v.toContinuousMap)) = _; simp
      map_smul' := fun c u ↦ by change L (ι i (c • u.toContinuousMap)) = _; simp }
  have hΛ_bdd (i : Fin n) (f : C_c(K, ℝ)) : BddAbove (Λ i '' Icc 0 f) := by
    refine ⟨‖L‖ * ‖f.toContinuousMap‖, ?_⟩; rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
    have hgnorm : ‖g.toContinuousMap‖ ≤ ‖f.toContinuousMap‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg f.toContinuousMap)).mpr fun y ↦ by
        change ‖g y‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (CompactlySupportedContinuousMap.le_def.mp hg0 y)]
        exact (CompactlySupportedContinuousMap.le_def.mp hgf y).trans
          ((le_abs_self (f y)).trans (ContinuousMap.norm_coe_le_norm f.toContinuousMap y))
    exact (le_abs_self _).trans <| (Real.norm_eq_abs _).symm.trans_le <|
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((hι_norm i _).trans hgnorm) (norm_nonneg L))
  let μp (i : Fin n) : Measure K :=
    _root_.RealRMK.rieszMeasure (TauCeti.RealRMK.posPart (Λ i) (hΛ_bdd i))
  let μm (i : Fin n) : Measure K :=
    _root_.RealRMK.rieszMeasure (TauCeti.RealRMK.negPart (Λ i) (hΛ_bdd i))
  let mp (i : Fin n) : Measure (Euc (Fin n)) := ((μp i).map Subtype.val).restrict Ω
  let mm (i : Fin n) : Measure (Euc (Fin n)) := ((μm i).map Subtype.val).restrict Ω
  let e (i : Fin n) : Euc (Fin n) := EuclideanSpace.single i 1
  let F : VecM n :=
    ∑ i : Fin n, ((mp i).withDensityᵥ (fun _ ↦ e i) - (mm i).withDensityᵥ (fun _ ↦ e i))
  have hF_conc : IsConcentratedOn F Ω := by
    change IsConcentratedOn (∑ i ∈ Finset.univ,
      ((mp i).withDensityᵥ (fun _ ↦ e i) - (mm i).withDensityᵥ (fun _ ↦ e i))) Ω
    refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ ?_; rw [Finset.sum_insert hi]
    exact ((isConcentratedOn_restrict_withDensityᵥ _ hΩ.measurableSet _).sub
      (isConcentratedOn_restrict_withDensityᵥ _ hΩ.measurableSet _)).add ih
  have hrep : ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ᵛ x, φ x ∂[mulRR; -σ] = -∫ᵛ x, gradient φ x ∂[innerSL ℝ; F] := by
    intro φ hφ hc hsupp; let φ₀ : 𝓓(Ω₀, ℝ) := ⟨φ, hφ, hc, hsupp⟩
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    rw [VectorMeasure.integral_neg_vectorMeasure, neg_inj]; symm
    rw [show (∫ᵛ x, φ x ∂[mulRR; σ]) = S φ₀ from (hS_apply φ₀).symm]
    change ∫ᵛ x, gradient φ x ∂[innerSL ℝ; ∑ i ∈ Finset.univ,
      ((mp i).withDensityᵥ (fun _ ↦ e i) - (mm i).withDensityᵥ (fun _ ↦ e i))] = S φ₀
    rw [VectorMeasure.integral_finsetSum_vectorMeasure
      (fun _ _ ↦ integrable_gradient_vectorMeasure _ hφ1 hc)]
    have hterm (i : Fin n) :
        ∫ᵛ x, gradient φ x ∂[innerSL ℝ;
            (mp i).withDensityᵥ (fun _ ↦ e i) - (mm i).withDensityᵥ (fun _ ↦ e i)] =
          L (ι i ⟨fun y : K ↦ (G φ₀ y).ofLp i,
            (EuclideanSpace.proj i).continuous.comp (G φ₀).continuous⟩) := by
      rw [VectorMeasure.integral_sub_vectorMeasure
          (integrable_gradient_vectorMeasure _ hφ1 hc) (integrable_gradient_vectorMeasure _ hφ1 hc),
        VectorMeasure.integral_withDensityᵥ (innerSL ℝ) (integrable_const _)
          (integrable_gradient_vectorMeasure _ hφ1 hc),
        VectorMeasure.integral_withDensityᵥ (innerSL ℝ) (integrable_const _)
          (integrable_gradient_vectorMeasure _ hφ1 hc)]
      have heval_meas (ν : Measure K) [IsFiniteMeasure ν] :
          ∫ x in Ω, innerSL ℝ (gradient φ x) (e i) ∂(ν.map Subtype.val) =
            ∫ y : K, (G φ₀ y).ofLp i ∂ν := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
            have h0 : gradient φ x = 0 := image_eq_zero_of_notMem_tsupport
              fun hx ↦ hxΩ (hsupp (tsupport_gradient_subset φ hx))
            simp [h0],
          integral_map continuous_subtype_val.measurable.aemeasurable
            (continuous_inner.comp ((continuous_gradient_of_contDiff hφ1).prodMk
              continuous_const)).aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        change ⟪gradient φ y.1, EuclideanSpace.single i 1⟫ = (gradient φ y.1).ofLp i
        rw [EuclideanSpace.inner_single_right]; simp
      rw [heval_meas (μp i), heval_meas (μm i)]
      exact TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart
        (hΛ_bdd i) (CompactlySupportedContinuousMap.continuousMapEquiv
          ⟨fun y : K ↦ (G φ₀ y).ofLp i, (EuclideanSpace.proj i).continuous.comp (G φ₀).continuous⟩)
    simp_rw [hterm, ← map_sum]
    have hsum_G : (∑ i : Fin n, ι i ⟨fun y : K ↦ (G φ₀ y).ofLp i,
        (EuclideanSpace.proj i).continuous.comp (G φ₀).continuous⟩) = G φ₀ := by
      ext y j
      have heval : ((∑ i : Fin n, ι i ⟨fun y : K ↦ (G φ₀ y).ofLp i,
          (EuclideanSpace.proj i).continuous.comp (G φ₀).continuous⟩) y).ofLp j =
            ∑ i : Fin n, (G φ₀ y).ofLp i * Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ) j := by
        simp [ι, ContinuousMap.coe_sum, Finset.sum_apply, EuclideanSpace.single]; rfl
      rw [heval, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℝ) hij.symm]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    rw [hsum_G, hLG φ₀]
  obtain ⟨hF_ext, hdiv⟩ :=
    isExtendedDivMeasure_and_divMeasure_eq_of_integral_smooth_eq hΩ hF_conc hσ.neg hrep
  exact ⟨F, hF_ext, by rw [hdiv, neg_neg]⟩

/-- Weak-form corollary of Theorem 11.1 (line 4748). -/
theorem exists_isExtendedDivMeasure_integral_gradient_eq [NeZero n]
    {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {σ : SignM n} (hσ : IsConcentratedOn σ Ω) :
    ∃ F : VecM n, IsExtendedDivMeasure Ω F ∧ -divMeasure Ω F = σ ∧
      ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ᵛ x, gradient φ x ∂[innerSL ℝ; F] = ∫ᵛ x, φ x ∂[mulRR; σ] := by
  obtain ⟨F, hF, hdiv⟩ := exists_isExtendedDivMeasure_neg_divMeasure_eq hΩ hbdd hσ
  refine ⟨F, hF, hdiv, fun φ hφ hc hsupp ↦ ?_⟩
  rw [← hdiv, VectorMeasure.integral_neg_vectorMeasure,
    integral_divMeasure_eq_neg_integral_gradient_smooth hΩ hF hφ hc hsupp, neg_neg]

end GlobalExistence

end Papers.arxiv_2410_09214
