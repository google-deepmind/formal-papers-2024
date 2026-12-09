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

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2412_05349.SystemSolution

import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Controllability of Linear Tempered Fractional Differential Systems
Formalizes Section 3.1 ("Controllability analysis", lines 494–715) of Lamrani, Zitane, and Torres,
*Controllability and observability of tempered fractional differential systems*
(`arXiv:2412.05349`).

## Main declarations
- `integrableOn_temperedDuhamelKernel_mulVec_of_memℒp_two`, `controllabilityMap`,
  `controllabilityMapLp`: $L^2$ Duhamel integrability and $L_T$ (`\ref{Defcon2}`).
- `IsNullControllableOn`, `IsCompleteControllableOn`, `IsClassicalNullControllableOn`,
  `IsClassicalCompleteControllableOn`: mild $L^2$ and classical $C^1$ controllability.
- `temperedControllabilityGramian`, `gramianSteeringControl`, `targetSteeringControl`: Gramian
  (`\eqref{GramCon}`) and open-loop steering controls (`\eqref{controlform}`).
- `isCompleteControllableOn_iff_isControllable`,
  `isClassicalCompleteControllableOn_iff_isControllable`,
  `isCompleteControllableOn_iff_controllabilityRank_eq_card`: Kalman criteria (`\ref{thm:K:c}`).
- `posDef_temperedControllabilityGramian_iff_isControllable`,
  `isUnit_temperedControllabilityGramian_iff_posDef`,
  `isCompleteControllableOn_iff_posDef_temperedControllabilityGramian`,
  `surjective_controllabilityMapLp_iff_posDef_temperedControllabilityGramian`,
  `isNullControllableOn_iff_posDef_temperedControllabilityGramian`: Gramian (`\ref{theo2}`).
-/

public section
namespace Papers.arxiv_2412_05349

open Filter MeasureTheory Set
open scoped ContDiff Matrix Matrix.Norms.L2Operator Topology

section Helpers
private noncomputable abbrev kerB {n m : Type*} [Fintype n] [DecidableEq n] (α ρ : ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (s : ℝ) : Matrix n m ℝ :=
  temperedDuhamelKernel α ρ A s * B
private noncomputable def mvL {n m : Type*} [Fintype m] (M : Matrix n m ℝ) :
    (m → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap
  { toFun := (M *ᵥ ·), map_add' := Matrix.mulVec_add M, map_smul' := Matrix.mulVec_smul M }
private noncomputable def dotCLM {n : Type*} [Fintype n] (z : n → ℝ) : (n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := (z ⬝ᵥ ·), map_add' := fun _ _ ↦ dotProduct_add _ _ _,
      map_smul' := fun _ _ ↦ dotProduct_smul _ _ _ }
private lemma contOn_duhamel {n m : Type*} [Fintype n] [DecidableEq n] {α ρ T : ℝ} (hα : 0 < α)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) : ContinuousOn (fun t ↦ kerB α ρ A B (T - t)) (Ioo 0 T) :=
  (continuous_id.matrix_mul continuous_const).comp_continuousOn
    ((continuousOn_temperedDuhamelKernel hα ρ A).comp (continuousOn_const.sub continuousOn_id)
      fun _ (ht : _ ∈ Ioo 0 T) ↦ sub_pos.mpr ht.2)
private lemma contOn_duhamel_T {n m : Type*} [Fintype n] [DecidableEq n] {α ρ T : ℝ} (hα : 0 < α)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (z : n → ℝ) :
    ContinuousOn (fun t ↦ (kerB α ρ A B (T - t))ᵀ *ᵥ z) (Ioo 0 T) :=
  (continuous_id.matrix_transpose.matrix_mulVec continuous_const).comp_continuousOn
    (contOn_duhamel hα A B)
private lemma int_sq_sub_rpow_Ioo {α T : ℝ} (hα : 1 / 2 < α) (hT : 0 ≤ T) :
    IntegrableOn (fun s : ℝ ↦ (T - s) ^ (2 * α - 2)) (Ioo 0 T) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp (by simpa [sub_self] using
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T)
      (by linarith : -1 < 2 * α - 2)).comp_sub_left T).symm)
private lemma memLp_two_of_le_sub_rpow {E : Type*} [NormedAddCommGroup E]
    {α T C : ℝ} (hα : 1 / 2 < α) (hT : 0 ≤ T) {f : ℝ → E} (hf : ContinuousOn f (Ioo 0 T))
    (hbd : ∀ τ ∈ Ioo 0 T, ‖f τ‖ ≤ C * (T - τ) ^ (α - 1)) :
    MeasureTheory.MemLp f 2 (volume.restrict (Icc 0 T)) := by
  have hae : volume.restrict (Ioo 0 T) = volume.restrict (Icc 0 T) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hmeas := hae ▸ hf.aestronglyMeasurable measurableSet_Ioo
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hmeas, ← hae]
  refine ((int_sq_sub_rpow_Ioo hα hT).const_mul (C ^ 2)).mono'
    ((hmeas.mono_measure hae.le).norm.pow 2) ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦
      by rw [Real.norm_of_nonneg (sq_nonneg _)]
         refine (pow_le_pow_left₀ (norm_nonneg _) (hbd τ hτ) 2).trans_eq ?_
         rw [mul_pow, ← Real.rpow_natCast ((T - τ) ^ (α - 1)) 2,
           ← Real.rpow_mul (sub_pos.mpr hτ.2).le]; congr 2; ring)
private lemma eqOn_zero_of_continuousOn_Ioo_of_nonneg_integral {T : ℝ} {g : ℝ → ℝ}
    (hg_c : ContinuousOn g (Ioo 0 T)) (hg_nn : ∀ t ∈ Ioo 0 T, 0 ≤ g t)
    (hg_i : IntegrableOn g (Ioo 0 T)) (hg_int : (∫ t in Ioo 0 T, g t) = 0) :
    EqOn g 0 (Ioo 0 T) := by
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioo).mono hg_nn) hg_i).mp hg_int
  intro t₀ ht₀; by_contra hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff_ball.mp (Eventually.and
    (Ioo_mem_nhds ht₀.1 ht₀.2) ((hg_c.continuousAt (Ioo_mem_nhds ht₀.1 ht₀.2)).eventually
      (Ioi_mem_nhds (lt_of_le_of_ne (hg_nn t₀ ht₀) (Ne.symm hne)))))
  have h0 := measure_mono_null (fun t ht ↦ (hr_sub t (Metric.mem_ball.mp ht)).2.ne') (ae_iff.mp hae)
  rw [Measure.restrict_apply measurableSet_ball,
    inter_eq_left.mpr fun t ht ↦ (hr_sub t (Metric.mem_ball.mp ht)).1] at h0
  exact (Metric.measure_ball_pos volume t₀ hr_pos).ne' h0
private noncomputable def mvR {n p : Type*} [Fintype n] [Fintype p] (v : n → ℝ) :
    Matrix p n ℝ →L[ℝ] (p → ℝ) := LinearMap.toContinuousLinearMap
  { toFun := (· *ᵥ v), map_add' := fun _ _ ↦ Matrix.add_mulVec _ _ _,
    map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec] }
private noncomputable def transposeCLM {n m : Type*} [Fintype n] [Fintype m] :
    Matrix n m ℝ →L[ℝ] Matrix m n ℝ := LinearMap.toContinuousLinearMap
  { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
    map_smul' := fun _ _ ↦ Matrix.transpose_smul _ _ }
private lemma exists_norm_duhamel_mul_le {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {α ρ T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    ∃ C ≥ 0, ∀ s ∈ Ioc 0 T, ‖kerB α ρ A B s‖ ≤ C * s ^ (α - 1) := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Real.continuous_exp.comp ((continuous_const (y := -ρ)).mul continuous_id)).continuousOn.smul
      ((Matrix.continuousOn_mittagLeffler_rpow_smul hα α A).mono fun _ h ↦ h.1))
  refine ⟨K * ‖B‖, mul_nonneg ((norm_nonneg _).trans (hK 0 ⟨le_rfl, hT⟩)) (norm_nonneg B),
    fun s hs ↦ ?_⟩
  have hsr : 0 ≤ s ^ (α - 1) := Real.rpow_nonneg hs.1.le _
  have h1 : ‖temperedDuhamelKernel α ρ A s‖ ≤ s ^ (α - 1) * K := by
    rw [temperedDuhamelKernel_def, mul_comm (Real.exp _), mul_smul, norm_smul,
      Real.norm_of_nonneg hsr]; exact mul_le_mul_of_nonneg_left (hK s ⟨hs.1.le, hs.2⟩) hsr
  exact (Matrix.l2_opNorm_mul _ B).trans ((mul_le_mul_of_nonneg_right h1 (norm_nonneg B)).trans_eq
    (by ring))
private lemma duhamel_perp_eq {n m : Type*} [Fintype n] [DecidableEq n] {α ρ s : ℝ}
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (z : n → ℝ) : (kerB α ρ A B s)ᵀ *ᵥ z =
      (Real.exp (-ρ * s) * s ^ (α - 1)) •
        (Bᵀ *ᵥ (NormedAlgebra.mittagLeffler α α (s ^ α • Aᵀ) *ᵥ z)) := by
  rw [kerB, temperedDuhamelKernel_def, Matrix.smul_mul, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mittagLeffler,
    Matrix.transpose_smul]
private lemma duhamel_perp_of_forall_mulVec_pow_eq_zero {n m : Type*} [Fintype n] [DecidableEq n]
    {α : ℝ} (hα : 0 < α) (ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) {z : n → ℝ}
    (hz : ∀ k : ℕ, (Bᵀ * Aᵀ ^ k) *ᵥ z = 0) (s : ℝ) : (kerB α ρ A B s)ᵀ *ᵥ z = 0 := by
  rw [duhamel_perp_eq]
  have hsum : HasSum (fun k : ℕ ↦ Bᵀ *ᵥ (((Real.Gamma (α * ↑k + α))⁻¹ • (s ^ α • Aᵀ) ^ k) *ᵥ z))
      (Bᵀ *ᵥ (NormedAlgebra.mittagLeffler α α (s ^ α • Aᵀ) *ᵥ z)) :=
    ((Matrix.mittagLeffler_hasSum hα α (s ^ α • Aᵀ)).mapL (mvR z)).mapL (mvL Bᵀ)
  rw [hsum.unique (hasSum_zero.congr_fun fun k ↦ by simp only [smul_pow, Matrix.smul_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, hz k, smul_zero]), smul_zero]
private lemma forall_mulVec_pow_eq_zero_of_duhamel_perp {n m : Type*} [Fintype n] [DecidableEq n]
    {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) {z : n → ℝ}
    (hperp : ∀ τ ∈ Ioo 0 T, (kerB α ρ A B (T - τ))ᵀ *ᵥ z = 0) : ∀ k : ℕ, (Bᵀ * Aᵀ ^ k) *ᵥ z = 0 :=
  Matrix.forall_mulVec_pow_eq_zero_of_mittagLeffler hα hα hT fun t ht ↦ by
    have h0 := hperp (T - t) ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
    rw [sub_sub_cancel, duhamel_perp_eq] at h0; exact (smul_eq_zero.mp h0).resolve_left
      (mul_ne_zero (Real.exp_pos _).ne' (Real.rpow_pos_of_pos ht.1 _).ne')
end Helpers

section ControllabilityMap
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
/-- $L^2$ integrability of the tempered Duhamel integrand on $(0, T)$ when $\alpha > 1/2$. -/
theorem integrableOn_temperedDuhamelKernel_mulVec_of_memℒp_two {α ρ T : ℝ} (hα : 1 / 2 < α)
    (hT : 0 ≤ T) (A : Matrix n n ℝ) (B : Matrix n m ℝ) {u : ℝ → m → ℝ}
    (hu : MeasureTheory.MemLp u 2 (volume.restrict (Icc 0 T))) :
    IntegrableOn (fun τ ↦ (temperedDuhamelKernel α ρ A (T - τ) * B) *ᵥ u τ) (Ioo 0 T) := by
  classical
  have hα0 : 0 < α := by linarith
  obtain ⟨C, hC_nn, hC⟩ := exists_norm_temperedDuhamelKernel_mul_mulVec_le (ρ := ρ) hα0 hT A B
  have hsub : volume.restrict (Ioo 0 T) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono Ioo_subset_Icc_self le_rfl
  have hrpow := (memLp_two_of_le_sub_rpow (C := 1) hα hT
    ((continuousOn_const.sub continuousOn_id).rpow_const (p := α - 1) fun _
      (hτ : _ ∈ Ioo 0 T) ↦ Or.inl (sub_pos.mpr hτ.2).ne') fun τ hτ ↦ by
      simp [Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)]).mono_measure hsub
  refine ((hrpow.integrable_mul (hu.mono_measure hsub).norm).const_mul C).mono'
    ((continuous_fst.matrix_mulVec continuous_snd).comp_aestronglyMeasurable₂
      ((contOn_duhamel hα0 A B).aestronglyMeasurable measurableSet_Ioo)
      (hu.mono_measure hsub).aestronglyMeasurable) ((ae_restrict_mem measurableSet_Ioo).mono
        fun τ hτ ↦ ?_)
  simpa only [Pi.mul_apply, Pi.sub_apply, id_eq, Real.norm_of_nonneg (norm_nonneg _), mul_assoc]
    using (hC (T - τ) ⟨sub_pos.mpr hτ.2, by linarith [hτ.1]⟩ (u τ)).trans
      (mul_le_mul_of_nonneg_left le_rfl (mul_nonneg hC_nn (Real.rpow_nonneg
        (sub_pos.mpr hτ.2).le _)))
/-- The controllability map $L_T$ of `\ref{Defcon2}`. -/
noncomputable def controllabilityMap (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ)
    (u : ℝ → m → ℝ) : n → ℝ := temperedDuhamelConvolution α ρ A B u T
/-- Definitional unfolding of `controllabilityMap`. -/
theorem controllabilityMap_def (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ)
    (u : ℝ → m → ℝ) :
    controllabilityMap α ρ A B T u = temperedDuhamelConvolution α ρ A B u T := by rfl
private lemma temperedDuhamelConvolution_congr_ae {α ρ T : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {u v : ℝ → m → ℝ} (h : u =ᵐ[volume.restrict (Icc 0 T)] v) :
    temperedDuhamelConvolution α ρ A B u T = temperedDuhamelConvolution α ρ A B v T := by
  rw [temperedDuhamelConvolution_def, temperedDuhamelConvolution_def]
  exact integral_congr_ae (Filter.Eventually.mono
    (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) h) fun _ hτ ↦ congrArg _ hτ)
/-- The linear controllability operator $L_T : L^2([0, T]; \mathbb{R}^m) \to \mathbb{R}^n$
(`\ref{Defcon2}`) for $\alpha > 1/2$ and $T \ge 0$. -/
noncomputable def controllabilityMapLp (α ρ : ℝ) (hα : 1 / 2 < α) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {T : ℝ} (hT : 0 ≤ T) :
    MeasureTheory.Lp (m → ℝ) 2 (volume.restrict (Icc 0 T)) →ₗ[ℝ] (n → ℝ) where
  toFun u := temperedDuhamelConvolution α ρ A B u T
  map_add' u v := by
    have hI := fun {f : ℝ → m → ℝ} ↦
      integrableOn_temperedDuhamelKernel_mulVec_of_memℒp_two (ρ := ρ) hα hT A B (u := f)
    rw [temperedDuhamelConvolution_congr_ae (Lp.coeFn_add u v),
      temperedDuhamelConvolution_add (hI (Lp.memLp u)) (hI (Lp.memLp v))]
  map_smul' c u := by simp [temperedDuhamelConvolution_congr_ae (Lp.coeFn_smul c u),
    temperedDuhamelConvolution_smul]
/-- Evaluation formula for `controllabilityMapLp`. -/
@[simp] theorem controllabilityMapLp_apply (α ρ : ℝ) (hα : 1 / 2 < α) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {T : ℝ} (hT : 0 ≤ T)
    (u : MeasureTheory.Lp (m → ℝ) 2 (volume.restrict (Icc 0 T))) :
    controllabilityMapLp α ρ hα A B hT u = temperedDuhamelConvolution α ρ A B u T := by rfl
end ControllabilityMap

section ControllabilityPredicates
variable {n m : Type*} [Fintype n] [Fintype m]
/-- Classical $C^1$ null controllability on $[0, T]$ with respect to `IsTemperedLinearSolution`. -/
def IsClassicalNullControllableOn (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ) : Prop :=
  ∀ y₀ : n → ℝ, ∃ u : ℝ → m → ℝ, ContDiffOn ℝ 1 u (Icc 0 T) ∧
    ∃ y : ℝ → n → ℝ, IsTemperedLinearSolution α ρ A B y₀ u T y ∧ y T = 0
/-- Definitional unfolding of `IsClassicalNullControllableOn`. -/
@[simp, grind =] theorem isClassicalNullControllableOn_iff (α ρ : ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (T : ℝ) : IsClassicalNullControllableOn α ρ A B T ↔ ∀ y₀ : n → ℝ,
      ∃ u : ℝ → m → ℝ, ContDiffOn ℝ 1 u (Icc 0 T) ∧
      ∃ y : ℝ → n → ℝ, IsTemperedLinearSolution α ρ A B y₀ u T y ∧ y T = 0 := by rfl
/-- Classical $C^1$ complete controllability on $[0, T]$. -/
def IsClassicalCompleteControllableOn (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ) :
    Prop := ∀ y₀ y₁ : n → ℝ, ∃ u : ℝ → m → ℝ, ContDiffOn ℝ 1 u (Icc 0 T) ∧
  ∃ y : ℝ → n → ℝ, IsTemperedLinearSolution α ρ A B y₀ u T y ∧ y T = y₁
/-- Definitional unfolding of `IsClassicalCompleteControllableOn`. -/
@[simp, grind =] theorem isClassicalCompleteControllableOn_iff (α ρ : ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (T : ℝ) : IsClassicalCompleteControllableOn α ρ A B T ↔ ∀ y₀ y₁ : n → ℝ,
      ∃ u : ℝ → m → ℝ, ContDiffOn ℝ 1 u (Icc 0 T) ∧
      ∃ y : ℝ → n → ℝ, IsTemperedLinearSolution α ρ A B y₀ u T y ∧ y T = y₁ := by rfl
/-- Classical complete controllability implies classical null controllability. -/
theorem IsClassicalCompleteControllableOn.isClassicalNullControllableOn {α ρ T : ℝ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (h : IsClassicalCompleteControllableOn α ρ A B T) :
    IsClassicalNullControllableOn α ρ A B T := fun y₀ ↦ h y₀ 0
variable [DecidableEq n]
/-- Null controllability on $[0, T]$ (`\ref{def:cont:orig}`) in the mild $L^2$ Duhamel sense. -/
def IsNullControllableOn (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ) : Prop :=
  ∀ y₀ : n → ℝ, ∃ u : ℝ → m → ℝ, MeasureTheory.MemLp u 2 (volume.restrict (Icc 0 T)) ∧
    IntegrableOn (fun τ ↦ (temperedDuhamelKernel α ρ A (T - τ) * B) *ᵥ u τ) (Ioo 0 T) ∧
    temperedVariationOfConstants α ρ A B y₀ u T = 0
/-- Definitional unfolding of `IsNullControllableOn`. -/
@[simp, grind =] theorem isNullControllableOn_iff (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (T : ℝ) : IsNullControllableOn α ρ A B T ↔ ∀ y₀ : n → ℝ, ∃ u : ℝ → m → ℝ,
      MeasureTheory.MemLp u 2 (volume.restrict (Icc 0 T)) ∧
      IntegrableOn (fun τ ↦ (temperedDuhamelKernel α ρ A (T - τ) * B) *ᵥ u τ) (Ioo 0 T) ∧
      temperedVariationOfConstants α ρ A B y₀ u T = 0 := by rfl
/-- Complete controllability on $[0, T]$ (`\ref{Defcon2}`) in the mild $L^2$ Duhamel sense. -/
def IsCompleteControllableOn (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ) : Prop :=
  ∀ y₀ y₁ : n → ℝ, ∃ u : ℝ → m → ℝ, MeasureTheory.MemLp u 2 (volume.restrict (Icc 0 T)) ∧
    IntegrableOn (fun τ ↦ (temperedDuhamelKernel α ρ A (T - τ) * B) *ᵥ u τ) (Ioo 0 T) ∧
    temperedVariationOfConstants α ρ A B y₀ u T = y₁
/-- Definitional unfolding of `IsCompleteControllableOn`. -/
@[simp, grind =] theorem isCompleteControllableOn_iff (α ρ : ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (T : ℝ) : IsCompleteControllableOn α ρ A B T ↔ ∀ y₀ y₁ : n → ℝ,
      ∃ u : ℝ → m → ℝ, MeasureTheory.MemLp u 2 (volume.restrict (Icc 0 T)) ∧
      IntegrableOn (fun τ ↦ (temperedDuhamelKernel α ρ A (T - τ) * B) *ᵥ u τ) (Ioo 0 T) ∧
      temperedVariationOfConstants α ρ A B y₀ u T = y₁ := by rfl
/-- Complete controllability implies null controllability. -/
theorem IsCompleteControllableOn.isNullControllableOn {α ρ T : ℝ} {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} (h : IsCompleteControllableOn α ρ A B T) :
    IsNullControllableOn α ρ A B T := fun y₀ ↦ h y₀ 0
private lemma mild_steer_of_classical {α ρ T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {y₀ y₁ : n → ℝ} (h : ∃ u, ContDiffOn ℝ 1 u (Icc 0 T) ∧
      ∃ y, IsTemperedLinearSolution α ρ A B y₀ u T y ∧ y T = y₁) :
    ∃ u : ℝ → m → ℝ, MeasureTheory.MemLp u 2 (volume.restrict (Icc 0 T)) ∧
      IntegrableOn (fun τ ↦ (temperedDuhamelKernel α ρ A (T - τ) * B) *ᵥ u τ) (Ioo 0 T) ∧
      temperedVariationOfConstants α ρ A B y₀ u T = y₁ := by
  obtain ⟨u, hu_c1, y, hy_sol, hyT⟩ := h
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_c1.continuousOn
  have hmeas := hu_c1.continuousOn.aestronglyMeasurable (μ := volume) measurableSet_Icc
  refine ⟨u, (MeasureTheory.memLp_two_iff_integrable_sq_norm hmeas).mpr ((integrableOn_const
    (C := M ^ 2) (hs := measure_Icc_lt_top.ne)).mono' (hmeas.norm.pow 2) ((ae_restrict_mem
    measurableSet_Icc).mono fun τ hτ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hM τ hτ) 2)),
    integrableOn_temperedDuhamelKernel_mulVec_of_continuousOn hα0 A B hT hu_c1.continuousOn, by
    rw [← eqOn_temperedVariationOfConstants_of_isTemperedLinearSolution hα0 hα1 hT A B y₀
      hu_c1.continuousOn hy_sol ⟨hT, le_rfl⟩, hyT]⟩
/-- Classical complete controllability implies $L^2$ complete controllability. -/
theorem IsClassicalCompleteControllableOn.isCompleteControllableOn {α ρ T : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hT : 0 ≤ T) {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (h : IsClassicalCompleteControllableOn α ρ A B T) : IsCompleteControllableOn α ρ A B T :=
  fun y₀ y₁ ↦ mild_steer_of_classical hα0 hα1 hT (h y₀ y₁)
/-- Classical null controllability implies $L^2$ null controllability. -/
theorem IsClassicalNullControllableOn.isNullControllableOn {α ρ T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 ≤ T) {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (h : IsClassicalNullControllableOn α ρ A B T) : IsNullControllableOn α ρ A B T :=
  fun y₀ ↦ mild_steer_of_classical hα0 hα1 hT (h y₀)
/-- Complete controllability equals surjectivity of `temperedDuhamelConvolution`. -/
theorem isCompleteControllableOn_iff_forall_temperedDuhamelConvolution (α ρ : ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (T : ℝ) : IsCompleteControllableOn α ρ A B T ↔ ∀ w : n → ℝ,
      ∃ u : ℝ → m → ℝ, MeasureTheory.MemLp u 2 (volume.restrict (Icc 0 T)) ∧
      IntegrableOn (fun τ ↦ (temperedDuhamelKernel α ρ A (T - τ) * B) *ᵥ u τ) (Ioo 0 T) ∧
      temperedDuhamelConvolution α ρ A B u T = w := by
  refine ⟨fun h w ↦ let ⟨u, h1, h2, hv⟩ := h 0 w; ⟨u, h1, h2, by simpa using hv⟩, fun h y₀ y₁ ↦ ?_⟩
  obtain ⟨u, h1, h2, hc⟩ := h (y₁ - Real.exp (-ρ * T) •
    (NormedAlgebra.mittagLefflerOne α (T ^ α • A) *ᵥ y₀))
  exact ⟨u, h1, h2, by rw [temperedVariationOfConstants_def, hc, add_sub_cancel]⟩
/-- Under `IsUnit (NormedAlgebra.mittagLefflerOne α (T ^ α • A))`, null and complete
controllability coincide. -/
theorem isNullControllableOn_iff_isCompleteControllableOn {α ρ T : ℝ} {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} (hE : IsUnit (NormedAlgebra.mittagLefflerOne α (T ^ α • A))) :
    IsNullControllableOn α ρ A B T ↔ IsCompleteControllableOn α ρ A B T := by
  refine ⟨fun h y₀ y₁ ↦ ?_, fun h ↦ h.isNullControllableOn⟩
  let E := NormedAlgebra.mittagLefflerOne α (T ^ α • A)
  obtain ⟨u, hu1, hu2, hvoc⟩ := h (y₀ - Real.exp (ρ * T) • (E⁻¹ *ᵥ y₁))
  rw [temperedVariationOfConstants_def, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv E ((Matrix.isUnit_iff_isUnit_det _).mp hE), Matrix.one_mulVec, smul_sub,
    smul_smul, ← Real.exp_add, show -ρ * T + ρ * T = 0 by ring, Real.exp_zero, one_smul] at hvoc
  exact ⟨u, hu1, hu2, by rw [temperedVariationOfConstants_def]; linear_combination hvoc⟩
/-- Under `IsUnit (NormedAlgebra.mittagLefflerOne α (T ^ α • A))`, null controllability equals
surjectivity of `temperedDuhamelConvolution`. -/
theorem isNullControllableOn_iff_forall_temperedDuhamelConvolution {α ρ T : ℝ} {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} (hE : IsUnit (NormedAlgebra.mittagLefflerOne α (T ^ α • A))) :
    IsNullControllableOn α ρ A B T ↔ ∀ w : n → ℝ, ∃ u : ℝ → m → ℝ,
      MeasureTheory.MemLp u 2 (volume.restrict (Icc 0 T)) ∧
      IntegrableOn (fun τ ↦ (temperedDuhamelKernel α ρ A (T - τ) * B) *ᵥ u τ) (Ioo 0 T) ∧
      temperedDuhamelConvolution α ρ A B u T = w :=
  (isNullControllableOn_iff_isCompleteControllableOn hE).trans
    (isCompleteControllableOn_iff_forall_temperedDuhamelConvolution α ρ A B T)
/-- For $\alpha > 1/2$ and $T \ge 0$, complete controllability equals surjectivity of
`controllabilityMapLp` (`\ref{Defcon2}`). -/
theorem surjective_controllabilityMapLp_iff_isCompleteControllableOn {α ρ T : ℝ} (hα : 1 / 2 < α)
    (hT : 0 ≤ T) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    Function.Surjective (controllabilityMapLp α ρ hα A B hT) ↔
      IsCompleteControllableOn α ρ A B T := by
  rw [isCompleteControllableOn_iff_forall_temperedDuhamelConvolution]
  exact ⟨fun hs w ↦ let ⟨U, hU⟩ := hs w; ⟨U, Lp.memLp U,
    integrableOn_temperedDuhamelKernel_mulVec_of_memℒp_two hα hT A B (Lp.memLp U), hU⟩,
    fun h w ↦ let ⟨u, hl, _, he⟩ := h w; ⟨hl.toLp u, by
      rw [controllabilityMapLp_apply, temperedDuhamelConvolution_congr_ae hl.coeFn_toLp, he]⟩⟩
end ControllabilityPredicates

section GramianAndSteering
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
/-- Tempered controllability Gramian (`\eqref{GramCon}`) on $[0, T]$. -/
noncomputable def temperedControllabilityGramian (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (T : ℝ) : Matrix n n ℝ := ∫ t in Ioo (0 : ℝ) T,
  (temperedDuhamelKernel α ρ A (T - t) * B) * (temperedDuhamelKernel α ρ A (T - t) * B)ᵀ
/-- Definitional unfolding of `temperedControllabilityGramian`. -/
theorem temperedControllabilityGramian_def (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (T : ℝ) : temperedControllabilityGramian α ρ A B T = ∫ t in Ioo (0 : ℝ) T,
      (temperedDuhamelKernel α ρ A (T - t) * B) *
        (temperedDuhamelKernel α ρ A (T - t) * B)ᵀ := by rfl
/-- Integrability of the Gramian integrand on $(0, T)$ when $\alpha > 1/2$ and $T \ge 0$. -/
theorem integrableOn_temperedControllabilityGramian_integrand {α ρ T : ℝ} (hα : 1 / 2 < α)
    (hT : 0 ≤ T) (A : Matrix n n ℝ) (B : Matrix n m ℝ) : IntegrableOn (fun t ↦
      (temperedDuhamelKernel α ρ A (T - t) * B) * (temperedDuhamelKernel α ρ A (T - t) * B)ᵀ)
      (Ioo 0 T) := by
  classical
  have hα0 : 0 < α := by linarith
  obtain ⟨C, _, hC⟩ := exists_norm_duhamel_mul_le (ρ := ρ) hα0 hT A B
  refine ((int_sq_sub_rpow_Ioo hα hT).const_mul (C ^ 2)).mono'
    (((continuous_id.matrix_mul continuous_id.matrix_transpose).comp_continuousOn
      (contOn_duhamel hα0 A B)).aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
  have hts : 0 < T - t := sub_pos.mpr ht.2
  have hN : ‖kerB α ρ A B (T - t) * (kerB α ρ A B (T - t))ᵀ‖ = ‖kerB α ρ A B (T - t)‖ ^ 2 := by
    rw [← Matrix.l2_opNorm_conjTranspose (kerB α ρ A B (T - t)), sq,
      ← Matrix.l2_opNorm_conjTranspose_mul_self]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  change ‖kerB α ρ A B (T - t) * (kerB α ρ A B (T - t))ᵀ‖ ≤ _; rw [hN]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hC (T - t) ⟨hts, by linarith [ht.1]⟩) 2).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast ((T - t) ^ (α - 1)) 2, ← Real.rpow_mul hts.le]; congr 2; ring
/-- Symmetry of `temperedControllabilityGramian α ρ A B T` ($\alpha > 1/2$, $T \ge 0$). -/
theorem isSymm_temperedControllabilityGramian {α ρ T : ℝ} (hα : 1 / 2 < α) (hT : 0 ≤ T)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) : (temperedControllabilityGramian α ρ A B T).IsSymm := by
  let f : ℝ → Matrix n n ℝ := fun t ↦ kerB α ρ A B (T - t) * (kerB α ρ A B (T - t))ᵀ
  have hc := (transposeCLM (n := n) (m := n)).integral_comp_comm
    (integrableOn_temperedControllabilityGramian_integrand (ρ := ρ) hα hT A B)
  change (∫ t in Ioo 0 T, (f t)ᵀ) = (∫ t in Ioo 0 T, f t)ᵀ at hc
  rw [Matrix.IsSymm, temperedControllabilityGramian_def, ← hc]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
    dsimp only [f]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Quadratic form identity for `temperedControllabilityGramian` ($\alpha > 1/2$, $T \ge 0$). -/
theorem dotProduct_temperedControllabilityGramian_mulVec {α ρ T : ℝ} (hα : 1 / 2 < α) (hT : 0 ≤ T)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (z : n → ℝ) :
    z ⬝ᵥ (temperedControllabilityGramian α ρ A B T *ᵥ z) = ∫ t in Ioo (0 : ℝ) T,
      ((temperedDuhamelKernel α ρ A (T - t) * B)ᵀ *ᵥ z) ⬝ᵥ
        ((temperedDuhamelKernel α ρ A (T - t) * B)ᵀ *ᵥ z) := by
  have hc := ((dotCLM z).comp (mvR z)).integral_comp_comm
    (integrableOn_temperedControllabilityGramian_integrand (ρ := ρ) hα hT A B)
  change (∫ t in Ioo 0 T, z ⬝ᵥ (_ *ᵥ z)) = z ⬝ᵥ ((∫ t in Ioo 0 T, _) *ᵥ z) at hc
  rw [temperedControllabilityGramian_def, ← hc]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
/-- Positive semidefiniteness of `temperedControllabilityGramian` ($\alpha > 1/2$, $T \ge 0$). -/
theorem posSemidef_temperedControllabilityGramian {α ρ T : ℝ} (hα : 1 / 2 < α) (hT : 0 ≤ T)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    (temperedControllabilityGramian α ρ A B T).PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_temperedControllabilityGramian hα hT A B, fun z ↦ by
    rw [star_trivial, dotProduct_temperedControllabilityGramian_mulVec hα hT]
    exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _⟩
private noncomputable def steeringVec (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ)
    (y₀ y₁ : n → ℝ) : n → ℝ := (temperedControllabilityGramian α ρ A B T)⁻¹ *ᵥ
  (y₁ - Real.exp (-ρ * T) • (NormedAlgebra.mittagLefflerOne α (T ^ α • A) *ᵥ y₀))
/-- Gramian open-loop steering control (`\eqref{controlform}`) driving $y_0$ to $0$. -/
noncomputable def gramianSteeringControl (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ)
    (y₀ : n → ℝ) (t : ℝ) : m → ℝ := -(Real.exp (-ρ * T) •
  ((temperedDuhamelKernel α ρ A (T - t) * B)ᵀ *ᵥ ((temperedControllabilityGramian α ρ A B T)⁻¹ *ᵥ
    (NormedAlgebra.mittagLefflerOne α (T ^ α • A) *ᵥ y₀))))
/-- Definitional unfolding of `gramianSteeringControl`. -/
theorem gramianSteeringControl_def (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ)
    (y₀ : n → ℝ) (t : ℝ) : gramianSteeringControl α ρ A B T y₀ t = -(Real.exp (-ρ * T) •
      ((temperedDuhamelKernel α ρ A (T - t) * B)ᵀ *ᵥ ((temperedControllabilityGramian α ρ A B T)⁻¹
        *ᵥ (NormedAlgebra.mittagLefflerOne α (T ^ α • A) *ᵥ y₀)))) := by rfl
/-- Open-loop Gramian steering control driving $y_0$ to $y_1$ at time $T$. -/
noncomputable def targetSteeringControl (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ)
    (y₀ y₁ : n → ℝ) (t : ℝ) : m → ℝ :=
  (temperedDuhamelKernel α ρ A (T - t) * B)ᵀ *ᵥ ((temperedControllabilityGramian α ρ A B T)⁻¹ *ᵥ
    (y₁ - Real.exp (-ρ * T) • (NormedAlgebra.mittagLefflerOne α (T ^ α • A) *ᵥ y₀)))
/-- Definitional unfolding of `targetSteeringControl`. -/
theorem targetSteeringControl_def (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ)
    (y₀ y₁ : n → ℝ) (t : ℝ) : targetSteeringControl α ρ A B T y₀ y₁ t =
      (temperedDuhamelKernel α ρ A (T - t) * B)ᵀ *ᵥ ((temperedControllabilityGramian α ρ A B T)⁻¹
        *ᵥ (y₁ - Real.exp (-ρ * T) • (NormedAlgebra.mittagLefflerOne α (T ^ α • A) *ᵥ y₀))) := by
  rfl
/-- `gramianSteeringControl` is the $y_1 = 0$ specialization of `targetSteeringControl`. -/
theorem gramianSteeringControl_eq_targetSteeringControl (α ρ : ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (T : ℝ) (y₀ : n → ℝ) :
    gramianSteeringControl α ρ A B T y₀ = targetSteeringControl α ρ A B T y₀ 0 := by
  ext t j; simp only [gramianSteeringControl_def, targetSteeringControl_def, zero_sub,
    Matrix.mulVec_neg, Matrix.mulVec_smul]
/-- $L^2([0, T]; \mathbb{R}^m)$ membership of `targetSteeringControl`. -/
theorem memℒp_two_targetSteeringControl {α ρ T : ℝ} (hα : 1 / 2 < α) (hT : 0 ≤ T)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (y₀ y₁ : n → ℝ) :
    MeasureTheory.MemLp (targetSteeringControl α ρ A B T y₀ y₁) 2 (volume.restrict (Icc 0 T)) := by
  classical
  have hα0 : 0 < α := by linarith
  obtain ⟨C, hC_nn, hC⟩ := exists_norm_duhamel_mul_le (ρ := ρ) hα0 hT A B
  let v := steeringVec α ρ A B T y₀ y₁
  refine memLp_two_of_le_sub_rpow (C := (Fintype.card n : ℝ) * C * ‖v‖) hα hT
    (contOn_duhamel_T hα0 A B v) fun t ht ↦ ?_
  have hts : 0 < T - t := sub_pos.mpr ht.2; rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
  calc |((kerB α ρ A B (T - t))ᵀ *ᵥ v) j|
      ≤ ∑ i : n, ‖kerB α ρ A B (T - t) i j‖ * ‖v i‖ := by
        simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Real.norm_eq_abs, abs_mul]
          using Finset.abs_sum_le_sum_abs (fun i ↦ kerB α ρ A B (T - t) i j * v i) Finset.univ
    _ ≤ ∑ _i : n, (C * (T - t) ^ (α - 1)) * ‖v‖ := Finset.sum_le_sum fun i _ ↦ mul_le_mul
        ((Matrix.norm_apply_le_l2_opNorm _ i j).trans (hC (T - t) ⟨hts, by linarith [ht.1]⟩))
        (norm_le_pi_norm v i) (norm_nonneg _) (mul_nonneg hC_nn (Real.rpow_nonneg hts.le _))
    _ = (Fintype.card n : ℝ) * C * ‖v‖ * (T - t) ^ (α - 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
/-- Terminal state steering of `targetSteeringControl` to $y_1$ ($\alpha > 1/2$, $T \ge 0$). -/
theorem temperedVariationOfConstants_targetSteeringControl {α ρ T : ℝ} (hα : 1 / 2 < α)
    (hT : 0 ≤ T) {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hW : IsUnit (temperedControllabilityGramian α ρ A B T)) (y₀ y₁ : n → ℝ) :
    temperedVariationOfConstants α ρ A B y₀ (targetSteeringControl α ρ A B T y₀ y₁) T = y₁ := by
  let v := steeringVec α ρ A B T y₀ y₁
  have hc := (mvR v).integral_comp_comm
    (integrableOn_temperedControllabilityGramian_integrand (ρ := ρ) hα hT A B)
  change (∫ t in Ioo 0 T, _ *ᵥ v) = (∫ t in Ioo 0 T, _) *ᵥ v at hc
  have hI : (∫ t in Ioo 0 T, kerB α ρ A B (T - t) *ᵥ targetSteeringControl α ρ A B T y₀ y₁ t) =
      ∫ t in Ioo 0 T, (kerB α ρ A B (T - t) * (kerB α ρ A B (T - t))ᵀ) *ᵥ v :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ Matrix.mulVec_mulVec v
      (kerB α ρ A B (T - t)) (kerB α ρ A B (T - t))ᵀ
  rw [temperedVariationOfConstants_def, temperedDuhamelConvolution_def, hI, hc,
    ← temperedControllabilityGramian_def]
  dsimp only [v, steeringVec]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hW), Matrix.one_mulVec, add_sub_cancel]
/-- $L^2([0, T]; \mathbb{R}^m)$ membership of `gramianSteeringControl`. -/
theorem memℒp_two_gramianSteeringControl {α ρ T : ℝ} (hα : 1 / 2 < α) (hT : 0 ≤ T)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (y₀ : n → ℝ) :
    MeasureTheory.MemLp (gramianSteeringControl α ρ A B T y₀) 2 (volume.restrict (Icc 0 T)) :=
  gramianSteeringControl_eq_targetSteeringControl α ρ A B T y₀ ▸
    memℒp_two_targetSteeringControl hα hT A B y₀ 0
/-- Terminal state steering of `gramianSteeringControl` to $0$ (`\eqref{controlform}`). -/
theorem temperedVariationOfConstants_gramianSteeringControl {α ρ T : ℝ} (hα : 1 / 2 < α)
    (hT : 0 ≤ T) {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hW : IsUnit (temperedControllabilityGramian α ρ A B T)) (y₀ : n → ℝ) :
    temperedVariationOfConstants α ρ A B y₀ (gramianSteeringControl α ρ A B T y₀) T = 0 :=
  gramianSteeringControl_eq_targetSteeringControl α ρ A B T y₀ ▸
    temperedVariationOfConstants_targetSteeringControl hα hT hW y₀ 0
end GramianAndSteering

section MainTheorems
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
private lemma isCompleteControllableOn_imp_isControllable {α ρ T : ℝ} (hα : 0 < α)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (h : IsCompleteControllableOn α ρ A B T) :
    Matrix.IsControllable A B := by
  by_contra hnc; rw [Matrix.isControllable_iff_isObservable_transpose,
    Matrix.isObservable_iff_forall_eq_zero] at hnc
  push Not at hnc; obtain ⟨z, hz_pow, hz_ne⟩ := hnc; obtain ⟨u, _, hu_int, hu_eq⟩ := h 0 z
  have hc := (dotCLM z).integral_comp_comm hu_int
  change (∫ τ in Ioo 0 T, z ⬝ᵥ _) = z ⬝ᵥ ∫ τ in Ioo 0 T, _ at hc
  have h0 : z ⬝ᵥ temperedDuhamelConvolution α ρ A B u T = 0 := by
    rw [temperedDuhamelConvolution_def, ← hc]
    refine integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ioo).mono fun τ _ ↦ ?_)
    simp only [Pi.zero_apply]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      duhamel_perp_of_forall_mulVec_pow_eq_zero hα ρ A B hz_pow (T - τ), zero_dotProduct]
  rw [temperedVariationOfConstants_zero_init] at hu_eq
  exact hz_ne (dotProduct_self_eq_zero.mp (hu_eq ▸ h0))
private lemma smooth_duhamel_surjective_of_isControllable {α ρ T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hctrl : Matrix.IsControllable A B) :
    ∀ w : n → ℝ, ∃ u : ℝ → m → ℝ, ContDiff ℝ 1 u ∧ temperedDuhamelConvolution α ρ A B u T = w := by
  classical
  let hI := fun {u : ℝ → m → ℝ} (hc : Continuous u) ↦
    integrableOn_temperedDuhamelKernel_mulVec_of_continuousOn (ρ := ρ) hα A B hT.le hc.continuousOn
  let S : Submodule ℝ (n → ℝ) :=
    { carrier := {w | ∃ u : ℝ → m → ℝ, ContDiff ℝ 1 u ∧ temperedDuhamelConvolution α ρ A B u T = w}
      zero_mem' := ⟨0, contDiff_const, temperedDuhamelConvolution_zero α ρ A B T⟩
      add_mem' := fun ⟨u₁, hu₁, hw₁⟩ ⟨u₂, hu₂, hw₂⟩ ↦ ⟨u₁ + u₂, hu₁.add hu₂, by
        rw [← hw₁, ← hw₂, temperedDuhamelConvolution_add (hI hu₁.continuous) (hI hu₂.continuous)]⟩
      smul_mem' := fun c _ ⟨u, hu, hw⟩ ↦
        ⟨c • u, hu.const_smul c, by rw [← hw, temperedDuhamelConvolution_smul]⟩ }
  suffices hS : S = ⊤ from fun w ↦ (hS ▸ Submodule.mem_top : w ∈ S)
  by_contra hne
  obtain ⟨f, hf_ne, hf_ker⟩ := Submodule.exists_le_ker_of_lt_top S (lt_top_iff_ne_top.mpr hne)
  let z : n → ℝ := fun i ↦ f (Pi.single i 1)
  have hf_dot : ∀ w : n → ℝ, f w = z ⬝ᵥ w := fun w ↦ by
    conv_lhs => rw [show w = ∑ i : n, w i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul, z, dotProduct, mul_comm]
  have hperp : ∀ τ ∈ Ioo 0 T, (kerB α ρ A B (T - τ))ᵀ *ᵥ z = 0 := by
    intro τ₀ hτ₀; ext j; by_contra hcomp
    let v : m → ℝ := Pi.single j (if 0 < ((kerB α ρ A B (T - τ₀))ᵀ *ᵥ z) j then 1 else -1)
    let g : ℝ → ℝ := fun τ ↦ ((kerB α ρ A B (T - τ))ᵀ *ᵥ z) ⬝ᵥ v
    have hg_pos : 0 < g τ₀ := by
      dsimp only [g, v]; simp only [dotProduct_single, mul_ite, mul_one, mul_neg_one]
      split_ifs with hgt <;> [exact hgt; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hgt) hcomp)]
    have hg_c : ContinuousOn g (Ioo 0 T) :=
      (continuous_id.dotProduct continuous_const).comp_continuousOn (contOn_duhamel_T hα A B z)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff_ball.mp (Eventually.and (Ioo_mem_nhds
      hτ₀.1 hτ₀.2) ((hg_c.continuousAt (Ioo_mem_nhds hτ₀.1 hτ₀.2)).eventually (Ioi_mem_nhds
      hg_pos)))
    let φ : ContDiffBump τ₀ := ⟨r / 2, r, by linarith, by linarith⟩
    let u : ℝ → m → ℝ := fun τ ↦ φ τ • v
    have huint := hI (φ.continuous.smul continuous_const) (u := u)
    have hc := (dotCLM z).integral_comp_comm huint
    change (∫ τ in Ioo 0 T, z ⬝ᵥ _) = z ⬝ᵥ ∫ τ in Ioo 0 T, _ at hc
    have hpt : ∀ τ, z ⬝ᵥ (kerB α ρ A B (T - τ) *ᵥ u τ) = φ τ * g τ := fun τ ↦ by
      dsimp only [u, g]; rw [Matrix.mulVec_smul, dotProduct_smul, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, smul_eq_mul]
    have hdot0 : z ⬝ᵥ temperedDuhamelConvolution α ρ A B u T = 0 := by
      rw [← hf_dot]
      exact LinearMap.mem_ker.mp (hf_ker ⟨u, (φ.contDiff (n := (1 : ℕ∞))).smul contDiff_const, rfl⟩)
    have hzero := eqOn_zero_of_continuousOn_Ioo_of_nonneg_integral
      (φ.continuous.continuousOn.mul hg_c) (fun τ _ ↦ by
        by_cases hb : τ ∈ Metric.ball τ₀ r
        · exact mul_nonneg φ.nonneg (hr_sub τ (Metric.mem_ball.mp hb)).2.le
        · rw [Pi.mul_apply, φ.zero_of_le_dist (by simpa [φ, Metric.mem_ball, not_lt] using hb),
            zero_mul]) (IntegrableOn.congr_fun ((dotCLM z).integrable_comp huint)
        (fun τ _ ↦ hpt τ) measurableSet_Ioo) (by
        simp only [Pi.mul_apply]; rw [setIntegral_congr_fun measurableSet_Ioo
          fun τ _ ↦ (hpt τ).symm, hc, ← temperedDuhamelConvolution_def, hdot0]) hτ₀
    simp only [Pi.mul_apply, Pi.zero_apply, φ.one_of_mem_closedBall (Metric.mem_closedBall_self
      (by dsimp [φ]; linarith)), one_mul] at hzero; linarith
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
    at hctrl; exact hf_ne (LinearMap.ext fun w ↦ by
    simp [hf_dot w, hctrl z (forall_mulVec_pow_eq_zero_of_duhamel_perp hα hT ρ A B hperp)])
private lemma isClassicalCompleteControllableOn_of_isControllable {α ρ T : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hT : 0 < T) {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : Matrix.IsControllable A B) : IsClassicalCompleteControllableOn α ρ A B T := by
  intro y₀ y₁; obtain ⟨u, hu_c1, hu_conv⟩ := smooth_duhamel_surjective_of_isControllable hα0 hT
    hctrl (y₁ - Real.exp (-ρ * T) • (NormedAlgebra.mittagLefflerOne α (T ^ α • A) *ᵥ y₀))
  exact ⟨u, hu_c1.contDiffOn, temperedVariationOfConstants α ρ A B y₀ u,
    isTemperedLinearSolution_temperedVariationOfConstants hα0 hα1 hT.le A B y₀ hu_c1.contDiffOn,
    by rw [temperedVariationOfConstants_def, hu_conv, add_sub_cancel]⟩
/-- **Kalman rank criterion (`\ref{thm:K:c}`) for $L^2$ complete controllability**. -/
theorem isCompleteControllableOn_iff_isControllable {α ρ T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsCompleteControllableOn α ρ A B T ↔ Matrix.IsControllable A B :=
  ⟨isCompleteControllableOn_imp_isControllable hα0, fun h ↦
    (isClassicalCompleteControllableOn_of_isControllable hα0 hα1 hT h).isCompleteControllableOn
      hα0 hα1 hT.le⟩
/-- **Kalman rank criterion (`\ref{thm:K:c}`) for classical $C^1$ complete controllability**. -/
theorem isClassicalCompleteControllableOn_iff_isControllable {α ρ T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsClassicalCompleteControllableOn α ρ A B T ↔ Matrix.IsControllable A B :=
  ⟨fun h ↦ isCompleteControllableOn_imp_isControllable hα0 (h.isCompleteControllableOn hα0 hα1
    hT.le), isClassicalCompleteControllableOn_of_isControllable hα0 hα1 hT⟩
/-- Explicit rank form of the **Kalman rank criterion (`\ref{thm:K:c}`)**. -/
theorem isCompleteControllableOn_iff_controllabilityRank_eq_card {α ρ T : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hT : 0 < T) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsCompleteControllableOn α ρ A B T ↔ Matrix.controllabilityRank A B = Fintype.card n :=
  (isCompleteControllableOn_iff_isControllable hα0 hα1 hT A B).trans
    (Matrix.controllabilityRank_eq_card_iff_isControllable A B).symm
private lemma posDef_of_psd_gramian_imp {α ρ T : ℝ} (hα : 1 / 2 < α) (hT : 0 ≤ T)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (h : ∀ z : n → ℝ, z ⬝ᵥ (temperedControllabilityGramian α ρ A B T *ᵥ z) = 0 → z = 0) :
    (temperedControllabilityGramian α ρ A B T).PosDef := by
  have hpsd := posSemidef_temperedControllabilityGramian (ρ := ρ) hα hT A B
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hpsd.isHermitian, fun z hz ↦ ?_⟩
  rw [star_trivial]; refine lt_of_le_of_ne ?_ fun hzero ↦ hz (h z hzero.symm)
  simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg z
/-- **Repaired Gramian–Kalman equivalence (`\ref{theo2}` + `\ref{thm:K:c}`)**. -/
theorem posDef_temperedControllabilityGramian_iff_isControllable {α ρ T : ℝ} (hα0 : 1 / 2 < α)
    (hα1 : α < 1) (hT : 0 < T) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    (temperedControllabilityGramian α ρ A B T).PosDef ↔ Matrix.IsControllable A B := by
  have hαpos : 0 < α := by linarith
  refine ⟨fun hpd ↦ (isCompleteControllableOn_iff_isControllable hαpos hα1 hT A B).mp fun y₀ y₁ ↦
    ⟨targetSteeringControl α ρ A B T y₀ y₁, memℒp_two_targetSteeringControl hα0 hT.le A B y₀ y₁,
      integrableOn_temperedDuhamelKernel_mulVec_of_memℒp_two hα0 hT.le A B
        (memℒp_two_targetSteeringControl hα0 hT.le A B y₀ y₁),
      temperedVariationOfConstants_targetSteeringControl hα0 hT.le hpd.isUnit y₀ y₁⟩,
    fun hctrl ↦ posDef_of_psd_gramian_imp hα0 hT.le A B fun z hzero ↦ ?_⟩
  have hg_i : IntegrableOn (fun t ↦ ((kerB α ρ A B (T - t))ᵀ *ᵥ z) ⬝ᵥ
      ((kerB α ρ A B (T - t))ᵀ *ᵥ z)) (Ioo 0 T) := IntegrableOn.congr_fun
    (((dotCLM z).comp (mvR z)).integrable_comp
      (integrableOn_temperedControllabilityGramian_integrand (ρ := ρ) hα0 hT.le A B))
    (fun t _ ↦ by change z ⬝ᵥ (_ *ᵥ z) = _; rw [← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]) measurableSet_Ioo
  have hperp : ∀ t ∈ Ioo 0 T, (kerB α ρ A B (T - t))ᵀ *ᵥ z = 0 := fun t ht ↦
    dotProduct_self_eq_zero.mp (eqOn_zero_of_continuousOn_Ioo_of_nonneg_integral
      ((continuous_id.dotProduct continuous_id).comp_continuousOn (contOn_duhamel_T hαpos A B z))
      (fun t _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) hg_i (by
        simp only [Function.comp_apply, id_eq]
        rw [← dotProduct_temperedControllabilityGramian_mulVec hα0 hT.le A B z, hzero]) ht)
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
    at hctrl; exact hctrl z (forall_mulVec_pow_eq_zero_of_duhamel_perp hαpos hT ρ A B hperp)
/-- Invertibility of `temperedControllabilityGramian` equals positive definiteness. -/
theorem isUnit_temperedControllabilityGramian_iff_posDef {α ρ T : ℝ} (hα : 1 / 2 < α) (hT : 0 ≤ T)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) : IsUnit (temperedControllabilityGramian α ρ A B T) ↔
      (temperedControllabilityGramian α ρ A B T).PosDef := by
  refine ⟨fun hW ↦ posDef_of_psd_gramian_imp hα hT A B fun z hzero ↦ ?_, Matrix.PosDef.isUnit⟩
  have hpsd := posSemidef_temperedControllabilityGramian (ρ := ρ) hα hT A B
  let W := temperedControllabilityGramian α ρ A B T
  have h0 : W *ᵥ z = 0 := by
    ext i
    have hlin : ∀ y : n → ℝ, ∀ s : ℝ, 0 ≤ 2 * s * (y ⬝ᵥ (W *ᵥ z)) + s ^ 2 * (y ⬝ᵥ (W *ᵥ y)) :=
      fun y s ↦ by
      have hq : 0 ≤ (z + s • y) ⬝ᵥ (W *ᵥ (z + s • y)) := by
        simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (z + s • y)
      have hsym : z ⬝ᵥ (W *ᵥ y) = y ⬝ᵥ (W *ᵥ z) := by rw [dotProduct_comm, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, isSymm_temperedControllabilityGramian hα hT A B]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym] at hq; linarith
    have hy0 : ∀ y : n → ℝ, y ⬝ᵥ (W *ᵥ z) = 0 := fun y ↦ by
      by_contra hne; set a := y ⬝ᵥ (W *ᵥ y); set b := y ⬝ᵥ (W *ᵥ z)
      rcases eq_or_lt_of_le (by simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg y :
        0 ≤ a) with ha0 | ha_pos
      · have h1 := hlin y (-b); dsimp only [a, b] at ha0 h1; rw [← ha0] at h1
        nlinarith [sq_pos_of_ne_zero hne]
      · have h1 := hlin y (-b / a); dsimp only [a, b] at ha_pos h1
        linarith [show 2 * (-b / a) * b + (-b / a) ^ 2 * a = -(b ^ 2 / a) by field_simp; ring,
          div_pos (sq_pos_of_ne_zero hne) ha_pos]
    simpa only [single_dotProduct, one_mul, Pi.zero_apply] using hy0 (Pi.single i 1)
  have h1 := congrArg (W⁻¹ *ᵥ ·) h0; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hW), Matrix.one_mulVec, Matrix.mulVec_zero] at h1; exact h1
/-- **Repaired Gramian theorem (`\ref{theo2}`)** for complete controllability. -/
theorem isCompleteControllableOn_iff_posDef_temperedControllabilityGramian {α ρ T : ℝ}
    (hα0 : 1 / 2 < α) (hα1 : α < 1) (hT : 0 < T) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsCompleteControllableOn α ρ A B T ↔ (temperedControllabilityGramian α ρ A B T).PosDef :=
  (isCompleteControllableOn_iff_isControllable (by linarith) hα1 hT A B).trans
    (posDef_temperedControllabilityGramian_iff_isControllable hα0 hα1 hT A B).symm
/-- **Repaired Gramian theorem (`\ref{theo2}`)** for `controllabilityMapLp`. -/
theorem surjective_controllabilityMapLp_iff_posDef_temperedControllabilityGramian {α ρ T : ℝ}
    (hα0 : 1 / 2 < α) (hα1 : α < 1) (hT : 0 < T) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    Function.Surjective (controllabilityMapLp α ρ hα0 A B hT.le) ↔
      (temperedControllabilityGramian α ρ A B T).PosDef :=
  (surjective_controllabilityMapLp_iff_isCompleteControllableOn hα0 hT.le A B).trans
    (isCompleteControllableOn_iff_posDef_temperedControllabilityGramian hα0 hα1 hT A B)
/-- **Repaired Gramian theorem (`\ref{theo2}`)** for null controllability under
`IsUnit (NormedAlgebra.mittagLefflerOne α (T ^ α • A))`. -/
theorem isNullControllableOn_iff_posDef_temperedControllabilityGramian {α ρ T : ℝ}
    (hα0 : 1 / 2 < α) (hα1 : α < 1) (hT : 0 < T) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (hE : IsUnit (NormedAlgebra.mittagLefflerOne α (T ^ α • A))) :
    IsNullControllableOn α ρ A B T ↔ (temperedControllabilityGramian α ρ A B T).PosDef :=
  (isNullControllableOn_iff_isCompleteControllableOn hE).trans
    (isCompleteControllableOn_iff_posDef_temperedControllabilityGramian hα0 hα1 hT A B)
end MainTheorems
end Papers.arxiv_2412_05349
