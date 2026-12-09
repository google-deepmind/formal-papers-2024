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
public import Papers.arxiv_2412_05349.Controllability
public import Papers.arxiv_2412_05349.Observability

import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Counterexamples for Section 3 Gramian and Hypothesis Boundaries

Formalizes sharp counterexamples justifying the repaired hypotheses in Section 3 of Ilyasse Lamrani,
Hanaa Zitane, and Delfim F. M. Torres, *Controllability and observability of tempered fractional
differential systems* (`arXiv:2412.05349`):

1. **Failure of $W_c$ integrability at $\alpha = 1/2$ (`not_integrableOn_gramian_half`)**: For the
   controllable 1D system $A = 0, B = 1$ at $\alpha = 1/2, \rho = 1, T = 1$, classical and $L^2$
   complete controllability hold, whereas the Gramian integrand $(1 - t)^{-1} e^{-2(1-t)} / \pi$
   fails to be integrable on $(0, 1)$, showing $\alpha > 1/2$ is sharp for `\ref{Defcon2}` and
   `\eqref{GramCon}`.
2. **Null vs. complete controllability separation (`exists_nullControllable_not_complete`)**: For
   every $\alpha \in (1/2, 1)$ and $\rho \in \mathbb{R}$, choosing $A \in M_2(\mathbb{R})$ with
   $E_\alpha(A) = 0$ and $B = 0$ yields a system that is classically and mildly null controllable on
   $[0, 1]$ (via $u = 0$) yet has $W_c[0, 1] = 0$, $\neg\,\mathrm{IsCompleteControllableOn}$,
   $\neg\,\mathrm{IsUnit}(E_\alpha(A))$, and (for $\rho > 0$) still satisfies the resolvent
   determinant condition of `\ref{nos}`.
3. **Necessity of $\rho > 0$ in `\ref{nos}` (`det_resolvent_zero_at_rho_zero`)**: At $\rho = 0$,
   $A = 0$, $s = 0$, the condition $s \ge \|A\|_2^{1/\alpha}$ holds while
   $\det((s + \rho)^\alpha I - A) = 0$.
4. **Boundary failure at $t_f = 0$ (`not_isObservableOn_nilpotentTwo_zero`)**: The 2D nilpotent
   system $A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$, $C = \begin{pmatrix} 1 & 0
   \end{pmatrix}$ satisfies Kalman observability rank $2$ while $W_o[0, 0] = 0$ and observability
   on $[0, 0]$ fails, showing $t_f > 0$ is necessary in `\ref{Obs1}` and `\ref{theo4}`.
5. **Closed vs. half-open ODE domain at $t = 0$ (`not_caputoTemperedDeriv_ode_at_zero`)**: For
   $A = 1, B = 0, y_0 = 1, u = 0$, every function satisfying $y(0) = y_0$ fails the Caputo ODE
   at $t = 0$ (since ${}^T D_0^{\alpha, \rho} y(0) = 0 \neq 1$), whereas
   `temperedVariationOfConstants` solves `IsTemperedLinearSolution` on $(0, 1]$, justifying the
   $(0, T]$ repair of `\ref{tfs1}` and `\eqref{system1}`.
6. **Necessity of $s + \rho > 0$ in `\ref{transf:laplace:tempered}`
   (`not_temperedIntegral_laplace_of_le_neg_rho`)**: At $\alpha = 1, \rho = 1, s = -2$,
   $v = \mathbf{1}_{[0, 1]}$ is Laplace integrable at $s = -2$ while
   $e^{2 t} ({}^T I_0^{1, 1} v)(t)$ fails to be integrable on $(0, \infty)$ and its partial
   integrals $\int_0^R e^{2t} ({}^T I_0^{1, 1} v)(t)\,\mathrm{d}t \to +\infty$ as $R \to \infty$.
7. **Necessity of right-continuity at $0^+$ in `\ref{transf:laplace:tempered}`
   (`not_caputoTemperedDeriv_laplace_of_jump_zero`)**: At $\alpha = 1/2, \rho = 1, s = 1$,
   $v = \mathbf{1}_{\{0\}}$ is differentiable and exponentially integrable on $(0, \infty)$, yet
   the Caputo Laplace formula fails because $v(0^+) \neq v(0)$.
-/

public section

namespace Papers.arxiv_2412_05349

open MeasureTheory Set
open scoped Matrix

section GramianCounterexamples

/-- The $1 \times 1$ pair `(A = 0, B = 1)` is Kalman controllable. -/
theorem isControllable_finOne_zero_one :
    Matrix.IsControllable (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  simpa using hx 0

/-- At `α = 1/2`, the $1 \times 1$ system `A = 0, B = 1` on `[0, 1]` is classically completely
controllable. -/
theorem isClassicalCompleteControllableOn_half_zero_one :
    IsClassicalCompleteControllableOn (1 / 2) 1 (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 :=
  (isClassicalCompleteControllableOn_iff_isControllable (by norm_num) (by norm_num) zero_lt_one
    (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)).mpr
    isControllable_finOne_zero_one

/-- At `α = 1/2`, the $1 \times 1$ system `A = 0, B = 1` on `[0, 1]` is mildly $L^2$ completely
controllable. -/
theorem isCompleteControllableOn_half_zero_one :
    IsCompleteControllableOn (1 / 2) 1 (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 :=
  (isCompleteControllableOn_iff_isControllable (by norm_num) (by norm_num) zero_lt_one
    (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)).mpr
    isControllable_finOne_zero_one

section L2HalfCounterexample
open scoped Matrix.Norms.L2Operator

private noncomputable def entry00CLM : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- At `α = 1/2`, the controllability Gramian integrand for `A = 0, B = 1, ρ = 1, T = 1` is not
integrable on `(0, 1)`. -/
theorem not_integrableOn_gramian_half :
    ¬ IntegrableOn (fun t : ℝ ↦
      (temperedDuhamelKernel (1 / 2) 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 - t) *
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
        (temperedDuhamelKernel (1 / 2) 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 - t) *
          (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ) (Ioo 0 1) := by
  intro hint
  have hint00 : IntegrableOn (fun t : ℝ ↦
      ((temperedDuhamelKernel (1 / 2) 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 - t) *
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
        (temperedDuhamelKernel (1 / 2) 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 - t) *
          (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ) 0 0) (Ioo 0 1) :=
    entry00CLM.integrable_comp hint
  have hGpos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  let c : ℝ := Real.exp (-2) * (Real.Gamma (1 / 2))⁻¹ ^ 2
  have hcpos : 0 < c := by positivity
  have hinv_int : IntegrableOn (fun t : ℝ ↦ (1 - t)⁻¹) (Ioo 0 1) := by
    refine ((hint00.const_mul c⁻¹).mono'
      (((continuousOn_const.sub continuousOn_id).inv₀ fun _ (ht : _ ∈ Ioo 0 1) ↦
        (sub_pos.mpr ht.2).ne').aestronglyMeasurable measurableSet_Ioo) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hts : 0 < 1 - t := sub_pos.mpr ht.2
    have hker : temperedDuhamelKernel (1 / 2) 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 - t) =
        (Real.exp (-1 * (1 - t)) * (1 - t) ^ ((1 / 2 : ℝ) - 1) * (Real.Gamma (1 / 2))⁻¹) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [temperedDuhamelKernel_def, smul_zero, NormedAlgebra.mittagLeffler_zero, smul_smul]
    have hval : ((temperedDuhamelKernel (1 / 2) 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 - t) *
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
        (temperedDuhamelKernel (1 / 2) 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 - t) *
          (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ) 0 0 =
        Real.exp (-2 * (1 - t)) * (1 - t)⁻¹ * (Real.Gamma (1 / 2))⁻¹ ^ 2 := by
      rw [hker, Matrix.mul_one, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      have hrpow : (1 - t) ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) = (1 - t)⁻¹ := by
        rw [← Real.rpow_add hts, show ((1 / 2 : ℝ) - 1) + ((1 / 2 : ℝ) - 1) = -1 by norm_num,
          Real.rpow_neg_one]
      have hexp : Real.exp (-1 * (1 - t)) * Real.exp (-1 * (1 - t)) = Real.exp (-2 * (1 - t)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (Real.exp (-1 * (1 - t)) * (1 - t) ^ ((1 / 2 : ℝ) - 1) * (Real.Gamma (1 / 2))⁻¹) *
            (Real.exp (-1 * (1 - t)) * (1 - t) ^ ((1 / 2 : ℝ) - 1) * (Real.Gamma (1 / 2))⁻¹)
          = (Real.exp (-1 * (1 - t)) * Real.exp (-1 * (1 - t))) *
              ((1 - t) ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) *
              (Real.Gamma (1 / 2))⁻¹ ^ 2 := by ring
        _ = Real.exp (-2 * (1 - t)) * (1 - t)⁻¹ * (Real.Gamma (1 / 2))⁻¹ ^ 2 := by
          rw [hexp, hrpow]
    have hexp_ge : Real.exp (-2) ≤ Real.exp (-2 * (1 - t)) :=
      Real.exp_le_exp.mpr (by linarith [ht.1])
    have hlow : (1 - t)⁻¹ ≤ c⁻¹ * (Real.exp (-2 * (1 - t)) * (1 - t)⁻¹ *
        (Real.Gamma (1 / 2))⁻¹ ^ 2) := by
      rw [le_inv_mul_iff₀ hcpos]
      have hGsq : 0 ≤ (Real.Gamma (1 / 2))⁻¹ ^ 2 := sq_nonneg _
      have hinvnn : 0 ≤ (1 - t)⁻¹ := (inv_pos.mpr hts).le
      calc c * (1 - t)⁻¹ = (Real.exp (-2) * (1 - t)⁻¹) * (Real.Gamma (1 / 2))⁻¹ ^ 2 := by
            dsimp only [c]; ring
        _ ≤ (Real.exp (-2 * (1 - t)) * (1 - t)⁻¹) * (Real.Gamma (1 / 2))⁻¹ ^ 2 := by gcongr
        _ = Real.exp (-2 * (1 - t)) * (1 - t)⁻¹ * (Real.Gamma (1 / 2))⁻¹ ^ 2 := by ring
    rw [Real.norm_of_nonneg (inv_pos.mpr hts).le, hval]
    exact hlow
  have hiv : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 0 1 := by
    have h01 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
      hinv_int
    simpa [sub_zero, sub_self] using (h01.comp_sub_left (1 : ℝ)).symm
  rw [intervalIntegrable_inv_iff] at hiv
  rcases hiv with h01 | hnot
  · norm_num at h01
  · exact hnot left_mem_uIcc

end L2HalfCounterexample

/-- Separation counterexample for `\ref{theo2}` (`L515–518`, `L625`): for every
$\alpha \in (1/2, 1)$ and $\rho \in \mathbb{R}$, there exists a $2 \times 2$ matrix $A$ such that
with $B = 0$ and $T = 1$:
* $E_\alpha(1^\alpha A) = 0$ (hence not a unit);
* the system is both classically ($C^1$) and mildly ($L^2$) null controllable on $[0, 1]$ via
  $u = 0$;
* $W_c[0, 1] = 0$ is neither invertible nor positive definite;
* the system is neither Kalman controllable nor completely controllable on $[0, 1]$;
* whenever $\rho > 0$, the resolvent condition $\det((s + \rho)^\alpha I - A) \neq 0$ for all
  $s \ge \|A\|_2^{1/\alpha}$ still holds. -/
theorem exists_nullControllable_not_complete {α : ℝ} (hα0 : 1 / 2 < α) (hα1 : α < 1) (ρ : ℝ) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      let B : Matrix (Fin 2) (Fin 1) ℝ := 0
      NormedAlgebra.mittagLefflerOne α ((1 : ℝ) ^ α • A) = 0 ∧
      ¬ IsUnit (NormedAlgebra.mittagLefflerOne α ((1 : ℝ) ^ α • A)) ∧
      IsClassicalNullControllableOn α ρ A B 1 ∧
      IsNullControllableOn α ρ A B 1 ∧
      temperedControllabilityGramian α ρ A B 1 = 0 ∧
      ¬ IsUnit (temperedControllabilityGramian α ρ A B 1) ∧
      ¬ (temperedControllabilityGramian α ρ A B 1).PosDef ∧
      ¬ Matrix.IsControllable A B ∧
      ¬ IsCompleteControllableOn α ρ A B 1 ∧
      ¬ IsClassicalCompleteControllableOn α ρ A B 1 ∧
      (0 < ρ → open scoped Matrix.Norms.L2Operator in
        ∀ s : ℝ, ‖A‖ ^ (1 / α) ≤ s →
          ((s + ρ) ^ α • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).det ≠ 0) := by
  obtain ⟨A, hA⟩ := Matrix.exists_mittagLefflerOne_fin_two_eq_zero hα0 hα1
  have hαpos : 0 < α := by linarith
  have hE : NormedAlgebra.mittagLefflerOne α ((1 : ℝ) ^ α • A) = 0 := by
    simpa [Real.one_rpow, one_smul] using hA
  refine ⟨A, hE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hunit
    rw [hE] at hunit
    exact not_isUnit_zero hunit
  · rw [isClassicalNullControllableOn_iff]
    intro y₀
    refine ⟨0, contDiffOn_const, temperedVariationOfConstants α ρ A 0 y₀ 0,
      isTemperedLinearSolution_temperedVariationOfConstants hαpos hα1 (by norm_num) A 0 y₀
        contDiffOn_const, ?_⟩
    rw [temperedVariationOfConstants_zero_control, hE, Matrix.zero_mulVec, smul_zero]
  · rw [isNullControllableOn_iff]
    intro y₀
    refine ⟨0, MeasureTheory.MemLp.zero, by simp, ?_⟩
    rw [temperedVariationOfConstants_zero_control, hE, Matrix.zero_mulVec, smul_zero]
  · rw [temperedControllabilityGramian_def]
    simp
  · intro hunit
    have hW : temperedControllabilityGramian α ρ A (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 = 0 := by
      rw [temperedControllabilityGramian_def]; simp
    rw [hW] at hunit
    exact not_isUnit_zero hunit
  · intro hpd
    have hW : temperedControllabilityGramian α ρ A (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 = 0 := by
      rw [temperedControllabilityGramian_def]; simp
    rw [hW] at hpd
    have := hpd.det_pos
    simp at this
  · intro hctrl
    rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
      at hctrl
    have h0 := hctrl (fun _ ↦ (1 : ℝ)) fun k ↦ by simp
    exact one_ne_zero (congrFun h0 0)
  · rw [isCompleteControllableOn_iff_isControllable hαpos hα1 zero_lt_one]
    intro hctrl
    rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
      at hctrl
    have h0 := hctrl (fun _ ↦ (1 : ℝ)) fun k ↦ by simp
    exact one_ne_zero (congrFun h0 0)
  · rw [isClassicalCompleteControllableOn_iff_isControllable hαpos hα1 zero_lt_one]
    intro hctrl
    rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
      at hctrl
    have h0 := hctrl (fun _ ↦ (1 : ℝ)) fun k ↦ by simp
    exact one_ne_zero (congrFun h0 0)
  · intro hρ s hs
    exact det_rpow_add_smul_one_sub_ne_zero_of_le hαpos hρ A hs

/-- Necessity of $\rho > 0$ in `\ref{nos}`: when $\rho = 0$, $A = 0$, $s = 0$, and $\alpha > 0$,
we have $\|A\|_2^{1/\alpha} \le s$ yet $\det((s + \rho)^\alpha I - A) = 0$. -/
theorem det_resolvent_zero_at_rho_zero {α : ℝ} (hα : 0 < α) :
    open scoped Matrix.Norms.L2Operator in
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    ‖A‖ ^ (1 / α) ≤ (0 : ℝ) ∧
      (((0 : ℝ) + (0 : ℝ)) ^ α • (1 : Matrix (Fin 1) (Fin 1) ℝ) - A).det = 0 := by
  open scoped Matrix.Norms.L2Operator in
  refine ⟨?_, ?_⟩
  · simp [Real.zero_rpow (inv_ne_zero hα.ne')]
  · simp [Real.zero_rpow hα.ne']

/-- Nilpotent $2 \times 2$ state matrix `[[0, 1], [0, 0]]` for the $t_f = 0$ boundary
counterexample. -/
def nilpotentTwoA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Output matrix `[[1, 0]]` for the $t_f = 0$ boundary counterexample. -/
def coordZeroC : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- The $2 \times 2$ pair `(nilpotentTwoA, coordZeroC)` is Kalman observable with rank `2`. -/
theorem isObservable_nilpotentTwo_coordZero :
    Matrix.IsObservable nilpotentTwoA coordZeroC := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 : x 0 = 0 := by
    simpa [coordZeroC, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hx 0) 0
  have h1 : x 1 = 0 := by
    simpa [coordZeroC, nilpotentTwoA, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] using congrFun (hx 1) 0
  ext i
  fin_cases i <;> simp [h0, h1]

/-- The $2 \times 2$ pair `(nilpotentTwoA, coordZeroC)` has Kalman observability rank `2`. -/
theorem observabilityRank_nilpotentTwo_coordZero :
    Matrix.observabilityRank nilpotentTwoA coordZeroC = 2 := by
  simpa using (Matrix.observabilityRank_eq_card_iff_isObservable
    nilpotentTwoA coordZeroC).mpr isObservable_nilpotentTwo_coordZero

/-- Boundary counterexample for `\ref{Obs1}` and `\ref{theo4}` at `t_f = 0`:
`(nilpotentTwoA, coordZeroC)` has full Kalman observability rank `2`, yet its observability
Gramian at `t_f = 0` vanishes (not positive definite) and `IsObservableOn ... 0 u` fails. -/
theorem not_isObservableOn_nilpotentTwo_zero {α : ℝ} (hα : α ≠ 0) (ρ : ℝ)
    (B : Matrix (Fin 2) (Fin 1) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ) (u : ℝ → Fin 1 → ℝ) :
    temperedObservabilityGramian α ρ nilpotentTwoA coordZeroC 0 = 0 ∧
    ¬ (temperedObservabilityGramian α ρ nilpotentTwoA coordZeroC 0).PosDef ∧
    ¬ IsObservableOn α ρ nilpotentTwoA B coordZeroC D 0 u := by
  refine ⟨temperedObservabilityGramian_same α ρ nilpotentTwoA coordZeroC, ?_, ?_⟩
  · intro hpd
    rw [temperedObservabilityGramian_same] at hpd
    have := hpd.det_pos
    simp at this
  · rw [isObservableOn_zero_iff hα]
    intro hinj
    have h0 : coordZeroC *ᵥ (fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0) =
        coordZeroC *ᵥ 0 := by
      ext i
      simp [coordZeroC, Matrix.mulVec, dotProduct]
    have heq := congrFun (hinj h0) 1
    simp at heq

/-- Counterexample for `\ref{tfs1}` (`L288`) and `\eqref{system1}` (`L727`) on closed `[0, T]`:
for `A = 1`, `B = 0`, `y₀ = ![1]`, `u = 0`, any trajectory `y` with `y 0 = y₀` fails the Caputo
tempered ODE at `t = 0` (`caputoTemperedDeriv α ρ 0 y 0 = 0 ≠ 1`), whereas
`temperedVariationOfConstants α ρ A B y₀ u` solves `IsTemperedLinearSolution` on `(0, 1]`. -/
theorem not_caputoTemperedDeriv_ode_at_zero {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let y₀ : Fin 1 → ℝ := fun _ ↦ 1
    let u : ℝ → Fin 1 → ℝ := 0
    (∀ y : ℝ → Fin 1 → ℝ, y 0 = y₀ →
      caputoTemperedDeriv α ρ 0 y 0 ≠ A *ᵥ y 0 + B *ᵥ u 0) ∧
    IsTemperedLinearSolution α ρ A B y₀ u 1
      (temperedVariationOfConstants α ρ A B y₀ u) := by
  intro A B y₀ u
  refine ⟨fun y hy hode ↦ ?_, ?_⟩
  · rw [caputoTemperedDeriv_same, hy] at hode
    have h0 := congrFun hode 0
    simp [A, B, y₀, u] at h0
  · exact isTemperedLinearSolution_temperedVariationOfConstants hα0 hα1 zero_le_one A B y₀
      contDiffOn_const

/-- Counterexample for `\ref{transf:laplace:tempered}` (`L263–273`, part 1) without `0 < s + ρ`:
for `α = 1`, `ρ = 1`, `s = -2` (`s + ρ = -1 ≤ 0`), and `v = (Icc 0 1).indicator (fun _ ↦ 1)`,
`t ↦ e^{-s t} v(t)` is integrable on `(0, ∞)`, yet `t ↦ e^{-s t} ({}^T I_0^{1, 1} v)(t)` is not
integrable on `(0, ∞)` and its partial integrals diverge to `+∞` as `R → ∞`. -/
theorem not_temperedIntegral_laplace_of_le_neg_rho :
    let v : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(-2 : ℝ) * t) • v t) (Ioi 0) ∧
    ¬ IntegrableOn (fun t : ℝ ↦ Real.exp (-(-2 : ℝ) * t) • temperedIntegral 1 1 0 v t) (Ioi 0) ∧
    Filter.Tendsto (fun R : ℝ ↦
        ∫ t in (0 : ℝ)..R, Real.exp (-(-2 : ℝ) * t) • temperedIntegral 1 1 0 v t)
      Filter.atTop Filter.atTop := by
  intro v
  have hv_eq : ∀ t ∈ Ioi (0 : ℝ), Real.exp (-(-2 : ℝ) * t) • v t =
      (Ioc (0 : ℝ) 1).indicator (fun x : ℝ ↦ Real.exp (2 * x)) t := fun t (ht : 0 < t) ↦ by
    dsimp only [v]
    rw [smul_eq_mul, show (-(-2 : ℝ) * t) = 2 * t by ring]
    by_cases ht1 : t ≤ 1
    · simp [indicator_of_mem (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.le, ht1⟩),
        indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, ht1⟩)]
    · have hnot1 : ¬ (t ∈ Icc (0 : ℝ) 1) := fun h ↦ ht1 h.2
      have hnot2 : ¬ (t ∈ Ioc (0 : ℝ) 1) := fun h ↦ ht1 h.2
      simp [indicator_of_notMem hnot1, indicator_of_notMem hnot2]
  have hv_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(-2 : ℝ) * t) • v t) (Ioi 0) := by
    have hcont : Continuous (fun x : ℝ ↦ Real.exp (2 * x)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hicc : IntegrableOn (fun x : ℝ ↦ Real.exp (2 * x)) (Icc 0 1) := hcont.integrableOn_Icc
    have hioc : IntegrableOn (fun x : ℝ ↦ Real.exp (2 * x)) (Ioc 0 1) :=
      hicc.mono_set Ioc_subset_Icc_self
    have hind : Integrable ((Ioc (0 : ℝ) 1).indicator (fun x : ℝ ↦ Real.exp (2 * x))) :=
      (integrable_indicator_iff measurableSet_Ioc).mpr hioc
    exact hind.integrableOn.congr_fun (fun t ht ↦ (hv_eq t ht).symm) measurableSet_Ioi
  let c : ℝ := Real.exp 1 - 1
  have hc_pos : 0 < c := by dsimp [c]; linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  have hval_gt : ∀ t ∈ Ioi (1 : ℝ),
      Real.exp (-(-2 : ℝ) * t) • temperedIntegral 1 1 0 v t = c * Real.exp t := by
    intro t (ht1 : 1 < t)
    have hsub : Ioc (0 : ℝ) 1 ⊆ Ioo 0 t := fun x hx ↦ ⟨hx.1, hx.2.trans_lt ht1⟩
    have hker : ∀ x : ℝ, (Real.exp (-1 * (t - x)) * (t - x) ^ ((1 : ℝ) - 1)) • v x =
        Real.exp (-t) * (Real.exp x * v x) := fun x ↦ by
      rw [sub_self, Real.rpow_zero, mul_one, smul_eq_mul,
        show Real.exp (-1 * (t - x)) = Real.exp (-t) * Real.exp x by
          rw [← Real.exp_add]; congr 1; ring,
        mul_assoc]
    have hcongr : EqOn (fun x : ℝ ↦ Real.exp x * v x)
        ((Ioc (0 : ℝ) 1).indicator Real.exp) (Ioo 0 t) := fun x hx ↦ by
      by_cases hx1 : x ≤ 1
      · simp [v, indicator_of_mem (show x ∈ Ioc (0 : ℝ) 1 from ⟨hx.1, hx1⟩),
          indicator_of_mem (show x ∈ Icc (0 : ℝ) 1 from ⟨hx.1.le, hx1⟩)]
      · simp [v, indicator_of_notMem (fun h : x ∈ Ioc (0 : ℝ) 1 ↦ hx1 h.2),
          indicator_of_notMem (fun h : x ∈ Icc (0 : ℝ) 1 ↦ hx1 h.2)]
    have hint_eq : (∫ x in Ioo 0 t, Real.exp x * v x) = ∫ x in Ioc 0 1, Real.exp x := by
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict_of_subset hsub]
    have hexp_int : (∫ x in Ioc (0 : ℝ) 1, Real.exp x) = c := by
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_exp, Real.exp_zero]
    rw [temperedIntegral_eq_integral, Real.Gamma_one, inv_one, one_smul]
    simp_rw [hker]
    rw [integral_const_mul, hint_eq, hexp_int, smul_eq_mul,
      show -(-2 : ℝ) * t = 2 * t by ring,
      show Real.exp (2 * t) * (Real.exp (-t) * c) =
        c * (Real.exp (2 * t) * Real.exp (-t)) by ring,
      ← Real.exp_add, show 2 * t + -t = t by ring]
  have hnot_int :
      ¬ IntegrableOn (fun t : ℝ ↦ Real.exp (-(-2 : ℝ) * t) • temperedIntegral 1 1 0 v t)
        (Ioi 0) := by
    intro hint
    have h1 : IntegrableOn (fun t : ℝ ↦ c * Real.exp t) (Ioi 1) :=
      (hint.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun
        (fun t ht ↦ hval_gt t ht) measurableSet_Ioi
    have hconst : IntegrableOn (fun _ : ℝ ↦ c) (Ioi 1) := by
      refine h1.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have hexp_ge : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp (by linarith)
      rw [Real.norm_of_nonneg hc_pos.le]
      exact le_mul_of_one_le_right hc_pos.le hexp_ge
    rw [integrableOn_const_iff] at hconst
    rcases hconst with hc0 | hvol
    · exact hc_pos.ne' (eNorm_eq_zero.mp hc0)
    · exact hvol.ne (by simp [Real.volume_Ioi])
  refine ⟨hv_int, hnot_int, ?_⟩
  have hval_le : ∀ t ∈ Ioc (0 : ℝ) 1,
      Real.exp (-(-2 : ℝ) * t) • temperedIntegral 1 1 0 v t =
        Real.exp (2 * t) * (1 - Real.exp (-t)) := by
    intro t ht
    have hker : ∀ x : ℝ, (Real.exp (-1 * (t - x)) * (t - x) ^ ((1 : ℝ) - 1)) • v x =
        Real.exp (-t) * (Real.exp x * v x) := fun x ↦ by
      rw [sub_self, Real.rpow_zero, mul_one, smul_eq_mul,
        show Real.exp (-1 * (t - x)) = Real.exp (-t) * Real.exp x by
          rw [← Real.exp_add]; congr 1; ring,
        mul_assoc]
    have hcongr : EqOn (fun x : ℝ ↦ Real.exp x * v x) Real.exp (Ioo 0 t) := fun x hx ↦ by
      have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans ht.2⟩
      simp [v, indicator_of_mem hx_mem]
    have hint_eq : (∫ x in Ioo 0 t, Real.exp x * v x) = Real.exp t - 1 := by
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.1.le, integral_exp, Real.exp_zero]
    rw [temperedIntegral_eq_integral, Real.Gamma_one, inv_one, one_smul]
    simp_rw [hker]
    rw [integral_const_mul, hint_eq, smul_eq_mul, show -(-2 : ℝ) * t = 2 * t by ring,
      show Real.exp (2 * t) * (Real.exp (-t) * (Real.exp t - 1)) =
        Real.exp (2 * t) * (Real.exp (-t) * Real.exp t - Real.exp (-t)) by ring,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hint01 : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-(-2 : ℝ) * t) • temperedIntegral 1 1 0 v t) volume 0 1 := by
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (2 * t) * (1 - Real.exp (-t))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.sub (Real.continuous_exp.comp continuous_neg))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun t ht ↦ (hval_le t ht).symm) measurableSet_Ioc)
  have hint_split : ∀ R : ℝ, 1 ≤ R →
      (∫ t in (0 : ℝ)..R, Real.exp (-(-2 : ℝ) * t) • temperedIntegral 1 1 0 v t) =
        (∫ t in (0 : ℝ)..1, Real.exp (-(-2 : ℝ) * t) • temperedIntegral 1 1 0 v t) +
          c * (Real.exp R - Real.exp 1) := by
    intro R hR
    have hcont_exp : Continuous (fun t : ℝ ↦ c * Real.exp t) :=
      continuous_const.mul Real.continuous_exp
    have h1R : IntervalIntegrable
        (fun t : ℝ ↦ Real.exp (-(-2 : ℝ) * t) • temperedIntegral 1 1 0 v t) volume 1 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        ((hcont_exp.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
          (fun t ht ↦ (hval_gt t ht.1).symm) measurableSet_Ioc)
    have hint1R : (∫ t in (1 : ℝ)..R,
        Real.exp (-(-2 : ℝ) * t) • temperedIntegral 1 1 0 v t) =
        c * (Real.exp R - Real.exp 1) := by
      rw [intervalIntegral.integral_of_le hR,
        setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hval_gt t ht.1,
        ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const_mul, integral_exp]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint01 h1R, hint1R]
  rw [Filter.tendsto_atTop_atTop]
  intro M
  let I01 : ℝ := ∫ t in (0 : ℝ)..1, Real.exp (-(-2 : ℝ) * t) • temperedIntegral 1 1 0 v t
  obtain ⟨R₁, hR₁⟩ := Filter.tendsto_atTop_atTop.mp Real.tendsto_exp_atTop
    ((M - I01) / c + Real.exp 1)
  refine ⟨max 1 R₁, fun R hR ↦ ?_⟩
  rw [hint_split R ((le_max_left 1 R₁).trans hR)]
  have hle : (M - I01) / c + Real.exp 1 ≤ Real.exp R := hR₁ R ((le_max_right 1 R₁).trans hR)
  have hmul : M - I01 ≤ c * (Real.exp R - Real.exp 1) := by
    calc M - I01 = c * ((M - I01) / c) := (mul_div_cancel₀ _ hc_pos.ne').symm
      _ ≤ c * (Real.exp R - Real.exp 1) := by gcongr; linarith
  linarith

/-- Counterexample for `\ref{transf:laplace:tempered}` (`L263–273`, part 2) without right-continuity
at `0⁺`: for `α = 1/2`, `ρ = 1`, `s = 1`, and `v = fun t ↦ if t = 0 then 1 else 0`, `v` is
differentiable and exponentially integrable (with `deriv v`) on `(0, ∞)`, yet the Caputo Laplace
formula fails (`0 ≠ -(2 ^ (-1 / 2 : ℝ))`). -/
theorem not_caputoTemperedDeriv_laplace_of_jump_zero :
    let v : ℝ → ℝ := fun t ↦ if t = 0 then 1 else 0
    (∀ t > 0, DifferentiableAt ℝ v t) ∧
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t) • v t) (Ioi 0) ∧
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t) • deriv v t) (Ioi 0) ∧
    bochnerLaplaceTransform (caputoTemperedDeriv (1 / 2) 1 0 v) 1 ≠
      ((1 : ℝ) + 1) ^ (1 / 2 : ℝ) • bochnerLaplaceTransform v 1 -
        ((1 : ℝ) + 1) ^ ((1 / 2 : ℝ) - 1) • v 0 := by
  intro v
  have hv_zero : ∀ t ∈ Ioi (0 : ℝ), v t = 0 := fun t (ht : 0 < t) ↦ by simp [v, ht.ne']
  have hv_diff : ∀ t > 0, DifferentiableAt ℝ v t := fun t ht ↦ by
    refine (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact hv_zero u hu
  have hderiv_zero : ∀ t ∈ Ioi (0 : ℝ), deriv v t = 0 := fun t (ht : 0 < t) ↦ by
    have hev : v =ᶠ[nhds t] 0 := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact hv_zero u hu
    rw [hev.deriv_eq]; simp
  have hv_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t) • v t) (Ioi 0) :=
    (integrableOn_zero).congr_fun
      (fun t ht ↦ by rw [hv_zero t ht, smul_zero]) measurableSet_Ioi
  have hv'_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t) • deriv v t) (Ioi 0) :=
    (integrableOn_zero).congr_fun
      (fun t ht ↦ by rw [hderiv_zero t ht, smul_zero]) measurableSet_Ioi
  refine ⟨hv_diff, hv_int, hv'_int, ?_⟩
  have hcap_zero : ∀ t ∈ Ioi (0 : ℝ), caputoTemperedDeriv (1 / 2) 1 0 v t = 0 := fun t _ ↦ by
    rw [caputoTemperedDeriv_def, temperedIntegral_eq_integral]
    have h0 : (∫ s in Ioo 0 t,
        (Real.exp (-1 * (t - s)) * (t - s) ^ ((1 - (1 / 2 : ℝ)) - 1)) •
          firstTemperedDeriv 1 v s) = 0 := by
      calc (∫ s in Ioo 0 t,
            (Real.exp (-1 * (t - s)) * (t - s) ^ ((1 - (1 / 2 : ℝ)) - 1)) •
              firstTemperedDeriv 1 v s)
          = ∫ _ in Ioo 0 t, (0 : ℝ) := setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
            simp [firstTemperedDeriv_def, hv_zero s hs.1, hderiv_zero s hs.1]
        _ = 0 := by simp
    rw [h0, smul_zero]
  have hL : bochnerLaplaceTransform (caputoTemperedDeriv (1 / 2) 1 0 v) 1 = 0 :=
    (bochnerLaplaceTransform_congr hcap_zero).trans (bochnerLaplaceTransform_zero 1)
  have hvL : bochnerLaplaceTransform v 1 = 0 :=
    (bochnerLaplaceTransform_congr hv_zero).trans (bochnerLaplaceTransform_zero 1)
  rw [hL, hvL, smul_zero, zero_sub, show v 0 = 1 by simp [v], smul_eq_mul, mul_one]
  exact (neg_lt_zero.mpr (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < (1 : ℝ) + 1) _)).ne'

end GramianCounterexamples

end Papers.arxiv_2412_05349
