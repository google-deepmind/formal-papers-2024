module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "On the continuum limit of the Follow-the-Leader model and its stability",
   arXiv:2403.11526, https://arxiv.org/abs/2403.11526, DOI:
   https://doi.org/10.3934/dcds.2024132. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11526.Prerequisites.Analysis.PDE.ChenRascleEntropy
public import Papers.arxiv_2403_11526.LimitMeasures
public import Papers.arxiv_2403_11526.Stability

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Macroscopic LWR Conservation Law, $L^1$ Compactness, and Space-Time Test Bounds

This module establishes the macroscopic PDE framework and Step 1 compactness of Section 4 of
Ancona, Bentaibi, and Rossi (`arXiv:2403.11526v1`):

* **Macroscopic LWR PDE theory** (Definitions 4.1--4.2, Theorems 4.1--4.2, Lemma 4.3):
  `IsLWRWeakSolution`, `IsLWREntropySolution`, `lipschitzOnWith_lwrFlux`,
  `genuinelyNonlinearOn_lwrFlux`, `isLWREntropySolution_unique_ae`,
  `exists_unique_isLWREntropySolution` (proved under standard Lean axioms with zero megatheorems),
  `isLWREntropySolution_of_weak_and_interiorEntropy`, and `lInf_le_sqrt_l1_of_lipschitz`.
* **Step 1 of Theorem 1.1** (`exists_subsubseq_l1_eulerianDensity_limit`): subsequence Cauchy
  compactness of the Eulerian discrete densities $\rho^{E,N}$ in $L^1([0, T] \times \mathbb{R})$
  for every $T \ge 0$ (and hence in $L^1_{\mathrm{loc}}([0, +\infty) \times \mathbb{R})$) under
  either `(H1)` (uniformly bounded initial discrete total variation) or `(H2)` (`IsVelocityV2`).
* **Space-time test bounds and cellwise Eulerian integral decomposition**
  (`spacetimeTest_c2_bounds`, `integral_zero_norm_eulerianDensity_mul`) used in Step 2 of
  Theorem 1.1 (`MicroMacroLimit.lean`).

## Source correspondence (`arXiv:2403.11526v1`)

* Definitions 4.1 and 4.2.
* Theorems 4.1 and 4.2.
* Lemma 4.3.
* Step 1 (`main.tex:1784--1990`, Eqs. (4.4)--(4.13)) of Theorem 1.1.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11526

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ContDiff NNReal ENNReal Topology

/-! ### Section 1: LWR Weak and Kružkov Entropy Solutions (Definitions 4.1--4.2, Theorems 4.1--4.2)
-/

/-- Distributional weak solution on $(0, +\infty) \times \mathbb{R}$ of the macroscopic LWR Cauchy
problem $\partial_t \rho + \partial_x (\rho v(\rho)) = 0$, $\rho(0, \cdot) = \bar{\rho}$
(Definition 4.1). -/
def IsLWRWeakSolution (v : ℝ → ℝ) (barRho : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  ScalarConservation.IsWeakCauchySolution (lwrFlux v) barRho ρ

lemma isLWRWeakSolution_def (v : ℝ → ℝ) (barRho : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) :
    IsLWRWeakSolution v barRho ρ =
      ScalarConservation.IsWeakCauchySolution (lwrFlux v) barRho ρ := by rfl

@[simp, grind =]
lemma isLWRWeakSolution_iff {v : ℝ → ℝ} {barRho : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ} :
    IsLWRWeakSolution v barRho ρ ↔
      ScalarConservation.IsWeakCauchySolution (lwrFlux v) barRho ρ := Iff.rfl

/-- Global Kružkov boundary-entropy solution on $(0, +\infty) \times \mathbb{R}$ of the macroscopic
LWR Cauchy problem $\partial_t \rho + \partial_x (\rho v(\rho)) = 0$, $\rho(0, \cdot) = \bar{\rho}$
(Definition 4.2). -/
def IsLWREntropySolution (v : ℝ → ℝ) (barRho : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  ScalarConservation.IsBoundaryEntropySolution (lwrFlux v) barRho ρ

lemma isLWREntropySolution_def (v : ℝ → ℝ) (barRho : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) :
    IsLWREntropySolution v barRho ρ =
      ScalarConservation.IsBoundaryEntropySolution (lwrFlux v) barRho ρ := by rfl

@[simp, grind =]
lemma isLWREntropySolution_iff {v : ℝ → ℝ} {barRho : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ} :
    IsLWREntropySolution v barRho ρ ↔
      ScalarConservation.IsBoundaryEntropySolution (lwrFlux v) barRho ρ := Iff.rfl

/-- Under `IsVelocityV1 v L`, the LWR flux $\rho \mapsto \rho v(\rho)$ is $(L + v_{\max})$-Lipschitz
on $[0, 1]$. -/
theorem lipschitzOnWith_lwrFlux {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L) :
    LipschitzOnWith (L + Real.toNNReal (vmax v)) (lwrFlux v) (Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  rw [NNReal.coe_add, Real.coe_toNNReal (vmax v) hv.vmax_pos.le, Real.dist_eq, Real.dist_eq,
    lwrFlux_apply, lwrFlux_apply,
    show a * v a - b * v b = a * (v a - v b) + (a - b) * v b by ring]
  have hv_lip := hv.lipschitzOnWith.dist_le_mul a ha b hb
  rw [Real.dist_eq, Real.dist_eq] at hv_lip
  have hvb := hv.bounds hb
  have h1 : |a * (v a - v b)| ≤ (L : ℝ) * |a - b| := by
    rw [abs_mul, abs_of_nonneg ha.1]
    exact (mul_le_mul_of_nonneg_right ha.2 (abs_nonneg _)).trans
      (by simpa only [one_mul] using hv_lip)
  have h2 : |(a - b) * v b| ≤ vmax v * |a - b| := by
    rw [abs_mul, abs_of_nonneg hvb.1, mul_comm]
    exact mul_le_mul_of_nonneg_right hvb.2 (abs_nonneg _)
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Under `IsVelocityV1` and `IsVelocityV2`, the LWR flux is genuinely nonlinear on $[0, 1]$. -/
theorem genuinelyNonlinearOn_lwrFlux {v : ℝ → ℝ} {L : ℝ≥0}
    (hv1 : IsVelocityV1 v L) (hv2 : IsVelocityV2 v) :
    ScalarConservation.GenuinelyNonlinearOn (Icc 0 1) (lwrFlux v) :=
  ScalarConservation.GenuinelyNonlinearOn.of_strictConcaveOn (strictConcaveOn_lwrFlux hv1 hv2)

/-- Almost-everywhere uniqueness on $(0, +\infty) \times \mathbb{R}$ of $[0, 1]$-valued LWR Kružkov
entropy solutions sharing $\bar{\rho} \in L^\infty(\mathbb{R}; [0, 1])$ (Theorem 4.1 uniqueness,
proved under standard Lean axioms). -/
theorem isLWREntropySolution_unique_ae {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {barRho : ℝ → ℝ} (hbar_lp : MemLp barRho ∞ volume)
    (hbar_mem : ∀ᵐ x ∂volume, barRho x ∈ Icc (0 : ℝ) 1)
    {ρ₁ ρ₂ : ℝ → ℝ → ℝ}
    (hρ₁_mem : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), ρ₁ p.1 p.2 ∈ Icc (0 : ℝ) 1)
    (hρ₂_mem : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), ρ₂ p.1 p.2 ∈ Icc (0 : ℝ) 1)
    (hρ₁ : IsLWREntropySolution v barRho ρ₁)
    (hρ₂ : IsLWREntropySolution v barRho ρ₂) :
    Function.uncurry ρ₁ =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)] Function.uncurry ρ₂ := by
  let fExt := ScalarConservation.quadConcaveExt (lwrFlux v) 0 1
  have hfl_lip := lipschitzOnWith_lwrFlux hv
  have hfExt_lip : LocallyLipschitz fExt :=
    ScalarConservation.quadConcaveExt_locallyLipschitz zero_le_one hfl_lip
  have heq : EqOn (lwrFlux v) fExt (Icc 0 1) :=
    (ScalarConservation.quadConcaveExt_eqOn (lwrFlux v) 0 1).symm
  have h1 := (ScalarConservation.isBoundaryEntropySolution_congr_flux_of_ae_mem_Icc zero_le_one
    hfl_lip.continuousOn heq hρ₁_mem hbar_mem).mp hρ₁
  have h2 := (ScalarConservation.isBoundaryEntropySolution_congr_flux_of_ae_mem_Icc zero_le_one
    hfl_lip.continuousOn heq hρ₂_mem hbar_mem).mp hρ₂
  exact ScalarConservation.boundaryEntropy_uniqueness_ae hfExt_lip hbar_lp h1 h2

/-- **Existence and uniqueness of $[0, 1]$-valued LWR Kružkov entropy solutions**
(Theorem 4.1, proved under standard Lean axioms with zero megatheorems). -/
theorem exists_unique_isLWREntropySolution {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {barRho : ℝ → ℝ} (hbar_lp : MemLp barRho ∞ volume)
    (hbar_mem : ∀ᵐ x ∂volume, barRho x ∈ Icc (0 : ℝ) 1) :
    ∃ ρ : ℝ → ℝ → ℝ,
      IsLWREntropySolution v barRho ρ ∧
      IsLWRWeakSolution v barRho ρ ∧
      Measurable (Function.uncurry ρ) ∧
      (∀ t x, ρ t x ∈ Icc (0 : ℝ) 1) ∧
      ∀ ρ₂ : ℝ → ℝ → ℝ,
        (∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), ρ₂ p.1 p.2 ∈ Icc (0 : ℝ) 1) →
        IsLWREntropySolution v barRho ρ₂ →
        Function.uncurry ρ₂ =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)] Function.uncurry ρ := by
  let fExt := ScalarConservation.quadConcaveExt (lwrFlux v) 0 1
  have hfl_lip := lipschitzOnWith_lwrFlux hv
  have hfExt_lip : LocallyLipschitz fExt :=
    ScalarConservation.quadConcaveExt_locallyLipschitz zero_le_one hfl_lip
  let g : ℝ → ℝ := fun r ↦ fExt (r + 1 / 2)
  have hg_lip : LocallyLipschitz g := fun r₀ ↦ by
    obtain ⟨Kg, t, ht_nhds, ht_lip⟩ := hfExt_lip (r₀ + 1 / 2)
    refine ⟨Kg, (fun r ↦ r + 1 / 2) ⁻¹' t, (continuous_id.add continuous_const).continuousAt
      |>.preimage_mem_nhds ht_nhds, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    simpa [g, Real.dist_eq] using ht_lip.dist_le_mul (a + 1 / 2) ha (b + 1 / 2) hb
  let w₀ : ℝ → ℝ := fun x ↦ barRho x - 1 / 2
  have hw₀_ae : ∀ᵐ x ∂volume, ‖w₀ x‖ ≤ (1 / 2 : ℝ) :=
    hbar_mem.mono fun x hx ↦ by
      dsimp only [w₀]; rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hw₀_lp : MemLp w₀ ∞ volume :=
    memLp_top_of_bound (hbar_lp.aestronglyMeasurable.sub aestronglyMeasurable_const) (1 / 2) hw₀_ae
  have hw₀_norm : (eLpNorm w₀ ∞ volume).toReal ≤ 1 / 2 := by
    have hle : eLpNorm w₀ ∞ volume ≤ ENNReal.ofReal (1 / 2) := by
      rw [eLpNorm_exponent_top hw₀_lp.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound hw₀_ae
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  obtain ⟨w, hw_bdry, hw_meas, hw_bdd⟩ :=
    ScalarConservation.exists_isBoundaryEntropySolution_of_locallyLipschitz hg_lip hw₀_lp
  let ρ : ℝ → ℝ → ℝ := fun t x ↦ if 0 ≤ t then w t x + 1 / 2 else 0
  have hρ_meas : Measurable (Function.uncurry ρ) :=
    Measurable.ite (measurableSet_Ici.preimage measurable_fst)
      (hw_meas.add measurable_const) measurable_zero
  have hρ_bds : ∀ t x, ρ t x ∈ Icc (0 : ℝ) 1 := fun t x ↦ by
    dsimp only [ρ]
    by_cases ht : 0 ≤ t
    · rw [ite_eq_left ht]
      have hb := abs_le.mp ((hw_bdd t ht x).trans hw₀_norm)
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · rw [ite_eq_right ht]; exact ⟨le_rfl, zero_le_one⟩
  have hD_pos : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ρ p.1 p.2 = w p.1 p.2 + 1 / 2 :=
    fun p hp ↦ ite_eq_left hp.1.le
  have hρ_top : MemLp (Function.uncurry ρ) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) :=
    memLp_top_of_bound hρ_meas.aestronglyMeasurable.restrict 1
      (Eventually.of_forall fun p ↦ by
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_of_nonneg (hρ_bds p.1 p.2).1]; exact (hρ_bds p.1 p.2).2)
  have hρ_bdry_ext : ScalarConservation.IsBoundaryEntropySolution fExt barRho ρ := by
    rw [ScalarConservation.isBoundaryEntropySolution_iff]
    refine ⟨hρ_top, hbar_lp.locallyIntegrable le_top,
      ScalarConservation.locallyIntegrableOn_flux_of_locallyLipschitz hfExt_lip hρ_top,
      fun k φ hφ ↦ ?_⟩
    have hineq := hw_bdry.entropy_ineq (k - 1 / 2) hφ
    have hcongr_D : ∫ p in Ioi (0 : ℝ) ×ˢ univ,
          (|ρ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
            Real.sign (ρ p.1 p.2 - k) * (fExt (ρ p.1 p.2) - fExt k) *
              deriv (fun y ↦ φ (p.1, y)) p.2) =
        ∫ p in Ioi (0 : ℝ) ×ˢ univ,
          (|w p.1 p.2 - (k - 1 / 2)| * deriv (fun s ↦ φ (s, p.2)) p.1 +
            Real.sign (w p.1 p.2 - (k - 1 / 2)) * (g (w p.1 p.2) - g (k - 1 / 2)) *
              deriv (fun y ↦ φ (p.1, y)) p.2) := by
      refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun p hp ↦ ?_
      dsimp only [g]
      rw [hD_pos p hp, show w p.1 p.2 + 1 / 2 - k = w p.1 p.2 - (k - 1 / 2) by ring,
        show k - 1 / 2 + 1 / 2 = k by ring]
    have hcongr_0 : (∫ x : ℝ, |barRho x - k| * φ (0, x)) =
        ∫ x : ℝ, |w₀ x - (k - 1 / 2)| * φ (0, x) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [w₀]; rw [show barRho x - 1 / 2 - (k - 1 / 2) = barRho x - k by ring])
    rw [hcongr_D, hcongr_0]
    exact hineq
  have heq : EqOn (lwrFlux v) fExt (Icc 0 1) :=
    (ScalarConservation.quadConcaveExt_eqOn (lwrFlux v) 0 1).symm
  have hρ_ae : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), ρ p.1 p.2 ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun p ↦ hρ_bds p.1 p.2
  have hρ_lwr : IsLWREntropySolution v barRho ρ :=
    (ScalarConservation.isBoundaryEntropySolution_congr_flux_of_ae_mem_Icc zero_le_one
      hfl_lip.continuousOn heq hρ_ae hbar_mem).mpr hρ_bdry_ext
  have hwk_ext := hρ_bdry_ext.isWeakCauchySolution hfExt_lip.continuous hbar_lp
  have hρ_wk : IsLWRWeakSolution v barRho ρ :=
    (ScalarConservation.isWeakCauchySolution_congr_flux_of_ae_mem_Icc heq hρ_ae).mpr hwk_ext
  refine ⟨ρ, hρ_lwr, hρ_wk, hρ_meas, hρ_bds, fun ρ₂ hρ₂_mem hρ₂ ↦ ?_⟩
  exact isLWREntropySolution_unique_ae hv hbar_lp hbar_mem hρ₂_mem hρ_ae hρ₂ hρ_lwr

/-- **Chen--Rascle--Panov strong-trace and uniqueness criterion for the LWR model**
(Theorem 4.2): under `IsVelocityV1` and
`IsVelocityV2`, any $[0, 1]$-valued weak solution satisfying the interior Kružkov entropy
inequalities on $(0, +\infty) \times \mathbb{R}$ is the unique global LWR Kružkov entropy
solution. -/
theorem isLWREntropySolution_of_weak_and_interiorEntropy {v : ℝ → ℝ} {L : ℝ≥0}
    (hv1 : IsVelocityV1 v L) (hv2 : IsVelocityV2 v)
    {barRho : ℝ → ℝ} (hbar_lp : MemLp barRho ∞ volume)
    (hbar_mem : ∀ᵐ x ∂volume, barRho x ∈ Icc (0 : ℝ) 1)
    {ρ : ℝ → ℝ → ℝ}
    (hρ_mem : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), ρ p.1 p.2 ∈ Icc (0 : ℝ) 1)
    (hρ_weak : IsLWRWeakSolution v barRho ρ)
    (hρ_ent : TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Ioi (0 : ℝ) ×ˢ univ) (lwrFlux v)
      (Function.uncurry ρ)) :
    IsLWREntropySolution v barRho ρ :=
  ScalarConservation.isBoundaryEntropySolution_of_genuinelyNonlinearOn_Icc zero_le_one
    (lipschitzOnWith_lwrFlux hv1) (genuinelyNonlinearOn_lwrFlux hv1 hv2) hbar_lp hbar_mem
    hρ_mem hρ_weak hρ_ent

/-- Lemma 4.3: for any $1$-Lipschitz function
$f \in L^1(\mathbb{R}) \cap L^\infty(\mathbb{R})$,
$\|f\|_{L^\infty(\mathbb{R})} \le \sqrt{\|f\|_{L^1(\mathbb{R})}}$. -/
theorem lInf_le_sqrt_l1_of_lipschitz {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    (hint : Integrable f volume) (_hmem : MemLp f ∞ volume) :
    (eLpNorm f ∞ volume).toReal ≤ Real.sqrt (∫ x, |f x|) :=
  eLpNorm_top_le_sqrt_l1_of_lipschitzWith_one hf hint

/-! ### Section 2: Step 1 — Space-Time Measurability and $L^1([0, T] \times \mathbb{R})$ Cauchy
Compactness -/

/-- Joint Borel measurability of $(t, \xi) \mapsto \rho^{E,N}(\max(0, t), \xi)$ along a single FtL
solution. -/
theorem IsFtLSolution.measurable_eulerianDensity_max_zero {v : ℝ → ℝ} {N : ℕ}
    {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) :
    Measurable (fun p : ℝ × ℝ ↦ eulerianDensity N x (max 0 p.1) p.2) := by
  have hx_m : ∀ i : Fin (N + 1), Measurable (fun p : ℝ × ℝ ↦ x (max 0 p.1) i) := fun i ↦ by
    have hcont : Continuous (fun t : ℝ ↦ x (max 0 t) i) :=
      (hx.continuousOn_coord i).comp_continuous (continuous_const.max continuous_id)
        fun t ↦ le_max_left 0 t
    exact hcont.measurable.comp measurable_fst
  have heq : (fun p : ℝ × ℝ ↦ eulerianDensity N x (max 0 p.1) p.2) = fun p ↦
      ∑ j : Fin N, (if x (max 0 p.1) j.castSucc ≤ p.2 ∧ p.2 < x (max 0 p.1) j.succ then
        ((1 : ℝ) / N) / (x (max 0 p.1) j.succ - x (max 0 p.1) j.castSucc) else 0) := by
    ext p; rw [eulerianDensity_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hm : p.2 ∈ Ico (x (max 0 p.1) j.castSucc) (x (max 0 p.1) j.succ)
    · have hm' : x (max 0 p.1) j.castSucc ≤ p.2 ∧ p.2 < x (max 0 p.1) j.succ := hm
      rw [indicator_of_mem hm, ite_eq_left hm', discreteDensity_apply]
    · have hm' : ¬ (x (max 0 p.1) j.castSucc ≤ p.2 ∧ p.2 < x (max 0 p.1) j.succ) := hm
      rw [indicator_of_notMem hm, ite_eq_right hm']
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite ?_ ?_ measurable_zero
  · exact (measurableSet_le (hx_m j.castSucc) measurable_snd).inter
      (measurableSet_lt measurable_snd (hx_m j.succ))
  · exact measurable_const.div ((hx_m j.succ).sub (hx_m j.castSucc))

/-- Joint Borel measurability of $(t, \xi) \mapsto \rho^{E,N}(\max(0, t), \xi)$ along an FtL
solution family. -/
theorem measurable_eulerianDensity_max_zero {v : ℝ → ℝ}
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ}
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) {N : ℕ} (hN : 0 < N) :
    Measurable (fun p : ℝ × ℝ ↦ eulerianDensity N (x N) (max 0 p.1) p.2) :=
  (hx N hN).measurable_eulerianDensity_max_zero

/-- Joint Borel measurability of $(t, \xi) \mapsto \mathbf{1}_{t \ge 0} \rho^{E,N}(t, \xi)$ along
an FtL solution family. -/
theorem measurable_if_eulerianDensity {v : ℝ → ℝ}
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ}
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) {N : ℕ} (hN : 0 < N) :
    Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then eulerianDensity N (x N) p.1 p.2 else 0) := by
  have heq : (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then eulerianDensity N (x N) p.1 p.2 else 0) =
      fun p : ℝ × ℝ ↦
        if p.1 ∈ Ici (0 : ℝ) then eulerianDensity N (x N) (max 0 p.1) p.2 else 0 := by
    ext p
    by_cases hp : 0 ≤ p.1
    · have hp' : p.1 ∈ Ici (0 : ℝ) := hp
      rw [ite_eq_left hp, ite_eq_left hp', max_eq_right hp]
    · have hp' : p.1 ∉ Ici (0 : ℝ) := hp
      rw [ite_eq_right hp, ite_eq_right hp']
  rw [heq]
  exact Measurable.ite (measurableSet_Ici.preimage measurable_fst)
    (measurable_eulerianDensity_max_zero hx hN) measurable_zero

private lemma integral_abs_eulerianDensity_sub_le_two_fam {v : ℝ → ℝ}
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ}
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ξ, |eulerianDensity N (x N) t ξ - eulerianDensity M (x M) t ξ| ≤ 2 := by
  have hiN := integrable_eulerianDensity N (x N) t
  have hiM := integrable_eulerianDensity M (x M) t
  have h0N := eulerianDensity_nonneg hN ((hx N hN).strictMono ht)
  have h0M := eulerianDensity_nonneg hM ((hx M hM).strictMono ht)
  calc
    ∫ ξ, |eulerianDensity N (x N) t ξ - eulerianDensity M (x M) t ξ|
      ≤ ∫ ξ, (eulerianDensity N (x N) t ξ + eulerianDensity M (x M) t ξ) :=
        integral_mono (hiN.sub hiM).abs (hiN.add hiM) fun ξ ↦ by
          dsimp only [Pi.add_apply]
          have h := abs_sub_le (eulerianDensity N (x N) t ξ) 0 (eulerianDensity M (x M) t ξ)
          rwa [sub_zero, zero_sub, abs_neg, abs_of_nonneg (h0N ξ), abs_of_nonneg (h0M ξ)] at h
    _ = (∫ ξ, eulerianDensity N (x N) t ξ) + ∫ ξ, eulerianDensity M (x M) t ξ :=
        integral_add hiN hiM
    _ = 2 := by
        rw [integral_eulerianDensity_eq_one hN ((hx N hN).strictMono ht),
          integral_eulerianDensity_eq_one hM ((hx M hM).strictMono ht)]
        norm_num

private lemma young_two_step {s W B : ℝ} (_hs : 0 ≤ s) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hsq : s ^ 2 ≤ B * Real.sqrt W) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    s ≤ η + (B / (4 * η)) * δ + (B / (16 * η * δ)) * W := by
  have h1 : s ≤ η + s ^ 2 / (4 * η) := by
    have hpos : 0 < 4 * η := by positivity
    rw [← sub_le_iff_le_add', le_div_iff₀ hpos]
    nlinarith [sq_nonneg (s - 2 * η)]
  have h2 : Real.sqrt W ≤ δ + W / (4 * δ) := by
    have hpos : 0 < 4 * δ := by positivity
    have hsqW : Real.sqrt W ^ 2 = W := Real.sq_sqrt hW
    rw [← sub_le_iff_le_add', le_div_iff₀ hpos]
    nlinarith [sq_nonneg (Real.sqrt W - 2 * δ)]
  have h3 : s ^ 2 / (4 * η) ≤ (B / (4 * η)) * Real.sqrt W := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hsq (by positivity)
  have h4 : (B / (4 * η)) * Real.sqrt W ≤
      (B / (4 * η)) * δ + (B / (16 * η * δ)) * W := by
    calc
      (B / (4 * η)) * Real.sqrt W ≤ (B / (4 * η)) * (δ + W / (4 * δ)) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hB (by positivity))
      _ = (B / (4 * η)) * δ + (B / (16 * η * δ)) * W := by ring
  linarith

private lemma eLpNorm_one_eq_ofReal_integral_abs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf_m : AEStronglyMeasurable f μ) (hf : Integrable (fun x ↦ |f x|) μ) :
    eLpNorm f 1 μ = ENNReal.ofReal (∫ x, |f x| ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf_m,
    ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  exact lintegral_congr fun x ↦ Real.eNorm_eq_ofReal_abs (f x)

private lemma toReal_eLpNorm_one_eq_integral_abs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf_m : AEStronglyMeasurable f μ) (hf : Integrable (fun x ↦ |f x|) μ) :
    (eLpNorm f 1 μ).toReal = ∫ x, |f x| ∂μ := by
  rw [eLpNorm_one_eq_ofReal_integral_abs hf_m hf,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

private lemma tendsto_integral_wasserstein1_cauchy_of_subseq {v : ℝ → ℝ} {L : ℝ≥0}
    (hv : IsVelocityV1 v L) {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {φ : ℕ → ℕ} (hφ_pos : ∀ k, 0 < φ k) {X : ℝ → ℝ → ℝ}
    (_hX_meas : Measurable (fun p : ℝ × ℝ ↦ X p.1 p.2))
    (hX_l1 : ∀ T ≥ 0, Tendsto (fun k ↦ eLpNorm (fun p : ℝ × ℝ ↦
      pseudoInverse (eulerianMeasure (φ k) (x (φ k)) p.1) p.2 - X p.1 p.2) 1
      (volume.restrict (Icc 0 T ×ˢ Icc (0 : ℝ) 1))) atTop (𝓝 0))
    {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ m ≥ K₀,
      ∫ t in Icc 0 T,
        wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t) (eulerianMeasure (φ m) (x (φ m)) t) <
        ε := by
  let S : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc (0 : ℝ) 1
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  let μS : Measure (ℝ × ℝ) := volume.restrict S
  have hKbd := ((hasUniformBoundedInitialSupport_iff x K).mp hK).1
  let a₀ : ℝ := sInf K
  let b_T : ℝ := sSup K + T * vmax v
  have hnull_Ioo : volume (Icc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1) = 0 := by
    have hsub : Icc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1 ⊆ ({0, 1} : Set ℝ) := fun z hz ↦ by
      rcases not_and_or.mp hz.2 with h1 | h2
      · exact Or.inl (le_antisymm (not_lt.mp h1) hz.1.1)
      · exact Or.inr (le_antisymm hz.1.2 (not_lt.mp h2))
    exact measure_mono_null hsub ((Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume)
  have hprod_null : μS (Icc 0 T ×ˢ (Icc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1)) = 0 := by
    have hms : MeasurableSet (Icc 0 T ×ˢ (Icc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1)) :=
      measurableSet_Icc.prod (measurableSet_Icc.diff measurableSet_Ioo)
    rw [Measure.restrict_apply hms, inter_eq_left.mpr (prod_mono le_rfl sdiff_subset),
      Measure.volume_eq_prod, Measure.prod_prod, hnull_Ioo, mul_zero]
  have hXk_aesm : ∀ k, AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ pseudoInverse (eulerianMeasure (φ k) (x (φ k)) p.1) p.2) μS := fun k ↦ by
    have hN := hφ_pos k
    let xGrid : ℝ × ℝ → ℝ := fun p ↦ ∑ j : Fin (φ k),
      indicator (Ico ((j.val : ℝ) / φ k) (((j.val : ℝ) + 1) / φ k))
        (fun _ ↦ (1 - (p.2 - (j.val : ℝ) / φ k) * φ k) * x (φ k) (max 0 p.1) j.castSucc +
          ((p.2 - (j.val : ℝ) / φ k) * φ k) * x (φ k) (max 0 p.1) j.succ) p.2
    have hx_m : ∀ i : Fin (φ k + 1), Measurable (fun p : ℝ × ℝ ↦ x (φ k) (max 0 p.1) i) :=
      fun i ↦ (((hx (φ k) hN).continuousOn_coord i).comp_continuous
        (continuous_const.max continuous_id) fun t ↦ le_max_left 0 t).measurable.comp measurable_fst
    have hg_meas : Measurable xGrid := by
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      have hind_m : Measurable (fun p : ℝ × ℝ ↦
          (1 - (p.2 - (j.val : ℝ) / φ k) * φ k) * x (φ k) (max 0 p.1) j.castSucc +
            ((p.2 - (j.val : ℝ) / φ k) * φ k) * x (φ k) (max 0 p.1) j.succ) :=
        (((measurable_const.sub ((measurable_snd.sub measurable_const).mul measurable_const)).mul
          (hx_m j.castSucc)).add
          (((measurable_snd.sub measurable_const).mul measurable_const).mul (hx_m j.succ)))
      exact hind_m.indicator (measurableSet_Ico.preimage measurable_snd)
    refine hg_meas.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem hS_meas, compl_mem_ae_iff.mpr hprod_null] with p hpS hpO
    have hp_oo : p.2 ∈ Ioo (0 : ℝ) 1 := by by_contra hno; exact hpO ⟨hpS.1, hpS.2, hno⟩
    have hmono := (hx (φ k) hN).strictMono hpS.1.1
    rw [pseudoInverse_eulerianMeasure_eq hN hmono ⟨hp_oo.1, hp_oo.2.le⟩,
      indicator_of_notMem (fun hm ↦ hp_oo.2.ne (mem_singleton_iff.mp hm)), add_zero]
    dsimp only [xGrid]; rw [max_eq_right hpS.1.1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : p.2 ∈ Ico ((j.val : ℝ) / φ k) (((j.val : ℝ) + 1) / φ k)
    · rw [indicator_of_mem hj, indicator_of_mem hj, discreteDensity_apply]
      have hgap_ne : x (φ k) p.1 j.succ - x (φ k) p.1 j.castSucc ≠ 0 :=
        (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / φ k) ((hx (φ k) hN).gap_ge hpS.1.1 j)).ne'
      have hN_ne : (φ k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp [hgap_ne, hN_ne]; ring
    · rw [indicator_of_notMem hj, indicator_of_notMem hj]
  have hev := (ENNReal.tendsto_nhds_zero.mp (hX_l1 T hT)) (ENNReal.ofReal (ε / 3))
    (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  refine ⟨K₀, fun k hk m hm ↦ ?_⟩
  let diff_km : ℝ × ℝ → ℝ := fun p ↦
    pseudoInverse (eulerianMeasure (φ k) (x (φ k)) p.1) p.2 -
      pseudoInverse (eulerianMeasure (φ m) (x (φ m)) p.1) p.2
  have hsub_eq : diff_km =
      (fun p ↦ pseudoInverse (eulerianMeasure (φ k) (x (φ k)) p.1) p.2 - X p.1 p.2) +
      -(fun p ↦ pseudoInverse (eulerianMeasure (φ m) (x (φ m)) p.1) p.2 - X p.1 p.2) := by
    ext p; dsimp only [diff_km, Pi.add_apply, Pi.neg_apply]; ring
  have heLp_le : eLpNorm diff_km 1 μS ≤ ENNReal.ofReal (2 * ε / 3) := by
    rw [hsub_eq]
    calc
      eLpNorm _ 1 μS
        ≤ eLpNorm (fun p : ℝ × ℝ ↦
            pseudoInverse (eulerianMeasure (φ k) (x (φ k)) p.1) p.2 - X p.1 p.2) 1 μS +
          eLpNorm (-(fun p : ℝ × ℝ ↦
            pseudoInverse (eulerianMeasure (φ m) (x (φ m)) p.1) p.2 - X p.1 p.2)) 1 μS :=
          eLpNorm_add_le le_rfl
      _ = eLpNorm (fun p : ℝ × ℝ ↦
            pseudoInverse (eulerianMeasure (φ k) (x (φ k)) p.1) p.2 - X p.1 p.2) 1 μS +
          eLpNorm (fun p : ℝ × ℝ ↦
            pseudoInverse (eulerianMeasure (φ m) (x (φ m)) p.1) p.2 - X p.1 p.2) 1 μS := by
          rw [eLpNorm_neg]
      _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := add_le_add (hK₀ k hk) (hK₀ m hm)
      _ = ENNReal.ofReal (2 * ε / 3) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hdiff_bdd : ∀ k_idx : ℕ, ∀ t ∈ Icc 0 T, ∀ z ∈ Ioo (0 : ℝ) 1,
      pseudoInverse (eulerianMeasure (φ k_idx) (x (φ k_idx)) t) z ∈ Icc a₀ b_T := by
    intro k_idx t ht z hz
    have hN := hφ_pos k_idx; have hsol := hx (φ k_idx) hN; have hmono := hsol.strictMono ht.1
    have h0m := hsol.mem_supportSetKT hv hK ht 0
    have hNm := hsol.mem_supportSetKT hv hK ht (Fin.last (φ k_idx))
    obtain ⟨c₀, hc₀, w₀, hw₀, hx0_eq⟩ := mem_supportSetKT_iff.mp h0m
    obtain ⟨c₁, hc₁, w₁, hw₁, hxN_eq⟩ := mem_supportSetKT_iff.mp hNm
    have hx0_ge : a₀ ≤ x (φ k_idx) t 0 := by
      dsimp only [a₀]; linarith [csInf_le hKbd.bddBelow hc₀, hw₀.1]
    have hxN_le : x (φ k_idx) t (Fin.last (φ k_idx)) ≤ b_T := by
      dsimp only [b_T]; linarith [le_csSup hKbd.bddAbove hc₁, hw₁.2]
    rw [pseudoInverse_apply]
    refine ⟨le_csInf ⟨x (φ k_idx) t (Fin.last (φ k_idx)), ?_⟩ fun ξ hξ ↦ ?_,
      (csInf_le ⟨x (φ k_idx) t 0, fun ξ hξ ↦ ?_⟩ ?_).trans hxN_le⟩
    · simp only [mem_ofPred_eq]
      rw [cumulDist_eulerianMeasure_eq_one_of_le hN hmono le_rfl]; exact hz.2.le
    · simp only [mem_ofPred_eq] at hξ; by_contra hlt
      rw [cumulDist_eulerianMeasure_eq_zero_of_lt hN hmono ((not_le.mp hlt).trans_le hx0_ge)] at hξ
      linarith [hz.1]
    · simp only [mem_ofPred_eq] at hξ; by_contra hlt
      rw [cumulDist_eulerianMeasure_eq_zero_of_lt hN hmono (not_le.mp hlt)] at hξ
      linarith [hz.1]
    · simp only [mem_ofPred_eq]
      rw [cumulDist_eulerianMeasure_eq_one_of_le hN hmono le_rfl]; exact hz.2.le
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hdiff_aesm : AEStronglyMeasurable diff_km μS := (hXk_aesm k).sub (hXk_aesm m)
  have hdiff_int : IntegrableOn (fun p ↦ |diff_km p|) S volume := by
    refine Integrable.mono' (integrableOn_const (C := b_T - a₀) hS_comp.measure_lt_top.ne)
      hdiff_aesm.norm ?_
    filter_upwards [ae_restrict_mem hS_meas, compl_mem_ae_iff.mpr hprod_null] with p hpS hpO
    have hp_oo : p.2 ∈ Ioo (0 : ℝ) 1 := by by_contra hno; exact hpO ⟨hpS.1, hpS.2, hno⟩
    have hb1 := hdiff_bdd k p.1 hpS.1 p.2 hp_oo
    have hb2 := hdiff_bdd m p.1 hpS.1 p.2 hp_oo
    rw [Real.norm_of_nonneg (abs_nonneg _)]; dsimp only [diff_km]
    exact abs_sub_le_iff.mpr ⟨by linarith [hb1.2, hb2.1], by linarith [hb2.2, hb1.1]⟩
  have hint_eq : (∫ t in Icc 0 T,
      wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t) (eulerianMeasure (φ m) (x (φ m)) t)) =
      (eLpNorm diff_km 1 μS).toReal := by
    have hprod_int : IntegrableOn (fun p ↦ |diff_km p|) S (volume.prod volume) := by
      rwa [← Measure.volume_eq_prod]
    have h1 : (∫ p in S, |diff_km p|) = (eLpNorm diff_km 1 μS).toReal :=
      (toReal_eLpNorm_one_eq_integral_abs hdiff_aesm hdiff_int).symm
    rw [← h1, Measure.volume_eq_prod, setIntegral_prod _ hprod_int]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    rw [wasserstein1_eq_setIntegral_abs_pseudoInverse_sub
      (isCompactProbMeasure_eulerianMeasure (hφ_pos k) _ t ((hx (φ k) (hφ_pos k)).strictMono ht.1))
      (isCompactProbMeasure_eulerianMeasure (hφ_pos m) _ t ((hx (φ m) (hφ_pos m)).strictMono ht.1))]
  rw [hint_eq]
  have hle_real := (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  linarith

private lemma integrableOn_slice_of_prod_univ {s : Set ℝ} {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g (s ×ˢ (univ : Set ℝ)) (volume.prod volume)) :
    IntegrableOn (fun t ↦ ∫ ξ in (univ : Set ℝ), g (t, ξ)) s volume := by
  have h1 : Integrable g ((volume.restrict s).prod (volume.restrict (univ : Set ℝ))) := by
    rwa [Measure.prod_restrict]
  exact h1.integral_prod_left

private lemma integrableOn_bdd_rect {T a b C : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))))
    (hbd : ∀ p ∈ Icc 0 T ×ˢ Icc a b, ‖f p‖ ≤ C)
    (hout : ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ), p.2 ∉ Icc a b → f p = 0) :
    IntegrableOn f (Icc 0 T ×ˢ (univ : Set ℝ)) volume := by
  let rect : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc a b
  have hcomp : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  have hms : MeasurableSet rect := measurableSet_Icc.prod measurableSet_Icc
  have hind : Integrable (rect.indicator fun _ : ℝ × ℝ ↦ C) volume :=
    (integrableOn_const (C := C) hcomp.measure_lt_top.ne).integrable_indicator hms
  refine hind.restrict.mono' hf ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
  by_cases hpK : p ∈ rect
  · rw [indicator_of_mem hpK]; exact hbd p hpK
  · rw [indicator_of_notMem hpK, hout p hp fun hm2 ↦ hpK ⟨hp.1, hm2⟩, norm_zero]

/-- Step 1 of Theorem 1.1: along any subsequence extracted by Proposition 3.8, under either `(H1)`
(uniformly bounded initial discrete total variation) or `(H2)` (`IsVelocityV2`), the Eulerian
discrete densities form a Cauchy sequence in $L^1([0, T] \times \mathbb{R})$ for every $T \ge 0$,
and hence converge in $L^1([0, T] \times \mathbb{R})$ (and in $L^1_{\mathrm{loc}}([0, +\infty)
\times \mathbb{R})$) to a canonical Borel-measurable $[0, 1]$-valued density $\rho_{\mathrm{lim}}$
satisfying $\int_{\mathbb{R}} \rho_{\mathrm{lim}}(t, \xi)\,d\xi = 1$ and compact spatial support
for every $t \ge 0$. -/
theorem exists_subsubseq_l1_eulerianDensity_limit {v : ℝ → ℝ} {L : ℝ≥0} (hv1 : IsVelocityV1 v L)
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    (hH : (∃ C > 0, ∀ N, 0 < N → discreteTotalVariation N (x N) 0 < C) ∨ IsVelocityV2 v)
    {σ : ℕ → ℕ} (hσ_mono : StrictMono σ) (hσ_pos : ∀ k, 0 < σ k) :
    ∃ (τ : ℕ → ℕ) (ρ_lim : ℝ → ℝ → ℝ),
      let φ := fun k ↦ σ (τ k)
      StrictMono τ ∧
      Measurable (Function.uncurry ρ_lim) ∧
      (∀ t ξ, ρ_lim t ξ ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, ∫ ξ, ρ_lim t ξ = 1) ∧
      (∀ T ≥ 0, ∀ t ∈ Icc 0 T, ∀ ξ ∉ Icc (sInf (closure K))
        (max (sInf (closure K) + 1) (sSup (closure K) + T * vmax v)), ρ_lim t ξ = 0) ∧
      (∀ T ≥ 0, Tendsto (fun k ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
        |eulerianDensity (φ k) (x (φ k)) p.1 p.2 - ρ_lim p.1 p.2|) atTop (𝓝 0)) ∧
      TendstoL1LocSpaceTime (fun k ↦ eulerianDensity (φ k) (x (φ k))) ρ_lim := by
  obtain ⟨τ, X, hτ_mono, hX_meas, _, _, _, _, _, hX_l1, _, _, _, _, _⟩ :=
    exists_subsubseq_tendsto_pseudoInverse_and_cumulDist hv1 hK hx hσ_mono hσ_pos
  let φ : ℕ → ℕ := fun k ↦ σ (τ k)
  have hφ_pos : ∀ k, 0 < φ k := fun k ↦ hσ_pos (τ k)
  have hKne : K.Nonempty := ⟨x 1 0 0, ((hasUniformBoundedInitialSupport_iff x K).mp hK).2 1
    zero_lt_one 0⟩
  have hKbd := ((hasUniformBoundedInitialSupport_iff x K).mp hK).1
  let a₀ : ℝ := sInf (closure K)
  let b₀ : ℝ := sSup (closure K)
  have ha₀_le_b₀ : a₀ ≤ b₀ :=
    (csInf_le hKbd.closure.bddBelow (subset_closure hKne.some_mem)).trans
      (le_csSup hKbd.closure.bddAbove (subset_closure hKne.some_mem))
  have hK_sub : K ⊆ Icc a₀ b₀ := fun y hy ↦
    ⟨csInf_le hKbd.closure.bddBelow (subset_closure hy),
      le_csSup hKbd.closure.bddAbove (subset_closure hy)⟩
  have heul_out : ∀ k : ℕ, ∀ T ≥ 0, ∀ t ∈ Icc 0 T, ∀ ξ ∉ Icc a₀ (b₀ + T * vmax v),
      eulerianDensity (φ k) (x (φ k)) t ξ = 0 :=
    fun k _ _ _ ht _ hξ ↦ hK.eulerianDensity_eq_zero_of_notMem_Icc hv1 hx hK_sub (hφ_pos k) ht hξ
  let u_seq : ℕ → ℝ × ℝ → ℝ := fun k p ↦
    if 0 ≤ p.1 then eulerianDensity (φ k) (x (φ k)) p.1 p.2 else 0
  have hu_meas : ∀ k, Measurable (u_seq k) := fun k ↦ measurable_if_eulerianDensity hx (hφ_pos k)
  have hu_eq : ∀ (k : ℕ) (p : ℝ × ℝ), 0 ≤ p.1 →
      u_seq k p = eulerianDensity (φ k) (x (φ k)) p.1 p.2 := fun k p hp1 ↦ ite_eq_left hp1
  have hprod_int_km : ∀ T ≥ 0, ∀ k m : ℕ, IntegrableOn (fun p : ℝ × ℝ ↦
      |eulerianDensity (φ k) (x (φ k)) p.1 p.2 - eulerianDensity (φ m) (x (φ m)) p.1 p.2|)
      (Icc 0 T ×ˢ (univ : Set ℝ)) volume := fun T hT k m ↦ by
    have hm_km : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        |eulerianDensity (φ k) (x (φ k)) p.1 p.2 - eulerianDensity (φ m) (x (φ m)) p.1 p.2|)
        (volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))) :=
      (continuous_abs.measurable.comp ((hu_meas k).sub (hu_meas m))).aestronglyMeasurable
        |>.restrict.congr
        ((ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun p hp ↦ by
          dsimp only [Function.comp_apply, Pi.sub_apply]
          rw [hu_eq k p hp.1.1, hu_eq m p hp.1.1])
    refine integrableOn_bdd_rect (a := a₀) (b := b₀ + T * vmax v) (C := 1) hm_km (fun p hp ↦ ?_)
      (fun p hp hnot ↦ ?_)
    · rw [Real.norm_of_nonneg (abs_nonneg _)]
      have h1 := eulerianDensity_mem_Icc (hφ_pos k)
        ((isInitialVehicleConfig_iff _ _).mpr ((hx (φ k) (hφ_pos k)).gap_ge hp.1.1)) p.2
      have h2 := eulerianDensity_mem_Icc (hφ_pos m)
        ((isInitialVehicleConfig_iff _ _).mpr ((hx (φ m) (hφ_pos m)).gap_ge hp.1.1)) p.2
      exact abs_sub_le_iff.mpr ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h1.1]⟩
    · rw [heul_out k T hT p.1 hp.1 p.2 hnot, heul_out m T hT p.1 hp.1 p.2 hnot, sub_self, abs_zero]
  have hcauchy_T : ∀ T ≥ 0, ∀ ε > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ m ≥ K₀,
      ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
        |eulerianDensity (φ k) (x (φ k)) p.1 p.2 -
          eulerianDensity (φ m) (x (φ m)) p.1 p.2| < ε := by
    intro T hT ε hε
    let b_T : ℝ := b₀ + T * vmax v
    have hab_T : a₀ ≤ b_T :=
      ha₀_le_b₀.trans (le_add_of_nonneg_right (mul_nonneg hT hv1.vmax_pos.le))
    have hslice_sq : ∀ (k m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T),
        (∫ ξ, |eulerianDensity (φ k) (x (φ k)) t ξ -
          eulerianDensity (φ m) (x (φ m)) t ξ|) ^ 2 ≤
        (b_T - a₀) * Real.sqrt (wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t)
          (eulerianMeasure (φ m) (x (φ m)) t)) *
          (discreteTotalVariation (φ k) (x (φ k)) t +
            discreteTotalVariation (φ m) (x (φ m)) t) := by
      intro k m t ht
      have hNk := hφ_pos k; have hNm := hφ_pos m
      have hsolk := hx (φ k) hNk; have hsolm := hx (φ m) hNm
      have hmonok := hsolk.strictMono ht.1; have hmonom := hsolm.strictMono ht.1
      have hcfgk : IsInitialVehicleConfig (φ k) (x (φ k) t) :=
        (isInitialVehicleConfig_iff _ _).mpr (hsolk.gap_ge ht.1)
      have hcfgm : IsInitialVehicleConfig (φ m) (x (φ m) t) :=
        (isInitialVehicleConfig_iff _ _).mpr (hsolm.gap_ge ht.1)
      have htv_eq : ∀ (N : ℕ) (hN : 0 < N) (y : ℝ → Fin (N + 1) → ℝ) (hm : StrictMono (y t)),
          (eVariationOn (eulerianDensity N y t) univ).toReal = discreteTotalVariation N y t := by
        intro N hN y hm
        rw [eVariationOn_eulerianDensity_univ hN hm, discreteTotalVariation_of_pos hN,
          ENNReal.toReal_ofReal]
        have h0 := (discreteDensity_pos hN hm ⟨0, hN⟩).le
        have hlast := (discreteDensity_pos hN hm ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩).le
        have hsum : 0 ≤ ∑ j : Fin (N - 1),
            |discreteDensity N y t ⟨j.val + 1, by omega⟩ -
              discreteDensity N y t ⟨j.val, by omega⟩| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      have hdm : ∀ (N : ℕ) (y : ℝ → Fin (N + 1) → ℝ),
          densityMeasure (eulerianDensity N y t) = eulerianMeasure N y t := fun N y ↦ by
        ext s hs; rw [densityMeasure_apply_set _ hs, eulerianMeasure_apply_set _ _ _ hs]
      have h := l1_sub_sq_le_diam_mul_sqrt_wasserstein1_mul_tv hab_T
        (eulerianDensity_mem_Icc hNk hcfgk) (eulerianDensity_mem_Icc hNm hcfgm)
        (heul_out k T hT t ht) (heul_out m T hT t ht)
        (integrable_eulerianDensity _ _ t) (integrable_eulerianDensity _ _ t)
        (integral_eulerianDensity_eq_one hNk hmonok) (integral_eulerianDensity_eq_one hNm hmonom)
        (boundedVariationOn_eulerianDensity hNk hmonok)
        (boundedVariationOn_eulerianDensity hNm hmonom)
      rwa [hdm, hdm, htv_eq _ hNk _ hmonok, htv_eq _ hNm _ hmonom] at h
    have hW_int_km : ∀ k m : ℕ, IntegrableOn (fun t ↦
        wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t) (eulerianMeasure (φ m) (x (φ m)) t))
        (Icc 0 T) volume := fun k m ↦ by
      have hcont : ContinuousOn (fun t ↦
          wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t) (eulerianMeasure (φ m) (x (φ m)) t))
          (Icc 0 T) := by
        refine Metric.continuousOn_iff.mpr fun t ht η hη ↦ ?_
        refine ⟨η / (2 * vmax v + 1), div_pos hη (by linarith [hv1.vmax_pos]), fun s hs hst ↦ ?_⟩
        have hNk := hφ_pos k; have hNm := hφ_pos m
        have hw_self : ∀ (N : ℕ) (hN : 0 < N),
            wasserstein1 (eulerianMeasure N (x N) s) (eulerianMeasure N (x N) t) ≤
              vmax v * |s - t| := fun N hN ↦ by
          rw [wasserstein1_eq_setIntegral_abs_pseudoInverse_sub
            (isCompactProbMeasure_eulerianMeasure hN _ s ((hx N hN).strictMono hs.1))
            (isCompactProbMeasure_eulerianMeasure hN _ t ((hx N hN).strictMono ht.1))]
          have hpt : ∀ z ∈ Icc (0 : ℝ) 1,
              |pseudoInverse (eulerianMeasure N (x N) s) z -
                pseudoInverse (eulerianMeasure N (x N) t) z| ≤ vmax v * |s - t| :=
            fun z hz ↦ abs_pseudoInverse_eulerianMeasure_sub_le hv1 (hx N hN) hs.1 ht.1 hz
          have hint_z : IntegrableOn (fun z ↦
              |pseudoInverse (eulerianMeasure N (x N) s) z -
                pseudoInverse (eulerianMeasure N (x N) t) z|) (Icc (0 : ℝ) 1) volume := by
            have hm_z : AEStronglyMeasurable (fun z ↦
                pseudoInverse (eulerianMeasure N (x N) s) z -
                  pseudoInverse (eulerianMeasure N (x N) t) z)
                (volume.restrict (Icc (0 : ℝ) 1)) := by
              simp_rw [pseudoInverse_eq_quantile]
              exact ((Measure.measurable_quantile _).sub
                (Measure.measurable_quantile _)).aestronglyMeasurable
            refine Integrable.mono'
              (integrableOn_const (C := vmax v * |s - t|) isCompact_Icc.measure_lt_top.ne)
              hm_z.norm ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
            rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt z hz
          exact (setIntegral_mono_on hint_z
            (integrableOn_const (C := vmax v * |s - t|) isCompact_Icc.measure_lt_top.ne)
            measurableSet_Icc hpt).trans_eq (by simp [Real.volume_real_Icc])
        have hc1 := isCompactProbMeasure_eulerianMeasure hNk _ s ((hx _ hNk).strictMono hs.1)
        have hc2 := isCompactProbMeasure_eulerianMeasure hNk _ t ((hx _ hNk).strictMono ht.1)
        have hc3 := isCompactProbMeasure_eulerianMeasure hNm _ s ((hx _ hNm).strictMono hs.1)
        have hc4 := isCompactProbMeasure_eulerianMeasure hNm _ t ((hx _ hNm).strictMono ht.1)
        have ht1 := (wasserstein1_triangle hc1 hc2 hc3).trans
          (add_le_add le_rfl (wasserstein1_triangle hc2 hc4 hc3))
        rw [wasserstein1_comm (eulerianMeasure (φ m) _ t)] at ht1
        have ht2 := (wasserstein1_triangle hc2 hc1 hc4).trans
          (add_le_add le_rfl (wasserstein1_triangle hc1 hc3 hc4))
        rw [wasserstein1_comm (eulerianMeasure (φ k) _ t) (eulerianMeasure (φ k) _ s),
          wasserstein1_comm (eulerianMeasure (φ k) _ t) (eulerianMeasure (φ m) _ t),
          wasserstein1_comm (eulerianMeasure (φ m) _ t) (eulerianMeasure (φ k) _ t)] at ht2
        have habs_w : |wasserstein1 (eulerianMeasure (φ k) (x (φ k)) s)
              (eulerianMeasure (φ m) (x (φ m)) s) -
            wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t)
              (eulerianMeasure (φ m) (x (φ m)) t)| ≤ 2 * vmax v * |s - t| :=
          abs_le.mpr ⟨by linarith [hw_self (φ k) hNk, hw_self (φ m) hNm],
            by linarith [hw_self (φ k) hNk, hw_self (φ m) hNm]⟩
        rw [Real.dist_eq] at hst ⊢
        have hmul : (2 * vmax v + 1) * |s - t| < η := by
          have hden : 0 < 2 * vmax v + 1 := by linarith [hv1.vmax_pos]
          calc (2 * vmax v + 1) * |s - t| < (2 * vmax v + 1) * (η / (2 * vmax v + 1)) :=
                mul_lt_mul_of_pos_left hst hden
            _ = η := mul_div_cancel₀ η hden.ne'
        linarith [abs_nonneg (s - t)]
      exact hcont.integrableOn_Icc
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · refine ⟨0, fun k _ m _ ↦ ?_⟩
      have h0 : volume (Icc (0 : ℝ) 0 ×ˢ (univ : Set ℝ)) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Icc_self, Real.volume_singleton, zero_mul]
      rw [setIntegral_measure_zero _ h0]; exact hε
    · rcases hH with ⟨C, hC_pos, hC_tv⟩ | hv2
      · let B : ℝ := (b_T - a₀ + 1) * (2 * C)
        have hB_pos : 0 < B := mul_pos (by linarith [sub_nonneg.mpr hab_T]) (by positivity)
        let η : ℝ := ε / (4 * T)
        have hη_pos : 0 < η := div_pos hε (by positivity)
        let δ : ℝ := (ε / (4 * T)) / (B / (4 * η))
        have hδ_pos : 0 < δ := div_pos (div_pos hε (by positivity)) (div_pos hB_pos (by positivity))
        let C_W : ℝ := B / (16 * η * δ)
        have hCW_pos : 0 < C_W := div_pos hB_pos (by positivity)
        obtain ⟨K₀, hK₀⟩ := tendsto_integral_wasserstein1_cauchy_of_subseq hv1 hK hx hφ_pos
          hX_meas hX_l1 hT_pos.le (div_pos (by positivity : 0 < ε / 4) hCW_pos)
        refine ⟨K₀, fun k hk m hm ↦ ?_⟩
        have hprod_on : IntegrableOn (fun p : ℝ × ℝ ↦
            |eulerianDensity (φ k) (x (φ k)) p.1 p.2 - eulerianDensity (φ m) (x (φ m)) p.1 p.2|)
            (Icc 0 T ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]; exact hprod_int_km T hT_pos.le k m
        rw [Measure.volume_eq_prod, setIntegral_prod _ hprod_on]
        have hpt_le : ∀ t ∈ Icc 0 T,
            (∫ ξ in (univ : Set ℝ),
              |eulerianDensity (φ k) (x (φ k)) t ξ - eulerianDensity (φ m) (x (φ m)) t ξ|) ≤
            (η + (B / (4 * η)) * δ) +
              C_W * wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t)
                (eulerianMeasure (φ m) (x (φ m)) t) := by
          intro t ht; rw [setIntegral_univ]
          have htv_le : discreteTotalVariation (φ k) (x (φ k)) t +
              discreteTotalVariation (φ m) (x (φ m)) t ≤ 2 * C := by
            linarith [discreteTotalVariation_le_init hv1 (hx _ (hφ_pos k)) ht.1,
              discreteTotalVariation_le_init hv1 (hx _ (hφ_pos m)) ht.1,
              hC_tv _ (hφ_pos k), hC_tv _ (hφ_pos m)]
          have hsq : (∫ ξ, |eulerianDensity (φ k) (x (φ k)) t ξ -
              eulerianDensity (φ m) (x (φ m)) t ξ|) ^ 2 ≤
              B * Real.sqrt (wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t)
                (eulerianMeasure (φ m) (x (φ m)) t)) := by
            calc _ ≤ (b_T - a₀) * Real.sqrt _ * (2 * C) :=
                  (hslice_sq k m ht).trans (mul_le_mul_of_nonneg_left htv_le
                    (mul_nonneg (sub_nonneg.mpr hab_T) (Real.sqrt_nonneg _)))
              _ ≤ B * Real.sqrt _ := by
                  dsimp only [B]
                  nlinarith [Real.sqrt_nonneg (wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t)
                    (eulerianMeasure (φ m) (x (φ m)) t)), hC_pos]
          simpa only [C_W, add_assoc] using young_two_step
            (integral_nonneg fun _ ↦ abs_nonneg _) (wasserstein1_nonneg _ _) hB_pos.le
            hsq hη_pos hδ_pos
        have hint_lhs : IntegrableOn (fun t ↦ ∫ ξ in (univ : Set ℝ),
            |eulerianDensity (φ k) (x (φ k)) t ξ - eulerianDensity (φ m) (x (φ m)) t ξ|)
            (Icc 0 T) volume := integrableOn_slice_of_prod_univ hprod_on
        have hint_rhs : IntegrableOn (fun t ↦ (η + (B / (4 * η)) * δ) +
            C_W * wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t)
              (eulerianMeasure (φ m) (x (φ m)) t)) (Icc 0 T) volume :=
          (integrableOn_const isCompact_Icc.measure_lt_top.ne).add
            ((hW_int_km k m).const_mul C_W)
        have hint_le := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc hpt_le
        rw [integral_add (integrableOn_const isCompact_Icc.measure_lt_top.ne)
          ((hW_int_km k m).const_mul C_W), setIntegral_const, Real.volume_real_Icc,
          sub_zero, max_eq_left hT_pos.le, smul_eq_mul, integral_const_mul] at hint_le
        have hconst_val : T * (η + (B / (4 * η)) * δ) = ε / 2 := by
          dsimp only [η, δ]; field_simp [hT_pos.ne', hB_pos.ne']; ring
        have hW_lt : C_W * ∫ t in Icc 0 T,
            wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t)
              (eulerianMeasure (φ m) (x (φ m)) t) < ε / 4 := by
          calc _ < C_W * ((ε / 4) / C_W) := mul_lt_mul_of_pos_left (hK₀ k hk m hm) hCW_pos
            _ = ε / 4 := mul_div_cancel₀ _ hCW_pos.ne'
        linarith
      · let δ₀ : ℝ := min (T / 2) (ε / 6)
        have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
        have hδ₀_le_T : δ₀ ≤ T := (min_le_left _ _).trans (by linarith)
        obtain ⟨C_δ, hC_δ_pos, hC_δ_tv⟩ :=
          exists_discreteTotalVariation_le_of_isVelocityV2 hv1 hv2 hK hx hδ₀_pos
        let B : ℝ := (b_T - a₀ + 1) * (2 * C_δ)
        have hB_pos : 0 < B := mul_pos (by linarith [sub_nonneg.mpr hab_T]) (by positivity)
        let η : ℝ := ε / (6 * T)
        have hη_pos : 0 < η := div_pos hε (by positivity)
        let δ : ℝ := (ε / (6 * T)) / (B / (4 * η))
        have hδ_pos : 0 < δ := div_pos (div_pos hε (by positivity)) (div_pos hB_pos (by positivity))
        let C_W : ℝ := B / (16 * η * δ)
        have hCW_pos : 0 < C_W := div_pos hB_pos (by positivity)
        obtain ⟨K₀, hK₀⟩ := tendsto_integral_wasserstein1_cauchy_of_subseq hv1 hK hx hφ_pos
          hX_meas hX_l1 hT_pos.le (div_pos (by positivity : 0 < ε / 6) hCW_pos)
        refine ⟨K₀, fun k hk m hm ↦ ?_⟩
        have hprod_on : IntegrableOn (fun p : ℝ × ℝ ↦
            |eulerianDensity (φ k) (x (φ k)) p.1 p.2 - eulerianDensity (φ m) (x (φ m)) p.1 p.2|)
            (Icc 0 T ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]; exact hprod_int_km T hT_pos.le k m
        rw [Measure.volume_eq_prod, setIntegral_prod _ hprod_on]
        let F_km : ℝ → ℝ := fun t ↦ ∫ ξ in (univ : Set ℝ),
          |eulerianDensity (φ k) (x (φ k)) t ξ - eulerianDensity (φ m) (x (φ m)) t ξ|
        have hF_int : IntegrableOn F_km (Icc 0 T) volume :=
          integrableOn_slice_of_prod_univ hprod_on
        have hsplit_Icc : Icc 0 T = Icc 0 δ₀ ∪ Ioc δ₀ T :=
          (Icc_union_Ioc_eq_Icc hδ₀_pos.le hδ₀_le_T).symm
        have hdisj : Disjoint (Icc 0 δ₀) (Ioc δ₀ T) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
        rw [hsplit_Icc, setIntegral_union hdisj measurableSet_Ioc
          (hF_int.mono_set (Icc_subset_Icc_right hδ₀_le_T))
          (hF_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hδ₀_pos.le)))]
        have hpart1 : ∫ t in Icc 0 δ₀, F_km t ≤ ε / 3 := by
          have h2_le : ∀ t ∈ Icc 0 δ₀, F_km t ≤ 2 := fun t ht ↦ by
            dsimp only [F_km]; rw [setIntegral_univ]
            exact integral_abs_eulerianDensity_sub_le_two_fam hx (hφ_pos k) (hφ_pos m) ht.1
          calc ∫ t in Icc 0 δ₀, F_km t
              ≤ ∫ _ in Icc 0 δ₀, (2 : ℝ) :=
                setIntegral_mono_on (hF_int.mono_set (Icc_subset_Icc_right hδ₀_le_T))
                  (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc h2_le
            _ = 2 * δ₀ := by
                rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left hδ₀_pos.le,
                  smul_eq_mul, mul_comm]
            _ ≤ ε / 3 := by linarith [min_le_right (T / 2) (ε / 6)]
        have hpart2 : ∫ t in Ioc δ₀ T, F_km t < 2 * ε / 3 := by
          rw [setIntegral_congr_set Ioc_ae_eq_Icc]
          have hpt_le : ∀ t ∈ Icc δ₀ T,
              F_km t ≤ (η + (B / (4 * η)) * δ) +
                C_W * wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t)
                  (eulerianMeasure (φ m) (x (φ m)) t) := by
            intro t ht; dsimp only [F_km]; rw [setIntegral_univ]
            have ht0T : t ∈ Icc 0 T := ⟨hδ₀_pos.le.trans ht.1, ht.2⟩
            have htv_le : discreteTotalVariation (φ k) (x (φ k)) t +
                discreteTotalVariation (φ m) (x (φ m)) t ≤ 2 * C_δ := by
              linarith [hC_δ_tv _ (hφ_pos k) t ht.1, hC_δ_tv _ (hφ_pos m) t ht.1]
            have hsq : (∫ ξ, |eulerianDensity (φ k) (x (φ k)) t ξ -
                eulerianDensity (φ m) (x (φ m)) t ξ|) ^ 2 ≤
                B * Real.sqrt (wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t)
                  (eulerianMeasure (φ m) (x (φ m)) t)) := by
              calc _ ≤ (b_T - a₀) * Real.sqrt _ * (2 * C_δ) :=
                    (hslice_sq k m ht0T).trans (mul_le_mul_of_nonneg_left htv_le
                      (mul_nonneg (sub_nonneg.mpr hab_T) (Real.sqrt_nonneg _)))
                _ ≤ B * Real.sqrt _ := by
                    dsimp only [B]
                    nlinarith [Real.sqrt_nonneg (wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t)
                      (eulerianMeasure (φ m) (x (φ m)) t)), hC_δ_pos]
            simpa only [C_W, add_assoc] using young_two_step
              (integral_nonneg fun _ ↦ abs_nonneg _) (wasserstein1_nonneg _ _) hB_pos.le
              hsq hη_pos hδ_pos
          have hsub_δT : Icc δ₀ T ⊆ Icc 0 T := Icc_subset_Icc_left hδ₀_pos.le
          have hint_rhs : IntegrableOn (fun t ↦ (η + (B / (4 * η)) * δ) +
              C_W * wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t)
                (eulerianMeasure (φ m) (x (φ m)) t)) (Icc δ₀ T) volume :=
            (integrableOn_const isCompact_Icc.measure_lt_top.ne).add
              (((hW_int_km k m).mono_set hsub_δT).const_mul C_W)
          have hint_le := setIntegral_mono_on (hF_int.mono_set hsub_δT) hint_rhs measurableSet_Icc
            hpt_le
          rw [integral_add (integrableOn_const isCompact_Icc.measure_lt_top.ne)
            (((hW_int_km k m).mono_set hsub_δT).const_mul C_W), setIntegral_const,
            Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hδ₀_le_T), smul_eq_mul,
            integral_const_mul] at hint_le
          have hconst_le : (T - δ₀) * (η + (B / (4 * η)) * δ) ≤ ε / 3 := by
            have h1 : (T - δ₀) * (η + (B / (4 * η)) * δ) ≤ T * (η + (B / (4 * η)) * δ) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            have h2 : T * (η + (B / (4 * η)) * δ) = ε / 3 := by
              dsimp only [η, δ]; field_simp [hT_pos.ne', hB_pos.ne']; ring
            linarith
          have hW_mono : ∫ t in Icc δ₀ T,
              wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t)
                (eulerianMeasure (φ m) (x (φ m)) t) ≤
              ∫ t in Icc 0 T,
                wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t)
                  (eulerianMeasure (φ m) (x (φ m)) t) :=
            setIntegral_mono_set (hW_int_km k m)
              (Eventually.of_forall fun _ ↦ wasserstein1_nonneg _ _) hsub_δT.eventuallySubset
          have hW_lt : C_W * ∫ t in Icc δ₀ T,
              wasserstein1 (eulerianMeasure (φ k) (x (φ k)) t)
                (eulerianMeasure (φ m) (x (φ m)) t) < ε / 6 := by
            calc _ ≤ C_W * ∫ t in Icc 0 T, _ := mul_le_mul_of_nonneg_left hW_mono hCW_pos.le
              _ < C_W * ((ε / 6) / C_W) := mul_lt_mul_of_pos_left (hK₀ k hk m hm) hCW_pos
              _ = ε / 6 := mul_div_cancel₀ _ hCW_pos.ne'
          linarith
        linarith
  let Ωpos : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ (univ : Set ℝ)
  let μpos : Measure (ℝ × ℝ) := volume.restrict Ωpos
  have hμpos_prod : μpos = (volume.restrict (Ici (0 : ℝ))).prod volume := by
    dsimp only [μpos, Ωpos]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have hexp_t_int : Integrable (fun t : ℝ ↦ Real.exp (-t)) (volume.restrict (Ici (0 : ℝ))) :=
    (integrableOn_exp_neg_Ioi 0).congr_set_ae Ioi_ae_eq_Ici.symm
  have hw_lp : ∀ k, MemLp (fun p : ℝ × ℝ ↦ Real.exp (-p.1) * u_seq k p) 1 μpos := fun k ↦ by
    rw [memLp_one_iff_integrable, hμpos_prod]
    have hm_prod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Real.exp (-p.1) * u_seq k p)
        ((volume.restrict (Ici (0 : ℝ))).prod volume) :=
      ((Real.continuous_exp.comp continuous_fst.neg).measurable.mul
        (hu_meas k)).aestronglyMeasurable
    refine (integrable_prod_iff hm_prod).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have hfn : (fun ξ ↦ Real.exp (-t) * u_seq k (t, ξ)) =
          fun ξ ↦ Real.exp (-t) * eulerianDensity (φ k) (x (φ k)) t ξ :=
        funext fun ξ ↦ by rw [hu_eq k (t, ξ) ht]
      rw [hfn]; exact (integrable_eulerianDensity (φ k) (x (φ k)) t).const_mul (Real.exp (-t))
    · refine hexp_t_int.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have h0t : 0 ≤ t := ht
      have hcongr : (fun ξ ↦ ‖Real.exp (-t) * u_seq k (t, ξ)‖) =
          fun ξ ↦ Real.exp (-t) * eulerianDensity (φ k) (x (φ k)) t ξ := funext fun ξ ↦ by
        rw [hu_eq k (t, ξ) h0t, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (eulerianDensity_nonneg (hφ_pos k) ((hx _ (hφ_pos k)).strictMono h0t) ξ))]
      rw [hcongr, integral_const_mul,
        integral_eulerianDensity_eq_one (hφ_pos k) ((hx _ (hφ_pos k)).strictMono h0t), mul_one]
  let V : ℕ → Lp ℝ 1 μpos := fun k ↦ (hw_lp k).toLp _
  have hV_cauchy : CauchySeq V := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htail_lim : Tendsto (fun M : ℕ ↦
        ∫ t : ℝ, indicator (Ioi (M : ℝ)) (fun s ↦ 2 * Real.exp (-s)) t
          ∂(volume.restrict (Ici (0 : ℝ)))) atTop (𝓝 0) := by
      have hm_tail : ∀ M : ℕ, AEStronglyMeasurable
          (indicator (Ioi (M : ℝ)) (fun s ↦ 2 * Real.exp (-s)))
          (volume.restrict (Ici (0 : ℝ))) := fun M ↦
        ((continuous_const.mul (Real.continuous_exp.comp continuous_neg) :
          Continuous fun s : ℝ ↦ 2 * Real.exp (-s)).measurable
          |>.indicator measurableSet_Ioi).aestronglyMeasurable
      have hdct := tendsto_integral_of_dominated_convergence
        (fun s ↦ 2 * Real.exp (-s)) hm_tail (hexp_t_int.const_mul 2)
        (fun M ↦ Eventually.of_forall fun s ↦ by
          by_cases hs : s ∈ Ioi (M : ℝ)
          · rw [indicator_of_mem hs, Real.norm_of_nonneg (by positivity)]
          · rw [indicator_of_notMem hs, norm_zero]; positivity)
        (Eventually.of_forall fun s ↦ by
          obtain ⟨M₀, hM₀⟩ := exists_nat_gt s
          refine (tendsto_const_nhds (x := (0 : ℝ))).congr'
            (eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩)
          exact (indicator_of_notMem (not_lt.mpr (hM₀.le.trans (by exact_mod_cast hM))) _).symm)
      rwa [integral_zero] at hdct
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp htail_lim) (ε / 2) (half_pos hε))
    have hM_le : (∫ t in Ioi (M : ℝ), 2 * Real.exp (-t)) < ε / 2 := by
      have h1 := hM M le_rfl
      have hind_eq : (∫ t : ℝ, indicator (Ioi (M : ℝ)) (fun s ↦ 2 * Real.exp (-s)) t
          ∂(volume.restrict (Ici (0 : ℝ)))) = ∫ t in Ioi (M : ℝ), 2 * Real.exp (-t) := by
        rw [integral_indicator measurableSet_Ioi,
          Measure.restrict_restrict measurableSet_Ioi,
          inter_eq_left.mpr (Ioi_subset_Ici (Nat.cast_nonneg M))]
      rw [hind_eq, Real.dist_eq, sub_zero,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity)] at h1
      exact h1
    obtain ⟨K₀, hK₀⟩ := hcauchy_T (M : ℝ) (Nat.cast_nonneg M) (ε / 2) (half_pos hε)
    refine ⟨K₀, fun k hk m hm ↦ ?_⟩
    rw [dist_eq_norm, Lp.norm_def]
    have hcoe_sub : ⇑(V k - V m) =ᵐ[μpos]
        fun p ↦ Real.exp (-p.1) * (u_seq k p - u_seq m p) := by
      filter_upwards [Lp.coeFn_sub (V k) (V m), (hw_lp k).coeFn_toLp,
        (hw_lp m).coeFn_toLp] with p hp hpk hpm
      dsimp only [V] at hp; rw [hp, Pi.sub_apply, hpk, hpm]; ring
    have hint_diff : Integrable (fun p ↦ Real.exp (-p.1) * (u_seq k p - u_seq m p)) μpos := by
      refine ((memLp_one_iff_integrable.mp (hw_lp k)).sub
        (memLp_one_iff_integrable.mp (hw_lp m))).congr
        (Eventually.of_forall fun p ↦ ?_)
      dsimp only [Pi.sub_apply]; ring
    have hnorm_eq : (eLpNorm (V k - V m) 1 μpos).toReal =
        ∫ p, |Real.exp (-p.1) * (u_seq k p - u_seq m p)| ∂μpos := by
      rw [eLpNorm_congr_ae hcoe_sub,
        toReal_eLpNorm_one_eq_integral_abs hint_diff.aestronglyMeasurable hint_diff.abs]
    rw [hnorm_eq]
    have hint_abs_prod : Integrable (fun p : ℝ × ℝ ↦ |Real.exp (-p.1) * (u_seq k p - u_seq m p)|)
        ((volume.restrict (Ici (0 : ℝ))).prod volume) := by
      rw [← hμpos_prod]; exact hint_diff.abs
    rw [hμpos_prod, integral_prod _ hint_abs_prod]
    have hsplit : Ici (0 : ℝ) = Icc 0 (M : ℝ) ∪ Ioi (M : ℝ) := by
      ext t; simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
      exact ⟨fun ht ↦ (le_or_gt t M).imp (fun hle ↦ ⟨ht, hle⟩) id,
        fun h ↦ h.elim And.left fun hgt ↦ (Nat.cast_nonneg M).trans hgt.le⟩
    have hdisj : Disjoint (Icc (0 : ℝ) M) (Ioi (M : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    have hslice_int : IntegrableOn
        (fun t ↦ ∫ ξ, |Real.exp (-t) * (u_seq k (t, ξ) - u_seq m (t, ξ))|)
        (Ici (0 : ℝ)) volume := hint_abs_prod.integral_prod_left
    change (∫ t in Ici (0 : ℝ), ∫ ξ, |Real.exp (-t) * (u_seq k (t, ξ) - u_seq m (t, ξ))|) < ε
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
      (hslice_int.mono_set Icc_subset_Ici_self)
      (hslice_int.mono_set (Ioi_subset_Ici (Nat.cast_nonneg M)))]
    have h1_lt : (∫ t in Icc (0 : ℝ) M,
        ∫ ξ, |Real.exp (-t) * (u_seq k (t, ξ) - u_seq m (t, ξ))|) < ε / 2 := by
      have hprod_M : IntegrableOn (fun p : ℝ × ℝ ↦
          |eulerianDensity (φ k) (x (φ k)) p.1 p.2 - eulerianDensity (φ m) (x (φ m)) p.1 p.2|)
          (Icc (0 : ℝ) M ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]; exact hprod_int_km (M : ℝ) (Nat.cast_nonneg M) k m
      have hle_M : (∫ t in Icc (0 : ℝ) M,
            ∫ ξ, |Real.exp (-t) * (u_seq k (t, ξ) - u_seq m (t, ξ))|) ≤
          ∫ t in Icc (0 : ℝ) M, ∫ ξ in (univ : Set ℝ),
            |eulerianDensity (φ k) (x (φ k)) t ξ - eulerianDensity (φ m) (x (φ m)) t ξ| := by
        refine setIntegral_mono_on (hslice_int.mono_set Icc_subset_Ici_self)
          (integrableOn_slice_of_prod_univ hprod_M) measurableSet_Icc fun t ht ↦ ?_
        rw [setIntegral_univ]
        refine integral_mono
          (((integrable_eulerianDensity _ _ t).sub (integrable_eulerianDensity _ _ t)).const_mul
            (Real.exp (-t)) |>.abs.congr (Eventually.of_forall fun ξ ↦ by
              dsimp only [Pi.sub_apply]; rw [hu_eq k (t, ξ) ht.1, hu_eq m (t, ξ) ht.1]))
          ((integrable_eulerianDensity _ _ t).sub (integrable_eulerianDensity _ _ t)).abs
          fun ξ ↦ ?_
        rw [hu_eq k (t, ξ) ht.1, hu_eq m (t, ξ) ht.1, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
      have heq_M : (∫ t in Icc (0 : ℝ) M, ∫ ξ in (univ : Set ℝ),
            |eulerianDensity (φ k) (x (φ k)) t ξ - eulerianDensity (φ m) (x (φ m)) t ξ|) =
          ∫ p in Icc (0 : ℝ) M ×ˢ (univ : Set ℝ),
            |eulerianDensity (φ k) (x (φ k)) p.1 p.2 - eulerianDensity (φ m) (x (φ m)) p.1 p.2| :=
        by rw [Measure.volume_eq_prod, setIntegral_prod _ hprod_M]
      exact (hle_M.trans_eq heq_M).trans_lt (hK₀ k hk m hm)
    have h2_lt : (∫ t in Ioi (M : ℝ),
        ∫ ξ, |Real.exp (-t) * (u_seq k (t, ξ) - u_seq m (t, ξ))|) < ε / 2 := by
      have hle_tail : (∫ t in Ioi (M : ℝ),
            ∫ ξ, |Real.exp (-t) * (u_seq k (t, ξ) - u_seq m (t, ξ))|) ≤
          ∫ t in Ioi (M : ℝ), 2 * Real.exp (-t) := by
        have hexp_on : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-t)) (Ici (0 : ℝ)) volume :=
          hexp_t_int.const_mul 2
        refine setIntegral_mono_on (hslice_int.mono_set (Ioi_subset_Ici (Nat.cast_nonneg M)))
          (hexp_on.mono_set (Ioi_subset_Ici (Nat.cast_nonneg M)))
          measurableSet_Ioi fun t ht ↦ ?_
        have h0t : 0 ≤ t := (Nat.cast_nonneg M).trans ht.le
        have hcongr : (fun ξ ↦ |Real.exp (-t) * (u_seq k (t, ξ) - u_seq m (t, ξ))|) =
            fun ξ ↦ Real.exp (-t) *
              |eulerianDensity (φ k) (x (φ k)) t ξ - eulerianDensity (φ m) (x (φ m)) t ξ| :=
          funext fun ξ ↦ by
            rw [hu_eq k (t, ξ) h0t, hu_eq m (t, ξ) h0t, abs_mul, abs_of_pos (Real.exp_pos _)]
        rw [hcongr, integral_const_mul, mul_comm 2]
        exact mul_le_mul_of_nonneg_left
          (integral_abs_eulerianDensity_sub_le_two_fam hx (hφ_pos k) (hφ_pos m) h0t)
          (Real.exp_pos _).le
      exact hle_tail.trans_lt hM_le
    linarith
  obtain ⟨G, hG_tendsto⟩ := cauchySeq_tendsto_of_complete hV_cauchy
  have hG_meas : Measurable (⇑G : ℝ × ℝ → ℝ) := (Lp.stronglyMeasurable G).measurable
  let ρ_raw : ℝ → ℝ → ℝ := fun t ξ ↦
    if 0 ≤ t ∧ ξ ∈ Icc a₀ (b₀ + t * vmax v) then
      max 0 (min 1 (Real.exp t * G (t, ξ)))
    else 0
  have hρ_raw_meas : Measurable (Function.uncurry ρ_raw) := by
    have hset : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ∈ Icc a₀ (b₀ + p.1 * vmax v)} :=
      (measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd
            (measurable_const.add (measurable_fst.mul measurable_const))))
    exact Measurable.ite hset
      (measurable_const.max (measurable_const.min
        ((Real.continuous_exp.comp continuous_fst).measurable.mul hG_meas)))
      measurable_zero
  have hρ_raw_bds : ∀ t ξ, ρ_raw t ξ ∈ Icc (0 : ℝ) 1 := fun t ξ ↦ by
    dsimp only [ρ_raw]
    split_ifs
    · exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hρ_raw_out : ∀ t ≥ 0, ∀ ξ ∉ Icc a₀ (b₀ + t * vmax v), ρ_raw t ξ = 0 := fun t _ ξ hξ ↦ by
    dsimp only [ρ_raw]; exact ite_eq_right fun h ↦ hξ h.2
  have hρ_raw_diff_int : ∀ T ≥ 0, ∀ k : ℕ, IntegrableOn (fun p : ℝ × ℝ ↦
      |eulerianDensity (φ k) (x (φ k)) p.1 p.2 - ρ_raw p.1 p.2|)
      (Icc 0 T ×ˢ (univ : Set ℝ)) volume := fun T hT k ↦ by
    refine integrableOn_bdd_rect (a := a₀) (b := b₀ + T * vmax v) (C := 1)
      ((continuous_abs.measurable.comp ((hu_meas k).sub hρ_raw_meas)).aestronglyMeasurable
        |>.restrict.congr ((ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono
          fun p hp ↦ by
            dsimp only [Function.comp_apply, Pi.sub_apply, Function.uncurry]
            rw [hu_eq k p hp.1.1])) (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)
    · rw [Real.norm_of_nonneg (abs_nonneg _)]
      have h1 := eulerianDensity_mem_Icc (hφ_pos k)
        ((isInitialVehicleConfig_iff _ _).mpr ((hx (φ k) (hφ_pos k)).gap_ge hp.1.1)) p.2
      have h2 := hρ_raw_bds p.1 p.2
      exact abs_sub_le_iff.mpr ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h1.1]⟩
    · rw [heul_out k T hT p.1 hp.1 p.2 hnot, hρ_raw_out p.1 hp.1.1 p.2 fun hm ↦ hnot ⟨hm.1,
        by linarith [hm.2, mul_le_mul_of_nonneg_right hp.1.2 hv1.vmax_pos.le]⟩,
        sub_self, abs_zero]
  have hρ_raw_conv : ∀ T ≥ 0, Tendsto (fun k ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
      |eulerianDensity (φ k) (x (φ k)) p.1 p.2 - ρ_raw p.1 p.2|) atTop (𝓝 0) := fun T hT ↦ by
    have hnorm_lim : Tendsto (fun k ↦ Real.exp T * ‖V k - G‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hG_tendsto).const_mul
        (Real.exp T)
    refine squeeze_zero (fun _ ↦ setIntegral_nonneg (measurableSet_Icc.prod MeasurableSet.univ)
      fun _ _ ↦ abs_nonneg _) (fun k ↦ ?_) hnorm_lim
    have hcoe_k : ⇑(V k - G) =ᵐ[μpos] fun p ↦ Real.exp (-p.1) * u_seq k p - G p := by
      filter_upwards [Lp.coeFn_sub (V k) G, (hw_lp k).coeFn_toLp] with p hp hpk
      dsimp only [V] at hp; rw [hp, Pi.sub_apply, hpk]
    have hint_VG_raw : Integrable (fun p ↦ Real.exp (-p.1) * u_seq k p - G p) μpos :=
      (memLp_one_iff_integrable.mp (hw_lp k)).sub (memLp_one_iff_integrable.mp (Lp.memLp G))
    have hint_VG : Integrable (fun p ↦ |Real.exp (-p.1) * u_seq k p - G p|) μpos :=
      hint_VG_raw.abs
    have hnorm_eq : ‖V k - G‖ = ∫ p, |Real.exp (-p.1) * u_seq k p - G p| ∂μpos := by
      rw [Lp.norm_def, eLpNorm_congr_ae hcoe_k,
        toReal_eLpNorm_one_eq_integral_abs hint_VG_raw.aestronglyMeasurable hint_VG]
    rw [hnorm_eq, ← integral_const_mul]
    have hsub_T : Icc 0 T ×ˢ (univ : Set ℝ) ⊆ Ωpos := prod_mono Icc_subset_Ici_self le_rfl
    have hint_lhs := hρ_raw_diff_int T hT k
    have hpt_T : ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ),
        |eulerianDensity (φ k) (x (φ k)) p.1 p.2 - ρ_raw p.1 p.2| ≤
          Real.exp T * |Real.exp (-p.1) * u_seq k p - G p| := fun p hp ↦ by
      by_cases hmem : p.2 ∈ Icc a₀ (b₀ + p.1 * vmax v)
      · have hcond : 0 ≤ p.1 ∧ p.2 ∈ Icc a₀ (b₀ + p.1 * vmax v) := ⟨hp.1.1, hmem⟩
        have hb_u := eulerianDensity_mem_Icc (hφ_pos k)
          ((isInitialVehicleConfig_iff _ _).mpr ((hx (φ k) (hφ_pos k)).gap_ge hp.1.1)) p.2
        have hclamp_u : eulerianDensity (φ k) (x (φ k)) p.1 p.2 =
            max 0 (min 1 (Real.exp p.1 * (Real.exp (-p.1) * u_seq k p))) := by
          rw [hu_eq k p hp.1.1, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            one_mul, min_eq_right hb_u.2, max_eq_right hb_u.1]
        have hclamp_lip : ∀ A B : ℝ,
            |max 0 (min 1 A) - max 0 (min 1 B)| ≤ |A - B| := fun A B ↦ by
          have hlip := ((LipschitzWith.id.const_min (1 : ℝ)).const_max 0).dist_le_mul A B
          simpa [Real.dist_eq] using hlip
        dsimp only [ρ_raw]
        rw [ite_eq_left hcond]
        calc |eulerianDensity (φ k) (x (φ k)) p.1 p.2 - max 0 (min 1 (Real.exp p.1 * G p))|
            ≤ |Real.exp p.1 * (Real.exp (-p.1) * u_seq k p) - Real.exp p.1 * G p| := by
              conv_lhs => rw [hclamp_u]
              exact hclamp_lip _ _
          _ = Real.exp p.1 * |Real.exp (-p.1) * u_seq k p - G p| := by
              rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
          _ ≤ Real.exp T * |Real.exp (-p.1) * u_seq k p - G p| :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hp.1.2) (abs_nonneg _)
      · have hnot_cond : ¬ (0 ≤ p.1 ∧ p.2 ∈ Icc a₀ (b₀ + p.1 * vmax v)) := fun h ↦ hmem h.2
        dsimp only [ρ_raw]
        rw [ite_eq_right hnot_cond, heul_out k p.1 hp.1.1 p.1 ⟨hp.1.1, le_rfl⟩ p.2 hmem,
          sub_self, abs_zero]
        positivity
    calc ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
          |eulerianDensity (φ k) (x (φ k)) p.1 p.2 - ρ_raw p.1 p.2|
        ≤ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
            Real.exp T * |Real.exp (-p.1) * u_seq k p - G p| :=
          setIntegral_mono_on hint_lhs
            ((hint_VG.const_mul (Real.exp T)).mono_measure (Measure.restrict_mono hsub_T le_rfl))
            (measurableSet_Icc.prod MeasurableSet.univ) hpt_T
      _ ≤ ∫ p, Real.exp T * |Real.exp (-p.1) * u_seq k p - G p| ∂μpos :=
          setIntegral_le_integral (s := Icc 0 T ×ˢ (univ : Set ℝ))
            (hint_VG.const_mul (Real.exp T)) (Eventually.of_forall fun _ ↦ by positivity)
          |>.trans_eq' (by rw [Measure.restrict_restrict_of_subset hsub_T])
  -- Normalize mass to 1 on the null set of times where `∫ ξ, ρ_raw t ξ ≠ 1`
  let m_raw : ℝ → ℝ := fun t ↦ ∫ y, ρ_raw t y
  have hm_raw_meas : Measurable m_raw :=
    hρ_raw_meas.stronglyMeasurable.integral_prod_right.measurable
  let ρ_lim : ℝ → ℝ → ℝ := fun t ξ ↦
    if m_raw t = 1 then ρ_raw t ξ else indicator (Icc a₀ (a₀ + 1)) (fun _ ↦ 1) ξ
  have hρ_lim_meas : Measurable (Function.uncurry ρ_lim) := by
    have hset_m : MeasurableSet {p : ℝ × ℝ | m_raw p.1 = 1} :=
      (measurableSet_singleton 1).preimage (hm_raw_meas.comp measurable_fst)
    exact Measurable.ite hset_m hρ_raw_meas
      (measurable_const.indicator (measurableSet_Icc.preimage measurable_snd))
  have hρ_lim_bds : ∀ t ξ, ρ_lim t ξ ∈ Icc (0 : ℝ) 1 := fun t ξ ↦ by
    dsimp only [ρ_lim]
    split_ifs
    · exact hρ_raw_bds t ξ
    · by_cases hξ : ξ ∈ Icc a₀ (a₀ + 1)
      · rw [indicator_of_mem hξ]; exact ⟨zero_le_one, le_rfl⟩
      · rw [indicator_of_notMem hξ]; exact ⟨le_rfl, zero_le_one⟩
  have hρ_lim_mass : ∀ t, ∫ ξ, ρ_lim t ξ = 1 := fun t ↦ by
    dsimp only [ρ_lim]
    by_cases hm : m_raw t = 1
    · simp only [hm, ↓reduceIte]; exact hm
    · simp only [hm, ↓reduceIte]
      rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
        add_sub_cancel_left, max_eq_left zero_le_one, smul_eq_mul, mul_one]
  have hρ_lim_out : ∀ T ≥ 0, ∀ t ∈ Icc 0 T, ∀ ξ ∉ Icc a₀ (max (a₀ + 1) (b₀ + T * vmax v)),
      ρ_lim t ξ = 0 := fun T _ t ht ξ hξ ↦ by
    dsimp only [ρ_lim]
    split_ifs
    · refine hρ_raw_out t ht.1 ξ fun hm2 ↦ hξ ⟨hm2.1, ?_⟩
      exact (by linarith [hm2.2, mul_le_mul_of_nonneg_right ht.2 hv1.vmax_pos.le] :
        ξ ≤ b₀ + T * vmax v).trans (le_max_right _ _)
    · exact indicator_of_notMem (f := fun _ : ℝ ↦ (1 : ℝ))
        (fun hm1 : ξ ∈ Icc a₀ (a₀ + 1) ↦ hξ ⟨hm1.1, hm1.2.trans (le_max_left _ _)⟩)
  have hm_ae_one : ∀ T ≥ 0, ∀ᵐ t ∂volume.restrict (Icc 0 T), m_raw t = 1 := fun T hT ↦ by
    have hρ_raw_int : ∀ t ∈ Icc 0 T, Integrable (ρ_raw t) volume := fun t ht ↦ by
      refine ((integrableOn_const (C := (1 : ℝ))
        (isCompact_Icc (a := a₀) (b := b₀ + T * vmax v)).measure_lt_top.ne)
        |>.integrable_indicator measurableSet_Icc).mono'
        (hρ_raw_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (hρ_raw_bds t ξ).1]
      by_cases hξ : ξ ∈ Icc a₀ (b₀ + T * vmax v)
      · rw [indicator_of_mem hξ]; exact (hρ_raw_bds t ξ).2
      · rw [indicator_of_notMem hξ, hρ_raw_out t ht.1 ξ fun hm ↦ hξ ⟨hm.1,
          by linarith [hm.2, mul_le_mul_of_nonneg_right ht.2 hv1.vmax_pos.le]⟩]
    have hm_int : IntegrableOn (fun t ↦ |1 - m_raw t|) (Icc 0 T) volume := by
      refine Integrable.mono' (integrableOn_const (C := 1 + (b₀ + T * vmax v - a₀))
        (isCompact_Icc (a := (0 : ℝ)) (b := T)).measure_lt_top.ne)
        ((continuous_abs.measurable.comp
          (measurable_const.sub hm_raw_meas)).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hm_nn : 0 ≤ m_raw t := integral_nonneg fun ξ ↦ (hρ_raw_bds t ξ).1
      have hm_le : m_raw t ≤ max 0 (b₀ + T * vmax v - a₀) := by
        dsimp only [m_raw]
        have hcompl0 : ∀ ξ ∉ Icc a₀ (b₀ + T * vmax v), ρ_raw t ξ = 0 := fun ξ hξ ↦
          hρ_raw_out t ht.1 ξ fun hm ↦ hξ ⟨hm.1,
            by linarith [hm.2, mul_le_mul_of_nonneg_right ht.2 hv1.vmax_pos.le]⟩
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl0]
        exact (setIntegral_mono_on (hρ_raw_int t ht).integrableOn
          (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
          fun ξ _ ↦ (hρ_raw_bds t ξ).2).trans_eq
          (by rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul, mul_one, max_comm])
      have hba_nn : 0 ≤ b₀ + T * vmax v - a₀ := by
        linarith [ha₀_le_b₀, mul_nonneg hT hv1.vmax_pos.le]
      rw [max_eq_right hba_nn] at hm_le
      have htri := abs_sub_le (1 : ℝ) 0 (m_raw t)
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg zero_le_one, abs_of_nonneg hm_nn] at htri
      linarith
    have hint_le_k : ∀ k : ℕ, (∫ t in Icc 0 T, |1 - m_raw t|) ≤
        ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
          |eulerianDensity (φ k) (x (φ k)) p.1 p.2 - ρ_raw p.1 p.2| := fun k ↦ by
      have hprod_k : IntegrableOn (fun p : ℝ × ℝ ↦
          |eulerianDensity (φ k) (x (φ k)) p.1 p.2 - ρ_raw p.1 p.2|)
          (Icc 0 T ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]; exact hρ_raw_diff_int T hT k
      rw [Measure.volume_eq_prod, setIntegral_prod _ hprod_k]
      refine setIntegral_mono_on hm_int (integrableOn_slice_of_prod_univ hprod_k)
        measurableSet_Icc fun t ht ↦ ?_
      rw [setIntegral_univ, ← integral_eulerianDensity_eq_one (hφ_pos k)
        ((hx _ (hφ_pos k)).strictMono ht.1)]
      dsimp only [m_raw]
      rw [← integral_sub (integrable_eulerianDensity _ _ t) (hρ_raw_int t ht)]
      exact abs_integral_le_integral_abs
    have hzero : ∫ t in Icc 0 T, |1 - m_raw t| = 0 :=
      le_antisymm (ge_of_tendsto' (hρ_raw_conv T hT) hint_le_k)
        (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hm_int).mp hzero
    filter_upwards [hae0] with t ht
    linarith [abs_eq_zero.mp ht]
  have hρ_lim_ae : ∀ T ≥ 0,
      Function.uncurry ρ_lim =ᵐ[volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))]
        Function.uncurry ρ_raw := fun T hT ↦ by
    have hmp : QuasiMeasurePreserving (Prod.fst : ℝ × ℝ → ℝ)
        (volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))) (volume.restrict (Icc 0 T)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      exact Measure.quasiMeasurePreserving_fst
    filter_upwards [hmp.ae (hm_ae_one T hT)] with p hp
    dsimp only [Function.uncurry, ρ_lim]
    exact ite_eq_left hp
  have hρ_lim_conv : ∀ T ≥ 0, Tendsto (fun k ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
      |eulerianDensity (φ k) (x (φ k)) p.1 p.2 - ρ_lim p.1 p.2|) atTop (𝓝 0) := fun T hT ↦ by
    refine (hρ_raw_conv T hT).congr fun k ↦ integral_congr_ae
      ((hρ_lim_ae T hT).mono fun p hp ↦ ?_)
    dsimp only [Function.uncurry] at hp ⊢; rw [hp]
  refine ⟨τ, ρ_lim, hτ_mono, hρ_lim_meas, hρ_lim_bds, hρ_lim_mass, hρ_lim_out, hρ_lim_conv, ?_⟩
  rw [tendstoL1LocSpaceTime_iff]
  intro T hT Kc _hKc
  have hsub_Kc : Icc 0 T ×ˢ Kc ⊆ Icc 0 T ×ˢ (univ : Set ℝ) := prod_mono le_rfl (subset_univ _)
  have heLp_le : ∀ k : ℕ,
      eLpNorm (fun p : ℝ × ℝ ↦ eulerianDensity (φ k) (x (φ k)) p.1 p.2 - ρ_lim p.1 p.2) 1
        (volume.restrict (Icc 0 T ×ˢ Kc)) ≤
      ENNReal.ofReal (∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
        |eulerianDensity (φ k) (x (φ k)) p.1 p.2 - ρ_lim p.1 p.2|) := fun k ↦ by
    have hm_k : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ eulerianDensity (φ k) (x (φ k)) p.1 p.2 - ρ_lim p.1 p.2)
        (volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))) :=
      ((hu_meas k).sub hρ_lim_meas).aestronglyMeasurable.restrict.congr
        ((ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun p hp ↦ by
          dsimp only [Pi.sub_apply, Function.uncurry]; rw [hu_eq k p hp.1.1])
    have hint_k : IntegrableOn
        (fun p : ℝ × ℝ ↦ |eulerianDensity (φ k) (x (φ k)) p.1 p.2 - ρ_lim p.1 p.2|)
        (Icc 0 T ×ˢ (univ : Set ℝ)) volume := by
      refine integrableOn_bdd_rect (a := a₀) (b := max (a₀ + 1) (b₀ + T * vmax v)) (C := 1)
        hm_k.norm (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)
      · rw [Real.norm_of_nonneg (abs_nonneg _)]
        have h1 := eulerianDensity_mem_Icc (hφ_pos k)
          ((isInitialVehicleConfig_iff _ _).mpr ((hx (φ k) (hφ_pos k)).gap_ge hp.1.1)) p.2
        have h2 := hρ_lim_bds p.1 p.2
        exact abs_sub_le_iff.mpr ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h1.1]⟩
      · have hnot_b : p.2 ∉ Icc a₀ (b₀ + T * vmax v) :=
          fun hm : p.2 ∈ Icc a₀ (b₀ + T * vmax v) ↦ hnot ⟨hm.1, hm.2.trans (le_max_right _ _)⟩
        rw [heul_out k T hT p.1 hp.1 p.2 hnot_b, hρ_lim_out T hT p.1 hp.1 p.2 hnot,
          sub_self, abs_zero]
    exact (eLpNorm_mono_measure
      (fun p : ℝ × ℝ ↦ eulerianDensity (φ k) (x (φ k)) p.1 p.2 - ρ_lim p.1 p.2)
      (Measure.restrict_mono hsub_Kc (le_rfl : (volume : Measure (ℝ × ℝ)) ≤ volume))).trans_eq
      (eLpNorm_one_eq_ofReal_integral_abs hm_k hint_k)
  have hofReal_lim : Tendsto (fun k ↦ ENNReal.ofReal
      (∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
        |eulerianDensity (φ k) (x (φ k)) p.1 p.2 - ρ_lim p.1 p.2|)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hρ_lim_conv T hT)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal_lim
    (fun _ ↦ bot_le) heLp_le

/-! ### Section 3: Discrete Weak LWR Consistency and Passage to `IsLWRWeakSolution` (Step 2A) -/

private lemma deriv_fst_eq_fderiv_real {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun s ↦ φ (s, p.2)) p.1 = fderiv ℝ φ p (1, 0) := by
  have harg : HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 := by
    simpa using ((hasFDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2).hasFDerivAt).hasDerivAt
  exact ((h1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 harg).deriv

private lemma deriv_snd_eq_fderiv_real {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun y ↦ φ (p.1, y)) p.2 = fderiv ℝ φ p (0, 1) := by
  have harg : HasDerivAt (fun y : ℝ ↦ (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 := by
    simpa using ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk (hasFDerivAt_id p.2)).hasDerivAt
  exact ((h1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 harg).deriv

private lemma exists_lip_and_bound_of_contDiff_one {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) {R : ℝ}
    (hvan : ∀ p : ℝ × ℝ, R < ‖p‖ → g p = 0) :
    ∃ K : ℝ≥0, LipschitzWith K g ∧ ∀ p : ℝ × ℝ, |g p| ≤ K := by
  let R' : ℝ := max R 0 + 1
  have hvan_fd : ∀ p : ℝ × ℝ, R' ≤ ‖p‖ → fderiv ℝ g p = 0 := fun p hp ↦ by
    have hgt : R < ‖p‖ := by dsimp only [R'] at hp; linarith [le_max_left R 0]
    have hev : g =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt) fun q hq ↦ hvan q hq
    exact ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hev).fderiv
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R').exists_bound_of_continuousOn
    (hg.continuous.norm.max (hg.continuous_fderiv one_ne_zero).norm).continuousOn
  let K : ℝ≥0 := ⟨max B 0, le_max_right B 0⟩
  have hb : ∀ p : ℝ × ℝ, |g p| ≤ K ∧ ‖fderiv ℝ g p‖ ≤ K := fun p ↦ by
    rcases le_or_gt ‖p‖ R' with hle | hgt
    · have hp_mem : p ∈ Metric.closedBall (0 : ℝ × ℝ) R' := by simpa [Metric.mem_closedBall]
      have hBp := hB p hp_mem
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_of_le_left (norm_nonneg _)), Real.norm_eq_abs]
        at hBp
      exact ⟨(le_max_left _ _).trans (hBp.trans (le_max_left B 0)),
        (le_max_right _ _).trans (hBp.trans (le_max_left B 0))⟩
    · rw [hvan p (by dsimp only [R'] at hgt; linarith [le_max_left R 0]), hvan_fd p hgt.le,
        abs_zero, norm_zero]
      exact ⟨K.coe_nonneg, K.coe_nonneg⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun p q ↦ ?_, fun p ↦ (hb p).1⟩
  simpa only [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := univ) (fun z _ ↦ hg.differentiable one_ne_zero z) (fun z _ ↦ (hb z).2)
    convex_univ trivial trivial

/-- Uniform $C^2$ Lipschitz, supremum, and support bounds for a smooth compactly supported
space-time test function $\varphi \in C_c^\infty(\mathbb{R}^2)$. -/
theorem spacetimeTest_c2_bounds {φ : ℝ × ℝ → ℝ} (hφ : ScalarConservation.IsSpacetimeTest φ) :
    ∃ (T : ℝ) (M : ℝ≥0), 1 ≤ T ∧
      LipschitzWith M φ ∧
      LipschitzWith M (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) ∧
      LipschitzWith M (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) ∧
      (∀ p : ℝ × ℝ, |φ p| ≤ M ∧
        |deriv (fun s ↦ φ (s, p.2)) p.1| ≤ M ∧
        |deriv (fun y ↦ φ (p.1, y)) p.2| ≤ M) ∧
      (∀ p : ℝ × ℝ, T ≤ |p.1| ∨ T ≤ |p.2| →
        φ p = 0 ∧ deriv (fun s ↦ φ (s, p.2)) p.1 = 0 ∧ deriv (fun y ↦ φ (p.1, y)) p.2 = 0) := by
  have hcd := hφ.contDiff
  have h1 : ContDiff ℝ 1 φ := hcd.of_le (by simp)
  obtain ⟨R₀, hR₀⟩ := hφ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R : ℝ := max R₀ 0
  have hvan_φ : ∀ p : ℝ × ℝ, R < ‖p‖ → φ p = 0 := fun p hp ↦
    eq_zero_of_notMem_tsupport fun hm ↦ by
      have hb := hR₀ hm; rw [Metric.mem_closedBall, dist_zero_right] at hb
      dsimp only [R] at hp; linarith [le_max_left R₀ 0]
  have hvan_fd : ∀ p : ℝ × ℝ, R + 1 / 2 < ‖p‖ → fderiv ℝ φ p = 0 := fun p hp ↦ by
    have hgt : R < ‖p‖ := by linarith
    have hev : φ =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt) fun q hq ↦ hvan_φ q hq
    exact ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hev).fderiv
  have hdt_eq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) =
      fun p ↦ fderiv ℝ φ p (1, 0) := funext (deriv_fst_eq_fderiv_real h1)
  have hdx_eq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) =
      fun p ↦ fderiv ℝ φ p (0, 1) := funext (deriv_snd_eq_fderiv_real h1)
  have hdt_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
    rw [hdt_eq]; exact (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0))).of_le
      (by simp)
  have hdx_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) := by
    rw [hdx_eq]; exact (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (0, 1))).of_le
      (by simp)
  obtain ⟨K₀, hl₀, hb₀⟩ := exists_lip_and_bound_of_contDiff_one h1 hvan_φ
  obtain ⟨K₁, hl₁, hb₁⟩ := exists_lip_and_bound_of_contDiff_one hdt_cd (R := R + 1 / 2)
    fun p hp ↦ by rw [deriv_fst_eq_fderiv_real h1, hvan_fd p hp]; rfl
  obtain ⟨K₂, hl₂, hb₂⟩ := exists_lip_and_bound_of_contDiff_one hdx_cd (R := R + 1 / 2)
    fun p hp ↦ by rw [deriv_snd_eq_fderiv_real h1, hvan_fd p hp]; rfl
  let M : ℝ≥0 := max K₀ (max K₁ K₂)
  refine ⟨R + 1, M, by dsimp only [R]; linarith [le_max_right R₀ 0],
    hl₀.weaken (le_max_left _ _), hl₁.weaken ((le_max_left _ _).trans (le_max_right _ _)),
    hl₂.weaken ((le_max_right _ _).trans (le_max_right _ _)),
    fun p ↦ ⟨(hb₀ p).trans (le_max_left _ _),
      (hb₁ p).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hb₂ p).trans ((le_max_right _ _).trans (le_max_right _ _))⟩, fun p hp ↦ ?_⟩
  have hnorm : R + 1 ≤ ‖p‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact hp.elim (fun h ↦ h.trans (le_max_left _ _)) (fun h ↦ h.trans (le_max_right _ _))
  rw [deriv_fst_eq_fderiv_real h1, deriv_snd_eq_fderiv_real h1, hvan_fd p (by linarith)]
  exact ⟨hvan_φ p (by linarith), rfl, rfl⟩

/-- Cellwise decomposition of $\int_{\mathbb{R}} H(\rho^{E,N}(t, \xi)) \psi(\xi)\,d\xi$ for any
function $H : \mathbb{R} \to \mathbb{R}$ vanishing at $0$. -/
theorem integral_zero_norm_eulerianDensity_mul {N : ℕ} {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ}
    (hmono : StrictMono (x t)) {H : ℝ → ℝ} (hH0 : H 0 = 0) {ψ : ℝ → ℝ}
    (hψ : Integrable ψ volume) :
    (∫ ξ : ℝ, H (eulerianDensity N x t ξ) * ψ ξ) =
      ∑ j : Fin N, H (discreteDensity N x t j) *
        ∫ ξ in Ico (x t j.castSucc) (x t j.succ), ψ ξ := by
  have hfn : (fun ξ ↦ H (eulerianDensity N x t ξ) * ψ ξ) = fun ξ ↦
      ∑ j : Fin N, indicator (Ico (x t j.castSucc) (x t j.succ))
        (fun y : ℝ ↦ H (discreteDensity N x t j) * ψ y) ξ := funext fun ξ ↦ by
    by_cases hmem : ∃ j : Fin N, ξ ∈ Ico (x t j.castSucc) (x t j.succ)
    · obtain ⟨j, hj⟩ := hmem
      rw [eulerianDensity_of_mem_Ico hmono hj, Finset.sum_eq_single j]
      · exact (indicator_of_mem hj
          (f := fun y : ℝ ↦ H (discreteDensity N x t j) * ψ y)).symm
      · intro k _ hkj
        refine indicator_of_notMem (fun hk ↦ ?_)
          (fun y : ℝ ↦ H (discreteDensity N x t k) * ψ y)
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · linarith [hmono.monotone (Fin.succ_le_castSucc_iff.mpr hlt), hk.2, hj.1]
        · linarith [hmono.monotone (Fin.succ_le_castSucc_iff.mpr hgt), hj.2, hk.1]
      · exact fun h ↦ absurd (Finset.mem_univ j) h
    · push Not at hmem
      have h0 : eulerianDensity N x t ξ = 0 := by
        rw [eulerianDensity_apply]
        exact Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hmem j) _
      rw [h0, hH0, zero_mul]
      exact (Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hmem j)
        (fun y : ℝ ↦ H (discreteDensity N x t j) * ψ y)).symm
  rw [hfn, integral_finsetSum Finset.univ fun j _ ↦
    ((hψ.const_mul _).integrableOn.integrable_indicator measurableSet_Ico)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator measurableSet_Ico, integral_const_mul]

end Papers.arxiv_2403_11526
