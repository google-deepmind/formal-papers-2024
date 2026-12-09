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
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.Analysis.Convex.Uniform.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fractional Caputo-Derivative Orlicz Space

This module formalizes Section 3 (`sec3`) of Kasmi, Azroul, and Shimi (`arXiv:2408.01842v1`):
the weak left-sided Caputo fractional derivative of order $\alpha \in (0, 1)$ on $\Lambda = [0, T]$
with initial trace subtraction `HasWeakCaputoDerivWithInit` / `HasWeakCaputoDeriv`,
the fractional Caputo-derivative Orlicz space $\mathcal{O}^{\alpha, G}(\Lambda, \mathbb{R})$,
the homogeneous zero-trace subspace $\mathcal{O}_0^{\alpha, G}(\Lambda, \mathbb{R})$, and their
fundamental functional-analytic properties.

## Main declarations
- `Papers.arxiv_2408_01842.HasWeakCaputoDerivWithInit` and
  `Papers.arxiv_2408_01842.HasWeakCaputoDeriv`: weak left-sided Caputo derivative relation
  against $C^1([0, T])$ test functions vanishing at `T`, with explicit initial-trace
  subtraction, uniqueness (`HasWeakCaputoDerivWithInit.unique`), and consistency with classical
  Caputo derivatives on all $C^1([0, T])$ functions (`HasWeakCaputoDerivWithInit.of_contDiffOn`
  with trace `v 0`).
- `Papers.arxiv_2408_01842.caputoInitTrace`: continuous linear functional recovering the initial
  trace `c` from `(v, w)`.
- `Papers.arxiv_2408_01842.caputoOrliczSubmodule` and
  `Papers.arxiv_2408_01842.CaputoOrliczSpace`: closed graph submodule
  $\mathcal{O}^{\alpha, G}(\Lambda, \mathbb{R})$ inside the $\ell^2$ product of two copies of
  `OrliczSpace ℝ G (intervalMeasure T)`, with seminorm `caputoSemiNorm`, paper $\ell^1$ sum norm
  `caputoAddNorm`, and modulars `caputoModular`, `caputoZeroModular`.
- `Papers.arxiv_2408_01842.caputoOrliczConst` and
  `Papers.arxiv_2408_01842.nonempty_caputoOrliczSpace`: constant functions `x ↦ C` in
  `CaputoOrliczSpace` with Caputo derivative `0` and initial trace `C` (Remark 3.1).
- `Papers.arxiv_2408_01842.completeSpace_caputoOrliczSpace`: Banach space completeness
  (Theorem 3.1).
- `Papers.arxiv_2408_01842.separableSpace_caputoOrliczSpace`,
  `Papers.arxiv_2408_01842.uniformConvexSpace_caputoOrliczSpace`, and
  `Papers.arxiv_2408_01842.surjective_inclusionInDoubleDual_caputoOrliczSpace`: separability,
  uniform convexity, and reflexivity via the Milman–Pettis theorem (Lemma 3.1).
- `Papers.arxiv_2408_01842.caputoZeroModular_bounds_of_one_lt` and
  `Papers.arxiv_2408_01842.caputoZeroModular_bounds_of_lt_one`: modular-seminorm
  inequalities under `HasScalingBounds` (Proposition 3.1, equations `(3.5)`–`(3.6)`).
- `Papers.arxiv_2408_01842.CaputoOrliczZeroSpace`,
  `Papers.arxiv_2408_01842.CaputoOrliczZeroSpace.hasWeakCaputoDerivWithInit_zero`, and
  `Papers.arxiv_2408_01842.nontrivial_caputoOrliczZeroSpace`: closure of compactly supported
  smooth test functions, vanishing initial trace `c = 0`, and non-triviality via smooth bumps.

## Source correspondence
- `main.tex` (`sec3`, lines 265–406): equations `(3.1)`–`(3.12)`,
  Remark 3.1, Theorem 3.1, Lemma 3.1, and Proposition 3.1.

## Formalization notes
- In Lemma 3.1 (`main.tex` line 326), the $\ell^1$ product norm `caputoAddNorm` on
  $L^G(\Lambda) \times L^G(\Lambda)$ is claimed to be uniformly convex (disproved in
  `not_uniformConvexSpace_withLp_one_orlicz_prod` in `UniformConvexity.lean`).
  We equip `CaputoOrliczSpace` with the equivalent $\ell^2$ product norm of
  `WithLp 2 (OrliczSpace ℝ G (intervalMeasure T) × OrliczSpace ℝ G (intervalMeasure T))`,
  which preserves uniform convexity and reflexivity while remaining bi-Lipschitz equivalent to
  `caputoAddNorm`.
- In Remark 3.1 (`main.tex` lines 280–287), the proof illustrates non-emptiness with $G(x) = e^x$,
  which is not an $N$-function ($e^0 = 1 \neq 0$; see `not_isNFunction_exp` in
  `ModularNormAndErrata.lean`); for any genuine $N$-function $G$, every constant function
  $v(x) = C$ belongs to `CaputoOrliczSpace` with weak Caputo derivative `0` (`caputoOrliczConst`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2408_01842

section Helpers

private lemma integral_intervalMeasure_eq_Ioc {T : ℝ} (f : ℝ → ℝ) :
    ∫ x, f x ∂(intervalMeasure T) = ∫ x in Ioc 0 T, f x := by
  rw [intervalMeasure_def]

private lemma coeFn_zero_Ioc {T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)] :
    ((0 : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] 0 := by
  have h := OrliczSpace.coeFn_zero (E := ℝ) (Φ := G) (μ := intervalMeasure T)
  convert h using 1; exact congrArg ae (intervalMeasure_def T).symm

private lemma coeFn_add_Ioc {T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (a b : OrliczSpace ℝ G (intervalMeasure T)) :
    ((a + b : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)]
      (a : ℝ → ℝ) + (b : ℝ → ℝ) := by
  have h := OrliczSpace.coeFn_add a b
  convert h using 1; exact congrArg ae (intervalMeasure_def T).symm

private lemma coeFn_sub_Ioc {T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (a b : OrliczSpace ℝ G (intervalMeasure T)) :
    ((a - b : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)]
      (a : ℝ → ℝ) - (b : ℝ → ℝ) := by
  have h := OrliczSpace.coeFn_sub a b
  convert h using 1; exact congrArg ae (intervalMeasure_def T).symm

private lemma coeFn_smul_Ioc {T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (c : ℝ) (a : OrliczSpace ℝ G (intervalMeasure T)) :
    ((c • a : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)]
      c • (a : ℝ → ℝ) := by
  have h := OrliczSpace.coeFn_smul c a
  convert h using 1; exact congrArg ae (intervalMeasure_def T).symm

private lemma coeFn_toOrliczSpace_Ioc {T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    {f : ℝ → ℝ} (hf : MemOrlicz (toYoungFunction G) f (intervalMeasure T)) :
    (hf.toOrliczSpace f : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] f := by
  have h := OrliczSpace.coeFn_toOrliczSpace hf
  convert h using 1; exact congrArg ae (intervalMeasure_def T).symm

private lemma integrableOn_coeFn_Ioc {T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (u : OrliczSpace ℝ G (intervalMeasure T)) :
    IntegrableOn (u : ℝ → ℝ) (Ioc 0 T) volume := by
  have h := OrliczSpace.integrableOn_of_measure_ne_top (s := Ioc 0 T) u measurableSet_Ioc
    (by rw [intervalMeasure_def, Measure.restrict_apply' measurableSet_Ioc]; simp)
  have h1 : IntegrableOn (u : ℝ → ℝ) (Ioc 0 T) (volume.restrict (Ioc 0 T)) := by
    convert h using 1; exact intervalMeasure_def T
  rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc, inter_self] at h1
  exact h1

private lemma memOrlicz_of_bdd_Ioc {T M : ℝ} {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] (f : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioc 0 T)))
    (hf_bdd : ∀ t ∈ Ioc 0 T, |f t| ≤ M) :
    MemOrlicz (toYoungFunction Φ) f (intervalMeasure T) := by
  have h1 := memOrlicz_of_bdd_support (Φ := Φ) (μ := intervalMeasure T)
    (g := (Ioc 0 T).indicator f) (hf_meas.indicator measurableSet_Ioc) measurableSet_Ioc
    (by rw [intervalMeasure_def, Measure.restrict_apply' measurableSet_Ioc]; simp)
    (abs_nonneg M)
    (fun x ↦ by
      by_cases hx : x ∈ Ioc 0 T
      · simp only [hx, indicator_of_mem, Real.norm_eq_abs]
        exact (hf_bdd x hx).trans (le_abs_self M)
      · simp [hx])
    (fun x hx ↦ indicator_of_notMem hx _)
  refine h1.congr_ae ?_
  rw [intervalMeasure_def]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simp [hx]

private lemma integrableOn_mul_of_bdd_Ioc {T M : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (u : OrliczSpace ℝ G (intervalMeasure T)) {ψ : ℝ → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 T)))
    (hψ_bdd : ∀ t ∈ Ioc 0 T, |ψ t| ≤ M) :
    IntegrableOn (fun t ↦ (u : ℝ → ℝ) t * ψ t) (Ioc 0 T) volume := by
  refine ((integrableOn_coeFn_Ioc u).norm.const_mul (max M 0)).mono'
    ((OrliczSpace.stronglyMeasurable u).aestronglyMeasurable.mul hψ_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hψ_bdd t ht).trans (le_max_left M 0)) (abs_nonneg _)

/-- Continuity of `caputoDerivRight α T φ` on `[0, T]` when `α < 1` and `φ ∈ C^1([0, T])`. -/
theorem continuousOn_caputoDerivRight_Icc {α T : ℝ} (hα1 : α < 1) (hT : 0 ≤ T)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc 0 T)) :
    ContinuousOn (caputoDerivRight α T φ) (Icc 0 T) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp only [Icc_self, continuousOn_singleton]
  · let ψ : ℝ → ℝ := fun u ↦ φ (0 + T - u)
    have hψ_cd : ContDiffOn ℝ 1 ψ (Icc 0 T) :=
      hφ.comp (contDiff_const.sub contDiff_id).contDiffOn fun u hu ↦
        ⟨by linarith [hu.2], by linarith [hu.1]⟩
    let dψ : ℝ → ℝ := derivWithin ψ (Icc 0 T)
    have hdψ_cont : ContinuousOn dψ (Icc 0 T) :=
      hψ_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hT_pos) le_rfl
    have hcont_left : ContinuousOn (caputoDerivLeft α 0 ψ) (Icc 0 T) := by
      have h1 : ContinuousOn (riemannLiouvilleIntegral (1 - α) 0 dψ) (Icc 0 T) :=
        continuousOn_riemannLiouvilleIntegral (α := 1 - α) (a := 0) (b := T) (by linarith) hT
          hdψ_cont
      refine h1.congr fun x hx ↦ ?_
      rw [caputoDerivLeft_def, caputoDeriv_def]
      refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
      exact (derivWithin_of_mem_nhds (f := ψ) (s := Icc 0 T)
        (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))).symm
    have heq : EqOn (caputoDerivRight α T φ)
        (fun x ↦ caputoDerivLeft α 0 ψ (0 + T - x)) (Icc 0 T) := by
      intro x _
      rw [caputoDerivRight_def, caputoDerivLeft_def,
        caputoDerivRightOrder_eq_left_comp_sub 1 α 0 T φ x, caputoDerivOrder_one]
    refine (hcont_left.comp (continuous_const.sub continuous_id).continuousOn ?_).congr heq
    intro x hx; dsimp only [Pi.sub_apply, id_eq]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma integrableOn_caputoDerivRight_Ioc {α T : ℝ} (hα1 : α < 1)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc 0 T)) :
    IntegrableOn (caputoDerivRight α T φ) (Ioc 0 T) volume := by
  by_cases hT : 0 ≤ T
  · exact (continuousOn_caputoDerivRight_Icc hα1 hT hφ).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  · push Not at hT; rw [Ioc_eq_empty (by linarith)]; exact integrableOn_empty

private lemma integrableOn_mul_caputoDerivRight {α T : ℝ} (hα1 : α < 1)
    {G : ℝ → ℝ} [Fact (IsNFunction G)] (u : OrliczSpace ℝ G (intervalMeasure T))
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc 0 T)) :
    IntegrableOn (fun t ↦ (u : ℝ → ℝ) t * caputoDerivRight α T φ t) (Ioc 0 T) volume := by
  by_cases hT : 0 ≤ T
  · have hcont := continuousOn_caputoDerivRight_Icc hα1 hT hφ
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact integrableOn_mul_of_bdd_Ioc u
      ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using hM t (Ioc_subset_Icc_self ht))
  · push Not at hT; rw [Ioc_eq_empty (by linarith)]; exact integrableOn_empty

private lemma integrableOn_mul_testFun {T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (u : OrliczSpace ℝ G (intervalMeasure T))
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    IntegrableOn (fun t ↦ (u : ℝ → ℝ) t * φ t) (Ioc 0 T) volume := by
  obtain ⟨M, hM⟩ := hφ_supp.exists_bound_of_continuous hφ_cd.continuous
  exact integrableOn_mul_of_bdd_Ioc u hφ_cd.continuous.aestronglyMeasurable
    (fun t _ ↦ by simpa [Real.norm_eq_abs] using hM t)

end Helpers

section WeakCaputoDerivative

/-- Weak left-sided Caputo fractional derivative of order `α` on `(0, T)` with explicit initial
trace `c` (`main.tex` eq. `(3.1)`): `w` is the weak Caputo derivative of `v` with initial trace `c`
if for every `φ ∈ C^1([0, T])` with `φ T = 0`,
`∫ t in Ioc 0 T, (v t - c) * ({}^C D_{T-}^α φ) t = ∫ t in Ioc 0 T, w t * φ t`. -/
def HasWeakCaputoDerivWithInit (α T c : ℝ) {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v w : OrliczSpace ℝ G (intervalMeasure T)) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiffOn ℝ 1 φ (Icc 0 T) → φ T = 0 →
    ∫ t in Ioc 0 T, ((v : ℝ → ℝ) t - c) * caputoDerivRight α T φ t =
      ∫ t in Ioc 0 T, (w : ℝ → ℝ) t * φ t

/-- Weak left-sided Caputo fractional derivative of order `α` on `(0, T)` (`main.tex` eq. `(3.1)`):
there exists a scalar initial trace `c : ℝ` such that `HasWeakCaputoDerivWithInit α T c v w`. -/
def HasWeakCaputoDeriv (α T : ℝ) {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v w : OrliczSpace ℝ G (intervalMeasure T)) : Prop :=
  ∃ c : ℝ, HasWeakCaputoDerivWithInit α T c v w

theorem hasWeakCaputoDerivWithInit_iff {α T c : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    {v w : OrliczSpace ℝ G (intervalMeasure T)} :
    HasWeakCaputoDerivWithInit α T c v w ↔
      ∀ φ : ℝ → ℝ, ContDiffOn ℝ 1 φ (Icc 0 T) → φ T = 0 →
        ∫ t in Ioc 0 T, ((v : ℝ → ℝ) t - c) * caputoDerivRight α T φ t =
          ∫ t in Ioc 0 T, (w : ℝ → ℝ) t * φ t := by
  rw [HasWeakCaputoDerivWithInit]

theorem hasWeakCaputoDeriv_iff {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    {v w : OrliczSpace ℝ G (intervalMeasure T)} :
    HasWeakCaputoDeriv α T v w ↔ ∃ c : ℝ, HasWeakCaputoDerivWithInit α T c v w := by
  rw [HasWeakCaputoDeriv]

/-- Uniqueness of the weak left-sided Caputo derivative for a given `(v, c)` in
`OrliczSpace ℝ G (intervalMeasure T)`. -/
theorem HasWeakCaputoDerivWithInit.unique {α T c : ℝ} {G : ℝ → ℝ}
    [Fact (IsNFunction G)] {v w₁ w₂ : OrliczSpace ℝ G (intervalMeasure T)}
    (h₁ : HasWeakCaputoDerivWithInit α T c v w₁)
    (h₂ : HasWeakCaputoDerivWithInit α T c v w₂) :
    w₁ = w₂ := by
  let f : ℝ → ℝ := fun t ↦ (w₁ : ℝ → ℝ) t - (w₂ : ℝ → ℝ) t
  have hae_ioo : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → f t = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((integrableOn_coeFn_Ioc w₁).sub (integrableOn_coeFn_Ioc w₂)).mono_set
        Ioo_subset_Ioc_self).locallyIntegrableOn fun g hg_cd hg_supp hg_sub ↦ ?_
    have hg1 : ContDiff ℝ 1 g := hg_cd.of_le (WithTop.coe_le_coe.2 le_top)
    have hgT : g T = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ lt_irrefl T (hg_sub hm).2)
    have heq := (h₁ g hg1.contDiffOn hgT).symm.trans (h₂ g hg1.contDiffOn hgT)
    have hzero : ∫ t in (Ioc 0 T)ᶜ, g t • f t = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have hnt : t ∉ tsupport g := fun hm ↦ ht (Ioo_subset_Ioc_self (hg_sub hm))
      rw [image_eq_zero_of_notMem_tsupport hnt, zero_smul]
    rw [← integral_add_compl measurableSet_Ioc, hzero, add_zero]
    · simp_rw [smul_eq_mul, f, mul_sub, mul_comm (g _)]
      rw [integral_sub (integrableOn_mul_testFun w₁ hg1 hg_supp)
        (integrableOn_mul_testFun w₂ hg1 hg_supp)]
      linarith
    · rw [← integrableOn_univ, ← union_compl_self (Ioc 0 T)]
      refine IntegrableOn.union ?_ ?_
      · simp_rw [smul_eq_mul, f, mul_sub, mul_comm (g _)]
        exact (integrableOn_mul_testFun w₁ hg1 hg_supp).sub
          (integrableOn_mul_testFun w₂ hg1 hg_supp)
      · exact integrableOn_zero.congr_fun (fun t ht ↦ by
          have hnt : t ∉ tsupport g := fun hm ↦ ht (Ioo_subset_Ioc_self (hg_sub hm))
          rw [image_eq_zero_of_notMem_tsupport hnt, zero_smul]) measurableSet_Ioc.compl
  apply OrliczSpace.ext
  have hae : ae (intervalMeasure T) = ae (volume.restrict (Ioc 0 T)) :=
    congrArg ae (intervalMeasure_def T)
  change ∀ᶠ t in ae (intervalMeasure T), (w₁ : ℝ → ℝ) t = (w₂ : ℝ → ℝ) t
  rw [hae, ae_restrict_iff' measurableSet_Ioc]
  have hioo_ae : ∀ᵐ t ∂volume, t ∈ Ioc 0 T → t ∈ Ioo 0 T := by
    filter_upwards [Ioo_ae_eq_Ioc] with t ht hmem; exact ht.mpr hmem
  filter_upwards [hae_ioo, hioo_ae] with t ht1 ht2 hmem
  exact sub_eq_zero.mp (ht1 (ht2 hmem))

theorem HasWeakCaputoDerivWithInit.zero {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)] :
    HasWeakCaputoDerivWithInit α T 0 (0 : OrliczSpace ℝ G (intervalMeasure T)) 0 := by
  intro φ _ _
  have hl_ae : (fun t ↦ (((0 : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) t - 0) *
      caputoDerivRight α T φ t) =ᵐ[volume.restrict (Ioc 0 T)] fun _ ↦ (0 : ℝ) :=
    coeFn_zero_Ioc.mono fun t ht ↦ by dsimp only; rw [ht]; simp
  have hr_ae : (fun t ↦ ((0 : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) t * φ t) =ᵐ[
      volume.restrict (Ioc 0 T)] fun _ ↦ (0 : ℝ) :=
    coeFn_zero_Ioc.mono fun t ht ↦ by dsimp only; rw [ht]; simp
  rw [integral_congr_ae hl_ae, integral_zero, integral_congr_ae hr_ae, integral_zero]

theorem HasWeakCaputoDeriv.zero {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)] :
    HasWeakCaputoDeriv α T (0 : OrliczSpace ℝ G (intervalMeasure T)) 0 :=
  ⟨0, HasWeakCaputoDerivWithInit.zero⟩

theorem HasWeakCaputoDerivWithInit.add {α T c₁ c₂ : ℝ} (hα1 : α < 1)
    {G : ℝ → ℝ} [Fact (IsNFunction G)] {v₁ w₁ v₂ w₂ : OrliczSpace ℝ G (intervalMeasure T)}
    (h₁ : HasWeakCaputoDerivWithInit α T c₁ v₁ w₁)
    (h₂ : HasWeakCaputoDerivWithInit α T c₂ v₂ w₂) :
    HasWeakCaputoDerivWithInit α T (c₁ + c₂) (v₁ + v₂) (w₁ + w₂) := by
  intro φ hφ_cd hφT
  have hint_sub : ∀ (u : OrliczSpace ℝ G (intervalMeasure T)) (c : ℝ),
      IntegrableOn (fun t ↦ ((u : ℝ → ℝ) t - c) * caputoDerivRight α T φ t) (Ioc 0 T) volume :=
    fun u c ↦ by
      simp_rw [sub_mul]
      exact (integrableOn_mul_caputoDerivRight hα1 u hφ_cd).sub
        ((integrableOn_caputoDerivRight_Ioc hα1 hφ_cd).const_mul c)
  have hint_w : ∀ w : OrliczSpace ℝ G (intervalMeasure T),
      IntegrableOn (fun t ↦ (w : ℝ → ℝ) t * φ t) (Ioc 0 T) volume := fun w ↦ by
    by_cases hT : 0 ≤ T
    · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cd.continuousOn
      exact integrableOn_mul_of_bdd_Ioc w
        ((hφ_cd.continuousOn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (fun t ht ↦ by simpa [Real.norm_eq_abs] using hM t (Ioc_subset_Icc_self ht))
    · push Not at hT; rw [Ioc_eq_empty (by linarith)]; exact integrableOn_empty
  have hl_ae : (fun t ↦ (((v₁ + v₂ : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) t -
      (c₁ + c₂)) * caputoDerivRight α T φ t) =ᵐ[volume.restrict (Ioc 0 T)]
      fun t ↦ ((v₁ : ℝ → ℝ) t - c₁) * caputoDerivRight α T φ t +
        ((v₂ : ℝ → ℝ) t - c₂) * caputoDerivRight α T φ t :=
    (coeFn_add_Ioc v₁ v₂).mono fun t ht ↦ by dsimp only; rw [ht, Pi.add_apply]; ring
  have hr_ae : (fun t ↦ ((w₁ + w₂ : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) t * φ t) =ᵐ[
      volume.restrict (Ioc 0 T)]
      fun t ↦ (w₁ : ℝ → ℝ) t * φ t + (w₂ : ℝ → ℝ) t * φ t :=
    (coeFn_add_Ioc w₁ w₂).mono fun t ht ↦ by dsimp only; rw [ht, Pi.add_apply, add_mul]
  rw [integral_congr_ae hl_ae, integral_add (hint_sub v₁ c₁) (hint_sub v₂ c₂),
    integral_congr_ae hr_ae, integral_add (hint_w w₁) (hint_w w₂),
    h₁ φ hφ_cd hφT, h₂ φ hφ_cd hφT]

theorem HasWeakCaputoDeriv.add {α T : ℝ} (hα1 : α < 1) {G : ℝ → ℝ} [Fact (IsNFunction G)]
    {v₁ w₁ v₂ w₂ : OrliczSpace ℝ G (intervalMeasure T)}
    (h₁ : HasWeakCaputoDeriv α T v₁ w₁) (h₂ : HasWeakCaputoDeriv α T v₂ w₂) :
    HasWeakCaputoDeriv α T (v₁ + v₂) (w₁ + w₂) := by
  rcases h₁ with ⟨c₁, h₁⟩; rcases h₂ with ⟨c₂, h₂⟩
  exact ⟨c₁ + c₂, HasWeakCaputoDerivWithInit.add hα1 h₁ h₂⟩

theorem HasWeakCaputoDerivWithInit.smul {α T c₀ : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (c : ℝ) {v w : OrliczSpace ℝ G (intervalMeasure T)}
    (h : HasWeakCaputoDerivWithInit α T c₀ v w) :
    HasWeakCaputoDerivWithInit α T (c * c₀) (c • v) (c • w) := by
  intro φ hφ_cd hφT
  have hl_ae : (fun t ↦ (((c • v : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) t -
      c * c₀) * caputoDerivRight α T φ t) =ᵐ[volume.restrict (Ioc 0 T)]
      fun t ↦ c * (((v : ℝ → ℝ) t - c₀) * caputoDerivRight α T φ t) :=
    (coeFn_smul_Ioc c v).mono fun t ht ↦ by dsimp only; rw [ht, Pi.smul_apply, smul_eq_mul]; ring
  have hr_ae : (fun t ↦ ((c • w : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) t * φ t) =ᵐ[
      volume.restrict (Ioc 0 T)]
      fun t ↦ c * ((w : ℝ → ℝ) t * φ t) :=
    (coeFn_smul_Ioc c w).mono fun t ht ↦ by
      dsimp only; rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_congr_ae hl_ae, integral_const_mul,
    integral_congr_ae hr_ae, integral_const_mul, h φ hφ_cd hφT]

theorem HasWeakCaputoDeriv.smul {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (c : ℝ) {v w : OrliczSpace ℝ G (intervalMeasure T)}
    (h : HasWeakCaputoDeriv α T v w) :
    HasWeakCaputoDeriv α T (c • v) (c • w) := by
  rcases h with ⟨c₀, h⟩
  exact ⟨c * c₀, HasWeakCaputoDerivWithInit.smul c h⟩

private lemma hasDerivAt_rlIntegralRight_of_zero {α T s : ℝ} (hα1 : α < 1)
    (hs : s ∈ Ioo 0 T) {φ : ℝ → ℝ} (hφ_cd : ContDiffOn ℝ 1 φ (Icc 0 T)) (hφT : φ T = 0) :
    HasDerivAt (rlIntegralRight (1 - α) T φ) (-caputoDerivRight α T φ s) s := by
  let ψ : ℝ → ℝ := fun u ↦ φ (0 + T - u)
  have hT_pos : 0 < T := lt_trans hs.1 hs.2
  have hψ_cd : ContDiffOn ℝ 1 ψ (Icc 0 T) :=
    hφ_cd.comp (contDiff_const.sub contDiff_id).contDiffOn fun u hu ↦
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
  let dψ : ℝ → ℝ := derivWithin ψ (Icc 0 T)
  have hdψ_cont : ContinuousOn dψ (Icc 0 T) :=
    hψ_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hT_pos) le_rfl
  have hψ0 : ψ 0 = 0 := by simp [ψ, hφT]
  have hTs : 0 + T - s ∈ Ioo 0 T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h_eq_fn : rlIntegralRight (1 - α) T φ =
      fun x ↦ riemannLiouvilleIntegral (1 - α) 0 ψ (0 + T - x) := by
    ext x; rw [rlIntegralRight_def, riemannLiouvilleIntegralRight_eq_left_comp_sub (1 - α) 0 T]
  have hcont_c : ContinuousOn (caputoDerivLeft α 0 ψ) (Icc 0 T) := by
    have h1 : ContinuousOn (riemannLiouvilleIntegral (1 - α) 0 dψ) (Icc 0 T) :=
      continuousOn_riemannLiouvilleIntegral (α := 1 - α) (a := 0) (b := T) (by linarith) hT_pos.le
        hdψ_cont
    refine h1.congr fun x hx ↦ ?_
    rw [caputoDerivLeft_def, caputoDeriv_def]
    refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
    exact (derivWithin_of_mem_nhds (f := ψ) (s := Icc 0 T)
      (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))).symm
  have h_rl_deriv : HasDerivAt (riemannLiouvilleIntegral (1 - α) 0 ψ)
      (caputoDerivLeft α 0 ψ (0 + T - s)) (0 + T - s) := by
    have h_ev : riemannLiouvilleIntegral (1 - α) 0 ψ =ᶠ[𝓝 (0 + T - s)]
        fun y ↦ ∫ t in (0 : ℝ)..y, caputoDerivLeft α 0 ψ t := by
      filter_upwards [Ioo_mem_nhds hTs.1 hTs.2] with y hy
      have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 T :=
        (by rwa [uIcc_of_le hT_pos.le] : ContDiffOn ℝ 1 ψ (uIcc 0 T)).absolutelyContinuousOnInterval
      have hsplit : riemannLiouvilleIntegral (1 - α) 0 ψ y =
          riemannLiouvilleIntegral (1 - α) 0 (riemannLiouvilleIntegral 1 0 dψ) y := by
        refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
        have hψ_t : AbsolutelyContinuousOnInterval ψ 0 t := hψ_ac.mono
          (by rw [uIcc_of_le hT_pos.le, uIcc_of_le ht.1.le]
              exact Icc_subset_Icc_right (ht.2.le.trans hy.2.le))
        rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le ht.1.le]
        have hcongr_d : ∫ u in (0 : ℝ)..t, dψ u = ∫ u in (0 : ℝ)..t, deriv ψ u := by
          rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
          exact derivWithin_of_mem_nhds (f := ψ) (s := Icc 0 T)
            (Icc_mem_nhds hu.1 (hu.2.trans (ht.2.trans hy.2)))
        rw [hcongr_d, hψ_t.integral_deriv_eq_sub_of_finiteDimensional, hψ0, sub_zero]
      rw [hsplit, riemannLiouvilleIntegral_riemannLiouvilleIntegral (by linarith) one_pos
        hdψ_cont ⟨hy.1.le, hy.2.le⟩, add_comm (1 - α) 1,
        ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos (by linarith)
          hdψ_cont ⟨hy.1.le, hy.2.le⟩,
        riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hy.1.le]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht' : t ∈ Icc 0 y := uIcc_of_le hy.1.le ▸ ht
      rw [caputoDerivLeft_def, caputoDeriv_def]
      refine riemannLiouvilleIntegral_congr fun u hu ↦ ?_
      exact derivWithin_of_mem_nhds (f := ψ) (s := Icc 0 T)
        (Icc_mem_nhds hu.1 (hu.2.trans (ht'.2.trans_lt hy.2)))
    have h_int_deriv := intervalIntegral.integral_hasDerivAt_right
      ((hcont_c.intervalIntegrable_of_Icc hT_pos.le).mono_set
        (by rw [uIcc_of_le hT_pos.le, uIcc_of_le hTs.1.le]; exact Icc_subset_Icc_right hTs.2.le))
      ((hcont_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo (0 + T - s) hTs)
      (hcont_c.continuousAt (Icc_mem_nhds hTs.1 hTs.2))
    exact h_int_deriv.congr_of_eventuallyEq h_ev
  have hcomp := h_rl_deriv.comp s ((hasDerivAt_const s (0 + T)).sub (hasDerivAt_id s))
  have h_cap_eq : caputoDerivLeft α 0 ψ (T - s) = caputoDerivRight α T φ s := by
    rw [caputoDerivLeft_def, caputoDerivRight_def,
      caputoDerivRightOrder_eq_left_comp_sub 1 α 0 T φ s, caputoDerivOrder_one, zero_add]
    have hψ_eq : ψ = fun u ↦ φ (T - u) := by ext u; simp [ψ]
    rw [hψ_eq]
  rw [h_eq_fn]
  simpa [Function.comp_def, h_cap_eq] using hcomp

/-- Consistency of `HasWeakCaputoDerivWithInit` with classical left-sided Caputo derivatives for
all `C^1([0, T])` functions, with initial trace `c = v 0` (`main.tex` Theorem 2.1 & eq. `(3.1)`). -/
theorem HasWeakCaputoDerivWithInit.of_contDiffOn {α T : ℝ} (hα1 : α < 1)
    (hT : 0 < T) {G : ℝ → ℝ} [Fact (IsNFunction G)] {v : ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ 1 v (Icc 0 T))
    (hv_mem : MemOrlicz (toYoungFunction G) v (intervalMeasure T))
    (hw_mem : MemOrlicz (toYoungFunction G) (caputoDerivLeft α 0 v) (intervalMeasure T)) :
    HasWeakCaputoDerivWithInit α T (v 0) (hv_mem.toOrliczSpace v)
      (hw_mem.toOrliczSpace (caputoDerivLeft α 0 v)) := by
  intro φ hφ_cd hφT
  have hl_ae : (fun t ↦ (((hv_mem.toOrliczSpace v :
      OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) t - v 0) * caputoDerivRight α T φ t) =ᵐ[
      volume.restrict (Ioc 0 T)] fun t ↦ (v t - v 0) * caputoDerivRight α T φ t :=
    (coeFn_toOrliczSpace_Ioc hv_mem).mono fun t ht ↦ by dsimp only; rw [ht]
  have hr_ae : (fun t ↦ ((hw_mem.toOrliczSpace (caputoDerivLeft α 0 v) :
      OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) t * φ t) =ᵐ[volume.restrict (Ioc 0 T)]
      fun t ↦ caputoDerivLeft α 0 v t * φ t :=
    (coeFn_toOrliczSpace_Ioc hw_mem).mono fun t ht ↦ by dsimp only; rw [ht]
  rw [integral_congr_ae hl_ae, integral_congr_ae hr_ae]
  have hGamma_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  let dv : ℝ → ℝ := derivWithin v (Icc 0 T)
  have hdv_cont : ContinuousOn dv (Icc 0 T) :=
    hv_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  obtain ⟨Mdv, hMdv⟩ := isCompact_Icc.exists_bound_of_continuousOn hdv_cont
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cd.continuousOn
  have hmeas_ind_Icc : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 T) →
      Measurable ((Icc 0 T).indicator f) := fun f hf ↦ by
    refine measurable_of_restrict_of_restrict_compl (measurableSet_Icc (a := 0) (b := T)) ?_ ?_
    · have hdom : (Icc 0 T).domRestrict ((Icc 0 T).indicator f) = (Icc 0 T).domRestrict f := by
        ext x; simp [Set.domRestrict_apply]
      rw [hdom]; exact (continuousOn_iff_continuous_domRestrict.1 hf).measurable
    · have hcompl : ((Icc 0 T)ᶜ).domRestrict ((Icc 0 T).indicator f) = 0 := by
        ext x; simp [Set.domRestrict_apply, indicator_of_notMem x.2]
      rw [hcompl]; exact measurable_const
  let dvExt : ℝ → ℝ := (Icc 0 T).indicator dv
  have hdvExt_meas : Measurable dvExt := hmeas_ind_Icc dv hdv_cont
  let φExt : ℝ → ℝ := (Icc 0 T).indicator φ
  have hφExt_meas : Measurable φExt := hmeas_ind_Icc φ hφ_cd.continuousOn
  let K : ℝ → ℝ → ℝ := fun x t ↦
    if t < x then ((x - t) ^ (-α) / Real.Gamma (1 - α)) * dvExt t * φExt x else 0
  have hmeas_K : StronglyMeasurable (Function.uncurry K) := by
    refine (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_
      measurable_const).stronglyMeasurable
    exact ((((measurable_fst.sub measurable_snd).pow_const (-α)).div_const _).mul
      (hdvExt_meas.comp measurable_snd)).mul
      (hφExt_meas.comp measurable_fst)
  let μ₀ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hint_prod : Integrable (Function.uncurry K) (μ₀.prod μ₀) := by
    refine ⟨hmeas_K.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm,
      lintegral_prod _ hmeas_K.norm.measurable.ennreal_ofReal.aemeasurable]
    have hinner : ∀ x ∈ Ioo 0 T, ∫⁻ t in Ioo 0 T, ENNReal.ofReal ‖K x t‖ ≤
        ENNReal.ofReal ((max Mdv 0) * (max Mφ 0) * (T ^ (1 - α) / Real.Gamma (2 - α))) := by
      intro x hx
      have hGamma2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
        rw [show 2 - α = (1 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
      have hGamma2_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
      have hsub : Ioo 0 x ⊆ Ioo 0 T := fun t ht ↦ ⟨ht.1, ht.2.trans hx.2⟩
      have hk_int : IntegrableOn (fun t ↦ (x - t) ^ ((1 - α) - 1) / Real.Gamma (1 - α))
          (Ioo 0 x) volume := by
        have hc := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable
          (E := ℝ) (α := 1 - α) (a := 0) (x := x) (by linarith)
          (continuousOn_const (c := (1 : ℝ)) (s := Icc 0 x))
        simpa [smul_eq_mul] using hc
      have hk_val : ∫ t in Ioo 0 x, (x - t) ^ ((1 - α) - 1) / Real.Gamma (1 - α) =
          x ^ (1 - α) / Real.Gamma (2 - α) := by
        have h2 := MeasureTheory.riemannLiouvilleIntegral_const
          (α := 1 - α) (a := 0) (x := x) (by linarith) hx.1.le (1 : ℝ)
        rw [MeasureTheory.riemannLiouvilleIntegral_def,
          show 1 - α + 1 = 2 - α by ring, sub_zero] at h2
        simpa [smul_eq_mul, mul_one] using h2
      have hdom_fn : IntegrableOn
          (fun t ↦ (max Mdv 0) * (max Mφ 0) *
            ((Ioo 0 x).indicator (fun y ↦ (x - y) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) t))
          (Ioo 0 T) volume :=
        ((hk_int.integrable_indicator measurableSet_Ioo).integrableOn).const_mul _
      have hle_lint : ∫⁻ t in Ioo 0 T, ENNReal.ofReal ‖K x t‖ ≤
          ∫⁻ t in Ioo 0 T, ENNReal.ofReal ((max Mdv 0) * (max Mφ 0) *
            ((Ioo 0 x).indicator (fun y ↦ (x - y) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) t)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
        dsimp [K, Function.uncurry]
        split_ifs with htx
        · have hmem : t ∈ Ioo 0 x := ⟨ht.1, htx⟩
          rw [indicator_of_mem hmem, abs_mul, abs_mul, abs_div,
            abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.2 htx.le) _), abs_of_pos hGamma_pos,
            show (1 - α) - 1 = -α by ring]
          have h1 : |dvExt t| ≤ max Mdv 0 := by
            rw [show dvExt t = (Icc 0 T).indicator dv t from rfl,
              indicator_of_mem (Ioo_subset_Icc_self ht)]
            exact (show |dv t| ≤ Mdv by
              simpa [Real.norm_eq_abs] using hMdv t (Ioo_subset_Icc_self ht)).trans
              (le_max_left _ _)
          have h2 : |φExt x| ≤ max Mφ 0 := by
            rw [show φExt x = (Icc 0 T).indicator φ x from rfl,
              indicator_of_mem (Ioo_subset_Icc_self hx)]
            exact (show |φ x| ≤ Mφ by
              simpa [Real.norm_eq_abs] using hMφ x (Ioo_subset_Icc_self hx)).trans
              (le_max_left _ _)
          calc (x - t) ^ (-α) / Real.Gamma (1 - α) * |dvExt t| * |φExt x|
              ≤ (x - t) ^ (-α) / Real.Gamma (1 - α) * (max Mdv 0) * (max Mφ 0) := by gcongr
            _ = max Mdv 0 * max Mφ 0 * ((x - t) ^ (-α) / Real.Gamma (1 - α)) := by ring
        · rw [abs_zero]
          exact mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))
            (indicator_nonneg (fun y (hy : y ∈ Ioo 0 x) ↦
              div_nonneg (Real.rpow_nonneg (sub_nonneg.2 hy.2.le) ((1 - α) - 1)) hGamma_pos.le) t)
      refine hle_lint.trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hdom_fn (ae_restrict_of_forall_mem measurableSet_Ioo
        fun t _ ↦ mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))
          (indicator_nonneg (fun y (hy : y ∈ Ioo 0 x) ↦
            div_nonneg (Real.rpow_nonneg (sub_nonneg.2 hy.2.le) ((1 - α) - 1)) hGamma_pos.le) t))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_const_mul, setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 hsub,
        hk_val]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hx.1.le hx.2.le (by linarith))
          hGamma2_pos.le)
        (mul_nonneg (le_max_right _ _) (le_max_right _ _))
    calc ∫⁻ x, ∫⁻ t, ENNReal.ofReal ‖Function.uncurry K (x, t)‖ ∂μ₀ ∂μ₀
        ≤ ∫⁻ _ in Ioo 0 T, ENNReal.ofReal
            ((max Mdv 0) * (max Mφ 0) * (T ^ (1 - α) / Real.Gamma (2 - α))) :=
          setLIntegral_mono' measurableSet_Ioo hinner
      _ < ∞ := by rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
  have hfubini := MeasureTheory.integral_integral_swap hint_prod
  have hrhs_eq : ∫ x in Ioc 0 T, caputoDerivLeft α 0 v x * φ x =
      ∫ x in Ioo 0 T, ∫ t in Ioo 0 T, K x t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [caputoDerivLeft_def, caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def,
      ← integral_mul_const]
    have hsub : Ioo 0 x ⊆ Ioo 0 T := fun t ht ↦ ⟨ht.1, ht.2.trans hx.2⟩
    conv_lhs => rw [← inter_eq_right.2 hsub, ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    by_cases htx : t < x
    · have hmem : t ∈ Ioo 0 x := ⟨ht.1, htx⟩
      have hdv_eq : deriv v t = dv t :=
        (derivWithin_of_mem_nhds (s := Icc 0 T) (Icc_mem_nhds ht.1 (lt_trans htx hx.2))).symm
      simp [K, dvExt, φExt, htx, hmem, Ioo_subset_Icc_self ht, Ioo_subset_Icc_self hx,
        smul_eq_mul, hdv_eq, show (1 - α) - 1 = -α by ring]
    · have hnmem : t ∉ Ioo 0 x := fun hm ↦ htx hm.2
      simp [K, htx, hnmem]
  have hlhs_fub : ∫ t in Ioo 0 T, ∫ x in Ioo 0 T, K x t =
      ∫ t in Ioo 0 T, dv t * rlIntegralRight (1 - α) T φ t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [rlIntegralRight_def, MeasureTheory.riemannLiouvilleIntegralRight_def, ← integral_const_mul]
    have hsub : Ioo t T ⊆ Ioo 0 T := fun x hx ↦ ⟨lt_trans ht.1 hx.1, hx.2⟩
    conv_rhs => rw [← inter_eq_right.2 hsub, ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    by_cases htx : t < x
    · have hmem : x ∈ Ioo t T := ⟨htx, hx.2⟩
      simp only [K, dvExt, φExt, htx, hmem, Ioo_subset_Icc_self ht, Ioo_subset_Icc_self hx,
        ↓reduceIte, indicator_of_mem, smul_eq_mul, show (1 - α) - 1 = -α by ring]
      ring
    · have hnmem : x ∉ Ioo t T := fun hm ↦ htx hm.1
      simp [K, htx, hnmem]
  let F : ℝ → ℝ := rlIntegralRight (1 - α) T φ
  have hF_cont : ContinuousOn F (Icc 0 T) := by
    have heq : EqOn F (fun x ↦ riemannLiouvilleIntegral (1 - α) 0
        (fun u ↦ φ (0 + T - u)) (0 + T - x)) (Icc 0 T) := by
      intro x _
      dsimp [F]
      rw [rlIntegralRight_def, riemannLiouvilleIntegralRight_eq_left_comp_sub (1 - α) 0 T]
    have hcomp_cont : ContinuousOn (fun u ↦ φ (0 + T - u)) (Icc 0 T) :=
      hφ_cd.continuousOn.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦
        ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine ((continuousOn_riemannLiouvilleIntegral (α := 1 - α) (a := 0) (b := T)
      (by linarith) hT.le hcomp_cont).comp
      (continuous_const.sub continuous_id).continuousOn ?_).congr heq
    intro x hx; dsimp only [Pi.sub_apply, id_eq]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun t ↦ v t - v 0) (u' := dv) (v := F) (v' := fun s ↦ -caputoDerivRight α T φ s)
    (a := 0) (b := T)
    (by rw [uIcc_of_le hT.le]; exact hv_cd.continuousOn.sub continuousOn_const)
    (by simpa [uIcc_of_le hT.le] using hF_cont)
    (fun s hs ↦ by
      rw [min_eq_left hT.le, max_eq_right hT.le] at hs
      have hdv_eq : deriv v s = dv s :=
        (derivWithin_of_mem_nhds (s := Icc 0 T) (Icc_mem_nhds hs.1 hs.2)).symm
      rw [← hdv_eq]
      exact ((hv_cd.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs)).differentiableAt
        (Icc_mem_nhds hs.1 hs.2) |>.hasDerivAt).sub_const (v 0))
    (fun s hs ↦ by
      rw [min_eq_left hT.le, max_eq_right hT.le] at hs
      exact hasDerivAt_rlIntegralRight_of_zero hα1 hs hφ_cd hφT)
    (hdv_cont.intervalIntegrable_of_Icc hT.le)
    ((continuousOn_caputoDerivRight_Icc hα1 hT.le hφ_cd).neg.intervalIntegrable_of_Icc hT.le)
  have hFT : F T = 0 := by
    dsimp [F]; rw [rlIntegralRight_def, riemannLiouvilleIntegralRight_same]
  have hibp' : ∫ x in 0..T, (v x - v 0) * caputoDerivRight α T φ x = ∫ x in 0..T, dv x * F x := by
    simp only [mul_neg, intervalIntegral.integral_neg, sub_self, hFT, mul_zero, zero_mul] at hibp
    linarith
  rw [hrhs_eq, hfubini, hlhs_fub, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hT.le, hibp', intervalIntegral.integral_of_le hT.le]

end WeakCaputoDerivative

section CaputoOrliczSpaceDefs

/-- The closed graph submodule of `(v, w)` in the $\ell^2$ product
`WithLp 2 (OrliczSpace ℝ G (intervalMeasure T) × OrliczSpace ℝ G (intervalMeasure T))`
satisfying `HasWeakCaputoDeriv α T v w` for `0 < α < 1` (`main.tex` eq. `(3.1)`). -/
noncomputable def caputoOrliczSubmodule (α T : ℝ) (G : ℝ → ℝ) [Fact (IsNFunction G)] :
    Submodule ℝ (WithLp 2 (OrliczSpace ℝ G (intervalMeasure T) ×
      OrliczSpace ℝ G (intervalMeasure T))) where
  carrier := {p | (0 < α ∧ α < 1 →
      HasWeakCaputoDeriv α T (WithLp.ofLp p).1 (WithLp.ofLp p).2) ∧
    (¬ (0 < α ∧ α < 1) → p = 0)}
  zero_mem' := ⟨fun _ ↦ HasWeakCaputoDeriv.zero, fun _ ↦ rfl⟩
  add_mem' {a b} ha hb := ⟨fun hα ↦ HasWeakCaputoDeriv.add hα.2 (ha.1 hα) (hb.1 hα),
    fun hα ↦ by simp [ha.2 hα, hb.2 hα]⟩
  smul_mem' c {a} ha := ⟨fun hα ↦ HasWeakCaputoDeriv.smul c (ha.1 hα),
    fun hα ↦ by simp [ha.2 hα]⟩

/-- The fractional Caputo-derivative Orlicz space $\mathcal{O}^{\alpha, G}(\Lambda, \mathbb{R})$
(`main.tex` eq. `(3.1)`), realized as the graph submodule `caputoOrliczSubmodule α T G` with
the induced $\ell^2$ product norm. -/
noncomputable abbrev CaputoOrliczSpace (α T : ℝ) (G : ℝ → ℝ) [Fact (IsNFunction G)] :=
  caputoOrliczSubmodule α T G

/-- Underlying function `v ∈ OrliczSpace ℝ G (intervalMeasure T)` of an element of
`CaputoOrliczSpace α T G`. -/
noncomputable def CaputoOrliczSpace.val {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) : OrliczSpace ℝ G (intervalMeasure T) :=
  (WithLp.ofLp v.1).1

theorem CaputoOrliczSpace.val_def {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) :
    CaputoOrliczSpace.val v = (WithLp.ofLp v.1).1 := by rw [CaputoOrliczSpace.val]

/-- Weak left-sided Caputo derivative `{}^C D_{0^+}^α v ∈ OrliczSpace ℝ G (intervalMeasure T)`
of an element `v : CaputoOrliczSpace α T G`. -/
noncomputable def CaputoOrliczSpace.caputoDeriv {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) : OrliczSpace ℝ G (intervalMeasure T) :=
  (WithLp.ofLp v.1).2

theorem CaputoOrliczSpace.caputoDeriv_def {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) :
    CaputoOrliczSpace.caputoDeriv v = (WithLp.ofLp v.1).2 := by rw [CaputoOrliczSpace.caputoDeriv]

/-- Every element of `CaputoOrliczSpace α T G` (`0 < α < 1`) satisfies
`HasWeakCaputoDeriv α T (CaputoOrliczSpace.val v) (CaputoOrliczSpace.caputoDeriv v)`. -/
theorem CaputoOrliczSpace.hasWeakCaputoDeriv {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {G : ℝ → ℝ} [Fact (IsNFunction G)] (v : CaputoOrliczSpace α T G) :
    HasWeakCaputoDeriv α T (CaputoOrliczSpace.val v) (CaputoOrliczSpace.caputoDeriv v) :=
  v.2.1 ⟨hα0, hα1⟩

@[ext] theorem CaputoOrliczSpace.ext {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    {u v : CaputoOrliczSpace α T G}
    (h1 : CaputoOrliczSpace.val u = CaputoOrliczSpace.val v)
    (h2 : CaputoOrliczSpace.caputoDeriv u = CaputoOrliczSpace.caputoDeriv v) : u = v :=
  Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext h1 h2))

/-- Construct an element of `CaputoOrliczSpace α T G` (`0 < α < 1`) from `v, w` satisfying
`HasWeakCaputoDeriv α T v w`. -/
noncomputable def CaputoOrliczSpace.mk {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v w : OrliczSpace ℝ G (intervalMeasure T)) (hvw : HasWeakCaputoDeriv α T v w) :
    CaputoOrliczSpace α T G :=
  ⟨WithLp.toLp 2 (v, w), ⟨fun _ ↦ hvw, fun h ↦ False.elim (h ⟨hα0, hα1⟩)⟩⟩

@[simp] theorem CaputoOrliczSpace.val_mk {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v w : OrliczSpace ℝ G (intervalMeasure T)) (hvw : HasWeakCaputoDeriv α T v w) :
    CaputoOrliczSpace.val (CaputoOrliczSpace.mk hα0 hα1 v w hvw) = v := by
  rw [CaputoOrliczSpace.val, CaputoOrliczSpace.mk]

@[simp] theorem CaputoOrliczSpace.caputoDeriv_mk {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v w : OrliczSpace ℝ G (intervalMeasure T)) (hvw : HasWeakCaputoDeriv α T v w) :
    CaputoOrliczSpace.caputoDeriv (CaputoOrliczSpace.mk hα0 hα1 v w hvw) = w := by
  rw [CaputoOrliczSpace.caputoDeriv, CaputoOrliczSpace.mk]

@[simp] theorem CaputoOrliczSpace.val_zero {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)] :
    CaputoOrliczSpace.val (0 : CaputoOrliczSpace α T G) = 0 := by rw [CaputoOrliczSpace.val]; rfl

@[simp] theorem CaputoOrliczSpace.caputoDeriv_zero {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)] :
    CaputoOrliczSpace.caputoDeriv (0 : CaputoOrliczSpace α T G) = 0 := by
  rw [CaputoOrliczSpace.caputoDeriv]; rfl

@[simp] theorem CaputoOrliczSpace.val_add {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (u v : CaputoOrliczSpace α T G) :
    CaputoOrliczSpace.val (u + v) = CaputoOrliczSpace.val u + CaputoOrliczSpace.val v := by
  rw [CaputoOrliczSpace.val, CaputoOrliczSpace.val, CaputoOrliczSpace.val]; rfl

@[simp] theorem CaputoOrliczSpace.caputoDeriv_add {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (u v : CaputoOrliczSpace α T G) :
    CaputoOrliczSpace.caputoDeriv (u + v) =
      CaputoOrliczSpace.caputoDeriv u + CaputoOrliczSpace.caputoDeriv v := by
  rw [CaputoOrliczSpace.caputoDeriv, CaputoOrliczSpace.caputoDeriv,
    CaputoOrliczSpace.caputoDeriv]; rfl

@[simp] theorem CaputoOrliczSpace.val_sub {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (u v : CaputoOrliczSpace α T G) :
    CaputoOrliczSpace.val (u - v) = CaputoOrliczSpace.val u - CaputoOrliczSpace.val v := by
  rw [CaputoOrliczSpace.val, CaputoOrliczSpace.val, CaputoOrliczSpace.val]; rfl

@[simp] theorem CaputoOrliczSpace.caputoDeriv_sub {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (u v : CaputoOrliczSpace α T G) :
    CaputoOrliczSpace.caputoDeriv (u - v) =
      CaputoOrliczSpace.caputoDeriv u - CaputoOrliczSpace.caputoDeriv v := by
  rw [CaputoOrliczSpace.caputoDeriv, CaputoOrliczSpace.caputoDeriv,
    CaputoOrliczSpace.caputoDeriv]; rfl

@[simp] theorem CaputoOrliczSpace.val_neg {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) :
    CaputoOrliczSpace.val (-v) = -CaputoOrliczSpace.val v := by
  rw [CaputoOrliczSpace.val, CaputoOrliczSpace.val]; rfl

@[simp] theorem CaputoOrliczSpace.caputoDeriv_neg {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) :
    CaputoOrliczSpace.caputoDeriv (-v) = -CaputoOrliczSpace.caputoDeriv v := by
  rw [CaputoOrliczSpace.caputoDeriv, CaputoOrliczSpace.caputoDeriv]; rfl

@[simp] theorem CaputoOrliczSpace.val_smul {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (c : ℝ) (v : CaputoOrliczSpace α T G) :
    CaputoOrliczSpace.val (c • v) = c • CaputoOrliczSpace.val v := by
  rw [CaputoOrliczSpace.val, CaputoOrliczSpace.val]; rfl

@[simp] theorem CaputoOrliczSpace.caputoDeriv_smul {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (c : ℝ) (v : CaputoOrliczSpace α T G) :
    CaputoOrliczSpace.caputoDeriv (c • v) = c • CaputoOrliczSpace.caputoDeriv v := by
  rw [CaputoOrliczSpace.caputoDeriv, CaputoOrliczSpace.caputoDeriv]; rfl

theorem CaputoOrliczSpace.norm_sq_eq {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) :
    ‖v‖ ^ 2 = ‖CaputoOrliczSpace.val v‖ ^ 2 + ‖CaputoOrliczSpace.caputoDeriv v‖ ^ 2 := by
  rw [← Submodule.norm_coe, WithLp.prod_norm_sq_eq_of_L2, CaputoOrliczSpace.val,
    CaputoOrliczSpace.caputoDeriv]
  rfl

/-- The fractional seminorm `[v]_O = ‖{}^C D_{0^+}^α v‖_G` (`main.tex` eq. `(3.3)`). -/
noncomputable def caputoSemiNorm {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) : ℝ :=
  ‖CaputoOrliczSpace.caputoDeriv v‖

@[simp] theorem caputoSemiNorm_def {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) :
    caputoSemiNorm v = ‖CaputoOrliczSpace.caputoDeriv v‖ := by
  rw [caputoSemiNorm]

theorem caputoSemiNorm_nonneg {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) :
    0 ≤ caputoSemiNorm v := by
  rw [caputoSemiNorm_def]; exact norm_nonneg _

theorem caputoSemiNorm_smul {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (c : ℝ) (v : CaputoOrliczSpace α T G) :
    caputoSemiNorm (c • v) = |c| * caputoSemiNorm v := by
  simp [norm_smul, Real.norm_eq_abs]

/-- The paper's $\ell^1$ sum norm `‖v‖_O = ‖v‖_G + [v]_O` (`main.tex` eq. `(3.2)`). -/
noncomputable def caputoAddNorm {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) : ℝ :=
  ‖CaputoOrliczSpace.val v‖ + ‖CaputoOrliczSpace.caputoDeriv v‖

@[simp] theorem caputoAddNorm_def {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) :
    caputoAddNorm v = ‖CaputoOrliczSpace.val v‖ + ‖CaputoOrliczSpace.caputoDeriv v‖ := by
  rw [caputoAddNorm]

/-- Bi-Lipschitz equivalence (lower bound): `‖v‖ ≤ caputoAddNorm v`. -/
theorem norm_le_caputoAddNorm {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) :
    ‖v‖ ≤ caputoAddNorm v := by
  rw [caputoAddNorm_def]
  have hsq : ‖v‖ ^ 2 ≤ (‖CaputoOrliczSpace.val v‖ + ‖CaputoOrliczSpace.caputoDeriv v‖) ^ 2 := by
    rw [CaputoOrliczSpace.norm_sq_eq]
    nlinarith [norm_nonneg (CaputoOrliczSpace.val v),
      norm_nonneg (CaputoOrliczSpace.caputoDeriv v)]
  nlinarith [norm_nonneg v, norm_nonneg (CaputoOrliczSpace.val v),
    norm_nonneg (CaputoOrliczSpace.caputoDeriv v)]

/-- Bi-Lipschitz equivalence (upper bound): `caputoAddNorm v ≤ √2 * ‖v‖`. -/
theorem caputoAddNorm_le_sqrt_two_mul_norm {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) :
    caputoAddNorm v ≤ Real.sqrt 2 * ‖v‖ := by
  rw [caputoAddNorm_def]
  have hnonneg : 0 ≤ Real.sqrt 2 * ‖v‖ := mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg v)
  have hsq : (‖CaputoOrliczSpace.val v‖ + ‖CaputoOrliczSpace.caputoDeriv v‖) ^ 2 ≤
      (Real.sqrt 2 * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, CaputoOrliczSpace.norm_sq_eq]
    nlinarith [sq_nonneg (‖CaputoOrliczSpace.val v‖ - ‖CaputoOrliczSpace.caputoDeriv v‖)]
  nlinarith [norm_nonneg (CaputoOrliczSpace.val v), norm_nonneg (CaputoOrliczSpace.caputoDeriv v)]

/-- The full convex modular `ρ_G(v) = ∫_Λ [G(|v(x)|) + G(|{}^C D_{0^+}^α v(x)|)] dx`
(`main.tex` line 291). -/
noncomputable def caputoModular {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) : ℝ :=
  ∫ x in Ioc 0 T,
    (G |(CaputoOrliczSpace.val v : ℝ → ℝ) x| +
      G |(CaputoOrliczSpace.caputoDeriv v : ℝ → ℝ) x|)

lemma caputoModular_def {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) :
    caputoModular v =
      ∫ x in Ioc 0 T,
        (G |(CaputoOrliczSpace.val v : ℝ → ℝ) x| +
          G |(CaputoOrliczSpace.caputoDeriv v : ℝ → ℝ) x|) := by
  rw [caputoModular]

/-- The homogeneous modular `ρ_G^0(v) = ∫_Λ G(|{}^C D_{0^+}^α v(x)|) dx` (`main.tex` line 301). -/
noncomputable def caputoZeroModular {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) : ℝ :=
  ∫ x in Ioc 0 T, G |(CaputoOrliczSpace.caputoDeriv v : ℝ → ℝ) x|

lemma caputoZeroModular_def {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) :
    caputoZeroModular v =
      ∫ x in Ioc 0 T, G |(CaputoOrliczSpace.caputoDeriv v : ℝ → ℝ) x| := by
  rw [caputoZeroModular]

/-- Every constant function lies in `OrliczSpace ℝ G (intervalMeasure T)`
(`main.tex` Remark 3.1). -/
theorem memOrlicz_const (T : ℝ) {G : ℝ → ℝ} [Fact (IsNFunction G)] (c : ℝ) :
    MemOrlicz (toYoungFunction G) (fun _ : ℝ ↦ c) (intervalMeasure T) :=
  memOrlicz_of_bdd_Ioc (fun _ ↦ c) aestronglyMeasurable_const (fun _ _ ↦ le_rfl)

private lemma hasWeakCaputoDerivWithInit_const {α T : ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (C : ℝ) :
    HasWeakCaputoDerivWithInit α T C
      ((memOrlicz_const T (G := G) C).toOrliczSpace (fun _ ↦ C)) 0 := by
  intro φ _ _
  have hl_ae : (fun t ↦ ((((memOrlicz_const T (G := G) C).toOrliczSpace
      (fun _ ↦ C) : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) t - C) *
      caputoDerivRight α T φ t) =ᵐ[volume.restrict (Ioc 0 T)] fun _ ↦ (0 : ℝ) :=
    (coeFn_toOrliczSpace_Ioc (memOrlicz_const T C)).mono fun t ht ↦ by
      dsimp only; rw [ht, sub_self, zero_mul]
  have hr_ae : (fun t ↦ ((0 : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) t * φ t) =ᵐ[
      volume.restrict (Ioc 0 T)] fun _ ↦ (0 : ℝ) :=
    coeFn_zero_Ioc.mono fun t ht ↦ by dsimp only; rw [ht, Pi.zero_apply, zero_mul]
  rw [integral_congr_ae hl_ae, integral_zero, integral_congr_ae hr_ae, integral_zero]

/-- Constant function `x ↦ C` as an element of `CaputoOrliczSpace α T G` when `0 < α < 1`
(and `0` otherwise), with weak Caputo derivative `0` and initial trace `C` (`main.tex`
Remark 3.1). -/
noncomputable def caputoOrliczConst (α T : ℝ) (G : ℝ → ℝ) [Fact (IsNFunction G)] (C : ℝ) :
    CaputoOrliczSpace α T G :=
  if hα : 0 < α ∧ α < 1 then
    ⟨WithLp.toLp 2 ((memOrlicz_const T (G := G) C).toOrliczSpace (fun _ ↦ C), 0),
      ⟨fun _ ↦ ⟨C, hasWeakCaputoDerivWithInit_const G C⟩, fun h ↦ absurd hα h⟩⟩
  else 0

theorem caputoOrliczConst_val_ae_eq {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] (C : ℝ) :
    (CaputoOrliczSpace.val (caputoOrliczConst α T G C) : ℝ → ℝ) =ᵐ[intervalMeasure T]
      fun _ ↦ C := by
  dsimp only [caputoOrliczConst, CaputoOrliczSpace.val]
  split_ifs with hα
  · exact OrliczSpace.coeFn_toOrliczSpace (memOrlicz_const T C)
  · exact absurd ⟨hα0, hα1⟩ hα

@[simp] theorem caputoOrliczConst_caputoDeriv (α T : ℝ) (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (C : ℝ) :
    CaputoOrliczSpace.caputoDeriv (caputoOrliczConst α T G C) = 0 := by
  dsimp only [caputoOrliczConst, CaputoOrliczSpace.caputoDeriv]
  split_ifs <;> rfl

theorem caputoOrliczConst_hasWeakCaputoDerivWithInit {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] (C : ℝ) :
    HasWeakCaputoDerivWithInit α T C
      (CaputoOrliczSpace.val (caputoOrliczConst α T G C))
      (CaputoOrliczSpace.caputoDeriv (caputoOrliczConst α T G C)) := by
  dsimp only [caputoOrliczConst, CaputoOrliczSpace.val, CaputoOrliczSpace.caputoDeriv]
  split_ifs with hα
  · exact hasWeakCaputoDerivWithInit_const G C
  · exact absurd ⟨hα0, hα1⟩ hα

/-- **Remark 3.1 of `main.tex`**: `CaputoOrliczSpace α T G` is non-empty. -/
theorem nonempty_caputoOrliczSpace (α T : ℝ) (G : ℝ → ℝ) [Fact (IsNFunction G)] :
    Nonempty (CaputoOrliczSpace α T G) :=
  ⟨caputoOrliczConst α T G 0⟩

end CaputoOrliczSpaceDefs

section BanachAndGeometry

private noncomputable def integralMulBddCLM {T M : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    {ψ : ℝ → ℝ} (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 T)))
    (hψ_bdd : ∀ t ∈ Ioc 0 T, |ψ t| ≤ M) :
    OrliczSpace ℝ G (intervalMeasure T) →L[ℝ] ℝ := by
  have : Fact (IsNFunction (nComplement G)) := MeasureTheory.fact_isNFunction_nComplement G
  let Ψ₀ : OrliczSpace ℝ (nComplement G) (intervalMeasure T) :=
    (memOrlicz_of_bdd_Ioc ψ hψ_meas hψ_bdd).toOrliczSpace ψ
  have hΨ₀_ae : (Ψ₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] ψ := coeFn_toOrliczSpace_Ioc _
  exact LinearMap.mkContinuous
    { toFun := fun z ↦ ∫ t in Ioc 0 T, (z : ℝ → ℝ) t * ψ t
      map_add' := fun x y ↦ by
        have h_ae : (fun t ↦ ((x + y : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) t * ψ t) =ᵐ[
            volume.restrict (Ioc 0 T)]
            fun t ↦ (x : ℝ → ℝ) t * ψ t + (y : ℝ → ℝ) t * ψ t :=
          (coeFn_add_Ioc x y).mono fun t ht ↦ by dsimp only; rw [ht, Pi.add_apply, add_mul]
        rw [integral_congr_ae h_ae,
          integral_add (integrableOn_mul_of_bdd_Ioc x hψ_meas hψ_bdd)
            (integrableOn_mul_of_bdd_Ioc y hψ_meas hψ_bdd)]
      map_smul' := fun c x ↦ by
        have h_ae : (fun t ↦ ((c • x : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) t * ψ t) =ᵐ[
            volume.restrict (Ioc 0 T)]
            fun t ↦ c * ((x : ℝ → ℝ) t * ψ t) :=
          (coeFn_smul_Ioc c x).mono fun t ht ↦ by
            dsimp only; rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_congr_ae h_ae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    (2 * ‖Ψ₀‖)
    (fun z ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have heq : (∫ t in Ioc 0 T, (z : ℝ → ℝ) t * ψ t) =
          ∫ t, ⟪(z : ℝ → ℝ) t, (Ψ₀ : ℝ → ℝ) t⟫_ℝ ∂(intervalMeasure T) := by
        rw [integral_intervalMeasure_eq_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [hΨ₀_ae] with t ht
        rw [ht, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [Real.norm_eq_abs, heq]
      simpa [mul_right_comm] using OrliczSpace.abs_integral_inner_le z Ψ₀)

private lemma continuous_integral_mul_bdd {T M : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    {ψ : ℝ → ℝ} (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 T)))
    (hψ_bdd : ∀ t ∈ Ioc 0 T, |ψ t| ≤ M) :
    Continuous fun z : OrliczSpace ℝ G (intervalMeasure T) ↦
      ∫ t in Ioc 0 T, (z : ℝ → ℝ) t * ψ t :=
  (integralMulBddCLM hψ_meas hψ_bdd).continuous

private noncomputable def withLpFstCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    WithLp 2 (E × E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ (WithLp.ofLp p).1
      map_add' := fun x y ↦ by rw [WithLp.ofLp_add]; rfl
      map_smul' := fun c x ↦ by rw [WithLp.ofLp_smul]; rfl }
    1
    (fun p ↦ by
      rw [one_mul]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖(WithLp.ofLp p).1‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖(WithLp.ofLp p).1‖ ^ 2 ≤ ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2
        nlinarith [sq_nonneg ‖(WithLp.ofLp p).2‖]
      nlinarith [norm_nonneg (WithLp.ofLp p).1, norm_nonneg p])

private noncomputable def withLpSndCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    WithLp 2 (E × E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ (WithLp.ofLp p).2
      map_add' := fun x y ↦ by rw [WithLp.ofLp_add]; rfl
      map_smul' := fun c x ↦ by rw [WithLp.ofLp_smul]; rfl }
    1
    (fun p ↦ by
      rw [one_mul]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖(WithLp.ofLp p).2‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖(WithLp.ofLp p).2‖ ^ 2 ≤ ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2
        nlinarith [sq_nonneg ‖(WithLp.ofLp p).1‖]
      nlinarith [norm_nonneg (WithLp.ofLp p).2, norm_nonneg p])

private lemma integral_sub_const_mul_caputoDerivRight {α T c : ℝ} (hα1 : α < 1)
    {G : ℝ → ℝ} [Fact (IsNFunction G)] (v : OrliczSpace ℝ G (intervalMeasure T))
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc 0 T)) :
    (∫ t in Ioc 0 T, ((v : ℝ → ℝ) t - c) * caputoDerivRight α T φ t) =
      (∫ t in Ioc 0 T, (v : ℝ → ℝ) t * caputoDerivRight α T φ t) -
        c * ∫ t in Ioc 0 T, caputoDerivRight α T φ t := by
  simp_rw [sub_mul]
  rw [integral_sub (integrableOn_mul_caputoDerivRight hα1 v hφ)
    ((integrableOn_caputoDerivRight_Ioc hα1 hφ).const_mul c), integral_const_mul]

/-- Existence of a smooth compactly supported test function `φ` in `(0, T)` such that
`∫ t in Ioc 0 T, caputoDerivRight α T φ t ≠ 0`. -/
theorem exists_bump_integral_caputoDerivRight_ne_zero {α T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioo 0 T ∧
      ∫ t in Ioc 0 T, caputoDerivRight α T φ t ≠ 0 := by
  let b : ContDiffBump (T / 2) := ⟨T / 4, T / 3, by linarith, by linarith⟩
  let φ : ℝ → ℝ := b
  have hφ_cd : ContDiff ℝ 1 φ := b.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hφ_sub : tsupport φ ⊆ Ioo 0 T := by
    rw [b.tsupport_eq]; intro x hx; rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    change -(T / 3) ≤ x - T / 2 ∧ x - T / 2 ≤ T / 3 at hx; exact ⟨by linarith, by linarith⟩
  have hφT : φ T = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ lt_irrefl T (hφ_sub hm).2)
  let F : ℝ → ℝ := rlIntegralRight (1 - α) T φ
  have hF_cont : ContinuousOn F (Icc 0 T) := by
    have heq : EqOn F (fun x ↦ riemannLiouvilleIntegral (1 - α) 0
        (fun u ↦ φ (0 + T - u)) (0 + T - x)) (Icc 0 T) := fun x _ ↦ by
      dsimp [F]
      rw [rlIntegralRight_def, riemannLiouvilleIntegralRight_eq_left_comp_sub (1 - α) 0 T]
    have hcomp_cont : ContinuousOn (fun u ↦ φ (0 + T - u)) (Icc 0 T) :=
      (hφ_cd.continuous.comp ((continuous_const (y := 0 + T)).sub continuous_id)).continuousOn
    refine ((continuousOn_riemannLiouvilleIntegral (α := 1 - α) (a := 0) (b := T)
      (by linarith) hT.le hcomp_cont).comp (continuous_const.sub continuous_id).continuousOn
      ?_).congr heq
    intro x hx; dsimp only [Pi.sub_apply, id_eq]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcap_cont : ContinuousOn (caputoDerivRight α T φ) (Icc 0 T) :=
    continuousOn_caputoDerivRight_Icc hα1 hT.le hφ_cd.contDiffOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hF_cont
    (fun s hs ↦ hasDerivAt_rlIntegralRight_of_zero hα1 hs hφ_cd.contDiffOn hφT)
    (hcap_cont.neg.intervalIntegrable_of_Icc hT.le)
  have hFT : F T = 0 := by dsimp [F]; rw [rlIntegralRight_def, riemannLiouvilleIntegralRight_same]
  rw [intervalIntegral.integral_neg, hFT, zero_sub, neg_inj,
    intervalIntegral.integral_of_le hT.le] at hftc
  have hF0_pos : 0 < F 0 := by
    dsimp [F]; rw [rlIntegralRight_def, MeasureTheory.riemannLiouvilleIntegralRight_def]
    have hGamma_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hint_full : IntegrableOn (fun t ↦ ((t - 0) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • φ t)
        (Ioo 0 T) volume := by
      have hc := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (α := 1 - α)
        (a := 0) (x := T) (by linarith)
        ((hφ_cd.continuous.comp ((continuous_const (y := T)).sub continuous_id)).continuousOn)
      have hr := (MeasureTheory.riemannLiouvilleIntegrableRight_iff_left_comp_sub
        (1 - α) 0 T φ 0).2 (by simpa using hc)
      rwa [MeasureTheory.riemannLiouvilleIntegrableRight_iff] at hr
    let c₀ : ℝ := (3 * T / 4) ^ (-α) / Real.Gamma (1 - α)
    have hsub : Ioc (T / 4) (3 * T / 4) ⊆ Ioo 0 T :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hle_set := setIntegral_mono_set hint_full (ae_restrict_of_forall_mem measurableSet_Ioo
      fun t ht ↦ smul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.2 ht.1.le) _)
        hGamma_pos.le) (b.nonneg' t)) (Eventually.of_forall hsub)
    have hlow : (T / 2) * c₀ ≤ ∫ t in Ioc (T / 4) (3 * T / 4),
        ((t - 0) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • φ t := by
      rw [show (T / 2) * c₀ = ∫ _ in Ioc (T / 4) (3 * T / 4), c₀ by
        rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring_nf]
      refine integral_mono_ae (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hint_full.mono_set hsub) (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
      have hb1 : φ t = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        change -(T / 4) ≤ t - T / 2 ∧ t - T / 2 ≤ T / 4
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      dsimp only; rw [hb1, smul_eq_mul, mul_one, sub_zero, show (1 - α) - 1 = -α by ring]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by linarith)) hGamma_pos.le
    exact lt_of_lt_of_le (mul_pos (by linarith) (div_pos (Real.rpow_pos_of_pos (by linarith) _)
      hGamma_pos)) (hlow.trans hle_set)
  exact ⟨φ, hφ_cd, b.hasCompactSupport, hφ_sub, hftc ▸ hF0_pos.ne'⟩

/-- Continuous linear trace functional on
`WithLp 2 (OrliczSpace ℝ G (intervalMeasure T) × OrliczSpace ℝ G (intervalMeasure T))`
recovering the initial trace `c` whenever
`HasWeakCaputoDerivWithInit α T c (WithLp.ofLp p).1 (WithLp.ofLp p).2` holds. -/
noncomputable def caputoInitTrace {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] :
    WithLp 2 (OrliczSpace ℝ G (intervalMeasure T) ×
      OrliczSpace ℝ G (intervalMeasure T)) →L[ℝ] ℝ :=
  let hbump := exists_bump_integral_caputoDerivRight_ne_zero hα0 hα1 hT
  let φ₀ : ℝ → ℝ := Classical.choose hbump
  let hφ₀ := Classical.choose_spec hbump
  let hcont_ψ := continuousOn_caputoDerivRight_Icc hα1 hT.le hφ₀.1.contDiffOn
  let hbnd_ψ := isCompact_Icc.exists_bound_of_continuousOn hcont_ψ
  let hbnd_φ := hφ₀.2.1.exists_bound_of_continuous hφ₀.1.continuous
  let L₁ : OrliczSpace ℝ G (intervalMeasure T) →L[ℝ] ℝ :=
    integralMulBddCLM ((hcont_ψ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (fun t ht ↦ by
        simpa [Real.norm_eq_abs] using Classical.choose_spec hbnd_ψ t (Ioc_subset_Icc_self ht))
  let L₂ : OrliczSpace ℝ G (intervalMeasure T) →L[ℝ] ℝ :=
    integralMulBddCLM hφ₀.1.continuous.aestronglyMeasurable
      (fun t _ ↦ by simpa [Real.norm_eq_abs] using Classical.choose_spec hbnd_φ t)
  (∫ t in Ioc 0 T, caputoDerivRight α T φ₀ t)⁻¹ •
    (L₁.comp (withLpFstCLM _) - L₂.comp (withLpSndCLM _))

/-- Any pair `(v, w)` satisfying `HasWeakCaputoDerivWithInit α T c v w` has initial trace
`caputoInitTrace hα0 hα1 hT G p = c`. -/
theorem caputoInitTrace_eq_of_hasWeakCaputoDerivWithInit {α T c : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (G : ℝ → ℝ) [Fact (IsNFunction G)]
    {p : WithLp 2 (OrliczSpace ℝ G (intervalMeasure T) × OrliczSpace ℝ G (intervalMeasure T))}
    (hp : HasWeakCaputoDerivWithInit α T c (WithLp.ofLp p).1 (WithLp.ofLp p).2) :
    caputoInitTrace hα0 hα1 hT G p = c := by
  simp only [caputoInitTrace, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
    ContinuousLinearMap.comp_apply, withLpFstCLM, withLpSndCLM, integralMulBddCLM,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
  set hbump := exists_bump_integral_caputoDerivRight_ne_zero hα0 hα1 hT
  set φ₀ : ℝ → ℝ := Classical.choose hbump
  have hφ₀ := Classical.choose_spec hbump
  have hφ₀T : φ₀ T = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm ↦ lt_irrefl T (hφ₀.2.2.1 hm).2)
  have hrel := hp φ₀ hφ₀.1.contDiffOn hφ₀T
  rw [integral_sub_const_mul_caputoDerivRight hα1 (WithLp.ofLp p).1 hφ₀.1.contDiffOn] at hrel
  have hdiff : (∫ t in Ioc 0 T, ((WithLp.ofLp p).1 : ℝ → ℝ) t * caputoDerivRight α T φ₀ t) -
      ∫ t in Ioc 0 T, ((WithLp.ofLp p).2 : ℝ → ℝ) t * φ₀ t =
      c * ∫ t in Ioc 0 T, caputoDerivRight α T φ₀ t := by
    linarith
  rw [hdiff, mul_comm c _, inv_mul_cancel_left₀
    (show ∫ t in Ioc 0 T, caputoDerivRight α T φ₀ t ≠ 0 from hφ₀.2.2.2)]

/-- The weak Caputo derivative graph `caputoOrliczSubmodule α T G` is closed in
`WithLp 2 (OrliczSpace ℝ G (intervalMeasure T) × OrliczSpace ℝ G (intervalMeasure T))`. -/
theorem isClosed_caputoOrliczSubmodule {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] :
    IsClosed (caputoOrliczSubmodule α T G :
      Set (WithLp 2 (OrliczSpace ℝ G (intervalMeasure T) ×
        OrliczSpace ℝ G (intervalMeasure T)))) := by
  refine IsSeqClosed.isClosed fun u p hu hlim ↦ ?_
  refine ⟨fun _ ↦ ⟨caputoInitTrace hα0 hα1 hT G p, fun φ hφ_cd hφT ↦ ?_⟩,
    fun hneg ↦ absurd ⟨hα0, hα1⟩ hneg⟩
  set c : ℝ := caputoInitTrace hα0 hα1 hT G p
  set cn : ℕ → ℝ := fun n ↦ caputoInitTrace hα0 hα1 hT G (u n)
  have hc_lim : Tendsto cn atTop (𝓝 c) :=
    (caputoInitTrace hα0 hα1 hT G).continuous.tendsto p |>.comp hlim
  have hcont_ψ := continuousOn_caputoDerivRight_Icc hα1 hT.le hφ_cd
  obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_ψ
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cd.continuousOn
  have hcont_lhs := continuous_integral_mul_bdd (G := G)
    ((hcont_ψ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (fun t ht ↦ by simpa [Real.norm_eq_abs] using hMψ t (Ioc_subset_Icc_self ht))
  have hcont_rhs := continuous_integral_mul_bdd (T := T) (G := G)
    ((hφ_cd.continuousOn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (fun t ht ↦ by simpa [Real.norm_eq_abs] using hMφ t (Ioc_subset_Icc_self ht))
  have hlim1 : Tendsto (fun n ↦ (WithLp.ofLp (u n)).1) atTop (𝓝 (WithLp.ofLp p).1) :=
    (withLpFstCLM (OrliczSpace ℝ G (intervalMeasure T))).continuous.tendsto p |>.comp hlim
  have hlim2 : Tendsto (fun n ↦ (WithLp.ofLp (u n)).2) atTop (𝓝 (WithLp.ofLp p).2) :=
    (withLpSndCLM (OrliczSpace ℝ G (intervalMeasure T))).continuous.tendsto p |>.comp hlim
  let Iψ : ℝ := ∫ t in Ioc 0 T, caputoDerivRight α T φ t
  have heq_seq : (fun n ↦ (∫ t in Ioc 0 T, ((WithLp.ofLp (u n)).1 : ℝ → ℝ) t *
        caputoDerivRight α T φ t) - cn n * Iψ) =
      fun n ↦ ∫ t in Ioc 0 T, ((WithLp.ofLp (u n)).2 : ℝ → ℝ) t * φ t := by
    ext n
    obtain ⟨cn', hcn'⟩ := (hu n).1 ⟨hα0, hα1⟩
    rw [← caputoInitTrace_eq_of_hasWeakCaputoDerivWithInit hα0 hα1 hT G hcn'] at hcn'
    rw [← integral_sub_const_mul_caputoDerivRight hα1 (WithLp.ofLp (u n)).1 hφ_cd]
    exact hcn' φ hφ_cd hφT
  have hlim_lhs : Tendsto (fun n ↦ (∫ t in Ioc 0 T, ((WithLp.ofLp (u n)).1 : ℝ → ℝ) t *
        caputoDerivRight α T φ t) - cn n * Iψ) atTop
      (𝓝 ((∫ t in Ioc 0 T, ((WithLp.ofLp p).1 : ℝ → ℝ) t * caputoDerivRight α T φ t) -
        c * Iψ)) :=
    (hcont_lhs.tendsto _ |>.comp hlim1).sub (hc_lim.mul_const Iψ)
  rw [heq_seq] at hlim_lhs
  rw [integral_sub_const_mul_caputoDerivRight hα1 (WithLp.ofLp p).1 hφ_cd]
  exact tendsto_nhds_unique hlim_lhs (hcont_rhs.tendsto _ |>.comp hlim2)

/-- **Theorem 3.1 of `main.tex`**: `CaputoOrliczSpace α T G` is a Banach space (`CompleteSpace`). -/
theorem completeSpace_caputoOrliczSpace {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] :
    CompleteSpace (CaputoOrliczSpace α T G) :=
  (isClosed_caputoOrliczSubmodule hα0 hα1 hT G).completeSpace_coe

/-- **Lemma 3.1 of `main.tex` (separability)**: under the global $\Delta_2$-condition on `G`,
`CaputoOrliczSpace α T G` is separable. -/
theorem separableSpace_caputoOrliczSpace (α T : ℝ) (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (hΔ2 : SatisfiesDelta2 (toYoungFunction G)) :
    TopologicalSpace.SeparableSpace (CaputoOrliczSpace α T G) := by
  have : SigmaFinite (intervalMeasure T) := sigmaFinite_intervalMeasure T
  have : TopologicalSpace.SeparableSpace (OrliczSpace ℝ G (intervalMeasure T)) :=
    OrliczSpace.separableSpace_of_satisfiesDelta2 hΔ2
  have : TopologicalSpace.SeparableSpace
      (WithLp 2 (OrliczSpace ℝ G (intervalMeasure T) × OrliczSpace ℝ G (intervalMeasure T))) :=
    (WithLp.homeomorphProd (p := 2) (α := OrliczSpace ℝ G (intervalMeasure T))
      (β := OrliczSpace ℝ G (intervalMeasure T))).isEmbedding.separableSpace
  exact Topology.IsEmbedding.subtypeVal.separableSpace

/-- **Lemma 3.1 of `main.tex` (uniform convexity)**: under the global $\Delta_2$-condition on `G`
and convexity of `s ↦ G (Real.sqrt s)` on `[0, ∞)`, `CaputoOrliczSpace α T G` is uniformly
convex. -/
theorem uniformConvexSpace_caputoOrliczSpace (α T : ℝ) (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (hΔ2 : SatisfiesDelta2 (toYoungFunction G))
    (hconv : ConvexOn ℝ (Ici 0) (fun s : ℝ ↦ G (Real.sqrt s))) :
    UniformConvexSpace (CaputoOrliczSpace α T G) := by
  have : UniformConvexSpace (OrliczSpace ℝ G (intervalMeasure T)) :=
    orliczSpace_uniformConvexSpace (intervalMeasure T) G hΔ2 hconv
  have : UniformConvexSpace
      (WithLp 2 (OrliczSpace ℝ G (intervalMeasure T) × OrliczSpace ℝ G (intervalMeasure T))) :=
    uniformConvexSpace_withLp_two_prod
  exact Submodule.uniformConvexSpace _

/-- **Lemma 3.1 of `main.tex` (reflexivity)**: under the global $\Delta_2$-condition on `G` and
convexity of `s ↦ G (Real.sqrt s)` on `[0, ∞)`, `CaputoOrliczSpace α T G` is reflexive
(the canonical embedding into its continuous bidual is surjective, by the Milman–Pettis
theorem). -/
theorem surjective_inclusionInDoubleDual_caputoOrliczSpace {α T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (hΔ2 : SatisfiesDelta2 (toYoungFunction G))
    (hconv : ConvexOn ℝ (Ici 0) (fun s : ℝ ↦ G (Real.sqrt s))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (CaputoOrliczSpace α T G)) := by
  have : CompleteSpace (CaputoOrliczSpace α T G) :=
    completeSpace_caputoOrliczSpace hα0 hα1 hT G
  have : UniformConvexSpace (CaputoOrliczSpace α T G) :=
    uniformConvexSpace_caputoOrliczSpace α T G hΔ2 hconv
  exact TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

end BanachAndGeometry

section ModularBounds

/-- **Proposition 3.1 (equation `(3.5)`) of `main.tex`**: when `1 < caputoSemiNorm v`,
`(caputoSemiNorm v) ^ gMin ≤ caputoZeroModular v ≤ (caputoSemiNorm v) ^ gMax`. Holds for any
$N$-function `G` satisfying `HasScalingBounds G gMin gMax` (including any right-continuous
Section 2.1 generator `g` satisfying `(2.7)`). -/
theorem caputoZeroModular_bounds_of_one_lt {α T gMin gMax : ℝ}
    {G : ℝ → ℝ} [hG : Fact (IsNFunction G)]
    (hg_min : 1 < gMin) (hg_le : gMin ≤ gMax)
    (hsc : HasScalingBounds G gMin gMax)
    (v : CaputoOrliczSpace α T G)
    (hv : 1 < caputoSemiNorm v) :
    (caputoSemiNorm v) ^ gMin ≤ caputoZeroModular v ∧
      caputoZeroModular v ≤ (caputoSemiNorm v) ^ gMax := by
  have hmod_eq : caputoZeroModular v =
      ∫ x, G ‖(CaputoOrliczSpace.caputoDeriv v : ℝ → ℝ) x‖
        ∂(intervalMeasure T) := by
    rw [caputoZeroModular_def, integral_intervalMeasure_eq_Ioc]
    simp_rw [Real.norm_eq_abs]
  have hnorm_eq : caputoSemiNorm v =
      luxemburgNorm G (CaputoOrliczSpace.caputoDeriv v : ℝ → ℝ)
        (intervalMeasure T) := by
    rw [caputoSemiNorm_def, OrliczSpace.norm_def]
  have hlo := simonenkoLower_luxemburgNorm_le_integral hG.out (by linarith) hg_le hsc
    (OrliczSpace.memOrlicz (CaputoOrliczSpace.caputoDeriv v))
  have hhi := integral_le_simonenkoUpper_luxemburgNorm hG.out (by linarith) hg_le hsc
    (OrliczSpace.memOrlicz (CaputoOrliczSpace.caputoDeriv v))
  rw [← hnorm_eq, ← hmod_eq] at hlo hhi
  rw [simonenkoLower_of_one_le hg_le hv.le] at hlo
  rw [simonenkoUpper_of_one_le hg_le hv.le] at hhi
  exact ⟨hlo, hhi⟩

/-- **Proposition 3.1 (equation `(3.6)`) of `main.tex`**: when `caputoSemiNorm v < 1` (including
`caputoSemiNorm v = 0`), `(caputoSemiNorm v) ^ gMax ≤ caputoZeroModular v ≤
(caputoSemiNorm v) ^ gMin`. Holds for any $N$-function `G` satisfying
`HasScalingBounds G gMin gMax`. -/
theorem caputoZeroModular_bounds_of_lt_one {α T gMin gMax : ℝ}
    {G : ℝ → ℝ} [hG : Fact (IsNFunction G)]
    (hg_min : 1 < gMin) (hg_le : gMin ≤ gMax)
    (hsc : HasScalingBounds G gMin gMax)
    (v : CaputoOrliczSpace α T G)
    (hv1 : caputoSemiNorm v < 1) :
    (caputoSemiNorm v) ^ gMax ≤ caputoZeroModular v ∧
      caputoZeroModular v ≤ (caputoSemiNorm v) ^ gMin := by
  have hv0 : 0 ≤ caputoSemiNorm v := by rw [caputoSemiNorm_def]; exact norm_nonneg _
  have hmod_eq : caputoZeroModular v =
      ∫ x, G ‖(CaputoOrliczSpace.caputoDeriv v : ℝ → ℝ) x‖
        ∂(intervalMeasure T) := by
    rw [caputoZeroModular_def, integral_intervalMeasure_eq_Ioc]
    simp_rw [Real.norm_eq_abs]
  have hnorm_eq : caputoSemiNorm v =
      luxemburgNorm G (CaputoOrliczSpace.caputoDeriv v : ℝ → ℝ)
        (intervalMeasure T) := by
    rw [caputoSemiNorm_def, OrliczSpace.norm_def]
  have hlo := simonenkoLower_luxemburgNorm_le_integral hG.out (by linarith) hg_le hsc
    (OrliczSpace.memOrlicz (CaputoOrliczSpace.caputoDeriv v))
  have hhi := integral_le_simonenkoUpper_luxemburgNorm hG.out (by linarith) hg_le hsc
    (OrliczSpace.memOrlicz (CaputoOrliczSpace.caputoDeriv v))
  rw [← hnorm_eq, ← hmod_eq] at hlo hhi
  rw [simonenkoLower_of_le_one (by linarith) hg_le hv0 hv1.le] at hlo
  rw [simonenkoUpper_of_le_one (by linarith) hg_le hv0 hv1.le] at hhi
  exact ⟨hlo, hhi⟩

end ModularBounds

section HomogeneousSubspace

private lemma memOrlicz_testElement_val {T : ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)]
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    MemOrlicz (toYoungFunction G) φ (intervalMeasure T) := by
  obtain ⟨M, hM⟩ := hφ_supp.exists_bound_of_continuous hφ_cd.continuous
  exact memOrlicz_of_bdd_Ioc φ hφ_cd.continuous.aestronglyMeasurable
    (fun x _ ↦ by simpa [Real.norm_eq_abs] using hM x)

private lemma memOrlicz_testElement_caputoDeriv {α T : ℝ} (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) :
    MemOrlicz (toYoungFunction G) (caputoDerivLeft α 0 φ) (intervalMeasure T) := by
  have hcont_c : ContinuousOn (caputoDerivLeft α 0 φ) (Icc 0 T) := by
    refine (continuousOn_riemannLiouvilleIntegral (α := 1 - α) (a := 0) (b := T)
      (by linarith) hT.le (hφ_cd.continuous_deriv (by simp)).continuousOn).congr ?_
    intro x _; rw [caputoDerivLeft_def, caputoDeriv_def]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_c
  exact memOrlicz_of_bdd_Ioc (caputoDerivLeft α 0 φ)
    ((hcont_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (fun x hx ↦ by simpa [Real.norm_eq_abs] using hM x (Ioc_subset_Icc_self hx))

/-- Embed a `C^∞` function `φ` compactly supported in `(0, T)` into `CaputoOrliczSpace α T G`. -/
noncomputable def caputoTestElement {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] (φ : ℝ → ℝ)
    (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ioo 0 T) :
    CaputoOrliczSpace α T G :=
  let hv_mem := memOrlicz_testElement_val G hφ_cd hφ_supp
  let hw_mem := memOrlicz_testElement_caputoDeriv hα1 hT G hφ_cd
  have hφ0 : φ 0 = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm ↦ lt_irrefl (0 : ℝ) (hφ_sub hm).1)
  have hweak : HasWeakCaputoDerivWithInit α T 0
      (hv_mem.toOrliczSpace φ) (hw_mem.toOrliczSpace (caputoDerivLeft α 0 φ)) := by
    have h := HasWeakCaputoDerivWithInit.of_contDiffOn hα1 hT (hφ_cd.of_le (by simp)).contDiffOn
      hv_mem hw_mem
    rwa [hφ0] at h
  ⟨WithLp.toLp 2 (hv_mem.toOrliczSpace φ, hw_mem.toOrliczSpace (caputoDerivLeft α 0 φ)),
    ⟨fun _ ↦ ⟨0, hweak⟩, fun hneg ↦ absurd ⟨hα0, hα1⟩ hneg⟩⟩

@[simp] theorem caputoTestElement_val_ae_eq {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] (φ : ℝ → ℝ)
    (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ioo 0 T) :
    (CaputoOrliczSpace.val (caputoTestElement hα0 hα1 hT G φ hφ_cd hφ_supp hφ_sub) : ℝ → ℝ)
      =ᵐ[intervalMeasure T] φ := by
  dsimp only [caputoTestElement, CaputoOrliczSpace.val, WithLp.ofLp_toLp]
  exact OrliczSpace.coeFn_toOrliczSpace _

@[simp] theorem caputoTestElement_caputoDeriv_ae_eq {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (G : ℝ → ℝ) [Fact (IsNFunction G)] (φ : ℝ → ℝ)
    (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ioo 0 T) :
    (CaputoOrliczSpace.caputoDeriv
      (caputoTestElement hα0 hα1 hT G φ hφ_cd hφ_supp hφ_sub) : ℝ → ℝ)
      =ᵐ[intervalMeasure T] caputoDerivLeft α 0 φ := by
  dsimp only [caputoTestElement, CaputoOrliczSpace.caputoDeriv, WithLp.ofLp_toLp]
  exact OrliczSpace.coeFn_toOrliczSpace _

/-- Every compactly supported `C^∞` test element satisfies `HasWeakCaputoDerivWithInit` with
zero initial trace `c = 0`. -/
theorem caputoTestElement_hasWeakCaputoDerivWithInit {α T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ioo 0 T) :
    HasWeakCaputoDerivWithInit α T 0
      (CaputoOrliczSpace.val (caputoTestElement hα0 hα1 hT G φ hφ_cd hφ_supp hφ_sub))
      (CaputoOrliczSpace.caputoDeriv
        (caputoTestElement hα0 hα1 hT G φ hφ_cd hφ_supp hφ_sub)) := by
  dsimp only [caputoTestElement, CaputoOrliczSpace.val, CaputoOrliczSpace.caputoDeriv,
    WithLp.ofLp_toLp]
  have hφ0 : φ 0 = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm ↦ lt_irrefl (0 : ℝ) (hφ_sub hm).1)
  have h := HasWeakCaputoDerivWithInit.of_contDiffOn hα1 hT (hφ_cd.of_le (by simp)).contDiffOn
    (memOrlicz_testElement_val G hφ_cd hφ_supp)
    (memOrlicz_testElement_caputoDeriv hα1 hT G hφ_cd)
  rwa [hφ0] at h

/-- The linear span inside `CaputoOrliczSpace α T G` of `C^∞` functions compactly supported
in `(0, T)` (`main.tex` line 297). -/
noncomputable def caputoTestSubmodule (α T : ℝ) {hα0 : 0 < α} {hα1 : α < 1} (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] :
    Submodule ℝ (CaputoOrliczSpace α T G) :=
  Submodule.span ℝ {v | ∃ (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ioo 0 T),
    v = caputoTestElement hα0 hα1 hT G φ hφ_cd hφ_supp hφ_sub}

/-- The homogeneous fractional Caputo-derivative Orlicz space
$\mathcal{O}_0^{\alpha, G}(\Lambda, \mathbb{R})$ (`main.tex` line 298), defined as
the topological closure of `caputoTestSubmodule α T hT G` in `CaputoOrliczSpace α T G`. -/
noncomputable abbrev CaputoOrliczZeroSpace (α T : ℝ) {hα0 : 0 < α} {hα1 : α < 1} (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] :
    Submodule ℝ (CaputoOrliczSpace α T G) :=
  (caputoTestSubmodule α T (hα0 := hα0) (hα1 := hα1) hT G).topologicalClosure

theorem CaputoOrliczZeroSpace_def (α T : ℝ) {hα0 : 0 < α} {hα1 : α < 1} (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] :
    CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G =
      (caputoTestSubmodule α T (hα0 := hα0) (hα1 := hα1) hT G).topologicalClosure :=
  rfl

/-- Every closed submodule of `CaputoOrliczSpace α T G` containing all compactly supported `C^∞`
test elements contains `CaputoOrliczZeroSpace α T hT G`. -/
theorem caputoOrliczZeroSpace_le_of_test_subset {α T : ℝ} {hα0 : 0 < α} {hα1 : α < 1} {hT : 0 < T}
    {G : ℝ → ℝ} [Fact (IsNFunction G)] {K : Submodule ℝ (CaputoOrliczSpace α T G)}
    (hK_closed : IsClosed (K : Set (CaputoOrliczSpace α T G)))
    (hK_test : ∀ (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
      (hφ_sub : tsupport φ ⊆ Ioo 0 T),
      caputoTestElement hα0 hα1 hT G φ hφ_cd hφ_supp hφ_sub ∈ K) :
    CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G ≤ K := by
  have hle : caputoTestSubmodule α T (hα0 := hα0) (hα1 := hα1) hT G ≤ K := by
    unfold caputoTestSubmodule
    rw [Submodule.span_le]
    rintro _ ⟨φ, hφ_cd, hφ_supp, hφ_sub, rfl⟩
    exact hK_test φ hφ_cd hφ_supp hφ_sub
  unfold CaputoOrliczZeroSpace
  exact Submodule.topologicalClosure_minimal _ hle hK_closed

/-- Every element of `CaputoOrliczZeroSpace α T hT G` has vanishing initial trace. -/
theorem caputoInitTrace_caputoZeroSpace_eq_zero {α T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    caputoInitTrace hα0 hα1 hT G v.1.1 = 0 := by
  let traceMap : CaputoOrliczSpace α T G →L[ℝ] ℝ :=
    (caputoInitTrace hα0 hα1 hT G).comp (caputoOrliczSubmodule α T G).subtypeL
  have hker_closed :
      IsClosed (LinearMap.ker traceMap.toLinearMap : Set (CaputoOrliczSpace α T G)) :=
    isClosed_singleton.preimage traceMap.continuous
  have hsub : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G ≤
      LinearMap.ker traceMap.toLinearMap := by
    refine caputoOrliczZeroSpace_le_of_test_subset hker_closed ?_
    intro φ hφ_cd hφ_supp hφ_sub
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact caputoInitTrace_eq_of_hasWeakCaputoDerivWithInit hα0 hα1 hT G
      (caputoTestElement_hasWeakCaputoDerivWithInit hα0 hα1 hT G φ hφ_cd hφ_supp hφ_sub)
  have hv_ker := hsub v.2
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv_ker
  exact hv_ker

/-- Every element of `CaputoOrliczZeroSpace α T hT G` satisfies `HasWeakCaputoDerivWithInit` with
zero initial trace `c = 0`. -/
theorem CaputoOrliczZeroSpace.hasWeakCaputoDerivWithInit_zero {α T : ℝ}
    {hα0 : 0 < α} {hα1 : α < 1} {hT : 0 < T} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    HasWeakCaputoDerivWithInit α T 0
      (CaputoOrliczSpace.val v.1) (CaputoOrliczSpace.caputoDeriv v.1) := by
  obtain ⟨c, hc⟩ := CaputoOrliczSpace.hasWeakCaputoDeriv hα0 hα1 v.1
  have htrace_c : caputoInitTrace hα0 hα1 hT G v.1.1 = c :=
    caputoInitTrace_eq_of_hasWeakCaputoDerivWithInit hα0 hα1 hT G hc
  have htrace_0 : caputoInitTrace hα0 hα1 hT G v.1.1 = 0 :=
    caputoInitTrace_caputoZeroSpace_eq_zero hα0 hα1 hT G v
  rwa [← htrace_c, htrace_0] at hc

/-- Non-triviality of `CaputoOrliczZeroSpace α T hT G` for `0 < α < 1` and `0 < T`, witnessed by
a smooth bump function supported in `(0, T)`. -/
theorem nontrivial_caputoOrliczZeroSpace {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] :
    Nontrivial (CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) := by
  let b : ContDiffBump (T / 2) := ⟨T / 4, T / 3, by linarith, by linarith⟩
  let φ : ℝ → ℝ := b
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := b.contDiff
  have hφ_supp : HasCompactSupport φ := b.hasCompactSupport
  have hφ_sub : tsupport φ ⊆ Ioo 0 T := by
    rw [b.tsupport_eq]; intro x hx; rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    dsimp [b] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let v₀ : CaputoOrliczSpace α T G :=
    caputoTestElement hα0 hα1 hT G φ hφ_cd hφ_supp hφ_sub
  have hv₀_mem : v₀ ∈ CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ_cd, hφ_supp, hφ_sub, rfl⟩)
  have hv₀_ne : v₀ ≠ 0 := by
    intro hv₀_eq
    have hval_zero : (CaputoOrliczSpace.val v₀ : ℝ → ℝ) =ᵐ[intervalMeasure T] 0 := by
      rw [hv₀_eq, CaputoOrliczSpace.val_zero]; exact OrliczSpace.coeFn_zero
    have hφ_ae0 : φ =ᵐ[intervalMeasure T] 0 :=
      (caputoTestElement_val_ae_eq hα0 hα1 hT G φ hφ_cd hφ_supp hφ_sub).symm.trans hval_zero
    have hopen : IsOpen (Ioo 0 T ∩ {x | 0 < φ x}) :=
      isOpen_Ioo.inter (isOpen_lt continuous_const hφ_cd.continuous)
    have hmid_mem : T / 2 ∈ Ioo 0 T ∩ {x | 0 < φ x} := ⟨⟨by linarith, by linarith⟩, by
      change 0 < b (T / 2)
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]; exact zero_lt_one⟩
    have hpos_meas : 0 < volume (Ioo 0 T ∩ {x | 0 < φ x}) :=
      hopen.measure_pos volume ⟨T / 2, hmid_mem⟩
    have hnull : volume (Ioo 0 T ∩ {x | 0 < φ x}) = 0 := by
      change ∀ᵐ x ∂intervalMeasure T, φ x = 0 at hφ_ae0
      rw [ae_iff, intervalMeasure_def, Measure.restrict_apply' measurableSet_Ioc] at hφ_ae0
      refine measure_mono_null (fun x hx ↦ ?_) hφ_ae0
      exact ⟨ne_of_gt hx.2, Ioo_subset_Ioc_self hx.1⟩
    exact hpos_meas.ne' hnull
  exact ⟨⟨0, Submodule.zero_mem _⟩, ⟨v₀, hv₀_mem⟩, fun h ↦ hv₀_ne (congrArg Subtype.val h).symm⟩

end HomogeneousSubspace

end Papers.arxiv_2408_01842
