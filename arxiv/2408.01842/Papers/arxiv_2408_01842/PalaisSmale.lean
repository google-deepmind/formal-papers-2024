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

public import Papers.arxiv_2408_01842.BoundaryValueProblem
public import PaperLib.Analysis.CalculusOfVariations.MountainPass
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The Palais–Smale Compactness Condition

This module formalizes Lemma 4.4 of Section 4 (`sec4`) of Kasmi, Azroul, and Shimi
(`arXiv:2408.01842v1`): boundedness of Palais–Smale sequences via the Ambrosetti–Rabinowitz
condition `(a_2)` and the $\Delta_2$-growth constant $k < \mu$, weak-* / uniform subsequence
extraction on $\mathcal{O}_0^{\alpha, G}$, and strong convergence of Palais–Smale sequences via
Clarkson's midpoint inequality and weak-* lower semicontinuity.

## Main declarations
- `Papers.«arxiv-2408.01842».isPalaisSmale_energyFunctional`: global Palais–Smale compactness
  condition for $\mathcal{J}$ on $\mathcal{O}_0^{\alpha, G}$ (Lemma 4.4).

## Source correspondence
- `main.tex` (`sec4`, lines 622–681): Lemma 4.4 and equations
  `(4.5)`–`(4.10)`.

## Formalization notes
- Line 679 (`main.tex`) omits the small-norm Simonenko exponent (disproved in
  `not_monotone_gap_ge_caputoSemiNorm`); proved via Clarkson (`midpoint_add_sub_le_of_convex_sqrt`)
  and weak-* lsc (`OrliczSpace.integral_le_liminf_of_weakStar`). Also uses Lemma 4.1, which
  requires continuous $g$ (`IsNFunctionDensity ϕ`; see `README.md#formalization-notes`), whereas
  `main.tex` lines
  100–107 assume only right-continuous $g$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2408_01842

section PalaisSmaleCondition

private lemma mul_oddNFunctionDeriv_le_two_mul_abs {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ)
    (x : ℝ) :
    x * oddNFunctionDeriv ϕ x ≤ nFunctionOfDensity ϕ (2 * |x|) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact (nFunction_le_mul_deriv_le_two_mul hϕ hx).2
  · have hx0 : 0 ≤ -x := neg_nonneg.2 hx
    rw [abs_of_nonpos hx]
    have hneg : x * oddNFunctionDeriv ϕ x = (-x) * oddNFunctionDeriv ϕ (-x) := by
      rw [oddNFunctionDeriv_neg]
      ring
    rw [hneg]
    exact (nFunction_le_mul_deriv_le_two_mul hϕ hx0).2

private lemma nFunction_sub_le_deriv_mul {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ) (x y : ℝ) :
    nFunctionOfDensity ϕ x - nFunctionOfDensity ϕ y ≤ oddNFunctionDeriv ϕ x * (x - y) := by
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (nFunctionOfDensity ϕ)
      (oddNFunctionDeriv ϕ) hyx
      (fun z _ ↦ (hϕ.hasDerivAt_all z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hϕ.hasDerivAt_all z).congr_deriv (oddNFunctionDeriv_def ϕ z).symm)
    have hmon : oddNFunctionDeriv ϕ c ≤ oddNFunctionDeriv ϕ x :=
      monotone_oddNFunctionDeriv hϕ hc.2.le
    have hpos : 0 < x - y := sub_pos.2 hyx
    rw [eq_div_iff hpos.ne'] at hslope
    nlinarith
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (nFunctionOfDensity ϕ)
      (oddNFunctionDeriv ϕ) hxy
      (fun z _ ↦ (hϕ.hasDerivAt_all z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hϕ.hasDerivAt_all z).congr_deriv (oddNFunctionDeriv_def ϕ z).symm)
    have hmon : oddNFunctionDeriv ϕ x ≤ oddNFunctionDeriv ϕ c :=
      monotone_oddNFunctionDeriv hϕ hc.1.le
    have hpos : 0 < y - x := sub_pos.2 hxy
    rw [eq_div_iff hpos.ne'] at hslope
    nlinarith

private lemma caputoZeroModular_ge_rpow_of_one_lt {α T gMin gMax : ℝ}
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ)
    (hg_min : 1 < gMin) (hg_le : gMin ≤ gMax)
    (hsim : HasSimonenkoBounds ϕ G gMin gMax)
    (v : CaputoOrliczSpace α T G) (hv : 1 < caputoSemiNorm v) :
    (caputoSemiNorm v) ^ gMin ≤ caputoZeroModular v := by
  have hsc := hϕ.hasScalingBounds (by linarith) hg_le (by rwa [← hG_eq])
  have hmeas : (∫ x, nFunctionOfDensity ϕ ‖(CaputoOrliczSpace.caputoDeriv v : ℝ → ℝ) x‖
        ∂(intervalMeasure T)) =
      ∫ x in Ioc 0 T, G |(CaputoOrliczSpace.caputoDeriv v : ℝ → ℝ) x| := by
    change ∫ x in Ioc 0 T, nFunctionOfDensity ϕ ‖(CaputoOrliczSpace.caputoDeriv v : ℝ → ℝ) x‖ = _
    rw [← hG_eq]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs]
  have hmod_eq : caputoZeroModular v =
      ∫ x, nFunctionOfDensity ϕ ‖(CaputoOrliczSpace.caputoDeriv v : ℝ → ℝ) x‖
        ∂(intervalMeasure T) := by
    rw [caputoZeroModular_def, hmeas]
  have hnorm_eq : caputoSemiNorm v =
      luxemburgNorm (nFunctionOfDensity ϕ) (CaputoOrliczSpace.caputoDeriv v : ℝ → ℝ)
        (intervalMeasure T) := by
    rw [caputoSemiNorm_def, OrliczSpace.norm_def, ← hG_eq]
  have hmem : MemOrlicz (toYoungFunction (nFunctionOfDensity ϕ))
      (CaputoOrliczSpace.caputoDeriv v : ℝ → ℝ) (intervalMeasure T) := by
    simpa [hG_eq] using OrliczSpace.memOrlicz (CaputoOrliczSpace.caputoDeriv v)
  have hlo := simonenkoLower_luxemburgNorm_le_integral hϕ.isNFunction (by linarith) hg_le hsc hmem
  rw [← hnorm_eq, ← hmod_eq, simonenkoLower_of_one_le hg_le hv.le] at hlo
  exact hlo

private lemma bounded_of_isPalaisSmaleSeqAt {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) {k : ℝ} (_hk_pos : 0 < k)
    (hΔ2_k : ∀ s : ℝ, 0 ≤ s → G (2 * s) ≤ k * G s)
    {a : ℝ → ℝ → ℝ} (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    {μ : ℝ} (har : HasAmbrosettiRabinowitzRHS a T μ) (hμ_gt_k : k < μ)
    {c : ℝ} {u : ℕ → CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G}
    (hu : TauCeti.IsPalaisSmaleSeqAt
      (energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a) c u) :
    ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ, ‖u n‖ ≤ R := by
  have hG : IsNFunction G := Fact.out
  have hΔ2_G : SatisfiesDelta2 (toYoungFunction G) :=
    (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax).satisfiesDelta2 hG hgMinMax
  rw [TauCeti.isPalaisSmaleSeqAt_iff] at hu
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hu.1 1 zero_lt_one
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hu.2 1 zero_lt_one
  let N₀ := max N₁ N₂
  let C_eq : ℝ := Real.sqrt ((T ^ α / Real.Gamma (α + 1)) ^ 2 + 1)
  have hC_eq_pos : 0 < C_eq := Real.sqrt_pos.2 (by positivity)
  have har' := har
  rw [hasAmbrosettiRabinowitzRHS_def] at har'
  have hμ_pos : 0 < μ := har'.1
  have hcoeff_pos : 0 < 1 - k / μ := sub_pos.2 ((div_lt_one hμ_pos).2 hμ_gt_k)
  let B₀ : ℝ := max 1 (((|c| + 1 + C_eq / μ) / (1 - k / μ)) ^ (1 / (gMin - 1)) + 1)
  have htail : ∀ n ≥ N₀, caputoSemiNorm (u n).1 ≤ B₀ := by
    intro n hn
    by_contra hgt
    push Not at hgt
    have hr1 : 1 < caputoSemiNorm (u n).1 := (le_max_left 1 _).trans_lt hgt
    have hmod_lo : (caputoSemiNorm (u n).1) ^ gMin ≤ caputoZeroModular (u n).1 :=
      caputoZeroModular_ge_rpow_of_one_lt G hϕ hG_eq hgMin1 hgMinMax hsim (u n).1 hr1
    have hnorm_le : ‖u n‖ ≤ C_eq * caputoSemiNorm (u n).1 :=
      (caputoSemiNorm_equiv_norm hα0 hα1 hT G (u n)).2.1
    have hJ_le : energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a (u n) ≤
        |c| + 1 := by
      have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
      rw [Function.comp_apply, Real.dist_eq, abs_lt] at h1
      linarith [neg_abs_le c, le_abs_self c]
    have hdJ_le :
        |fderiv ℝ (energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a) (u n)
          (u n)| ≤ ‖u n‖ := by
      have h1 := hN₂ n (le_trans (le_max_right _ _) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      have hop : |fderiv ℝ (energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a) (u n)
            (u n)| ≤
          ‖fderiv ℝ (energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a)
            (u n)‖ * ‖u n‖ := by
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm
          (fderiv ℝ (energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a) (u n))
          (u n)
      calc _ ≤ ‖fderiv ℝ (energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a)
              (u n)‖ * ‖u n‖ := hop
        _ ≤ 1 * ‖u n‖ := mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)
        _ = ‖u n‖ := one_mul _
    let hsc := hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax
    let wN := CaputoOrliczSpace.caputoDeriv (u n).1
    let repN := caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg (u n)
    have hderiv_int_le :
        (∫ t in Ioc 0 T, oddNFunctionDeriv ϕ ((wN : ℝ → ℝ) t) * (wN : ℝ → ℝ) t) ≤
          k * caputoZeroModular (u n).1 := by
      have hint1 : IntegrableOn
          (fun t ↦ oddNFunctionDeriv ϕ ((wN : ℝ → ℝ) t) * (wN : ℝ → ℝ) t) (Ioc 0 T) volume :=
        integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax wN wN
      have hint2 : IntegrableOn (fun t ↦ k * G |(wN : ℝ → ℝ) t|) (Ioc 0 T) volume := by
        have hm := integrable_nFunction_of_orlicz hΔ2_G wN
        change Integrable (fun t ↦ G ‖(wN : ℝ → ℝ) t‖) (volume.restrict (Ioc 0 T)) at hm
        exact (hm.const_mul k).congr (Eventually.of_forall fun t ↦ by simp [Real.norm_eq_abs])
      rw [caputoZeroModular_def, ← integral_const_mul]
      refine integral_mono_ae hint1 hint2 ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun t _ ↦ ?_
      have h1 := mul_oddNFunctionDeriv_le_two_mul_abs hϕ ((wN : ℝ → ℝ) t)
      rw [← hG_eq, mul_comm] at h1
      exact h1.trans (hΔ2_k _ (abs_nonneg _))
    have har_int_nonneg :
        0 ≤ (1 / μ) * (∫ t in Ioc 0 T, a t (repN (projIcc 0 T hT.le t)) *
              repN (projIcc 0 T hT.le t)) -
            (∫ t in Ioc 0 T, potentialOfRHS a t (repN (projIcc 0 T hT.le t))) := by
      have hcont_rep : Continuous (fun t : ℝ ↦ repN (projIcc 0 T hT.le t)) :=
        repN.continuous.comp continuous_projIcc
      have hint_a : IntegrableOn
          (fun t ↦ a t (repN (projIcc 0 T hT.le t)) * repN (projIcc 0 T hT.le t))
          (Ioc 0 T) volume :=
        ((ha.comp (continuousOn_id.prodMk hcont_rep.continuousOn) fun t ht ↦ ⟨ht, trivial⟩).mul
          hcont_rep.continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hint_A : IntegrableOn
          (fun t ↦ potentialOfRHS a t (repN (projIcc 0 T hT.le t))) (Ioc 0 T) volume :=
        ((continuousOn_potentialOfRHS ha).comp (continuousOn_id.prodMk hcont_rep.continuousOn)
          fun t ht ↦ ⟨ht, trivial⟩).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [← integral_const_mul, ← integral_sub (hint_a.const_mul (1 / μ)) hint_A]
      refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
      set x := repN (projIcc 0 T hT.le t)
      rcases eq_or_ne x 0 with hx0 | hx_ne
      · simp [hx0]
      · have h2 := (har'.2 t (Ioc_subset_Icc_self ht) x hx_ne).2
        have hdiv : potentialOfRHS a t x ≤ (1 / μ) * (a t x * x) := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hμ_pos]
          linarith [show a t x * x = x * a t x by ring]
        linarith
    have hcombo_ge :
        (1 - k / μ) * caputoZeroModular (u n).1 ≤
          energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a (u n) -
            (1 / μ) * fderiv ℝ (energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a)
              (u n) (u n) := by
      rw [energyFunctional_def, fderiv_energyFunctional_apply hα0 hα1 hT G hϕ hG_eq hsim hgMin1
        hgMinMax hαg ha (u n) (u n)]
      have hk_mul : (1 / μ) *
          (∫ t in Ioc 0 T,
            oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv (u n).1 : ℝ → ℝ) t) *
              (CaputoOrliczSpace.caputoDeriv (u n).1 : ℝ → ℝ) t) ≤
          (k / μ) * caputoZeroModular (u n).1 := by
        calc (1 / μ) * _ ≤ (1 / μ) * (k * caputoZeroModular (u n).1) :=
              mul_le_mul_of_nonneg_left hderiv_int_le (by positivity)
          _ = (k / μ) * caputoZeroModular (u n).1 := by ring
      linarith
    have hcombo_le :
        energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a (u n) -
          (1 / μ) * fderiv ℝ (energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a)
            (u n) (u n) ≤
          |c| + 1 + (C_eq / μ) * caputoSemiNorm (u n).1 := by
      have hneg := neg_abs_le (fderiv ℝ (energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1
        hgMinMax hαg a) (u n) (u n))
      have h1 : -(1 / μ) * fderiv ℝ (energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1
          hgMinMax hαg a) (u n) (u n) ≤ (1 / μ) * ‖u n‖ := by
        nlinarith [show (0 : ℝ) < 1 / μ by positivity]
      calc _ ≤ (|c| + 1) + (1 / μ) * ‖u n‖ := by linarith
        _ ≤ (|c| + 1) + (1 / μ) * (C_eq * caputoSemiNorm (u n).1) :=
            add_le_add_right
              (mul_le_mul_of_nonneg_left hnorm_le (show (0 : ℝ) ≤ 1 / μ by positivity)) (|c| + 1)
        _ = |c| + 1 + (C_eq / μ) * caputoSemiNorm (u n).1 := by ring
    have hpow_big :
        ((|c| + 1 + C_eq / μ) / (1 - k / μ)) < (caputoSemiNorm (u n).1) ^ (gMin - 1) := by
      have hbase_gt : ((|c| + 1 + C_eq / μ) / (1 - k / μ)) ^ (1 / (gMin - 1)) <
          caputoSemiNorm (u n).1 :=
        lt_trans (lt_add_of_pos_right _ zero_lt_one) ((le_max_right 1 _).trans_lt hgt)
      have hrp := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hbase_gt
        (sub_pos.2 hgMin1)
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (sub_ne_zero.2 hgMin1.ne'),
        Real.rpow_one] at hrp
      exact hrp
    have hpow_split :
        (caputoSemiNorm (u n).1) ^ gMin =
          caputoSemiNorm (u n).1 * (caputoSemiNorm (u n).1) ^ (gMin - 1) := by
      have hg_eq : gMin = 1 + (gMin - 1) := by ring
      conv_lhs => rw [hg_eq]
      rw [Real.rpow_add (zero_lt_one.trans hr1), Real.rpow_one]
    have hcontra : |c| + 1 + (C_eq / μ) * caputoSemiNorm (u n).1 <
        (1 - k / μ) * caputoZeroModular (u n).1 := by
      have h1 : |c| + 1 + C_eq / μ <
          (caputoSemiNorm (u n).1) ^ (gMin - 1) * (1 - k / μ) :=
        (div_lt_iff₀ hcoeff_pos).1 hpow_big
      have h2 : (|c| + 1 + C_eq / μ) * caputoSemiNorm (u n).1 <
          (1 - k / μ) * (caputoSemiNorm (u n).1) ^ gMin := by
        rw [hpow_split]
        nlinarith [zero_lt_one.trans hr1]
      have h3 : |c| + 1 + (C_eq / μ) * caputoSemiNorm (u n).1 ≤
          (|c| + 1 + C_eq / μ) * caputoSemiNorm (u n).1 := by
        nlinarith [show (0 : ℝ) < |c| + 1 by positivity]
      exact h3.trans_lt (h2.trans_le (mul_le_mul_of_nonneg_left hmod_lo hcoeff_pos.le))
    linarith [hcombo_ge.trans hcombo_le]
  let R_init : ℝ := (Finset.range (N₀ + 1)).sup' Finset.nonempty_range_add_one (fun n ↦ ‖u n‖)
  refine ⟨max 1 (max R_init (C_eq * B₀)), by positivity, fun n ↦ ?_⟩
  by_cases hn : n ≤ N₀
  · exact (Finset.le_sup' (fun m ↦ ‖u m‖) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · push Not at hn
    have hle := (caputoSemiNorm_equiv_norm hα0 hα1 hT G (u n)).2.1.trans
      (mul_le_mul_of_nonneg_left (htail n hn.le) hC_eq_pos.le)
    exact hle.trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma exists_weakLimit_caputoZeroSpace {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin)
    {u : ℕ → CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G}
    {R : ℝ} (hR : ∀ n : ℕ, ‖u n‖ ≤ R) :
    ∃ (v₀ : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) (σ : ℕ → ℕ),
      StrictMono σ ∧
      Tendsto
        (fun n ↦ caputoZeroToContinuous hα0 hα1 hT G
          (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax)
          hgMin1 hgMinMax hαg (u (σ n)))
        atTop
        (𝓝 (caputoZeroToContinuous hα0 hα1 hT G
          (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax)
          hgMin1 hgMinMax hαg v₀)) ∧
      ∀ ψ : OrliczSpace ℝ (nComplement G) (intervalMeasure T),
        Tendsto
          (fun n ↦ ∫ t,
            ⟪(CaputoOrliczSpace.caputoDeriv (u (σ n)).1 : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫
              ∂(intervalMeasure T))
          atTop
          (𝓝 (∫ t,
            ⟪(CaputoOrliczSpace.caputoDeriv v₀.1 : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫
              ∂(intervalMeasure T))) := by
  have hG : IsNFunction G := Fact.out
  have := isFiniteMeasure_intervalMeasure T
  have hsc := hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax
  have hΔ2_G : SatisfiesDelta2 (toYoungFunction G) :=
    hsc.satisfiesDelta2 hG hgMinMax
  have hΔ2_nComp : SatisfiesDelta2 (toYoungFunction (nComplement G)) :=
    satisfiesDelta2_nComplement hϕ hG_eq hsim hgMin1 hgMinMax
  have hw_bdd : ∃ B, ∀ n : ℕ, ‖CaputoOrliczSpace.caputoDeriv (u n).1‖ ≤ B := by
    refine ⟨R, fun n ↦ ?_⟩
    rw [← caputoSemiNorm_def]
    exact (caputoSemiNorm_equiv_norm hα0 hα1 hT G (u n)).1.trans (hR n)
  obtain ⟨φ₁, w₀, hφ₁, hw_lim⟩ :=
    OrliczSpace.exists_subseq_weakStar_tendsto_of_delta2 hΔ2_nComp hw_bdd
  let toC := caputoZeroToContinuous hα0 hα1 hT G hsc hgMin1 hgMinMax hαg
  have hmem_ball : ∀ n : ℕ, toC (u (φ₁ n)) ∈ closure (toC '' Metric.closedBall 0 R) := fun n ↦
    subset_closure ⟨u (φ₁ n), by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hR (φ₁ n), rfl⟩
  obtain ⟨y₀, _, φ₂, hφ₂, hy_lim⟩ :=
    (isCompact_closure_image_ball_caputoZeroToContinuous hα0 hα1 hT G hsc hgMin1
      hgMinMax hαg R).tendsto_subseq hmem_ball
  let σ : ℕ → ℕ := φ₁ ∘ φ₂
  have hσ : StrictMono σ := hφ₁.comp hφ₂
  have hw_lim' : ∀ ψ : OrliczSpace ℝ (nComplement G) (intervalMeasure T),
      Tendsto (fun n ↦ ∫ t,
        ⟪(CaputoOrliczSpace.caputoDeriv (u (σ n)).1 : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫
          ∂(intervalMeasure T))
        atTop (𝓝 (∫ t, ⟪(w₀ : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫ ∂(intervalMeasure T))) :=
    fun ψ ↦ (hw_lim ψ).comp hφ₂.tendsto_atTop
  have hy_mem : MemOrlicz (toYoungFunction G)
      (fun t : ℝ ↦ y₀ (projIcc 0 T hT.le t)) (intervalMeasure T) := by
    refine memOrlicz_of_bdd_support (Φ := G) (μ := intervalMeasure T)
      (g := (Ioc 0 T).indicator (fun t : ℝ ↦ y₀ (projIcc 0 T hT.le t)))
      ((y₀.continuous.comp continuous_projIcc).aestronglyMeasurable.indicator measurableSet_Ioc)
      measurableSet_Ioc
      (by rw [intervalMeasure_def, Measure.restrict_apply' measurableSet_Ioc]; simp)
      (norm_nonneg y₀)
      (fun t ↦ by
        by_cases ht : t ∈ Ioc 0 T
        · simp only [ht, indicator_of_mem, Real.norm_eq_abs]
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm y₀ (projIcc 0 T hT.le t)
        · simp [ht])
      (fun t ht ↦ indicator_of_notMem ht _) |>.congr_ae ?_
    rw [intervalMeasure_def]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp [ht]
  let y₀_orlicz : OrliczSpace ℝ G (intervalMeasure T) :=
    hy_mem.toOrliczSpace (fun t : ℝ ↦ y₀ (projIcc 0 T hT.le t))
  have hy₀_ae : (y₀_orlicz : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)]
      fun t : ℝ ↦ y₀ (projIcc 0 T hT.le t) := by
    have h := OrliczSpace.coeFn_toOrliczSpace hy_mem
    change (y₀_orlicz : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] _ at h
    exact h
  let oneOrl : OrliczSpace ℝ G (intervalMeasure T) :=
    (memOrlicz_const T 1).toOrliczSpace (fun _ ↦ 1)
  have h1_ae : (oneOrl : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] fun _ ↦ 1 := by
    have h := OrliczSpace.coeFn_toOrliczSpace (memOrlicz_const T (G := G) 1)
    change (oneOrl : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] _ at h
    exact h
  have hval_tend_inner : ∀ ψ : OrliczSpace ℝ (nComplement G) (intervalMeasure T),
      Tendsto (fun n ↦ ∫ t,
        ⟪(CaputoOrliczSpace.val (u (σ n)).1 : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫
          ∂(intervalMeasure T))
        atTop (𝓝 (∫ t, ⟪(y₀_orlicz : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫ ∂(intervalMeasure T))) := by
    intro ψ
    rw [Metric.tendsto_nhds]
    intro ε hε
    let denom : ℝ := 2 * ‖oneOrl‖ * ‖ψ‖ + 1
    have hdenom_pos : 0 < denom := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy_lim (ε / denom) (div_pos hε hdenom_pos)
    refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    have hyn_dist : ‖toC (u (σ n)) - y₀‖ < ε / denom := by
      simpa [dist_eq_norm, Function.comp_def, σ] using hN n hn
    have hsub_int :
        (∫ t, ⟪(CaputoOrliczSpace.val (u (σ n)).1 : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫
          ∂(intervalMeasure T)) -
        (∫ t, ⟪(y₀_orlicz : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫ ∂(intervalMeasure T)) =
        ∫ t in Ioc 0 T,
          (toC (u (σ n)) (projIcc 0 T hT.le t) - y₀ (projIcc 0 T hT.le t)) *
            (ψ : ℝ → ℝ) t := by
      have hi1 := OrliczSpace.integrable_inner (CaputoOrliczSpace.val (u (σ n)).1) ψ
      have hi2 := OrliczSpace.integrable_inner y₀_orlicz ψ
      rw [← integral_sub hi1 hi2]
      change ∫ t in Ioc 0 T, _ = ∫ t in Ioc 0 T, _
      refine integral_congr_ae ?_
      have hval_ae := caputoZeroContRep_ae_eq hα0 hα1 hT G hsc hgMin1 hgMinMax hαg
        (u (σ n))
      dsimp only [toC]
      rw [caputoZeroToContinuous_apply]
      filter_upwards [hval_ae, hy₀_ae] with t ⟨hx, ht1⟩ ht2
      have hproj : projIcc 0 T hT.le t = ⟨t, hx⟩ := projIcc_of_mem hT.le hx
      simp only [RCLike.inner_apply, conj_trivial, ht1, ht2, hproj]
      ring
    rw [Real.dist_eq, hsub_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    have hint_ψ : IntegrableOn (fun t ↦ |(ψ : ℝ → ℝ) t|) (Ioc 0 T) volume := by
      have h0 := OrliczSpace.integrableOn_of_measure_ne_top (s := Ioc 0 T) ψ measurableSet_Ioc
        (by rw [intervalMeasure_def, Measure.restrict_apply' measurableSet_Ioc]; simp)
      have h1 : IntegrableOn (ψ : ℝ → ℝ) (Ioc 0 T) (volume.restrict (Ioc 0 T)) := by
        convert h0 using 1; exact intervalMeasure_def T
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc, inter_self] at h1
      exact h1.norm
    have hmono_int :
        (∫ t in Ioc 0 T,
          ‖(toC (u (σ n)) (projIcc 0 T hT.le t) - y₀ (projIcc 0 T hT.le t)) *
            (ψ : ℝ → ℝ) t‖) ≤
        ∫ t in Ioc 0 T, ‖toC (u (σ n)) - y₀‖ * |(ψ : ℝ → ℝ) t| := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hint_ψ.const_mul _) ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun t _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      simpa [Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (toC (u (σ n)) - y₀) (projIcc 0 T hT.le t)
    refine hmono_int.trans_lt ?_
    rw [integral_const_mul]
    have hψ_abs_mem : MemOrlicz (toYoungFunction (nComplement G))
        (fun t ↦ |(ψ : ℝ → ℝ) t|) (intervalMeasure T) :=
      memOrlicz_iff.2 ⟨(OrliczSpace.stronglyMeasurable ψ).norm.aestronglyMeasurable, by
        have hc : eLuxemburgNorm (toYoungFunction (nComplement G))
            (fun t ↦ |(ψ : ℝ → ℝ) t|) (intervalMeasure T) =
            eLuxemburgNorm (toYoungFunction (nComplement G)) ψ (intervalMeasure T) :=
          eLuxemburgNorm_congr_nnnorm_ae (Eventually.of_forall fun t ↦ by simp)
        rw [hc]; exact OrliczSpace.eLuxemburgNorm_lt_top ψ⟩
    let absΨ := hψ_abs_mem.toOrliczSpace (fun t ↦ |(ψ : ℝ → ℝ) t|)
    have hnorm_absΨ : ‖absΨ‖ = ‖ψ‖ := by
      dsimp only [absΨ]
      have hc := eLuxemburgNorm_congr_nnnorm_ae
        (Φ := toYoungFunction (nComplement G)) (μ := intervalMeasure T)
        (f := fun t ↦ |(ψ : ℝ → ℝ) t|) (g := ψ) (Eventually.of_forall fun t ↦ by simp)
      rw [OrliczSpace.norm_toOrliczSpace, OrliczSpace.norm_def, luxemburgNorm_def,
        luxemburgNorm_def, hc]
    have hpair : ∫ t in Ioc 0 T, |(ψ : ℝ → ℝ) t| =
        ∫ t, ⟪(oneOrl : ℝ → ℝ) t, (absΨ : ℝ → ℝ) t⟫ ∂(intervalMeasure T) := by
      change ∫ t in Ioc 0 T, _ = ∫ t in Ioc 0 T, _
      refine integral_congr_ae ?_
      filter_upwards [h1_ae, OrliczSpace.coeFn_toOrliczSpace hψ_abs_mem] with t ht1 ht2
      dsimp only [absΨ]
      simp only [RCLike.inner_apply, conj_trivial, ht1, ht2, mul_one]
    have hle1 : ∫ t in Ioc 0 T, |(ψ : ℝ → ℝ) t| ≤ 2 * ‖oneOrl‖ * ‖ψ‖ := by
      rw [hpair]
      exact (le_abs_self _).trans ((OrliczSpace.abs_integral_inner_le oneOrl absΨ).trans
        (by rw [hnorm_absΨ]))
    calc ‖toC (u (σ n)) - y₀‖ * ∫ t in Ioc 0 T, |(ψ : ℝ → ℝ) t|
        ≤ ‖toC (u (σ n)) - y₀‖ * (2 * ‖oneOrl‖ * ‖ψ‖) :=
          mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
      _ ≤ (ε / denom) * (2 * ‖oneOrl‖ * ‖ψ‖) :=
          mul_le_mul_of_nonneg_right hyn_dist.le (by positivity)
      _ < (ε / denom) * denom :=
          mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) (div_pos hε hdenom_pos)
      _ = ε := div_mul_cancel₀ ε hdenom_pos.ne'
  have hweak_y₀ : HasWeakCaputoDeriv α T y₀_orlicz w₀ := by
    rw [hasWeakCaputoDeriv_iff]
    refine ⟨0, ?_⟩
    rw [hasWeakCaputoDerivWithInit_iff]
    intro φ hφ_cd hφT
    have hcont_right : ContinuousOn (caputoDerivRight α T φ) (Icc 0 T) :=
      continuousOn_caputoDerivRight_Icc hα1 hT.le hφ_cd
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_right
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cd.continuousOn
    have hmem₁ : MemOrlicz (toYoungFunction (nComplement G))
        (caputoDerivRight α T φ) (intervalMeasure T) := by
      refine memOrlicz_of_bdd_support (Φ := nComplement G) (μ := intervalMeasure T)
        (g := (Ioc 0 T).indicator (caputoDerivRight α T φ))
        (((hcont_right.mono Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc).indicator measurableSet_Ioc)
        measurableSet_Ioc
        (by rw [intervalMeasure_def, Measure.restrict_apply' measurableSet_Ioc]; simp)
        (abs_nonneg M₁)
        (fun t ↦ by
          by_cases ht : t ∈ Ioc 0 T
          · simp only [ht, indicator_of_mem, Real.norm_eq_abs]
            exact (show |caputoDerivRight α T φ t| ≤ M₁ by
              simpa [Real.norm_eq_abs] using hM₁ t (Ioc_subset_Icc_self ht)).trans
              (le_abs_self M₁)
          · simp [ht])
        (fun t ht ↦ indicator_of_notMem ht _) |>.congr_ae ?_
      rw [intervalMeasure_def]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; simp [ht]
    have hmem₂ : MemOrlicz (toYoungFunction (nComplement G)) φ (intervalMeasure T) := by
      refine memOrlicz_of_bdd_support (Φ := nComplement G) (μ := intervalMeasure T)
        (g := (Ioc 0 T).indicator φ)
        (((hφ_cd.continuousOn.mono Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc).indicator measurableSet_Ioc)
        measurableSet_Ioc
        (by rw [intervalMeasure_def, Measure.restrict_apply' measurableSet_Ioc]; simp)
        (abs_nonneg M₂)
        (fun t ↦ by
          by_cases ht : t ∈ Ioc 0 T
          · simp only [ht, indicator_of_mem, Real.norm_eq_abs]
            exact (show |φ t| ≤ M₂ by
              simpa [Real.norm_eq_abs] using hM₂ t (Ioc_subset_Icc_self ht)).trans
              (le_abs_self M₂)
          · simp [ht])
        (fun t ht ↦ indicator_of_notMem ht _) |>.congr_ae ?_
      rw [intervalMeasure_def]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; simp [ht]
    let ψ₁ := hmem₁.toOrliczSpace (caputoDerivRight α T φ)
    let ψ₂ := hmem₂.toOrliczSpace φ
    have hψ₁_ae : (ψ₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] caputoDerivRight α T φ := by
      have h := OrliczSpace.coeFn_toOrliczSpace hmem₁
      change (ψ₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] _ at h
      exact h
    have hψ₂_ae : (ψ₂ : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] φ := by
      have h := OrliczSpace.coeFn_toOrliczSpace hmem₂
      change (ψ₂ : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] _ at h
      exact h
    have heq_n : ∀ n : ℕ,
        (∫ t, ⟪(CaputoOrliczSpace.val (u (σ n)).1 : ℝ → ℝ) t, (ψ₁ : ℝ → ℝ) t⟫
          ∂(intervalMeasure T)) =
        ∫ t, ⟪(CaputoOrliczSpace.caputoDeriv (u (σ n)).1 : ℝ → ℝ) t, (ψ₂ : ℝ → ℝ) t⟫
          ∂(intervalMeasure T) := by
      intro n
      change ∫ t in Ioc 0 T, _ = ∫ t in Ioc 0 T, _
      have hl : (∫ t in Ioc 0 T,
            ⟪(CaputoOrliczSpace.val (u (σ n)).1 : ℝ → ℝ) t, (ψ₁ : ℝ → ℝ) t⟫) =
          ∫ t in Ioc 0 T,
            (CaputoOrliczSpace.val (u (σ n)).1 : ℝ → ℝ) t * caputoDerivRight α T φ t := by
        refine integral_congr_ae ?_
        filter_upwards [hψ₁_ae] with t ht
        simp [RCLike.inner_apply, conj_trivial, ht, mul_comm]
      have hr : (∫ t in Ioc 0 T,
            ⟪(CaputoOrliczSpace.caputoDeriv (u (σ n)).1 : ℝ → ℝ) t, (ψ₂ : ℝ → ℝ) t⟫) =
          ∫ t in Ioc 0 T,
            (CaputoOrliczSpace.caputoDeriv (u (σ n)).1 : ℝ → ℝ) t * φ t := by
        refine integral_congr_ae ?_
        filter_upwards [hψ₂_ae] with t ht
        simp [RCLike.inner_apply, conj_trivial, ht, mul_comm]
      rw [hl, hr]
      simpa only [sub_zero] using (hasWeakCaputoDerivWithInit_iff.1
        (CaputoOrliczZeroSpace.hasWeakCaputoDerivWithInit_zero (u (σ n)))) φ hφ_cd hφT
    have hlim_eq :
        (∫ t, ⟪(y₀_orlicz : ℝ → ℝ) t, (ψ₁ : ℝ → ℝ) t⟫ ∂(intervalMeasure T)) =
        ∫ t, ⟪(w₀ : ℝ → ℝ) t, (ψ₂ : ℝ → ℝ) t⟫ ∂(intervalMeasure T) :=
      tendsto_nhds_unique ((hval_tend_inner ψ₁).congr heq_n) (hw_lim' ψ₂)
    have hl0 : (∫ t, ⟪(y₀_orlicz : ℝ → ℝ) t, (ψ₁ : ℝ → ℝ) t⟫ ∂(intervalMeasure T)) =
        ∫ t in Ioc 0 T, (y₀_orlicz : ℝ → ℝ) t * caputoDerivRight α T φ t := by
      change ∫ t in Ioc 0 T, _ = ∫ t in Ioc 0 T, _
      refine integral_congr_ae ?_
      filter_upwards [hψ₁_ae] with t ht
      simp [RCLike.inner_apply, conj_trivial, ht, mul_comm]
    have hr0 : (∫ t, ⟪(w₀ : ℝ → ℝ) t, (ψ₂ : ℝ → ℝ) t⟫ ∂(intervalMeasure T)) =
        ∫ t in Ioc 0 T, (w₀ : ℝ → ℝ) t * φ t := by
      change ∫ t in Ioc 0 T, _ = ∫ t in Ioc 0 T, _
      refine integral_congr_ae ?_
      filter_upwards [hψ₂_ae] with t ht
      simp [RCLike.inner_apply, conj_trivial, ht, mul_comm]
    simpa only [sub_zero] using hl0.symm.trans (hlim_eq.trans hr0)
  let v₀_amb : CaputoOrliczSpace α T G :=
    CaputoOrliczSpace.mk hα0 hα1 y₀_orlicz w₀ hweak_y₀
  have hv₀_mem : v₀_amb ∈ CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G := by
    by_contra hv₀_not
    obtain ⟨f, u_sep, hf_lt, hfv₀⟩ := geometric_hahn_banach_closed_point
      (Submodule.convex _) (Submodule.isClosed_topologicalClosure _) hv₀_not
    have hu_pos : 0 < u_sep := by simpa using hf_lt 0 (Submodule.zero_mem _)
    have hf_zero : ∀ z ∈ CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G, f z = 0 := by
      intro z hz
      by_contra hfz
      have hmem_smul : ((u_sep + 1) / f z) • z ∈
          CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G :=
        Submodule.smul_mem _ _ hz
      have h1 := hf_lt (((u_sep + 1) / f z) • z) hmem_smul
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfz] at h1
      linarith
    obtain ⟨F_amb, hF_amb, _⟩ := exists_extension_norm_eq (CaputoOrliczSpace α T G) f
    let inlCLM : OrliczSpace ℝ G (intervalMeasure T) →L[ℝ]
        WithLp 2 (OrliczSpace ℝ G (intervalMeasure T) × OrliczSpace ℝ G (intervalMeasure T)) :=
      LinearMap.mkContinuous
        { toFun := fun x ↦ WithLp.toLp 2 (x, 0)
          map_add' := fun x₁ x₂ ↦ WithLp.ofLp_injective 2 (by simp)
          map_smul' := fun r x ↦ WithLp.ofLp_injective 2 (by simp) }
        1
        (fun x ↦ by
          have hsq : ‖WithLp.toLp 2 (x, (0 : OrliczSpace ℝ G (intervalMeasure T)))‖ ^ 2 =
              ‖x‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]; simp
          have hle : ‖WithLp.toLp 2 (x, (0 : OrliczSpace ℝ G (intervalMeasure T)))‖ ≤ ‖x‖ :=
            (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq.le
          rw [one_mul]; exact hle)
    let inrCLM : OrliczSpace ℝ G (intervalMeasure T) →L[ℝ]
        WithLp 2 (OrliczSpace ℝ G (intervalMeasure T) × OrliczSpace ℝ G (intervalMeasure T)) :=
      LinearMap.mkContinuous
        { toFun := fun y ↦ WithLp.toLp 2 (0, y)
          map_add' := fun y₁ y₂ ↦ WithLp.ofLp_injective 2 (by simp)
          map_smul' := fun r y ↦ WithLp.ofLp_injective 2 (by simp) }
        1
        (fun y ↦ by
          have hsq : ‖WithLp.toLp 2 ((0 : OrliczSpace ℝ G (intervalMeasure T)), y)‖ ^ 2 =
              ‖y‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]; simp
          have hle : ‖WithLp.toLp 2 ((0 : OrliczSpace ℝ G (intervalMeasure T)), y)‖ ≤ ‖y‖ :=
            (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq.le
          rw [one_mul]; exact hle)
    let F₁ : StrongDual ℝ (OrliczSpace ℝ G (intervalMeasure T)) := F_amb.comp inlCLM
    let F₂ : StrongDual ℝ (OrliczSpace ℝ G (intervalMeasure T)) := F_amb.comp inrCLM
    have hsplit_F : ∀ p :
        WithLp 2 (OrliczSpace ℝ G (intervalMeasure T) × OrliczSpace ℝ G (intervalMeasure T)),
        F_amb p = F₁ (WithLp.ofLp p).1 + F₂ (WithLp.ofLp p).2 := by
      intro p
      have hp : p = inlCLM (WithLp.ofLp p).1 + inrCLM (WithLp.ofLp p).2 :=
        WithLp.ofLp_injective 2 (by ext <;> simp [inlCLM, inrCLM])
      conv_lhs => rw [hp, map_add]
      rfl
    have := sigmaFinite_intervalMeasure T
    have hpair_of : ∀ {G₁ G₂ : ℝ → ℝ} [Fact (IsNFunction G₁)] [Fact (IsNFunction G₂)],
        nComplement (nComplement G₁) = G₂ → SatisfiesDelta2 (toYoungFunction G₂) →
        ∀ F : StrongDual ℝ (OrliczSpace ℝ G₂ (intervalMeasure T)),
        ∃ ψ : OrliczSpace ℝ (nComplement G₁) (intervalMeasure T),
          ∀ x : OrliczSpace ℝ G₂ (intervalMeasure T),
            F x = ∫ t, ⟪(x : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫ ∂(intervalMeasure T) := by
      intro G₁ G₂ _ _ hnn hΔ₂ F
      subst hnn
      let Λ := F.comp (orliczClosure ℝ (nComplement (nComplement G₁)) (intervalMeasure T)).subtypeL
      obtain ⟨ψ, hψ_eq, _⟩ := OrliczSpace.exists_orliczClosurePairing_eq (Φ := nComplement G₁) Λ
      refine ⟨ψ, fun x ↦ ?_⟩
      have hx_mem : x ∈ orliczClosure ℝ (nComplement (nComplement G₁)) (intervalMeasure T) := by
        rw [OrliczSpace.orliczClosure_eq_top hΔ₂]; trivial
      have h1 : OrliczSpace.orliczClosurePairing ψ ⟨x, hx_mem⟩ = F x := by
        rw [hψ_eq]; rfl
      rw [← h1, OrliczSpace.orliczClosurePairing_apply]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ real_inner_comm _ _)
    obtain ⟨ψ₁, hF₁_int⟩ := hpair_of hG.nComplement_nComplement hΔ2_G F₁
    obtain ⟨ψ₂, hF₂_int⟩ := hpair_of hG.nComplement_nComplement hΔ2_G F₂
    have hf_tend : Tendsto (fun n ↦ f (u (σ n)).1) atTop (𝓝 (f v₀_amb)) := by
      have hrew_n : (fun n ↦ f (u (σ n)).1) = fun n ↦
          (∫ t, ⟪(CaputoOrliczSpace.val (u (σ n)).1 : ℝ → ℝ) t, (ψ₁ : ℝ → ℝ) t⟫
            ∂(intervalMeasure T)) +
          (∫ t, ⟪(CaputoOrliczSpace.caputoDeriv (u (σ n)).1 : ℝ → ℝ) t, (ψ₂ : ℝ → ℝ) t⟫
            ∂(intervalMeasure T)) := by
        ext n
        rw [← hF_amb (u (σ n)).1, hsplit_F, hF₁_int, hF₂_int]
        simp only [CaputoOrliczSpace.val_def, CaputoOrliczSpace.caputoDeriv_def]
      have hrew_v₀ : f v₀_amb =
          (∫ t, ⟪(y₀_orlicz : ℝ → ℝ) t, (ψ₁ : ℝ → ℝ) t⟫ ∂(intervalMeasure T)) +
          (∫ t, ⟪(w₀ : ℝ → ℝ) t, (ψ₂ : ℝ → ℝ) t⟫ ∂(intervalMeasure T)) := by
        rw [← hF_amb v₀_amb, hsplit_F, hF₁_int, hF₂_int]
        dsimp only [v₀_amb]
        rw [← CaputoOrliczSpace.val_def, ← CaputoOrliczSpace.caputoDeriv_def,
          CaputoOrliczSpace.val_mk, CaputoOrliczSpace.caputoDeriv_mk]
      rw [hrew_n, hrew_v₀]
      exact (hval_tend_inner ψ₁).add (hw_lim' ψ₂)
    have hf_const0 : (fun n ↦ f (u (σ n)).1) = fun _ ↦ (0 : ℝ) :=
      funext fun n ↦ hf_zero (u (σ n)).1 (u (σ n)).2
    rw [hf_const0] at hf_tend
    have hfv₀_eq0 : f v₀_amb = 0 := tendsto_nhds_unique hf_tend tendsto_const_nhds
    linarith
  let v₀ : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G := ⟨v₀_amb, hv₀_mem⟩
  have hy₀_eq : toC v₀ = y₀ := by
    ext t
    have hae_ioo : ∀ᵐ s ∂volume, s ∈ Ioo 0 T →
        toC v₀ (projIcc 0 T hT.le s) = y₀ (projIcc 0 T hT.le s) := by
      have hae1 := caputoZeroContRep_ae_eq hα0 hα1 hT G hsc hgMin1 hgMinMax hαg v₀
      dsimp only [toC]
      rw [caputoZeroToContinuous_apply]
      change ∀ᵐ s ∂volume.restrict (Ioc 0 T), _ at hae1
      rw [ae_restrict_iff' measurableSet_Ioc] at hae1
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hy₀_ae
      filter_upwards [hae1, hy₀_ae] with s hs1 hs2 hmem
      obtain ⟨hx, h1⟩ := hs1 (Ioo_subset_Ioc_self hmem)
      have h2 := hs2 (Ioo_subset_Ioc_self hmem)
      have hproj : projIcc 0 T hT.le s = ⟨s, hx⟩ := projIcc_of_mem hT.le hx
      have hv₀_val : CaputoOrliczSpace.val v₀.1 = y₀_orlicz := by
        dsimp only [v₀, v₀_amb]
        exact CaputoOrliczSpace.val_mk hα0 hα1 y₀_orlicz w₀ hweak_y₀
      rw [hproj, ← h1, hv₀_val, h2, hproj]
    have heq_ioo : EqOn (fun s ↦ toC v₀ (projIcc 0 T hT.le s))
        (fun s ↦ y₀ (projIcc 0 T hT.le s)) (Ioo 0 T) := by
      intro s hs
      by_contra hne
      let U := Ioo 0 T ∩ {r : ℝ | toC v₀ (projIcc 0 T hT.le r) ≠ y₀ (projIcc 0 T hT.le r)}
      have hU_open : IsOpen U :=
        isOpen_Ioo.inter (isOpen_ne_fun
          ((toC v₀).continuous.comp continuous_projIcc)
          (y₀.continuous.comp continuous_projIcc))
      have hU_ne : U.Nonempty := ⟨s, hs, hne⟩
      have hvol_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
      have hsub_null : U ⊆ {r : ℝ | ¬ (r ∈ Ioo 0 T →
          toC v₀ (projIcc 0 T hT.le r) = y₀ (projIcc 0 T hT.le r))} := by
        intro r hr himp; exact hr.2 (himp hr.1)
      have hU_null : volume U = 0 := measure_mono_null hsub_null hae_ioo
      exact hvol_pos.ne' hU_null
    have heq_icc : EqOn (fun s ↦ toC v₀ (projIcc 0 T hT.le s))
        (fun s ↦ y₀ (projIcc 0 T hT.le s)) (Icc 0 T) := by
      have hc1 : Continuous (fun s ↦ toC v₀ (projIcc 0 T hT.le s)) :=
        (toC v₀).continuous.comp continuous_projIcc
      have hc2 : Continuous (fun s ↦ y₀ (projIcc 0 T hT.le s)) :=
        y₀.continuous.comp continuous_projIcc
      have hcl := heq_ioo.closure hc1 hc2
      rwa [closure_Ioo hT.ne] at hcl
    have hpt := heq_icc t.2
    simpa [projIcc_of_mem hT.le t.2] using hpt
  refine ⟨v₀, σ, hσ, ?_, ?_⟩
  · dsimp only [σ, Function.comp_def]
    rw [hy₀_eq]
    exact hy_lim
  · dsimp only [v₀, v₀_amb]
    rw [CaputoOrliczSpace.caputoDeriv_mk]
    exact hw_lim'

private lemma continuousMap_nemytskii_diff_pair_tendsto_zero {T : ℝ} (hT : 0 < T)
    {a : ℝ → ℝ → ℝ} (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    {y : ℕ → C(Icc (0 : ℝ) T, ℝ)} {y₀ : C(Icc (0 : ℝ) T, ℝ)}
    (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto
      (fun n ↦ ∫ t in Ioc 0 T,
        (a t (y n (projIcc 0 T hT.le t)) - a t (y₀ (projIcc 0 T hT.le t))) *
          (y n (projIcc 0 T hT.le t) - y₀ (projIcc 0 T hT.le t)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let M_box : ℝ := ‖y₀‖ + 1
  have hcont_a : UniformContinuousOn (Function.uncurry a)
      (Icc (0 : ℝ) T ×ˢ Icc (-M_box) M_box) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (ha.mono (Set.prod_mono_right (subset_univ _)))
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.1 hcont_a
    (δ / (2 * (T + 1) * (2 * M_box + 1) + 1)) (by positivity)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hy 1 zero_lt_one
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hy η hη_pos
  refine eventually_atTop.2 ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hd1 : ‖y n - y₀‖ < 1 := by
    simpa [dist_eq_norm] using hN₁ n (le_trans (le_max_left _ _) hn)
  have hd2 : ‖y n - y₀‖ < η := by
    simpa [dist_eq_norm] using hN₂ n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  have hpt : ∀ t ∈ Ioc 0 T,
      ‖(a t (y n (projIcc 0 T hT.le t)) - a t (y₀ (projIcc 0 T hT.le t))) *
        (y n (projIcc 0 T hT.le t) - y₀ (projIcc 0 T hT.le t))‖ ≤
      (δ / (2 * (T + 1) * (2 * M_box + 1) + 1)) * (2 * M_box) := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul]
    have hdiff_le : |y n (projIcc 0 T hT.le t) - y₀ (projIcc 0 T hT.le t)| ≤ ‖y n - y₀‖ := by
      simpa [Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (y n - y₀) (projIcc 0 T hT.le t)
    have hv0_le : |y₀ (projIcc 0 T hT.le t)| ≤ ‖y₀‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm y₀ (projIcc 0 T hT.le t)
    have hvu_le : |y n (projIcc 0 T hT.le t)| ≤ M_box := by
      have htri := abs_add_le
        (y n (projIcc 0 T hT.le t) - y₀ (projIcc 0 T hT.le t)) (y₀ (projIcc 0 T hT.le t))
      rw [sub_add_cancel] at htri
      dsimp only [M_box]; linarith
    have hpt1 : (t, y n (projIcc 0 T hT.le t)) ∈ Icc (0 : ℝ) T ×ˢ Icc (-M_box) M_box :=
      ⟨Ioc_subset_Icc_self ht, abs_le.1 hvu_le⟩
    have hpt2 : (t, y₀ (projIcc 0 T hT.le t)) ∈ Icc (0 : ℝ) T ×ˢ Icc (-M_box) M_box :=
      ⟨Ioc_subset_Icc_self ht, abs_le.1 (by dsimp only [M_box]; linarith)⟩
    have hdist : dist (t, y n (projIcc 0 T hT.le t)) (t, y₀ (projIcc 0 T hT.le t)) < η := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      exact hdiff_le.trans_lt hd2
    have ha_diff :
        |a t (y n (projIcc 0 T hT.le t)) - a t (y₀ (projIcc 0 T hT.le t))| ≤
          δ / (2 * (T + 1) * (2 * M_box + 1) + 1) := by
      simpa [Real.dist_eq] using (hη _ hpt1 _ hpt2 hdist).le
    have hdiff2 : |y n (projIcc 0 T hT.le t) - y₀ (projIcc 0 T hT.le t)| ≤ 2 * M_box := by
      have h1 : |y n (projIcc 0 T hT.le t) - y₀ (projIcc 0 T hT.le t)| ≤ 1 := hdiff_le.trans hd1.le
      have h2 : (1 : ℝ) ≤ 2 * M_box := by dsimp only [M_box]; linarith [norm_nonneg y₀]
      exact h1.trans h2
    exact mul_le_mul ha_diff hdiff2 (abs_nonneg _) (by positivity)
  have hint_const : IntegrableOn
      (fun _ : ℝ ↦ (δ / (2 * (T + 1) * (2 * M_box + 1) + 1)) * (2 * M_box))
      (Ioc 0 T) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hae_pt :
      (fun t ↦ ‖(a t (y n (projIcc 0 T hT.le t)) - a t (y₀ (projIcc 0 T hT.le t))) *
        (y n (projIcc 0 T hT.le t) - y₀ (projIcc 0 T hT.le t))‖) ≤ᵐ[
          volume.restrict (Ioc 0 T)]
      fun _ ↦ (δ / (2 * (T + 1) * (2 * M_box + 1) + 1)) * (2 * M_box) := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall hpt
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_const
    hae_pt).trans_lt ?_
  rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal hT.le, smul_eq_mul]
  calc T * ((δ / (2 * (T + 1) * (2 * M_box + 1) + 1)) * (2 * M_box))
      ≤ (T + 1) * ((δ / (2 * (T + 1) * (2 * M_box + 1) + 1)) * (2 * M_box + 1)) := by
        gcongr <;> linarith
    _ < δ := by
        have hden : 0 < 2 * (T + 1) * (2 * M_box + 1) + 1 := by positivity
        rw [div_mul_eq_mul_div, mul_div_assoc', div_lt_iff₀ hden]
        nlinarith [show 0 < δ * (T + 1) * (2 * M_box + 1) by positivity, hδ]

private lemma continuousMap_nemytskii_base_pair_tendsto_zero {T : ℝ} (hT : 0 < T)
    {a : ℝ → ℝ → ℝ} (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    {y : ℕ → C(Icc (0 : ℝ) T, ℝ)} {y₀ : C(Icc (0 : ℝ) T, ℝ)}
    (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto
      (fun n ↦ ∫ t in Ioc 0 T,
        a t (y₀ (projIcc 0 T hT.le t)) *
          (y n (projIcc 0 T hT.le t) - y₀ (projIcc 0 T hT.le t)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let M_box : ℝ := ‖y₀‖ + 1
  obtain ⟨M_a, hM_a⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) T ×ˢ Icc (-M_box) M_box) (ha.mono (Set.prod_mono_right (subset_univ _)))
  let M_a' : ℝ := max M_a 1
  have hMa_pos : 0 < M_a' := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy (δ / (M_a' * (T + 1))) (by positivity)
  refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
  have hd : ‖y n - y₀‖ < δ / (M_a' * (T + 1)) := by
    simpa [dist_eq_norm] using hN n hn
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  have hpt : ∀ t ∈ Ioc 0 T,
      ‖a t (y₀ (projIcc 0 T hT.le t)) *
        (y n (projIcc 0 T hT.le t) - y₀ (projIcc 0 T hT.le t))‖ ≤
      M_a' * ‖y n - y₀‖ := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul]
    have hv0_le : |y₀ (projIcc 0 T hT.le t)| ≤ M_box := by
      have h1 : |y₀ (projIcc 0 T hT.le t)| ≤ ‖y₀‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm y₀ (projIcc 0 T hT.le t)
      dsimp only [M_box]; linarith
    have ha_le : |a t (y₀ (projIcc 0 T hT.le t))| ≤ M_a' := by
      have hpt_mem : (t, y₀ (projIcc 0 T hT.le t)) ∈ Icc (0 : ℝ) T ×ˢ Icc (-M_box) M_box :=
        ⟨Ioc_subset_Icc_self ht, abs_le.1 hv0_le⟩
      have h1 : |a t (y₀ (projIcc 0 T hT.le t))| ≤ M_a := by
        simpa [Real.norm_eq_abs, Function.uncurry] using hM_a _ hpt_mem
      exact h1.trans (le_max_left _ _)
    have hdiff_le : |y n (projIcc 0 T hT.le t) - y₀ (projIcc 0 T hT.le t)| ≤ ‖y n - y₀‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (y n - y₀) (projIcc 0 T hT.le t)
    exact mul_le_mul ha_le hdiff_le (abs_nonneg _) hMa_pos.le
  have hint_const : IntegrableOn (fun _ : ℝ ↦ M_a' * ‖y n - y₀‖) (Ioc 0 T) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hae_pt :
      (fun t ↦ ‖a t (y₀ (projIcc 0 T hT.le t)) *
        (y n (projIcc 0 T hT.le t) - y₀ (projIcc 0 T hT.le t))‖) ≤ᵐ[
          volume.restrict (Ioc 0 T)]
      fun _ ↦ M_a' * ‖y n - y₀‖ := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall hpt
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_const
    hae_pt).trans_lt ?_
  rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal hT.le, smul_eq_mul]
  calc T * (M_a' * ‖y n - y₀‖)
      ≤ (T + 1) * (M_a' * ‖y n - y₀‖) := by gcongr; linarith
    _ < (T + 1) * (M_a' * (δ / (M_a' * (T + 1)))) := by gcongr
    _ = δ := by
        have hden : M_a' * (T + 1) ≠ 0 := by positivity
        field_simp [hden]

private lemma energyFunctional_deriv_gap_tendsto_zero {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    {c : ℝ} {u : ℕ → CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G}
    {v₀ : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G}
    {ρ : ℕ → ℕ} {R : ℝ} (hR : ∀ n : ℕ, ‖u n‖ ≤ R)
    (huρ : TauCeti.IsPalaisSmaleSeqAt
      (energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a) c (u ∘ ρ))
    (hy_lim' : Tendsto
      (fun n ↦ caputoZeroToContinuous hα0 hα1 hT G
        (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax)
        hgMin1 hgMinMax hαg (u (ρ n)))
      atTop
      (𝓝 (caputoZeroToContinuous hα0 hα1 hT G
        (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax)
        hgMin1 hgMinMax hαg v₀)))
    (hw_lim' : ∀ ψ : OrliczSpace ℝ (nComplement G) (intervalMeasure T),
      Tendsto (fun n ↦ ∫ t,
        ⟪(CaputoOrliczSpace.caputoDeriv (u (ρ n)).1 : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫
          ∂(intervalMeasure T))
        atTop (𝓝 (∫ t,
          ⟪(CaputoOrliczSpace.caputoDeriv v₀.1 : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫
            ∂(intervalMeasure T)))) :
    Tendsto
      (fun n ↦ ∫ t in Ioc 0 T,
        (oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv (u (ρ n)).1 : ℝ → ℝ) t) -
          oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v₀.1 : ℝ → ℝ) t)) *
          ((CaputoOrliczSpace.caputoDeriv (u (ρ n)).1 : ℝ → ℝ) t -
            (CaputoOrliczSpace.caputoDeriv v₀.1 : ℝ → ℝ) t))
      atTop (𝓝 0) := by
  let toC := caputoZeroToContinuous hα0 hα1 hT G
    (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax) hgMin1 hgMinMax hαg
  let J := energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a
  let w := CaputoOrliczSpace.caputoDeriv v₀.1
  let wSeq : ℕ → OrliczSpace ℝ G (intervalMeasure T) :=
    fun n ↦ CaputoOrliczSpace.caputoDeriv (u (ρ n)).1
  let ψ_w := derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax w
  have hψ_w_ae : (ψ_w : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)]
      fun t ↦ oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t) := by
    have h := derivNemytskiiOrlicz_ae_eq hϕ hG_eq hsim hgMin1 hgMinMax w
    change (ψ_w : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] _ at h
    exact h
  have hweak_term : Tendsto
      (fun n ↦ ∫ t in Ioc 0 T,
        oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t) * ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t))
      atTop (𝓝 0) := by
    have hrew : (fun n ↦ ∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t) * ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t)) =
        fun n ↦
          (∫ t, ⟪(wSeq n : ℝ → ℝ) t, (ψ_w : ℝ → ℝ) t⟫ ∂(intervalMeasure T)) -
          (∫ t, ⟪(w : ℝ → ℝ) t, (ψ_w : ℝ → ℝ) t⟫ ∂(intervalMeasure T)) := by
      ext n
      have hi1 := OrliczSpace.integrable_inner (wSeq n) ψ_w
      have hi2 := OrliczSpace.integrable_inner w ψ_w
      rw [← integral_sub hi1 hi2]
      change ∫ t in Ioc 0 T, _ = ∫ t in Ioc 0 T, _
      refine integral_congr_ae ?_
      filter_upwards [hψ_w_ae] with t ht
      simp only [RCLike.inner_apply, conj_trivial, ht]
      ring
    rw [hrew, ← sub_self (∫ t, ⟪(w : ℝ → ℝ) t, (ψ_w : ℝ → ℝ) t⟫ ∂(intervalMeasure T))]
    exact (hw_lim' ψ_w).sub tendsto_const_nhds
  let B_diff : ℝ := R + ‖v₀‖ + 1
  have hB_pos : 0 < B_diff := by
    dsimp only [B_diff]; linarith [hR 0, norm_nonneg (u 0), norm_nonneg v₀]
  have hdiff_bdd : ∀ n : ℕ, ‖u (ρ n) - v₀‖ ≤ B_diff := fun n ↦ by
    calc ‖u (ρ n) - v₀‖ ≤ ‖u (ρ n)‖ + ‖v₀‖ := norm_sub_le _ _
      _ ≤ R + ‖v₀‖ := add_le_add_left (hR (ρ n)) ‖v₀‖
      _ ≤ B_diff := by dsimp only [B_diff]; linarith
  have hfd_pair : Tendsto (fun n ↦ fderiv ℝ J (u (ρ n)) (u (ρ n) - v₀)) atTop (𝓝 0) := by
    rw [TauCeti.isPalaisSmaleSeqAt_iff] at huρ
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 huρ.2 (δ / B_diff) (div_pos hδ hB_pos)
    refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    have hfd_n : ‖fderiv ℝ J ((u ∘ ρ) n)‖ < δ / B_diff := by
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hN n hn
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ J (u (ρ n)) (u (ρ n) - v₀)‖
        ≤ ‖fderiv ℝ J (u (ρ n))‖ * ‖u (ρ n) - v₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ J (u (ρ n))‖ * B_diff :=
        mul_le_mul_of_nonneg_left (hdiff_bdd n) (norm_nonneg _)
      _ < (δ / B_diff) * B_diff := mul_lt_mul_of_pos_right hfd_n hB_pos
      _ = δ := div_mul_cancel₀ δ hB_pos.ne'
  have h1_tend : Tendsto
      (fun n ↦ ∫ t in Ioc 0 T,
        oddNFunctionDeriv ϕ ((wSeq n : ℝ → ℝ) t) * ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t))
      atTop (𝓝 0) := by
    have hrew : (fun n ↦ ∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((wSeq n : ℝ → ℝ) t) * ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t)) =
        fun n ↦ fderiv ℝ J (u (ρ n)) (u (ρ n) - v₀) +
          (∫ t in Ioc 0 T,
            (a t (toC (u (ρ n)) (projIcc 0 T hT.le t)) - a t (toC v₀ (projIcc 0 T hT.le t))) *
              (toC (u (ρ n)) (projIcc 0 T hT.le t) - toC v₀ (projIcc 0 T hT.le t))) +
          (∫ t in Ioc 0 T,
            a t (toC v₀ (projIcc 0 T hT.le t)) *
              (toC (u (ρ n)) (projIcc 0 T hT.le t) - toC v₀ (projIcc 0 T hT.le t))) := by
      ext n
      have hfd_n : fderiv ℝ J (u (ρ n)) (u (ρ n) - v₀) =
          (∫ t in Ioc 0 T,
            oddNFunctionDeriv ϕ ((wSeq n : ℝ → ℝ) t) *
              (CaputoOrliczSpace.caputoDeriv (u (ρ n) - v₀).1 : ℝ → ℝ) t) -
          (∫ t in Ioc 0 T,
            a t (toC (u (ρ n)) (projIcc 0 T hT.le t)) *
              toC (u (ρ n) - v₀) (projIcc 0 T hT.le t)) := by
        dsimp only [J, toC, wSeq]
        rw [caputoZeroToContinuous_apply, caputoZeroToContinuous_apply]
        exact fderiv_energyFunctional_apply hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha
          (u (ρ n)) (u (ρ n) - v₀)
      have hderiv_sub_ae :
          (CaputoOrliczSpace.caputoDeriv (u (ρ n) - v₀).1 : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioc 0 T)]
          fun t ↦ (wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t := by
        rw [AddSubgroupClass.coe_sub, CaputoOrliczSpace.caputoDeriv_sub]
        have h := OrliczSpace.coeFn_sub (wSeq n) w
        change ((wSeq n - w : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioc 0 T)] _ at h
        exact h
      have hint_lhs :
          (∫ t in Ioc 0 T,
            oddNFunctionDeriv ϕ ((wSeq n : ℝ → ℝ) t) *
              (CaputoOrliczSpace.caputoDeriv (u (ρ n) - v₀).1 : ℝ → ℝ) t) =
          ∫ t in Ioc 0 T,
            oddNFunctionDeriv ϕ ((wSeq n : ℝ → ℝ) t) *
              ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t) := by
        refine integral_congr_ae ?_
        filter_upwards [hderiv_sub_ae] with t ht
        rw [ht]
      have htoC_sub : toC (u (ρ n) - v₀) = toC (u (ρ n)) - toC v₀ := map_sub toC _ _
      have hcont_a_un : ContinuousOn
          (fun t : ℝ ↦ a t (toC (u (ρ n)) (projIcc 0 T hT.le t))) (Icc 0 T) :=
        ha.comp (continuousOn_id.prodMk
          ((toC (u (ρ n))).continuous.comp continuous_projIcc).continuousOn)
          fun t ht ↦ ⟨ht, trivial⟩
      have hcont_a_v0 : ContinuousOn
          (fun t : ℝ ↦ a t (toC v₀ (projIcc 0 T hT.le t))) (Icc 0 T) :=
        ha.comp (continuousOn_id.prodMk
          ((toC v₀).continuous.comp continuous_projIcc).continuousOn)
          fun t ht ↦ ⟨ht, trivial⟩
      have hcont_diff : Continuous (fun t : ℝ ↦
          toC (u (ρ n)) (projIcc 0 T hT.le t) - toC v₀ (projIcc 0 T hT.le t)) :=
        ((toC (u (ρ n))).continuous.comp continuous_projIcc).sub
          ((toC v₀).continuous.comp continuous_projIcc)
      have hi_a1 : IntegrableOn
          (fun t ↦ (a t (toC (u (ρ n)) (projIcc 0 T hT.le t)) -
              a t (toC v₀ (projIcc 0 T hT.le t))) *
            (toC (u (ρ n)) (projIcc 0 T hT.le t) - toC v₀ (projIcc 0 T hT.le t)))
          (Ioc 0 T) volume :=
        ((hcont_a_un.sub hcont_a_v0).mul hcont_diff.continuousOn).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      have hi_a2 : IntegrableOn
          (fun t ↦ a t (toC v₀ (projIcc 0 T hT.le t)) *
            (toC (u (ρ n)) (projIcc 0 T hT.le t) - toC v₀ (projIcc 0 T hT.le t)))
          (Ioc 0 T) volume :=
        (hcont_a_v0.mul hcont_diff.continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hsum_a :
          (∫ t in Ioc 0 T,
            (a t (toC (u (ρ n)) (projIcc 0 T hT.le t)) - a t (toC v₀ (projIcc 0 T hT.le t))) *
              (toC (u (ρ n)) (projIcc 0 T hT.le t) - toC v₀ (projIcc 0 T hT.le t))) +
          (∫ t in Ioc 0 T,
            a t (toC v₀ (projIcc 0 T hT.le t)) *
              (toC (u (ρ n)) (projIcc 0 T hT.le t) - toC v₀ (projIcc 0 T hT.le t))) =
          ∫ t in Ioc 0 T,
            a t (toC (u (ρ n)) (projIcc 0 T hT.le t)) *
              toC (u (ρ n) - v₀) (projIcc 0 T hT.le t) := by
        rw [← integral_add hi_a1 hi_a2]
        refine integral_congr_ae ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun t _ ↦ ?_
        rw [htoC_sub, ContinuousMap.sub_apply]
        ring
      linarith
    rw [hrew]
    convert (hfd_pair.add (continuousMap_nemytskii_diff_pair_tendsto_zero hT ha hy_lim')).add
      (continuousMap_nemytskii_base_pair_tendsto_zero hT ha hy_lim') using 2
    ring
  have hD_rew :
      (fun n ↦ ∫ t in Ioc 0 T,
        (oddNFunctionDeriv ϕ ((wSeq n : ℝ → ℝ) t) - oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t)) *
          ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t)) =
      fun n ↦
        (∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((wSeq n : ℝ → ℝ) t) * ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t)) -
        (∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t) * ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t)) := by
    ext n
    have h1 := integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax (wSeq n) (wSeq n)
    have h2 := integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax (wSeq n) w
    have h3 := integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax w (wSeq n)
    have h4 := integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax w w
    have h12 : IntegrableOn
        (fun t ↦ oddNFunctionDeriv ϕ ((wSeq n : ℝ → ℝ) t) *
          ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t)) (Ioc 0 T) volume :=
      (h1.sub h2).congr (Eventually.of_forall fun t ↦ by dsimp; ring)
    have h34 : IntegrableOn
        (fun t ↦ oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t) *
          ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t)) (Ioc 0 T) volume :=
      (h3.sub h4).congr (Eventually.of_forall fun t ↦ by dsimp; ring)
    rw [← integral_sub h12 h34]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp; ring)
  rw [hD_rew]
  convert h1_tend.sub hweak_term using 2; ring

private lemma not_caputoDeriv_gap_of_weak_and_monotone_gap {T gMin gMax R r : ℝ} (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ)
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hconv : ConvexOn ℝ (Ici 0) (fun s : ℝ ↦ G (Real.sqrt s)))
    (hr_pos : 0 < r) (hr_le_one : r ≤ 1)
    {w : OrliczSpace ℝ G (intervalMeasure T)}
    {wSeq : ℕ → OrliczSpace ℝ G (intervalMeasure T)}
    (hw_bdd : ∀ n : ℕ, ‖wSeq n‖ ≤ R)
    (hgap : ∀ n : ℕ, r ≤ ‖((1 : ℝ) / 2) • (wSeq n - w)‖)
    (hw_lim' : ∀ ψ : OrliczSpace ℝ (nComplement G) (intervalMeasure T),
      Tendsto (fun n ↦ ∫ t, ⟪(wSeq n : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫ ∂(intervalMeasure T))
        atTop (𝓝 (∫ t, ⟪(w : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫ ∂(intervalMeasure T))))
    (hD_int_tend : Tendsto
      (fun n ↦ ∫ t in Ioc 0 T,
        (oddNFunctionDeriv ϕ ((wSeq n : ℝ → ℝ) t) - oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t)) *
          ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t))
      atTop (𝓝 0)) : False := by
  have hG : IsNFunction G := Fact.out
  have hΔ2_G : SatisfiesDelta2 (toYoungFunction G) :=
    (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax).satisfiesDelta2 hG hgMinMax
  have hmid_mod_ge : ∀ n : ℕ,
      r ^ gMax ≤ ∫ t in Ioc 0 T, G (((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t) / 2) := by
    intro n
    let z_n : OrliczSpace ℝ G (intervalMeasure T) := ((1 : ℝ) / 2) • (wSeq n - w)
    have hz_ae : (z_n : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)]
        fun t ↦ ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t) / 2 := by
      have h1 := OrliczSpace.coeFn_smul ((1 : ℝ) / 2) (wSeq n - w)
      have h2 := OrliczSpace.coeFn_sub (wSeq n) w
      change (z_n : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] _ at h1
      change ((wSeq n - w : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioc 0 T)] _ at h2
      filter_upwards [h1, h2] with t ht1 ht2
      dsimp only [z_n]; rw [ht1, Pi.smul_apply, smul_eq_mul, ht2, Pi.sub_apply]; ring
    have hmem_z : MemOrlicz (toYoungFunction (nFunctionOfDensity ϕ))
        (z_n : ℝ → ℝ) (intervalMeasure T) := by
      simpa [hG_eq] using OrliczSpace.memOrlicz z_n
    have hlow := simonenkoLower_luxemburgNorm_le_integral hϕ.isNFunction (by linarith) hgMinMax
      (hϕ.hasScalingBounds (by linarith) hgMinMax (by rwa [← hG_eq])) hmem_z
    have hnorm_z :
        luxemburgNorm (nFunctionOfDensity ϕ) (z_n : ℝ → ℝ) (intervalMeasure T) = ‖z_n‖ := by
      rw [OrliczSpace.norm_def, ← hG_eq]
    rw [hnorm_z] at hlow
    have hint_eq : (∫ t, nFunctionOfDensity ϕ ‖(z_n : ℝ → ℝ) t‖ ∂(intervalMeasure T)) =
        ∫ t in Ioc 0 T, G (((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t) / 2) := by
      change ∫ t in Ioc 0 T, nFunctionOfDensity ϕ ‖(z_n : ℝ → ℝ) t‖ = _
      rw [← hG_eq]
      refine integral_congr_ae ?_
      filter_upwards [hz_ae] with t ht
      rw [ht, Real.norm_eq_abs]
      rcases le_total 0 (((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t) / 2) with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, hG.even]
    rw [hint_eq] at hlow
    by_cases hz1 : ‖z_n‖ < 1
    · rw [simonenkoLower_of_le_one (by linarith) hgMinMax (norm_nonneg _) hz1.le] at hlow
      exact (Real.rpow_le_rpow hr_pos.le (hgap n) (by linarith)).trans hlow
    · push Not at hz1
      rw [simonenkoLower_of_one_le hgMinMax hz1] at hlow
      exact (Real.rpow_le_one hr_pos.le hr_le_one (by linarith)).trans
        ((Real.one_le_rpow hz1 (by linarith)).trans hlow)
  let D_n : ℕ → ℝ → ℝ := fun n t ↦
    (oddNFunctionDeriv ϕ ((wSeq n : ℝ → ℝ) t) - oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t)) *
      ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t)
  have hD_nonneg : ∀ n t, 0 ≤ D_n n t := fun n t ↦ by
    dsimp only [D_n]
    rcases le_total ((w : ℝ → ℝ) t) ((wSeq n : ℝ → ℝ) t) with hle | hle
    · exact mul_nonneg (sub_nonneg.2 (monotone_oddNFunctionDeriv hϕ hle)) (sub_nonneg.2 hle)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.2 (monotone_oddNFunctionDeriv hϕ hle)) (sub_nonpos.2 hle)
  let δ₀ : ℝ := r ^ gMax
  have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos hr_pos _
  let η : ℝ := δ₀ / (2 * (T + 1))
  have hη_pos : 0 < η := by positivity
  have hg_int_of : ∀ v : OrliczSpace ℝ G (intervalMeasure T),
      IntegrableOn (fun t ↦ G ((v : ℝ → ℝ) t)) (Ioc 0 T) volume := by
    intro v
    have h := integrable_nFunction_of_orlicz hΔ2_G v
    change Integrable (fun t ↦ G ‖(v : ℝ → ℝ) t‖) (volume.restrict (Ioc 0 T)) at h
    refine h.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs]
    rcases le_total 0 ((v : ℝ → ℝ) t) with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, hG.even]
  have hconv_upper : ∀ n : ℕ,
      (∫ t in Ioc 0 T, G ((wSeq n : ℝ → ℝ) t)) - (∫ t in Ioc 0 T, G ((w : ℝ → ℝ) t)) ≤
        ∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((wSeq n : ℝ → ℝ) t) * ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t) := by
    intro n
    have hg1 := hg_int_of (wSeq n); have hg2 := hg_int_of w
    have h1 := integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax (wSeq n) (wSeq n)
    have h2 := integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax (wSeq n) w
    rw [← integral_sub hg1 hg2]
    refine integral_mono_ae (hg1.sub hg2) ((h1.sub h2).congr
      (Eventually.of_forall fun t ↦ by dsimp; ring)) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t _ ↦ ?_
    have hsub := nFunction_sub_le_deriv_mul hϕ ((wSeq n : ℝ → ℝ) t) ((w : ℝ → ℝ) t)
    rwa [← hG_eq] at hsub
  have hmid_ineq : ∀ n : ℕ,
      (∫ t in Ioc 0 T, G (((wSeq n : ℝ → ℝ) t + (w : ℝ → ℝ) t) / 2)) + δ₀ ≤
        (1 / 2) * ((∫ t in Ioc 0 T, G ((wSeq n : ℝ → ℝ) t)) +
          (∫ t in Ioc 0 T, G ((w : ℝ → ℝ) t))) +
        (δ₀ / 4 + (1 / (8 * η)) * (∫ t in Ioc 0 T, D_n n t)) := by
    intro n
    have hg1 := hg_int_of (wSeq n); have hg2 := hg_int_of w
    have hg_add : IntegrableOn (fun t ↦ G (((wSeq n : ℝ → ℝ) t + (w : ℝ → ℝ) t) / 2))
        (Ioc 0 T) volume := by
      refine (hg_int_of (((1 : ℝ) / 2) • (wSeq n + w))).congr ?_
      rw [← intervalMeasure_def T]
      filter_upwards [OrliczSpace.coeFn_smul ((1 : ℝ) / 2) (wSeq n + w),
        OrliczSpace.coeFn_add (wSeq n) w] with t ht1 ht2
      rw [ht1, Pi.smul_apply, smul_eq_mul, ht2, Pi.add_apply]
      congr 1; ring
    have hg_sub : IntegrableOn (fun t ↦ G (((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t) / 2))
        (Ioc 0 T) volume := by
      refine (hg_int_of (((1 : ℝ) / 2) • (wSeq n - w))).congr ?_
      rw [← intervalMeasure_def T]
      filter_upwards [OrliczSpace.coeFn_smul ((1 : ℝ) / 2) (wSeq n - w),
        OrliczSpace.coeFn_sub (wSeq n) w] with t ht1 ht2
      rw [ht1, Pi.smul_apply, smul_eq_mul, ht2, Pi.sub_apply]
      congr 1; ring
    have hD_int : IntegrableOn (D_n n) (Ioc 0 T) volume := by
      have h1 := integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax (wSeq n) (wSeq n)
      have h2 := integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax (wSeq n) w
      have h3 := integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax w (wSeq n)
      have h4 := integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax w w
      exact ((h1.sub h2).sub (h3.sub h4)).congr (Eventually.of_forall fun t ↦ by dsimp [D_n]; ring)
    have hrhs_int : IntegrableOn
        (fun t ↦ (1 / 2) * (G ((wSeq n : ℝ → ℝ) t) + G ((w : ℝ → ℝ) t)) +
          (1 / 2) * (η + (1 / (4 * η)) * D_n n t)) (Ioc 0 T) volume :=
      ((hg1.add hg2).const_mul (1 / 2)).add
        (((integrableOn_const (C := η) (hs := measure_Ioc_lt_top.ne)).add
          (hD_int.const_mul (1 / (4 * η)))).const_mul (1 / 2))
    have hpt_le : ∀ t ∈ Ioc 0 T,
        G (((wSeq n : ℝ → ℝ) t + (w : ℝ → ℝ) t) / 2) +
          G (((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t) / 2) ≤
        (1 / 2) * (G ((wSeq n : ℝ → ℝ) t) + G ((w : ℝ → ℝ) t)) +
          (1 / 2) * (η + (1 / (4 * η)) * D_n n t) := by
      intro t _
      have h1 := midpoint_add_sub_le_of_convex_sqrt hG hconv
        ((wSeq n : ℝ → ℝ) t) ((w : ℝ → ℝ) t)
      have hrem_nn : 0 ≤ (1 / (4 * η)) * D_n n t :=
        mul_nonneg (by positivity) (hD_nonneg n t)
      linarith
    have hint_le := integral_mono_of_nonneg
      (f := fun t ↦ G (((wSeq n : ℝ → ℝ) t + (w : ℝ → ℝ) t) / 2) +
        G (((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t) / 2))
      (Eventually.of_forall fun t ↦ add_nonneg (hG.nonneg _) (hG.nonneg _))
      hrhs_int
      (by rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
          exact Eventually.of_forall hpt_le)
    rw [integral_add hg_add hg_sub,
      integral_add (f := fun t ↦ (1 / 2) * (G ((wSeq n : ℝ → ℝ) t) + G ((w : ℝ → ℝ) t)))
        (g := fun t ↦ (1 / 2) * (η + (1 / (4 * η)) * D_n n t))
        ((hg1.add hg2).const_mul (1 / 2))
        (((integrableOn_const (C := η) (hs := measure_Ioc_lt_top.ne)).add
          (hD_int.const_mul (1 / (4 * η)))).const_mul (1 / 2)),
      integral_const_mul, integral_add hg1 hg2,
      integral_const_mul,
      integral_add (f := fun _ : ℝ ↦ η) (g := fun t ↦ (1 / (4 * η)) * D_n n t)
        (integrableOn_const (C := η) (hs := measure_Ioc_lt_top.ne))
        (hD_int.const_mul (1 / (4 * η))),
      integral_const_mul, integral_const, Measure.real_def, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le, smul_eq_mul] at hint_le
    have hηT : (1 / 2) * (T * η) ≤ δ₀ / 4 := by
      dsimp only [η]
      have hT_le : T ≤ T + 1 := by linarith
      calc (1 / 2) * (T * (δ₀ / (2 * (T + 1))))
          ≤ (1 / 2) * ((T + 1) * (δ₀ / (2 * (T + 1)))) := by gcongr
        _ = δ₀ / 4 := by field_simp [show T + 1 ≠ 0 by positivity]; ring
    have hlin : (1 / 2) * (T * η + (1 / (4 * η)) * ∫ t in Ioc 0 T, D_n n t) =
        (1 / 2) * (T * η) + (1 / (8 * η)) * ∫ t in Ioc 0 T, D_n n t := by ring
    linarith [hmid_mod_ge n]
  have h1_tend : Tendsto
      (fun n ↦ ∫ t in Ioc 0 T,
        oddNFunctionDeriv ϕ ((wSeq n : ℝ → ℝ) t) * ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t))
      atTop (𝓝 0) := by
    let ψ_w := derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax w
    have hψ_w_ae : (ψ_w : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)]
        fun t ↦ oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t) := by
      have h := derivNemytskiiOrlicz_ae_eq hϕ hG_eq hsim hgMin1 hgMinMax w
      change (ψ_w : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] _ at h
      exact h
    have hweak_term : Tendsto
        (fun n ↦ ∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t) * ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t))
        atTop (𝓝 0) := by
      have hrew : (fun n ↦ ∫ t in Ioc 0 T,
            oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t) * ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t)) =
          fun n ↦
            (∫ t, ⟪(wSeq n : ℝ → ℝ) t, (ψ_w : ℝ → ℝ) t⟫ ∂(intervalMeasure T)) -
            (∫ t, ⟪(w : ℝ → ℝ) t, (ψ_w : ℝ → ℝ) t⟫ ∂(intervalMeasure T)) := by
        ext n
        have hi1 := OrliczSpace.integrable_inner (wSeq n) ψ_w
        have hi2 := OrliczSpace.integrable_inner w ψ_w
        rw [← integral_sub hi1 hi2]
        change ∫ t in Ioc 0 T, _ = ∫ t in Ioc 0 T, _
        refine integral_congr_ae ?_
        filter_upwards [hψ_w_ae] with t ht
        simp only [RCLike.inner_apply, conj_trivial, ht]
        ring
      rw [hrew, ← sub_self (∫ t, ⟪(w : ℝ → ℝ) t, (ψ_w : ℝ → ℝ) t⟫ ∂(intervalMeasure T))]
      exact (hw_lim' ψ_w).sub tendsto_const_nhds
    have hsum_eq :
        (fun n ↦ ∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((wSeq n : ℝ → ℝ) t) * ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t)) =
        fun n ↦ (∫ t in Ioc 0 T, D_n n t) +
          (∫ t in Ioc 0 T,
            oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t) * ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t)) := by
      ext n
      have h1 := integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax (wSeq n) (wSeq n)
      have h2 := integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax (wSeq n) w
      have h3 := integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax w (wSeq n)
      have h4 := integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax w w
      have hD_int : IntegrableOn (D_n n) (Ioc 0 T) volume :=
        ((h1.sub h2).sub (h3.sub h4)).congr (Eventually.of_forall fun t ↦ by dsimp [D_n]; ring)
      have h34 : IntegrableOn
          (fun t ↦ oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t) *
            ((wSeq n : ℝ → ℝ) t - (w : ℝ → ℝ) t)) (Ioc 0 T) volume :=
        (h3.sub h4).congr (Eventually.of_forall fun t ↦ by dsimp; ring)
      rw [← integral_add hD_int h34]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp [D_n]; ring)
    have hadd0 := hD_int_tend.add hweak_term
    rw [add_zero] at hadd0
    rwa [hsum_eq]
  have hev_upper : ∀ᶠ n in atTop,
      (∫ t in Ioc 0 T, G (((wSeq n : ℝ → ℝ) t + (w : ℝ → ℝ) t) / 2)) + δ₀ / 4 ≤
        ∫ t in Ioc 0 T, G ((w : ℝ → ℝ) t) := by
    have h1 : ∀ᶠ n in atTop, (1 / (8 * η)) * (∫ t in Ioc 0 T, D_n n t) < δ₀ / 4 := by
      have ht := hD_int_tend.const_mul (1 / (8 * η))
      rw [mul_zero] at ht
      exact (Metric.tendsto_nhds.1 ht (δ₀ / 4) (by positivity)).mono fun n hn ↦ by
        rw [Real.dist_eq, sub_zero] at hn
        exact (le_abs_self _).trans_lt hn
    have h2 : ∀ᶠ n in atTop,
        (1 / 2) * ((∫ t in Ioc 0 T, G ((wSeq n : ℝ → ℝ) t)) -
          (∫ t in Ioc 0 T, G ((w : ℝ → ℝ) t))) < δ₀ / 4 := by
      have ht := ((Metric.tendsto_nhds.1 h1_tend (δ₀ / 2) (by positivity)).mono fun n hn ↦ by
        rw [Real.dist_eq, sub_zero] at hn
        exact (hconv_upper n).trans_lt ((le_abs_self _).trans_lt hn))
      exact ht.mono fun n hn ↦ by linarith
    filter_upwards [h1, h2] with n hn1 hn2
    linarith [hmid_ineq n]
  let mSeq : ℕ → OrliczSpace ℝ G (intervalMeasure T) := fun n ↦ ((1 : ℝ) / 2) • (wSeq n + w)
  have hm_weak : ∀ ψ : OrliczSpace ℝ (nComplement G) (intervalMeasure T),
      Tendsto (fun n ↦ ∫ t, ⟪(mSeq n : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫ ∂(intervalMeasure T))
        atTop (𝓝 (∫ t, ⟪(w : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫ ∂(intervalMeasure T))) := by
    intro ψ
    have hrew : (fun n ↦ ∫ t, ⟪(mSeq n : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫ ∂(intervalMeasure T)) =
        fun n ↦ (1 / 2) *
          ((∫ t, ⟪(wSeq n : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫ ∂(intervalMeasure T)) +
            (∫ t, ⟪(w : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫ ∂(intervalMeasure T))) := by
      ext n
      have h1 := OrliczSpace.coeFn_smul ((1 : ℝ) / 2) (wSeq n + w)
      have h2 := OrliczSpace.coeFn_add (wSeq n) w
      have hi1 := OrliczSpace.integrable_inner (wSeq n) ψ
      have hi2 := OrliczSpace.integrable_inner w ψ
      rw [← integral_add hi1 hi2, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [h1, h2] with t ht1 ht2
      dsimp only [mSeq]
      rw [ht1, Pi.smul_apply, smul_eq_mul, ht2, Pi.add_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [hrew]
    have hlim2 := ((hw_lim' ψ).add
      (tendsto_const_nhds
        (x := ∫ t, ⟪(w : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫ ∂(intervalMeasure T)))).const_mul (1 / 2)
    convert hlim2 using 2
    ring
  have hm_int : ∀ n : ℕ, Integrable (fun t ↦ G ‖(mSeq n : ℝ → ℝ) t‖) (intervalMeasure T) :=
    fun n ↦ integrable_nFunction_of_orlicz hΔ2_G (mSeq n)
  have hR0 : 0 ≤ R := (norm_nonneg (wSeq 0)).trans (hw_bdd 0)
  let B_m : ℝ := max ((R + ‖w‖) ^ gMin) ((R + ‖w‖) ^ gMax) + 1
  have hm_bdd : ∀ n : ℕ, ∫ t, G ‖(mSeq n : ℝ → ℝ) t‖ ∂(intervalMeasure T) ≤ B_m := by
    intro n
    have hnorm_m : ‖mSeq n‖ ≤ R + ‖w‖ := by
      dsimp only [mSeq]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hw_n : ‖wSeq n‖ ≤ R := hw_bdd n
      calc (1 / 2) * ‖wSeq n + w‖
          ≤ (1 / 2) * (‖wSeq n‖ + ‖w‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        _ ≤ (1 / 2) * (R + ‖w‖) := by linarith
        _ ≤ R + ‖w‖ := by linarith [norm_nonneg w]
    have hmem_m : MemOrlicz (toYoungFunction (nFunctionOfDensity ϕ))
        (mSeq n : ℝ → ℝ) (intervalMeasure T) := by
      simpa [hG_eq] using OrliczSpace.memOrlicz (mSeq n)
    have hup := integral_le_simonenkoUpper_luxemburgNorm hϕ.isNFunction (by linarith) hgMinMax
      (hϕ.hasScalingBounds (by linarith) hgMinMax (by rwa [← hG_eq])) hmem_m
    have hnorm_m_eq : luxemburgNorm (nFunctionOfDensity ϕ) (mSeq n : ℝ → ℝ) (intervalMeasure T) =
        ‖mSeq n‖ := by
      rw [OrliczSpace.norm_def, ← hG_eq]
    rw [hnorm_m_eq, ← hG_eq] at hup
    by_cases hm1 : ‖mSeq n‖ < 1
    · rw [simonenkoUpper_of_le_one (by linarith) hgMinMax (norm_nonneg _) hm1.le] at hup
      have h1 : ‖mSeq n‖ ^ gMin ≤ 1 := Real.rpow_le_one (norm_nonneg _) hm1.le (by linarith)
      have hmax : 1 ≤ B_m := by
        dsimp only [B_m]
        have hnn : 0 ≤ (R + ‖w‖) ^ gMin := Real.rpow_nonneg (add_nonneg hR0 (norm_nonneg w)) gMin
        linarith [le_max_left ((R + ‖w‖) ^ gMin) ((R + ‖w‖) ^ gMax)]
      exact hup.trans (h1.trans hmax)
    · push Not at hm1
      rw [simonenkoUpper_of_one_le hgMinMax hm1] at hup
      have h1 : ‖mSeq n‖ ^ gMax ≤ (R + ‖w‖) ^ gMax :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm_m (by linarith)
      exact hup.trans (h1.trans ((le_max_right _ _).trans (by dsimp only [B_m]; linarith)))
  have := sigmaFinite_intervalMeasure T
  have hwlsc := OrliczSpace.integral_le_liminf_of_weakStar (Φ := G) (μ := intervalMeasure T)
    (u₀ := w) (fun v ↦ hm_weak v.1) hm_int hm_bdd
  have hwlsc2 : (∫ t in Ioc 0 T, G ((w : ℝ → ℝ) t)) ≤
      liminf (fun n ↦ ∫ t in Ioc 0 T, G (((wSeq n : ℝ → ℝ) t + (w : ℝ → ℝ) t) / 2)) atTop := by
    have h0 := hwlsc.2
    change (∫ t in Ioc 0 T, G ‖(w : ℝ → ℝ) t‖) ≤
      liminf (fun n ↦ ∫ t in Ioc 0 T, G ‖(mSeq n : ℝ → ℝ) t‖) atTop at h0
    have hl : (∫ t in Ioc 0 T, G ‖(w : ℝ → ℝ) t‖) = ∫ t in Ioc 0 T, G ((w : ℝ → ℝ) t) := by
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs]
      rcases le_total 0 ((w : ℝ → ℝ) t) with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_nonpos ht, hG.even]
    have hr : (fun n ↦ ∫ t in Ioc 0 T, G ‖(mSeq n : ℝ → ℝ) t‖) =
        fun n ↦ ∫ t in Ioc 0 T, G (((wSeq n : ℝ → ℝ) t + (w : ℝ → ℝ) t) / 2) := by
      ext n
      have h1 := OrliczSpace.coeFn_smul ((1 : ℝ) / 2) (wSeq n + w)
      have h2 := OrliczSpace.coeFn_add (wSeq n) w
      change (mSeq n : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] _ at h1
      change ((wSeq n + w : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioc 0 T)] _ at h2
      refine integral_congr_ae ?_
      filter_upwards [h1, h2] with t ht1 ht2
      dsimp only [mSeq]
      rw [ht1, Pi.smul_apply, smul_eq_mul, ht2, Pi.add_apply, Real.norm_eq_abs]
      have hval_eq : 1 / 2 * ((wSeq n : ℝ → ℝ) t + (w : ℝ → ℝ) t) =
          ((wSeq n : ℝ → ℝ) t + (w : ℝ → ℝ) t) / 2 := by ring
      rw [hval_eq]
      rcases le_total 0 (((wSeq n : ℝ → ℝ) t + (w : ℝ → ℝ) t) / 2) with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_nonpos ht, hG.even]
    rw [hl, hr] at h0
    exact h0
  have hliminf_le :
      liminf (fun n ↦ ∫ t in Ioc 0 T, G (((wSeq n : ℝ → ℝ) t + (w : ℝ → ℝ) t) / 2)) atTop ≤
        (∫ t in Ioc 0 T, G ((w : ℝ → ℝ) t)) - δ₀ / 4 := by
    refine Filter.liminf_le_of_frequently_le
      ((hev_upper.mono fun n hn ↦ by linarith).frequently)
      (Filter.isBoundedUnder_of ⟨0, fun n ↦ integral_nonneg fun t ↦ hG.nonneg _⟩)
  linarith

/-- **Lemma 4.4 (`main.tex` lines 622–681) — Global Palais–Smale compactness condition**:
under $(\Delta_2)$ (`G (2 s) ≤ k G s`), convexity of $s \mapsto G(\sqrt{s})$ on $[0, \infty)$
(equation `(2.8)`), $(a_1)$, $(a_2)$, and $\mu > k$, the energy functional `energyFunctional`
satisfies the global Palais–Smale condition `TauCeti.IsPalaisSmale` on `CaputoOrliczZeroSpace`. -/
theorem isPalaisSmale_energyFunctional {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin)
    (hconv : ConvexOn ℝ (Ici 0) (fun s : ℝ ↦ G (Real.sqrt s)))
    {k : ℝ} (hk_pos : 0 < k)
    (hΔ2_k : ∀ s : ℝ, 0 ≤ s → G (2 * s) ≤ k * G s)
    {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    {μ : ℝ} (har : HasAmbrosettiRabinowitzRHS a T μ) (hμ_gt_k : k < μ) :
    TauCeti.IsPalaisSmale (energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a) := by
  rw [TauCeti.isPalaisSmale_iff]
  intro c u hu
  obtain ⟨R, hR_pos, hR⟩ := bounded_of_isPalaisSmaleSeqAt hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax
    hαg hk_pos hΔ2_k ha har hμ_gt_k hu
  obtain ⟨v₀, σ, hσ, hy_lim, hw_lim⟩ := exists_weakLimit_caputoZeroSpace hα0 hα1 hT G hϕ hG_eq
    hsim hgMin1 hgMinMax hαg hR
  refine ⟨v₀, σ, hσ, ?_⟩
  let J := energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a
  let C_eq : ℝ := Real.sqrt ((T ^ α / Real.Gamma (α + 1)) ^ 2 + 1)
  have hC_eq_pos : 0 < C_eq := Real.sqrt_pos.2 (by positivity)
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hnot_ev
  rw [Filter.not_eventually] at hnot_ev
  obtain ⟨τ, hτ, hfar⟩ := Filter.extraction_of_frequently_atTop hnot_ev
  let ρ : ℕ → ℕ := σ ∘ τ
  have hρ : StrictMono ρ := hσ.comp hτ
  have huρ : TauCeti.IsPalaisSmaleSeqAt J c (u ∘ ρ) := hu.comp_strictMono hρ
  have hy_lim' := hy_lim.comp hτ.tendsto_atTop
  have hw_lim' : ∀ ψ : OrliczSpace ℝ (nComplement G) (intervalMeasure T),
      Tendsto (fun n ↦ ∫ t,
        ⟪(CaputoOrliczSpace.caputoDeriv (u (ρ n)).1 : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫
          ∂(intervalMeasure T))
        atTop (𝓝 (∫ t,
          ⟪(CaputoOrliczSpace.caputoDeriv v₀.1 : ℝ → ℝ) t, (ψ : ℝ → ℝ) t⟫
            ∂(intervalMeasure T))) :=
    fun ψ ↦ (hw_lim ψ).comp hτ.tendsto_atTop
  let r : ℝ := min (ε / (2 * C_eq)) (1 / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_le_one : r ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hgap : ∀ n : ℕ, r ≤
      ‖((1 : ℝ) / 2) •
        (CaputoOrliczSpace.caputoDeriv (u (ρ n)).1 - CaputoOrliczSpace.caputoDeriv v₀.1)‖ := by
    intro n
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : ε ≤ dist (u (ρ n)) v₀ := by
      have h0 := hfar n; push Not at h0; simpa [Function.comp_def, ρ] using h0
    rw [dist_eq_norm] at h1
    have h2 : ‖u (ρ n) - v₀‖ ≤ C_eq * caputoSemiNorm (u (ρ n) - v₀).1 :=
      (caputoSemiNorm_equiv_norm hα0 hα1 hT G (u (ρ n) - v₀)).2.1
    rw [caputoSemiNorm_def, AddSubgroupClass.coe_sub, CaputoOrliczSpace.caputoDeriv_sub] at h2
    have h2r : 2 * r ≤ ε / C_eq := by
      have h := min_le_left (ε / (2 * C_eq)) (1 / 2)
      linarith [show 2 * (ε / (2 * C_eq)) = ε / C_eq by ring]
    linarith [h2r.trans ((div_le_iff₀' hC_eq_pos).2 (h1.trans h2))]
  have hw_bdd : ∀ n : ℕ, ‖CaputoOrliczSpace.caputoDeriv (u (ρ n)).1‖ ≤ R := fun n ↦ by
    rw [← caputoSemiNorm_def]
    exact (caputoSemiNorm_equiv_norm hα0 hα1 hT G (u (ρ n))).1.trans (hR (ρ n))
  have hD_int_tend := energyFunctional_deriv_gap_tendsto_zero hα0 hα1 hT G hϕ hG_eq
    hsim hgMin1 hgMinMax hαg ha hR huρ hy_lim' hw_lim'
  exact not_caputoDeriv_gap_of_weak_and_monotone_gap hT G hϕ hG_eq hsim hgMin1 hgMinMax
    hconv hr_pos hr_le_one hw_bdd hgap hw_lim' hD_int_tend

end PalaisSmaleCondition

end Papers.arxiv_2408_01842
