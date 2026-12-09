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
public import PaperLib.MeasureTheory.Function.OrliczWeight
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Orlicz Modular–Norm Estimates and Higher-Order Fractional Calculus

Formalizes Section 2.1 Orlicz modular–norm bounds and convergence equivalences, and Section 2.2
general-order Riemann–Liouville and Caputo fractional calculus (Definitions 2.2–2.3, Theorem 2.1,
and Proposition 2.1) from Kasmi, Azroul, and Shimi (`arXiv:2408.01842v1`), with four Section 2
errata counterexamples under standard Lean axioms.

## Main declarations
- Modular–norm bounds and convergence: `orlicz_modular_bounds_of_one_lt`,
  `orlicz_modular_bounds_of_lt_one`, `tendsto_orlicz_norm_zero_iff_modular_zero`,
  `tendsto_orlicz_norm_atTop_iff_modular_atTop`.
- Higher-order operators and $AC^n([a, b])$ regularity: `rlDerivLeftOrder`,
  `rlDerivRightOrder`, `caputoTaylorLeftWithin`, `caputoTaylorLeft`,
  `caputoTaylorRightWithin`, `caputoTaylorRight`, `IsACOrder`.
- Equivalence and inversion: `caputoTaylorLeftWithin_eq_caputoDerivOrder`,
  `caputoTaylorRightWithin_eq_caputoDerivRightOrder`, `caputoTaylorLeft_eq_caputoDerivOrder`,
  `caputoTaylorRight_eq_caputoDerivRightOrder`,
  `ae_caputoTaylorLeftWithin_eq_caputoDerivOrder_of_ac`,
  `ae_caputoTaylorRightWithin_eq_caputoDerivRightOrder_of_ac`,
  `caputoTaylorLeftWithin_eq_integral_of_lt_one`,
  `caputoTaylorRightWithin_eq_integral_of_lt_one`, `rlIntegralLeft_caputoDerivOrder_of_ac`,
  `rlIntegralRight_caputoDerivRightOrder_of_ac`, `rlIntegralLeft_caputoDerivOrder`,
  `rlIntegralRight_caputoDerivRightOrder`.
- Section 2 errata: `not_def23_right_without_altSign`, `not_integrableOn_caputoKernel_nat`,
  `not_rlIntegralLeft_caputoDerivLeft_eq_sub_right`,
  `exists_continuousOn_caputoDerivLeft_zero_ne_sub`,
  `not_rlIntegralLeft_caputoDerivLeft_of_continuousOn`.

## Source correspondence
- `main.tex` (`sec2`, lines 163–178): modular–norm bounds
  (equations `(2.9)`–`(2.12)`), and norm/modular convergence equivalences.
- `main.tex` (`sec2`, lines 193–264): Definitions 2.2–2.3,
  Theorem 2.1 (`th2.1`, `AC^n`), and Proposition 2.1 (`P21`).

## Formalization notes
- `main.tex` lines 100–107 assume only right-continuity of $g$; the modular–norm bounds and
  convergence equivalences `(2.9)`–`(2.12)` below hold directly under `HasScalingBounds G gMin gMax`
  (equivalent to `(2.7)` for any right-continuous increasing generator `IsRightContNFunctionDeriv g`
  by `IsRightContNFunctionDeriv.hasScalingBounds_iff_simonenko` in `Preliminaries.lean`).
- Def. 2.3 (`main.tex` line 217, `(2.18)`): right-sided Taylor subtraction omits `(-1)^k` (supplied
  here; unsigned formula refuted in `not_def23_right_without_altSign`).
- Thm. 2.1 (`main.tex` lines 233, 243): `n = α` for `α ∈ ℕ` gives a non-integrable kernel
  `(x - t)⁻¹` (`not_integrableOn_caputoKernel_nat`); we use `n = Nat.floor α + 1` with `α ∉ ℕ`.
- Prop. 2.1 (`main.tex` lines 260, 263): right-sided LHS misprints $\mathbf{I}_{a+}^\alpha
  {}^C\mathfrak{D}_{a+}^\alpha$ (`not_rlIntegralLeft_caputoDerivLeft_eq_sub_right`).
- Prop. 2.1 (`main.tex` line 262): `v ∈ C([a, b])` does not guarantee the inversion identity
  `rlIntegralLeft α 0 (caputoDerivLeft α 0 v) x = v x - v 0`, refuted via a Cantor-type singular
  continuous function (`exists_continuousOn_caputoDerivLeft_zero_ne_sub`,
  `not_rlIntegralLeft_caputoDerivLeft_of_continuousOn`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2408_01842

section OrliczModularBounds

private lemma integral_intervalMeasure_eq_Ioc {T : ℝ} (f : ℝ → ℝ) :
    ∫ x, f x ∂(intervalMeasure T) = ∫ x in Ioc 0 T, f x := by rw [intervalMeasure_def]

private lemma orlicz_modular_simonenko_bounds {T gMin gMax : ℝ} {G : ℝ → ℝ}
    [hG : Fact (IsNFunction G)] (hg_min : 1 < gMin) (hg_le : gMin ≤ gMax)
    (hsc : HasScalingBounds G gMin gMax)
    (φ : OrliczSpace ℝ G (intervalMeasure T)) :
    simonenkoLower gMin gMax ‖φ‖ ≤ ∫ x in Ioc 0 T, G |(φ : ℝ → ℝ) x| ∧
      ∫ x in Ioc 0 T, G |(φ : ℝ → ℝ) x| ≤ simonenkoUpper gMin gMax ‖φ‖ := by
  have hmod : (∫ x in Ioc 0 T, G |(φ : ℝ → ℝ) x|) =
      ∫ x, G ‖(φ : ℝ → ℝ) x‖ ∂(intervalMeasure T) := by
    rw [integral_intervalMeasure_eq_Ioc]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  have hnorm : ‖φ‖ = luxemburgNorm G (φ : ℝ → ℝ) (intervalMeasure T) := OrliczSpace.norm_def φ
  have hlo := simonenkoLower_luxemburgNorm_le_integral hG.out (by linarith) hg_le hsc
    (OrliczSpace.memOrlicz φ)
  have hhi := integral_le_simonenkoUpper_luxemburgNorm hG.out (by linarith) hg_le hsc
    (OrliczSpace.memOrlicz φ)
  rw [← hnorm, ← hmod] at hlo hhi
  exact ⟨hlo, hhi⟩

private lemma orlicz_modular_bounds_of_one_le {T gMin gMax : ℝ} {G : ℝ → ℝ}
    [Fact (IsNFunction G)] (hg_min : 1 < gMin) (hg_le : gMin ≤ gMax)
    (hsc : HasScalingBounds G gMin gMax)
    (φ : OrliczSpace ℝ G (intervalMeasure T)) (hφ : 1 ≤ ‖φ‖) :
    ‖φ‖ ^ gMin ≤ ∫ x in Ioc 0 T, G |(φ : ℝ → ℝ) x| ∧
      ∫ x in Ioc 0 T, G |(φ : ℝ → ℝ) x| ≤ ‖φ‖ ^ gMax := by
  have h := orlicz_modular_simonenko_bounds hg_min hg_le hsc φ
  rwa [simonenkoLower_of_one_le hg_le hφ, simonenkoUpper_of_one_le hg_le hφ] at h

private lemma orlicz_modular_bounds_of_le_one {T gMin gMax : ℝ} {G : ℝ → ℝ}
    [Fact (IsNFunction G)] (hg_min : 1 < gMin) (hg_le : gMin ≤ gMax)
    (hsc : HasScalingBounds G gMin gMax)
    (φ : OrliczSpace ℝ G (intervalMeasure T)) (hφ : ‖φ‖ ≤ 1) :
    ‖φ‖ ^ gMax ≤ ∫ x in Ioc 0 T, G |(φ : ℝ → ℝ) x| ∧
      ∫ x in Ioc 0 T, G |(φ : ℝ → ℝ) x| ≤ ‖φ‖ ^ gMin := by
  have h := orlicz_modular_simonenko_bounds hg_min hg_le hsc φ
  rwa [simonenkoLower_of_le_one (by linarith) hg_le (norm_nonneg φ) hφ,
    simonenkoUpper_of_le_one (by linarith) hg_le (norm_nonneg φ) hφ] at h

/-- Lower and upper power-exponent comparison between the Orlicz modular and the Luxemburg norm
when `1 < ‖φ‖` (`main.tex` eq. `(2.9)`). -/
theorem orlicz_modular_bounds_of_one_lt {T gMin gMax : ℝ} {G : ℝ → ℝ}
    [Fact (IsNFunction G)] (hg_min : 1 < gMin) (hg_le : gMin ≤ gMax)
    (hsc : HasScalingBounds G gMin gMax)
    (φ : OrliczSpace ℝ G (intervalMeasure T)) (hφ : 1 < ‖φ‖) :
    ‖φ‖ ^ gMin ≤ ∫ x in Ioc 0 T, G |(φ : ℝ → ℝ) x| ∧
      ∫ x in Ioc 0 T, G |(φ : ℝ → ℝ) x| ≤ ‖φ‖ ^ gMax :=
  orlicz_modular_bounds_of_one_le hg_min hg_le hsc φ hφ.le

/-- Lower and upper power-exponent comparison between the Orlicz modular and the Luxemburg norm
when `‖φ‖ < 1` (including `‖φ‖ = 0`, `main.tex` eq. `(2.10)`). -/
theorem orlicz_modular_bounds_of_lt_one {T gMin gMax : ℝ} {G : ℝ → ℝ}
    [Fact (IsNFunction G)] (hg_min : 1 < gMin) (hg_le : gMin ≤ gMax)
    (hsc : HasScalingBounds G gMin gMax)
    (φ : OrliczSpace ℝ G (intervalMeasure T)) (hφ : ‖φ‖ < 1) :
    ‖φ‖ ^ gMax ≤ ∫ x in Ioc 0 T, G |(φ : ℝ → ℝ) x| ∧
      ∫ x in Ioc 0 T, G |(φ : ℝ → ℝ) x| ≤ ‖φ‖ ^ gMin :=
  orlicz_modular_bounds_of_le_one hg_min hg_le hsc φ hφ.le

/-- Norm convergence in `OrliczSpace ℝ G (intervalMeasure T)` is equivalent to modular
convergence to `0` under two-sided scaling bounds (`main.tex` eq. `(2.11)`). -/
theorem tendsto_orlicz_norm_zero_iff_modular_zero {T gMin gMax : ℝ} {G : ℝ → ℝ}
    [hG : Fact (IsNFunction G)] (hg_min : 1 < gMin) (hg_le : gMin ≤ gMax)
    (hsc : HasScalingBounds G gMin gMax)
    (φ : ℕ → OrliczSpace ℝ G (intervalMeasure T))
    (φ₀ : OrliczSpace ℝ G (intervalMeasure T)) :
    Tendsto (fun n ↦ ‖φ n - φ₀‖) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ ∫ x in Ioc 0 T, G |(φ n - φ₀ : ℝ → ℝ) x|) atTop (𝓝 0) := by
  have hg_min_pos : 0 < gMin := by linarith
  have hg_max_pos : 0 < gMax := by linarith
  have hsub_eq : ∀ n, (∫ x in Ioc 0 T, G |(φ n - φ₀ : ℝ → ℝ) x|) =
      ∫ x in Ioc 0 T, G |((φ n - φ₀ : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) x| := by
    intro n
    rw [← integral_intervalMeasure_eq_Ioc, ← integral_intervalMeasure_eq_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [OrliczSpace.coeFn_sub (φ n) φ₀] with x hx
    rw [hx, Pi.sub_apply]
  simp_rw [hsub_eq]
  constructor
  · intro hnorm
    have hcont : Tendsto (fun r : ℝ ↦ r ^ gMin) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hg_min_pos.ne'] using
        ((Real.continuous_rpow_const hg_min_pos.le).continuousAt (x := 0)).tendsto
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ hG.out.nonneg _)
      ?_ (hcont.comp hnorm)
    filter_upwards [hnorm.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    exact (orlicz_modular_bounds_of_lt_one hg_min hg_le hsc (φ n - φ₀) hn).2
  · intro hmod
    have hinv_pos : 0 < 1 / gMax := one_div_pos.mpr hg_max_pos
    have hcont : Tendsto (fun r : ℝ ↦ r ^ (1 / gMax)) (𝓝 0) (𝓝 0) := by
      have h0 := ((Real.continuous_rpow_const hinv_pos.le).continuousAt (x := 0)).tendsto
      rwa [Real.zero_rpow hinv_pos.ne'] at h0
    refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg (φ n - φ₀)) ?_
      (hcont.comp hmod)
    filter_upwards [hmod.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    have hlt1 : ‖φ n - φ₀‖ < 1 := by
      by_contra! hge
      have h1 : (1 : ℝ) ≤ ‖φ n - φ₀‖ ^ gMin := Real.one_le_rpow hge hg_min_pos.le
      have h2 := (orlicz_modular_bounds_of_one_le hg_min hg_le hsc (φ n - φ₀) hge).1
      linarith
    have hle := (orlicz_modular_bounds_of_lt_one hg_min hg_le hsc (φ n - φ₀) hlt1).1
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hle hinv_pos.le
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hg_max_pos.ne',
      Real.rpow_one] at hrpow

/-- Divergence of Luxemburg norms to `+∞` is equivalent to divergence of Orlicz modulars to
`+∞` under two-sided scaling bounds (`main.tex` eq. `(2.12)`). -/
theorem tendsto_orlicz_norm_atTop_iff_modular_atTop {T gMin gMax : ℝ} {G : ℝ → ℝ}
    [hG : Fact (IsNFunction G)] (hg_min : 1 < gMin) (hg_le : gMin ≤ gMax)
    (hsc : HasScalingBounds G gMin gMax)
    (φ : ℕ → OrliczSpace ℝ G (intervalMeasure T)) :
    Tendsto (fun n ↦ ‖φ n‖) atTop atTop ↔
      Tendsto (fun n ↦ ∫ x in Ioc 0 T, G |(φ n : ℝ → ℝ) x|) atTop atTop := by
  have hg_min_pos : 0 < gMin := by linarith
  have hg_max_pos : 0 < gMax := by linarith
  constructor
  · intro hnorm
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop hg_min_pos).comp hnorm)
    filter_upwards [hnorm.eventually (eventually_gt_atTop 1)] with n hn
    exact (orlicz_modular_bounds_of_one_lt hg_min hg_le hsc (φ n) hn).1
  · intro hmod
    have hinv_pos : 0 < 1 / gMax := one_div_pos.mpr hg_max_pos
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop hinv_pos).comp hmod)
    filter_upwards [hmod.eventually (eventually_gt_atTop 1)] with n hn
    have hgt1 : 1 < ‖φ n‖ := by
      by_contra! hle
      have h1 : ‖φ n‖ ^ gMin ≤ 1 := Real.rpow_le_one (norm_nonneg _) hle hg_min_pos.le
      have h2 := (orlicz_modular_bounds_of_le_one hg_min hg_le hsc (φ n) hle).2
      linarith
    have hle := (orlicz_modular_bounds_of_one_lt hg_min hg_le hsc (φ n) hgt1).2
    have hrpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ hG.out.nonneg _) hle hinv_pos.le
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hg_max_pos.ne',
      Real.rpow_one] at hrpow

end OrliczModularBounds

section HigherOrderFractionalDefs

/-- General-order left-sided Riemann–Liouville fractional derivative anchored at `a`. -/
noncomputable def rlDerivLeftOrder (α a : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  MeasureTheory.riemannLiouvilleDerivOrder (Nat.floor α + 1) α a v x

lemma rlDerivLeftOrder_def (α a : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    rlDerivLeftOrder α a v x =
      MeasureTheory.riemannLiouvilleDerivOrder (Nat.floor α + 1) α a v x := by rw [rlDerivLeftOrder]

/-- General-order right-sided Riemann–Liouville fractional derivative anchored at `b`. -/
noncomputable def rlDerivRightOrder (α b : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  MeasureTheory.riemannLiouvilleDerivRightOrder (Nat.floor α + 1) α b v x

lemma rlDerivRightOrder_def (α b : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    rlDerivRightOrder α b v x =
      MeasureTheory.riemannLiouvilleDerivRightOrder (Nat.floor α + 1) α b v x := by
  rw [rlDerivRightOrder]

/-- For `0 ≤ α < 1`, `rlDerivLeftOrder` agrees with `MeasureTheory.riemannLiouvilleDeriv`. -/
theorem rlDerivLeftOrder_eq_riemannLiouvilleDeriv {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α < 1)
    (a : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    rlDerivLeftOrder α a v x = MeasureTheory.riemannLiouvilleDeriv α a v x := by
  rw [rlDerivLeftOrder_def, Nat.floor_eq_zero.mpr hα1, zero_add,
    MeasureTheory.riemannLiouvilleDerivOrder_one]

/-- For `0 ≤ α < 1`, `rlDerivRightOrder` agrees with `riemannLiouvilleDerivRightOrder 1`. -/
theorem rlDerivRightOrder_eq_riemannLiouvilleDerivRightOrder_one {α : ℝ} (_hα0 : 0 ≤ α)
    (hα1 : α < 1) (b : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    rlDerivRightOrder α b v x = MeasureTheory.riemannLiouvilleDerivRightOrder 1 α b v x := by
  rw [rlDerivRightOrder_def, Nat.floor_eq_zero.mpr hα1, zero_add]

/-- Taylor-subtracted Riemann–Liouville definition of the left-sided Caputo fractional
derivative on `[a, b]` using within-interval derivatives at `a`. -/
noncomputable def caputoTaylorLeftWithin (α a b : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  rlDerivLeftOrder α a (fun t ↦ v t - ∑ k ∈ Finset.range (Nat.floor α + 1),
    (iteratedDerivWithin k v (Icc a b) a / (k.factorial : ℝ)) * (t - a) ^ k) x

lemma caputoTaylorLeftWithin_def (α a b : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    caputoTaylorLeftWithin α a b v x = rlDerivLeftOrder α a (fun t ↦ v t -
      ∑ k ∈ Finset.range (Nat.floor α + 1),
        (iteratedDerivWithin k v (Icc a b) a / (k.factorial : ℝ)) * (t - a) ^ k) x := by
  rw [caputoTaylorLeftWithin]

/-- Taylor-subtracted Riemann–Liouville definition of the left-sided Caputo fractional
derivative anchored at `a` using global iterated derivatives at `a`. -/
noncomputable def caputoTaylorLeft (α a : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  rlDerivLeftOrder α a (fun t ↦ v t - ∑ k ∈ Finset.range (Nat.floor α + 1),
    (iteratedDeriv k v a / (k.factorial : ℝ)) * (t - a) ^ k) x

lemma caputoTaylorLeft_def (α a : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    caputoTaylorLeft α a v x = rlDerivLeftOrder α a (fun t ↦ v t -
      ∑ k ∈ Finset.range (Nat.floor α + 1),
        (iteratedDeriv k v a / (k.factorial : ℝ)) * (t - a) ^ k) x := by
  rw [caputoTaylorLeft]

/-- Taylor-subtracted Riemann–Liouville definition of the right-sided Caputo fractional
derivative on `[a, b]` using within-interval derivatives at `b` and `(-1)^k`. -/
noncomputable def caputoTaylorRightWithin (α a b : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  rlDerivRightOrder α b (fun t ↦ v t - ∑ k ∈ Finset.range (Nat.floor α + 1),
    ((-1 : ℝ) ^ k * iteratedDerivWithin k v (Icc a b) b / (k.factorial : ℝ)) * (b - t) ^ k) x

lemma caputoTaylorRightWithin_def (α a b : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    caputoTaylorRightWithin α a b v x = rlDerivRightOrder α b (fun t ↦ v t -
      ∑ k ∈ Finset.range (Nat.floor α + 1),
        ((-1 : ℝ) ^ k * iteratedDerivWithin k v (Icc a b) b / (k.factorial : ℝ)) *
          (b - t) ^ k) x := by
  rw [caputoTaylorRightWithin]

/-- Taylor-subtracted Riemann–Liouville definition of the right-sided Caputo fractional
derivative anchored at `b` using global iterated derivatives at `b` and `(-1)^k`. -/
noncomputable def caputoTaylorRight (α b : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  rlDerivRightOrder α b (fun t ↦ v t - ∑ k ∈ Finset.range (Nat.floor α + 1),
    ((-1 : ℝ) ^ k * iteratedDeriv k v b / (k.factorial : ℝ)) * (b - t) ^ k) x

lemma caputoTaylorRight_def (α b : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    caputoTaylorRight α b v x = rlDerivRightOrder α b (fun t ↦ v t -
      ∑ k ∈ Finset.range (Nat.floor α + 1),
        ((-1 : ℝ) ^ k * iteratedDeriv k v b / (k.factorial : ℝ)) * (b - t) ^ k) x := by
  rw [caputoTaylorRight]

/-- For `0 ≤ α < 1`, `caputoTaylorLeft α a v x = rlDerivLeftOrder α a (fun t ↦ v t - v a) x`. -/
theorem caputoTaylorLeft_eq_rlDerivLeftOrder_sub {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α < 1)
    (a : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    caputoTaylorLeft α a v x = rlDerivLeftOrder α a (fun t ↦ v t - v a) x := by
  rw [caputoTaylorLeft_def, Nat.floor_eq_zero.mpr hα1]; simp

/-- For `0 ≤ α < 1`, `caputoTaylorLeft α a v x` equals
`MeasureTheory.riemannLiouvilleDeriv α a (fun t ↦ v t - v a) x`. -/
theorem caputoTaylorLeft_eq_riemannLiouvilleDeriv_sub {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (a : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    caputoTaylorLeft α a v x =
      MeasureTheory.riemannLiouvilleDeriv α a (fun t ↦ v t - v a) x := by
  rw [caputoTaylorLeft_eq_rlDerivLeftOrder_sub hα0 hα1,
    rlDerivLeftOrder_eq_riemannLiouvilleDeriv hα0 hα1]

/-- For `0 ≤ α < 1`, `caputoTaylorRight α b v x = rlDerivRightOrder α b (fun t ↦ v t - v b) x`. -/
theorem caputoTaylorRight_eq_rlDerivRightOrder_sub {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α < 1)
    (b : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    caputoTaylorRight α b v x = rlDerivRightOrder α b (fun t ↦ v t - v b) x := by
  rw [caputoTaylorRight_def, Nat.floor_eq_zero.mpr hα1]; simp

/-- For `0 ≤ α < 1`, `caputoTaylorRight α b v x` equals
`MeasureTheory.riemannLiouvilleDerivRightOrder 1 α b (fun t ↦ v t - v b) x`. -/
theorem caputoTaylorRight_eq_riemannLiouvilleDerivRightOrder_sub {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (b : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    caputoTaylorRight α b v x =
      MeasureTheory.riemannLiouvilleDerivRightOrder 1 α b (fun t ↦ v t - v b) x := by
  rw [caputoTaylorRight_eq_rlDerivRightOrder_sub hα0 hα1,
    rlDerivRightOrder_eq_riemannLiouvilleDerivRightOrder_one hα0 hα1]

end HigherOrderFractionalDefs

section CaputoTaylorIdentities

private lemma floor_lt_and_lt_floor_add_one {α : ℝ} (hα0 : 0 ≤ α)
    (hα_notNat : ∀ m : ℕ, α ≠ (m : ℝ)) :
    ((Nat.floor α + 1 : ℕ) : ℝ) - 1 < α ∧ α < ((Nat.floor α + 1 : ℕ) : ℝ) := by
  have hlt1 : (Nat.floor α : ℝ) < α :=
    lt_of_le_of_ne (Nat.floor_le hα0) (hα_notNat (Nat.floor α)).symm
  push_cast; exact ⟨by linarith, Nat.lt_floor_add_one α⟩

private lemma iteratedDeriv_sub_pow_at (k j : ℕ) (a t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ (s - a) ^ j) t =
      (j.descFactorial k : ℝ) * (t - a) ^ (j - k) := by
  rw [congrFun (iteratedDeriv_comp_sub_const k (fun u : ℝ ↦ u ^ j) a) t, iteratedDeriv_pow]

private lemma iteratedDeriv_const_sub_pow_at (k j : ℕ) (b t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ (b - s) ^ j) t =
      (-1 : ℝ) ^ k * (j.descFactorial k : ℝ) * (b - t) ^ (j - k) := by
  rw [congrFun (iteratedDeriv_comp_const_sub k (fun u : ℝ ↦ u ^ j) b) t,
    iteratedDeriv_pow, smul_eq_mul, mul_assoc]

private lemma iteratedDeriv_leftTaylorPoly_at {n k : ℕ} (hk : k < n) (c : ℕ → ℝ) (a : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ ∑ j ∈ Finset.range n, c j * (t - a) ^ j) a =
      c k * (k.factorial : ℝ) := by
  rw [iteratedDeriv_fun_sum fun j _ ↦ by fun_prop]
  have hterm : ∀ j ∈ Finset.range n,
      iteratedDeriv k (fun t : ℝ ↦ c j * (t - a) ^ j) a =
        if j = k then c k * (k.factorial : ℝ) else 0 := by
    intro j _
    rw [iteratedDeriv_const_mul_field (c j), iteratedDeriv_sub_pow_at, sub_self]
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk.ne,
        Nat.descFactorial_eq_zero_iff_lt.mpr hjk, Nat.cast_zero, zero_mul, mul_zero]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkj.ne',
        zero_pow (Nat.sub_ne_zero_of_lt hkj), mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hk) h]

private lemma iteratedDeriv_leftTaylorPoly_top {n : ℕ} (c : ℕ → ℝ) (a t : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ ∑ j ∈ Finset.range n, c j * (s - a) ^ j) t = 0 := by
  rw [iteratedDeriv_fun_sum fun j _ ↦ by fun_prop]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [iteratedDeriv_const_mul_field (c j), iteratedDeriv_sub_pow_at,
    Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hj),
    Nat.cast_zero, zero_mul, mul_zero]

private lemma iteratedDeriv_rightTaylorPoly_at {n k : ℕ} (hk : k < n) (c : ℕ → ℝ) (b : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ ∑ j ∈ Finset.range n, c j * (b - t) ^ j) b =
      (-1 : ℝ) ^ k * c k * (k.factorial : ℝ) := by
  rw [iteratedDeriv_fun_sum fun j _ ↦ by fun_prop]
  have hterm : ∀ j ∈ Finset.range n,
      iteratedDeriv k (fun t : ℝ ↦ c j * (b - t) ^ j) b =
        if j = k then (-1 : ℝ) ^ k * c k * (k.factorial : ℝ) else 0 := by
    intro j _
    rw [iteratedDeriv_const_mul_field (c j), iteratedDeriv_const_sub_pow_at, sub_self]
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk.ne,
        Nat.descFactorial_eq_zero_iff_lt.mpr hjk, Nat.cast_zero, mul_zero, zero_mul, mul_zero]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkj.ne',
        zero_pow (Nat.sub_ne_zero_of_lt hkj), mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hk) h]

private lemma iteratedDeriv_rightTaylorPoly_top {n : ℕ} (c : ℕ → ℝ) (b t : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ ∑ j ∈ Finset.range n, c j * (b - s) ^ j) t = 0 := by
  rw [iteratedDeriv_fun_sum fun j _ ↦ by fun_prop]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [iteratedDeriv_const_mul_field (c j), iteratedDeriv_const_sub_pow_at,
    Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hj),
    Nat.cast_zero, mul_zero, zero_mul, mul_zero]

private lemma iteratedDerivWithin_congr_set_Icc_left {f : ℝ → ℝ} {a x b : ℝ} {k : ℕ}
    (hax : a < x) (hxb : x ≤ b) :
    iteratedDerivWithin k f (Icc a x) a = iteratedDerivWithin k f (Icc a b) a := by
  have h : Icc a x =ᶠ[𝓝 a] Icc a b := by
    filter_upwards [Iio_mem_nhds hax] with s hs
    exact ⟨fun h ↦ ⟨h.1, h.2.trans hxb⟩, fun h ↦ ⟨h.1, (mem_Iio.mp hs).le⟩⟩
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_congr_set h k]

private lemma iteratedDerivWithin_congr_set_Icc_mem {f : ℝ → ℝ} {a x b t : ℝ} {k : ℕ}
    (ht : t ∈ Ioo a x) (hxb : x ≤ b) :
    iteratedDerivWithin k f (Icc a x) t = iteratedDerivWithin k f (Icc a b) t := by
  have h : Icc a x =ᶠ[𝓝 t] Icc a b := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact ⟨fun h ↦ ⟨h.1, h.2.trans hxb⟩, fun h ↦ ⟨h.1, hs.2.le⟩⟩
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_congr_set h k]

private lemma riemannLiouvilleIntegral_nat_iteratedDerivWithin {n : ℕ} {a b x : ℝ}
    {v : ℝ → ℝ} (hn : 1 ≤ n) (hv : ContDiffOn ℝ n v (Icc a b)) (hx : x ∈ Icc a b) :
    riemannLiouvilleIntegral (n : ℝ) a (iteratedDerivWithin n v (Icc a b)) x =
      v x - ∑ k ∈ Finset.range n,
        (iteratedDerivWithin k v (Icc a b) a / (k.factorial : ℝ)) * (x - a) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp [riemannLiouvilleIntegral_same, Finset.sum_range_succ']
  · have htay := taylor_integral_remainder
      (by rw [uIcc_of_le hax.le]; exact hv.mono (Icc_subset_Icc_right hx.2) :
        ContDiffOn ℝ (m + 1 : ℕ) v (uIcc a x))
    rw [uIcc_of_le hax.le, taylor_within_apply] at htay
    have hsum : (∑ k ∈ Finset.range (m + 1),
          ((k.factorial : ℝ)⁻¹ * (x - a) ^ k) • iteratedDerivWithin k v (Icc a x) a) =
        ∑ k ∈ Finset.range (m + 1),
          (iteratedDerivWithin k v (Icc a b) a / (k.factorial : ℝ)) * (x - a) ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDerivWithin_congr_set_Icc_left hax hx.2, smul_eq_mul, div_eq_inv_mul]; ring
    have hrem : (∫ t in a..x, ((x - t) ^ m / (m.factorial : ℝ)) •
          iteratedDerivWithin (m + 1) v (Icc a x) t) =
        riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) a
          (iteratedDerivWithin (m + 1) v (Icc a b)) x := by
      rw [intervalIntegral.integral_of_le hax.le, integral_Ioc_eq_integral_Ioo,
        riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast,
        Real.Gamma_nat_eq_factorial, iteratedDerivWithin_congr_set_Icc_mem ht hx.2]
    rw [hsum, hrem] at htay
    exact htay.symm

/-- Equivalence between the Taylor-subtracted left-sided Caputo derivative and
`MeasureTheory.caputoDerivOrder` on `C^n([a, b])` for non-integer `α ≥ 0`. -/
theorem caputoTaylorLeftWithin_eq_caputoDerivOrder {α a b x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα_notNat : ∀ m : ℕ, α ≠ (m : ℝ))
    (hv : ContDiffOn ℝ (Nat.floor α + 1) v (Icc a b)) (hx : x ∈ Ioo a b) :
    caputoTaylorLeftWithin α a b v x =
      MeasureTheory.caputoDerivOrder (Nat.floor α + 1) α a v x := by
  set n : ℕ := Nat.floor α + 1
  obtain ⟨hν_lo, hν_hi⟩ := floor_lt_and_lt_floor_add_one hα0 hα_notNat
  let c : ℕ → ℝ := fun k ↦ iteratedDerivWithin k v (Icc a b) a / (k.factorial : ℝ)
  let p : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range n, c k * (t - a) ^ k
  have hp_cd : ContDiff ℝ (n : WithTop ℕ∞) p := by dsimp [p]; fun_prop
  have hw_cd : ContDiffOn ℝ n (fun t ↦ v t - p t) (Icc a b) := hv.sub hp_cd.contDiffOn
  have hab : a < b := hx.1.trans hx.2
  have hw_zero : ∀ k < n, iteratedDerivWithin k (fun t ↦ v t - p t) (Icc a b) a = 0 := by
    intro k hk
    have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    change iteratedDerivWithin k (v - p) (Icc a b) a = 0
    rw [iteratedDerivWithin_sub ha_mem (uniqueDiffOn_Icc hab)
        ((hv a ha_mem).of_le (by exact_mod_cast hk.le))
        ((hp_cd.contDiffAt.of_le (by exact_mod_cast hk.le)).contDiffWithinAt),
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
        (hp_cd.contDiffAt.of_le (by exact_mod_cast hk.le)) ha_mem,
      iteratedDeriv_leftTaylorPoly_at hk c a]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    dsimp [c]; rw [div_mul_cancel₀ _ hfac, sub_self]
  have hrl : caputoTaylorLeftWithin α a b v x =
      MeasureTheory.caputoDerivOrder n α a (fun t ↦ v t - p t) x := by
    rw [caputoTaylorLeftWithin_def, rlDerivLeftOrder_def]
    exact MeasureTheory.riemannLiouvilleDerivOrder_eq_caputoDerivOrder_within_of_eq_zero
      (Nat.succ_pos _) hν_lo hν_hi hx hw_cd hw_zero
  rw [hrl, MeasureTheory.caputoDerivOrder_def, MeasureTheory.caputoDerivOrder_def]
  refine MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦ ?_
  have hv_at : ContDiffAt ℝ n v t :=
    (hv t (Ioo_subset_Icc_self ⟨ht.1, ht.2.trans hx.2⟩)).contDiffAt
      (Icc_mem_nhds ht.1 (ht.2.trans hx.2))
  change iteratedDeriv n (v - p) t = iteratedDeriv n v t
  rw [iteratedDeriv_sub hv_at hp_cd.contDiffAt, iteratedDeriv_leftTaylorPoly_top c a t, sub_zero]

/-- Equivalence between the Taylor-subtracted right-sided Caputo derivative and
`MeasureTheory.caputoDerivRightOrder` on `C^n([a, b])` for non-integer `α ≥ 0`. -/
theorem caputoTaylorRightWithin_eq_caputoDerivRightOrder {α a b x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα_notNat : ∀ m : ℕ, α ≠ (m : ℝ))
    (hv : ContDiffOn ℝ (Nat.floor α + 1) v (Icc a b)) (hx : x ∈ Ioo a b) :
    caputoTaylorRightWithin α a b v x =
      MeasureTheory.caputoDerivRightOrder (Nat.floor α + 1) α b v x := by
  set n : ℕ := Nat.floor α + 1
  obtain ⟨hν_lo, hν_hi⟩ := floor_lt_and_lt_floor_add_one hα0 hα_notNat
  let c : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * iteratedDerivWithin k v (Icc a b) b / (k.factorial : ℝ)
  let q : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range n, c k * (b - t) ^ k
  have hq_cd : ContDiff ℝ (n : WithTop ℕ∞) q := by dsimp [q]; fun_prop
  have hw_cd : ContDiffOn ℝ n (fun t ↦ v t - q t) (Icc a b) := hv.sub hq_cd.contDiffOn
  have hab : a < b := hx.1.trans hx.2
  have hw_zero : ∀ k < n, iteratedDerivWithin k (fun t ↦ v t - q t) (Icc a b) b = 0 := by
    intro k hk
    have hb_mem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    change iteratedDerivWithin k (v - q) (Icc a b) b = 0
    rw [iteratedDerivWithin_sub hb_mem (uniqueDiffOn_Icc hab)
        ((hv b hb_mem).of_le (by exact_mod_cast hk.le))
        ((hq_cd.contDiffAt.of_le (by exact_mod_cast hk.le)).contDiffWithinAt),
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
        (hq_cd.contDiffAt.of_le (by exact_mod_cast hk.le)) hb_mem,
      iteratedDeriv_rightTaylorPoly_at hk c b]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    dsimp [c]; rw [mul_assoc, div_mul_cancel₀ _ hfac, ← mul_assoc, hsign, one_mul, sub_self]
  have hrl : caputoTaylorRightWithin α a b v x =
      MeasureTheory.caputoDerivRightOrder n α b (fun t ↦ v t - q t) x := by
    rw [caputoTaylorRightWithin_def, rlDerivRightOrder_def]
    exact MeasureTheory.riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_within_of_eq_zero
      (Nat.succ_pos _) hν_lo hν_hi hx hw_cd hw_zero
  rw [hrl, MeasureTheory.caputoDerivRightOrder_def, MeasureTheory.caputoDerivRightOrder_def]
  congr 1
  refine MeasureTheory.riemannLiouvilleIntegralRight_congr fun t ht ↦ ?_
  have hv_at : ContDiffAt ℝ n v t :=
    (hv t (Ioo_subset_Icc_self ⟨hx.1.trans ht.1, ht.2⟩)).contDiffAt
      (Icc_mem_nhds (hx.1.trans ht.1) ht.2)
  change iteratedDeriv n (v - q) t = iteratedDeriv n v t
  rw [iteratedDeriv_sub hv_at hq_cd.contDiffAt, iteratedDeriv_rightTaylorPoly_top c b t, sub_zero]

/-- Global `ContDiff ℝ n v` equivalence between `caputoTaylorLeft` and
`MeasureTheory.caputoDerivOrder` for `a < x` and non-integer `α ≥ 0`. -/
theorem caputoTaylorLeft_eq_caputoDerivOrder {α a x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα_notNat : ∀ m : ℕ, α ≠ (m : ℝ))
    (hv : ContDiff ℝ (Nat.floor α + 1) v) (hax : a < x) :
    caputoTaylorLeft α a v x =
      MeasureTheory.caputoDerivOrder (Nat.floor α + 1) α a v x := by
  have hcoinc : caputoTaylorLeft α a v x = caputoTaylorLeftWithin α a (x + 1) v x := by
    rw [caputoTaylorLeft_def, caputoTaylorLeftWithin_def]
    refine congrArg (fun f ↦ rlDerivLeftOrder α a f x) (funext fun t ↦ ?_)
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : (k : WithTop ℕ∞) ≤ (Nat.floor α + 1 : ℕ) := by
      exact_mod_cast (Finset.mem_range.mp hk).le
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith : a < x + 1))
      (hv.contDiffAt.of_le hk_le) ⟨le_rfl, by linarith⟩]
  rw [hcoinc]
  exact caputoTaylorLeftWithin_eq_caputoDerivOrder hα0 hα_notNat hv.contDiffOn ⟨hax, by linarith⟩

/-- Global `ContDiff ℝ n v` equivalence between `caputoTaylorRight` and
`MeasureTheory.caputoDerivRightOrder` for `x < b` and non-integer `α ≥ 0`. -/
theorem caputoTaylorRight_eq_caputoDerivRightOrder {α b x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα_notNat : ∀ m : ℕ, α ≠ (m : ℝ))
    (hv : ContDiff ℝ (Nat.floor α + 1) v) (hxb : x < b) :
    caputoTaylorRight α b v x =
      MeasureTheory.caputoDerivRightOrder (Nat.floor α + 1) α b v x := by
  have hcoinc : caputoTaylorRight α b v x = caputoTaylorRightWithin α (x - 1) b v x := by
    rw [caputoTaylorRight_def, caputoTaylorRightWithin_def]
    refine congrArg (fun f ↦ rlDerivRightOrder α b f x) (funext fun t ↦ ?_)
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : (k : WithTop ℕ∞) ≤ (Nat.floor α + 1 : ℕ) := by
      exact_mod_cast (Finset.mem_range.mp hk).le
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith : x - 1 < b))
      (hv.contDiffAt.of_le hk_le) ⟨by linarith, le_rfl⟩]
  rw [hcoinc]
  exact caputoTaylorRightWithin_eq_caputoDerivRightOrder hα0 hα_notNat hv.contDiffOn
    ⟨by linarith, hxb⟩

private lemma notNat_of_Ioo_zero_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ m : ℕ, α ≠ (m : ℝ) := by
  intro m hm
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp at hm; linarith
  · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    linarith

/-- Explicit integral representation of the left-sided Caputo fractional derivative for
`0 < α < 1` and `v ∈ C^1([a, b])`. -/
theorem caputoTaylorLeftWithin_eq_integral_of_lt_one {α a b x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hv : ContDiffOn ℝ 1 v (Icc a b)) (hx : x ∈ Ioo a b) :
    caputoTaylorLeftWithin α a b v x = caputoDerivLeft α a v x ∧
      caputoTaylorLeftWithin α a b v x = rlIntegralLeft (1 - α) a (deriv v) x ∧
      caputoTaylorLeftWithin α a b v x =
        (1 / Real.Gamma (1 - α)) * ∫ t in a..x, deriv v t * (x - t) ^ (-α) := by
  have hv' : ContDiffOn ℝ (Nat.floor α + 1) v (Icc a b) := by
    simpa [Nat.floor_eq_zero.mpr hα1] using hv
  have hcap : caputoTaylorLeftWithin α a b v x = caputoDerivLeft α a v x := by
    rw [caputoTaylorLeftWithin_eq_caputoDerivOrder hα0.le
        (notNat_of_Ioo_zero_one hα0 hα1) hv' hx,
      Nat.floor_eq_zero.mpr hα1, zero_add, MeasureTheory.caputoDerivOrder_one, caputoDerivLeft_def]
  have hrl : caputoDerivLeft α a v x = rlIntegralLeft (1 - α) a (deriv v) x := by
    rw [caputoDerivLeft_def, MeasureTheory.caputoDeriv_def, rlIntegralLeft_def]
  have hint : rlIntegralLeft (1 - α) a (deriv v) x =
      (1 / Real.Gamma (1 - α)) * ∫ t in a..x, deriv v t * (x - t) ^ (-α) := by
    rw [rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_def,
      intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [smul_eq_mul, show (1 - α) - 1 = -α by ring]; ring
  exact ⟨hcap, hcap.trans hrl, (hcap.trans hrl).trans hint⟩

/-- Explicit integral representation of the right-sided Caputo fractional derivative for
`0 < α < 1` and `v ∈ C^1([a, b])`. -/
theorem caputoTaylorRightWithin_eq_integral_of_lt_one {α a b x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hv : ContDiffOn ℝ 1 v (Icc a b)) (hx : x ∈ Ioo a b) :
    caputoTaylorRightWithin α a b v x = caputoDerivRight α b v x ∧
      caputoTaylorRightWithin α a b v x = -rlIntegralRight (1 - α) b (deriv v) x ∧
      caputoTaylorRightWithin α a b v x =
        -(1 / Real.Gamma (1 - α)) * ∫ t in x..b, deriv v t * (t - x) ^ (-α) := by
  have hv' : ContDiffOn ℝ (Nat.floor α + 1) v (Icc a b) := by
    simpa [Nat.floor_eq_zero.mpr hα1] using hv
  have hcap : caputoTaylorRightWithin α a b v x = caputoDerivRight α b v x := by
    rw [caputoTaylorRightWithin_eq_caputoDerivRightOrder hα0.le
        (notNat_of_Ioo_zero_one hα0 hα1) hv' hx,
      Nat.floor_eq_zero.mpr hα1, zero_add, caputoDerivRight_def]
  have hrl : caputoDerivRight α b v x = -rlIntegralRight (1 - α) b (deriv v) x := by
    rw [caputoDerivRight_def, MeasureTheory.caputoDerivRightOrder_def, rlIntegralRight_def]
    simp only [Nat.cast_one, pow_one, neg_smul, one_smul, iteratedDeriv_one]
  have hint : -rlIntegralRight (1 - α) b (deriv v) x =
      -(1 / Real.Gamma (1 - α)) * ∫ t in x..b, deriv v t * (t - x) ^ (-α) := by
    rw [rlIntegralRight_def, MeasureTheory.riemannLiouvilleIntegralRight_def,
      intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo, neg_mul]
    congr 1; rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [smul_eq_mul, show (1 - α) - 1 = -α by ring]; ring
  exact ⟨hcap, hcap.trans hrl, (hcap.trans hrl).trans hint⟩

/-- Global `ContDiff ℝ 1 v` integral representation of the left-sided Caputo fractional
derivative for `0 < α < 1` and `a < x`. -/
theorem caputoTaylorLeft_eq_integral_of_lt_one {α a x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hv : ContDiff ℝ 1 v) (hax : a < x) :
    caputoTaylorLeft α a v x = caputoDerivLeft α a v x ∧
      caputoTaylorLeft α a v x =
        (1 / Real.Gamma (1 - α)) * ∫ t in a..x, deriv v t * (x - t) ^ (-α) := by
  have hcoinc : caputoTaylorLeft α a v x = caputoTaylorLeftWithin α a (x + 1) v x := by
    rw [caputoTaylorLeft_def, caputoTaylorLeftWithin_def, Nat.floor_eq_zero.mpr hα1]; simp
  have h := caputoTaylorLeftWithin_eq_integral_of_lt_one hα0 hα1 hv.contDiffOn
    (b := x + 1) ⟨hax, by linarith⟩
  rw [← hcoinc] at h; exact ⟨h.1, h.2.2⟩

/-- Global `ContDiff ℝ 1 v` integral representation of the right-sided Caputo fractional
derivative for `0 < α < 1` and `x < b`. -/
theorem caputoTaylorRight_eq_integral_of_lt_one {α b x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hv : ContDiff ℝ 1 v) (hxb : x < b) :
    caputoTaylorRight α b v x = caputoDerivRight α b v x ∧
      caputoTaylorRight α b v x =
        -(1 / Real.Gamma (1 - α)) * ∫ t in x..b, deriv v t * (t - x) ^ (-α) := by
  have hcoinc : caputoTaylorRight α b v x = caputoTaylorRightWithin α (x - 1) b v x := by
    rw [caputoTaylorRight_def, caputoTaylorRightWithin_def, Nat.floor_eq_zero.mpr hα1]; simp
  have h := caputoTaylorRightWithin_eq_integral_of_lt_one hα0 hα1 hv.contDiffOn
    (a := x - 1) ⟨by linarith, hxb⟩
  rw [← hcoinc] at h; exact ⟨h.1, h.2.2⟩

/-- A real function `v : ℝ → ℝ` belongs to $AC^n([a, b])$ (`n ≥ 1`) if `v ∈ C^{n-1}([a, b])` and
its within-interval `(n - 1)`-th derivative `iteratedDerivWithin (n - 1) v (Icc a b)` is
absolutely continuous on `[a, b]`. -/
def IsACOrder (n : ℕ) (v : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) v (Icc a b) ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) v (Icc a b)) a b

@[simp] theorem isACOrder_iff (n : ℕ) (v : ℝ → ℝ) (a b : ℝ) :
    IsACOrder n v a b ↔
      ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) v (Icc a b) ∧
        AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) v (Icc a b)) a b := by
  rw [IsACOrder]

/-- `IsACOrder 1 v a b` is equivalent to `AbsolutelyContinuousOnInterval v a b` when `a ≤ b`. -/
theorem isACOrder_one_iff {v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    IsACOrder 1 v a b ↔ AbsolutelyContinuousOnInterval v a b := by
  rw [isACOrder_iff, Nat.sub_self, Nat.cast_zero, iteratedDerivWithin_zero]
  refine ⟨fun h ↦ h.2, fun hv ↦ ⟨?_, hv⟩⟩
  rw [contDiffOn_zero]
  simpa [uIcc_of_le hab] using hv.continuousOn

/-- Every `v ∈ C^n([a, b])` (`n ≥ 1`, `a ≤ b`) lies in `IsACOrder n v a b`. -/
theorem ContDiffOn.isACOrder {n : ℕ} {v : ℝ → ℝ} {a b : ℝ} (hn : 1 ≤ n) (hab : a ≤ b)
    (hv : ContDiffOn ℝ (n : WithTop ℕ∞) v (Icc a b)) :
    IsACOrder n v a b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [isACOrder_iff, Nat.succ_sub_one]
  refine ⟨hv.of_le (by exact_mod_cast Nat.le_succ m), ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hconst : AbsolutelyContinuousOnInterval
        (fun _ : ℝ ↦ iteratedDerivWithin m v (Icc a a) a) a a :=
      (contDiff_const : ContDiff ℝ 1
        (fun _ : ℝ ↦ iteratedDerivWithin m v (Icc a a) a)).contDiffOn.absolutelyContinuousOnInterval
    exact hconst.congr (fun t ht ↦ by rw [uIcc_self, mem_singleton_iff] at ht; subst ht; rfl)
  · have h1 := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
        (uniqueDiffOn_Icc hlt)).mp (by simpa [Nat.cast_succ] using hv)
    have h1' : ContDiffOn ℝ 1 (iteratedDerivWithin m v (Icc a b)) (uIcc a b) := by
      rw [uIcc_of_le hab]; exact h1.2
    exact h1'.absolutelyContinuousOnInterval

/-- Spatial reflection `s ↦ a + b - s` preserves `IsACOrder n · a b`. -/
theorem IsACOrder.comp_const_sub {n : ℕ} {v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hv : IsACOrder n v a b) :
    IsACOrder n (fun s ↦ v (a + b - s)) a b := by
  rw [isACOrder_iff] at hv ⊢
  have hcd : ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) (fun s ↦ v (a + b - s)) (Icc a b) :=
    hv.1.comp (contDiff_const.sub contDiff_id).contDiffOn fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hvadd : (a + b) +ᵥ -(Icc a b) = Icc a b := by
    ext y; simp only [Set.mem_vadd_set, Set.mem_neg, Set.mem_Icc, vadd_eq_add]
    exact ⟨fun ⟨t, ⟨ht1, ht2⟩, hty⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨y - (a + b), ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hder : iteratedDerivWithin (n - 1) (fun s ↦ v (a + b - s)) (Icc a b) =
      fun s ↦ (-1 : ℝ) ^ (n - 1) • iteratedDerivWithin (n - 1) v (Icc a b) (a + b - s) := by
    rw [iteratedDerivWithin_comp_const_sub (a + b), hvadd]
  refine ⟨hcd, ?_⟩
  rw [hder]
  exact (absolutelyContinuousOnInterval_comp_const_sub hab hv.2).const_smul ((-1 : ℝ) ^ (n - 1))

private lemma deriv_iteratedDerivWithin_eq_iteratedDeriv_succ {m : ℕ} {v : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Ioo a b) :
    deriv (iteratedDerivWithin m v (Icc a b)) t = iteratedDeriv (m + 1) v t := by
  have hev : iteratedDerivWithin m v (Icc a b) =ᶠ[𝓝 t] iteratedDeriv m v := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    have hset : Icc a b =ᶠ[𝓝 u] univ := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with y hy
      exact ⟨fun _ ↦ trivial, fun _ ↦ Ioo_subset_Icc_self hy⟩
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, ← iteratedDerivWithin_univ,
      iteratedFDerivWithin_congr_set hset m]
  rw [Filter.EventuallyEq.deriv_eq hev, iteratedDeriv_succ]

private lemma riemannLiouvilleIntegral_nat_iteratedDeriv_of_isACOrder {n : ℕ} {a b x : ℝ}
    {v : ℝ → ℝ} (hn : 1 ≤ n) (hv : IsACOrder n v a b) (hx : x ∈ Icc a b) :
    riemannLiouvilleIntegral (n : ℝ) a (iteratedDeriv n v) x =
      v x - ∑ k ∈ Finset.range n,
        (iteratedDerivWithin k v (Icc a b) a / (k.factorial : ℝ)) * (x - a) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp [MeasureTheory.riemannLiouvilleIntegral_same, Finset.sum_range_succ']
  · have hab : a < b := hax.trans_le hx.2
    cases m with
    | zero =>
      rw [show Nat.succ 0 = 1 from rfl, isACOrder_one_iff hab.le] at hv
      have hv_ax : AbsolutelyContinuousOnInterval v a x := hv.mono
        (by rw [uIcc_of_le hab.le, uIcc_of_le hax.le]; exact Icc_subset_Icc_right hx.2)
      rw [Nat.cast_one, MeasureTheory.riemannLiouvilleIntegral_one]
      have hcongr : ∫ t in Ioo a x, iteratedDeriv 1 v t = ∫ t in Ioo a x, deriv v t :=
        setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ congrFun iteratedDeriv_one t
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax.le,
        hv_ax.integral_deriv_eq_sub_of_finiteDimensional, Finset.sum_range_one]
      simp [iteratedDerivWithin_zero]
    | succ k =>
      let g : ℝ → ℝ := iteratedDerivWithin (k + 1) v (Icc a b)
      have hv_cd : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v (Icc a b) := by
        simpa [Nat.succ_sub_one] using hv.1
      have hg_ac : AbsolutelyContinuousOnInterval g a b := by
        simpa [g, Nat.succ_sub_one] using hv.2
      have hm_rem := riemannLiouvilleIntegral_nat_iteratedDerivWithin (Nat.succ_pos k) hv_cd hx
      have hg_int : IntegrableOn (deriv g) (Ioo a b) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
          hg_ac.intervalIntegrable_deriv_of_finiteDimensional
      have hsplit : riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a g x =
          riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a (fun _ ↦ g a) x +
            riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a (rlIntegralLeft 1 a (deriv g)) x := by
        have hcongr : riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a g x =
            riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a
              (fun t ↦ g a + rlIntegralLeft 1 a (deriv g) t) x := by
          refine MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦ ?_
          have hgt : AbsolutelyContinuousOnInterval g a t := hg_ac.mono
            (by rw [uIcc_of_le hab.le, uIcc_of_le ht.1.le]
                exact Icc_subset_Icc_right (ht.2.le.trans hx.2))
          rw [rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_one,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
            hgt.integral_deriv_eq_sub_of_finiteDimensional]
          ring
        have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have h_const_int : RiemannLiouvilleIntegrable ((k + 1 : ℕ) : ℝ) a (fun _ ↦ g a) x :=
          continuousOn_const.riemannLiouvilleIntegrable hk_pos
        have h_comp := rlIntegralLeft_comp_of_integrableOn hk_pos one_pos (by linarith) hg_int hx
        rw [hcongr]
        exact MeasureTheory.riemannLiouvilleIntegral_add h_const_int h_comp.2.1
      have h_const_val : riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a (fun _ ↦ g a) x =
          (g a / ((k + 1).factorial : ℝ)) * (x - a) ^ (k + 1) := by
        rw [MeasureTheory.riemannLiouvilleIntegral_const (by positivity) hax.le (g a),
          Real.rpow_natCast, Real.Gamma_nat_eq_factorial, smul_eq_mul]
        ring
      have h_deriv_val :
          riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a (rlIntegralLeft 1 a (deriv g)) x =
            riemannLiouvilleIntegral (((k + 1).succ : ℕ) : ℝ) a
              (iteratedDeriv (k + 1).succ v) x := by
        have h_comp := (rlIntegralLeft_comp_of_integrableOn (α := ((k + 1 : ℕ) : ℝ)) (β := 1)
          (by positivity) one_pos (by linarith) hg_int hx).2.2
        rw [← rlIntegralLeft_def, h_comp,
          show ((k + 1 : ℕ) : ℝ) + 1 = (((k + 1).succ : ℕ) : ℝ) by push_cast; ring,
          rlIntegralLeft_def]
        refine MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦ ?_
        exact deriv_iteratedDerivWithin_eq_iteratedDeriv_succ ⟨ht.1, ht.2.trans_le hx.2⟩
      have h_sum_step : ∑ j ∈ Finset.range (k + 1).succ,
          (iteratedDerivWithin j v (Icc a b) a / (j.factorial : ℝ)) * (x - a) ^ j =
          (∑ j ∈ Finset.range (k + 1),
            (iteratedDerivWithin j v (Icc a b) a / (j.factorial : ℝ)) * (x - a) ^ j) +
            (g a / ((k + 1).factorial : ℝ)) * (x - a) ^ (k + 1) :=
        Finset.sum_range_succ _ (k + 1)
      have hm_rem' : riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a g x =
          v x - ∑ j ∈ Finset.range (k + 1),
            (iteratedDerivWithin j v (Icc a b) a / (j.factorial : ℝ)) * (x - a) ^ j := hm_rem
      rw [hsplit, h_const_val, h_deriv_val] at hm_rem'
      rw [h_sum_step]
      linarith

/-- **Theorem 2.1 (`th2.1`, eq. `(2.19)`) of `main.tex` for `v ∈ AC^n([a, b])`**: for non-integer
`α ≥ 0`, `n = Nat.floor α + 1`, `a ≤ b`, and `v ∈ AC^n([a, b])`, almost everywhere on `[a, b]`
`caputoTaylorLeftWithin α a b v x = MeasureTheory.caputoDerivOrder (Nat.floor α + 1) α a v x`. -/
theorem ae_caputoTaylorLeftWithin_eq_caputoDerivOrder_of_ac {α a b : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα_notNat : ∀ m : ℕ, α ≠ (m : ℝ)) (hab : a ≤ b)
    (hv : IsACOrder (Nat.floor α + 1) v a b) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)),
      caputoTaylorLeftWithin α a b v x =
        MeasureTheory.caputoDerivOrder (Nat.floor α + 1) α a v x := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Icc_self]; simp
  · set n : ℕ := Nat.floor α + 1
    obtain ⟨_, hν_hi⟩ := floor_lt_and_lt_floor_add_one hα0 hα_notNat
    have hsub_pos : 0 < (n : ℝ) - α := sub_pos.mpr hν_hi
    let g : ℝ → ℝ := iteratedDerivWithin (Nat.floor α) v (Icc a b)
    have hg_ac : AbsolutelyContinuousOnInterval g a b := by
      simpa [g, n, Nat.add_sub_cancel] using hv.2
    have hg_int : IntegrableOn (deriv g) (Ioo a b) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp
        hg_ac.intervalIntegrable_deriv_of_finiteDimensional
    let h : ℝ → ℝ := MeasureTheory.caputoDerivOrder n α a v
    have hcomp_b := rlIntegralLeft_comp_of_integrableOn (α := 1) (β := (n : ℝ) - α)
      one_pos hsub_pos (by linarith) hg_int (right_mem_Icc.mpr hlt.le)
    have hh_int : IntegrableOn h (Ioo a b) := by
      have h1 : IntegrableOn (rlIntegralLeft ((n : ℝ) - α) a (deriv g)) (Ioo a b) := by
        simpa [rlIntegralLeft_def, riemannLiouvilleIntegrable_iff, smul_eq_mul] using hcomp_b.2.1
      refine h1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      dsimp only [h, g, n]
      rw [MeasureTheory.caputoDerivOrder_def, rlIntegralLeft_def]
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      exact deriv_iteratedDerivWithin_eq_iteratedDeriv_succ ⟨hs.1, hs.2.trans ht.2⟩
    have hh_ii : IntervalIntegrable h volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr hh_int
    let H : ℝ → ℝ := fun y ↦ ∫ t in a..y, h t
    have hH_cont : ContinuousOn H (Icc a b) := by
      have hh_icc : IntegrableOn h (uIcc a b) := by
        rwa [uIcc_of_le hlt.le, IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      simpa [uIcc_of_le hlt.le] using intervalIntegral.continuousOn_primitive_interval hh_icc
    let p : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range n,
      (iteratedDerivWithin k v (Icc a b) a / (k.factorial : ℝ)) * (t - a) ^ k
    have hprim_eq : ∀ y ∈ Ioo a b,
        rlIntegralLeft ((n : ℝ) - α) a (fun t ↦ v t - p t) y =
          rlIntegralLeft (n : ℝ) a h y := fun y hy ↦ by
      have hsub1 : rlIntegralLeft ((n : ℝ) - α) a (fun t ↦ v t - p t) y =
          rlIntegralLeft ((n : ℝ) - α) a (rlIntegralLeft (n : ℝ) a (deriv g)) y := by
        rw [rlIntegralLeft_def, rlIntegralLeft_def]
        refine MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦ ?_
        have hrem := riemannLiouvilleIntegral_nat_iteratedDeriv_of_isACOrder
          (Nat.succ_pos (Nat.floor α)) hv (Ioo_subset_Icc_self ⟨ht.1, ht.2.trans hy.2⟩)
        rw [← hrem, rlIntegralLeft_def]
        refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
        dsimp only [g, n]
        exact (deriv_iteratedDerivWithin_eq_iteratedDeriv_succ
          ⟨hs.1, hs.2.trans (ht.2.trans hy.2)⟩).symm
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by dsimp [n]; push_cast; linarith
      have h1 := (rlIntegralLeft_comp_of_integrableOn hsub_pos hn_pos
        (by linarith) hg_int (Ioo_subset_Icc_self hy)).2.2
      have h2 := (rlIntegralLeft_comp_of_integrableOn hn_pos hsub_pos
        (by linarith) hg_int (Ioo_subset_Icc_self hy)).2.2
      rw [hsub1, h1, add_comm ((n : ℝ) - α) (n : ℝ), ← h2,
        rlIntegralLeft_def, rlIntegralLeft_def, rlIntegralLeft_def]
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦ ?_
      dsimp only [h, g, n]
      rw [MeasureTheory.caputoDerivOrder_def]
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      exact deriv_iteratedDerivWithin_eq_iteratedDeriv_succ ⟨hs.1, hs.2.trans (ht.2.trans hy.2)⟩
    have hlebesgue := hh_ii.ae_hasDerivAt_integral
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hlebesgue] with x hx_leb hx
    have hx_hasDeriv : HasDerivAt H (h x) x :=
      hx_leb (uIcc_of_le hlt.le ▸ Ioo_subset_Icc_self hx) a left_mem_uIcc
    rw [caputoTaylorLeftWithin_def, rlDerivLeftOrder_def,
      MeasureTheory.riemannLiouvilleDerivOrder_def, ← rlIntegralLeft_def]
    change iteratedDeriv n (rlIntegralLeft ((n : ℝ) - α) a (fun t ↦ v t - p t)) x = h x
    cases hm : Nat.floor α with
    | zero =>
      have hn1 : n = 1 := by dsimp [n]; rw [hm]
      have hev : rlIntegralLeft ((n : ℝ) - α) a (fun t ↦ v t - p t) =ᶠ[𝓝 x] H := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        rw [hprim_eq y hy, hn1, Nat.cast_one, rlIntegralLeft_def,
          MeasureTheory.riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hy.1.le]
      rw [hn1] at hev ⊢
      rw [iteratedDeriv_one, hev.deriv_eq]
      exact hx_hasDeriv.deriv
    | succ k =>
      have hm_ge1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hn_eq : n = (k + 1) + 1 := by dsimp [n]; rw [hm]
      have h_iter_eq : ∀ y ∈ Ioo a b,
          rlIntegralLeft (n : ℝ) a h y = riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a H y :=
        fun y hy ↦ by
          have hn_real : (n : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by rw [hn_eq]; push_cast; ring
          have hcomp := (rlIntegralLeft_comp_of_integrableOn (α := ((k + 1 : ℕ) : ℝ)) (β := 1)
            (by exact_mod_cast hm_ge1) one_pos (by linarith) hh_int (Ioo_subset_Icc_self hy)).2.2
          rw [hn_real, ← hcomp, rlIntegralLeft_def]
          refine MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦ ?_
          rw [rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_one,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le]
      have hev_m : ∀ y ∈ Ioo a b,
          iteratedDeriv (k + 1) (rlIntegralLeft ((n : ℝ) - α) a (fun t ↦ v t - p t)) y = H y :=
        fun y hy ↦ by
          have hev_y : rlIntegralLeft ((n : ℝ) - α) a (fun t ↦ v t - p t) =ᶠ[𝓝 y]
              riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) a H := by
            filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
            rw [hprim_eq z hz, h_iter_eq z hz]
          rw [hev_y.iteratedDeriv_eq (k + 1)]
          exact MeasureTheory.iteratedDeriv_riemannLiouvilleIntegral_nat hm_ge1 hH_cont hy
      have hev_deriv :
          iteratedDeriv (k + 1) (rlIntegralLeft ((n : ℝ) - α) a (fun t ↦ v t - p t)) =ᶠ[𝓝 x] H := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hev_m y hy
      rw [hn_eq] at hev_deriv ⊢
      rw [iteratedDeriv_succ, hev_deriv.deriv_eq]
      exact hx_hasDeriv.deriv

/-- **Theorem 2.1 (`th2.1`, eq. `(2.20)`) of `main.tex` for `v ∈ AC^n([a, b])`**: for non-integer
`α ≥ 0`, `n = Nat.floor α + 1`, `a ≤ b`, and `v ∈ AC^n([a, b])`, almost everywhere on `[a, b]`
`caputoTaylorRightWithin α a b v x =
  MeasureTheory.caputoDerivRightOrder (Nat.floor α + 1) α b v x`. -/
theorem ae_caputoTaylorRightWithin_eq_caputoDerivRightOrder_of_ac {α a b : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα_notNat : ∀ m : ℕ, α ≠ (m : ℝ)) (hab : a ≤ b)
    (hv : IsACOrder (Nat.floor α + 1) v a b) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)),
      caputoTaylorRightWithin α a b v x =
        MeasureTheory.caputoDerivRightOrder (Nat.floor α + 1) α b v x := by
  let w : ℝ → ℝ := fun s ↦ v (a + b - s)
  have hw_ac : IsACOrder (Nat.floor α + 1) w a b := hv.comp_const_sub hab
  have hleft := ae_caputoTaylorLeftWithin_eq_caputoDerivOrder_of_ac hα0 hα_notNat hab hw_ac
  rw [ae_restrict_iff' measurableSet_Icc] at hleft ⊢
  have hrefl := (Measure.measurePreserving_sub_left volume (a + b)).quasiMeasurePreserving.ae hleft
  have hvadd : (a + b) +ᵥ -(Icc a b) = Icc a b := by
    ext y; simp only [Set.mem_vadd_set, Set.mem_neg, Set.mem_Icc, vadd_eq_add]
    exact ⟨fun ⟨t, ⟨ht1, ht2⟩, hty⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨y - (a + b), ⟨by linarith, by linarith⟩, by ring⟩⟩
  have htay_refl : ∀ x, caputoTaylorRightWithin α a b v x =
      caputoTaylorLeftWithin α a b w (a + b - x) := by
    intro x
    rw [caputoTaylorRightWithin_def, caputoTaylorLeftWithin_def, rlDerivRightOrder_def,
      rlDerivLeftOrder_def, MeasureTheory.riemannLiouvilleDerivRightOrder_eq_left_comp_sub _ α a b]
    refine congrArg (fun f ↦ MeasureTheory.riemannLiouvilleDerivOrder _ α a f (a + b - x)) ?_
    ext s; dsimp only [w]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hder : iteratedDerivWithin k w (Icc a b) a =
        (-1 : ℝ) ^ k * iteratedDerivWithin k v (Icc a b) b := by
      dsimp only [w]
      simpa only [hvadd, add_sub_cancel_left, smul_eq_mul] using
        congrFun (iteratedDerivWithin_comp_const_sub (n := k) (f := v) (s := Icc a b) (a + b)) a
    rw [hder, show b - (a + b - s) = s - a by ring]
  filter_upwards [hrefl] with x hx_left hx
  have hx_refl : a + b - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [htay_refl x, hx_left hx_refl,
    MeasureTheory.caputoDerivRightOrder_eq_left_comp_sub (Nat.floor α + 1) α a b]

/-- **Proposition 2.1 (`P21`, eq. `(2.23)`) of `main.tex` for `v ∈ AC^n([a, b])`**: for `α > 0`,
`n = Nat.floor α + 1`, and `v ∈ AC^n([a, b])`,
`I_{a+}^α ({}^C D_{a+}^{n, α} v)(x) = v(x) - ∑ k < n, (v_{[a, b]}^{(k)}(a) / k!) * (x - a)^k`. -/
theorem rlIntegralLeft_caputoDerivOrder_of_ac {α a b x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hv : IsACOrder (Nat.floor α + 1) v a b) (hx : x ∈ Icc a b) :
    rlIntegralLeft α a (MeasureTheory.caputoDerivOrder (Nat.floor α + 1) α a v) x =
      v x - ∑ k ∈ Finset.range (Nat.floor α + 1),
        (iteratedDerivWithin k v (Icc a b) a / (k.factorial : ℝ)) * (x - a) ^ k := by
  set n : ℕ := Nat.floor α + 1
  have hsub_pos : 0 < (n : ℝ) - α :=
    sub_pos.mpr (by dsimp [n]; push_cast; exact Nat.lt_floor_add_one α)
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · dsimp [n]
    rw [rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_same, Finset.sum_range_succ']
    simp [sub_self]
  · have hab : a < b := hax.trans_le hx.2
    let g : ℝ → ℝ := iteratedDerivWithin (n - 1) v (Icc a b)
    have hg_int : IntegrableOn (deriv g) (Ioo a b) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
        hv.2.intervalIntegrable_deriv_of_finiteDimensional
    have hcongr : rlIntegralLeft α a (MeasureTheory.caputoDerivOrder n α a v) x =
        rlIntegralLeft α a (rlIntegralLeft ((n : ℝ) - α) a (deriv g)) x := by
      rw [rlIntegralLeft_def, rlIntegralLeft_def]
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦ ?_
      rw [MeasureTheory.caputoDerivOrder_def, rlIntegralLeft_def]
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel (Nat.succ_pos _)).symm
      conv_lhs => rw [hn_eq]
      exact (deriv_iteratedDerivWithin_eq_iteratedDeriv_succ
        ⟨hs.1, hs.2.trans (ht.2.trans_le hx.2)⟩).symm
    have h1_le : (1 : ℝ) ≤ α + ((n : ℝ) - α) := by
      rw [add_sub_cancel]; exact_mod_cast Nat.succ_pos (Nat.floor α)
    have h_comp := (rlIntegralLeft_comp_of_integrableOn hα0 hsub_pos h1_le hg_int hx).2.2
    rw [hcongr, h_comp, add_sub_cancel, rlIntegralLeft_def]
    have hcongr2 : riemannLiouvilleIntegral (n : ℝ) a (deriv g) x =
        riemannLiouvilleIntegral (n : ℝ) a (iteratedDeriv n v) x := by
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel (Nat.succ_pos _)).symm
      conv_rhs => rw [hn_eq]
      exact deriv_iteratedDerivWithin_eq_iteratedDeriv_succ ⟨hs.1, hs.2.trans_le hx.2⟩
    rw [hcongr2]
    exact riemannLiouvilleIntegral_nat_iteratedDeriv_of_isACOrder (Nat.succ_pos _) hv hx

/-- **Proposition 2.1 (`P21`, eq. `(2.24)`) of `main.tex` for `v ∈ AC^n([a, b])`**: for `α > 0`,
`n = Nat.floor α + 1`, and `v ∈ AC^n([a, b])`,
`I_{b-}^α ({}^C D_{b-}^{n, α} v)(x) =
v(x) - ∑ k < n, ((-1)^k * v_{[a, b]}^{(k)}(b) / k!) * (b - x)^k`. -/
theorem rlIntegralRight_caputoDerivRightOrder_of_ac {α a b x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hv : IsACOrder (Nat.floor α + 1) v a b) (hx : x ∈ Icc a b) :
    rlIntegralRight α b (MeasureTheory.caputoDerivRightOrder (Nat.floor α + 1) α b v) x =
      v x - ∑ k ∈ Finset.range (Nat.floor α + 1),
        ((-1 : ℝ) ^ k * iteratedDerivWithin k v (Icc a b) b / (k.factorial : ℝ)) *
          (b - x) ^ k := by
  set n : ℕ := Nat.floor α + 1
  let w : ℝ → ℝ := fun s ↦ v (a + b - s)
  have hw_ac : IsACOrder n w a b := hv.comp_const_sub (hx.1.trans hx.2)
  have hx_refl : a + b - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [rlIntegralRight_def, MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub α a b]
  have hcongr : riemannLiouvilleIntegral α a
        (fun s ↦ MeasureTheory.caputoDerivRightOrder n α b v (a + b - s)) (a + b - x) =
      rlIntegralLeft α a (MeasureTheory.caputoDerivOrder n α a w) (a + b - x) := by
    rw [rlIntegralLeft_def]
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun s _ ↦ ?_
    rw [MeasureTheory.caputoDerivRightOrder_eq_left_comp_sub n α a b v (a + b - s), sub_sub_cancel]
  rw [hcongr, rlIntegralLeft_caputoDerivOrder_of_ac hα0 hw_ac hx_refl]
  have hval : w (a + b - x) = v x := by dsimp [w]; rw [sub_sub_cancel]
  have hvadd : (a + b) +ᵥ -(Icc a b) = Icc a b := by
    ext y
    simp only [Set.mem_vadd_set, Set.mem_neg, Set.mem_Icc, vadd_eq_add]
    exact ⟨fun ⟨t, ⟨ht1, ht2⟩, hty⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨y - (a + b), ⟨by linarith, by linarith⟩, by ring⟩⟩
  rw [hval]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hder : iteratedDerivWithin k w (Icc a b) a =
      (-1 : ℝ) ^ k * iteratedDerivWithin k v (Icc a b) b := by
    dsimp only [w]
    simpa only [hvadd, add_sub_cancel_left, smul_eq_mul] using
      congrFun (iteratedDerivWithin_comp_const_sub (n := k) (f := v) (s := Icc a b) (a + b)) a
  rw [hder, show a + b - x - a = b - x by ring]

/-- General-order left-sided Caputo–Volterra inversion identity on `[a, b]`: for `α > 0`,
`n = Nat.floor α + 1`, and `v ∈ C^n([a, b])`,
`I_{a+}^α ({}^C D_{a+}^{n, α} v)(x) = v(x) - ∑ k < n, (v_{[a, b]}^{(k)}(a) / k!) * (x - a)^k`. -/
theorem rlIntegralLeft_caputoDerivOrder {α a b x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hv : ContDiffOn ℝ (Nat.floor α + 1) v (Icc a b)) (hx : x ∈ Icc a b) :
    rlIntegralLeft α a (MeasureTheory.caputoDerivOrder (Nat.floor α + 1) α a v) x =
      v x - ∑ k ∈ Finset.range (Nat.floor α + 1),
        (iteratedDerivWithin k v (Icc a b) a / (k.factorial : ℝ)) * (x - a) ^ k :=
  rlIntegralLeft_caputoDerivOrder_of_ac hα0
    (ContDiffOn.isACOrder (Nat.succ_pos _) (hx.1.trans hx.2) hv) hx

/-- General-order right-sided Caputo–Volterra inversion identity on `[a, b]`: for `α > 0`,
`n = Nat.floor α + 1`, and `v ∈ C^n([a, b])`,
`I_{b-}^α ({}^C D_{b-}^{n, α} v)(x) =
v(x) - ∑ k < n, ((-1)^k * v_{[a, b]}^{(k)}(b) / k!) * (b - x)^k`. -/
theorem rlIntegralRight_caputoDerivRightOrder {α a b x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hv : ContDiffOn ℝ (Nat.floor α + 1) v (Icc a b)) (hx : x ∈ Icc a b) :
    rlIntegralRight α b (MeasureTheory.caputoDerivRightOrder (Nat.floor α + 1) α b v) x =
      v x - ∑ k ∈ Finset.range (Nat.floor α + 1),
        ((-1 : ℝ) ^ k * iteratedDerivWithin k v (Icc a b) b / (k.factorial : ℝ)) *
          (b - x) ^ k :=
  rlIntegralRight_caputoDerivRightOrder_of_ac hα0
    (ContDiffOn.isACOrder (Nat.succ_pos _) (hx.1.trans hx.2) hv) hx

end CaputoTaylorIdentities

section Section2Errata

/-- Counterexample to the right-sided Caputo definition without the alternating sign `(-1)^k`:
for `α = 3 / 2`, `n = 2`, `b = 1`, `x = 0`, and `v(t) = 1 - t`,
`caputoDerivRightOrder 2 (3 / 2) 1 v 0 = 0`, whereas the unsigned Taylor-subtracted formula is
nonzero. -/
theorem not_def23_right_without_altSign :
    MeasureTheory.caputoDerivRightOrder 2 (3 / 2) 1 (fun t : ℝ ↦ 1 - t) 0 = 0 ∧
      rlDerivRightOrder (3 / 2) 1
        (fun t ↦ (1 - t) - ∑ k ∈ Finset.range 2,
          (iteratedDeriv k (fun s : ℝ ↦ 1 - s) 1 / (k.factorial : ℝ)) * (1 - t) ^ k) 0 ≠ 0 := by
  have hw := MeasureTheory.riemannLiouvilleDerivRightOrder_boundary_defect_witness
  have hfl : Nat.floor (3 / 2 : ℝ) = 1 :=
    (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hfloor : Nat.floor (3 / 2 : ℝ) + 1 = 2 := by rw [hfl]
  have hd1 : deriv (fun s : ℝ ↦ 1 - s) = fun _ ↦ (-1 : ℝ) :=
    funext fun s ↦ ((hasDerivAt_id' s).const_sub (1 : ℝ)).deriv
  have hfun : (fun t : ℝ ↦ (1 - t) - ∑ k ∈ Finset.range 2,
      (iteratedDeriv k (fun s : ℝ ↦ 1 - s) 1 / (k.factorial : ℝ)) * (1 - t) ^ k) =
      (2 : ℝ) • fun t : ℝ ↦ 1 - t := by
    ext t; rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_one, iteratedDeriv_zero, iteratedDeriv_one, hd1, sub_self,
      Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one, zero_mul, div_one, zero_add,
      Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨hw.2.1, ?_⟩
  rw [rlDerivRightOrder_def, hfloor, hfun, MeasureTheory.riemannLiouvilleDerivRightOrder_smul,
    hw.1, smul_eq_mul]
  exact mul_ne_zero two_ne_zero (inv_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne')

/-- Counterexample showing non-integrability of the Caputo integral kernel at the integer
boundary `n = α` (`α = 1`, `v(t) = t`, `Ioo 0 1`). -/
theorem not_integrableOn_caputoKernel_nat :
    ¬ IntegrableOn (fun t ↦ deriv (fun s : ℝ ↦ s) t / (1 - t)) (Ioo 0 1) := by
  have hderiv : deriv (fun s : ℝ ↦ s) = fun _ ↦ (1 : ℝ) :=
    funext fun s ↦ (hasDerivAt_id s).deriv
  exact MeasureTheory.not_integrableOn_caputoKernel_at_eq (a := 0) (x := 1)
    zero_lt_one (by rw [hderiv]; exact continuousOn_const) (by rw [hderiv]; exact one_ne_zero)

/-- Counterexample refuting the misprinted left-hand side `I_{a+}^α ({}^C D_{a+}^α v)(x) =
v(x) - v(b)` at `α = 1 / 2`, `[a, b] = [0, 1]`, `x = 1`, `v(t) = t`. -/
theorem not_rlIntegralLeft_caputoDerivLeft_eq_sub_right :
    rlIntegralLeft (1 / 2) 0 (caputoDerivLeft (1 / 2) 0 (fun t : ℝ ↦ t)) 1 ≠
      (fun t : ℝ ↦ t) 1 - (fun t : ℝ ↦ t) 1 := by
  have hinv := rlIntegralLeft_caputoDerivLeft (α := 1 / 2) (a := 0) (b := 1) (x := 1)
    (v := fun t : ℝ ↦ t) (by norm_num) (by norm_num) contDiff_id.contDiffOn
    ⟨zero_le_one, le_rfl⟩
  rw [hinv]; norm_num

private noncomputable def cantorStep (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * f (3 * x) + (1 / 2 : ℝ) * f (3 * x - 2)

private noncomputable def cantorSeq : ℕ → ℝ → ℝ
  | 0, x => max 0 (min 1 x)
  | n + 1, x => cantorStep (cantorSeq n) x

private lemma cantorSeq_zero_of_nonpos : ∀ n : ℕ, ∀ {x : ℝ}, x ≤ 0 → cantorSeq n x = 0
  | 0, x, hx => by simp [cantorSeq, hx, le_trans hx zero_le_one]
  | n + 1, x, hx => by
    simp only [cantorSeq, cantorStep]
    rw [cantorSeq_zero_of_nonpos n (by linarith), cantorSeq_zero_of_nonpos n (by linarith)]
    ring

private lemma cantorSeq_one_of_one_le : ∀ n : ℕ, ∀ {x : ℝ}, 1 ≤ x → cantorSeq n x = 1
  | 0, x, hx => by simp [cantorSeq, hx]
  | n + 1, x, hx => by
    simp only [cantorSeq, cantorStep]
    rw [cantorSeq_one_of_one_le n (by linarith), cantorSeq_one_of_one_le n (by linarith)]
    ring

private lemma cantorSeq_mem_Icc : ∀ n : ℕ, ∀ x : ℝ,
    0 ≤ cantorSeq n x ∧ cantorSeq n x ≤ 1
  | 0, x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  | n + 1, x => by
    have h1 := cantorSeq_mem_Icc n (3 * x)
    have h2 := cantorSeq_mem_Icc n (3 * x - 2)
    simp only [cantorSeq, cantorStep]
    constructor <;> linarith

private lemma continuous_cantorSeq : ∀ n : ℕ, Continuous (cantorSeq n)
  | 0 => continuous_const.max (continuous_const.min continuous_id)
  | n + 1 =>
    (continuous_const.mul ((continuous_cantorSeq n).comp
      (continuous_const.mul continuous_id))).add (continuous_const.mul
      ((continuous_cantorSeq n).comp ((continuous_const.mul continuous_id).sub continuous_const)))

private lemma cantorSeq_diff_le : ∀ (n : ℕ) (x : ℝ),
    |cantorSeq (n + 1) x - cantorSeq n x| ≤ (1 / 2 : ℝ) ^ n
  | 0, x => by
    have h0 := cantorSeq_mem_Icc 0 x
    have h1 := cantorSeq_mem_Icc 1 x
    rw [pow_zero, abs_le]; constructor <;> linarith
  | n + 1, x => by
    have ih := cantorSeq_diff_le n
    have h1 : cantorSeq (n + 1 + 1) x =
        (1 / 2 : ℝ) * cantorSeq (n + 1) (3 * x) + (1 / 2 : ℝ) * cantorSeq (n + 1) (3 * x - 2) :=
      rfl
    have h0 : cantorSeq (n + 1) x =
        (1 / 2 : ℝ) * cantorSeq n (3 * x) + (1 / 2 : ℝ) * cantorSeq n (3 * x - 2) := rfl
    rw [h1, h0]
    rcases le_or_gt (3 * x - 2) 0 with hle | hgt
    · rw [cantorSeq_zero_of_nonpos n hle, cantorSeq_zero_of_nonpos (n + 1) hle]
      have heq : (1 / 2 : ℝ) * cantorSeq (n + 1) (3 * x) + 1 / 2 * 0 -
          ((1 / 2 : ℝ) * cantorSeq n (3 * x) + 1 / 2 * 0) =
          (1 / 2 : ℝ) * (cantorSeq (n + 1) (3 * x) - cantorSeq n (3 * x)) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), pow_succ']
      exact mul_le_mul_of_nonneg_left (ih (3 * x)) (by norm_num)
    · have hge : (1 : ℝ) ≤ 3 * x := by linarith
      rw [cantorSeq_one_of_one_le n hge, cantorSeq_one_of_one_le (n + 1) hge]
      have heq : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * cantorSeq (n + 1) (3 * x - 2) -
          ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * cantorSeq n (3 * x - 2)) =
          (1 / 2 : ℝ) * (cantorSeq (n + 1) (3 * x - 2) - cantorSeq n (3 * x - 2)) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), pow_succ']
      exact mul_le_mul_of_nonneg_left (ih (3 * x - 2)) (by norm_num)

private noncomputable def cantorFun (x : ℝ) : ℝ :=
  cantorSeq 0 x + ∑' n : ℕ, (cantorSeq (n + 1) x - cantorSeq n x)

private lemma summable_cantorSeq_diff (x : ℝ) :
    Summable (fun n : ℕ ↦ cantorSeq (n + 1) x - cantorSeq n x) :=
  Summable.of_norm_bounded
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) fun n ↦ by
    simpa [Real.norm_eq_abs] using cantorSeq_diff_le n x

private lemma tendsto_cantorSeq (x : ℝ) :
    Tendsto (fun N : ℕ ↦ cantorSeq N x) atTop (𝓝 (cantorFun x)) := by
  have hsum := ((summable_cantorSeq_diff x).hasSum.tendsto_sum_nat).const_add (cantorSeq 0 x)
  refine hsum.congr fun N ↦ ?_
  rw [Finset.sum_range_sub (fun n ↦ cantorSeq n x) N]
  ring

private lemma continuous_cantorFun : Continuous cantorFun := by
  refine (continuous_cantorSeq 0).add
    (continuous_tsum (u := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) ?_ ?_ ?_)
  · intro n; exact (continuous_cantorSeq (n + 1)).sub (continuous_cantorSeq n)
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  · intro n x; simpa [Real.norm_eq_abs] using cantorSeq_diff_le n x

private lemma cantorFun_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : cantorFun x = 0 :=
  tendsto_nhds_unique (tendsto_cantorSeq x)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ (cantorSeq_zero_of_nonpos n hx).symm)

private lemma cantorFun_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : cantorFun x = 1 :=
  tendsto_nhds_unique (tendsto_cantorSeq x)
    ((tendsto_const_nhds (x := (1 : ℝ))).congr fun n ↦ (cantorSeq_one_of_one_le n hx).symm)

private lemma cantorFun_step (x : ℝ) :
    cantorFun x = (1 / 2 : ℝ) * cantorFun (3 * x) + (1 / 2 : ℝ) * cantorFun (3 * x - 2) := by
  have h1 : Tendsto (fun n ↦ cantorSeq (n + 1) x) atTop (𝓝 (cantorFun x)) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_cantorSeq x)
  have h2 := ((tendsto_cantorSeq (3 * x)).const_mul (1 / 2 : ℝ)).add
    ((tendsto_cantorSeq (3 * x - 2)).const_mul (1 / 2 : ℝ))
  exact tendsto_nhds_unique h1 h2

private lemma ae_hasDerivAt_cantorFun_zero :
    ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt cantorFun 0 t := by
  let E : Set ℝ := {x ∈ Ioo (0 : ℝ) 1 | ¬ HasDerivAt cantorFun 0 x}
  have hE_sub : E ⊆ ({1 / 3, 2 / 3} : Set ℝ) ∪
      ((fun x : ℝ ↦ 3 * x) ⁻¹' E) ∪ ((fun x : ℝ ↦ 3 * x - 2) ⁻¹' E) := by
    intro x ⟨hx, hx_nd⟩
    rcases lt_trichotomy x (1 / 3) with hx13 | rfl | hx13
    · refine Or.inl (Or.inr ⟨⟨by linarith [hx.1], by linarith⟩, fun hd ↦ hx_nd ?_⟩)
      have hmul : HasDerivAt (fun t : ℝ ↦ (3 : ℝ) * t) 3 x := by
        simpa using (hasDerivAt_id' x).const_mul (3 : ℝ)
      have hsc := (hd.comp x hmul).const_mul (1 / 2 : ℝ)
      have hev : cantorFun =ᶠ[𝓝 x] fun t : ℝ ↦ (1 / 2 : ℝ) * cantorFun (3 * t) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx13] with t ht
        rw [cantorFun_step t, cantorFun_zero_of_nonpos (by linarith [ht.2] : 3 * t - 2 ≤ 0),
          mul_zero, add_zero]
      exact (hsc.congr_of_eventuallyEq hev).congr_deriv (by norm_num)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · rcases lt_trichotomy x (2 / 3) with hx23 | rfl | hx23
      · exfalso; apply hx_nd
        have hev : cantorFun =ᶠ[𝓝 x] fun _ : ℝ ↦ (1 / 2 : ℝ) := by
          filter_upwards [Ioo_mem_nhds hx13 hx23] with t ht
          rw [cantorFun_step t, cantorFun_one_of_one_le (by linarith [ht.1] : 1 ≤ 3 * t),
            cantorFun_zero_of_nonpos (by linarith [ht.2] : 3 * t - 2 ≤ 0),
            mul_one, mul_zero, add_zero]
        exact (hasDerivAt_const x (1 / 2 : ℝ)).congr_of_eventuallyEq hev
      · exact Or.inl (Or.inl (Or.inr rfl))
      · refine Or.inr ⟨⟨by linarith, by linarith [hx.2]⟩, fun hd ↦ hx_nd ?_⟩
        have hsub : HasDerivAt (fun t : ℝ ↦ 3 * t - 2) 3 x := by
          simpa using ((hasDerivAt_id' x).const_mul (3 : ℝ)).sub_const (2 : ℝ)
        have hsc := ((hd.comp x hsub).const_mul (1 / 2 : ℝ)).const_add (1 / 2 : ℝ)
        have hev : cantorFun =ᶠ[𝓝 x] fun t : ℝ ↦ 1 / 2 + (1 / 2 : ℝ) * cantorFun (3 * t - 2) := by
          filter_upwards [Ioo_mem_nhds hx23 hx.2] with t ht
          rw [cantorFun_step t, cantorFun_one_of_one_le (by linarith [ht.1] : 1 ≤ 3 * t), mul_one]
        exact (hsc.congr_of_eventuallyEq hev).congr_deriv (by norm_num)
  have hE_ne_top : volume E ≠ ⊤ :=
    ((measure_mono (fun _ (hx : _ ∈ E) ↦ hx.1)).trans_lt
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
  have hpre1 : volume ((fun x : ℝ ↦ 3 * x) ⁻¹' E) = ENNReal.ofReal (1 / 3 : ℝ) * volume E := by
    rw [Real.volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0)]; norm_num
  have hpre2 : volume ((fun x : ℝ ↦ 3 * x - 2) ⁻¹' E) = ENNReal.ofReal (1 / 3 : ℝ) * volume E := by
    have heq : (fun x : ℝ ↦ 3 * x - 2) ⁻¹' E =
        (fun x : ℝ ↦ 3 * x) ⁻¹' ((fun y : ℝ ↦ y + (-2 : ℝ)) ⁻¹' E) := by
      ext x; simp [sub_eq_add_neg]
    rw [heq, Real.volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0),
      MeasureTheory.measure_preimage_add_right volume (-2 : ℝ) E]
    norm_num
  have hnull2 : volume ({1 / 3, 2 / 3} : Set ℝ) = 0 :=
    (Set.toFinite ({1 / 3, 2 / 3} : Set ℝ)).measure_zero volume
  have hle : volume E ≤ ENNReal.ofReal (2 / 3 : ℝ) * volume E := by
    calc volume E
        ≤ volume (({1 / 3, 2 / 3} : Set ℝ) ∪ ((fun x : ℝ ↦ 3 * x) ⁻¹' E) ∪
            ((fun x : ℝ ↦ 3 * x - 2) ⁻¹' E)) := measure_mono hE_sub
      _ ≤ volume ({1 / 3, 2 / 3} : Set ℝ) + volume ((fun x : ℝ ↦ 3 * x) ⁻¹' E) +
            volume ((fun x : ℝ ↦ 3 * x - 2) ⁻¹' E) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ = ENNReal.ofReal (2 / 3 : ℝ) * volume E := by
          rw [hnull2, zero_add, hpre1, hpre2, ← add_mul,
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  have htoReal : (volume E).toReal ≤ (2 / 3 : ℝ) * (volume E).toReal := by
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_ne_top) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hr
  have hE_zero : volume E = 0 :=
    (ENNReal.toReal_eq_zero_iff (volume E)).1
      (by linarith [ENNReal.toReal_nonneg (a := volume E)]) |>.resolve_right hE_ne_top
  exact ae_iff.2 (measure_mono_null (fun t ht ↦ by push Not at ht; exact ⟨ht.1, ht.2⟩) hE_zero)

/-- Counterexample witnessing that continuity `v ∈ C([0, 1])` alone does not suffice for
Proposition 2.1 (`P21`): the Cantor-Lebesgue singular continuous function `v` satisfies
`ContinuousOn v (Icc 0 1)`, `v 0 = 0`, `v 1 = 1`, and `caputoDerivLeft α 0 v x = 0` everywhere on
`[0, 1]`, so `rlIntegralLeft α 0 (caputoDerivLeft α 0 v) 1 = 0 ≠ 1 = v 1 - v 0`. -/
theorem exists_continuousOn_caputoDerivLeft_zero_ne_sub :
    ∃ v : ℝ → ℝ, ContinuousOn v (Icc 0 1) ∧ v 0 = 0 ∧ v 1 = 1 ∧
      (∀ (α : ℝ) {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → caputoDerivLeft α 0 v x = 0) ∧
      ∀ α : ℝ, rlIntegralLeft α 0 (caputoDerivLeft α 0 v) 1 ≠ v 1 - v 0 := by
  have hcap0 : ∀ (α : ℝ) {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → caputoDerivLeft α 0 cantorFun x = 0 := by
    intro α x hx
    rw [caputoDerivLeft_def, MeasureTheory.caputoDeriv_def,
      MeasureTheory.riemannLiouvilleIntegral_def]
    have hae_x : (fun t ↦ ((x - t) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) •
        deriv cantorFun t) =ᵐ[volume.restrict (Ioo 0 x)] 0 := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [ae_hasDerivAt_cantorFun_zero] with t ht ht_mem
      have hd : HasDerivAt cantorFun 0 t := ht ⟨ht_mem.1, ht_mem.2.trans_le hx.2⟩
      simp [hd.deriv]
    rw [integral_congr_ae hae_x]
    simp
  refine ⟨cantorFun, continuous_cantorFun.continuousOn,
    cantorFun_zero_of_nonpos le_rfl, cantorFun_one_of_one_le le_rfl, hcap0, fun α ↦ ?_⟩
  rw [rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_congr
    (f := caputoDerivLeft α 0 cantorFun) (g := 0) fun t ht ↦ hcap0 α (Ioo_subset_Icc_self ht),
    MeasureTheory.riemannLiouvilleIntegral_zero, cantorFun_zero_of_nonpos le_rfl,
    cantorFun_one_of_one_le le_rfl]
  norm_num

/-- Formal disproof of Proposition 2.1 (`main.tex` line 262) under only `v ∈ C([0, 1])`. -/
theorem not_rlIntegralLeft_caputoDerivLeft_of_continuousOn :
    ¬ (∀ (α : ℝ) (_ : 0 < α) (_ : α < 1) (v : ℝ → ℝ),
      ContinuousOn v (Icc 0 1) → ∀ x ∈ Icc (0 : ℝ) 1,
        rlIntegralLeft α 0 (caputoDerivLeft α 0 v) x = v x - v 0) := by
  intro H
  obtain ⟨v, hv_cont, _, _, _, hne⟩ := exists_continuousOn_caputoDerivLeft_zero_ne_sub
  exact hne (1 / 2) (H (1 / 2) (by norm_num) (by norm_num) v hv_cont 1 ⟨zero_le_one, le_rfl⟩)

end Section2Errata

end Papers.arxiv_2408_01842
