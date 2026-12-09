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

public import PaperLib.Analysis.OrliczSobolev.Duality
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import Mathlib.Analysis.Convex.Uniform
public import TauCeti.Analysis.Convex.Uniform.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Orlicz and Fractional Calculus Preliminaries

This module formalizes the Orlicz-space and fractional-calculus preliminaries from Section 2
(`sec2`) of Kasmi, Azroul, and Shimi (`arXiv:2408.01842v1`), built directly on the canonical
`MeasureTheory` carriers for $N$-functions, Orlicz spaces, Riemann–Liouville fractional integrals
and derivatives, and Caputo fractional derivatives.

## Main declarations
- `Papers.arxiv_2408_01842.IsRightContNFunctionDeriv` and
  `Papers.arxiv_2408_01842.nFunctionOfRightContDeriv`: exact Section 2.1 right-continuous
  increasing generator `g : ℝ → ℝ` (`main.tex` lines 100–107), its primitive $N$-function
  `G(t) = ∫ s in 0..|t|, g s`, `(2.4)`–`(2.6)`, and exact equivalence between the Simonenko index
  condition `(2.7)` and `MeasureTheory.HasScalingBounds G gMin gMax`.
- `Papers.arxiv_2408_01842.oddNFunctionDeriv`: odd generator `g(t) = t * ϕ |t|` for a continuous
  $N$-function density `ϕ : ℝ → ℝ` (`IsNFunctionDensity ϕ`, required in Section 4).
- `Papers.arxiv_2408_01842.nFunction_le_mul_deriv_le_two_mul`: two-sided secant inequality
  `G s ≤ s * g s ≤ G (2 * s)` for `0 ≤ s` (`(2.6)`).
- `Papers.arxiv_2408_01842.nFunction_mul_le_of_le_one`: sub-homogeneity `G (s * r) ≤ r * G s` for
  `0 ≤ r ≤ 1` and `0 ≤ s` (`(2.5)`).
- `Papers.arxiv_2408_01842.nComplement_deriv_le`: conjugate bound `nComplement G (g s) ≤ c * G s`
  (`(2.4)`).
- `Papers.arxiv_2408_01842.midpoint_add_sub_le_of_convex_sqrt`: Clarkson-type midpoint
  inequality when `s ↦ G (Real.sqrt s)` is convex on `[0, ∞)` (`(2.8)`).
- `Papers.arxiv_2408_01842.rlIntegralLeft_caputoDerivLeft_of_ac`,
  `Papers.arxiv_2408_01842.rlIntegralRight_caputoDerivRight_of_ac`,
  `Papers.arxiv_2408_01842.ae_caputoDerivLeft_of_ac`, and
  `Papers.arxiv_2408_01842.ae_caputoDerivRight_of_ac`: Theorem 2.1 (`(2.21)`–`(2.22)`) and
  Proposition 2.1 (`(2.23)`–`(2.24)`) for `v ∈ AC([a, b])` and `α ∈ (0, 1)`, together with
  `ContDiffOn` corollaries `rlIntegralLeft_caputoDerivLeft` and `rlIntegralRight_caputoDerivRight`.
- `Papers.arxiv_2408_01842.not_rpow_lt_self_on_Icc`: counterexample witness for `(3.13)` in
  `README.md#formalization-notes`.

## Source correspondence
- `main.tex` (`sec2`, lines 92–264): Definitions 2.1–2.3,
  Theorem 2.1, Proposition 2.1, and equations `(2.1)`–`(2.24)`.
- `main.tex` (`sec3`, lines 409–412): equation `(3.13)`.

## Formalization notes
- In Proposition 2.1 (`main.tex` line 260, equation `(2.24)`), the left-hand side of the right-sided
  inversion identity is misprinted as $\mathbf{I}_{a+}^\alpha {}^C\mathfrak{D}_{a+}^\alpha v(x)$
  instead of $\mathbf{I}_{b-}^\alpha {}^C\mathfrak{D}_{b-}^\alpha v(x)$; formalized with the
  right-sided operators.
- In `main.tex` line 409, equation `(3.13)` assumes $(x - \tau)^\alpha < x - \tau$ for all
  $x \in [0, T]$ and $\tau \in [0, x]$, which fails for $0 \le x - \tau \le 1$; disproved in
  `not_rpow_lt_self_on_Icc`.
- `main.tex` lines 100–107 specify an increasing right-continuous $g$ (`IsRightContNFunctionDeriv`),
  which suffices for all of Section 2.1 and Section 3 (via `HasScalingBounds`), whereas Section 4
  requires continuous $g$ (`IsNFunctionDensity ϕ`; see `ModularNormAndErrata.lean` and
  `README.md#formalization-notes`). For Lemma 3.1 $\ell^1$ product non-uniform-convexity, see
  `not_uniformConvexSpace_withLp_one_orlicz_prod` in `UniformConvexity.lean`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_01842

section OrliczPreliminaries

/-- Given a density profile `ϕ : ℝ → ℝ` with `MeasureTheory.IsNFunctionDensity ϕ`, the odd
generator `g(t) = t * ϕ |t|` is the derivative of `G = MeasureTheory.nFunctionOfDensity ϕ`. -/
noncomputable def oddNFunctionDeriv (ϕ : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * ϕ |t|

/-- Definitional unfolding of `oddNFunctionDeriv`. -/
lemma oddNFunctionDeriv_def (ϕ : ℝ → ℝ) (t : ℝ) :
    oddNFunctionDeriv ϕ t = t * ϕ |t| := by
  rw [oddNFunctionDeriv]

@[simp, grind =] theorem oddNFunctionDeriv_zero (ϕ : ℝ → ℝ) :
    oddNFunctionDeriv ϕ 0 = 0 := by
  simp [oddNFunctionDeriv_def]

@[simp, grind =] theorem oddNFunctionDeriv_neg (ϕ : ℝ → ℝ) (t : ℝ) :
    oddNFunctionDeriv ϕ (-t) = -oddNFunctionDeriv ϕ t := by
  simp [oddNFunctionDeriv_def, abs_neg]

theorem oddNFunctionDeriv_of_pos (ϕ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    oddNFunctionDeriv ϕ t = t * ϕ t := by
  rw [oddNFunctionDeriv_def, abs_of_pos ht]

theorem oddNFunctionDeriv_nonneg {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddNFunctionDeriv ϕ t := by
  have hpos := (isNFunctionDensity_iff.1 hϕ).2.1
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rw [oddNFunctionDeriv_of_pos ϕ ht_pos]
    exact mul_nonneg ht_pos.le (hpos t ht_pos).le

theorem oddNFunctionDeriv_pos {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ) {t : ℝ} (ht : 0 < t) :
    0 < oddNFunctionDeriv ϕ t := by
  have hpos := (isNFunctionDensity_iff.1 hϕ).2.1
  rw [oddNFunctionDeriv_of_pos ϕ ht]
  exact mul_pos ht (hpos t ht)

/-- Monotonicity of `oddNFunctionDeriv ϕ` on `ℝ` for any $N$-function density `ϕ`. -/
theorem monotone_oddNFunctionDeriv {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ) :
    Monotone (oddNFunctionDeriv ϕ) := by
  obtain ⟨_, hpos, hmon_ioi, _, _⟩ := isNFunctionDensity_iff.1 hϕ
  have hmon_nonneg : MonotoneOn (fun s ↦ s * ϕ s) (Ici 0) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · exact le_rfl
      · simp only [zero_mul]
        exact mul_nonneg hb_pos.le (hpos b hb_pos).le
    · exact hmon_ioi ha_pos (ha_pos.trans_le hab) hab
  intro a b hab
  rcases le_total 0 a with ha0 | ha0
  · rw [oddNFunctionDeriv_def, oddNFunctionDeriv_def, abs_of_nonneg ha0,
      abs_of_nonneg (ha0.trans hab)]
    exact hmon_nonneg ha0 (ha0.trans hab) hab
  · rcases le_total 0 b with hb0 | hb0
    · have ha_le : oddNFunctionDeriv ϕ a ≤ 0 := by
        have := oddNFunctionDeriv_nonneg hϕ (neg_nonneg.mpr ha0)
        rw [oddNFunctionDeriv_neg] at this
        linarith
      exact ha_le.trans (oddNFunctionDeriv_nonneg hϕ hb0)
    · have hneg : -b ≤ -a := neg_le_neg hab
      have h1 := hmon_nonneg (neg_nonneg.mpr hb0) (neg_nonneg.mpr ha0) hneg
      have ha_eq : oddNFunctionDeriv ϕ a = -((-a) * ϕ (-a)) := by
        rw [oddNFunctionDeriv_def, abs_of_nonpos ha0]
        ring
      have hb_eq : oddNFunctionDeriv ϕ b = -((-b) * ϕ (-b)) := by
        rw [oddNFunctionDeriv_def, abs_of_nonpos hb0]
        ring
      linarith

/-- Strict monotonicity of `oddNFunctionDeriv ϕ` on `ℝ` when `s ↦ s * ϕ s` is strictly
increasing on `(0, ∞)`. -/
theorem strictMono_oddNFunctionDeriv_of_strictMonoOn {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ)
    (hstrict : StrictMonoOn (fun s ↦ s * ϕ s) (Ioi 0)) :
    StrictMono (oddNFunctionDeriv ϕ) := by
  intro a b hab
  rcases lt_trichotomy 0 a with ha_pos | rfl | ha_neg
  · rw [oddNFunctionDeriv_of_pos ϕ ha_pos, oddNFunctionDeriv_of_pos ϕ (ha_pos.trans hab)]
    exact hstrict ha_pos (ha_pos.trans hab) hab
  · simpa using oddNFunctionDeriv_pos hϕ hab
  · rcases lt_trichotomy 0 b with hb_pos | rfl | hb_neg
    · have ha_lt : oddNFunctionDeriv ϕ a < 0 := by
        have := oddNFunctionDeriv_pos hϕ (neg_pos.mpr ha_neg)
        rw [oddNFunctionDeriv_neg] at this
        linarith
      exact ha_lt.trans (oddNFunctionDeriv_pos hϕ hb_pos)
    · have := oddNFunctionDeriv_pos hϕ (neg_pos.mpr ha_neg)
      rw [oddNFunctionDeriv_neg] at this
      simpa using neg_lt_zero.mpr this
    · have h1 := hstrict (neg_pos.mpr hb_neg) (neg_pos.mpr ha_neg) (neg_lt_neg hab)
      have ha_eq : oddNFunctionDeriv ϕ a = -((-a) * ϕ (-a)) := by
        rw [oddNFunctionDeriv_def, abs_of_nonpos ha_neg.le]
        ring
      have hb_eq : oddNFunctionDeriv ϕ b = -((-b) * ϕ (-b)) := by
        rw [oddNFunctionDeriv_def, abs_of_nonpos hb_neg.le]
        ring
      linarith

/-- **Equation `(2.5)` of `main.tex`**: for `0 ≤ r ≤ 1` and `0 ≤ s`, `G (s * r) ≤ r * G s`. -/
theorem nFunction_mul_le_of_le_one {G : ℝ → ℝ} (hG : IsNFunction G) {r s : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s) :
    G (s * r) ≤ r * G s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [hG.map_zero]
  · have h := hG.le_div_mul_of_le (mul_nonneg hs hr0) (mul_le_of_le_one_right hs hr1) hs_pos
    rwa [mul_div_cancel_left₀ _ hs_pos.ne'] at h

/-- **Equation `(2.6)` of `main.tex`**: for `G = nFunctionOfDensity ϕ` with derivative
`g = oddNFunctionDeriv ϕ`, `G s ≤ s * g s ≤ G (2 * s)` for all `s ≥ 0`. -/
theorem nFunction_le_mul_deriv_le_two_mul {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ)
    {s : ℝ} (hs : 0 ≤ s) :
    nFunctionOfDensity ϕ s ≤ s * oddNFunctionDeriv ϕ s ∧
      s * oddNFunctionDeriv ϕ s ≤ nFunctionOfDensity ϕ (2 * s) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · have hG : IsNFunction (nFunctionOfDensity ϕ) := hϕ.isNFunction
    have h1 : nFunctionOfDensity ϕ s ≤ s * oddNFunctionDeriv ϕ s := by
      have hderiv : ∀ x ∈ Ioo 0 s, HasDerivAt (nFunctionOfDensity ϕ) (oddNFunctionDeriv ϕ x) x :=
        fun x _ ↦ (hϕ.hasDerivAt_all x).congr_deriv (oddNFunctionDeriv_def ϕ x).symm
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (nFunctionOfDensity ϕ)
        (oddNFunctionDeriv ϕ) hs_pos hG.continuous.continuousOn hderiv
      rw [nFunctionOfDensity_zero, sub_zero, sub_zero, eq_div_iff hs_pos.ne'] at hmv
      have hmon := monotone_oddNFunctionDeriv hϕ hc.2.le
      nlinarith
    have h2 : s * oddNFunctionDeriv ϕ s ≤ nFunctionOfDensity ϕ (2 * s) := by
      have hderiv : ∀ x ∈ Ioo s (2 * s),
          HasDerivAt (nFunctionOfDensity ϕ) (oddNFunctionDeriv ϕ x) x :=
        fun x _ ↦ (hϕ.hasDerivAt_all x).congr_deriv (oddNFunctionDeriv_def ϕ x).symm
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (nFunctionOfDensity ϕ)
        (oddNFunctionDeriv ϕ) (by linarith) hG.continuous.continuousOn hderiv
      have hsub : 2 * s - s = s := by ring
      rw [hsub, eq_div_iff hs_pos.ne'] at hmv
      have hmon := monotone_oddNFunctionDeriv hϕ hc.1.le
      have hnonneg := hG.nonneg s
      nlinarith
    exact ⟨h1, h2⟩

/-- **Equation `(2.4)` of `main.tex`**: under
`HasSimonenkoBounds ϕ (nFunctionOfDensity ϕ) gMin gMax`, the conjugate $N$-function satisfies
`nComplement G (g s) ≤ (gMax - 1) * G s` for all `s ≥ 0`. -/
theorem nComplement_deriv_le {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ (nFunctionOfDensity ϕ) gMin gMax) {s : ℝ} (hs : 0 ≤ s) :
    nComplement (nFunctionOfDensity ϕ) (oddNFunctionDeriv ϕ s) ≤
      (gMax - 1) * nFunctionOfDensity ϕ s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [hϕ.isNFunction.nComplement.map_zero]
  · rw [oddNFunctionDeriv_of_pos ϕ hs_pos, mul_comm s (ϕ s)]
    exact hϕ.nComplement_mul_density_le hsim hs_pos

/-- **Clarkson-type midpoint inequality for $N$-functions** (`Musielak 1983, Theorem 11.6`, cited
in `main.tex` line 326): if `s ↦ G (Real.sqrt s)` is convex on `[0, ∞)`, then
`G ((a + b) / 2) + G ((a - b) / 2) ≤ (G a + G b) / 2` for all `a, b : ℝ`. -/
theorem midpoint_add_sub_le_of_convex_sqrt {G : ℝ → ℝ} (hG : IsNFunction G)
    (hconv : ConvexOn ℝ (Ici 0) (fun s : ℝ ↦ G (Real.sqrt s))) (a b : ℝ) :
    G ((a + b) / 2) + G ((a - b) / 2) ≤ (G a + G b) / 2 := by
  set H : ℝ → ℝ := fun s ↦ G (Real.sqrt s)
  have hH0 : H 0 = 0 := by simp [H, hG.map_zero]
  have hsuper : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → H u + H v ≤ H (u + v) := by
    intro u v hu hv
    rcases eq_or_lt_of_le (add_nonneg hu hv) with huv0 | huv_pos
    · have hu0 : u = 0 := by linarith
      have hv0 : v = 0 := by linarith
      simp [hu0, hv0, hH0]
    · have h1 := hconv.2 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
        (show u + v ∈ Ici 0 from huv_pos.le)
        (sub_nonneg.2 ((div_le_one huv_pos).2 (le_add_of_nonneg_right hv)))
        (div_nonneg hu huv_pos.le) (sub_add_cancel 1 (u / (u + v)))
      have h2 := hconv.2 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
        (show u + v ∈ Ici 0 from huv_pos.le)
        (sub_nonneg.2 ((div_le_one huv_pos).2 (le_add_of_nonneg_left hu)))
        (div_nonneg hv huv_pos.le) (sub_add_cancel 1 (v / (u + v)))
      simp only [smul_eq_mul, hH0, mul_zero, zero_add,
        div_mul_cancel₀ _ huv_pos.ne'] at h1 h2
      have hsum : u / (u + v) * H (u + v) + v / (u + v) * H (u + v) = H (u + v) := by
        rw [← add_mul, ← add_div, div_self huv_pos.ne', one_mul]
      linarith
  have hu : 0 ≤ ((a + b) / 2) ^ 2 := sq_nonneg _
  have hv : 0 ≤ ((a - b) / 2) ^ 2 := sq_nonneg _
  have hsq : ((a + b) / 2) ^ 2 + ((a - b) / 2) ^ 2 = (a ^ 2 + b ^ 2) / 2 := by ring
  have hmid : H ((a ^ 2 + b ^ 2) / 2) ≤ (H (a ^ 2) + H (b ^ 2)) / 2 := by
    have hc := hconv.2 (show a ^ 2 ∈ Ici 0 from sq_nonneg a)
      (show b ^ 2 ∈ Ici 0 from sq_nonneg b)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    rw [show 1 / 2 * a ^ 2 + 1 / 2 * b ^ 2 = (a ^ 2 + b ^ 2) / 2 by ring] at hc
    linarith
  have hHa : H (a ^ 2) = G a := by
    simp only [H, Real.sqrt_sq_eq_abs, hG.abs]
  have hHb : H (b ^ 2) = G b := by
    simp only [H, Real.sqrt_sq_eq_abs, hG.abs]
  have hHu : H (((a + b) / 2) ^ 2) = G ((a + b) / 2) := by
    simp only [H, Real.sqrt_sq_eq_abs, hG.abs]
  have hHv : H (((a - b) / 2) ^ 2) = G ((a - b) / 2) := by
    simp only [H, Real.sqrt_sq_eq_abs, hG.abs]
  have hmain := hsuper _ _ hu hv
  rw [hsq] at hmain
  linarith

/-- An increasing, right-continuous $N$-function generator `g : ℝ → ℝ` on `[0, ∞)` matching
`main.tex` Section 2.1 (lines 100–107): `g 0 = 0`, `g s > 0` for `s > 0`, `g` is monotone on
`[0, ∞)`, right-continuous on `[0, ∞)`, and `g s → +∞` as `s → +∞`. -/
def IsRightContNFunctionDeriv (g : ℝ → ℝ) : Prop :=
  g 0 = 0 ∧ (∀ s > 0, 0 < g s) ∧ MonotoneOn g (Ici 0) ∧
    (∀ s ≥ 0, ContinuousWithinAt g (Ici s) s) ∧ Tendsto g atTop atTop

theorem isRightContNFunctionDeriv_iff {g : ℝ → ℝ} :
    IsRightContNFunctionDeriv g ↔
      g 0 = 0 ∧ (∀ s > 0, 0 < g s) ∧ MonotoneOn g (Ici 0) ∧
        (∀ s ≥ 0, ContinuousWithinAt g (Ici s) s) ∧ Tendsto g atTop atTop :=
  Iff.rfl

/-- Primitive $N$-function `G(t) = ∫ s in 0..|t|, g s` generated by a Section 2.1 right-continuous
increasing density `g` (`main.tex` line 100). -/
noncomputable def nFunctionOfRightContDeriv (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..|t|, g s

lemma nFunctionOfRightContDeriv_def (g : ℝ → ℝ) (t : ℝ) :
    nFunctionOfRightContDeriv g t = ∫ s in (0 : ℝ)..|t|, g s := by
  rw [nFunctionOfRightContDeriv]

@[simp] theorem nFunctionOfRightContDeriv_zero (g : ℝ → ℝ) :
    nFunctionOfRightContDeriv g 0 = 0 := by
  simp [nFunctionOfRightContDeriv_def]

@[simp] theorem nFunctionOfRightContDeriv_neg (g : ℝ → ℝ) (t : ℝ) :
    nFunctionOfRightContDeriv g (-t) = nFunctionOfRightContDeriv g t := by
  simp [nFunctionOfRightContDeriv_def]

@[simp] theorem nFunctionOfRightContDeriv_abs (g : ℝ → ℝ) (t : ℝ) :
    nFunctionOfRightContDeriv g |t| = nFunctionOfRightContDeriv g t := by
  simp [nFunctionOfRightContDeriv_def]

theorem nFunctionOfRightContDeriv_of_nonneg (g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    nFunctionOfRightContDeriv g t = ∫ s in (0 : ℝ)..t, g s := by
  rw [nFunctionOfRightContDeriv_def, abs_of_nonneg ht]

theorem IsRightContNFunctionDeriv.nonneg {g : ℝ → ℝ} (hg : IsRightContNFunctionDeriv g)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ g s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · exact hg.1.ge
  · exact (hg.2.1 s hpos).le

theorem IsRightContNFunctionDeriv.intervalIntegrable {g : ℝ → ℝ}
    (hg : IsRightContNFunctionDeriv g) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable g volume a b :=
  (hg.2.2.1.mono (show uIcc a b ⊆ Ici 0 from
    fun _ hx ↦ (le_min ha hb).trans hx.1)).intervalIntegrable

theorem IsRightContNFunctionDeriv.sub_bounds {g : ℝ → ℝ} (hg : IsRightContNFunctionDeriv g)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    g a * (b - a) ≤ nFunctionOfRightContDeriv g b - nFunctionOfRightContDeriv g a ∧
      nFunctionOfRightContDeriv g b - nFunctionOfRightContDeriv g a ≤ g b * (b - a) := by
  have hb : 0 ≤ b := ha.trans hab
  have hsub : nFunctionOfRightContDeriv g b - nFunctionOfRightContDeriv g a =
      ∫ s in a..b, g s := by
    rw [nFunctionOfRightContDeriv_of_nonneg g hb, nFunctionOfRightContDeriv_of_nonneg g ha,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable le_rfl ha) (hg.intervalIntegrable ha hb)]
    ring
  rw [hsub]
  have h1 : ∫ _ in a..b, g a ≤ ∫ s in a..b, g s :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (hg.intervalIntegrable ha hb) fun s hs ↦ hg.2.2.1 ha (ha.trans hs.1) hs.1
  have h2 : ∫ s in a..b, g s ≤ ∫ _ in a..b, g b :=
    intervalIntegral.integral_mono_on hab (hg.intervalIntegrable ha hb)
      intervalIntegrable_const fun s hs ↦ hg.2.2.1 (ha.trans hs.1) hb hs.2
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  exact ⟨by linarith, by linarith⟩

private lemma rightContOdd_subgradient {g : ℝ → ℝ} (hg : IsRightContNFunctionDeriv g) (x y : ℝ) :
    (if 0 ≤ y then g y else -g (-y)) * (x - y) ≤
      nFunctionOfRightContDeriv g x - nFunctionOfRightContDeriv g y := by
  have hnonneg_case : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      g v * (u - v) ≤ nFunctionOfRightContDeriv g u - nFunctionOfRightContDeriv g v := by
    intro u v hu hv
    rcases le_total v u with hvu | huv
    · exact (hg.sub_bounds hv hvu).1
    · have h := (hg.sub_bounds hu huv).2
      linarith
  rcases le_total 0 y with hy | hy
  · simp only [hy, ↓reduceIte]
    have h1 := hnonneg_case |x| y (abs_nonneg x) hy
    rw [nFunctionOfRightContDeriv_abs] at h1
    have h2 : g y * (x - y) ≤ g y * (|x| - y) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right (le_abs_self x) y) (hg.nonneg hy)
    exact h2.trans h1
  · rcases eq_or_lt_of_le hy with rfl | hy_neg
    · simp only [le_rfl, ↓reduceIte, hg.1, zero_mul, nFunctionOfRightContDeriv_zero, sub_zero]
      have h := (hg.sub_bounds le_rfl (abs_nonneg x)).1
      simp only [nFunctionOfRightContDeriv_abs, nFunctionOfRightContDeriv_zero, sub_zero, hg.1,
        zero_mul] at h
      exact h
    · simp only [not_le.2 hy_neg, ↓reduceIte]
      have h1 := hnonneg_case |x| (-y) (abs_nonneg x) (neg_nonneg.2 hy)
      rw [nFunctionOfRightContDeriv_abs, nFunctionOfRightContDeriv_neg] at h1
      have h2 : -g (-y) * (x - y) ≤ g (-y) * (|x| - -y) := by
        have hle : -x ≤ |x| := neg_le_abs x
        have hg_nn : 0 ≤ g (-y) := hg.nonneg (neg_nonneg.2 hy)
        nlinarith
      exact h2.trans h1

/-- Every right-continuous increasing generator `g` satisfying `main.tex` Section 2.1 generates an
$N$-function `nFunctionOfRightContDeriv g`. -/
theorem IsRightContNFunctionDeriv.isNFunction {g : ℝ → ℝ} (hg : IsRightContNFunctionDeriv g) :
    IsNFunction (nFunctionOfRightContDeriv g) := by
  refine isNFunction_iff.2 ⟨fun t ↦ nFunctionOfRightContDeriv_neg g t, ?_, ?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    set z : ℝ := a * x + b * y
    set s : ℝ := if 0 ≤ z then g z else -g (-z)
    have hzx : s * (x - z) ≤ nFunctionOfRightContDeriv g x - nFunctionOfRightContDeriv g z :=
      rightContOdd_subgradient hg x z
    have hzy : s * (y - z) ≤ nFunctionOfRightContDeriv g y - nFunctionOfRightContDeriv g z :=
      rightContOdd_subgradient hg y z
    have hlin : a * (s * (x - z)) + b * (s * (y - z)) = 0 := by
      have : a * (x - z) + b * (y - z) = 0 := by
        dsimp [z]; rw [show a * (x - (a * x + b * y)) + b * (y - (a * x + b * y)) =
          (1 - (a + b)) * (a * x + b * y) by ring, hab, sub_self, zero_mul]
      calc a * (s * (x - z)) + b * (s * (y - z)) = s * (a * (x - z) + b * (y - z)) := by ring
        _ = 0 := by rw [this, mul_zero]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hzx ha) (mul_le_mul_of_nonneg_left hzy hb)
    have hz_sum : a * nFunctionOfRightContDeriv g z + b * nFunctionOfRightContDeriv g z =
        nFunctionOfRightContDeriv g (a * x + b * y) := by
      rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul]
    linarith
  · intro t
    constructor
    · intro ht
      by_contra hne
      have habs : 0 < |t| := abs_pos.2 hne
      have hhalf : 0 < |t| / 2 := half_pos habs
      have h1 := (hg.sub_bounds le_rfl hhalf.le).1
      rw [nFunctionOfRightContDeriv_zero, sub_zero, hg.1, zero_mul] at h1
      have h2 := (hg.sub_bounds hhalf.le (by linarith : |t| / 2 ≤ |t|)).1
      rw [nFunctionOfRightContDeriv_abs, ht] at h2
      have hpos : 0 < g (|t| / 2) * (|t| - |t| / 2) :=
        mul_pos (hg.2.1 _ hhalf) (by linarith)
      linarith
    · rintro rfl; exact nFunctionOfRightContDeriv_zero g
  · have hg0 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 := (hg.2.2.2.1 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      rwa [hg.1] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg0 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have h := (hg.sub_bounds le_rfl ht.le).1
      simp only [nFunctionOfRightContDeriv_zero, sub_zero, hg.1, zero_mul] at h
      exact div_nonneg h ht.le
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have h := (hg.sub_bounds le_rfl ht.le).2
      simp only [nFunctionOfRightContDeriv_zero, sub_zero] at h
      exact (div_le_iff₀ ht).2 h
  · have hhalf : Tendsto (fun t : ℝ ↦ g (t / 2) / 2) atTop atTop :=
      (hg.2.2.2.2.comp (tendsto_id.atTop_div_const two_pos)).atTop_div_const two_pos
    refine tendsto_atTop_mono' atTop ?_ hhalf
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h1 := (hg.sub_bounds le_rfl (half_pos ht).le).1
    simp only [nFunctionOfRightContDeriv_zero, sub_zero, hg.1, zero_mul] at h1
    have h2 := (hg.sub_bounds (half_pos ht).le (by linarith : t / 2 ≤ t)).1
    have hge : g (t / 2) * (t / 2) ≤ nFunctionOfRightContDeriv g t := by linarith
    rw [le_div_iff₀ ht]
    linarith

/-- Right-derivative identity for `nFunctionOfRightContDeriv g` on `[0, ∞)`. -/
theorem IsRightContNFunctionDeriv.hasDerivWithinAt_Ioi {g : ℝ → ℝ}
    (hg : IsRightContNFunctionDeriv g) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (nFunctionOfRightContDeriv g) (g s) (Ioi s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope,
    sdiff_singleton_eq_self (show s ∉ Ioi s from lt_irrefl s)]
  have hgs : Tendsto g (𝓝[>] s) (𝓝 (g s)) :=
    (hg.2.2.2.1 s hs).tendsto.mono_left (nhdsWithin_mono s Ioi_subset_Ici_self)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgs ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
    rw [slope_def_field]
    exact (le_div_iff₀ (sub_pos.2 ht)).2 (hg.sub_bounds hs ht.le).1
  · filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
    rw [slope_def_field]
    exact (div_le_iff₀ (sub_pos.2 ht)).2 (hg.sub_bounds hs ht.le).2

/-- **Equation `(2.6)` of `main.tex`** for any Section 2.1 right-continuous increasing generator
`g`: `G s ≤ s * g s ≤ G (2 * s)` for all `s ≥ 0`. -/
theorem IsRightContNFunctionDeriv.nFunction_le_mul_deriv_le_two_mul {g : ℝ → ℝ}
    (hg : IsRightContNFunctionDeriv g) {s : ℝ} (hs : 0 ≤ s) :
    nFunctionOfRightContDeriv g s ≤ s * g s ∧
      s * g s ≤ nFunctionOfRightContDeriv g (2 * s) := by
  have h1 := (hg.sub_bounds le_rfl hs).2
  simp only [nFunctionOfRightContDeriv_zero, sub_zero] at h1
  have h2 := (hg.sub_bounds hs (by linarith : s ≤ 2 * s)).1
  have hnn : 0 ≤ nFunctionOfRightContDeriv g s := hg.isNFunction.nonneg s
  exact ⟨by linarith, by linarith⟩

/-- Exact Legendre–Fenchel complement at `g s` for any Section 2.1 right-continuous increasing
generator `g`: `nComplement G (g s) = s * g s - G s` for all `s ≥ 0`. -/
theorem IsRightContNFunctionDeriv.nComplement_deriv_eq {g : ℝ → ℝ}
    (hg : IsRightContNFunctionDeriv g) {s : ℝ} (hs : 0 ≤ s) :
    nComplement (nFunctionOfRightContDeriv g) (g s) =
      s * g s - nFunctionOfRightContDeriv g s := by
  have hG := hg.isNFunction
  have hgs_nn : 0 ≤ g s := hg.nonneg hs
  apply le_antisymm
  · rw [nComplement_def]
    refine csSup_le ⟨0 * |g s| - nFunctionOfRightContDeriv g 0, ⟨0, le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [abs_of_nonneg hgs_nn]
    have hsub := rightContOdd_subgradient hg t s
    simp only [hs, ↓reduceIte] at hsub
    linarith
  · have h := hG.sub_le_nComplement hs (g s)
    rwa [abs_of_nonneg hgs_nn] at h

/-- **Equation `(2.4)` of `main.tex`** directly from the global $\Delta_2$-condition for any
Section 2.1 right-continuous increasing generator `g`. -/
theorem IsRightContNFunctionDeriv.nComplement_deriv_le_of_delta2 {g : ℝ → ℝ}
    (hg : IsRightContNFunctionDeriv g) {k : ℝ}
    (hΔ2 : ∀ s : ℝ, 0 ≤ s →
      nFunctionOfRightContDeriv g (2 * s) ≤ k * nFunctionOfRightContDeriv g s)
    {s : ℝ} (hs : 0 ≤ s) :
    nComplement (nFunctionOfRightContDeriv g) (g s) ≤
      (k - 1) * nFunctionOfRightContDeriv g s := by
  rw [hg.nComplement_deriv_eq hs]
  have h2 := (hg.nFunction_le_mul_deriv_le_two_mul hs).2
  have h3 := hΔ2 s hs
  linarith

/-- **Equation `(2.4)` of `main.tex`** (existential form directly from `SatisfiesDelta2`). -/
theorem IsRightContNFunctionDeriv.exists_nComplement_deriv_le_of_delta2 {g : ℝ → ℝ}
    (hg : IsRightContNFunctionDeriv g)
    (hΔ2 : SatisfiesDelta2 (toYoungFunction (nFunctionOfRightContDeriv g))) :
    ∃ c > 0, ∀ s ≥ 0,
      nComplement (nFunctionOfRightContDeriv g) (g s) ≤ c * nFunctionOfRightContDeriv g s := by
  obtain ⟨K, hK, hK_bound⟩ := (satisfiesDelta2_toYoungFunction_iff hg.isNFunction).1 hΔ2
  refine ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s hs ↦ ?_⟩
  have h1 := hg.nComplement_deriv_le_of_delta2 (fun t _ ↦ hK_bound t) hs
  have hnn := hg.isNFunction.nonneg s
  have hK_le : K - 1 ≤ max K 1 := by linarith [le_max_left K (1 : ℝ)]
  exact h1.trans (mul_le_mul_of_nonneg_right hK_le hnn)

/-- **Equation `(2.4)` of `main.tex`** under upper Simonenko bound `s * g s ≤ gMax * G s` for any
Section 2.1 right-continuous increasing generator `g`. -/
theorem IsRightContNFunctionDeriv.nComplement_deriv_le_of_simonenko {g : ℝ → ℝ}
    (hg : IsRightContNFunctionDeriv g) {gMax : ℝ}
    (hupper : ∀ s > 0, s * g s ≤ gMax * nFunctionOfRightContDeriv g s)
    {s : ℝ} (hs : 0 ≤ s) :
    nComplement (nFunctionOfRightContDeriv g) (g s) ≤
      (gMax - 1) * nFunctionOfRightContDeriv g s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp [hg.1, hg.isNFunction.nComplement.map_zero]
  · rw [hg.nComplement_deriv_eq hs]; linarith [hupper s hpos]

private lemma rightCont_mul_rpow_sub_eq_integral {g : ℝ → ℝ} (hg : IsRightContNFunctionDeriv g)
    (p : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    nFunctionOfRightContDeriv g b * b ^ (-p) - nFunctionOfRightContDeriv g a * a ^ (-p) =
      ∫ x in a..b, x ^ (-p - 1) * (x * g x - p * nFunctionOfRightContDeriv g x) := by
  have hG := hg.isNFunction
  have hpos_on : ∀ x ∈ Icc a b, 0 < x := fun x hx ↦ ha.trans_le hx.1
  have hcont : ContinuousOn (fun x ↦ nFunctionOfRightContDeriv g x * x ^ (-p)) (Icc a b) :=
    hG.continuous.continuousOn.mul
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (hpos_on x hx).ne')
  have hderiv : ∀ x ∈ Ioo a b,
      HasDerivWithinAt (fun y ↦ nFunctionOfRightContDeriv g y * y ^ (-p))
        (x ^ (-p - 1) * (x * g x - p * nFunctionOfRightContDeriv g x)) (Ioi x) x := by
    intro x hx
    have hx_pos : 0 < x := ha.trans hx.1
    have h1 := hg.hasDerivWithinAt_Ioi hx_pos.le
    have h2 : HasDerivWithinAt (fun y : ℝ ↦ y ^ (-p)) ((-p) * x ^ (-p - 1)) (Ioi x) x :=
      (Real.hasDerivAt_rpow_const (p := -p) (Or.inl hx_pos.ne')).hasDerivWithinAt
    refine (h1.mul h2).congr_deriv ?_
    have hx_pow : x ^ (-p) = x ^ (-p - 1) * x := by
      rw [← Real.rpow_add_one hx_pos.ne']; ring_nf
    rw [hx_pow]; ring
  have hint : IntervalIntegrable
      (fun x ↦ x ^ (-p - 1) * (x * g x - p * nFunctionOfRightContDeriv g x)) volume a b := by
    have h1 : IntervalIntegrable (fun x ↦ x ^ (-p) * g x) volume a b :=
      (hg.intervalIntegrable ha.le (ha.le.trans hab)).continuousOn_mul
        (continuousOn_id.rpow_const fun x hx ↦
          Or.inl (ha.trans_le (uIcc_of_le hab ▸ hx).1).ne')
    have h2 : IntervalIntegrable
        (fun x ↦ p * (x ^ (-p - 1) * nFunctionOfRightContDeriv g x)) volume a b :=
      ((continuousOn_id.rpow_const fun x hx ↦ Or.inl (hpos_on x hx).ne').mul
        hG.continuous.continuousOn).const_mul p |>.intervalIntegrable_of_Icc hab
    refine (h1.sub h2).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [uIoc_of_le hab] at hx
    have hx_pos : 0 < x := ha.trans hx.1
    have hx_pow : x ^ (-p) = x ^ (-p - 1) * x := by
      rw [← Real.rpow_add_one hx_pos.ne']; ring_nf
    rw [hx_pow]; ring
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hcont hderiv hint).symm

/-- **Fukagai–Narukawa scaling bounds for right-continuous Section 2.1 generators**: any
increasing right-continuous generator `g` (`IsRightContNFunctionDeriv g`) satisfying `(2.7)`
(`gMin * G s ≤ s * g s ≤ gMax * G s` for `s > 0`, `0 < gMin ≤ gMax`) satisfies
`MeasureTheory.HasScalingBounds (nFunctionOfRightContDeriv g) gMin gMax`. -/
theorem IsRightContNFunctionDeriv.hasScalingBounds {g : ℝ → ℝ}
    (hg : IsRightContNFunctionDeriv g) {gMin gMax : ℝ} (hgMin : 0 < gMin) (hge : gMin ≤ gMax)
    (hsim : ∀ s > 0, gMin * nFunctionOfRightContDeriv g s ≤ s * g s ∧
      s * g s ≤ gMax * nFunctionOfRightContDeriv g s) :
    HasScalingBounds (nFunctionOfRightContDeriv g) gMin gMax := by
  have hmono_min : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      nFunctionOfRightContDeriv g a * a ^ (-gMin) ≤
        nFunctionOfRightContDeriv g b * b ^ (-gMin) := by
    intro a b ha hab
    have heq := rightCont_mul_rpow_sub_eq_integral hg gMin ha hab
    have hnn : 0 ≤ ∫ x in a..b,
        x ^ (-gMin - 1) * (x * g x - gMin * nFunctionOfRightContDeriv g x) :=
      intervalIntegral.integral_nonneg hab fun x hx ↦
        mul_nonneg (Real.rpow_nonneg (ha.le.trans hx.1) _)
          (sub_nonneg.2 (hsim x (ha.trans_le hx.1)).1)
    linarith
  have hanti_max : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      nFunctionOfRightContDeriv g b * b ^ (-gMax) ≤
        nFunctionOfRightContDeriv g a * a ^ (-gMax) := by
    intro a b ha hab
    have heq := rightCont_mul_rpow_sub_eq_integral hg gMax ha hab
    have hnn : 0 ≤ ∫ x in a..b,
        -(x ^ (-gMax - 1) * (x * g x - gMax * nFunctionOfRightContDeriv g x)) :=
      intervalIntegral.integral_nonneg hab fun x hx ↦ by
        have hnonpos : x ^ (-gMax - 1) * (x * g x - gMax * nFunctionOfRightContDeriv g x) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (ha.le.trans hx.1) _)
            (sub_nonpos.2 (hsim x (ha.trans_le hx.1)).2)
        linarith
    rw [intervalIntegral.integral_neg] at hnn
    linarith
  have hcancel : ∀ {ρ t p A B : ℝ}, 0 < ρ → 0 < t →
      (A * ρ ^ (-p) ≤ B * (ρ * t) ^ (-p) → t ^ p * A ≤ B) ∧
      (B * (ρ * t) ^ (-p) ≤ A * ρ ^ (-p) → B ≤ t ^ p * A) := by
    intro ρ t p A B hρ ht
    have hpow : (ρ * t) ^ (-p) = ρ ^ (-p) * t ^ (-p) := Real.mul_rpow hρ.le ht.le
    have hρp : 0 < ρ ^ (-p) := Real.rpow_pos_of_pos hρ _
    have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht _
    have hinv : t ^ p * t ^ (-p) = 1 := by
      rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
    constructor
    · intro h
      rw [hpow] at h
      have h1 : A ≤ B * t ^ (-p) := by
        have := mul_le_mul_of_nonneg_right h (inv_pos.2 hρp).le
        field_simp [hρp.ne'] at this; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 htp.le
      calc t ^ p * A ≤ t ^ p * (B * t ^ (-p)) := h2
        _ = B * (t ^ p * t ^ (-p)) := by ring
        _ = B := by rw [hinv, mul_one]
    · intro h
      rw [hpow] at h
      have h1 : B * t ^ (-p) ≤ A := by
        have := mul_le_mul_of_nonneg_right h (inv_pos.2 hρp).le
        field_simp [hρp.ne'] at this; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 htp.le
      calc B = B * (t ^ p * t ^ (-p)) := by rw [hinv, mul_one]
        _ = t ^ p * (B * t ^ (-p)) := by ring
        _ ≤ t ^ p * A := h2
  rw [hasScalingBounds_iff]
  intro ρ hρ t ht
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · simp [nFunctionOfRightContDeriv_zero]
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [simonenkoLower_zero hgMin (hgMin.trans_le hge),
        simonenkoUpper_zero hgMin (hgMin.trans_le hge)]
    · rcases le_total t 1 with ht1 | ht1
      · rw [simonenkoLower_of_le_one hgMin hge ht ht1,
          simonenkoUpper_of_le_one hgMin hge ht ht1]
        have hle : ρ * t ≤ ρ := mul_le_of_le_one_right hρ_pos.le ht1
        have hρt : 0 < ρ * t := mul_pos hρ_pos ht_pos
        exact ⟨(hcancel hρ_pos ht_pos).1 (hanti_max hρt hle),
          (hcancel hρ_pos ht_pos).2 (hmono_min hρt hle)⟩
      · rw [simonenkoLower_of_one_le hge ht1, simonenkoUpper_of_one_le hge ht1]
        have hle : ρ ≤ ρ * t := le_mul_of_one_le_right hρ_pos.le ht1
        exact ⟨(hcancel hρ_pos ht_pos).1 (hmono_min hρ_pos hle),
          (hcancel hρ_pos ht_pos).2 (hanti_max hρ_pos hle)⟩

/-- Exact equivalence between `MeasureTheory.HasScalingBounds` and the Section 2.1 Simonenko
index condition `(2.7)` for any right-continuous increasing generator `g`. -/
theorem IsRightContNFunctionDeriv.hasScalingBounds_iff_simonenko {g : ℝ → ℝ}
    (hg : IsRightContNFunctionDeriv g) {gMin gMax : ℝ} (hgMin : 0 < gMin) (hge : gMin ≤ gMax) :
    HasScalingBounds (nFunctionOfRightContDeriv g) gMin gMax ↔
      (∀ s > 0, gMin * nFunctionOfRightContDeriv g s ≤ s * g s ∧
        s * g s ≤ gMax * nFunctionOfRightContDeriv g s) := by
  refine ⟨fun hsc s hs ↦ ?_, hg.hasScalingBounds hgMin hge⟩
  have hsc' := hasScalingBounds_iff.1 hsc
  have hderiv : HasDerivWithinAt (fun t ↦ nFunctionOfRightContDeriv g (s * t)) (s * g s)
      (Ioi 1) 1 := by
    have h1 : HasDerivWithinAt (nFunctionOfRightContDeriv g) (g s) (Ioi (s * 1)) (s * 1) := by
      simpa [mul_one] using hg.hasDerivWithinAt_Ioi hs.le
    have hmul : HasDerivWithinAt (fun t : ℝ ↦ s * t) s (Ioi 1) 1 :=
      ((hasDerivAt_id (1 : ℝ)).const_mul s).hasDerivWithinAt.congr_deriv (mul_one s)
    have hmaps : MapsTo (fun t : ℝ ↦ s * t) (Ioi 1) (Ioi (s * 1)) := fun t ht ↦
      mul_lt_mul_of_pos_left ht hs
    exact (h1.comp (1 : ℝ) hmul hmaps).congr_deriv (mul_comm _ _)
  have hslope : Tendsto (slope (fun t ↦ nFunctionOfRightContDeriv g (s * t)) 1) (𝓝[>] 1)
      (𝓝 (s * g s)) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.1 hderiv
    rwa [sdiff_singleton_eq_self (show (1 : ℝ) ∉ Ioi 1 from lt_irrefl 1)] at h
  have hrpow_slope : ∀ p : ℝ,
      Tendsto (fun t : ℝ ↦ slope (fun τ : ℝ ↦ τ ^ p) 1 t * nFunctionOfRightContDeriv g s)
        (𝓝[>] 1) (𝓝 (p * nFunctionOfRightContDeriv g s)) := by
    intro p
    have hd : HasDerivWithinAt (fun t : ℝ ↦ t ^ p) p (Ioi 1) 1 := by
      simpa using (Real.hasDerivAt_rpow_const (p := p) (x := (1 : ℝ)) (Or.inl one_ne_zero))
        |>.hasDerivWithinAt
    have hsp : Tendsto (slope (fun τ : ℝ ↦ τ ^ p) 1) (𝓝[>] 1) (𝓝 p) := by
      have h := hasDerivWithinAt_iff_tendsto_slope.1 hd
      rwa [sdiff_singleton_eq_self (show (1 : ℝ) ∉ Ioi 1 from lt_irrefl 1)] at h
    exact hsp.mul_const _
  constructor
  · refine le_of_tendsto_of_tendsto (hrpow_slope gMin) hslope ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
    have hbd := (hsc' s hs.le t (zero_lt_one.trans ht).le).1
    rw [simonenkoLower_of_one_le hge ht.le] at hbd
    simp only [slope_def_field, Real.one_rpow, mul_one, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (sub_pos.2 ht).le
  · refine le_of_tendsto_of_tendsto hslope (hrpow_slope gMax) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
    have hbd := (hsc' s hs.le t (zero_lt_one.trans ht).le).2
    rw [simonenkoUpper_of_one_le hge ht.le] at hbd
    simp only [slope_def_field, Real.one_rpow, mul_one, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (sub_pos.2 ht).le

/-- Every continuous $N$-function density `IsNFunctionDensity ϕ` induces a Section 2.1
right-continuous increasing generator `oddNFunctionDeriv ϕ` with identical primitive
`nFunctionOfRightContDeriv (oddNFunctionDeriv ϕ) = nFunctionOfDensity ϕ`. -/
theorem IsRightContNFunctionDeriv.of_isNFunctionDensity {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ) :
    IsRightContNFunctionDeriv (oddNFunctionDeriv ϕ) ∧
      nFunctionOfRightContDeriv (oddNFunctionDeriv ϕ) = nFunctionOfDensity ϕ := by
  obtain ⟨hcont, hpos, _, htend0, htendTop⟩ := isNFunctionDensity_iff.1 hϕ
  have hcont_ici : ContinuousOn (oddNFunctionDeriv ϕ) (Ici 0) := by
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hsp
    · have hioi : ContinuousWithinAt (oddNFunctionDeriv ϕ) (Ioi 0) 0 := by
        rw [ContinuousWithinAt, oddNFunctionDeriv_zero]
        have hev : (fun t ↦ oddNFunctionDeriv ϕ t) =ᶠ[𝓝[>] (0 : ℝ)] fun t ↦ t * ϕ t := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          exact oddNFunctionDeriv_of_pos ϕ ht
        exact htend0.congr' hev.symm
      rw [show (Ici (0 : ℝ)) = insert 0 (Ioi 0) by ext x; simp [le_iff_eq_or_lt, eq_comm],
        continuousWithinAt_insert_self]
      exact hioi
    · have hc_at : ContinuousAt (fun t ↦ t * ϕ t) s :=
        (continuous_id.continuousAt.mul (hcont.continuousAt (Ioi_mem_nhds hsp)))
      have hev : oddNFunctionDeriv ϕ =ᶠ[𝓝 s] fun t ↦ t * ϕ t := by
        filter_upwards [Ioi_mem_nhds hsp] with t ht
        exact oddNFunctionDeriv_of_pos ϕ ht
      exact (hc_at.congr hev.symm).continuousWithinAt
  have htendTop' : Tendsto (oddNFunctionDeriv ϕ) atTop atTop := by
    refine htendTop.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (oddNFunctionDeriv_of_pos ϕ ht).symm
  refine ⟨⟨oddNFunctionDeriv_zero ϕ, fun s hs ↦ oddNFunctionDeriv_pos hϕ hs,
    (monotone_oddNFunctionDeriv hϕ).monotoneOn _,
    fun s hs ↦ (hcont_ici s hs).mono (Ici_subset_Ici.2 hs), htendTop'⟩, ?_⟩
  ext t
  rw [nFunctionOfRightContDeriv_def, nFunctionOfDensity_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with s hs
  have hs_nn : 0 ≤ s := by
    have := uIoc_of_le (abs_nonneg t) ▸ hs; exact this.1.le
  rw [oddNFunctionDeriv_def, abs_of_nonneg hs_nn]

end OrliczPreliminaries

section FractionalPreliminaries

/-- Left-sided Riemann–Liouville fractional integral of order `α` on `[a, b]`
(`main.tex` Definition 2.1, eq. `(2.13)`). -/
noncomputable def rlIntegralLeft (α a : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  MeasureTheory.riemannLiouvilleIntegral α a v x

/-- Right-sided Riemann–Liouville fractional integral of order `α` anchored at `b`
(`main.tex` Definition 2.1, eq. `(2.14)`). -/
noncomputable def rlIntegralRight (α b : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  MeasureTheory.riemannLiouvilleIntegralRight α b v x

/-- Left-sided Riemann–Liouville fractional derivative of order `α ∈ (0, 1)` anchored at `a`
(`main.tex` Definition 2.2, eq. `(2.15)`). -/
noncomputable def rlDerivLeft (α a : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  MeasureTheory.riemannLiouvilleDeriv α a v x

/-- Right-sided Riemann–Liouville fractional derivative of order `α ∈ (0, 1)` anchored at `b`
(`main.tex` Definition 2.2, eq. `(2.16)`). -/
noncomputable def rlDerivRight (α b : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  MeasureTheory.riemannLiouvilleDerivRightOrder 1 α b v x

/-- Left-sided Caputo fractional derivative of order `α ∈ (0, 1)` anchored at `a`
(`main.tex` Definition 2.3 / Theorem 2.1, eqs. `(2.17)` and `(2.21)`). -/
noncomputable def caputoDerivLeft (α a : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  MeasureTheory.caputoDeriv α a v x

/-- Right-sided Caputo fractional derivative of order `α ∈ (0, 1)` anchored at `b`
(`main.tex` Definition 2.3 / Theorem 2.1, eqs. `(2.18)` and `(2.22)`). -/
noncomputable def caputoDerivRight (α b : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  MeasureTheory.caputoDerivRightOrder 1 α b v x

lemma rlIntegralLeft_def (α a : ℝ) (v : ℝ → ℝ) :
    rlIntegralLeft α a v = MeasureTheory.riemannLiouvilleIntegral α a v := by
  ext x; rw [rlIntegralLeft]

lemma rlIntegralRight_def (α b : ℝ) (v : ℝ → ℝ) :
    rlIntegralRight α b v = MeasureTheory.riemannLiouvilleIntegralRight α b v := by
  ext x; rw [rlIntegralRight]

lemma rlDerivLeft_def (α a : ℝ) (v : ℝ → ℝ) :
    rlDerivLeft α a v = MeasureTheory.riemannLiouvilleDeriv α a v := by
  ext x; rw [rlDerivLeft]

lemma rlDerivRight_def (α b : ℝ) (v : ℝ → ℝ) :
    rlDerivRight α b v = MeasureTheory.riemannLiouvilleDerivRightOrder 1 α b v := by
  ext x; rw [rlDerivRight]

lemma caputoDerivLeft_def (α a : ℝ) (v : ℝ → ℝ) :
    caputoDerivLeft α a v = MeasureTheory.caputoDeriv α a v := by
  ext x; rw [caputoDerivLeft]

lemma caputoDerivRight_def (α b : ℝ) (v : ℝ → ℝ) :
    caputoDerivRight α b v = MeasureTheory.caputoDerivRightOrder 1 α b v := by
  ext x; rw [caputoDerivRight]

/-- Left-sided Caputo derivative of a constant vanishes (`main.tex` Remark 3.1). -/
@[simp] theorem caputoDerivLeft_const (α a c x : ℝ) :
    caputoDerivLeft α a (fun _ ↦ c) x = 0 := by
  rw [caputoDerivLeft_def]
  exact MeasureTheory.caputoDeriv_const α a c x

private lemma integrableOn_rpow_mul_rpow_Ioo {α β s x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsx : s < x) :
    IntegrableOn (fun t : ℝ ↦ (x - t) ^ (α - 1) * (t - s) ^ (β - 1)) (Ioo s x) := by
  let m : ℝ := (s + x) / 2
  have hsm : s ≤ m := by dsimp only [m]; linarith
  have hmx : m ≤ x := by dsimp only [m]; linarith
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hsx.le).mp
    (IntervalIntegrable.trans (b := m)
      ((show IntervalIntegrable (fun t : ℝ ↦ (t - s) ^ (β - 1)) volume s m by
        simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := m - s)
          (by linarith)).comp_sub_right s).continuousOn_mul (uIcc_of_le hsm ▸
          ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun _ ht ↦
            Or.inl (sub_ne_zero.mpr (by dsimp only [m] at ht; linarith [ht.2]))))
      ((show IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ (α - 1)) volume m x by
        simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x - m)
          (by linarith)).comp_sub_left x).symm).mul_continuousOn (uIcc_of_le hmx ▸
          ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) fun _ ht ↦
            Or.inl (sub_ne_zero.mpr (by dsimp only [m] at ht; linarith [ht.1])))))

/-- $L^1$ Tonelli/Fubini semigroup composition law for `rlIntegralLeft`: for `α, β > 0` with
`1 ≤ α + β`, `g` Lebesgue integrable on `(a, b)`, and `x ∈ [a, b]`, `g` is a.e.
`RiemannLiouvilleIntegrable β a g` on `(a, x)`, `rlIntegralLeft β a g` is
`RiemannLiouvilleIntegrable α a · x`, and
`rlIntegralLeft α a (rlIntegralLeft β a g) x = rlIntegralLeft (α + β) a g x`. -/
theorem rlIntegralLeft_comp_of_integrableOn {α β a b x : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (h1 : 1 ≤ α + β) (hg : IntegrableOn g (Ioo a b))
    (hx : x ∈ Icc a b) :
    (∀ᵐ t ∂(volume.restrict (Ioo a x)), RiemannLiouvilleIntegrable β a g t) ∧
      RiemannLiouvilleIntegrable α a (rlIntegralLeft β a g) x ∧
      rlIntegralLeft α a (rlIntegralLeft β a g) x = rlIntegralLeft (α + β) a g x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · simp [rlIntegralLeft_def]
  · have hg_ax : IntegrableOn g (Ioo a x) := hg.mono_set (Ioo_subset_Ioo_right hx.2)
    let μ : Measure ℝ := volume.restrict (Ioo a x)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    let Φ (t s : ℝ) : ℝ :=
      ((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (β - 1) / Real.Gamma β)
    let K : ℝ × ℝ → ℝ := S.indicator fun p ↦ Φ p.1 p.2 * g p.2
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    have hGαβ : 0 < Real.Gamma (α + β) := Real.Gamma_pos_of_pos (by linarith)
    have hres_left {s : ℝ} (hs : s ∈ Ioo a x) :
        μ.restrict (Ioo s x) = volume.restrict (Ioo s x) :=
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le)
    have hres_right {t : ℝ} (ht : t ∈ Ioo a x) :
        μ.restrict (Ioo a t) = volume.restrict (Ioo a t) :=
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le)
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) := AEStronglyMeasurable.indicator
      (((((measurable_const.sub measurable_fst).pow_const _).div_const _).mul
        (((measurable_fst.sub measurable_snd).pow_const _).div_const _)).aestronglyMeasurable.mul
        hg_ax.aestronglyMeasurable.comp_snd)
      (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hinner : ∀ s ∈ Ioo a x,
        ∫ t in Ioo s x, Φ t s = (x - s) ^ (α + β - 1) / Real.Gamma (α + β) := fun s hs ↦ by
      have hpull : ∫ t in Ioo s x, Φ t s =
          (Real.Gamma β)⁻¹ * riemannLiouvilleIntegral α s (fun t ↦ (t - s) ^ (β - 1)) x := by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        dsimp only [Φ]; rw [smul_eq_mul]; ring
      rw [hpull, riemannLiouvilleIntegral_sub_rpow hα (by linarith) hs.2,
        show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = α + β by ring,
        show α + (β - 1) = α + β - 1 by ring]
      field_simp [hGβ.ne']
    have hK_s : ∀ s ∈ Ioo a x, ∀ t ∈ Ioo a x,
        K (t, s) = (Ioo s x).indicator (fun t ↦ Φ t s * g s) t := fun s _ t ht ↦ by
      by_cases hst : s < t <;> simp [K, S, hst, indicator_of_mem, ht.2]
    have hK_swap : Integrable (fun p : ℝ × ℝ ↦ K p.swap) (μ.prod μ) := by
      rw [integrable_prod_iff hK_meas.prod_swap]
      refine ⟨?_, (hg_ax.norm.const_mul
          ((x - a) ^ (α + β - 1) / Real.Gamma (α + β))).mono'
        hK_meas.prod_swap.norm.integral_prod_right' ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        refine Integrable.congr (by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, hres_left hs]
          exact ((integrableOn_rpow_mul_rpow_Ioo hα hβ hs.2).div_const
            (Real.Gamma α * Real.Gamma β)).mul_const (g s)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        dsimp only [Prod.swap]; rw [hK_s s hs t ht]
        by_cases hmem : t ∈ Ioo s x
        · simp only [indicator_of_mem hmem, Φ]; ring
        · simp [hmem]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hae : ∫ t, ‖K (t, s)‖ ∂μ =
            ∫ t, (Ioo s x).indicator (fun t ↦ Φ t s * ‖g s‖) t ∂μ :=
          integral_congr_ae <| by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            rw [hK_s s hs t ht]
            by_cases hmem : t ∈ Ioo s x
            · rw [indicator_of_mem hmem, indicator_of_mem hmem, norm_mul, Real.norm_eq_abs,
                abs_of_nonneg (by
                  have h1' : 0 ≤ x - t := sub_nonneg.mpr hmem.2.le
                  have h2' : 0 ≤ t - s := sub_nonneg.mpr hmem.1.le
                  dsimp only [Φ]; positivity)]
            · simp [hmem]
        dsimp only [Prod.swap]
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hae,
          integral_indicator measurableSet_Ioo, hres_left hs, integral_mul_const, hinner s hs]
        have hrpow_le : (x - s) ^ (α + β - 1) ≤ (x - a) ^ (α + β - 1) :=
          Real.rpow_le_rpow (sub_nonneg.mpr hs.2.le) (by linarith [hs.1]) (by linarith)
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hrpow_le hGαβ.le) (norm_nonneg _)
    have hK : Integrable K (μ.prod μ) := by
      simpa [Function.comp_def, Prod.swap] using hK_swap.swap
    obtain ⟨hK_ae, hK_norm_int⟩ := (integrable_prod_iff hK.aestronglyMeasurable).mp hK
    have hae_int : ∀ᵐ t ∂μ, RiemannLiouvilleIntegrable β a g t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hK_ae] with t ht hKt
      have hc_pos : 0 < (x - t) ^ (α - 1) / Real.Gamma α :=
        div_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _) hGα
      have hsc := hKt.const_mul (((x - t) ^ (α - 1) / Real.Gamma α)⁻¹)
      rw [riemannLiouvilleIntegrable_iff, IntegrableOn, ← hres_right ht]
      refine (integrable_indicator_iff measurableSet_Ioo).mp (hsc.congr ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      by_cases hst : s < t
      · have hmem : s ∈ Ioo a t := ⟨hs.1, hst⟩
        dsimp only [K, Φ]
        rw [indicator_of_mem (show (t, s) ∈ S from hst), indicator_of_mem hmem, smul_eq_mul]
        field_simp [(Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _).ne', hGα.ne']
      · have hnmem : s ∉ Ioo a t := fun hm ↦ hst hm.2
        simp [K, S, hst, hnmem]
    have hrl_int : RiemannLiouvilleIntegrable α a (rlIntegralLeft β a g) x := by
      rw [riemannLiouvilleIntegrable_iff, IntegrableOn]
      have hmono : Integrable (fun t ↦ ∫ s, K (t, s) ∂μ) μ := by
        refine hK_norm_int.mono' hK.aestronglyMeasurable.integral_prod_right' ?_
        filter_upwards with t
        exact norm_integral_le_integral_norm _
      refine hmono.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hcongr_s : EqOn (fun s ↦ K (t, s))
          ((Ioo a t).indicator fun s ↦
            ((x - t) ^ (α - 1) / Real.Gamma α) *
              (((t - s) ^ (β - 1) / Real.Gamma β) * g s)) (Ioo a x) := fun s hs ↦ by
        by_cases hst : s < t <;> simp [K, S, Φ, hst, hs.1, mul_assoc]
      rw [integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo hcongr_s),
        integral_indicator measurableSet_Ioo, hres_right ht, integral_const_mul,
        rlIntegralLeft_def, riemannLiouvilleIntegral_def]
      simp only [smul_eq_mul]
    have hlhs : rlIntegralLeft α a (rlIntegralLeft β a g) x =
        ∫ t, (∫ s, K (t, s) ∂μ) ∂μ := by
      rw [rlIntegralLeft_def, riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hcongr_s : EqOn (fun s ↦ K (t, s))
          ((Ioo a t).indicator fun s ↦
            ((x - t) ^ (α - 1) / Real.Gamma α) *
              (((t - s) ^ (β - 1) / Real.Gamma β) * g s)) (Ioo a x) := fun s hs ↦ by
        by_cases hst : s < t <;> simp [K, S, Φ, hst, hs.1, mul_assoc]
      symm
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr_s,
        integral_indicator measurableSet_Ioo, hres_right ht, integral_const_mul, rlIntegralLeft_def,
        riemannLiouvilleIntegral_def]
      simp only [smul_eq_mul]
    have heq : rlIntegralLeft α a (rlIntegralLeft β a g) x = rlIntegralLeft (α + β) a g x := by
      rw [hlhs, integral_integral_swap (f := fun t s ↦ K (t, s)) hK,
        rlIntegralLeft_def, riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [setIntegral_congr_fun measurableSet_Ioo (hK_s s hs), integral_indicator measurableSet_Ioo,
        hres_left hs, integral_mul_const, hinner s hs, smul_eq_mul]
    exact ⟨hae_int, hrl_int, heq⟩

/-- Spatial reflection $s \mapsto a + b - s$ preserves `AbsolutelyContinuousOnInterval` on
`[a, b]`. -/
theorem absolutelyContinuousOnInterval_comp_const_sub {a b : ℝ} {v : ℝ → ℝ}
    (hab : a ≤ b) (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun s ↦ v (a + b - s)) a b := by
  let g : ℝ → ℝ := fun s ↦ -deriv v (a + b - s)
  have hg_ii : IntervalIntegrable g volume a b := by
    have h1 := (hv.intervalIntegrable_deriv_of_finiteDimensional).comp_sub_left (a + b)
    rw [show a + b - a = b by ring, show a + b - b = a by ring] at h1
    exact h1.symm.neg
  have hprim := hg_ii.absolutelyContinuousOnInterval_intervalIntegral' (left_mem_uIcc)
  have hadd := ((contDiff_const : ContDiff ℝ 1 (fun _ : ℝ ↦ v b)).contDiffOn
    |>.absolutelyContinuousOnInterval).add hprim
  refine hadd.congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  have ht_refl : a + b - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hv_sub : AbsolutelyContinuousOnInterval v (a + b - t) b :=
    hv.mono (by rw [uIcc_of_le hab, uIcc_of_le ht_refl.2]; exact Icc_subset_Icc_left ht_refl.1)
  have hftc := hv_sub.integral_deriv_eq_sub_of_finiteDimensional
  have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ deriv v u) (a + b) (a := a)
    (b := t)
  rw [show a + b - a = b by ring, hftc] at hcomp
  dsimp only [Pi.add_apply, g]
  rw [intervalIntegral.integral_neg, hcomp]
  ring

/-- **Theorem 2.1 (`th2.1`, eq. `(2.21)`) of `main.tex` for `v ∈ AC([a, b])`**: for `0 < α < 1`,
`a ≤ b`, and `v ∈ AC([a, b])`, almost everywhere on `[a, b]` we have
`RiemannLiouvilleIntegrable (1 - α) a (deriv v) x`, `rlIntegralLeft (1 - α) a (v - v a)` is
differentiable at `x`, and `rlDerivLeft α a (fun t ↦ v t - v a) x = caputoDerivLeft α a v x`. -/
theorem ae_caputoDerivLeft_of_ac {α a b : ℝ} {v : ℝ → ℝ}
    (_hα0 : 0 < α) (hα1 : α < 1) (hab : a ≤ b) (hv : AbsolutelyContinuousOnInterval v a b) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)),
      RiemannLiouvilleIntegrable (1 - α) a (deriv v) x ∧
        DifferentiableAt ℝ (rlIntegralLeft (1 - α) a (fun t ↦ v t - v a)) x ∧
        rlDerivLeft α a (fun t ↦ v t - v a) x = caputoDerivLeft α a v x := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Icc_self]; simp
  · have hg_ii : IntervalIntegrable (deriv v) volume a b :=
      hv.intervalIntegrable_deriv_of_finiteDimensional
    have hg_int : IntegrableOn (deriv v) (Ioo a b) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hg_ii
    have hcomp_b := rlIntegralLeft_comp_of_integrableOn (α := 1) (β := 1 - α)
      one_pos (by linarith) (by linarith) hg_int (right_mem_Icc.mpr hab)
    have hcap_int : IntegrableOn (caputoDerivLeft α a v) (Ioo a b) := by
      have h1 : IntegrableOn (rlIntegralLeft (1 - α) a (deriv v)) (Ioo a b) := by
        simpa [rlIntegralLeft_def, riemannLiouvilleIntegrable_iff, smul_eq_mul] using hcomp_b.2.1
      refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
      rw [caputoDerivLeft_def, caputoDeriv_def, rlIntegralLeft_def]
    have hcap_ii : IntervalIntegrable (caputoDerivLeft α a v) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hcap_int
    have hlebesgue := hcap_ii.ae_hasDerivAt_integral
    have hprim_eq : ∀ y ∈ Ioo a b,
        rlIntegralLeft (1 - α) a (fun t ↦ v t - v a) y =
          ∫ t in a..y, caputoDerivLeft α a v t := fun y hy ↦ by
      have hsub1 : rlIntegralLeft (1 - α) a (fun t ↦ v t - v a) y =
          rlIntegralLeft (1 - α) a (rlIntegralLeft 1 a (deriv v)) y := by
        rw [rlIntegralLeft_def, rlIntegralLeft_def]
        refine MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦ ?_
        have hvt : AbsolutelyContinuousOnInterval v a t := hv.mono
          (by rw [uIcc_of_le hab, uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right (ht.2.le.trans
            hy.2.le))
        rw [rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_one,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
          hvt.integral_deriv_eq_sub_of_finiteDimensional]
      have h1 := (rlIntegralLeft_comp_of_integrableOn (α := 1 - α) (β := 1)
        (by linarith) one_pos (by linarith) hg_int (Ioo_subset_Icc_self hy)).2.2
      have h2 := (rlIntegralLeft_comp_of_integrableOn (α := 1) (β := 1 - α)
        one_pos (by linarith) (by linarith) hg_int (Ioo_subset_Icc_self hy)).2.2
      rw [hsub1, h1, add_comm (1 - α) 1, ← h2, rlIntegralLeft_def,
        MeasureTheory.riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hy.1.le]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [caputoDerivLeft_def, caputoDeriv_def, rlIntegralLeft_def]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
    have hae_int : ∀ᵐ x ∂volume, x ∈ Ioo a b →
        RiemannLiouvilleIntegrable (1 - α) a (deriv v) x :=
      (ae_restrict_iff' measurableSet_Ioo).mp hcomp_b.1
    filter_upwards [hae_int, hlebesgue] with x hx_int hx_leb hx
    have hev : rlIntegralLeft (1 - α) a (fun t ↦ v t - v a) =ᶠ[𝓝 x]
        fun y ↦ ∫ t in a..y, caputoDerivLeft α a v t := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hprim_eq y hy
    have hhd : HasDerivAt (rlIntegralLeft (1 - α) a (fun t ↦ v t - v a))
        (caputoDerivLeft α a v x) x :=
      (hx_leb (uIcc_of_le hab ▸ Ioo_subset_Icc_self hx) a left_mem_uIcc).congr_of_eventuallyEq hev
    refine ⟨hx_int hx, hhd.differentiableAt, ?_⟩
    rw [rlDerivLeft_def, MeasureTheory.riemannLiouvilleDeriv_def, ← rlIntegralLeft_def]
    exact hhd.deriv

/-- **Theorem 2.1 (`th2.1`, eq. `(2.22)`) of `main.tex` for `v ∈ AC([a, b])`**: for `0 < α < 1`,
`a ≤ b`, and `v ∈ AC([a, b])`, almost everywhere on `[a, b]` we have
`RiemannLiouvilleIntegrableRight (1 - α) b (deriv v) x`, `rlIntegralRight (1 - α) b (v - v b)`
is differentiable at `x`, and
`rlDerivRight α b (fun t ↦ v t - v b) x = caputoDerivRight α b v x`. -/
theorem ae_caputoDerivRight_of_ac {α a b : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hab : a ≤ b) (hv : AbsolutelyContinuousOnInterval v a b) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)),
      RiemannLiouvilleIntegrableRight (1 - α) b (deriv v) x ∧
        DifferentiableAt ℝ (rlIntegralRight (1 - α) b (fun t ↦ v t - v b)) x ∧
        rlDerivRight α b (fun t ↦ v t - v b) x = caputoDerivRight α b v x := by
  let w : ℝ → ℝ := fun s ↦ v (a + b - s)
  have hw_ac : AbsolutelyContinuousOnInterval w a b :=
    absolutelyContinuousOnInterval_comp_const_sub hab hv
  have hleft := ae_caputoDerivLeft_of_ac hα0 hα1 hab hw_ac
  rw [ae_restrict_iff' measurableSet_Icc] at hleft ⊢
  have hrefl := (Measure.measurePreserving_sub_left volume (a + b)).quasiMeasurePreserving.ae hleft
  have hderiv : ∀ s, deriv w s = -deriv v (a + b - s) := by
    intro s
    have h1 : deriv w s = deriv (v ∘ fun y ↦ a + b - y) s := rfl
    by_cases hd : DifferentiableAt ℝ v (a + b - s)
    · rw [h1, deriv_comp s hd ((differentiableAt_const (a + b)).sub differentiableAt_id)]; simp
    · have hnd : ¬ DifferentiableAt ℝ w s := by
        intro hdc
        have hdc' : DifferentiableAt ℝ w (a + b - (a + b - s)) := by rwa [sub_sub_cancel]
        have hcomp : DifferentiableAt ℝ (w ∘ fun y ↦ a + b - y) (a + b - s) :=
          hdc'.comp (a + b - s) ((differentiableAt_const (a + b)).sub differentiableAt_id)
        have heq : (w ∘ fun y ↦ a + b - y) = v := by ext y; simp [w]
        exact hd (heq ▸ hcomp)
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, neg_zero]
  have hcap_refl : ∀ x, caputoDerivRight α b v x = caputoDerivLeft α a w (a + b - x) := by
    intro x
    rw [caputoDerivRight_def, MeasureTheory.caputoDerivRightOrder_eq_left_comp_sub 1 α a b,
      MeasureTheory.caputoDerivOrder_one, caputoDerivLeft_def]
  have hrl_refl : rlIntegralRight (1 - α) b (fun t ↦ v t - v b) =
      fun x ↦ rlIntegralLeft (1 - α) a (fun s ↦ w s - w a) (a + b - x) := by
    ext x
    rw [rlIntegralRight_def, rlIntegralLeft_def,
      MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub (1 - α) a b]
    simp [w]
  filter_upwards [hrefl] with x hx_left hx
  have hx_refl : a + b - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨hint_w, hdiff_w, heq_w⟩ := hx_left hx_refl
  have hint_v : RiemannLiouvilleIntegrableRight (1 - α) b (deriv v) x := by
    rw [MeasureTheory.riemannLiouvilleIntegrableRight_iff_left_comp_sub (1 - α) a b]
    have hcongr :
        RiemannLiouvilleIntegrable (1 - α) a (fun s ↦ deriv v (a + b - s)) (a + b - x) := by
      have hneg := hint_w.neg
      rw [riemannLiouvilleIntegrable_iff] at hneg ⊢
      refine hneg.congr (ae_of_all _ fun s ↦ ?_)
      simp [hderiv s]
    exact hcongr
  have hdiff_v : DifferentiableAt ℝ (rlIntegralRight (1 - α) b (fun t ↦ v t - v b)) x := by
    rw [hrl_refl]
    exact hdiff_w.comp x ((differentiableAt_const (a + b)).sub differentiableAt_id)
  have heq_v : rlDerivRight α b (fun t ↦ v t - v b) x = caputoDerivRight α b v x := by
    rw [rlDerivRight_def, MeasureTheory.riemannLiouvilleDerivRightOrder_def,
      Nat.cast_one, pow_one, neg_smul, one_smul, iteratedDeriv_one, ← rlIntegralRight_def,
      hrl_refl, deriv_comp_const_sub, neg_neg]
    change deriv (fun y ↦ rlIntegralLeft (1 - α) a (fun s ↦ w s - w a) y) (a + b - x) =
      caputoDerivRight α b v x
    simp_rw [rlIntegralLeft_def]
    rw [← MeasureTheory.riemannLiouvilleDeriv_def, ← rlDerivLeft_def, heq_w, hcap_refl x]
  exact ⟨hint_v, hdiff_v, heq_v⟩

/-- **Proposition 2.1 (`P21`, eq. `(2.23)`) of `main.tex` for `v ∈ AC([a, b])`**: for
`0 < α < 1` and `v ∈ AC([a, b])`, `I_{a+}^α ({}^C D_{a+}^α v)(x) = v(x) - v(a)`. -/
theorem rlIntegralLeft_caputoDerivLeft_of_ac {α a b x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hv : AbsolutelyContinuousOnInterval v a b) (hx : x ∈ Icc a b) :
    rlIntegralLeft α a (caputoDerivLeft α a v) x = v x - v a := by
  have hv_ax : AbsolutelyContinuousOnInterval v a x := hv.mono
    (by rw [uIcc_of_le (hx.1.trans hx.2), uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
  have hg_int : IntegrableOn (deriv v) (Ioo a x) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mp
      hv_ax.intervalIntegrable_deriv_of_finiteDimensional
  have hcongr : rlIntegralLeft α a (caputoDerivLeft α a v) x =
      rlIntegralLeft α a (rlIntegralLeft (1 - α) a (deriv v)) x := by
    rw [rlIntegralLeft_def, rlIntegralLeft_def]
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun t _ ↦ ?_
    rw [caputoDerivLeft_def, caputoDeriv_def, rlIntegralLeft_def]
  rw [hcongr,
    (rlIntegralLeft_comp_of_integrableOn hα0 (by linarith) (by linarith) hg_int
      (right_mem_Icc.mpr hx.1)).2.2,
    add_sub_cancel, rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_one,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1,
    hv_ax.integral_deriv_eq_sub_of_finiteDimensional]

/-- **Proposition 2.1 (`P21`, eq. `(2.24)`) of `main.tex` for `v ∈ AC([a, b])`**: for
`0 < α < 1` and `v ∈ AC([a, b])`, `I_{b-}^α ({}^C D_{b-}^α v)(x) = v(x) - v(b)` (repairing the
LHS print typo in equation `(2.24)`). -/
theorem rlIntegralRight_caputoDerivRight_of_ac {α a b x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hv : AbsolutelyContinuousOnInterval v a b) (hx : x ∈ Icc a b) :
    rlIntegralRight α b (caputoDerivRight α b v) x = v x - v b := by
  let w : ℝ → ℝ := fun s ↦ v (a + b - s)
  have hw_ac : AbsolutelyContinuousOnInterval w a b :=
    absolutelyContinuousOnInterval_comp_const_sub (hx.1.trans hx.2) hv
  have hx_refl : a + b - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [rlIntegralRight_def, MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub α a b]
  have hcongr : MeasureTheory.riemannLiouvilleIntegral α a
      (fun t ↦ caputoDerivRight α b v (a + b - t)) (a + b - x) =
      rlIntegralLeft α a (caputoDerivLeft α a w) (a + b - x) := by
    rw [rlIntegralLeft_def]
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun t _ ↦ ?_
    rw [caputoDerivRight_def, MeasureTheory.caputoDerivRightOrder_eq_left_comp_sub 1 α a b,
      MeasureTheory.caputoDerivOrder_one, caputoDerivLeft_def, sub_sub_cancel]
  rw [hcongr, rlIntegralLeft_caputoDerivLeft_of_ac hα0 hα1 hw_ac hx_refl]
  simp [w]

/-- **Proposition 2.1 (`P21`, left-sided inversion) of `main.tex`**: for `0 < α < 1` and
`v ∈ C^1([a, b])`, `I_{a+}^α ({}^C D_{a+}^α v)(x) = v(x) - v(a)`. -/
theorem rlIntegralLeft_caputoDerivLeft {α a b x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hv : ContDiffOn ℝ 1 v (Icc a b)) (hx : x ∈ Icc a b) :
    rlIntegralLeft α a (caputoDerivLeft α a v) x = v x - v a :=
  rlIntegralLeft_caputoDerivLeft_of_ac hα0 hα1
    ((by rwa [uIcc_of_le (hx.1.trans hx.2)] : ContDiffOn ℝ 1 v (uIcc a b))
      |>.absolutelyContinuousOnInterval)
    hx

/-- **Proposition 2.1 (`P21`, right-sided inversion) of `main.tex`**: for `0 < α < 1` and
`v ∈ C^1([a, b])`, `I_{b-}^α ({}^C D_{b-}^α v)(x) = v(x) - v(b)` (repairing the LHS print typo
in equation `(2.24)`). -/
theorem rlIntegralRight_caputoDerivRight {α a b x : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hv : ContDiffOn ℝ 1 v (Icc a b)) (hx : x ∈ Icc a b) :
    rlIntegralRight α b (caputoDerivRight α b v) x = v x - v b :=
  rlIntegralRight_caputoDerivRight_of_ac hα0 hα1
    ((by rwa [uIcc_of_le (hx.1.trans hx.2)] : ContDiffOn ℝ 1 v (uIcc a b))
      |>.absolutelyContinuousOnInterval)
    hx

end FractionalPreliminaries

section ErrataCounterexamples

/-- **Counterexample to `main.tex` equation `(3.13)`**: for every `T > 0` and every `α ∈ (0, 1)`,
the inequality `(x - τ) ^ α < x - τ` fails at `x = T, τ = T` (and on `(0, min 1 T)`). -/
theorem not_rpow_lt_self_on_Icc {T α : ℝ} (hT : 0 < T) (hα0 : 0 < α) :
    ¬ (∀ x ∈ Icc (0 : ℝ) T, ∀ τ ∈ Icc (0 : ℝ) x, (x - τ) ^ α < x - τ) := by
  intro h
  have hTT := h T ⟨hT.le, le_rfl⟩ T ⟨hT.le, le_rfl⟩
  rw [sub_self, Real.zero_rpow hα0.ne'] at hTT
  exact lt_irrefl 0 hTT

end ErrataCounterexamples

end Papers.arxiv_2408_01842
