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
public import Papers.arxiv_2408_01842.PalaisSmale
public import PaperLib.Analysis.CalculusOfVariations.MountainPass
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Mountain Pass Existence of Nontrivial Weak Solutions

This module formalizes the remaining results of Section 4 (`sec4`) of Kasmi, Azroul, and Shimi
(`arXiv:2408.01842v1`): the Ambrosetti–Rabinowitz growth estimates (Lemmas 4.2 and 4.3) and the
Mountain Pass existence theorem for a nontrivial weak solution to $(\mathcal{P})$ (Theorem 4.1,
using the Palais–Smale compactness theorem `isPalaisSmale_energyFunctional` from
`PalaisSmale.lean`), together with a joint domain non-vacuity witness and formal counterexamples
to two errata in Section 4.

## Main declarations
- `Papers.«arxiv-2408.01842».potentialOfRHS_le_rpow_of_abs_le_one` and
  `Papers.«arxiv-2408.01842».rpow_le_potentialOfRHS_of_one_le`: Ambrosetti–Rabinowitz sub-unit and
  super-unit growth bounds (Lemma 4.2, equations `(4.3)`–`(4.4)`).
- `Papers.«arxiv-2408.01842».rhsSphereInf`, `Papers.«arxiv-2408.01842».rhsSphereInf_pos`, and
  `Papers.«arxiv-2408.01842».integral_potentialOfRHS_smul_ge`: positivity of $\ell$ and integral
  coercivity along rays (Lemma 4.3).
- `Papers.«arxiv-2408.01842».exists_nontrivial_weakSolution`: existence of a nontrivial weak
  solution to $(\mathcal{P})$ via the Mountain Pass theorem (Theorem 4.1).
- `Papers.«arxiv-2408.01842».exists_joint_domain_witness_bvp`: joint non-vacuity instantiation of
  all hypotheses of Theorem 4.1 producing a genuine nonzero weak solution.
- `Papers.«arxiv-2408.01842».not_monotone_gap_ge_caputoSemiNorm` and
  `Papers.«arxiv-2408.01842».not_energyFunctional_smul_linear_bound`: counterexamples to
  `main.tex` line 679 and line 709.

## Source correspondence
- `main.tex` (`sec4`, lines 597–717): Theorem 4.1 (`T41`),
  Lemma 4.2 (`L42`), Lemma 4.3 (`L43`), and equations `(4.3)`–`(4.4)`.

## Formalization notes
- `main.tex` lines 100–107 assume only right-continuity of $g$, whereas Lemma 4.1 ($\mathcal{J} \in
  C^1$, used in Theorem 4.1 via the Mountain Pass theorem) requires continuous $g$
  (`IsNFunctionDensity ϕ` enforces `ContinuousOn ϕ (Ioi 0)`; see `ModularNormAndErrata.lean` and
  `README.md#formalization-notes`).
- In Lemma 4.4 (`main.tex` line 679), the proof claims
  $\langle \mathcal{J}'(v_k) - \mathcal{J}'(v), v_k - v \rangle \ge \|v_k - v\|_{\mathcal{O}_0} -
  \int_\Lambda (a(t, v_k) - a(t, v))(v_k - v)\,dt$, omitting the Simonenko growth exponent on
  small norms (disproved in `not_monotone_gap_ge_caputoSemiNorm` for
  $G(s) = |s|^3/3 + |s|^4/4$). We prove strong convergence cleanly in `PalaisSmale.lean` via the
  Clarkson midpoint inequality (`midpoint_add_sub_le_of_convex_sqrt`) and weak lower semicontinuity
  (`OrliczSpace.integral_le_liminf_of_weakStar`).
- In Theorem 4.1 (`main.tex` line 700), the sphere radius uses $(\mu - g^\pm)^{-1}$, and line 709
  writes $\mathcal{J}(\xi v) \le \xi \|v\|_{\mathcal{O}_0}^{g^\pm} - \int_\Lambda A(t, \xi v)\,dt$
  instead of $\xi^{g^+} \|v\|_{\mathcal{O}_0}^{g^+}$ for $\xi \|v\|_{\mathcal{O}_0} > 1$ (disproved
  in `not_energyFunctional_smul_linear_bound`). Using the $\Delta_2$-bound $G(2s) \le k G(s)$ to
  obtain effective Simonenko upper exponent $g_{\mathrm{eff}} = \min(g^+, k) \le k < \mu$
  (`hasSimonenkoBounds_min_delta2`) repairs both steps without extra hypotheses.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2408_01842

section AmbrosettiRabinowitzGrowth

private lemma monotoneOn_potentialOfRHS_mul_rpow {a : ℝ → ℝ → ℝ} {T μ : ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    (har : HasAmbrosettiRabinowitzRHS a T μ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {v : ℝ} (hv : v ≠ 0) :
    MonotoneOn (fun s : ℝ ↦ potentialOfRHS a t (s * v) * s ^ (-μ)) (Ioi 0) := by
  rw [hasAmbrosettiRabinowitzRHS_def] at har
  refine monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ)) ?_ ?_ ?_
  · have hcont_pot : Continuous (fun s : ℝ ↦ potentialOfRHS a t (s * v)) := by
      rw [← continuousOn_univ]
      exact (continuousOn_potentialOfRHS ha).comp
        (continuousOn_const.prodMk (continuousOn_id.mul continuousOn_const))
        fun s _ ↦ ⟨ht, trivial⟩
    refine hcont_pot.continuousOn.mul ?_
    intro s hs
    exact (Real.continuousAt_rpow_const s (-μ) (Or.inl (ne_of_gt hs))).continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    have h1 : HasDerivAt (fun s : ℝ ↦ potentialOfRHS a t (s * v)) (a t (s * v) * v) s := by
      have hmul : HasDerivAt (fun s : ℝ ↦ s * v) v s := by simpa using (hasDerivAt_id s).mul_const v
      exact (hasDerivAt_potentialOfRHS ha ht (s * v)).comp s hmul
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ (-μ)) ((-μ) * s ^ (-μ - 1)) s := by
      simpa using Real.hasDerivAt_rpow_const (Or.inl hs.ne') (p := -μ)
    exact (h1.mul h2).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    have h1 : HasDerivAt (fun s : ℝ ↦ potentialOfRHS a t (s * v)) (a t (s * v) * v) s := by
      have hmul : HasDerivAt (fun s : ℝ ↦ s * v) v s := by simpa using (hasDerivAt_id s).mul_const v
      exact (hasDerivAt_potentialOfRHS ha ht (s * v)).comp s hmul
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ (-μ)) ((-μ) * s ^ (-μ - 1)) s := by
      simpa using Real.hasDerivAt_rpow_const (Or.inl hs.ne') (p := -μ)
    have hder_eq : deriv (fun s : ℝ ↦ potentialOfRHS a t (s * v) * s ^ (-μ)) s =
        a t (s * v) * v * s ^ (-μ) + potentialOfRHS a t (s * v) * (-μ * s ^ (-μ - 1)) :=
      (h1.mul h2).deriv
    rw [hder_eq]
    have hsv_ne : s * v ≠ 0 := mul_ne_zero hs.ne' hv
    have har_sv := (har.2 t ht (s * v) hsv_ne).2
    have hpow_eq : s ^ (-μ) = s * s ^ (-μ - 1) := by
      have h1' : (-μ : ℝ) = 1 + (-μ - 1) := by ring
      conv_lhs => rw [h1']
      rw [Real.rpow_add hs, Real.rpow_one]
    have hrew : a t (s * v) * v * s ^ (-μ) + potentialOfRHS a t (s * v) * (-μ * s ^ (-μ - 1)) =
        s ^ (-μ - 1) * ((s * v) * a t (s * v) - μ * potentialOfRHS a t (s * v)) := by
      rw [hpow_eq]
      ring
    rw [hrew]
    exact mul_nonneg (Real.rpow_nonneg hs.le _) (sub_nonneg.2 har_sv)

/-- **Lemma 4.2 (`L42`, equation `(4.3)`) of `main.tex`**: for `0 < |v| ≤ 1`,
$A(t, v) \le A(t, v / |v|) |v|^\mu$. -/
theorem potentialOfRHS_le_rpow_of_abs_le_one {a : ℝ → ℝ → ℝ} {T μ : ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    (har : HasAmbrosettiRabinowitzRHS a T μ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {v : ℝ} (hv0 : 0 < |v|) (hv1 : |v| ≤ 1) :
    potentialOfRHS a t v ≤ potentialOfRHS a t (v / |v|) * |v| ^ μ := by
  have hv_ne : v ≠ 0 := abs_pos.1 hv0
  have hmono := monotoneOn_potentialOfRHS_mul_rpow ha har ht hv_ne
  have hle : (1 : ℝ) ≤ 1 / |v| := (le_div_iff₀ hv0).2 (by linarith)
  have hstep := hmono (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)
    (show 1 / |v| ∈ Ioi 0 from div_pos zero_lt_one hv0) hle
  dsimp only at hstep
  have h1 : potentialOfRHS a t (1 * v) * (1 : ℝ) ^ (-μ) = potentialOfRHS a t v := by simp
  have h2 : potentialOfRHS a t ((1 / |v|) * v) * (1 / |v|) ^ (-μ) =
      potentialOfRHS a t (v / |v|) * |v| ^ μ := by
    rw [one_div_mul_eq_div, one_div, Real.inv_rpow (abs_nonneg v), ← Real.rpow_neg (abs_nonneg v),
      neg_neg]
  rwa [h1, h2] at hstep

/-- **Lemma 4.2 (`L42`, equation `(4.4)`) of `main.tex`**: for `|v| ≥ 1`,
$A(t, v) \ge A(t, v / |v|) |v|^\mu$. -/
theorem rpow_le_potentialOfRHS_of_one_le {a : ℝ → ℝ → ℝ} {T μ : ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    (har : HasAmbrosettiRabinowitzRHS a T μ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {v : ℝ} (hv1 : 1 ≤ |v|) :
    potentialOfRHS a t (v / |v|) * |v| ^ μ ≤ potentialOfRHS a t v := by
  have hv0 : 0 < |v| := zero_lt_one.trans_le hv1
  have hv_ne : v ≠ 0 := abs_pos.1 hv0
  have hmono := monotoneOn_potentialOfRHS_mul_rpow ha har ht hv_ne
  have hle : 1 / |v| ≤ 1 := (div_le_one hv0).2 hv1
  have hstep := hmono (show 1 / |v| ∈ Ioi 0 from div_pos zero_lt_one hv0)
    (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one) hle
  dsimp only at hstep
  have h1 : potentialOfRHS a t (1 * v) * (1 : ℝ) ^ (-μ) = potentialOfRHS a t v := by simp
  have h2 : potentialOfRHS a t ((1 / |v|) * v) * (1 / |v|) ^ (-μ) =
      potentialOfRHS a t (v / |v|) * |v| ^ μ := by
    rw [one_div_mul_eq_div, one_div, Real.inv_rpow (abs_nonneg v), ← Real.rpow_neg (abs_nonneg v),
      neg_neg]
  rwa [h1, h2] at hstep

/-- The infimum $\ell = \inf \{A(t, x) \mid t \in [0, T],\, |x| = 1\}$ (`main.tex` Lemma 4.3). -/
noncomputable def rhsSphereInf (a : ℝ → ℝ → ℝ) (T : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : ℝ, |x| = 1 ∧ y = potentialOfRHS a t x}

private lemma image_sphere_eq_set (a : ℝ → ℝ → ℝ) (T : ℝ) :
    Function.uncurry (potentialOfRHS a) '' (Icc (0 : ℝ) T ×ˢ ({-1, 1} : Set ℝ)) =
      {y : ℝ | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : ℝ, |x| = 1 ∧ y = potentialOfRHS a t x} := by
  ext y
  simp only [mem_image, mem_prod, mem_insert_iff, mem_singleton_iff, Prod.exists,
    Function.uncurry_apply_pair, mem_ofPred_eq]
  constructor
  · rintro ⟨t, x, ⟨ht, hx⟩, rfl⟩
    refine ⟨t, ht, x, ?_, rfl⟩
    rcases hx with rfl | rfl <;> norm_num
  · rintro ⟨t, ht, x, hx, rfl⟩
    refine ⟨t, x, ⟨ht, ?_⟩, rfl⟩
    rcases (abs_eq zero_le_one).1 hx with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- Positivity of `rhsSphereInf a T` under `(a_1)` and `(a_2)` (`main.tex` Lemma 4.3). -/
theorem rhsSphereInf_pos {T : ℝ} (hT : 0 < T) {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ)) {μ : ℝ}
    (har : HasAmbrosettiRabinowitzRHS a T μ) :
    0 < rhsSphereInf a T := by
  rw [hasAmbrosettiRabinowitzRHS_def] at har
  have hcomp : IsCompact (Icc (0 : ℝ) T ×ˢ ({-1, 1} : Set ℝ)) :=
    isCompact_Icc.prod (isCompact_singleton.insert (-1))
  have hne : {y : ℝ | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : ℝ, |x| = 1 ∧
      y = potentialOfRHS a t x}.Nonempty :=
    ⟨potentialOfRHS a 0 1, 0, left_mem_Icc.2 hT.le, 1, by norm_num, rfl⟩
  have himg_comp : IsCompact {y : ℝ | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : ℝ, |x| = 1 ∧
      y = potentialOfRHS a t x} := by
    rw [← image_sphere_eq_set]
    exact hcomp.image_of_continuousOn
      ((continuousOn_potentialOfRHS ha).mono (Set.prod_mono_right (subset_univ _)))
  unfold rhsSphereInf
  obtain ⟨t₀, ht₀, x₀, hx₀, heq⟩ := himg_comp.sInf_mem hne
  rw [heq]
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hx₀; norm_num at hx₀
  have hpos := (har.2 t₀ ht₀ x₀ hx₀_ne).1
  exact pos_of_mul_pos_right hpos har.1.le

private lemma potentialOfRHS_ge_rpow_sub {T : ℝ} (hT : 0 < T) {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ)) {μ : ℝ}
    (har : HasAmbrosettiRabinowitzRHS a T μ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : ℝ) :
    rhsSphereInf a T * |x| ^ μ - rhsSphereInf a T ≤ potentialOfRHS a t x := by
  have hℓ_pos := rhsSphereInf_pos hT ha har
  have har0 := har
  rw [hasAmbrosettiRabinowitzRHS_def] at har
  by_cases hx1 : 1 ≤ |x|
  · have hx0 : 0 < |x| := zero_lt_one.trans_le hx1
    have hunit : abs (x / |x|) = 1 := by
      rw [abs_div, abs_abs, div_self hx0.ne']
    have hcomp : IsCompact (Icc (0 : ℝ) T ×ˢ ({-1, 1} : Set ℝ)) :=
      isCompact_Icc.prod (isCompact_singleton.insert (-1))
    have hbdd : BddBelow {y : ℝ | ∃ s ∈ Icc (0 : ℝ) T, ∃ z : ℝ, |z| = 1 ∧
        y = potentialOfRHS a s z} := by
      rw [← image_sphere_eq_set]
      exact (hcomp.image_of_continuousOn
        ((continuousOn_potentialOfRHS ha).mono (Set.prod_mono_right (subset_univ _)))).bddBelow
    have hℓ_le : rhsSphereInf a T ≤ potentialOfRHS a t (x / |x|) :=
      csInf_le hbdd ⟨t, ht, x / |x|, hunit, rfl⟩
    have hpow := rpow_le_potentialOfRHS_of_one_le ha har0 ht hx1
    have hmul : rhsSphereInf a T * |x| ^ μ ≤ potentialOfRHS a t (x / |x|) * |x| ^ μ :=
      mul_le_mul_of_nonneg_right hℓ_le (Real.rpow_nonneg (abs_nonneg x) μ)
    linarith [hmul.trans hpow]
  · push Not at hx1
    have hpow_le1 : |x| ^ μ ≤ 1 := Real.rpow_le_one (abs_nonneg x) hx1.le har.1.le
    have hpot_nn : 0 ≤ potentialOfRHS a t x := by
      rcases eq_or_ne x 0 with rfl | hx_ne
      · simp
      · exact (pos_of_mul_pos_right (har.2 t ht x hx_ne).1 har.1.le).le
    have h1 : rhsSphereInf a T * |x| ^ μ ≤ rhsSphereInf a T * 1 :=
      mul_le_mul_of_nonneg_left hpow_le1 hℓ_pos.le
    linarith

/-- **Lemma 4.3 (`L43`) of `main.tex`**: for every $\xi \in \mathbb{R} \setminus \{0\}$ and
$v \in \mathcal{O}_0^{\alpha, G}$,
$\int_\Lambda A(t, \xi v(t))\,dt \ge \ell |\xi|^\mu \int_\Lambda |v(t)|^\mu\,dt - T \ell$. -/
theorem integral_potentialOfRHS_smul_ge {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    {μ : ℝ} (har : HasAmbrosettiRabinowitzRHS a T μ) {ξ : ℝ} (_hξ : ξ ≠ 0)
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    rhsSphereInf a T * |ξ| ^ μ *
        (∫ t in Ioc 0 T,
          |caputoZeroContRep hα0 hα1 hT G
            (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax)
            hgMin1 hgMinMax hαg v (projIcc 0 T hT.le t)| ^ μ) -
      T * rhsSphereInf a T ≤
    ∫ t in Ioc 0 T,
      potentialOfRHS a t
        (ξ * caputoZeroContRep hα0 hα1 hT G
          (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax)
          hgMin1 hgMinMax hαg v (projIcc 0 T hT.le t)) := by
  have har0 : 0 < μ := by rw [hasAmbrosettiRabinowitzRHS_def] at har; exact har.1
  have hsc := hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax
  let repV := caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg v
  have hcont_rep : Continuous (fun t : ℝ ↦ repV (projIcc 0 T hT.le t)) :=
    repV.continuous.comp continuous_projIcc
  have hint_lhs : IntegrableOn
      (fun t : ℝ ↦ rhsSphereInf a T * |ξ * repV (projIcc 0 T hT.le t)| ^ μ - rhsSphereInf a T)
      (Ioc 0 T) volume := by
    have hc1 : Continuous (fun t : ℝ ↦ |ξ * repV (projIcc 0 T hT.le t)| ^ μ) :=
      ((continuous_const.mul hcont_rep).abs).rpow_const fun _ ↦ Or.inr har0.le
    exact ((continuous_const.mul hc1).sub continuous_const).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hint_rhs : IntegrableOn
      (fun t : ℝ ↦ potentialOfRHS a t (ξ * repV (projIcc 0 T hT.le t))) (Ioc 0 T) volume :=
    ((continuousOn_potentialOfRHS ha).comp
      (continuousOn_id.prodMk (continuous_const.mul hcont_rep).continuousOn)
      fun t ht ↦ ⟨ht, trivial⟩).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmono := integral_mono_ae hint_lhs hint_rhs ?_
  · have hsplit :
        (∫ t in Ioc 0 T,
          (rhsSphereInf a T * |ξ * repV (projIcc 0 T hT.le t)| ^ μ - rhsSphereInf a T)) =
        rhsSphereInf a T * |ξ| ^ μ *
          (∫ t in Ioc 0 T, |repV (projIcc 0 T hT.le t)| ^ μ) - T * rhsSphereInf a T := by
      have hint_pow : IntegrableOn (fun t : ℝ ↦ |repV (projIcc 0 T hT.le t)| ^ μ)
          (Ioc 0 T) volume :=
        (hcont_rep.abs.rpow_const fun _ ↦ Or.inr har0.le).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      have hrew_fn : (fun t : ℝ ↦ rhsSphereInf a T * |ξ * repV (projIcc 0 T hT.le t)| ^ μ) =
          fun t : ℝ ↦ (rhsSphereInf a T * |ξ| ^ μ) * |repV (projIcc 0 T hT.le t)| ^ μ := by
        ext t
        rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        ring
      have hint_term1 : Integrable
          (fun t : ℝ ↦ rhsSphereInf a T * |ξ * repV (projIcc 0 T hT.le t)| ^ μ)
          (volume.restrict (Ioc 0 T)) :=
        (hint_pow.const_mul (rhsSphereInf a T * |ξ| ^ μ)).congr
          (Eventually.of_forall fun t ↦ (congrFun hrew_fn t).symm)
      rw [integral_sub hint_term1
          (integrableOn_const (C := rhsSphereInf a T) (hs := measure_Ioc_lt_top.ne)),
        hrew_fn, integral_const_mul, integral_const, Measure.real_def,
        Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hT.le, smul_eq_mul]
    rw [hsplit] at hmono
    exact hmono
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t ht ↦ ?_
    exact potentialOfRHS_ge_rpow_sub hT ha har (Ioc_subset_Icc_self ht)
      (ξ * repV (projIcc 0 T hT.le t))

end AmbrosettiRabinowitzGrowth

section MountainPassApplication

private lemma hasSimonenkoBounds_min_delta2 {ϕ G : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax k : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax)
    (hΔ2_k : ∀ s : ℝ, 0 ≤ s → G (2 * s) ≤ k * G s) :
    gMin ≤ min gMax k ∧ HasSimonenkoBounds ϕ G gMin (min gMax k) := by
  subst hG_eq
  rw [hasSimonenkoBounds_iff] at hsim
  have hG1_pos : 0 < nFunctionOfDensity ϕ 1 := hϕ.isNFunction.pos_of_ne_zero one_ne_zero
  have hk_bound : ∀ t > 0, ϕ t * t ^ 2 ≤ k * nFunctionOfDensity ϕ t := by
    intro t ht
    have h2 := (nFunction_le_mul_deriv_le_two_mul hϕ ht.le).2
    rw [oddNFunctionDeriv_of_pos ϕ ht] at h2
    have hmul : ϕ t * t ^ 2 = t * (t * ϕ t) := by ring
    exact hmul.le.trans (h2.trans (hΔ2_k t ht.le))
  have h1 := hsim 1 zero_lt_one
  have hk1 := hk_bound 1 zero_lt_one
  have hgMinMax : gMin ≤ gMax := (mul_le_mul_iff_left₀ hG1_pos).1 (h1.1.trans h1.2)
  have hgMink : gMin ≤ k := (mul_le_mul_iff_left₀ hG1_pos).1 (h1.1.trans hk1)
  refine ⟨le_min hgMinMax hgMink, ?_⟩
  rw [hasSimonenkoBounds_iff]
  intro t ht
  refine ⟨(hsim t ht).1, ?_⟩
  rcases le_total gMax k with hgk | hkg
  · rw [min_eq_left hgk]
    exact (hsim t ht).2
  · rw [min_eq_right hkg]
    exact hk_bound t ht

/-- **Theorem 4.1 (`T41`) of `main.tex` — existence of a nontrivial weak solution**:
under `0 < α < 1`, Simonenko bounds `1 < gMin ≤ gMax` with `1 < α * gMin`, convexity of
$s \mapsto G(\sqrt{s})$ on $[0, \infty)$, the $\Delta_2$-bound $G(2s) \le k G(s)$, continuity of
$a$ on $[0, T] \times \mathbb{R}$, and the Ambrosetti–Rabinowitz condition `(a_2)` with $\mu > k$,
problem $(\mathcal{P})$ admits a nontrivial weak solution $v \in \mathcal{O}_0^{\alpha, G}$ at a
strictly positive Mountain Pass energy level. -/
theorem exists_nontrivial_weakSolution {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (hconv : ConvexOn ℝ (Ici 0) (fun s : ℝ ↦ G (Real.sqrt s)))
    {k : ℝ} (hk_pos : 0 < k) (hΔ2_k : ∀ s : ℝ, 0 ≤ s → G (2 * s) ≤ k * G s)
    {a : ℝ → ℝ → ℝ} (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    {μ : ℝ} (har : HasAmbrosettiRabinowitzRHS a T μ) (hμ_gt_k : k < μ) :
    ∃ v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G,
      v ≠ 0 ∧
      0 < energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a v ∧
      IsWeakSolution hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a v := by
  subst hG_eq
  have hsc := hasScalingBounds_nFunction hϕ rfl hsim (by linarith) hgMinMax
  let J :=
    energyFunctional hα0 hα1 hT (nFunctionOfDensity ϕ) hϕ rfl hsim hgMin1 hgMinMax hαg a
  let rep := caputoZeroContRep hα0 hα1 hT (nFunctionOfDensity ϕ) hsc hgMin1 hgMinMax hαg
  have hC1 : ContDiff ℝ 1 J :=
    contDiff_one_energyFunctional hα0 hα1 hT (nFunctionOfDensity ϕ) hϕ rfl hsim hgMin1 hgMinMax
      hαg ha
  have hPS : TauCeti.IsPalaisSmale J :=
    isPalaisSmale_energyFunctional hα0 hα1 hT (nFunctionOfDensity ϕ) hϕ rfl hsim hgMin1 hgMinMax
      hαg hconv hk_pos hΔ2_k ha har hμ_gt_k
  have : CompleteSpace (CaputoOrliczSpace α T (nFunctionOfDensity ϕ)) :=
    completeSpace_caputoOrliczSpace hα0 hα1 hT (nFunctionOfDensity ϕ)
  have : CompleteSpace (CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT
      (nFunctionOfDensity ϕ)) :=
    (caputoTestSubmodule α T (hα0 := hα0) (hα1 := hα1) hT
      (nFunctionOfDensity ϕ)).isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨hgMin_eff, hsim_eff⟩ := hasSimonenkoBounds_min_delta2 hϕ rfl hsim hΔ2_k
  let gEff : ℝ := min gMax k
  have hsc_eff := hasScalingBounds_nFunction hϕ rfl hsim_eff (by linarith) hgMin_eff
  have hgEff_pos : 0 < gEff := lt_trans (by linarith) (hgMin1.trans_le hgMin_eff)
  have hgEff_lt_μ : gEff < μ := (min_le_right gMax k).trans_lt hμ_gt_k
  have hμ_pos : 0 < μ := lt_trans hgEff_pos hgEff_lt_μ
  have hμ_sub_pos : 0 < μ - gEff := sub_pos.2 hgEff_lt_μ
  let C_eq : ℝ := Real.sqrt ((T ^ α / Real.Gamma (α + 1)) ^ 2 + 1)
  have hC_eq_pos : 0 < C_eq := Real.sqrt_pos.2 (by positivity)
  let M_inf : ℝ := max 1 (supBoundConst α T (nFunctionOfDensity ϕ) gMin * T ^ (α - 1 / gMin))
  have hM_inf_pos : 0 < M_inf := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_inf_ge :
      supBoundConst α T (nFunctionOfDensity ϕ) gMin * T ^ (α - 1 / gMin) ≤ M_inf :=
    le_max_right _ _
  obtain ⟨M_A_raw, hM_A_raw⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) T ×ˢ Icc (-1 : ℝ) 1)
      ((continuousOn_potentialOfRHS ha).mono (Set.prod_mono_right (subset_univ _)))
  let M_A : ℝ := max 1 M_A_raw
  have hM_A_pos : 0 < M_A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_A_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : ℝ, |y| ≤ 1 → potentialOfRHS a t y ≤ M_A := by
    intro t ht y hy
    have hmem : (t, y) ∈ Icc (0 : ℝ) T ×ˢ Icc (-1 : ℝ) 1 := ⟨ht, abs_le.1 hy⟩
    have h1 : |potentialOfRHS a t y| ≤ M_A_raw := by
      simpa [Real.norm_eq_abs, Function.uncurry] using hM_A_raw _ hmem
    exact (le_abs_self _).trans (h1.trans (le_max_right _ _))
  let c₁ : ℝ := (1 / C_eq) ^ gEff
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos (div_pos zero_lt_one hC_eq_pos) gEff
  let c₂ : ℝ := T * M_A * M_inf ^ μ
  have hc₂_pos : 0 < c₂ := by positivity
  let ρ : ℝ := min (1 / 2) (min (1 / M_inf) ((c₁ / (2 * c₂)) ^ (1 / (μ - gEff))))
  have hρ_pos : 0 < ρ :=
    lt_min (by norm_num) (lt_min (div_pos zero_lt_one hM_inf_pos)
      (Real.rpow_pos_of_pos (by positivity) _))
  have hρ_lt_one : ρ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hρ_M_inf : M_inf * ρ ≤ 1 := by
    have h1 : ρ ≤ 1 / M_inf := (min_le_right _ _).trans (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_left h1 hM_inf_pos.le).trans_eq (mul_one_div_cancel hM_inf_pos.ne')
  let β : ℝ := (c₁ / 2) * ρ ^ gEff
  have hβ_pos : 0 < β := mul_pos (half_pos hc₁_pos) (Real.rpow_pos_of_pos hρ_pos gEff)
  have h_sphere :
      ∀ v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT (nFunctionOfDensity ϕ),
        ‖v‖ = ρ → β ≤ J v := by
    intro v hv
    have heq_norm := caputoSemiNorm_equiv_norm hα0 hα1 hT (nFunctionOfDensity ϕ) v
    have hsemi_le : caputoSemiNorm v.1 ≤ ρ := hv ▸ heq_norm.1
    have hsemi_lt1 : caputoSemiNorm v.1 < 1 := hsemi_le.trans_lt hρ_lt_one
    have hsemi_ge : ρ / C_eq ≤ caputoSemiNorm v.1 := by
      have h1 : ρ ≤ C_eq * caputoSemiNorm v.1 := hv ▸ heq_norm.2.1
      exact (div_le_iff₀' hC_eq_pos).2 h1
    have hmod_ge : c₁ * ρ ^ gEff ≤ caputoZeroModular v.1 := by
      have hlo := (caputoZeroModular_bounds_of_lt_one hgMin1 hgMin_eff hsc_eff v.1
        hsemi_lt1).1
      have hpow : (ρ / C_eq) ^ gEff ≤ (caputoSemiNorm v.1) ^ gEff :=
        Real.rpow_le_rpow (div_pos hρ_pos hC_eq_pos).le hsemi_ge hgEff_pos.le
      have hsplit : (ρ / C_eq) ^ gEff = c₁ * ρ ^ gEff := by
        rw [div_eq_mul_inv, Real.mul_rpow hρ_pos.le (inv_nonneg.2 hC_eq_pos.le),
          ← one_div, mul_comm]
      linarith
    have hrep_le : ∀ t : ℝ, |rep v (projIcc 0 T hT.le t)| ≤ M_inf * ρ := fun t ↦ by
      have h1 : |rep v (projIcc 0 T hT.le t)| ≤ ‖rep v‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (rep v) (projIcc 0 T hT.le t)
      have h2 := (norm_caputoZeroContRep_le hα0 hα1 hT (nFunctionOfDensity ϕ) hsc
        hgMin1 hgMinMax hαg v).trans
        (mul_le_mul_of_nonneg_right hM_inf_ge (caputoSemiNorm_nonneg v.1))
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hsemi_le hM_inf_pos.le))
    have hint_pot : IntegrableOn
        (fun t : ℝ ↦ potentialOfRHS a t (rep v (projIcc 0 T hT.le t))) (Ioc 0 T) volume :=
      ((continuousOn_potentialOfRHS ha).comp
        (continuousOn_id.prodMk ((rep v).continuous.comp continuous_projIcc).continuousOn)
        fun t ht ↦ ⟨ht, trivial⟩).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_le :
        (∫ t in Ioc 0 T, potentialOfRHS a t (rep v (projIcc 0 T hT.le t))) ≤ c₂ * ρ ^ μ := by
      have hmono := integral_mono_ae hint_pot
        (integrableOn_const (C := M_A * M_inf ^ μ * ρ ^ μ) (hs := measure_Ioc_lt_top.ne))
        (by
          rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
          refine Eventually.of_forall fun t ht ↦ ?_
          set x := rep v (projIcc 0 T hT.le t)
          rcases eq_or_ne x 0 with hx0 | hx_ne
          · rw [hx0, potentialOfRHS_zero]
            positivity
          · have hx_pos : 0 < |x| := abs_pos.2 hx_ne
            have hx_le1 : |x| ≤ 1 := (hrep_le t).trans hρ_M_inf
            have h42 := potentialOfRHS_le_rpow_of_abs_le_one ha har (Ioc_subset_Icc_self ht)
              hx_pos hx_le1
            have hunit : abs (x / |x|) ≤ 1 := by
              rw [abs_div, abs_abs, div_self hx_pos.ne']
            have hA := hM_A_bd t (Ioc_subset_Icc_self ht) (x / |x|) hunit
            have hpow : |x| ^ μ ≤ (M_inf * ρ) ^ μ :=
              Real.rpow_le_rpow (abs_nonneg x) (hrep_le t) hμ_pos.le
            rw [Real.mul_rpow hM_inf_pos.le hρ_pos.le] at hpow
            calc potentialOfRHS a t x ≤ potentialOfRHS a t (x / |x|) * |x| ^ μ := h42
              _ ≤ M_A * (M_inf ^ μ * ρ ^ μ) :=
                  mul_le_mul hA hpow (Real.rpow_nonneg (abs_nonneg _) _) hM_A_pos.le
              _ = M_A * M_inf ^ μ * ρ ^ μ := by ring)
      rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
        sub_zero, ENNReal.toReal_ofReal hT.le, smul_eq_mul] at hmono
      exact hmono.trans_eq (by dsimp only [c₂]; ring)
    have hpow_rem : ρ ^ (μ - gEff) ≤ c₁ / (2 * c₂) := by
      have hrp := Real.rpow_le_rpow hρ_pos.le
        ((min_le_right _ _).trans (min_le_right _ _)) hμ_sub_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hμ_sub_pos.ne', Real.rpow_one] at hrp
    have hc₂_le : c₂ * ρ ^ μ ≤ (c₁ / 2) * ρ ^ gEff := by
      have hsplit : ρ ^ μ = ρ ^ gEff * ρ ^ (μ - gEff) := by
        rw [← Real.rpow_add hρ_pos]; ring_nf
      calc c₂ * ρ ^ μ = (c₂ * ρ ^ (μ - gEff)) * ρ ^ gEff := by rw [hsplit]; ring
        _ ≤ (c₂ * (c₁ / (2 * c₂))) * ρ ^ gEff := by gcongr
        _ = (c₁ / 2) * ρ ^ gEff := by field_simp [hc₂_pos.ne']
    dsimp only [J]
    rw [energyFunctional_def]
    dsimp only [rep] at hint_le
    calc β = c₁ * ρ ^ gEff - (c₁ / 2) * ρ ^ gEff := by dsimp only [β]; ring
      _ ≤ caputoZeroModular v.1 -
          ∫ t in Ioc 0 T, potentialOfRHS a t (caputoZeroContRep hα0 hα1 hT
            (nFunctionOfDensity ϕ) hsc hgMin1 hgMinMax hαg v (projIcc 0 T hT.le t)) :=
        sub_le_sub hmod_ge (hint_le.trans hc₂_le)
  have : Nontrivial (CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT
      (nFunctionOfDensity ϕ)) :=
    nontrivial_caputoOrliczZeroSpace hα0 hα1 hT (nFunctionOfDensity ϕ)
  obtain ⟨v₀, hv₀_ne⟩ :=
    exists_ne (0 : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT (nFunctionOfDensity ϕ))
  have hrep0 : rep v₀ ≠ 0 := by
    intro h0
    have hval0 : (CaputoOrliczSpace.val v₀.1 : ℝ → ℝ) =ᵐ[intervalMeasure T] 0 := by
      filter_upwards [caputoZeroContRep_ae_eq hα0 hα1 hT (nFunctionOfDensity ϕ) hsc
        hgMin1 hgMinMax hαg v₀] with x ⟨hx, hval⟩
      rw [hval]; change (rep v₀) ⟨x, hx⟩ = 0; simp [h0]
    have hv_val0 : CaputoOrliczSpace.val v₀.1 = 0 :=
      OrliczSpace.ext (hval0.trans OrliczSpace.coeFn_zero.symm)
    have hw0 := CaputoOrliczZeroSpace.hasWeakCaputoDerivWithInit_zero v₀
    rw [hv_val0] at hw0
    exact hv₀_ne (Subtype.ext (CaputoOrliczSpace.ext
      (hv_val0.trans CaputoOrliczSpace.val_zero.symm)
      ((HasWeakCaputoDerivWithInit.unique hw0 HasWeakCaputoDerivWithInit.zero).trans
        CaputoOrliczSpace.caputoDeriv_zero.symm)))
  have hIμ_pos : 0 < ∫ t in Ioc 0 T, |rep v₀ (projIcc 0 T hT.le t)| ^ μ := by
    let f : ℝ → ℝ := fun t ↦ |rep v₀ (projIcc 0 T hT.le t)| ^ μ
    have hf_cont : Continuous f :=
      ((rep v₀).continuous.comp continuous_projIcc).abs.rpow_const fun _ ↦ Or.inr hμ_pos.le
    have hf_nn : ∀ t : ℝ, 0 ≤ f t := fun t ↦ Real.rpow_nonneg (abs_nonneg _) _
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Icc (0 : ℝ) T, rep v₀ x₀ ≠ 0 := by
      by_contra! h; exact hrep0 (ContinuousMap.ext h)
    have hfx₀ : 0 < f x₀.1 := by
      dsimp only [f]; rw [projIcc_of_mem hT.le x₀.2]; exact Real.rpow_pos_of_pos (abs_pos.2 hx₀) μ
    obtain ⟨t, htU, htIoo⟩ := mem_closure_iff.1
      (by rw [closure_Ioo hT.ne]; exact x₀.2 : x₀.1 ∈ closure (Ioo (0 : ℝ) T))
      {t : ℝ | 0 < f t} (isOpen_lt continuous_const hf_cont) hfx₀
    have hvol_pos : 0 < volume (Ioo 0 T ∩ {t : ℝ | 0 < f t}) :=
      (isOpen_Ioo.inter (isOpen_lt continuous_const hf_cont)).measure_pos volume ⟨t, htIoo, htU⟩
    by_contra! hle
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf_nn)
      (hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).1
      (le_antisymm hle (integral_nonneg hf_nn))
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae0
    refine hvol_pos.ne' (measure_mono_null ?_ hae0)
    intro t ht h
    exact ht.2.ne' (h (Ioo_subset_Ioc_self ht.1))
  have hs₀_pos : 0 < caputoSemiNorm v₀.1 := by
    by_contra! hle
    exact hv₀_ne (caputoZero_eq_zero_of_caputoSemiNorm_eq_zero hα0 hα1 hT (nFunctionOfDensity ϕ)
      (le_antisymm hle (caputoSemiNorm_nonneg v₀.1)))
  have hv₀_norm_pos : 0 < ‖v₀‖ := norm_pos_iff.2 hv₀_ne
  let ℓ : ℝ := rhsSphereInf a T
  have hℓ_pos : 0 < ℓ := rhsSphereInf_pos hT ha har
  let I_μ : ℝ := ∫ t in Ioc 0 T, |rep v₀ (projIcc 0 T hT.le t)| ^ μ
  let c₃ : ℝ := (caputoSemiNorm v₀.1) ^ gEff
  let c₄ : ℝ := ℓ * I_μ
  have hc₄_pos : 0 < c₄ := mul_pos hℓ_pos hIμ_pos
  let c₅ : ℝ := T * ℓ
  let ξ : ℝ := max 1 (max (2 / caputoSemiNorm v₀.1)
    (max ((ρ + 1) / ‖v₀‖) (max ((2 * c₅ / c₄) ^ (1 / μ)) ((2 * c₃ / c₄) ^ (1 / (μ - gEff))))))
  have hξ_pos : 0 < ξ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hξ_semi : 1 < caputoSemiNorm (ξ • v₀).1 := by
    have h2 : 2 / caputoSemiNorm v₀.1 ≤ ξ := le_max_of_le_right (le_max_left _ _)
    rw [Submodule.coe_smul, caputoSemiNorm_smul, abs_of_pos hξ_pos]
    linarith [(div_le_iff₀ hs₀_pos).1 h2]
  have hρ_lt_e : ρ < ‖ξ • v₀‖ := by
    have h2 : (ρ + 1) / ‖v₀‖ ≤ ξ := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    rw [← Submodule.norm_coe, Submodule.coe_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hξ_pos, Submodule.norm_coe]
    linarith [(div_le_iff₀ hv₀_norm_pos).1 h2]
  have hc₅_le : c₅ ≤ (c₄ / 2) * ξ ^ μ := by
    have h2 : (2 * c₅ / c₄) ^ (1 / μ) ≤ ξ :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h2 hμ_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hμ_pos.ne', Real.rpow_one] at hrp
    have hmul : 2 * c₅ ≤ c₄ * ξ ^ μ := by rw [mul_comm c₄]; exact (div_le_iff₀ hc₄_pos).1 hrp
    linarith
  have hc₃_le : c₃ * ξ ^ gEff ≤ (c₄ / 2) * ξ ^ μ := by
    have h2 : (2 * c₃ / c₄) ^ (1 / (μ - gEff)) ≤ ξ :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h2 hμ_sub_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hμ_sub_pos.ne', Real.rpow_one] at hrp
    have hmul : 2 * c₃ ≤ c₄ * ξ ^ (μ - gEff) := by
      rw [mul_comm c₄]; exact (div_le_iff₀ hc₄_pos).1 hrp
    have hpow_ξ : ξ ^ μ = ξ ^ gEff * ξ ^ (μ - gEff) := by rw [← Real.rpow_add hξ_pos]; ring_nf
    calc c₃ * ξ ^ gEff ≤ ((c₄ / 2) * ξ ^ (μ - gEff)) * ξ ^ gEff :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hξ_pos.le _)
      _ = (c₄ / 2) * ξ ^ μ := by rw [hpow_ξ]; ring
  have hmod_le : caputoZeroModular (ξ • v₀).1 ≤ c₃ * ξ ^ gEff := by
    have hup :=
      (caputoZeroModular_bounds_of_one_lt hgMin1 hgMin_eff hsc_eff (ξ • v₀).1 hξ_semi).2
    rw [Submodule.coe_smul, caputoSemiNorm_smul, abs_of_pos hξ_pos,
      Real.mul_rpow hξ_pos.le hs₀_pos.le, mul_comm (ξ ^ gEff)] at hup
    exact hup
  have hint_ge :
      c₄ * ξ ^ μ - c₅ ≤
        ∫ t in Ioc 0 T, potentialOfRHS a t (rep (ξ • v₀) (projIcc 0 T hT.le t)) := by
    have hL43 := integral_potentialOfRHS_smul_ge hα0 hα1 hT (nFunctionOfDensity ϕ) hϕ rfl hsim
      hgMin1 hgMinMax hαg ha har hξ_pos.ne' v₀
    have hrep_smul : ∀ t : ℝ,
        rep (ξ • v₀) (projIcc 0 T hT.le t) = ξ * rep v₀ (projIcc 0 T hT.le t) := fun t ↦ by
      dsimp only [rep]
      rw [← caputoZeroToContinuous_apply, map_smul, caputoZeroToContinuous_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
    simp_rw [hrep_smul]
    dsimp only [c₄, c₅, I_μ, ℓ, rep]
    rw [abs_of_pos hξ_pos] at hL43
    rwa [mul_right_comm (rhsSphereInf a T) (ξ ^ μ)] at hL43
  have he_le : J (ξ • v₀) ≤ 0 := by
    dsimp only [J]; rw [energyFunctional_def]; dsimp only [rep] at hint_ge
    have h1 := sub_le_sub hmod_le hint_ge
    have hc4_half : (c₄ / 2) * ξ ^ μ + (c₄ / 2) * ξ ^ μ = c₄ * ξ ^ μ := by ring
    linarith [hc₃_le, hc₅_le, hc4_half]
  have hmp : TauCeti.HasMountainPassGeometry J (ξ • v₀) ρ β :=
    TauCeti.hasMountainPassGeometry_iff.2 ⟨hρ_pos, hβ_pos, hρ_lt_e,
      (energyFunctional_zero hα0 hα1 hT (nFunctionOfDensity ϕ) hϕ rfl hsim hgMin1 hgMinMax
        hαg a).le,
      he_le, h_sphere⟩
  let instNACG : NormedAddCommGroup (CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT
      (nFunctionOfDensity ϕ)) :=
    { (inferInstance : SeminormedAddCommGroup (CaputoOrliczZeroSpace α T (hα0 := hα0)
        (hα1 := hα1) hT (nFunctionOfDensity ϕ))) with
      eq_of_dist_eq_zero := fun {x y} hxy ↦ by
        rw [dist_eq_norm] at hxy
        have hs0 : caputoSemiNorm (x - y).1 = 0 := le_antisymm
          (hxy ▸ (caputoSemiNorm_equiv_norm hα0 hα1 hT (nFunctionOfDensity ϕ) (x - y)).1)
          (caputoSemiNorm_nonneg _)
        exact sub_eq_zero.1
          (caputoZero_eq_zero_of_caputoSemiNorm_eq_zero hα0 hα1 hT (nFunctionOfDensity ϕ) hs0) }
  obtain ⟨v, hv_ne0, -, hv_val, hv_crit⟩ :=
    @TauCeti.HasMountainPassGeometry.exists_critical_point_of_isPalaisSmale _ instNACG
      inferInstance inferInstance _ _ _ _ hmp hC1 hPS
  have hJ_pos : 0 < J v := hv_val.symm ▸ hmp.mountainPassLevel_pos hC1.continuous
  have hweak :
      IsWeakSolution hα0 hα1 hT (nFunctionOfDensity ϕ) hϕ rfl hsim hgMin1 hgMinMax hαg a v :=
    (isWeakSolution_iff_fderiv_eq_zero hα0 hα1 hT (nFunctionOfDensity ϕ) hϕ rfl hsim
      hgMin1 hgMinMax hαg ha v).2 hv_crit
  exact ⟨v, hv_ne0, hJ_pos, hweak⟩

end MountainPassApplication

section JointWitnessAndErrata

private lemma witness_nFunctionOfDensity (t : ℝ) :
    nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2) t = |t| ^ 3 / 3 + |t| ^ 4 / 4 := by
  rw [nFunctionOfDensity_def]
  have hder : ∀ s ∈ uIcc (0 : ℝ) |t|,
      HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3 + x ^ 4 / 4) (s * (s + s ^ 2)) s := by
    intro s _
    refine (((hasDerivAt_pow 3 s).div_const 3).add
      ((hasDerivAt_pow 4 s).div_const 4)).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ s * (s + s ^ 2)) volume 0 |t| :=
    (continuous_id.mul (continuous_id.add (continuous_pow 2))).intervalIntegrable 0 |t|
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  simpa using h

private lemma witness_isNFunctionDensity : IsNFunctionDensity (fun s : ℝ ↦ s + s ^ 2) := by
  rw [isNFunctionDensity_iff]
  refine ⟨(continuous_id.add (continuous_pow 2)).continuousOn, fun t ht ↦ by positivity,
    fun x hx y hy hxy ↦ ?_, ?_, ?_⟩
  · have hx0 : 0 ≤ x := le_of_lt hx
    exact mul_le_mul hxy (add_le_add hxy (pow_le_pow_left₀ hx0 hxy 2)) (by positivity) hy.le
  · have hc : Continuous (fun t : ℝ ↦ t * (t + t ^ 2)) :=
      continuous_id.mul (continuous_id.add (continuous_pow 2))
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (0 * (0 + 0 ^ 2)) by norm_num]
    exact (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  · refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    dsimp only [id]
    nlinarith

private lemma witness_hasSimonenkoBounds :
    HasSimonenkoBounds (fun s : ℝ ↦ s + s ^ 2)
      (nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2)) 3 4 := by
  rw [hasSimonenkoBounds_iff]
  intro t ht
  rw [witness_nFunctionOfDensity, abs_of_pos ht]
  exact ⟨by linarith [pow_nonneg ht.le 4], by linarith [pow_nonneg ht.le 3]⟩

private lemma witness_convexOn_sqrt :
    ConvexOn ℝ (Ici 0)
      (fun s : ℝ ↦ nFunctionOfDensity (fun t : ℝ ↦ t + t ^ 2) (Real.sqrt s)) := by
  have hc1 : ConvexOn ℝ (Ici 0) (fun s : ℝ ↦ (1 / 3 : ℝ) • s ^ ((3 : ℝ) / 2)) :=
    (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)).smul (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hc2 : ConvexOn ℝ (Ici 0) (fun s : ℝ ↦ (1 / 4 : ℝ) • s ^ 2) :=
    (convexOn_pow 2).smul (by norm_num : (0 : ℝ) ≤ 1 / 4)
  refine (hc1.add hc2).congr fun s hs ↦ ?_
  have hs_nn : 0 ≤ s := hs
  rw [witness_nFunctionOfDensity, abs_of_nonneg (Real.sqrt_nonneg s)]
  have h3 : (Real.sqrt s) ^ 3 = s ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (s ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul hs_nn]
    norm_num
  have h4 : (Real.sqrt s) ^ 4 = s ^ 2 := by
    calc (Real.sqrt s) ^ 4 = ((Real.sqrt s) ^ 2) ^ 2 := by ring
      _ = s ^ 2 := by rw [Real.sq_sqrt hs_nn]
  simp only [Pi.add_apply, smul_eq_mul, h3, h4]
  ring

private lemma witness_delta2 (s : ℝ) (hs : 0 ≤ s) :
    nFunctionOfDensity (fun t : ℝ ↦ t + t ^ 2) (2 * s) ≤
      16 * nFunctionOfDensity (fun t : ℝ ↦ t + t ^ 2) s := by
  rw [witness_nFunctionOfDensity, witness_nFunctionOfDensity, abs_of_nonneg (by positivity),
    abs_of_nonneg hs]
  linarith [pow_nonneg hs 3]

private lemma pow17_potentialOfRHS (c : ℝ → ℝ) (t v : ℝ) :
    potentialOfRHS (fun t x ↦ c t * x ^ 17) t v = c t * v ^ 18 / 18 := by
  rw [potentialOfRHS_def]
  have hder : ∀ x ∈ uIcc (0 : ℝ) v, HasDerivAt (fun y : ℝ ↦ c t * y ^ 18 / 18) (c t * x ^ 17) x :=
    fun x _ ↦ (((hasDerivAt_pow 18 x).const_mul (c t)).div_const 18).congr_deriv (by ring)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((continuous_const.mul (continuous_pow 17)).intervalIntegrable 0 v)

private lemma pow17_hasAR {c : ℝ → ℝ} (hc : ∀ t, 0 < c t) :
    HasAmbrosettiRabinowitzRHS (fun t x ↦ c t * x ^ 17) 1 18 := by
  rw [hasAmbrosettiRabinowitzRHS_def]
  refine ⟨by norm_num, fun t _ v hv ↦ ?_⟩
  rw [pow17_potentialOfRHS]
  have hv18 : 0 < v ^ 18 := by
    rw [show v ^ 18 = (v ^ 9) ^ 2 by ring]; exact sq_pos_iff.2 (pow_ne_zero 9 hv)
  have ht := hc t
  have hmul : 18 * (c t * v ^ 18 / 18) = v * (c t * v ^ 17) := by ring
  exact ⟨by positivity, hmul.le⟩

private lemma exists_witness_unit_caputoZeroSpace
    (hα0 : (0 : ℝ) < 3 / 4) (hα1 : (3 / 4 : ℝ) < 1) (hT : (0 : ℝ) < 1)
    (hG : Fact (IsNFunction (nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2)))) :
    let _ : Fact (IsNFunction (nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2))) := hG
    ∃ w : CaputoOrliczZeroSpace (3 / 4) 1 (hα0 := hα0) (hα1 := hα1) hT
      (nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2)), caputoSemiNorm w.1 = 1 := by
  let _ : Fact (IsNFunction (nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2))) := hG
  have := nontrivial_caputoOrliczZeroSpace hα0 hα1 hT (nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2))
  obtain ⟨w₀, hw₀_ne⟩ := exists_ne (0 : CaputoOrliczZeroSpace (3 / 4) 1 (hα0 := hα0)
    (hα1 := hα1) hT (nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2)))
  have hs₀_pos : 0 < caputoSemiNorm w₀.1 := by
    by_contra! hle
    exact hw₀_ne (caputoZero_eq_zero_of_caputoSemiNorm_eq_zero hα0 hα1 hT _
      (le_antisymm hle (caputoSemiNorm_nonneg w₀.1)))
  refine ⟨(caputoSemiNorm w₀.1)⁻¹ • w₀, ?_⟩
  rw [Submodule.coe_smul, caputoSemiNorm_smul, abs_of_pos (inv_pos.2 hs₀_pos),
    inv_mul_cancel₀ hs₀_pos.ne']

/-- **Joint domain non-vacuity witness for Theorem 4.1**: on $\Lambda = [0, 1]$, $\alpha = 3 / 4$,
$\phi(s) = s + s^2$ ($G(s) = |s|^3/3 + |s|^4/4$ with $g^- = 3 < g^+ = 4$ and $k = 16$), and
$a(t, x) = (1 + t^2) x^{17}$ ($\mu = 18 > 16$), all hypotheses of `exists_nontrivial_weakSolution`
hold simultaneously and produce a genuine nonzero weak solution. -/
theorem exists_joint_domain_witness_bvp :
    let α : ℝ := 3 / 4
    let T : ℝ := 1
    let ϕ : ℝ → ℝ := fun s ↦ s + s ^ 2
    let G : ℝ → ℝ := nFunctionOfDensity ϕ
    let a : ℝ → ℝ → ℝ := fun t x ↦ (1 + t ^ 2) * x ^ 17
    ∃ (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
      (hG : Fact (IsNFunction G)) (hϕ : IsNFunctionDensity ϕ)
      (hsim : HasSimonenkoBounds ϕ G 3 4) (hgMin1 : (1 : ℝ) < 3) (hgMinMax : (3 : ℝ) ≤ 4)
      (hαg : 1 < α * 3),
      (3 : ℝ) < 4 ∧
      ConvexOn ℝ (Ici 0) (fun s : ℝ ↦ G (Real.sqrt s)) ∧
      (0 : ℝ) < 16 ∧
      (∀ s : ℝ, 0 ≤ s → G (2 * s) ≤ 16 * G s) ∧
      ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ) ∧
      HasAmbrosettiRabinowitzRHS a T 18 ∧
      (16 : ℝ) < 18 ∧
      (let _ : Fact (IsNFunction G) := hG
      ∃ v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G,
        v ≠ 0 ∧
        0 < energyFunctional hα0 hα1 hT G hϕ rfl hsim hgMin1 hgMinMax hαg a v ∧
        IsWeakSolution hα0 hα1 hT G hϕ rfl hsim hgMin1 hgMinMax hαg a v) := by
  have hϕ := witness_isNFunctionDensity
  have hG : Fact (IsNFunction (nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2))) := ⟨hϕ.isNFunction⟩
  have ha : Continuous (Function.uncurry (fun t x : ℝ ↦ (1 + t ^ 2) * x ^ 17)) :=
    (continuous_const.add (continuous_fst.pow 2)).mul (continuous_snd.pow 17)
  have har : HasAmbrosettiRabinowitzRHS (fun t x : ℝ ↦ (1 + t ^ 2) * x ^ 17) 1 18 :=
    pow17_hasAR (c := fun t : ℝ ↦ 1 + t ^ 2) (fun _ ↦ by positivity)
  refine ⟨by norm_num, by norm_num, by norm_num, hG, hϕ, witness_hasSimonenkoBounds,
    by norm_num, by norm_num, by norm_num, by norm_num, witness_convexOn_sqrt, by norm_num,
    witness_delta2, ha.continuousOn, har, by norm_num, ?_⟩
  exact exists_nontrivial_weakSolution (by norm_num) (by norm_num) (by norm_num)
    (nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2)) hϕ rfl witness_hasSimonenkoBounds
    (by norm_num) (by norm_num) (by norm_num) witness_convexOn_sqrt (by norm_num)
    witness_delta2 ha.continuousOn har (by norm_num)

/-- **Counterexample to `main.tex` line 679**: on the genuine setup $\alpha = 3 / 4$, $T = 1$,
$\phi(s) = s + s^2$ ($G(s) = |s|^3/3 + |s|^4/4$, $g^- = 3 < g^+ = 4$), $a(t, x) = x^{17}$
($\mu = 18 > 16 = k$), taking $v = 0$ and $u = (1 / 4) \cdot w$ with $[w]_{\mathcal{O}} = 1$
yields $\langle \mathcal{J}'(u) - \mathcal{J}'(v), u - v \rangle \le 1/16 - \int_\Lambda
(a(t, u) - a(t, v))(u - v)\,dt < 1/4 - \int_\Lambda (a(t, u) - a(t, v))(u - v)\,dt$. -/
theorem not_monotone_gap_ge_caputoSemiNorm :
    let α : ℝ := 3 / 4
    let T : ℝ := 1
    let ϕ : ℝ → ℝ := fun s ↦ s + s ^ 2
    let G : ℝ → ℝ := nFunctionOfDensity ϕ
    let a : ℝ → ℝ → ℝ := fun _ x ↦ x ^ 17
    ∃ (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hG : Fact (IsNFunction G))
      (hϕ : IsNFunctionDensity ϕ) (hsim : HasSimonenkoBounds ϕ G 3 4)
      (hgMin1 : (1 : ℝ) < 3) (hgMinMax : (3 : ℝ) ≤ 4) (hαg : 1 < α * 3),
      (3 : ℝ) < 4 ∧
      ConvexOn ℝ (Ici 0) (fun s : ℝ ↦ G (Real.sqrt s)) ∧
      (0 : ℝ) < 16 ∧ (16 : ℝ) < 18 ∧
      (∀ s : ℝ, 0 ≤ s → G (2 * s) ≤ 16 * G s) ∧
      Continuous (Function.uncurry a) ∧ HasAmbrosettiRabinowitzRHS a T 18 ∧
      (let _ : Fact (IsNFunction G) := hG
      ¬ (∀ u v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G,
        caputoSemiNorm (u - v).1 -
          ∫ t in Ioc 0 T,
            (a t (caputoZeroContRep hα0 hα1 hT G
                (hasScalingBounds_nFunction hϕ rfl hsim (zero_lt_one.trans hgMin1) hgMinMax)
                hgMin1 hgMinMax hαg u (projIcc 0 T hT.le t)) -
              a t (caputoZeroContRep hα0 hα1 hT G
                (hasScalingBounds_nFunction hϕ rfl hsim (zero_lt_one.trans hgMin1) hgMinMax)
                hgMin1 hgMinMax hαg v (projIcc 0 T hT.le t))) *
              (caputoZeroContRep hα0 hα1 hT G
                  (hasScalingBounds_nFunction hϕ rfl hsim (zero_lt_one.trans hgMin1) hgMinMax)
                  hgMin1 hgMinMax hαg u (projIcc 0 T hT.le t) -
                caputoZeroContRep hα0 hα1 hT G
                  (hasScalingBounds_nFunction hϕ rfl hsim (zero_lt_one.trans hgMin1) hgMinMax)
                  hgMin1 hgMinMax hαg v (projIcc 0 T hT.le t)) ≤
        fderiv ℝ (energyFunctional hα0 hα1 hT G hϕ rfl hsim hgMin1 hgMinMax hαg a) u (u - v) -
        fderiv ℝ (energyFunctional hα0 hα1 hT G hϕ rfl hsim hgMin1 hgMinMax hαg a) v (u - v))) := by
  have hϕ := witness_isNFunctionDensity
  have hG : Fact (IsNFunction (nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2))) := ⟨hϕ.isNFunction⟩
  have ha : Continuous (Function.uncurry (fun (_ x : ℝ) ↦ x ^ 17)) := continuous_snd.pow 17
  have har : HasAmbrosettiRabinowitzRHS (fun (_ x : ℝ) ↦ x ^ 17) 1 18 := by
    simpa using pow17_hasAR (c := fun _ : ℝ ↦ 1) (fun _ ↦ zero_lt_one)
  refine ⟨by norm_num, by norm_num, by norm_num, hG, hϕ, witness_hasSimonenkoBounds,
    by norm_num, by norm_num, by norm_num, by norm_num, witness_convexOn_sqrt, by norm_num,
    by norm_num, witness_delta2, ha, har, ?_⟩
  intro _ hclaim
  have hα0 : (0 : ℝ) < 3 / 4 := by norm_num
  have hα1 : (3 / 4 : ℝ) < 1 := by norm_num
  have hT : (0 : ℝ) < 1 := by norm_num
  have hsc :=
    hasScalingBounds_nFunction hϕ rfl witness_hasSimonenkoBounds (by norm_num) (by norm_num)
  obtain ⟨w, hw_norm⟩ := exists_witness_unit_caputoZeroSpace hα0 hα1 hT hG
  let u := ((1 : ℝ) / 4) • w
  have hu_semi : caputoSemiNorm u.1 = 1 / 4 := by
    dsimp only [u]
    rw [Submodule.coe_smul, caputoSemiNorm_smul, abs_of_pos (by norm_num), hw_norm, mul_one]
  have hmod_le : caputoZeroModular u.1 ≤ 1 / 64 := by
    have hup := (caputoZeroModular_bounds_of_lt_one (by norm_num : (1 : ℝ) < 3) (by norm_num)
      hsc u.1 (by linarith)).2
    rw [hu_semi] at hup
    linarith [show ((1 : ℝ) / 4) ^ (3 : ℝ) = 1 / 64 by norm_num]
  have hΔ2 : SatisfiesDelta2 (toYoungFunction (nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2))) := by
    rw [satisfiesDelta2_toYoungFunction_iff hϕ.isNFunction]
    refine ⟨16, by norm_num, fun t ↦ ?_⟩
    simpa [witness_nFunctionOfDensity, abs_mul] using witness_delta2 |t| (abs_nonneg t)
  have hmod_bd :
      (∫ t in Ioc 0 1,
        oddNFunctionDeriv (fun s : ℝ ↦ s + s ^ 2)
            ((CaputoOrliczSpace.caputoDeriv u.1 : ℝ → ℝ) t) *
          (CaputoOrliczSpace.caputoDeriv u.1 : ℝ → ℝ) t) ≤
      4 * caputoZeroModular u.1 := by
    have h_int_lhs : IntegrableOn (fun t : ℝ ↦
        oddNFunctionDeriv (fun s : ℝ ↦ s + s ^ 2)
            ((CaputoOrliczSpace.caputoDeriv u.1 : ℝ → ℝ) t) *
          (CaputoOrliczSpace.caputoDeriv u.1 : ℝ → ℝ) t) (Ioc 0 1) volume :=
      integrable_deriv_mul_caputoDeriv hϕ rfl witness_hasSimonenkoBounds (by norm_num)
        (by norm_num) (CaputoOrliczSpace.caputoDeriv u.1) (CaputoOrliczSpace.caputoDeriv u.1)
    have h_int_rhs : IntegrableOn (fun t : ℝ ↦
        4 * nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2)
          |(CaputoOrliczSpace.caputoDeriv u.1 : ℝ → ℝ) t|) (Ioc 0 1) volume := by
      have hi :=
        (integrable_nFunction_of_orlicz hΔ2 (CaputoOrliczSpace.caputoDeriv u.1)).const_mul 4
      rw [IntegrableOn, ← intervalMeasure_def 1]
      exact hi.congr (Eventually.of_forall fun t ↦ by simp [Real.norm_eq_abs])
    have hpt : ∀ t : ℝ,
        oddNFunctionDeriv (fun s : ℝ ↦ s + s ^ 2) t * t ≤
          4 * nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2) |t| := fun t ↦ by
      rw [oddNFunctionDeriv_def, witness_nFunctionOfDensity, abs_abs]
      have h1 : t * (|t| + |t| ^ 2) * t = |t| ^ 3 + |t| ^ 4 := by
        calc t * (|t| + |t| ^ 2) * t = t ^ 2 * (|t| + |t| ^ 2) := by ring
          _ = |t| ^ 2 * (|t| + |t| ^ 2) := by rw [sq_abs]
          _ = |t| ^ 3 + |t| ^ 4 := by ring
      rw [h1]
      linarith [pow_nonneg (abs_nonneg t) 3]
    rw [caputoZeroModular_def, ← integral_const_mul]
    exact setIntegral_mono_on h_int_lhs h_int_rhs measurableSet_Ioc fun t _ ↦ hpt _
  let rep := caputoZeroContRep hα0 hα1 hT (nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2)) hsc
    (by norm_num) (by norm_num) (by norm_num)
  let J := energyFunctional hα0 hα1 hT (nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2)) hϕ rfl
    witness_hasSimonenkoBounds (by norm_num) (by norm_num) (by norm_num) (fun (_ x : ℝ) ↦ x ^ 17)
  have hrep_zero : ∀ t : ℝ, rep 0 (projIcc 0 1 hT.le t) = 0 := fun t ↦ by
    have hmap : rep 0 = 0 := by dsimp only [rep]; rw [← caputoZeroToContinuous_apply, map_zero]
    rw [hmap]; rfl
  have hfd_zero : fderiv ℝ J 0 u = 0 := by
    dsimp only [J]
    rw [fderiv_energyFunctional_apply hα0 hα1 hT _ hϕ rfl witness_hasSimonenkoBounds
      (by norm_num) (by norm_num) (by norm_num) ha.continuousOn]
    have hder0 :
        ((CaputoOrliczSpace.caputoDeriv (0 : CaputoOrliczZeroSpace (3 / 4) 1
          (hα0 := hα0) (hα1 := hα1) hT (nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2))).1 :
            ℝ → ℝ)) =ᵐ[volume.restrict (Ioc 0 1)] 0 := by
      rw [Submodule.coe_zero, CaputoOrliczSpace.caputoDeriv_zero]; exact OrliczSpace.coeFn_zero
    have h1 : (∫ t in Ioc 0 1,
        oddNFunctionDeriv (fun s : ℝ ↦ s + s ^ 2)
          ((CaputoOrliczSpace.caputoDeriv (0 : CaputoOrliczZeroSpace (3 / 4) 1
            (hα0 := hα0) (hα1 := hα1) hT (nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2))).1 :
              ℝ → ℝ) t) *
          (CaputoOrliczSpace.caputoDeriv u.1 : ℝ → ℝ) t) = 0 := by
      refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (by simp)
      filter_upwards [hder0] with t ht
      rw [ht, Pi.zero_apply, oddNFunctionDeriv_zero, zero_mul]
    have h2 : (∫ t in Ioc 0 1,
        (fun (_ x : ℝ) ↦ x ^ 17) t (rep 0 (projIcc 0 1 hT.le t)) *
          rep u (projIcc 0 1 hT.le t)) = 0 := by simp [hrep_zero]
    rw [h1, h2, sub_self]
  have hspec := hclaim u 0
  rw [sub_zero, hfd_zero, sub_zero] at hspec
  have hfd_u : fderiv ℝ J u u =
      (∫ t in Ioc 0 1,
        oddNFunctionDeriv (fun s : ℝ ↦ s + s ^ 2)
            ((CaputoOrliczSpace.caputoDeriv u.1 : ℝ → ℝ) t) *
          (CaputoOrliczSpace.caputoDeriv u.1 : ℝ → ℝ) t) -
        ∫ t in Ioc 0 1, (rep u (projIcc 0 1 hT.le t)) ^ 17 * rep u (projIcc 0 1 hT.le t) := by
    dsimp only [J]
    rw [fderiv_energyFunctional_apply hα0 hα1 hT _ hϕ rfl witness_hasSimonenkoBounds
      (by norm_num) (by norm_num) (by norm_num) ha.continuousOn]
  have hrhs_eq :
      (∫ t in Ioc 0 1,
        ((rep u (projIcc 0 1 hT.le t)) ^ 17 - (rep 0 (projIcc 0 1 hT.le t)) ^ 17) *
          (rep u (projIcc 0 1 hT.le t) - rep 0 (projIcc 0 1 hT.le t))) =
      ∫ t in Ioc 0 1, (rep u (projIcc 0 1 hT.le t)) ^ 17 * rep u (projIcc 0 1 hT.le t) := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [hrep_zero, sub_zero]; norm_num
  change caputoSemiNorm u.1 - _ ≤ _ at hspec
  rw [hu_semi, hrhs_eq, hfd_u] at hspec
  linarith

/-- **Counterexample to `main.tex` line 709**: on the same genuine setup $\alpha = 3 / 4$, $T = 1$,
$\phi(s) = s + s^2$ ($G(s) = |s|^3/3 + |s|^4/4$, $g^- = 3 < g^+ = 4$), $a(t, x) = x^{17}$
($\mu = 18 > 16 = k$), taking $\xi = 2$ and $v \in \mathcal{O}_0^{\alpha, G}$ with
$[v]_{\mathcal{O}} = 2$ violates both $\mathcal{J}(\xi v) \le \xi [v]_{\mathcal{O}}^{g^-} -
\int_\Lambda A(t, \xi v)\,dt$ and $\mathcal{J}(\xi v) \le \xi [v]_{\mathcal{O}}^{g^+} -
\int_\Lambda A(t, \xi v)\,dt$ ($64 > 32 \ge 16$). -/
theorem not_energyFunctional_smul_linear_bound :
    let α : ℝ := 3 / 4
    let T : ℝ := 1
    let ϕ : ℝ → ℝ := fun s ↦ s + s ^ 2
    let G : ℝ → ℝ := nFunctionOfDensity ϕ
    let a : ℝ → ℝ → ℝ := fun _ x ↦ x ^ 17
    ∃ (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
      (hG : Fact (IsNFunction G)) (hϕ : IsNFunctionDensity ϕ)
      (hsim : HasSimonenkoBounds ϕ G 3 4) (hgMin1 : (1 : ℝ) < 3)
      (hgMinMax : (3 : ℝ) ≤ 4) (hαg : 1 < α * 3),
      (3 : ℝ) < 4 ∧
      (let _ : Fact (IsNFunction G) := hG
      ¬ (∀ (ξ : ℝ) (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G),
        0 < ξ → 1 < caputoSemiNorm v.1 →
          energyFunctional hα0 hα1 hT G hϕ rfl hsim hgMin1 hgMinMax hαg a (ξ • v) ≤
            ξ * (caputoSemiNorm v.1) ^ 3 -
              ∫ t in Ioc 0 T,
                potentialOfRHS a t
                  (ξ * caputoZeroContRep hα0 hα1 hT G
                    (hasScalingBounds_nFunction hϕ rfl hsim (zero_lt_one.trans hgMin1) hgMinMax)
                    hgMin1 hgMinMax hαg v (projIcc 0 T hT.le t)) ∨
          energyFunctional hα0 hα1 hT G hϕ rfl hsim hgMin1 hgMinMax hαg a (ξ • v) ≤
            ξ * (caputoSemiNorm v.1) ^ 4 -
              ∫ t in Ioc 0 T,
                potentialOfRHS a t
                  (ξ * caputoZeroContRep hα0 hα1 hT G
                    (hasScalingBounds_nFunction hϕ rfl hsim (zero_lt_one.trans hgMin1) hgMinMax)
                    hgMin1 hgMinMax hαg v (projIcc 0 T hT.le t)))) ∧
      ConvexOn ℝ (Ici 0) (fun s : ℝ ↦ G (Real.sqrt s)) ∧
      (∀ s : ℝ, 0 ≤ s → G (2 * s) ≤ 16 * G s) ∧
      Continuous (Function.uncurry a) ∧ HasAmbrosettiRabinowitzRHS a T 18 ∧
      (0 : ℝ) < 16 ∧ (16 : ℝ) < 18 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨witness_isNFunctionDensity.isNFunction⟩,
    witness_isNFunctionDensity, witness_hasSimonenkoBounds, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, witness_convexOn_sqrt, witness_delta2, continuous_snd.pow 17,
    by simpa using pow17_hasAR (c := fun _ : ℝ ↦ 1) (fun _ ↦ zero_lt_one),
    by norm_num, by norm_num⟩
  intro _ hclaim
  have hα0 : (0 : ℝ) < 3 / 4 := by norm_num
  have hα1 : (3 / 4 : ℝ) < 1 := by norm_num
  have hT : (0 : ℝ) < 1 := by norm_num
  have hsc := hasScalingBounds_nFunction witness_isNFunctionDensity rfl witness_hasSimonenkoBounds
    (by norm_num) (by norm_num)
  obtain ⟨w, hw_norm⟩ := exists_witness_unit_caputoZeroSpace hα0 hα1 hT
    ⟨witness_isNFunctionDensity.isNFunction⟩
  let v := (2 : ℝ) • w
  have hv_semi : caputoSemiNorm v.1 = 2 := by
    dsimp only [v]
    rw [Submodule.coe_smul, caputoSemiNorm_smul, abs_of_pos zero_lt_two, hw_norm, mul_one]
  have h2v_semi : caputoSemiNorm ((2 : ℝ) • v).1 = 4 := by
    rw [Submodule.coe_smul, caputoSemiNorm_smul, abs_of_pos zero_lt_two, hv_semi]; norm_num
  have hmod_ge : 64 ≤ caputoZeroModular ((2 : ℝ) • v).1 := by
    have hlo := (caputoZeroModular_bounds_of_one_lt
      (by norm_num : (1 : ℝ) < 3) (by norm_num) hsc ((2 : ℝ) • v).1
      (by rw [h2v_semi]; norm_num)).1
    rw [h2v_semi] at hlo
    linarith [show (4 : ℝ) ^ (3 : ℝ) = 64 by norm_num]
  have hspec := hclaim 2 v zero_lt_two (by rw [hv_semi]; norm_num)
  rw [energyFunctional_def] at hspec
  have hrep_smul : ∀ t : ℝ,
      caputoZeroContRep hα0 hα1 hT (nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2))
        hsc (by norm_num) (by norm_num) (by norm_num) ((2 : ℝ) • v) (projIcc 0 1 hT.le t) =
      2 * caputoZeroContRep hα0 hα1 hT (nFunctionOfDensity (fun s : ℝ ↦ s + s ^ 2))
        hsc (by norm_num) (by norm_num) (by norm_num) v (projIcc 0 1 hT.le t) := fun t ↦ by
    rw [← caputoZeroToContinuous_apply, map_smul, caputoZeroToContinuous_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
  simp_rw [hrep_smul] at hspec
  rw [hv_semi] at hspec
  rcases hspec with h3 | h4 <;> linarith

end JointWitnessAndErrata

end Papers.arxiv_2408_01842
