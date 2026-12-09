module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrique Vitório,
   "The Spectral Flow of a Restriction to a Subspace and the Maslov Indices in a
   Symplectic Reduction", arXiv:2410.06930 (2026-06-24),
   https://arxiv.org/abs/2410.06930. Original paper copyright (c) 2024-2026
   Henrique Vitório, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2410_06930.Prerequisites.Analysis.Spectral.SpectralFlow.FredholmMaslov
public import Papers.arxiv_2410_06930.LpModels
public import Papers.arxiv_2410_06930.MaslovReductionTheorem
public import Papers.arxiv_2410_06930.SymplecticReduction

import Mathlib.Topology.Bases
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Infinite-Dimensional Non-Vacuity Witness and Literal Item 3 Counterexample

Constructs an explicit strongly indefinite separable infinite-dimensional witness on
`E = WithLp 2 (ℓ²(ℕ) × ℓ²(ℕ))` with the standard symplectic form `stdSymplecticForm`, the
horizontal Lagrangian `L₀ = stdHorizontalLagrangian`, the Fredholm crossing path
`ℓ = lpCrossingLagrangian 1` on `[-1, 1]`, and the closed finite-codimensional coisotropic
hyperplane `W = lpZeroFstHyperplane = {(x₁, x₂) | x₁(0) = 0}`:

* `maslov_reduction_lp_witness`: verifies that every hypothesis of Theorem 1.2
  (`maslovIndex_sub_reduction_eq`) is jointly inhabited on genuine infinite-dimensional `E` and
  computes both sides explicitly (`1 - 0 = 1 - 0 + 0 - 0 - 0 + 0`).
* `maslov_reduction_literal_item3_counterexample`: on the exact same valid configuration, exhibits
  the literal Item 3 expression `ω((π|_{E_t})⁻¹ u, v)` (from `thmreduction` Item 3 of
  `arXiv:2410.06930`, where `E_t ⊆ L₀` makes `π|_{E_t}` the identity and `q_t^{lit} = 0`),
  yielding `1 ≠ 0` when `(π|_{\tilde{E}_t})⁻¹` is written as `(π|_{E_t})⁻¹`.

## Main declarations

* `lpZeroFstHyperplane`, `isClosed_lpZeroFstHyperplane`, `cofg_lpZeroFstHyperplane`,
  `orthogonal_lpZeroFstHyperplane`, `isCoisotropic_lpZeroFstHyperplane`:
  codimension-`1` closed coisotropic subspace on `ℓ²(ℕ) ⊕₂ ℓ²(ℕ)`.
* `disjoint_stdHorizontalLagrangian_orthogonal_lpZeroFst`,
  `disjoint_lpCrossingLagrangian_orthogonal_lpZeroFst`: disjointness from `W^{⊥_ω}`.
* `maslov_reduction_lp_witness`: joint non-vacuity and numerical verification of Theorem 1.2.
* `literalEndpointProjEquiv`, `literalItem3Form`, `literalItem3Form_eq_zero`,
  `maslov_reduction_literal_item3_counterexample`: compiling counterexample documenting the
  `thmreduction` Item 3 domain typo `(π|_{E_t})⁻¹` vs `(π|_{\tilde{E}_t})⁻¹`.

## Source correspondence

Supports `thmreduction` / `eq3` in
`Spectralflow_Maslovreduction.tex`.

## Formalization Notes

Documents and refutes the literal `thmreduction` Item 3 formula
`q_t[u, v] = ω((π|_{E_t})⁻¹ u, v)` in `arXiv:2410.06930` via
`maslov_reduction_literal_item3_counterexample`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2410_06930

open Module Submodule Topology TopologicalSpace ContinuousLinearMap SpectralFlow
open scoped InnerProductSpace Papers.arxiv_2410_06930

section LpCoisotropicHyperplane

private abbrev lpReal : Type := lp (fun _ : ℕ ↦ ℝ) 2

private abbrev lpProdReal : Type := WithLp 2 (lpReal × lpReal)

private def e0Lp : lpReal := lp.single 2 0 (1 : ℝ)

private def u0Lp : lpProdReal := WithLp.toLp 2 (e0Lp, (0 : lpReal))

private def v0Lp : lpProdReal := WithLp.toLp 2 ((0 : lpReal), e0Lp)

private lemma inner_e0Lp_right (x : lpReal) : ⟪e0Lp, x⟫_ℝ = x 0 := by
  dsimp only [e0Lp]
  rw [lp.inner_single_left, RCLike.inner_apply, conj_trivial, mul_one]

private lemma e0Lp_ne_zero : e0Lp ≠ 0 := fun h ↦ by
  have h0 : e0Lp 0 = (0 : lpReal) 0 := congrArg (fun z : lpReal ↦ z 0) h
  dsimp only [e0Lp] at h0
  rw [lp.single_apply, Pi.single_eq_same] at h0
  exact one_ne_zero h0

private lemma u0Lp_ne_zero : u0Lp ≠ 0 := fun h ↦
  e0Lp_ne_zero (congrArg WithLp.fst h)

/-- Closed codimension-`1` coisotropic hyperplane `{(x₁, x₂) ∈ ℓ²(ℕ) ⊕₂ ℓ²(ℕ) | x₁(0) = 0}`. -/
def lpZeroFstHyperplane :
    Submodule ℝ (WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2)) :=
  (ℝ ∙ (WithLp.toLp 2 ((lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2),
    (0 : lp (fun _ : ℕ ↦ ℝ) 2)) :
      WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2)))ᗮ

@[simp] theorem mem_lpZeroFstHyperplane_iff
    (x : WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2)) :
    x ∈ lpZeroFstHyperplane ↔ WithLp.fst x 0 = 0 := by
  rw [lpZeroFstHyperplane, Submodule.mem_orthogonal_singleton_iff_inner_right,
    WithLp.prod_inner_apply]
  change ⟪e0Lp, WithLp.fst x⟫_ℝ + ⟪(0 : lpReal), WithLp.snd x⟫_ℝ = 0 ↔ _
  rw [inner_zero_left, add_zero, inner_e0Lp_right]

/-- `lpZeroFstHyperplane` is closed in `ℓ²(ℕ) ⊕₂ ℓ²(ℕ)`. -/
theorem isClosed_lpZeroFstHyperplane :
    IsClosed (lpZeroFstHyperplane :
      Set (WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2))) :=
  Submodule.isClosed_orthogonal _

/-- `lpZeroFstHyperplane` has finite codimension (`1`) in `ℓ²(ℕ) ⊕₂ ℓ²(ℕ)`. -/
theorem cofg_lpZeroFstHyperplane : lpZeroFstHyperplane.CoFG := by
  have : CompleteSpace lpZeroFstHyperplane := isClosed_lpZeroFstHyperplane.completeSpace_coe
  have heq : (lpProdReal ⧸ lpZeroFstHyperplane) ≃ₗ[ℝ]
      ↥(ℝ ∙ (WithLp.toLp 2 ((lp.single 2 0 (1 : ℝ) : lpReal), (0 : lpReal)) : lpProdReal)) :=
    lpZeroFstHyperplane.quotientEquivOrthogonal.toLinearEquiv.trans
      (LinearEquiv.ofEq _ _ (by rw [lpZeroFstHyperplane, Submodule.orthogonal_orthogonal]))
  exact heq.symm.finiteDimensional

/-- The symplectic orthogonal of `lpZeroFstHyperplane` under `stdSymplecticForm` is the line
spanned by `(0, e₀)`. -/
theorem orthogonal_lpZeroFstHyperplane :
    stdSymplecticForm.toSymplecticForm.orthogonal lpZeroFstHyperplane =
      Submodule.span ℝ
        {(WithLp.toLp 2 ((0 : lp (fun _ : ℕ ↦ ℝ) 2),
          (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) :
            WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2))} := by
  change stdSymplecticForm.toSymplecticForm.orthogonal lpZeroFstHyperplane = Submodule.span ℝ {v0Lp}
  ext z
  rw [TauCeti.SymplecticForm.mem_orthogonal_iff, Submodule.mem_span_singleton]
  refine ⟨fun hz ↦ ⟨WithLp.snd z 0, ?_⟩, fun ⟨c, hc⟩ y hy ↦ ?_⟩
  · have hfst0 : WithLp.fst z = 0 := by
      have h0 := hz (WithLp.toLp 2 ((0 : lpReal), WithLp.fst z))
        ((mem_lpZeroFstHyperplane_iff _).mpr rfl)
      simp only [ContinuousSymplecticForm.coe_toSymplecticForm, stdSymplecticForm_apply,
        WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_left, sub_zero, inner_self_eq_zero] at h0
      exact h0
    apply (WithLp.equiv 2 (lpReal × lpReal)).injective
    refine Prod.ext ?_ ?_
    · change WithLp.snd z 0 • (0 : lpReal) = WithLp.fst z
      rw [smul_zero, hfst0]
    · apply lp.ext; ext n
      change (WithLp.snd z 0 • e0Lp) n = WithLp.snd z n
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hn : n = 0
      · subst hn; dsimp only [e0Lp]; rw [lp.single_apply, Pi.single_eq_same, mul_one]
      · have hyn : (WithLp.toLp 2 ((lp.single 2 n (1 : ℝ) : lpReal), (0 : lpReal)) : lpProdReal) ∈
            lpZeroFstHyperplane := by
          rw [mem_lpZeroFstHyperplane_iff, WithLp.toLp_fst, lp.single_apply,
            Pi.single_eq_of_ne (Ne.symm hn)]
        have h0 := hz _ hyn
        simp only [ContinuousSymplecticForm.coe_toSymplecticForm, stdSymplecticForm_apply,
          WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_left, zero_sub, neg_eq_zero,
          lp.inner_single_left, RCLike.inner_apply, conj_trivial, mul_one] at h0
        dsimp only [e0Lp]
        rw [lp.single_apply, Pi.single_eq_of_ne hn, mul_zero, h0]
  · subst hc
    rw [ContinuousSymplecticForm.coe_toSymplecticForm, stdSymplecticForm_apply]
    change ⟪WithLp.snd y, WithLp.fst (c • v0Lp)⟫_ℝ -
      ⟪WithLp.fst y, WithLp.snd (c • v0Lp)⟫_ℝ = 0
    have hfst : WithLp.fst (c • v0Lp) = 0 := by simp [v0Lp]
    have hsnd : WithLp.snd (c • v0Lp) = c • e0Lp := by simp [v0Lp]
    rw [hfst, hsnd, inner_zero_right, zero_sub, neg_eq_zero, real_inner_smul_right,
      real_inner_comm, inner_e0Lp_right, (mem_lpZeroFstHyperplane_iff y).mp hy, mul_zero]

/-- `lpZeroFstHyperplane` is coisotropic for `stdSymplecticForm`. -/
theorem isCoisotropic_lpZeroFstHyperplane :
    stdSymplecticForm.toSymplecticForm.IsCoisotropic lpZeroFstHyperplane := by
  rw [TauCeti.SymplecticForm.isCoisotropic_iff_le, orthogonal_lpZeroFstHyperplane,
    Submodule.span_singleton_le_iff_mem, mem_lpZeroFstHyperplane_iff, WithLp.toLp_fst]
  rfl

/-- `stdHorizontalLagrangian` has trivial intersection with `lpZeroFstHyperplane^{⊥_ω}`. -/
theorem disjoint_stdHorizontalLagrangian_orthogonal_lpZeroFst :
    Disjoint stdHorizontalLagrangian.1
      (stdSymplecticForm.toSymplecticForm.orthogonal lpZeroFstHyperplane) := by
  rw [orthogonal_lpZeroFstHyperplane, Submodule.disjoint_def]
  intro x hxL₀ hxU
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxU
  rw [stdHorizontalLagrangian_coe, LinearMap.mem_ker] at hxL₀
  change WithLp.snd (c • v0Lp) = 0 at hxL₀
  have hc0 : c • e0Lp = 0 := by simpa [v0Lp] using hxL₀
  rcases smul_eq_zero.mp hc0 with rfl | h0
  · rw [zero_smul]
  · exact absurd h0 e0Lp_ne_zero

/-- For every `s : ℝ`, `lpCrossingLagrangian 1 s` is disjoint from
`lpZeroFstHyperplane^{⊥_ω}`. -/
theorem disjoint_lpCrossingLagrangian_orthogonal_lpZeroFst (s : ℝ) :
    Disjoint (lpCrossingLagrangian 1 s).1.1
      (stdSymplecticForm.toSymplecticForm.orthogonal lpZeroFstHyperplane) := by
  rw [orthogonal_lpZeroFstHyperplane, Submodule.disjoint_def]
  intro x hxℓ hxU
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxU
  rw [mem_lpCrossingLagrangian_iff] at hxℓ
  change lpCrossingPath 1 s (WithLp.fst (c • v0Lp)) = WithLp.snd (c • v0Lp) at hxℓ
  have hfst : WithLp.fst (c • v0Lp) = 0 := by simp [v0Lp]
  have hsnd : WithLp.snd (c • v0Lp) = c • e0Lp := by simp [v0Lp]
  rw [hfst, hsnd, map_zero] at hxℓ
  rcases smul_eq_zero.mp hxℓ.symm with rfl | h0
  · rw [zero_smul]
  · exact absurd h0 e0Lp_ne_zero

end LpCoisotropicHyperplane

section WitnessComputation

private lemma lpCrossingPath_eq_zero_of_mem_hyperplane (s : ℝ)
    {x : lpProdReal} (hx : x ∈ lpZeroFstHyperplane) :
    lpCrossingPath 1 s (WithLp.fst x) = lpCrossingPath 1 0 (WithLp.fst x) := by
  apply lp.ext; ext n
  rw [lpCrossingPath_apply, lpCrossingPath_apply, lpCrossingSeq_def, lpCrossingSeq_def]
  by_cases hn : n = 0
  · subst hn
    have h0 : WithLp.fst x 0 = 0 := (mem_lpZeroFstHyperplane_iff x).mp hx
    simp [h0]
  · have hn1 : ¬ (n < 1) := by omega
    simp [hn1]

private lemma reductionPath_lpCrossing_const :
    let ℓbar := reductionPath stdSymplecticForm lpZeroFstHyperplane isClosed_lpZeroFstHyperplane
      cofg_lpZeroFstHyperplane isCoisotropic_lpZeroFstHyperplane stdHorizontalLagrangian
      disjoint_stdHorizontalLagrangian_orthogonal_lpZeroFst (lpCrossingLagrangian 1) (-1) 1
      (by norm_num) (fun s _ ↦ disjoint_lpCrossingLagrangian_orthogonal_lpZeroFst s)
    ℓbar = fun _ ↦ ℓbar 0 := by
  intro ℓbar
  have hsub (s : ℝ) :
      reductionLagSubmodule stdSymplecticForm lpZeroFstHyperplane (lpCrossingLagrangian 1 s).1.1 =
        reductionLagSubmodule stdSymplecticForm lpZeroFstHyperplane
          (lpCrossingLagrangian 1 0).1.1 := by
    ext y
    rw [mem_reductionLagSubmodule_iff, mem_reductionLagSubmodule_iff]
    constructor <;> rintro ⟨x, ⟨hxℓ, hxW⟩, hqx⟩ <;> refine ⟨x, ⟨?_, hxW⟩, hqx⟩
    · exact (mem_lpCrossingLagrangian_iff 1 0 x).mpr
        ((lpCrossingPath_eq_zero_of_mem_hyperplane s hxW).symm.trans
          ((mem_lpCrossingLagrangian_iff 1 s x).mp hxℓ))
    · exact (mem_lpCrossingLagrangian_iff 1 s x).mpr
        ((lpCrossingPath_eq_zero_of_mem_hyperplane s hxW).trans
          ((mem_lpCrossingLagrangian_iff 1 0 x).mp hxℓ))
  funext t
  apply Subtype.ext
  apply HilbertableLagrangianGrassmannian.ext
  rw [coe_reductionPath, coe_reductionPath, coe_reductionLag, coe_reductionLag,
    hsub (Set.projIcc (-1) 1 (by norm_num) t).1,
    hsub (Set.projIcc (-1) 1 (by norm_num) 0).1]

private lemma u0Lp_mem_stdHorizontal : u0Lp ∈ stdHorizontalLagrangian.1 := by
  rw [stdHorizontalLagrangian_coe, LinearMap.mem_ker]; rfl

private lemma reducedEndpointSubspace_lpCrossing (s : ℝ) :
    reducedEndpointSubspace stdSymplecticForm lpZeroFstHyperplane isClosed_lpZeroFstHyperplane
      cofg_lpZeroFstHyperplane stdHorizontalLagrangian
      disjoint_stdHorizontalLagrangian_orthogonal_lpZeroFst (lpCrossingLagrangian 1 s).1.1 =
      Submodule.span ℝ {⟨u0Lp, u0Lp_mem_stdHorizontal⟩} := by
  ext x
  rw [mem_reducedEndpointSubspace_iff, orthogonal_lpZeroFstHyperplane, Submodule.mem_span_singleton]
  refine ⟨fun ⟨w, hwU, hxwℓ⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hwU
    rw [mem_lpCrossingLagrangian_iff] at hxwℓ
    change lpCrossingPath 1 s (WithLp.fst ((x : lpProdReal) + c • v0Lp)) =
      WithLp.snd ((x : lpProdReal) + c • v0Lp) at hxwℓ
    have hx_snd : WithLp.snd (x : lpProdReal) = 0 := by
      have h : (x : lpProdReal) ∈
          (WithLp.sndL 2 ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)).ker := x.2
      exact LinearMap.mem_ker.mp h
    have hfst : WithLp.fst ((x : lpProdReal) + c • v0Lp) = WithLp.fst (x : lpProdReal) := by
      simp [v0Lp]
    have hsnd : WithLp.snd ((x : lpProdReal) + c • v0Lp) = c • e0Lp := by
      simp [v0Lp, hx_snd]
    rw [hfst, hsnd] at hxwℓ
    refine ⟨WithLp.fst (x : lpProdReal) 0, Subtype.ext ?_⟩
    apply (WithLp.equiv 2 (lpReal × lpReal)).injective
    refine Prod.ext ?_ ?_
    · apply lp.ext; ext n
      change (WithLp.fst (x : lpProdReal) 0 • e0Lp) n = WithLp.fst (x : lpProdReal) n
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hn : n = 0
      · subst hn; dsimp only [e0Lp]; rw [lp.single_apply, Pi.single_eq_same, mul_one]
      · have hcoord := congrArg (fun z : lpReal ↦ z n) hxwℓ
        rw [lpCrossingPath_apply, lpCrossingSeq_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          at hcoord
        have hn1 : ¬ (n < 1) := by omega
        have hseq_ne : (if Even (n - 1) then (1 : ℝ) else -1) ≠ 0 := by
          split_ifs <;> norm_num
        rw [show (if n < 1 then s else if Even (n - 1) then 1 else -1) =
            if Even (n - 1) then 1 else -1 by simp [hn1]] at hcoord
        change WithLp.fst (x : lpProdReal) 0 * (e0Lp : lpReal) n = WithLp.fst (x : lpProdReal) n
        have he0n : (e0Lp : lpReal) n = 0 := by
          dsimp only [e0Lp]; rw [lp.single_apply, Pi.single_eq_of_ne hn]
        rw [he0n, mul_zero] at hcoord ⊢
        exact ((mul_eq_zero.mp hcoord).resolve_left hseq_ne).symm
    · change (WithLp.fst (x : lpProdReal) 0 • (0 : lpReal)) = WithLp.snd (x : lpProdReal)
      rw [smul_zero, hx_snd]
  · refine ⟨(c * s) • v0Lp, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    rw [← hc, mem_lpCrossingLagrangian_iff]
    apply lp.ext; ext n
    rw [lpCrossingPath_apply, lpCrossingSeq_def]
    change (if n < 1 then s else if Even (n - 1) then 1 else -1) *
        WithLp.fst (c • u0Lp + (c * s) • v0Lp) n =
      WithLp.snd (c • u0Lp + (c * s) • v0Lp) n
    have hfst : WithLp.fst (c • u0Lp + (c * s) • v0Lp) = c • e0Lp := by simp [u0Lp, v0Lp]
    have hsnd : WithLp.snd (c • u0Lp + (c * s) • v0Lp) = (c * s) • e0Lp := by
      simp [u0Lp, v0Lp]
    rw [hfst, hsnd, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    by_cases hn : n = 0
    · subst hn; dsimp only [e0Lp]; simp [lp.single_apply]; ring
    · have hn1 : ¬ (n < 1) := by omega
      dsimp only [e0Lp]; simp [hn1, lp.single_apply, hn]

private lemma reducedEndpointForm_lpCrossing_apply {s : ℝ}
    (hDisj : Disjoint (lpCrossingLagrangian 1 s).1.1
      (stdSymplecticForm.toSymplecticForm.orthogonal lpZeroFstHyperplane))
    (u₀' : reducedEndpointSubspace stdSymplecticForm lpZeroFstHyperplane
      isClosed_lpZeroFstHyperplane cofg_lpZeroFstHyperplane stdHorizontalLagrangian
      disjoint_stdHorizontalLagrangian_orthogonal_lpZeroFst (lpCrossingLagrangian 1 s).1.1)
    (hu₀' : (u₀'.1 : lpProdReal) = u0Lp) (c₀ c₁ : ℝ) :
    reducedEndpointForm stdSymplecticForm lpZeroFstHyperplane isClosed_lpZeroFstHyperplane
      cofg_lpZeroFstHyperplane stdHorizontalLagrangian
      disjoint_stdHorizontalLagrangian_orthogonal_lpZeroFst hDisj (c₀ • u₀') (c₁ • u₀') =
      s * c₀ * c₁ := by
  have hwU :
      (c₀ * s) • v0Lp ∈ stdSymplecticForm.toSymplecticForm.orthogonal lpZeroFstHyperplane := by
    rw [orthogonal_lpZeroFstHyperplane]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hmem : ((c₀ • u₀').1 : lpProdReal) + (c₀ * s) • v0Lp ∈
      (lpCrossingLagrangian 1 s).1.1 := by
    rw [mem_lpCrossingLagrangian_iff]
    apply lp.ext; ext n
    rw [lpCrossingPath_apply, lpCrossingSeq_def]
    have hfst : WithLp.fst (((c₀ • u₀').1 : lpProdReal) + (c₀ * s) • v0Lp) = c₀ • e0Lp := by
      change WithLp.fst (c₀ • (u₀'.1 : lpProdReal) + (c₀ * s) • v0Lp) = _
      rw [hu₀']; simp [u0Lp, v0Lp]
    have hsnd : WithLp.snd (((c₀ • u₀').1 : lpProdReal) + (c₀ * s) • v0Lp) = (c₀ * s) • e0Lp := by
      change WithLp.snd (c₀ • (u₀'.1 : lpProdReal) + (c₀ * s) • v0Lp) = _
      rw [hu₀']; simp [u0Lp, v0Lp]
    rw [hfst, hsnd, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    by_cases hn : n = 0
    · subst hn; dsimp only [e0Lp]; simp [lp.single_apply]; ring
    · have hn1 : ¬ (n < 1) := by omega
      dsimp only [e0Lp]; simp [hn1, lp.single_apply, hn]
  rw [reducedEndpointForm_apply _ _ _ _ _ _ _ (c₀ • u₀') (c₁ • u₀') hwU hmem,
    stdSymplecticForm_apply]
  have hfst1 : WithLp.fst (((c₀ • u₀').1 : lpProdReal) + (c₀ * s) • v0Lp) = c₀ • e0Lp := by
    change WithLp.fst (c₀ • (u₀'.1 : lpProdReal) + (c₀ * s) • v0Lp) = _
    rw [hu₀']; simp [u0Lp, v0Lp]
  have hsnd1 : WithLp.snd (((c₀ • u₀').1 : lpProdReal) + (c₀ * s) • v0Lp) = (c₀ * s) • e0Lp := by
    change WithLp.snd (c₀ • (u₀'.1 : lpProdReal) + (c₀ * s) • v0Lp) = _
    rw [hu₀']; simp [u0Lp, v0Lp]
  have hfst2 : WithLp.fst ((c₁ • u₀').1 : lpProdReal) = c₁ • e0Lp := by
    change WithLp.fst (c₁ • (u₀'.1 : lpProdReal)) = _
    rw [hu₀']; simp [u0Lp]
  have hsnd2 : WithLp.snd ((c₁ • u₀').1 : lpProdReal) = 0 := by
    change WithLp.snd (c₁ • (u₀'.1 : lpProdReal)) = _
    rw [hu₀']; simp [u0Lp]
  rw [hfst1, hsnd1, hfst2, hsnd2, inner_zero_right, sub_zero, real_inner_smul_left,
    real_inner_smul_right, inner_e0Lp_right]
  dsimp only [e0Lp]
  rw [lp.single_apply, Pi.single_eq_same]
  ring

private lemma inf_boundary_lpCrossing_eq_bot (s : ℝ) :
    (lpCrossingLagrangian 1 s).1.1 ⊓
        ((stdHorizontalLagrangian.1 ⊓ lpZeroFstHyperplane) ⊔
          stdSymplecticForm.toSymplecticForm.orthogonal lpZeroFstHyperplane) = ⊥ := by
  rw [orthogonal_lpZeroFstHyperplane, Submodule.eq_bot_iff]
  rintro z ⟨hzℓ, hz_sup⟩
  obtain ⟨a, ⟨haL₀, haW⟩, u, huU, hsum⟩ := Submodule.mem_sup.mp hz_sup
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp huU
  have ha_snd : WithLp.snd a = 0 := by
    have h : a ∈ (WithLp.sndL 2 ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)).ker :=
      SetLike.mem_coe.mp haL₀
    exact LinearMap.mem_ker.mp h
  have hfst0 : WithLp.fst z 0 = 0 := by
    rw [← hsum]
    change WithLp.fst (a + c • v0Lp) 0 = 0
    have ha0 : WithLp.fst a 0 = 0 := (mem_lpZeroFstHyperplane_iff a).mp haW
    simp [v0Lp, ha0]
  have hsnd_eq : WithLp.snd z = c • e0Lp := by
    rw [← hsum]
    change WithLp.snd (a + c • v0Lp) = c • e0Lp
    simp [v0Lp, ha_snd]
  have hℓ := (mem_lpCrossingLagrangian_iff 1 s z).mp hzℓ
  have hc0 : c = 0 := by
    have h0 := congrArg (fun x : lpReal ↦ x 0) hℓ
    rw [lpCrossingPath_apply, lpCrossingSeq_def, hfst0, mul_zero, hsnd_eq, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul] at h0
    dsimp only [e0Lp] at h0
    rw [lp.single_apply, Pi.single_eq_same, mul_one] at h0
    exact h0.symm
  have hfst_all : WithLp.fst z = 0 := by
    apply lp.ext; ext n
    by_cases hn : n = 0
    · subst hn; exact hfst0
    · have h0 := congrArg (fun x : lpReal ↦ x n) hℓ
      rw [lpCrossingPath_apply, lpCrossingSeq_def, hsnd_eq, hc0, zero_smul] at h0
      have hn1 : ¬ (n < 1) := by omega
      have hseq_ne : (if Even (n - 1) then (1 : ℝ) else -1) ≠ 0 := by
        split_ifs <;> norm_num
      rw [show (if n < 1 then s else if Even (n - 1) then 1 else -1) =
          if Even (n - 1) then 1 else -1 by simp [hn1]] at h0
      exact (mul_eq_zero.mp h0).resolve_left hseq_ne
  apply (WithLp.equiv 2 (lpReal × lpReal)).injective
  refine Prod.ext hfst_all ?_
  change WithLp.snd z = 0
  rw [hsnd_eq, hc0, zero_smul]

/-- Joint non-vacuity witness and explicit computation for Theorem 1.2
(`maslovIndex_sub_reduction_eq`) on the separable infinite-dimensional Hilbertable symplectic space
`WithLp 2 (ℓ²(ℕ) × ℓ²(ℕ))` with `stdSymplecticForm`, `stdHorizontalLagrangian`,
`lpCrossingLagrangian 1`, and the closed finite-codimensional coisotropic hyperplane
`lpZeroFstHyperplane`. -/
theorem maslov_reduction_lp_witness :
    let E := WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2)
    let ω := stdSymplecticForm
    let W := lpZeroFstHyperplane
    let hW_cl := isClosed_lpZeroFstHyperplane
    let hW_cofg := cofg_lpZeroFstHyperplane
    let hW_coiso := isCoisotropic_lpZeroFstHyperplane
    let L₀ := stdHorizontalLagrangian
    let hL₀_disj := disjoint_stdHorizontalLagrangian_orthogonal_lpZeroFst
    let ℓ := lpCrossingLagrangian 1
    let hℓ_disj := fun s (_ : s ∈ Set.Icc (-1 : ℝ) 1) ↦
      disjoint_lpCrossingLagrangian_orthogonal_lpZeroFst s
    let ω_red := reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso
    let Lbar₀ := reductionLag ω W hW_cl hW_cofg hW_coiso ⟨L₀, hL₀_disj⟩
    let ℓbar := reductionPath ω W hW_cl hW_cofg hW_coiso L₀ hL₀_disj ℓ (-1) 1 (by norm_num)
      hℓ_disj
    let π := reductionProjCLM ω W hW_cl hW_cofg L₀ hL₀_disj
    let U := ω.toSymplecticForm.orthogonal W
    let V_amb := L₀.1 ⊓ W
    ¬ FiniteDimensional ℝ E ∧
      SeparableSpace E ∧
      ContinuousOn ℓ (Set.Icc (-1) 1) ∧
      maslovIndex ω L₀ ℓ (-1) 1 = 1 ∧
      maslovIndex ω_red Lbar₀ ℓbar (-1) 1 = 0 ∧
      ((reducedEndpointForm ω W hW_cl hW_cofg L₀ hL₀_disj
          (hℓ_disj (-1) (by norm_num))).negInertiaIndex ⊤ : ℤ) = 1 ∧
      ((reducedEndpointForm ω W hW_cl hW_cofg L₀ hL₀_disj
          (hℓ_disj 1 (by norm_num))).negInertiaIndex ⊤ : ℤ) = 0 ∧
      (Module.finrank ℝ ↥((((ℓ (-1)).1.1 ⊓ (V_amb ⊔ U)).comap (L₀.1 ⊔ U).subtype).map
        (π : _ →ₗ[ℝ] L₀.1)) : ℤ) = 0 ∧
      (Module.finrank ℝ ↥((((ℓ 1).1.1 ⊓ (V_amb ⊔ U)).comap (L₀.1 ⊔ U).subtype).map
        (π : _ →ₗ[ℝ] L₀.1)) : ℤ) = 0 ∧
      (Module.finrank ℝ ↥((ℓ (-1)).1.1 ⊓ V_amb) : ℤ) = 0 ∧
      (Module.finrank ℝ ↥((ℓ 1).1.1 ⊓ V_amb) : ℤ) = 0 := by
  intro E ω W hW_cl hW_cofg hW_coiso L₀ hL₀_disj ℓ hℓ_disj ω_red Lbar₀ ℓbar π U V_amb
  have hnotfin : ¬ FiniteDimensional ℝ E := fun _ ↦ not_finiteDimensional_lp_two <|
    Module.Finite.of_surjective (WithLp.fstL 2 ℝ lpReal lpReal : E →ₗ[ℝ] lpReal)
      (fun x ↦ ⟨WithLp.toLp 2 (x, (0 : lpReal)), rfl⟩)
  have : SeparableSpace lpReal := lp.separableSpace (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num)
  have hSepE : SeparableSpace E :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ lpReal lpReal).symm.surjective.denseRange.separableSpace
      (WithLp.prodContinuousLinearEquiv 2 ℝ lpReal lpReal).symm.continuous
  have hcontℓ : ContinuousOn ℓ (Set.Icc (-1) 1) := (continuous_lpCrossingLagrangian 1).continuousOn
  have hμ_amb : maslovIndex ω L₀ ℓ (-1) 1 = 1 := maslovIndex_lpCrossingLagrangian 1
  have hμ_red : maslovIndex ω_red Lbar₀ ℓbar (-1) 1 = 0 := by
    have hconst : ℓbar = fun _ ↦ ℓbar 0 := reductionPath_lpCrossing_const
    rw [hconst, maslovIndex_const]
  have hind_m1 : ((reducedEndpointForm ω W hW_cl hW_cofg L₀ hL₀_disj
      (hℓ_disj (-1) (by norm_num))).negInertiaIndex ⊤ : ℤ) = 1 := by
    norm_cast
    have hE_eq := reducedEndpointSubspace_lpCrossing (-1)
    let E_m1 := reducedEndpointSubspace ω W hW_cl hW_cofg L₀ hL₀_disj (ℓ (-1)).1.1
    let q_m1 := reducedEndpointForm ω W hW_cl hW_cofg L₀ hL₀_disj (hℓ_disj (-1) (by norm_num))
    let u₀' : E_m1 := ⟨⟨u0Lp, u0Lp_mem_stdHorizontal⟩, by
      dsimp only [E_m1, ω, W, hW_cl, hW_cofg, L₀, hL₀_disj, ℓ]
      rw [hE_eq]; exact Submodule.mem_span_singleton_self _⟩
    have hu₀'_ne : u₀' ≠ 0 := fun h ↦
      u0Lp_ne_zero (congrArg (fun z : E_m1 ↦ (z.1 : E)) h)
    have htop_sp : (⊤ : Submodule ℝ E_m1) = Submodule.span ℝ {u₀'} := by
      symm; rw [eq_top_iff]; rintro ⟨x, hx⟩ _
      change x ∈ reducedEndpointSubspace stdSymplecticForm lpZeroFstHyperplane
        isClosed_lpZeroFstHyperplane cofg_lpZeroFstHyperplane stdHorizontalLagrangian
        disjoint_stdHorizontalLagrangian_orthogonal_lpZeroFst (lpCrossingLagrangian 1 (-1)).1.1
        at hx
      rw [hE_eq, Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
    have hfin_top : FiniteDimensional ℝ ↥(⊤ : Submodule ℝ E_m1) := by
      rw [htop_sp]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
    have hfin_E : FiniteDimensional ℝ E_m1 := Submodule.topEquiv.finiteDimensional
    have hdim_1 : Module.finrank ℝ E_m1 = 1 := by
      rw [← finrank_top, htop_sp, finrank_span_singleton hu₀'_ne]
    have hle1 : q_m1.negInertiaIndex ⊤ ≤ 1 :=
      LinearMap.BilinForm.negInertiaIndex_le_of_forall_le 1 fun S _ _ _ ↦
        le_trans (Submodule.finrank_le S) hdim_1.le
    have hge1 : 1 ≤ q_m1.negInertiaIndex ⊤ := by
      have hneg : q_m1.IsNegDefOn (Submodule.span ℝ {u₀'}) := fun x hx hx0 ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        have hc : c ≠ 0 := fun h ↦ hx0 (by simp [h])
        change q_m1 (c • u₀') (c • u₀') < 0
        dsimp only [q_m1, ω, W, hW_cl, hW_cofg, L₀, hL₀_disj]
        rw [reducedEndpointForm_lpCrossing_apply _ u₀' rfl c c]
        nlinarith [mul_self_pos.mpr hc]
      calc (1 : ℕ) = Module.finrank ℝ ↥(Submodule.span ℝ {u₀'}) :=
            (finrank_span_singleton hu₀'_ne).symm
        _ ≤ _ := LinearMap.BilinForm.finrank_le_negInertiaIndex
            (LinearMap.BilinForm.negDefDims_bddAbove_of_finite _ ⊤) le_top hneg
    exact le_antisymm hle1 hge1
  have hind_p1 : ((reducedEndpointForm ω W hW_cl hW_cofg L₀ hL₀_disj
      (hℓ_disj 1 (by norm_num))).negInertiaIndex ⊤ : ℤ) = 0 := by
    norm_cast
    have hE_eq := reducedEndpointSubspace_lpCrossing 1
    let E_p1 := reducedEndpointSubspace ω W hW_cl hW_cofg L₀ hL₀_disj (ℓ 1).1.1
    let q_p1 := reducedEndpointForm ω W hW_cl hW_cofg L₀ hL₀_disj (hℓ_disj 1 (by norm_num))
    let u₀' : E_p1 := ⟨⟨u0Lp, u0Lp_mem_stdHorizontal⟩, by
      dsimp only [E_p1, ω, W, hW_cl, hW_cofg, L₀, hL₀_disj, ℓ]
      rw [hE_eq]; exact Submodule.mem_span_singleton_self _⟩
    have htop_sp : (⊤ : Submodule ℝ E_p1) = Submodule.span ℝ {u₀'} := by
      symm; rw [eq_top_iff]; rintro ⟨x, hx⟩ _
      change x ∈ reducedEndpointSubspace stdSymplecticForm lpZeroFstHyperplane
        isClosed_lpZeroFstHyperplane cofg_lpZeroFstHyperplane stdHorizontalLagrangian
        disjoint_stdHorizontalLagrangian_orthogonal_lpZeroFst (lpCrossingLagrangian 1 1).1.1
        at hx
      rw [hE_eq, Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
    have hfin_top : FiniteDimensional ℝ ↥(⊤ : Submodule ℝ E_p1) := by
      rw [htop_sp]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
    have hfin_E : FiniteDimensional ℝ E_p1 := Submodule.topEquiv.finiteDimensional
    refine Nat.eq_zero_of_le_zero (LinearMap.BilinForm.negInertiaIndex_le_of_forall_le 0
      fun S _ _ hSNeg ↦ ?_)
    have hbot : S = ⊥ := (Submodule.eq_bot_iff S).mpr fun x hx ↦ by
      by_contra hne
      have hlt : q_p1 x x < 0 := hSNeg x hx hne
      have hx_sp : x.1 ∈ Submodule.span ℝ {⟨u0Lp, u0Lp_mem_stdHorizontal⟩} := by
        have hx2 : x.1 ∈ reducedEndpointSubspace stdSymplecticForm lpZeroFstHyperplane
            isClosed_lpZeroFstHyperplane cofg_lpZeroFstHyperplane stdHorizontalLagrangian
            disjoint_stdHorizontalLagrangian_orthogonal_lpZeroFst
            (lpCrossingLagrangian 1 1).1.1 := x.2
        rwa [← hE_eq]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx_sp
      have hxeq : x = c • u₀' := Subtype.ext hc.symm
      rw [hxeq] at hlt
      dsimp only [q_p1, ω, W, hW_cl, hW_cofg, L₀, hL₀_disj] at hlt
      rw [reducedEndpointForm_lpCrossing_apply _ u₀' rfl c c] at hlt
      nlinarith [mul_self_nonneg c]
    rw [hbot, finrank_bot]
  have hmap_inf (s : ℝ) :
      (((ℓ s).1.1 ⊓ (V_amb ⊔ U)).comap (L₀.1 ⊔ U).subtype).map (π : _ →ₗ[ℝ] L₀.1) = ⊥ := by
    rw [inf_boundary_lpCrossing_eq_bot s, Submodule.comap_bot,
      Submodule.ker_subtype, Submodule.map_bot]
  have hker_inf (s : ℝ) : (ℓ s).1.1 ⊓ V_amb = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_left _ le_sup_left).trans (inf_boundary_lpCrossing_eq_bot s).le)
  exact ⟨hnotfin, hSepE, hcontℓ, hμ_amb, hμ_red, hind_m1, hind_p1,
    by rw [hmap_inf (-1), finrank_bot, Nat.cast_zero],
    by rw [hmap_inf 1, finrank_bot, Nat.cast_zero],
    by rw [hker_inf (-1), finrank_bot, Nat.cast_zero],
    by rw [hker_inf 1, finrank_bot, Nat.cast_zero]⟩

end WitnessComputation

section LiteralItem3Counterexample

/-- Literal Item 3 restriction `π|_{E_t} : E_t_amb ≃ₗ[ℝ] E_t`, where `E_t ≤ L₀` is viewed inside
the domain `L₀ ⊔ W^{⊥_ω}` of `π`. Because `π|_{L₀} = id_{L₀}`, this map is literally a linear
equivalence (the identity on `E_t`). -/
def literalEndpointProjEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W)) (L : Submodule ℝ E) :
    ↥((reducedEndpointSubspace ω W hW_cl hW_cofg L₀ hL₀_disj L).map L₀.1.subtype |>.comap
        (L₀.1 ⊔ ω.toSymplecticForm.orthogonal W).subtype) ≃ₗ[ℝ]
      ↥(reducedEndpointSubspace ω W hW_cl hW_cofg L₀ hL₀_disj L) :=
  let π := reductionProjCLM ω W hW_cl hW_cofg L₀ hL₀_disj
  let E_L := reducedEndpointSubspace ω W hW_cl hW_cofg L₀ hL₀_disj L
  let U := ω.toSymplecticForm.orthogonal W
  { toFun := fun z ↦ ⟨π z.1, by
      obtain ⟨x, hxE, hzx⟩ := Submodule.mem_map.mp z.2
      have hzx_coe : (z.1 : E) = (x : E) := hzx.symm
      have hπ : π z.1 = x := by
        have hz_eq : z.1 = ⟨(x : E) + 0, Submodule.add_mem_sup x.2 U.zero_mem⟩ :=
          Subtype.ext (hzx_coe.trans (add_zero (x : E)).symm)
        rw [hz_eq]
        exact reductionProjCLM_add_mem ω W hW_cl hW_cofg L₀ hL₀_disj x U.zero_mem
      rwa [hπ]⟩
    invFun := fun x ↦
      ⟨⟨(x.1 : E), Submodule.mem_sup_left x.1.2⟩, ⟨x.1, x.2, rfl⟩⟩
    left_inv := fun z ↦ Subtype.ext (Subtype.ext <| by
      obtain ⟨x, _, hzx⟩ := Submodule.mem_map.mp z.2
      have hzx_coe : (z.1 : E) = (x : E) := hzx.symm
      have hz_eq : z.1 = ⟨(x : E) + 0, Submodule.add_mem_sup x.2 U.zero_mem⟩ :=
        Subtype.ext (hzx_coe.trans (add_zero (x : E)).symm)
      have hπ : π z.1 = x := by
        rw [hz_eq]
        exact reductionProjCLM_add_mem ω W hW_cl hW_cofg L₀ hL₀_disj x U.zero_mem
      change ((π z.1 : L₀.1) : E) = (z.1 : E)
      rw [hπ]
      exact hzx)
    right_inv := fun x ↦ Subtype.ext <| by
      change π ⟨(x.1 : E), Submodule.mem_sup_left x.1.2⟩ = x.1
      have hz_eq : (⟨(x.1 : E), Submodule.mem_sup_left x.1.2⟩ : ↥(L₀.1 ⊔ U)) =
          ⟨(x.1 : E) + 0, Submodule.add_mem_sup x.1.2 U.zero_mem⟩ := Subtype.ext (add_zero _).symm
      rw [hz_eq]
      exact reductionProjCLM_add_mem ω W hW_cl hW_cofg L₀ hL₀_disj x.1 U.zero_mem
    map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add π z₁.1 z₂.1)
    map_smul' := fun c z ↦ Subtype.ext (map_smul π c z.1) }

/-- The literal Item 3 formula `ω((π|_{E_L})⁻¹ u, v)` from `thmreduction` Item 3 evaluates
identically to `0` because `E_L ⊆ L₀` and `L₀` is Lagrangian. -/
def literalItem3Form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W)) (L : Submodule ℝ E) :
    LinearMap.BilinForm ℝ ↥(reducedEndpointSubspace ω W hW_cl hW_cofg L₀ hL₀_disj L) :=
  let e_lit := literalEndpointProjEquiv ω W hW_cl hW_cofg L₀ hL₀_disj L
  { toFun := fun u ↦
      { toFun := fun v ↦ ω ((e_lit.symm u).1 : E) (v.1 : E)
        map_add' := fun v₁ v₂ ↦ map_add (ω.toContinuousBilin ((e_lit.symm u).1 : E)) _ _
        map_smul' := fun c v ↦ by
          change ω.toContinuousBilin ((e_lit.symm u).1 : E) (c • (v.1 : E)) =
            c • ω.toContinuousBilin ((e_lit.symm u).1 : E) (v.1 : E)
          rw [map_smul] }
    map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
      have he : e_lit.symm (u₁ + u₂) = e_lit.symm u₁ + e_lit.symm u₂ := map_add e_lit.symm u₁ u₂
      change ω.toContinuousBilin ((e_lit.symm (u₁ + u₂)).1 : E) (v.1 : E) =
        ω.toContinuousBilin ((e_lit.symm u₁).1 : E) (v.1 : E) +
          ω.toContinuousBilin ((e_lit.symm u₂).1 : E) (v.1 : E)
      rw [he]
      change ω.toContinuousBilin (((e_lit.symm u₁).1 : E) + ((e_lit.symm u₂).1 : E)) (v.1 : E) = _
      rw [map_add, add_apply]
    map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
      have he : e_lit.symm (c • u) = c • e_lit.symm u := map_smul e_lit.symm c u
      change ω.toContinuousBilin ((e_lit.symm (c • u)).1 : E) (v.1 : E) =
        c • ω.toContinuousBilin ((e_lit.symm u).1 : E) (v.1 : E)
      rw [he]; change ω.toContinuousBilin (c • ((e_lit.symm u).1 : E)) (v.1 : E) = _
      rw [map_smul]; rfl }

/-- Because `literalItem3Form` takes both arguments inside the Lagrangian `L₀`, it vanishes
identically. -/
theorem literalItem3Form_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W)) (L : Submodule ℝ E) :
    literalItem3Form ω W hW_cl hW_cofg L₀ hL₀_disj L = 0 := by
  ext u v
  change ω.toContinuousBilin (u.1 : E) (v.1 : E) = 0
  have hL₀_orth : ω.toSymplecticForm.orthogonal L₀.1 = L₀.1 :=
    le_antisymm (TauCeti.SymplecticForm.isCoisotropic_iff_le.mp L₀.2.isCoisotropic)
      (TauCeti.SymplecticForm.isIsotropic_iff_le.mp L₀.2.isIsotropic)
  have hv_orth : (v.1 : E) ∈ ω.toSymplecticForm.orthogonal L₀.1 := hL₀_orth.symm ▸ v.1.2
  exact (TauCeti.SymplecticForm.mem_orthogonal_iff.mp hv_orth) (u.1 : E) u.1.2

/-- Compiling counterexample refuting the literal `thmreduction` Item 3 formula
`q_t[u, v] = ω((π|_{E_t})⁻¹ u, v)` in `arXiv:2410.06930`: on the valid configuration
`(WithLp 2 (ℓ²(ℕ) × ℓ²(ℕ)), stdSymplecticForm, lpZeroFstHyperplane, stdHorizontalLagrangian,
lpCrossingLagrangian 1, -1, 1)`, the left-hand side of Equation `(3)` equals `1` while the literal
Item 3 right-hand side evaluates to `0`. -/
theorem maslov_reduction_literal_item3_counterexample :
    let ω := stdSymplecticForm
    let W := lpZeroFstHyperplane
    let hW_cl := isClosed_lpZeroFstHyperplane
    let hW_cofg := cofg_lpZeroFstHyperplane
    let hW_coiso := isCoisotropic_lpZeroFstHyperplane
    let L₀ := stdHorizontalLagrangian
    let hL₀_disj := disjoint_stdHorizontalLagrangian_orthogonal_lpZeroFst
    let ℓ := lpCrossingLagrangian 1
    let hℓ_disj := fun s (_ : s ∈ Set.Icc (-1 : ℝ) 1) ↦
      disjoint_lpCrossingLagrangian_orthogonal_lpZeroFst s
    let ω_red := reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso
    let Lbar₀ := reductionLag ω W hW_cl hW_cofg hW_coiso ⟨L₀, hL₀_disj⟩
    let ℓbar := reductionPath ω W hW_cl hW_cofg hW_coiso L₀ hL₀_disj ℓ (-1) 1 (by norm_num)
      hℓ_disj
    let π := reductionProjCLM ω W hW_cl hW_cofg L₀ hL₀_disj
    let U := ω.toSymplecticForm.orthogonal W
    let V_amb := L₀.1 ⊓ W
    let q_lit := fun t ↦ literalItem3Form ω W hW_cl hW_cofg L₀ hL₀_disj (ℓ t).1.1
    maslovIndex ω L₀ ℓ (-1) 1 - maslovIndex ω_red Lbar₀ ℓbar (-1) 1 = 1 ∧
      ((q_lit (-1)).negInertiaIndex ⊤ : ℤ) - ((q_lit 1).negInertiaIndex ⊤ : ℤ) +
        (Module.finrank ℝ ↥((((ℓ (-1)).1.1 ⊓ (V_amb ⊔ U)).comap (L₀.1 ⊔ U).subtype).map
          (π : _ →ₗ[ℝ] L₀.1)) : ℤ) -
        (Module.finrank ℝ ↥((((ℓ 1).1.1 ⊓ (V_amb ⊔ U)).comap (L₀.1 ⊔ U).subtype).map
          (π : _ →ₗ[ℝ] L₀.1)) : ℤ) -
        (Module.finrank ℝ ↥((ℓ (-1)).1.1 ⊓ V_amb) : ℤ) +
        (Module.finrank ℝ ↥((ℓ 1).1.1 ⊓ V_amb) : ℤ) = 0 ∧
      maslovIndex ω L₀ ℓ (-1) 1 - maslovIndex ω_red Lbar₀ ℓbar (-1) 1 ≠
        ((q_lit (-1)).negInertiaIndex ⊤ : ℤ) - ((q_lit 1).negInertiaIndex ⊤ : ℤ) +
          (Module.finrank ℝ ↥((((ℓ (-1)).1.1 ⊓ (V_amb ⊔ U)).comap (L₀.1 ⊔ U).subtype).map
            (π : _ →ₗ[ℝ] L₀.1)) : ℤ) -
          (Module.finrank ℝ ↥((((ℓ 1).1.1 ⊓ (V_amb ⊔ U)).comap (L₀.1 ⊔ U).subtype).map
            (π : _ →ₗ[ℝ] L₀.1)) : ℤ) -
          (Module.finrank ℝ ↥((ℓ (-1)).1.1 ⊓ V_amb) : ℤ) +
          (Module.finrank ℝ ↥((ℓ 1).1.1 ⊓ V_amb) : ℤ) := by
  intro ω W hW_cl hW_cofg hW_coiso L₀ hL₀_disj ℓ hℓ_disj ω_red Lbar₀ ℓbar π U V_amb q_lit
  obtain ⟨_, _, _, hμ_amb, hμ_red, _, _, hdim_a, hdim_b, hker_a, hker_b⟩ :=
    maslov_reduction_lp_witness
  have hneg_zero (t : ℝ) : ((q_lit t).negInertiaIndex ⊤ : ℤ) = 0 := by
    norm_cast
    have hq0 : q_lit t = 0 := literalItem3Form_eq_zero ω W hW_cl hW_cofg L₀ hL₀_disj (ℓ t).1.1
    rw [hq0]
    refine Nat.eq_zero_of_le_zero (LinearMap.BilinForm.negInertiaIndex_le_of_forall_le 0
      fun S _ _ hS ↦ ?_)
    have hbot : S = ⊥ := (Submodule.eq_bot_iff S).mpr fun x hx ↦ by
      by_contra hne
      have hlt := hS x hx hne
      simp at hlt
    rw [hbot, finrank_bot]
  have hlhs : maslovIndex ω L₀ ℓ (-1) 1 - maslovIndex ω_red Lbar₀ ℓbar (-1) 1 = 1 := by
    rw [hμ_amb, hμ_red]; norm_num
  have hrhs :
      ((q_lit (-1)).negInertiaIndex ⊤ : ℤ) - ((q_lit 1).negInertiaIndex ⊤ : ℤ) +
        (Module.finrank ℝ ↥((((ℓ (-1)).1.1 ⊓ (V_amb ⊔ U)).comap (L₀.1 ⊔ U).subtype).map
          (π : _ →ₗ[ℝ] L₀.1)) : ℤ) -
        (Module.finrank ℝ ↥((((ℓ 1).1.1 ⊓ (V_amb ⊔ U)).comap (L₀.1 ⊔ U).subtype).map
          (π : _ →ₗ[ℝ] L₀.1)) : ℤ) -
        (Module.finrank ℝ ↥((ℓ (-1)).1.1 ⊓ V_amb) : ℤ) +
        (Module.finrank ℝ ↥((ℓ 1).1.1 ⊓ V_amb) : ℤ) = 0 := by
    rw [hneg_zero (-1), hneg_zero 1, hdim_a, hdim_b, hker_a, hker_b]; norm_num
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

end LiteralItem3Counterexample

end Papers.arxiv_2410_06930

end
