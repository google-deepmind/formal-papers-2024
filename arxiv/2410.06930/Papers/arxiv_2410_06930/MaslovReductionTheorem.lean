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
public import Papers.arxiv_2410_06930.ReductionContinuity
public import Papers.arxiv_2410_06930.SymplecticReduction

import Mathlib.Topology.MetricSpace.Basic
import Papers.arxiv_2410_06930.ClosedPathInvariance
import Papers.arxiv_2410_06930.SpectralFlowRestriction

/-!
# The Maslov Index Formula in a Symplectic Reduction

Formalizes Theorem 1.2 (`thmreduction` / Equation `(3)`) and Section 4.3 (`sectionproofreduction`)
of Henrique Vitório, *The Spectral Flow of a Restriction to a Subspace and the Maslov Indices in
a Symplectic Reduction* (`arXiv:2410.06930`):

* The continuous projection `reductionProjCLM` ($\pi : L_0 + W^{\perp_\omega} \to L_0$),
  the finite-dimensional endpoint space `reducedEndpointSubspace`
  ($E_L = \pi(L \cap (L_0 + W^{\perp_\omega}))$), and the bilinear form `reducedEndpointForm`
  ($\mathfrak{q}_L[u, v] = \omega((\pi|_{\tilde{E}_L})^{-1} u, v)$ with domain
  $\tilde{E}_L = L \cap (L_0 + W^{\perp_\omega})$).
* Chart identities (`graphBilinForm_ker_map`, `orthogonal_graphBilinForm_eq`,
  `graphBilinForm_eq_reducedEndpointForm`) equating the local chart quantities from Section 4.3 to
  their ambient geometric expressions.
* Existence of a chart-covered partition by complementary Lagrangians containing $W^{\perp_\omega}$
  (`exists_chart_partition_sup_orthogonal`), continuity of the reduced path `reductionPath`
  (`continuous_reductionPath`), and the Maslov-index symplectic reduction formula
  `maslovIndex_sub_reduction_eq` (`thmreduction` / Equation `(3)`).

## Main declarations

* `isClosed_sup_orthogonal`, `reductionProjCLM`: closedness of $L_0 + W^{\perp_\omega}$ and
  continuous linear projection $\pi : L_0 + W^{\perp_\omega} \to L_0$.
* `reducedEndpointSubspace`, `reducedEndpointPreEquiv`, `reducedEndpointForm`:
  the endpoint subspace $E_L$ and bilinear form $\mathfrak{q}_L$.
* `reductionPath`, `continuous_reductionPath`, `continuousOn_reductionPath`,
  `coe_reductionPath_of_mem`: reduced path $\overline{\ell}(t) = q(\ell(t) \cap W)$.
* `maslovIndex_sub_reduction_eq`: Theorem 1.2 (`thmreduction`, Equation `(3)`).

## Source correspondence

Formalizes `Spectralflow_Maslovreduction.tex`
(`thmreduction`, `sectionproofreduction`):
* `thmreduction` Item 1–3: `reductionProjCLM`, `reducedEndpointSubspace`, `reducedEndpointForm`.
* `sectionproofreduction` partition & three chart identities:
  `exists_chart_partition_sup_orthogonal`, `graphBilinForm_ker_map`,
  `orthogonal_graphBilinForm_eq`, `graphBilinForm_eq_reducedEndpointForm`.
* `thmreduction`, `eq3`: `maslovIndex_sub_reduction_eq`.

## Formalization Notes

In `arXiv:2410.06930`, Theorem 1.2 Item 3 writes $(\pi|_{E_t})^{-1}$ instead of
$(\pi|_{\tilde{E}_t})^{-1}$ where $\tilde{E}_t = \ell(t) \cap (L_0 + W^{\perp_\omega})$; here
`reducedEndpointForm` uses the isomorphism $\pi|_{\tilde{E}_t} : \tilde{E}_t \xrightarrow{\sim} E_t$
(`reducedEndpointPreEquiv`), matching Section 4.3 (`sectionproofreduction`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2410_06930

open Module Submodule Topology TopologicalSpace ContinuousLinearMap SpectralFlow
open HilbertableLagrangianGrassmannian
open scoped InnerProductSpace

universe u

section EndpointProjection

private lemma eq_orthogonal_of_isLag_thm {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : TauCeti.SymplecticForm V} {L : Submodule ℝ V} (hL : ω.IsLagrangian L) :
    ω.orthogonal L = L :=
  le_antisymm (TauCeti.SymplecticForm.isCoisotropic_iff_le.mp hL.isCoisotropic)
    (TauCeti.SymplecticForm.isIsotropic_iff_le.mp hL.isIsotropic)

/-- For a closed `CoFG` subspace `W ≤ E` and a Lagrangian `L₀`, the sum `L₀ + W^{⊥_ω}` is
closed in `E`. -/
lemma isClosed_sup_orthogonal {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) {W : Submodule ℝ E}
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (L₀ : HilbertableLagrangianGrassmannian ω) :
    IsClosed ((L₀.1 ⊔ ω.toSymplecticForm.orthogonal W : Submodule ℝ E) : Set E) := by
  have : W.CoFG := hW_cofg
  have : FiniteDimensional ℝ ↥(ω.toSymplecticForm.orthogonal W) :=
    finiteDimensional_orthogonal_symplectic ω hW_cl
  let e := IsHilbertable.modelEquiv ℝ E
  let M := HilbertableModel ℝ E
  let A : Submodule ℝ M := L₀.1.map (e : E →ₗ[ℝ] M)
  let U' : Submodule ℝ M := (ω.toSymplecticForm.orthogonal W).map (e : E →ₗ[ℝ] M)
  have hA_cl : IsClosed (A : Set M) := by
    rw [Submodule.map_coe]; exact e.toHomeomorph.isClosed_image.mpr L₀.instIsClosedVal
  have : CompleteSpace A := hA_cl.completeSpace_coe
  have : FiniteDimensional ℝ U' := Module.Finite.map _ (e : E →ₗ[ℝ] M)
  have hU'_img : FiniteDimensional ℝ ↥(U'.map (Aᗮ.starProjection : M →ₗ[ℝ] M)) :=
    Module.Finite.map U' (Aᗮ.starProjection : M →ₗ[ℝ] M)
  have hpre : ((A ⊔ U' : Submodule ℝ M) : Set M) =
      Aᗮ.starProjection ⁻¹' ((U'.map (Aᗮ.starProjection : M →ₗ[ℝ] M) : Submodule ℝ M) : Set M) := by
    ext y; simp only [SetLike.mem_coe, Set.mem_preimage, Submodule.mem_sup, Submodule.mem_map,
      ContinuousLinearMap.coe_coe]
    refine ⟨fun ⟨a, ha, u, hu, hy⟩ ↦ ⟨u, hu, ?_⟩, fun ⟨u, hu, hyu⟩ ↦ ?_⟩
    · have ha0 : Aᗮ.starProjection a = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff Aᗮ).mpr
          ((Submodule.orthogonal_orthogonal A).symm ▸ ha)
      rw [← hy, map_add, ha0, zero_add]
    · have hker : y - u ∈ A := by
        rw [← Submodule.orthogonal_orthogonal A, ← Submodule.starProjection_apply_eq_zero_iff Aᗮ,
          map_sub, hyu, sub_self]
      exact ⟨y - u, hker, u, hu, sub_add_cancel y u⟩
  have hAU_cl : IsClosed ((A ⊔ U' : Submodule ℝ M) : Set M) := hpre ▸
    (Submodule.isClosed_of_finiteDimensional _).preimage Aᗮ.starProjection.continuous
  have he_pre : ((L₀.1 ⊔ ω.toSymplecticForm.orthogonal W : Submodule ℝ E) : Set E) =
      e ⁻¹' ((A ⊔ U' : Submodule ℝ M) : Set M) := by
    have hmap : A ⊔ U' = (L₀.1 ⊔ ω.toSymplecticForm.orthogonal W).map (e : E →ₗ[ℝ] M) :=
      (Submodule.map_sup _ _ _).symm
    ext x
    change x ∈ L₀.1 ⊔ ω.toSymplecticForm.orthogonal W ↔ e x ∈ A ⊔ U'
    rw [hmap, Submodule.mem_map]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨z, hz, hzx⟩ ↦ e.injective hzx ▸ hz⟩
  exact he_pre ▸ hAU_cl.preimage e.continuous

/-- Continuous linear equivalence `L₀ × W^{⊥_ω} ≃L[ℝ] L₀ ⊔ W^{⊥_ω}` when `L₀` is disjoint from
`W^{⊥_ω}`. -/
def reductionSumEquiv {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W)) :
    (L₀.1 × ↥(ω.toSymplecticForm.orthogonal W)) ≃L[ℝ]
      ↥(L₀.1 ⊔ ω.toSymplecticForm.orthogonal W) :=
  let U := ω.toSymplecticForm.orthogonal W
  have : W.CoFG := hW_cofg
  have : FiniteDimensional ℝ U := finiteDimensional_orthogonal_symplectic ω hW_cl
  have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  have : CompleteSpace L₀.1 := L₀.instIsClosedVal.completeSpace_coe
  have : CompleteSpace ↥(L₀.1 ⊔ U) :=
    (isClosed_sup_orthogonal ω hW_cl hW_cofg L₀).completeSpace_coe
  let φ : (L₀.1 × U) →L[ℝ] ↥(L₀.1 ⊔ U) :=
    (L₀.1.subtypeL.coprod U.subtypeL).codRestrict (L₀.1 ⊔ U) fun p ↦
      Submodule.add_mem_sup p.1.2 p.2.2
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun p hp ↦ by
    have hsum : (p.1 : E) + (p.2 : E) = 0 := congrArg Subtype.val hp
    have h0 : (p.1 : E) = 0 := hL₀_disj.le_bot
      ⟨p.1.2, by rw [eq_neg_of_add_eq_zero_left hsum]; exact U.neg_mem p.2.2⟩
    have h1 : (p.2 : E) = 0 := by rw [h0, zero_add] at hsum; exact hsum
    exact Prod.ext (Subtype.ext h0) (Subtype.ext h1)
  have hsurj : Function.Surjective φ := fun z ↦ by
    obtain ⟨a, ha, u, hu, hsum⟩ := Submodule.mem_sup.mp z.2
    exact ⟨(⟨a, ha⟩, ⟨u, hu⟩), Subtype.ext hsum⟩
  ContinuousLinearEquiv.ofBijective φ (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)

/-- Continuous linear projection `π : L₀ ⊔ W^{⊥_ω} →L[ℝ] L₀` along `W^{⊥_ω}` (Theorem 1.2
Item 2). -/
def reductionProjCLM {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W)) :
    ↥(L₀.1 ⊔ ω.toSymplecticForm.orthogonal W) →L[ℝ] L₀.1 :=
  (ContinuousLinearMap.fst ℝ L₀.1 ↥(ω.toSymplecticForm.orthogonal W)) ∘L
    (reductionSumEquiv ω W hW_cl hW_cofg L₀ hL₀_disj).symm.toContinuousLinearMap

private lemma reductionProjCLM_add_mem_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W))
    (z : ↥(L₀.1 ⊔ ω.toSymplecticForm.orthogonal W)) (a : L₀.1)
    (u : ↥(ω.toSymplecticForm.orthogonal W)) (hz : (z : E) = (a : E) + (u : E)) :
    reductionProjCLM ω W hW_cl hW_cofg L₀ hL₀_disj z = a := by
  let eSum := reductionSumEquiv ω W hW_cl hW_cofg L₀ hL₀_disj
  have hz_eq : z = eSum (a, u) := Subtype.ext hz
  change (ContinuousLinearMap.fst ℝ L₀.1 ↥(ω.toSymplecticForm.orthogonal W)) (eSum.symm z) = a
  rw [hz_eq, eSum.symm_apply_apply]; rfl

lemma reductionProjCLM_add_mem {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W))
    (a : L₀.1) {u : E} (hu : u ∈ ω.toSymplecticForm.orthogonal W) :
    reductionProjCLM ω W hW_cl hW_cofg L₀ hL₀_disj
        ⟨(a : E) + u, Submodule.add_mem_sup a.2 hu⟩ = a :=
  reductionProjCLM_add_mem_eq ω W hW_cl hW_cofg L₀ hL₀_disj _ a ⟨u, hu⟩ rfl

lemma sub_coe_reductionProjCLM_mem {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W))
    (z : ↥(L₀.1 ⊔ ω.toSymplecticForm.orthogonal W)) :
    (z : E) - ((reductionProjCLM ω W hW_cl hW_cofg L₀ hL₀_disj z : L₀.1) : E) ∈
      ω.toSymplecticForm.orthogonal W := by
  obtain ⟨a, ha, u, hu, hsum⟩ := Submodule.mem_sup.mp z.2
  rw [reductionProjCLM_add_mem_eq ω W hW_cl hW_cofg L₀ hL₀_disj z ⟨a, ha⟩ ⟨u, hu⟩ hsum.symm]
  have hdiff : (z : E) - a = u := by rw [← hsum]; abel
  rw [hdiff]; exact hu

@[simp] lemma reductionProjCLM_eq_zero_iff {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W))
    (z : ↥(L₀.1 ⊔ ω.toSymplecticForm.orthogonal W)) :
    reductionProjCLM ω W hW_cl hW_cofg L₀ hL₀_disj z = 0 ↔
      (z : E) ∈ ω.toSymplecticForm.orthogonal W := by
  refine ⟨fun h0 ↦ ?_, fun hzU ↦ ?_⟩
  · have hmem := sub_coe_reductionProjCLM_mem ω W hW_cl hW_cofg L₀ hL₀_disj z
    rwa [h0, Submodule.coe_zero, sub_zero] at hmem
  · exact reductionProjCLM_add_mem_eq ω W hW_cl hW_cofg L₀ hL₀_disj z 0 ⟨z.1, hzU⟩
      (by simp)

/-- Endpoint finite-dimensional subspace `E_L = π(L ∩ (L₀ + W^{⊥_ω})) ≤ L₀` (Theorem 1.2
Item 3). -/
def reducedEndpointSubspace {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W)) (L : Submodule ℝ E) :
    Submodule ℝ L₀.1 :=
  ((L ⊓ (L₀.1 ⊔ ω.toSymplecticForm.orthogonal W)).comap
      (L₀.1 ⊔ ω.toSymplecticForm.orthogonal W).subtype).map
    (reductionProjCLM ω W hW_cl hW_cofg L₀ hL₀_disj : _ →ₗ[ℝ] L₀.1)

@[simp] theorem mem_reducedEndpointSubspace_iff {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E)
    (W : Submodule ℝ E) (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W)) (L : Submodule ℝ E)
    (x : L₀.1) :
    x ∈ reducedEndpointSubspace ω W hW_cl hW_cofg L₀ hL₀_disj L ↔
      ∃ w ∈ ω.toSymplecticForm.orthogonal W, (x : E) + w ∈ L := by
  simp only [reducedEndpointSubspace, Submodule.mem_map, Submodule.mem_comap,
    Submodule.mem_inf, Submodule.coe_subtype, ContinuousLinearMap.coe_coe]
  refine ⟨fun ⟨z, ⟨hzL, _⟩, hzx⟩ ↦ ?_, fun ⟨w, hwU, hxwL⟩ ↦ ?_⟩
  · refine ⟨(z : E) - (x : E), ?_, ?_⟩
    · rw [← hzx]; exact sub_coe_reductionProjCLM_mem ω W hW_cl hW_cofg L₀ hL₀_disj z
    · rw [add_sub_cancel]; exact hzL
  · refine ⟨⟨(x : E) + w, Submodule.add_mem_sup x.2 hwU⟩, ⟨hxwL, Submodule.add_mem_sup x.2 hwU⟩,
      reductionProjCLM_add_mem ω W hW_cl hW_cofg L₀ hL₀_disj x hwU⟩

/-- Isomorphism `π|_{\tilde{E}_L} : L ∩ (L₀ + W^{⊥_ω}) ≃ₗ[ℝ] E_L` when `L ∩ W^{⊥_ω} = {0}`. -/
def reducedEndpointPreEquiv {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W)) {L : Submodule ℝ E}
    (hDisj : Disjoint L (ω.toSymplecticForm.orthogonal W)) :
    ↥(L ⊓ (L₀.1 ⊔ ω.toSymplecticForm.orthogonal W)) ≃ₗ[ℝ]
      ↥(reducedEndpointSubspace ω W hW_cl hW_cofg L₀ hL₀_disj L) :=
  let π := reductionProjCLM ω W hW_cl hW_cofg L₀ hL₀_disj
  let S_pre := (L ⊓ (L₀.1 ⊔ ω.toSymplecticForm.orthogonal W)).comap
    (L₀.1 ⊔ ω.toSymplecticForm.orthogonal W).subtype
  let f : ↥(L ⊓ (L₀.1 ⊔ ω.toSymplecticForm.orthogonal W)) →ₗ[ℝ]
      ↥(reducedEndpointSubspace ω W hW_cl hW_cofg L₀ hL₀_disj L) :=
    { toFun := fun z ↦ ⟨π ⟨z.1, z.2.2⟩,
        Submodule.mem_map_of_mem (by change z.1 ∈ L ⊓ _; exact z.2)⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext <| by
        change π ⟨(z₁.1 : E) + (z₂.1 : E), _⟩ = π ⟨z₁.1, z₁.2.2⟩ + π ⟨z₂.1, z₂.2.2⟩
        exact map_add π ⟨z₁.1, z₁.2.2⟩ ⟨z₂.1, z₂.2.2⟩
      map_smul' := fun c z ↦ Subtype.ext <| by
        change π ⟨c • (z.1 : E), _⟩ = c • π ⟨z.1, z.2.2⟩
        exact map_smul π c ⟨z.1, z.2.2⟩ }
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun z h0 ↦ by
    have hzU := (reductionProjCLM_eq_zero_iff ω W hW_cl hW_cofg L₀ hL₀_disj _).mp
      (congrArg Subtype.val h0)
    exact Subtype.ext (hDisj.le_bot ⟨z.2.1, hzU⟩)
  have hsurj : Function.Surjective f := fun y ↦ by
    obtain ⟨w, hwU, hwuL⟩ :=
      (mem_reducedEndpointSubspace_iff ω W hW_cl hW_cofg L₀ hL₀_disj L y.1).mp y.2
    refine ⟨⟨(y.1 : E) + w, hwuL, Submodule.add_mem_sup y.1.2 hwU⟩, Subtype.ext ?_⟩
    exact reductionProjCLM_add_mem ω W hW_cl hW_cofg L₀ hL₀_disj y.1 hwU
  LinearEquiv.ofBijective f ⟨hinj, hsurj⟩

@[simp] theorem coe_reducedEndpointPreEquiv_apply {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E)
    (W : Submodule ℝ E) (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W)) {L : Submodule ℝ E}
    (hDisj : Disjoint L (ω.toSymplecticForm.orthogonal W))
    (z : ↥(L ⊓ (L₀.1 ⊔ ω.toSymplecticForm.orthogonal W))) :
    (reducedEndpointPreEquiv ω W hW_cl hW_cofg L₀ hL₀_disj hDisj z).1 =
      reductionProjCLM ω W hW_cl hW_cofg L₀ hL₀_disj ⟨z.1, z.2.2⟩ := rfl

/-- Repaired Theorem 1.2 Item 3 endpoint bilinear form `q_L` on `E_L = π(L ∩ (L₀ + W^{⊥_ω}))`,
defined via `(π|_{\tilde{E}_L})^{-1} : E_L ≃ₗ[ℝ] \tilde{E}_L` as
`q_L[u, v] = ω((π|_{\tilde{E}_L})^{-1} u, v)`. -/
def reducedEndpointForm {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W)) {L : Submodule ℝ E}
    (hDisj : Disjoint L (ω.toSymplecticForm.orthogonal W)) :
    LinearMap.BilinForm ℝ ↥(reducedEndpointSubspace ω W hW_cl hW_cofg L₀ hL₀_disj L) :=
  let e := reducedEndpointPreEquiv ω W hW_cl hW_cofg L₀ hL₀_disj hDisj
  { toFun := fun u ↦
      { toFun := fun v ↦ ω (e.symm u : E) (v.1 : E)
        map_add' := fun v₁ v₂ ↦ map_add (ω.toContinuousBilin (e.symm u : E)) _ _
        map_smul' := fun c v ↦ by
          change ω.toContinuousBilin (e.symm u : E) (c • (v.1 : E)) =
            c • ω.toContinuousBilin (e.symm u : E) (v.1 : E)
          rw [map_smul] }
    map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
      have he : e.symm (u₁ + u₂) = e.symm u₁ + e.symm u₂ := map_add e.symm u₁ u₂
      change ω.toContinuousBilin (e.symm (u₁ + u₂) : E) (v.1 : E) =
        ω.toContinuousBilin (e.symm u₁ : E) (v.1 : E) +
          ω.toContinuousBilin (e.symm u₂ : E) (v.1 : E)
      rw [he]; change ω.toContinuousBilin ((e.symm u₁ : E) + (e.symm u₂ : E)) (v.1 : E) = _
      rw [map_add, add_apply]
    map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
      have he : e.symm (c • u) = c • e.symm u := map_smul e.symm c u
      change ω.toContinuousBilin (e.symm (c • u) : E) (v.1 : E) =
        c • ω.toContinuousBilin (e.symm u : E) (v.1 : E)
      rw [he]; change ω.toContinuousBilin (c • (e.symm u : E)) (v.1 : E) = _
      rw [map_smul]; rfl }

lemma reducedEndpointForm_apply {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W)) {L : Submodule ℝ E}
    (hDisj : Disjoint L (ω.toSymplecticForm.orthogonal W))
    (u v : ↥(reducedEndpointSubspace ω W hW_cl hW_cofg L₀ hL₀_disj L)) {w : E}
    (hwU : w ∈ ω.toSymplecticForm.orthogonal W) (hmem : (u.1 : E) + w ∈ L) :
    reducedEndpointForm ω W hW_cl hW_cofg L₀ hL₀_disj hDisj u v =
      ω ((u.1 : E) + w) (v.1 : E) := by
  let e := reducedEndpointPreEquiv ω W hW_cl hW_cofg L₀ hL₀_disj hDisj
  let z : ↥(L ⊓ (L₀.1 ⊔ ω.toSymplecticForm.orthogonal W)) :=
    ⟨(u.1 : E) + w, hmem, Submodule.add_mem_sup u.1.2 hwU⟩
  have hez : e z = u := Subtype.ext <| by
    rw [coe_reducedEndpointPreEquiv_apply]
    exact reductionProjCLM_add_mem ω W hW_cl hW_cofg L₀ hL₀_disj u.1 hwU
  have hsymm : e.symm u = z := (e.symm_apply_eq).mpr hez.symm
  change ω.toContinuousBilin (e.symm u : E) (v.1 : E) =
    ω.toContinuousBilin ((u.1 : E) + w) (v.1 : E)
  rw [hsymm]

/-- Finite-dimensionality of `reducedEndpointSubspace` when `L₀.1 ⊓ L` is finite-dimensional. -/
lemma finiteDimensional_reducedEndpointSubspace {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E)
    (W : Submodule ℝ E) (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W)) {L : Submodule ℝ E}
    (hfin : FiniteDimensional ℝ ↥(L₀.1 ⊓ L)) :
    FiniteDimensional ℝ ↥(reducedEndpointSubspace ω W hW_cl hW_cofg L₀ hL₀_disj L) := by
  have : W.CoFG := hW_cofg
  have : FiniteDimensional ℝ ↥(ω.toSymplecticForm.orthogonal W) :=
    finiteDimensional_orthogonal_symplectic ω hW_cl
  have : FiniteDimensional ℝ ↥(L₀.1 ⊓ L) := hfin
  let π := reductionProjCLM ω W hW_cl hW_cofg L₀ hL₀_disj
  let S_pre := (L ⊓ (L₀.1 ⊔ ω.toSymplecticForm.orthogonal W)).comap
    (L₀.1 ⊔ ω.toSymplecticForm.orthogonal W).subtype
  let f : S_pre →ₗ[ℝ] ↥(ω.toSymplecticForm.orthogonal W) :=
    { toFun := fun z ↦ ⟨(z.1 : E) - (π z.1 : E),
        sub_coe_reductionProjCLM_mem ω W hW_cl hW_cofg L₀ hL₀_disj z.1⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext <| by
        change ((z₁.1 + z₂.1 : ↥(L₀.1 ⊔ _)) : E) - (π (z₁.1 + z₂.1) : E) =
          ((z₁.1 : E) - (π z₁.1 : E)) + ((z₂.1 : E) - (π z₂.1 : E))
        rw [map_add, Submodule.coe_add, Submodule.coe_add]
        abel
      map_smul' := fun c z ↦ Subtype.ext <| by
        change ((c • z.1 : ↥(L₀.1 ⊔ _)) : E) - (π (c • z.1) : E) =
          c • ((z.1 : E) - (π z.1 : E))
        rw [map_smul, Submodule.coe_smul, Submodule.coe_smul, smul_sub] }
  have hker_fin : FiniteDimensional ℝ f.ker := by
    let g : f.ker →ₗ[ℝ] ↥(L₀.1 ⊓ L) :=
      { toFun := fun z ↦ ⟨(π z.1.1 : E), (π z.1.1).2, by
          have h0 : (z.1.1 : E) - (π z.1.1 : E) = 0 := congrArg Subtype.val z.2
          rw [← sub_eq_zero.mp h0]; exact z.1.2.1⟩
        map_add' := fun x y ↦ Subtype.ext <| by
          change (π (x.1.1 + y.1.1) : E) = (π x.1.1 : E) + (π y.1.1 : E)
          rw [map_add, Submodule.coe_add]
        map_smul' := fun c x ↦ Subtype.ext <| by
          change (π (c • x.1.1) : E) = c • (π x.1.1 : E)
          rw [map_smul, Submodule.coe_smul] }
    have hinj : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun z hz ↦ by
      have hπ0 : (π z.1.1 : E) = 0 := congrArg Subtype.val hz
      have h0 : (z.1.1 : E) - (π z.1.1 : E) = 0 := congrArg Subtype.val z.2
      exact Subtype.ext (Subtype.ext (Subtype.ext (by rw [hπ0, sub_zero] at h0; exact h0)))
    exact (LinearEquiv.ofInjective g hinj).symm.finiteDimensional
  have hrange_fin : FiniteDimensional ℝ f.range :=
    Submodule.finiteDimensional_of_le (le_top : f.range ≤ ⊤)
  have hquot_fin : FiniteDimensional ℝ (S_pre ⧸ f.ker) :=
    f.quotKerEquivRange.symm.finiteDimensional
  have hS_fin : FiniteDimensional ℝ S_pre := Module.Finite.of_submodule_quotient f.ker
  change FiniteDimensional ℝ ↥(S_pre.map (π : _ →ₗ[ℝ] L₀.1))
  exact Module.Finite.map S_pre (π : _ →ₗ[ℝ] L₀.1)

end EndpointProjection

section ChartIdentities

private lemma bilinSpectralFlow_congr_hilbertable {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [IsHilbertable ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [IsHilbertable ℝ F] (e : F ≃L[ℝ] E) (Q : ℝ → E →L[ℝ] E →L[ℝ] ℝ) (a b : ℝ) (hab : a ≤ b)
    (hcont : ContinuousOn Q (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, (Q s).toBilinForm.IsSymm ∧ (Q s).IsFredholm) :
    ContinuousLinearMap.bilinSpectralFlow (fun s ↦ (Q s).congrBilin e) a b =
      ContinuousLinearMap.bilinSpectralFlow Q a b := by
  let H₀ := HilbertableModel ℝ E
  let e₀ : H₀ ≃L[ℝ] E := (IsHilbertable.modelEquiv ℝ E).symm
  let eF : H₀ ≃L[ℝ] F := e₀.trans e.symm
  have hcontF : ContinuousOn (fun s ↦ (Q s).congrBilin e) (Set.Icc a b) :=
    continuousOn_congrBilin e hcont
  have hFredF : ∀ s ∈ Set.Icc a b,
      ((Q s).congrBilin e).toBilinForm.IsSymm ∧ ((Q s).congrBilin e).IsFredholm := fun s hs ↦
    ⟨(isSymm_toBilinForm_congrBilin_iff e _).mpr (hFred s hs).1,
     (isFredholm_congrBilin_iff e _).mpr (hFred s hs).2⟩
  rw [bilinSpectralFlow_eq_spectralFlow eF _ a b hab hcontF hFredF,
    bilinSpectralFlow_eq_spectralFlow e₀ Q a b hab hcont hFred]
  refine spectralFlow_congr_eqOn
    (L₁ := fun s ↦ (((Q s).congrBilin e).congrBilin eF).rieszOp)
    (L₂ := fun s ↦ ((Q s).congrBilin e₀).rieszOp) fun s _ ↦ ?_
  have hQeq : ((Q s).congrBilin e).congrBilin eF = (Q s).congrBilin e₀ := by
    ext u v
    simp only [congrBilin_apply, eF, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  dsimp only; rw [hQeq]

/-- Chart identity 1 (`sectionproofreduction`): `(graphBilinForm L₀ L₁ L).ker` maps via
`L₀.1.subtype` onto `L.1 ⊓ L₀.1`. -/
lemma graphBilinForm_ker_map {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ω : ContinuousSymplecticForm E)
    {L₀ L₁ L : HilbertableLagrangianGrassmannian ω} (hL₁_compl : IsCompl L₀.1 L₁.1)
    (hL_mem : IsCompl L.1 L₁.1) :
    (graphBilinForm L₀ L₁ L).ker.map L₀.1.subtype = L.1 ⊓ L₀.1 := by
  let T := graphOp L₀ L₁ L
  have hL_graph : CodimGrassmannian.graphSubmodule T = L.1 :=
    graphSubmodule_graphOp_eq hL₁_compl hL_mem
  ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, coe_coe, Submodule.mem_inf,
    Submodule.coe_subtype, ContinuousLinearMap.ext_iff]
  refine ⟨fun ⟨u, hu, hux⟩ ↦ ?_, fun ⟨hxL, hxL₀⟩ ↦ ⟨⟨x, hxL₀⟩, fun v ↦ ?_, rfl⟩⟩
  · have hTu : (T u : E) ∈ ω.toSymplecticForm.orthogonal L₀.1 := by
      rw [TauCeti.SymplecticForm.mem_orthogonal_iff]; intro v hv
      have h0 : graphBilinForm L₀ L₁ L u ⟨v, hv⟩ = 0 := hu ⟨v, hv⟩
      rw [graphBilinForm_apply] at h0
      change ω.toContinuousBilin v (T u : E) = 0
      rw [ω.skew_symm, h0, neg_zero]
    rw [eq_orthogonal_of_isLag_thm L₀.2] at hTu
    have hTu0 : (T u : E) = 0 := hL₁_compl.disjoint.le_bot ⟨hTu, (T u).2⟩
    have hu_L : (u : E) ∈ L.1 := by
      have hsum : (u : E) + (T u : E) ∈ L.1 := by rw [← hL_graph]; exact ⟨u, rfl⟩
      rwa [hTu0, add_zero] at hsum
    exact ⟨hux ▸ hu_L, hux ▸ u.2⟩
  · rw [← hL_graph] at hxL
    obtain ⟨y, hy⟩ := hxL
    have hy' : (y : E) + (T y : E) = x := hy
    have hTy0 : (T y : E) = 0 := hL₁_compl.disjoint.le_bot ⟨by
      rw [show (T y : E) = x - (y : E) from eq_sub_of_add_eq' hy']
      exact L₀.1.sub_mem hxL₀ y.2, (T y).2⟩
    have hyx : (y : E) = x := by rw [← hy', hTy0, add_zero]
    have hTx0 : T ⟨x, hxL₀⟩ = 0 := Subtype.ext <| by
      have hy_eq : (⟨x, hxL₀⟩ : L₀.1) = y := Subtype.ext hyx.symm
      rw [hy_eq]; exact hTy0
    rw [graphBilinForm_apply]; change ω.toContinuousBilin (T ⟨x, hxL₀⟩ : E) (v : E) = 0
    rw [hTx0, Submodule.coe_zero, map_zero, zero_apply]

/-- Chart identity 2 (`sectionproofreduction`): `(graphBilinForm L₀ L₁ L).toBilinForm.orthogonal V`
equals `reducedEndpointSubspace ω W hW_cl hW_cofg L₀ hL₀_disj L.1` when `W^{⊥_ω} ≤ L₁`. -/
lemma orthogonal_graphBilinForm_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) {W : Submodule ℝ E}
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    {L₀ L₁ L : HilbertableLagrangianGrassmannian ω}
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W))
    (hL₁_compl : IsCompl L₀.1 L₁.1) (hU_L₁ : ω.toSymplecticForm.orthogonal W ≤ L₁.1)
    (hL_mem : IsCompl L.1 L₁.1) :
    (graphBilinForm L₀ L₁ L).toBilinForm.orthogonal (W.comap L₀.1.subtype) =
      reducedEndpointSubspace ω W hW_cl hW_cofg L₀ hL₀_disj L.1 := by
  have : W.CoFG := hW_cofg
  let U := ω.toSymplecticForm.orthogonal W
  let T := graphOp L₀ L₁ L
  have hL_graph : CodimGrassmannian.graphSubmodule T = L.1 :=
    graphSubmodule_graphOp_eq hL₁_compl hL_mem
  have hL₀_orth : ω.toSymplecticForm.orthogonal (L₀.1 ⊓ W) = L₀.1 ⊔ U :=
    orthogonal_inf_subspace_eq_sup_orthogonal ω hW_cl L₀.2 hL₀_disj
  have hsymQ := isSymm_graphBilinForm hL₁_compl hL_mem
  ext u
  rw [LinearMap.BilinForm.mem_orthogonal_iff,
    mem_reducedEndpointSubspace_iff ω W hW_cl hW_cofg L₀ hL₀_disj]
  refine ⟨fun hu ↦ ?_, fun ⟨w, hwU, hwuL⟩ v hv ↦ ?_⟩
  · have hTu_orth : (T u : E) ∈ ω.toSymplecticForm.orthogonal (L₀.1 ⊓ W) := by
      rw [TauCeti.SymplecticForm.mem_orthogonal_iff]; intro v ⟨hvL₀, hvW⟩
      have h0 : (graphBilinForm L₀ L₁ L).toBilinForm ⟨v, hvL₀⟩ u = 0 := hu ⟨v, hvL₀⟩ hvW
      rw [hsymQ.eq ⟨v, hvL₀⟩ u, toBilinForm_apply, graphBilinForm_apply] at h0
      change ω.toContinuousBilin v (T u : E) = 0
      rw [ω.skew_symm, h0, neg_zero]
    rw [hL₀_orth] at hTu_orth
    obtain ⟨a, haL₀, w, hwU, hsum⟩ := Submodule.mem_sup.mp hTu_orth
    have ha0 : a = 0 := hL₁_compl.disjoint.le_bot
      ⟨haL₀, by
        rw [show a = (T u : E) - w from eq_sub_of_add_eq hsum]
        exact L₁.1.sub_mem (T u).2 (hU_L₁ hwU)⟩
    have hTu_eq : (T u : E) = w := by rw [← hsum, ha0, zero_add]
    refine ⟨(T u : E), hTu_eq ▸ hwU, ?_⟩
    rw [← hL_graph]; exact ⟨u, rfl⟩
  · have hwu_graph : (u : E) + w ∈ CodimGrassmannian.graphSubmodule T := hL_graph.symm ▸ hwuL
    obtain ⟨y, hy⟩ := hwu_graph
    have hy' : (y : E) + (T y : E) = (u : E) + w := hy
    have hyu : y = u := Subtype.ext <| sub_eq_zero.mp <| hL₁_compl.disjoint.le_bot
      ⟨L₀.1.sub_mem y.2 u.2, by
        rw [show (y : E) - (u : E) = w - (T y : E) from by
          calc (y : E) - (u : E) = (y : E) + (T y : E) - (u : E) - (T y : E) := by abel
            _ = (u : E) + w - (u : E) - (T y : E) := by rw [hy']
            _ = w - (T y : E) := by abel]
        exact L₁.1.sub_mem (hU_L₁ hwU) (T y).2⟩
    have hTw : (T u : E) = w := add_left_cancel (hyu ▸ hy')
    rw [hsymQ.eq v u, toBilinForm_apply, graphBilinForm_apply, hTw]
    change ω.toContinuousBilin w (v : E) = 0
    rw [ω.skew_symm, neg_eq_zero]
    exact (TauCeti.SymplecticForm.mem_orthogonal_iff.mp hwU) (v : E) hv

/-- Chart identity 3 (`sectionproofreduction`): `graphBilinForm L₀ L₁ L` restricted to
`V^{⊥_Q} = reducedEndpointSubspace ... L.1` coincides with `reducedEndpointForm` (`q_L`). -/
lemma graphBilinForm_eq_reducedEndpointForm {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) {W : Submodule ℝ E}
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    {L₀ L₁ L : HilbertableLagrangianGrassmannian ω}
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W))
    (hL₁_compl : IsCompl L₀.1 L₁.1) (hU_L₁ : ω.toSymplecticForm.orthogonal W ≤ L₁.1)
    (hL_mem : IsCompl L.1 L₁.1) (hDisj : Disjoint L.1 (ω.toSymplecticForm.orthogonal W))
    (u v : ↥(reducedEndpointSubspace ω W hW_cl hW_cofg L₀ hL₀_disj L.1)) :
    graphBilinForm L₀ L₁ L u.1 v.1 =
      reducedEndpointForm ω W hW_cl hW_cofg L₀ hL₀_disj hDisj u v := by
  let T := graphOp L₀ L₁ L
  have hL_graph : CodimGrassmannian.graphSubmodule T = L.1 :=
    graphSubmodule_graphOp_eq hL₁_compl hL_mem
  have hu_orth : u.1 ∈ (graphBilinForm L₀ L₁ L).toBilinForm.orthogonal (W.comap L₀.1.subtype) := by
    rw [orthogonal_graphBilinForm_eq ω hW_cl hW_cofg hL₀_disj hL₁_compl hU_L₁ hL_mem]
    exact u.2
  obtain ⟨w, hwU, hwuL⟩ :=
    (mem_reducedEndpointSubspace_iff ω W hW_cl hW_cofg L₀ hL₀_disj L.1 u.1).mp u.2
  have hwu_graph : (u.1 : E) + w ∈ CodimGrassmannian.graphSubmodule T := hL_graph.symm ▸ hwuL
  obtain ⟨y, hy⟩ := hwu_graph
  have hy' : (y : E) + (T y : E) = (u.1 : E) + w := hy
  have hyu : y = u.1 := Subtype.ext <| sub_eq_zero.mp <| hL₁_compl.disjoint.le_bot
    ⟨L₀.1.sub_mem y.2 u.1.2, by
      rw [show (y : E) - (u.1 : E) = w - (T y : E) from by
        calc (y : E) - (u.1 : E) = (y : E) + (T y : E) - (u.1 : E) - (T y : E) := by abel
          _ = (u.1 : E) + w - (u.1 : E) - (T y : E) := by rw [hy']
          _ = w - (T y : E) := by abel]
      exact L₁.1.sub_mem (hU_L₁ hwU) (T y).2⟩
  have hTw : (T u.1 : E) = w := add_left_cancel (hyu ▸ hy')
  rw [reducedEndpointForm_apply ω W hW_cl hW_cofg L₀ hL₀_disj hDisj u v hwU hwuL,
    graphBilinForm_apply]
  have hω₀ : ω.toContinuousBilin (u.1 : E) (v.1 : E) = 0 := by
    have hv_orth : (v.1 : E) ∈ ω.toSymplecticForm.orthogonal L₀.1 := by
      rw [eq_orthogonal_of_isLag_thm L₀.2]; exact v.1.2
    exact (TauCeti.SymplecticForm.mem_orthogonal_iff.mp hv_orth) (u.1 : E) u.1.2
  change ω.toContinuousBilin (T u.1 : E) (v.1 : E) =
    ω.toContinuousBilin ((u.1 : E) + w) (v.1 : E)
  rw [map_add, add_apply, hω₀, zero_add, hTw]

private lemma finrank_rad_map_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) {W : Submodule ℝ E}
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    {L₀ L₁ L : HilbertableLagrangianGrassmannian ω}
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W))
    (hL₁_compl : IsCompl L₀.1 L₁.1) (hU_L₁ : ω.toSymplecticForm.orthogonal W ≤ L₁.1)
    (hL_mem : IsCompl L.1 L₁.1) :
    Module.finrank ℝ
        ↥(W.comap L₀.1.subtype ⊓
          (graphBilinForm L₀ L₁ L).toBilinForm.orthogonal (W.comap L₀.1.subtype)) =
      Module.finrank ℝ
        ↥(((L.1 ⊓ ((L₀.1 ⊓ W) ⊔ ω.toSymplecticForm.orthogonal W)).comap
            (L₀.1 ⊔ ω.toSymplecticForm.orthogonal W).subtype).map
          (reductionProjCLM ω W hW_cl hW_cofg L₀ hL₀_disj : _ →ₗ[ℝ] L₀.1)) := by
  let U := ω.toSymplecticForm.orthogonal W
  let π := reductionProjCLM ω W hW_cl hW_cofg L₀ hL₀_disj
  rw [orthogonal_graphBilinForm_eq ω hW_cl hW_cofg hL₀_disj hL₁_compl hU_L₁ hL_mem]
  have hsub : W.comap L₀.1.subtype ⊓ reducedEndpointSubspace ω W hW_cl hW_cofg L₀ hL₀_disj L.1 =
      ((L.1 ⊓ ((L₀.1 ⊓ W) ⊔ U)).comap (L₀.1 ⊔ U).subtype).map (π : _ →ₗ[ℝ] L₀.1) := by
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.coe_subtype,
      mem_reducedEndpointSubspace_iff, Submodule.mem_map, ContinuousLinearMap.coe_coe]
    refine ⟨fun ⟨hxW, w, hwU, hxwL⟩ ↦ ?_, fun ⟨z, ⟨hzL, hz_sup⟩, hzx⟩ ↦ ?_⟩
    · refine ⟨⟨(x : E) + w, Submodule.add_mem_sup x.2 hwU⟩, ⟨hxwL, ?_⟩,
        reductionProjCLM_add_mem ω W hW_cl hW_cofg L₀ hL₀_disj x hwU⟩
      exact Submodule.add_mem_sup ⟨x.2, hxW⟩ hwU
    · obtain ⟨a, ha, u, huU, hsum⟩ := Submodule.mem_sup.mp hz_sup
      have hxa : (x : E) = a := by
        have hzx' : π z = x := hzx
        have hπz := reductionProjCLM_add_mem_eq ω W hW_cl hW_cofg L₀ hL₀_disj z ⟨a, ha.1⟩
          ⟨u, huU⟩ hsum.symm
        exact congrArg Subtype.val (hzx'.symm.trans hπz)
      refine ⟨hxa ▸ ha.2, (z : E) - (x : E), ?_, ?_⟩
      · rw [← hzx]; exact sub_coe_reductionProjCLM_mem ω W hW_cl hW_cofg L₀ hL₀_disj z
      · rw [add_sub_cancel]; exact hzL
  rw [hsub]

private lemma finrank_ker_map_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    {L₀ L₁ L : HilbertableLagrangianGrassmannian ω} (hL₁_compl : IsCompl L₀.1 L₁.1)
    (hL_mem : IsCompl L.1 L₁.1) :
    Module.finrank ℝ ↥(W.comap L₀.1.subtype ⊓ (graphBilinForm L₀ L₁ L).ker) =
      Module.finrank ℝ ↥(L.1 ⊓ (L₀.1 ⊓ W)) := by
  have hmap : (W.comap L₀.1.subtype ⊓ (graphBilinForm L₀ L₁ L).ker).map L₀.1.subtype =
      L.1 ⊓ (L₀.1 ⊓ W) := by
    rw [Submodule.map_inf _ (Submodule.injective_subtype L₀.1),
      graphBilinForm_ker_map ω hL₁_compl hL_mem,
      Submodule.map_comap_eq, Submodule.range_subtype]
    ext x; simp only [Submodule.mem_inf]; tauto
  rw [← Submodule.finrank_map_subtype_eq L₀.1 _, hmap]

end ChartIdentities

section MainMaslovTheorem

/-- Reduced path `t ↦ q(ℓ(t) ∩ W)` in `FredholmLagrangianGrassmannian ω_red Lbar₀`, clamped to
`[a, b]` outside the interval via `Set.projIcc a b hab`. -/
def reductionPath {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W))
    (ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀) (a b : ℝ) (hab : a ≤ b)
    (hℓ_disj : ∀ t ∈ Set.Icc a b, Disjoint (ℓ t).1.1 (ω.toSymplecticForm.orthogonal W))
    (t : ℝ) :
    FredholmLagrangianGrassmannian
      (reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso)
      (reductionLag ω W hW_cl hW_cofg hW_coiso ⟨L₀, hL₀_disj⟩) :=
  let p := Set.projIcc a b hab t
  ⟨reductionLag ω W hW_cl hW_cofg hW_coiso ⟨(ℓ p.1).1, hℓ_disj p.1 p.2⟩,
   isFredholmPair_reductionLag ω W hW_cl hW_cofg hW_coiso (ℓ p.1).2⟩

theorem coe_reductionPath {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W))
    (ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀) (a b : ℝ) (hab : a ≤ b)
    (hℓ_disj : ∀ t ∈ Set.Icc a b, Disjoint (ℓ t).1.1 (ω.toSymplecticForm.orthogonal W))
    (t : ℝ) :
    (reductionPath ω W hW_cl hW_cofg hW_coiso L₀ hL₀_disj ℓ a b hab hℓ_disj t).1 =
      reductionLag ω W hW_cl hW_cofg hW_coiso
        ⟨(ℓ (Set.projIcc a b hab t).1).1, hℓ_disj _ (Set.projIcc a b hab t).2⟩ :=
  rfl

@[simp] theorem coe_reductionPath_of_mem {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W))
    (ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀) {a b : ℝ} (hab : a ≤ b)
    (hℓ_disj : ∀ t ∈ Set.Icc a b, Disjoint (ℓ t).1.1 (ω.toSymplecticForm.orthogonal W))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (reductionPath ω W hW_cl hW_cofg hW_coiso L₀ hL₀_disj ℓ a b hab hℓ_disj t).1 =
      reductionLag ω W hW_cl hW_cofg hW_coiso ⟨(ℓ t).1, hℓ_disj t ht⟩ := by
  dsimp only [reductionPath]
  congr 1; exact Subtype.ext (congrArg (fun x : Set.Icc a b ↦ (ℓ x.1).1)
    (Set.projIcc_of_mem hab ht))

/-- Continuity of `reductionPath` on `ℝ` (and hence on `[a, b]`) when `ℓ` is continuous on
`[a, b]`. -/
theorem continuous_reductionPath {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W))
    {ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn ℓ (Set.Icc a b))
    (hℓ_disj : ∀ t ∈ Set.Icc a b, Disjoint (ℓ t).1.1 (ω.toSymplecticForm.orthogonal W)) :
    Continuous (reductionPath ω W hW_cl hW_cofg hW_coiso L₀ hL₀_disj ℓ a b hab hℓ_disj) := by
  have hc : Continuous fun p : Set.Icc a b ↦ ℓ p.1 :=
    continuousOn_iff_continuous_domRestrict.mp hcont
  have hIcc_cont : Continuous fun p : Set.Icc a b ↦
      (⟨(ℓ p.1).1, hℓ_disj p.1 p.2⟩ : reductionDomain ω W) :=
    (continuous_subtype_val.comp hc).subtype_mk _
  exact ((continuous_reductionLag ω W hW_cl hW_cofg hW_coiso).comp
    (hIcc_cont.comp continuous_projIcc)).subtype_mk _

/-- Continuity of `reductionPath` on `[a, b]` when `ℓ` is continuous on `[a, b]`. -/
theorem continuousOn_reductionPath {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W))
    {ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn ℓ (Set.Icc a b))
    (hℓ_disj : ∀ t ∈ Set.Icc a b, Disjoint (ℓ t).1.1 (ω.toSymplecticForm.orthogonal W)) :
    ContinuousOn (reductionPath ω W hW_cl hW_cofg hW_coiso L₀ hL₀_disj ℓ a b hab hℓ_disj)
      (Set.Icc a b) :=
  (continuous_reductionPath ω W hW_cl hW_cofg hW_coiso L₀ hL₀_disj hab hcont hℓ_disj).continuousOn

/-- Compactness partition of `[a, b]` (`sectionproofreduction`): existence of a chart-covered
partition `(N, t, L₁)` for `ℓ` such that every `L₁ i` contains `W^{⊥_ω}`. -/
lemma exists_chart_partition_sup_orthogonal {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W))
    {ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn ℓ (Set.Icc a b))
    (hℓ_disj : ∀ t ∈ Set.Icc a b, Disjoint (ℓ t).1.1 (ω.toSymplecticForm.orthogonal W)) :
    ∃ (N : ℕ) (t : Fin (N + 1) → ℝ) (L₁ : Fin N → HilbertableLagrangianGrassmannian ω),
      IsChartCoveredPartition L₀ ℓ a b N t L₁ ∧
        ∀ i : Fin N, ω.toSymplecticForm.orthogonal W ≤ (L₁ i).1 := by
  let Lbar₀ := reductionLag ω W hW_cl hW_cofg hW_coiso ⟨L₀, hL₀_disj⟩
  have hex_pt (p : Set.Icc a b) :
      ∃ L₁ : HilbertableLagrangianGrassmannian ω,
        IsCompl L₀.1 L₁.1 ∧ IsCompl (ℓ p.1).1.1 L₁.1 ∧
          ω.toSymplecticForm.orthogonal W ≤ L₁.1 := by
    let Lp : reductionDomain ω W := ⟨(ℓ p.1).1, hℓ_disj p.1 p.2⟩
    have hFred := isFredholmPair_reductionLag ω W hW_cl hW_cofg hW_coiso (L₀ := ⟨L₀, hL₀_disj⟩)
      (L := Lp) (ℓ p.1).2
    obtain ⟨Lbar₁, hC₀, hCp⟩ :=
      FredholmLagrangianGrassmannian.exists_common_isCompl_lagrangian hFred.1 hFred.2.1
    let L₁ := liftLagrangianOfReduction ω W hW_cl hW_cofg hW_coiso Lbar₁
    exact ⟨L₁,
      (isCompl_liftLagrangianOfReduction_iff ω W hW_cl hW_cofg hW_coiso
        ⟨L₀, hL₀_disj⟩ Lbar₁).mpr hC₀,
      (isCompl_liftLagrangianOfReduction_iff ω W hW_cl hW_cofg hW_coiso Lp Lbar₁).mpr hCp,
      orthogonal_le_liftLagrangianOfReduction ω W hW_cl hW_cofg hW_coiso Lbar₁⟩
  let L₁_pt (p : Set.Icc a b) := Classical.choose (hex_pt p)
  have hL₁_pt (p : Set.Icc a b) := Classical.choose_spec (hex_pt p)
  have hcont_val : ContinuousOn (fun s ↦ (ℓ s).1) (Set.Icc a b) :=
    continuous_subtype_val.comp_continuousOn hcont
  have hnhds (p : Set.Icc a b) :
      (fun s ↦ (ℓ s).1) ⁻¹' {L : HilbertableLagrangianGrassmannian ω | IsCompl L.1 (L₁_pt p).1} ∈
        𝓝[Set.Icc a b] p.1 :=
    (hcont_val p.1 p.2) ((isOpen_graphChartDomain (L₁_pt p)).mem_nhds (hL₁_pt p).2.1)
  choose r hr using fun p : Set.Icc a b ↦ Metric.mem_nhdsWithin_iff.mp (hnhds p)
  obtain ⟨δ, hδpos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (c := fun p : Set.Icc a b ↦ Metric.ball p.1 (r p)) (fun _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr ⟨y, hy⟩).1⟩)
  obtain ⟨M, hM⟩ := exists_nat_gt ((b - a) / δ)
  let N : ℕ := M + 1; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos M)
  let t : Fin (N + 1) → ℝ := fun j ↦ a + (j.1 : ℝ) / (N : ℝ) * (b - a)
  have htl : t (Fin.last N) = b := by simp only [t, Fin.val_last]; field_simp [hN_pos.ne']; ring
  have ht_mono : ∀ j : Fin N, t j.castSucc ≤ t j.succ := fun j ↦ by
    dsimp only [t]; gcongr; exact Nat.le_succ j.1
  have ht_mem (j : Fin (N + 1)) : t j ∈ Set.Icc a b :=
    ⟨by dsimp only [t]; linarith [mul_nonneg (div_nonneg (Nat.cast_nonneg j.1) hN_pos.le)
          (sub_nonneg.mpr hab)],
     by rw [← htl]; dsimp only [t, Fin.val_last]; gcongr; exact Nat.le_of_lt_succ j.2⟩
  have hstep : (b - a) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]; rw [div_lt_iff₀ hδpos] at hM
    have : (M : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_self M)
    have : 0 ≤ b - a := sub_nonneg.mpr hab; nlinarith
  have hex (j : Fin N) := hleb (t j.castSucc) (ht_mem j.castSucc)
  let idx (j : Fin N) : Set.Icc a b := (hex j).choose
  refine ⟨N, t, fun j ↦ L₁_pt (idx j), ⟨by simp [t], htl, ht_mono,
    fun j ↦ (hL₁_pt (idx j)).1, fun j s hs ↦ ?_⟩, fun j ↦ (hL₁_pt (idx j)).2.2⟩
  exact ((hr (idx j)).2 ⟨(hex j).choose_spec (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    have : t j.succ - t j.castSucc = (b - a) / (N : ℝ) := by
      dsimp only [t, Fin.val_castSucc, Fin.val_succ]; push_cast; ring
    linarith [hs.2]),
    ⟨le_trans (ht_mem j.castSucc).1 hs.1, le_trans hs.2 (ht_mem j.succ).2⟩⟩ :
    IsCompl (ℓ s).1.1 (L₁_pt (idx j)).1)

/-- **Theorem 1.2 (`thmreduction` / Equation `(3)`)**: for a continuous path
`ℓ : [a, b] → FΛ_{L₀}(H)` disjoint from `W^{⊥_ω}` (`W` closed, finite-codimensional, coisotropic),
```
μ_{L₀}(ℓ, [a, b]) - μ_{Lbar₀}(ℓbar, [a, b])
  = ind q_a - ind q_b + dim π(ℓ(a) ∩ (V + W^{⊥_ω})) - dim π(ℓ(b) ∩ (V + W^{⊥_ω}))
    - dim(ℓ(a) ∩ V) + dim(ℓ(b) ∩ V),
```
where `V = L₀ ∩ W`, `π : L₀ + W^{⊥_ω} → L₀` is `reductionProjCLM`, and `q_t` is the repaired
Item 3 bilinear form `reducedEndpointForm` on `E_t = π(ℓ(t) ∩ (L₀ + W^{⊥_ω}))`. -/
theorem maslovIndex_sub_reduction_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] [SeparableSpace E] (ω : ContinuousSymplecticForm E)
    (W : Submodule ℝ E) (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) (L₀ : HilbertableLagrangianGrassmannian ω)
    (hL₀_disj : Disjoint L₀.1 (ω.toSymplecticForm.orthogonal W))
    {ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn ℓ (Set.Icc a b))
    (hℓ_disj : ∀ t ∈ Set.Icc a b, Disjoint (ℓ t).1.1 (ω.toSymplecticForm.orthogonal W)) :
    let ω_red := reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso
    let Lbar₀ := reductionLag ω W hW_cl hW_cofg hW_coiso ⟨L₀, hL₀_disj⟩
    let ℓbar := reductionPath ω W hW_cl hW_cofg hW_coiso L₀ hL₀_disj ℓ a b hab hℓ_disj
    let π := reductionProjCLM ω W hW_cl hW_cofg L₀ hL₀_disj
    let U := ω.toSymplecticForm.orthogonal W
    let V_amb := L₀.1 ⊓ W
    maslovIndex ω L₀ ℓ a b - maslovIndex ω_red Lbar₀ ℓbar a b =
      ((reducedEndpointForm ω W hW_cl hW_cofg L₀ hL₀_disj
          (hℓ_disj a (Set.left_mem_Icc.mpr hab))).negInertiaIndex ⊤ : ℤ) -
        ((reducedEndpointForm ω W hW_cl hW_cofg L₀ hL₀_disj
          (hℓ_disj b (Set.right_mem_Icc.mpr hab))).negInertiaIndex ⊤ : ℤ) +
        (Module.finrank ℝ ↥((((ℓ a).1.1 ⊓ (V_amb ⊔ U)).comap (L₀.1 ⊔ U).subtype).map
          (π : _ →ₗ[ℝ] L₀.1)) : ℤ) -
        (Module.finrank ℝ ↥((((ℓ b).1.1 ⊓ (V_amb ⊔ U)).comap (L₀.1 ⊔ U).subtype).map
          (π : _ →ₗ[ℝ] L₀.1)) : ℤ) -
        (Module.finrank ℝ ↥((ℓ a).1.1 ⊓ V_amb) : ℤ) +
        (Module.finrank ℝ ↥((ℓ b).1.1 ⊓ V_amb) : ℤ) := by
  intro ω_red Lbar₀ ℓbar π U V_amb
  have : W.CoFG := hW_cofg
  have : IsHilbertable ℝ L₀.1 := IsHilbertable.submodule L₀.instIsClosedVal
  let V : Submodule ℝ L₀.1 := W.comap L₀.1.subtype
  have hV_cl : IsClosed (V : Set L₀.1) := hW_cl.preimage continuous_subtype_val
  have hV_cofg : V.CoFG := by
    have : Module.Finite ℝ (E ⧸ W) := hW_cofg
    let f : (L₀.1 ⧸ V) →ₗ[ℝ] (E ⧸ W) := V.liftQ (W.mkQ ∘ₗ L₀.1.subtype) fun u hu ↦ by
      change W.mkQ (u : E) = 0; rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Module.Finite.of_injective f ((injective_iff_map_eq_zero f).mpr fun q hq ↦ by
      obtain ⟨u, rfl⟩ := V.mkQ_surjective q
      change W.mkQ (u : E) = 0 at hq
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq ⊢; exact hq)
  let eV := reductionChartPairEquiv ω W hW_cl hW_cofg hW_coiso ⟨L₀, hL₀_disj⟩
  obtain ⟨N, t, L₁, hPart, hU_L₁⟩ :=
    exists_chart_partition_sup_orthogonal ω W hW_cl hW_cofg hW_coiso L₀ hL₀_disj hab hcont hℓ_disj
  let Lbar₁ (i : Fin N) : HilbertableLagrangianGrassmannian ω_red :=
    reductionComplementLagrangian ω W hW_cl hW_cofg hW_coiso (hU_L₁ i)
  have hsub_i (i : Fin N) : Set.Icc (t i.castSucc) (t i.succ) ⊆ Set.Icc a b := fun s hs ↦
    ⟨le_trans (hPart.1 ▸ Fin.monotone_iff_le_succ.mpr hPart.2.2.1 (Fin.zero_le i.castSucc)) hs.1,
     le_trans hs.2 (hPart.2.1 ▸ Fin.monotone_iff_le_succ.mpr hPart.2.2.1 (Fin.le_last i.succ))⟩
  have hcongr (i : Fin N) :=
    graphBilinForm_reductionLag_congr ω hW_cl hW_cofg hW_coiso ⟨L₀, hL₀_disj⟩
      (hPart.2.2.2.1 i) (hU_L₁ i)
  have hPart_bar : IsChartCoveredPartition Lbar₀ ℓbar a b N t Lbar₁ := by
    refine ⟨hPart.1, hPart.2.1, hPart.2.2.1, fun i ↦ (hcongr i).1, fun i s hs ↦ ?_⟩
    have hs_ab := hsub_i i hs
    rw [coe_reductionPath_of_mem ω W hW_cl hW_cofg hW_coiso L₀ hL₀_disj ℓ hab hℓ_disj hs_ab]
    obtain ⟨hdom, hC_bar, _⟩ := (hcongr i).2 (ℓ s).1 (hPart.2.2.2.2 i s hs)
    exact hC_bar
  have hcont_bar : ContinuousOn ℓbar (Set.Icc a b) :=
    continuousOn_reductionPath ω W hW_cl hW_cofg hW_coiso L₀ hL₀_disj hab hcont hℓ_disj
  rw [maslovIndex_eq_sum_charts hab hcont hPart,
    maslovIndex_eq_sum_charts hab hcont_bar hPart_bar, ← Finset.sum_sub_distrib]
  let F (s : ℝ) (hs : s ∈ Set.Icc a b) : ℤ :=
    ((reducedEndpointForm ω W hW_cl hW_cofg L₀ hL₀_disj (hℓ_disj s hs)).negInertiaIndex ⊤ : ℤ) +
      (Module.finrank ℝ ↥((((ℓ s).1.1 ⊓ (V_amb ⊔ U)).comap (L₀.1 ⊔ U).subtype).map
        (π : _ →ₗ[ℝ] L₀.1)) : ℤ) -
      (Module.finrank ℝ ↥((ℓ s).1.1 ⊓ V_amb) : ℤ)
  have hterm (i : Fin N) :
      bilinSpectralFlow (fun s ↦ graphBilinForm L₀ (L₁ i) (ℓ s).1) (t i.castSucc) (t i.succ) -
        bilinSpectralFlow (fun s ↦ graphBilinForm Lbar₀ (Lbar₁ i) (ℓbar s).1)
          (t i.castSucc) (t i.succ) =
      F (t i.castSucc) (hsub_i i (Set.left_mem_Icc.mpr (hPart.2.2.1 i))) -
        F (t i.succ) (hsub_i i (Set.right_mem_Icc.mpr (hPart.2.2.1 i))) := by
    let Q_i : ℝ → L₀.1 →L[ℝ] L₀.1 →L[ℝ] ℝ := fun s ↦ graphBilinForm L₀ (L₁ i) (ℓ s).1
    have hcont_Qi : ContinuousOn Q_i (Set.Icc (t i.castSucc) (t i.succ)) := by
      let hChart := graphChartHomeomorph L₀ (L₁ i) (hPart.2.2.2.1 i)
      let domMap : Set.Icc (t i.castSucc) (t i.succ) → graphChartDomain (L₁ i) :=
        fun s ↦ ⟨(ℓ s.1).1, hPart.2.2.2.2 i s.1 s.2⟩
      have hdom_cont : Continuous domMap :=
        (continuous_subtype_val.comp
          (continuousOn_iff_continuous_domRestrict.mp (hcont.mono (hsub_i i)))).subtype_mk _
      exact continuousOn_iff_continuous_domRestrict.mpr
        ((continuous_subtype_val.comp (hChart.continuous.comp hdom_cont)).congr fun s ↦
          graphChartHomeomorph_coe L₀ (L₁ i) (hPart.2.2.2.1 i) (domMap s))
    have hFred_Qi : ∀ s ∈ Set.Icc (t i.castSucc) (t i.succ),
        (Q_i s).toBilinForm.IsSymm ∧ (Q_i s).IsFredholm := fun s hs ↦
      ⟨isSymm_graphBilinForm (hPart.2.2.2.1 i) (hPart.2.2.2.2 i s hs),
       (FredholmLagrangianGrassmannian.isFredholmPair_iff_isFredholm_graphBilinForm
         (hPart.2.2.2.1 i) (hPart.2.2.2.2 i s hs)).mp (ℓ s).2⟩
    have hcont_Qbar : ContinuousOn (fun s ↦ graphBilinForm Lbar₀ (Lbar₁ i) (ℓbar s).1)
        (Set.Icc (t i.castSucc) (t i.succ)) := by
      let hChart := graphChartHomeomorph Lbar₀ (Lbar₁ i) (hcongr i).1
      let domMap : Set.Icc (t i.castSucc) (t i.succ) → graphChartDomain (Lbar₁ i) :=
        fun s ↦ ⟨(ℓbar s.1).1, hPart_bar.2.2.2.2 i s.1 s.2⟩
      have hdom_cont : Continuous domMap :=
        (continuous_subtype_val.comp
          (continuousOn_iff_continuous_domRestrict.mp (hcont_bar.mono (hsub_i i)))).subtype_mk _
      exact continuousOn_iff_continuous_domRestrict.mpr
        ((continuous_subtype_val.comp (hChart.continuous.comp hdom_cont)).congr fun s ↦
          graphChartHomeomorph_coe Lbar₀ (Lbar₁ i) (hcongr i).1 (domMap s))
    have hFred_Qbar : ∀ s ∈ Set.Icc (t i.castSucc) (t i.succ),
        (graphBilinForm Lbar₀ (Lbar₁ i) (ℓbar s).1).toBilinForm.IsSymm ∧
        (graphBilinForm Lbar₀ (Lbar₁ i) (ℓbar s).1).IsFredholm := fun s hs ↦
      ⟨isSymm_graphBilinForm (hcongr i).1 (hPart_bar.2.2.2.2 i s hs),
       (FredholmLagrangianGrassmannian.isFredholmPair_iff_isFredholm_graphBilinForm
         (hcongr i).1 (hPart_bar.2.2.2.2 i s hs)).mp (ℓbar s).2⟩
    have hcongr_sf :
        bilinSpectralFlow (fun s ↦ graphBilinForm Lbar₀ (Lbar₁ i) (ℓbar s).1)
          (t i.castSucc) (t i.succ) =
        bilinSpectralFlow (fun s ↦ (Q_i s).restrictBilin V) (t i.castSucc) (t i.succ) := by
      have : IsHilbertable ℝ V := IsHilbertable.submodule hV_cl
      have heq_on : Set.EqOn
          (fun s ↦ (graphBilinForm Lbar₀ (Lbar₁ i) (ℓbar s).1).congrBilin eV)
          (fun s ↦ (Q_i s).restrictBilin V) (Set.Icc (t i.castSucc) (t i.succ)) := by
        intro s hs
        have hs_ab := hsub_i i hs
        have hbar_s : (ℓbar s).1 = reductionLag ω W hW_cl hW_cofg hW_coiso
            ⟨(ℓ s).1, hℓ_disj s hs_ab⟩ :=
          coe_reductionPath_of_mem ω W hW_cl hW_cofg hW_coiso L₀ hL₀_disj ℓ hab hℓ_disj hs_ab
        obtain ⟨hdom, _, hce⟩ := (hcongr i).2 (ℓ s).1 (hPart.2.2.2.2 i s hs)
        have hdom_eq : (⟨(ℓ s).1, hdom⟩ : reductionDomain ω W) = ⟨(ℓ s).1, hℓ_disj s hs_ab⟩ := rfl
        dsimp only; rw [hbar_s, ← hdom_eq]; exact hce
      have hsf_eq :
          bilinSpectralFlow (fun s ↦ (graphBilinForm Lbar₀ (Lbar₁ i) (ℓbar s).1).congrBilin eV)
            (t i.castSucc) (t i.succ) =
          bilinSpectralFlow (fun s ↦ (Q_i s).restrictBilin V) (t i.castSucc) (t i.succ) := by
        have he0 := (IsHilbertable.modelEquiv ℝ V).symm
        have hcont_L := continuousOn_congrBilin eV hcont_Qbar
        have hFred_L : ∀ s ∈ Set.Icc (t i.castSucc) (t i.succ),
            ((graphBilinForm Lbar₀ (Lbar₁ i) (ℓbar s).1).congrBilin eV).toBilinForm.IsSymm ∧
            ((graphBilinForm Lbar₀ (Lbar₁ i) (ℓbar s).1).congrBilin eV).IsFredholm :=
          fun s hs ↦
            ⟨(isSymm_toBilinForm_congrBilin_iff eV _).mpr (hFred_Qbar s hs).1,
             (isFredholm_congrBilin_iff eV _).mpr (hFred_Qbar s hs).2⟩
        have hcont_R := continuousOn_restrictBilin hcont_Qi V
        have hFred_R : ∀ s ∈ Set.Icc (t i.castSucc) (t i.succ),
            ((Q_i s).restrictBilin V).toBilinForm.IsSymm ∧ ((Q_i s).restrictBilin V).IsFredholm :=
          fun s hs ↦ ⟨isSymm_toBilinForm_restrictBilin (hFred_Qi s hs).1 V,
            (hFred_Qi s hs).2.restrictBilin hV_cl⟩
        rw [bilinSpectralFlow_eq_spectralFlow he0 _ _ _ (hPart.2.2.1 i) hcont_L hFred_L,
          bilinSpectralFlow_eq_spectralFlow he0 _ _ _ (hPart.2.2.1 i) hcont_R hFred_R]
        refine spectralFlow_congr_eqOn fun s hs ↦ ?_
        exact congrArg (fun B ↦ (B.congrBilin he0).rieszOp) (heq_on hs)
      have : IsHilbertable ℝ Lbar₀.1 := IsHilbertable.submodule Lbar₀.instIsClosedVal
      rw [← hsf_eq]
      exact (bilinSpectralFlow_congr_hilbertable eV _ (t i.castSucc) (t i.succ)
        (hPart.2.2.1 i) hcont_Qbar hFred_Qbar).symm
    rw [hcongr_sf]
    have hsf_res := spectralFlow_sub_restrictBilin_eq (hPart.2.2.1 i) hcont_Qi hFred_Qi V hV_cl
      hV_cofg
    have hpt (s : ℝ) (hs : s ∈ Set.Icc (t i.castSucc) (t i.succ)) :
        ((((Q_i s).restrictBilin ((Q_i s).toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex
            ⊤ : ℤ) +
          (Module.finrank ℝ ↥(V ⊓ (Q_i s).toBilinForm.orthogonal V) : ℤ) -
          (Module.finrank ℝ ↥(V ⊓ (Q_i s).ker) : ℤ) =
        F s (hsub_i i hs) := by
      have hs_ab := hsub_i i hs
      have horth_eq : (Q_i s).toBilinForm.orthogonal V =
          reducedEndpointSubspace ω W hW_cl hW_cofg L₀ hL₀_disj (ℓ s).1.1 :=
        orthogonal_graphBilinForm_eq ω hW_cl hW_cofg hL₀_disj (hPart.2.2.2.1 i) (hU_L₁ i)
          (hPart.2.2.2.2 i s hs)
      have hfin_E := finiteDimensional_reducedEndpointSubspace ω W hW_cl hW_cofg L₀ hL₀_disj
        (ℓ s).2.1
      have hfin_orth : FiniteDimensional ℝ ↥((Q_i s).toBilinForm.orthogonal V) := by
        rw [horth_eq]; exact hfin_E
      let ψ_orth : ↥((Q_i s).toBilinForm.orthogonal V) ≃ₗ[ℝ]
          ↥(reducedEndpointSubspace ω W hW_cl hW_cofg L₀ hL₀_disj (ℓ s).1.1) :=
        LinearEquiv.ofEq _ _ horth_eq
      have hind_eq :
          (((Q_i s).restrictBilin ((Q_i s).toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex
              ⊤ =
            (reducedEndpointForm ω W hW_cl hW_cofg L₀ hL₀_disj (hℓ_disj s hs_ab)).negInertiaIndex
              ⊤ :=
        negInertiaIndex_top_congr _ _ ψ_orth fun u v ↦
          graphBilinForm_eq_reducedEndpointForm ω hW_cl hW_cofg hL₀_disj (hPart.2.2.2.1 i)
            (hU_L₁ i) (hPart.2.2.2.2 i s hs) (hℓ_disj s hs_ab) (ψ_orth u) (ψ_orth v)
      have hrad_eq := finrank_rad_map_eq ω hW_cl hW_cofg hL₀_disj (hPart.2.2.2.1 i) (hU_L₁ i)
        (hPart.2.2.2.2 i s hs)
      have hker_eq := finrank_ker_map_eq ω W (hPart.2.2.2.1 i) (hPart.2.2.2.2 i s hs)
      dsimp only [F]; rw [hind_eq, hrad_eq, hker_eq]
    have ha_pt := hpt (t i.castSucc) (Set.left_mem_Icc.mpr (hPart.2.2.1 i))
    have hb_pt := hpt (t i.succ) (Set.right_mem_Icc.mpr (hPart.2.2.1 i))
    linarith only [hsf_res, ha_pt, hb_pt]
  have hsum :
      ∑ i : Fin N,
        (bilinSpectralFlow (fun s ↦ graphBilinForm L₀ (L₁ i) (ℓ s).1) (t i.castSucc) (t i.succ) -
          bilinSpectralFlow (fun s ↦ graphBilinForm Lbar₀ (Lbar₁ i) (ℓbar s).1)
            (t i.castSucc) (t i.succ)) =
      ∑ i : Fin N,
        (F (t i.castSucc) (hsub_i i (Set.left_mem_Icc.mpr (hPart.2.2.1 i))) -
          F (t i.succ) (hsub_i i (Set.right_mem_Icc.mpr (hPart.2.2.1 i)))) :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  have ht_mem_ab (j : Fin (N + 1)) : t j ∈ Set.Icc a b :=
    ⟨hPart.1 ▸ Fin.monotone_iff_le_succ.mpr hPart.2.2.1 (Fin.zero_le j),
     hPart.2.1 ▸ Fin.monotone_iff_le_succ.mpr hPart.2.2.1 (Fin.le_last j)⟩
  have htel :
      ∑ i : Fin N,
        (F (t i.castSucc) (ht_mem_ab i.castSucc) - F (t i.succ) (ht_mem_ab i.succ)) =
      F (t 0) (ht_mem_ab 0) - F (t (Fin.last N)) (ht_mem_ab (Fin.last N)) :=
    ContinuousLinearMap.fin_sum_sub N fun j ↦ F (t j) (ht_mem_ab j)
  rw [hsum, htel]
  have ht0_a : t 0 = a := hPart.1
  have htl_b : t (Fin.last N) = b := hPart.2.1
  have ha_eq : F (t 0) (ht_mem_ab 0) = F a (Set.left_mem_Icc.mpr hab) := by subst ht0_a; rfl
  have hb_eq : F (t (Fin.last N)) (ht_mem_ab (Fin.last N)) = F b (Set.right_mem_Icc.mpr hab) := by
    subst htl_b; rfl
  rw [ha_eq, hb_eq]; dsimp only [F]; ring

end MainMaslovTheorem

end Papers.arxiv_2410_06930

end
