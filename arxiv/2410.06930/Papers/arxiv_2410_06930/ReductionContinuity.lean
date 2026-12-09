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
public import Papers.arxiv_2410_06930.SymplecticReduction

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Continuity and Fredholm-Pair Preservation of Symplectic Reduction

Formalizes the second half of Section 4.2 of Henrique Vitório, *The Spectral Flow of a Restriction
to a Subspace and the Maslov Indices in a Symplectic Reduction* (`arXiv:2410.06930`):

* Lifting complementary Lagrangians from the symplectic reduction `W / W^{⊥_ω}` back to `E`
  (`liftLagrangianOfReduction`, `isCompl_liftLagrangianOfReduction_iff`), and existence of
  Lagrangian complements `L₁` of `L₀ ∈ reductionDomain ω W` containing `W^{⊥_ω}`
  (`exists_isCompl_lagrangian_sup_orthogonal`).
* Local graph-chart representation `graphBilinForm_reductionLag_congr` equating the reduced
  graph form on `W_red` with the restriction of the ambient graph form to `V = L₀ ∩ W` via the
  canonical equivalence `reductionChartPairEquiv`.
* Lemma `lemmareduction`: continuity (`continuous_reductionLag`) and Fredholm-pair preservation
  (`isFredholmPair_reductionLag`).

## Main declarations

* `liftLagrangianOfReduction`, `orthogonal_le_liftLagrangianOfReduction`,
  `liftLagrangianOfReduction_le`, `isCompl_liftLagrangianOfReduction_iff`:
  lifting Lagrangians from `(W_red, ω_red)` to `(E, ω)`.
* `exists_isCompl_lagrangian_sup_orthogonal`, `reductionComplementLagrangian`,
  `coe_reductionComplementLagrangian`, `liftLagrangianOfReduction_reductionComplementLagrangian`:
  existence and reduction of Lagrangian complements containing `W^{⊥_ω}`.
* `reductionChartPairEquiv`, `coe_reductionChartPairEquiv_apply`,
  `graphBilinForm_reductionLag_congr`, `continuous_reductionLag`,
  `isFredholmPair_reductionLag`: Lemma `lemmareduction` and its local chart claim.

## Source correspondence

Formalizes `Spectralflow_Maslovreduction.tex` (`sectionreduction`):
* `lemmareduction` and Claim: `exists_isCompl_lagrangian_sup_orthogonal`,
  `graphBilinForm_reductionLag_congr`, `continuous_reductionLag`, `isFredholmPair_reductionLag`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2410_06930

open Module Submodule Topology ContinuousLinearMap SpectralFlow
open HilbertableLagrangianGrassmannian
open scoped InnerProductSpace Papers.arxiv_2410_06930

universe u

section LiftingAndComplements

private lemma eq_orthogonal_of_isLag' {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : TauCeti.SymplecticForm V} {L : Submodule ℝ V} (hL : ω.IsLagrangian L) :
    ω.orthogonal L = L :=
  le_antisymm (TauCeti.SymplecticForm.isCoisotropic_iff_le.mp hL.isCoisotropic)
    (TauCeti.SymplecticForm.isIsotropic_iff_le.mp hL.isIsotropic)

private lemma isLag_iff_eq_orthogonal' {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : TauCeti.SymplecticForm V} {L : Submodule ℝ V} :
    ω.IsLagrangian L ↔ ω.orthogonal L = L :=
  ⟨eq_orthogonal_of_isLag', fun h ↦ TauCeti.SymplecticForm.isLagrangian_iff.mpr
    ⟨TauCeti.SymplecticForm.isIsotropic_iff_le.mpr h.symm.le,
     TauCeti.SymplecticForm.isCoisotropic_iff_le.mpr h.le⟩⟩

/-- Every Lagrangian `L₁` containing `W^{⊥_ω}` is contained in `W` (`W` closed `CoFG`). -/
lemma lagrangian_le_of_orthogonal_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) {W : Submodule ℝ E}
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    {L₁ : HilbertableLagrangianGrassmannian ω}
    (hU_L₁ : ω.toSymplecticForm.orthogonal W ≤ L₁.1) : L₁.1 ≤ W := by
  have : W.CoFG := hW_cofg
  rw [← orthogonal_orthogonal_symplectic ω (Or.inr ⟨hW_cl, inferInstance⟩)]
  exact (eq_orthogonal_of_isLag' L₁.2).symm.le.trans (ω.toSymplecticForm.orthogonal_le hU_L₁)

/-- Lifting a Lagrangian `Lbar` from the symplectic reduction `W / W^{⊥_ω}` to a Lagrangian
`q⁻¹(Lbar)` in `E` containing `W^{⊥_ω}` and contained in `W`. -/
def liftLagrangianOfReduction {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W)
    (Lbar : HilbertableLagrangianGrassmannian (reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso)) :
    HilbertableLagrangianGrassmannian ω :=
  ⟨(Lbar.1.comap (reductionQuotCLM ω W : W →ₗ[ℝ] _)).map W.subtype, by
    let ω_red := reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso
    rw [isLag_iff_eq_orthogonal']
    refine le_antisymm (fun z hz ↦ ?_) (fun x hx ↦ TauCeti.SymplecticForm.mem_orthogonal_iff.mpr
      fun y hy ↦ ?_)
    · rw [TauCeti.SymplecticForm.mem_orthogonal_iff] at hz
      have hz_W : z ∈ W := by
        have : W.CoFG := hW_cofg
        rw [← orthogonal_orthogonal_symplectic ω (Or.inr ⟨hW_cl, inferInstance⟩),
          TauCeti.SymplecticForm.mem_orthogonal_iff]
        intro u hu
        have hu_mem : u ∈ (Lbar.1.comap (reductionQuotCLM ω W : W →ₗ[ℝ] _)).map W.subtype := by
          have huW : u ∈ W := TauCeti.SymplecticForm.isCoisotropic_iff_le.mp hW_coiso hu
          refine ⟨⟨u, huW⟩, ?_, rfl⟩
          change reductionQuotCLM ω W ⟨u, huW⟩ ∈ Lbar.1
          have h0 : reductionQuotCLM ω W ⟨u, huW⟩ = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr
              ((TauCeti.SymplecticForm.mem_ker_restrict_iff ω.toSymplecticForm W).mpr hu)
          rw [h0]; exact Lbar.1.zero_mem
        exact hz u hu_mem
      refine ⟨⟨z, hz_W⟩, ?_, rfl⟩
      change reductionQuotCLM ω W ⟨z, hz_W⟩ ∈ Lbar.1
      rw [← eq_orthogonal_of_isLag' Lbar.2, TauCeti.SymplecticForm.mem_orthogonal_iff]
      intro q hq
      obtain ⟨w, hwq⟩ := Submodule.mkQ_surjective _ q
      have hwL : w ∈ Lbar.1.comap (reductionQuotCLM ω W : W →ₗ[ℝ] _) := by
        have hq' : reductionQuotCLM ω W w = q := hwq
        change reductionQuotCLM ω W w ∈ Lbar.1
        rwa [hq']
      have hzw := hz (w : E) ⟨w, hwL, rfl⟩
      have hq' : reductionQuotCLM ω W w = q := hwq
      change ω_red q (reductionQuotCLM ω W ⟨z, hz_W⟩) = 0
      rw [← hq', reducedSymplecticForm_mk]
      exact hzw
    · obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hy
      have hw_orth : reductionQuotCLM ω W w ∈ ω_red.toSymplecticForm.orthogonal Lbar.1 := by
        rw [eq_orthogonal_of_isLag' Lbar.2]; exact hw
      have h0 := (TauCeti.SymplecticForm.mem_orthogonal_iff.mp hw_orth)
        (reductionQuotCLM ω W v) hv
      change ω_red (reductionQuotCLM ω W v) (reductionQuotCLM ω W w) = 0 at h0
      rwa [reducedSymplecticForm_mk] at h0⟩

theorem orthogonal_le_liftLagrangianOfReduction {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E)
    (W : Submodule ℝ E) (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W)
    (Lbar : HilbertableLagrangianGrassmannian (reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso)) :
    ω.toSymplecticForm.orthogonal W ≤
      (liftLagrangianOfReduction ω W hW_cl hW_cofg hW_coiso Lbar).1 := by
  intro u hu
  have huW : u ∈ W := TauCeti.SymplecticForm.isCoisotropic_iff_le.mp hW_coiso hu
  refine ⟨⟨u, huW⟩, ?_, rfl⟩
  change reductionQuotCLM ω W ⟨u, huW⟩ ∈ Lbar.1
  have h0 : reductionQuotCLM ω W ⟨u, huW⟩ = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr
      ((TauCeti.SymplecticForm.mem_ker_restrict_iff ω.toSymplecticForm W).mpr hu)
  rw [h0]; exact Lbar.1.zero_mem

theorem liftLagrangianOfReduction_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W)
    (Lbar : HilbertableLagrangianGrassmannian (reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso)) :
    (liftLagrangianOfReduction ω W hW_cl hW_cofg hW_coiso Lbar).1 ≤ W :=
  Submodule.map_subtype_le W _

theorem isCompl_liftLagrangianOfReduction_iff {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E)
    (W : Submodule ℝ E) (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) (L : reductionDomain ω W)
    (Lbar : HilbertableLagrangianGrassmannian (reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso)) :
    IsCompl L.1.1 (liftLagrangianOfReduction ω W hW_cl hW_cofg hW_coiso Lbar).1 ↔
      IsCompl (reductionLag ω W hW_cl hW_cofg hW_coiso L).1 Lbar.1 := by
  let L₁ := liftLagrangianOfReduction ω W hW_cl hW_cofg hW_coiso Lbar
  have hL₁_orth : ω.toSymplecticForm.orthogonal W ≤ L₁.1 :=
    orthogonal_le_liftLagrangianOfReduction ω W hW_cl hW_cofg hW_coiso Lbar
  have hL₁_W : L₁.1 ≤ W := liftLagrangianOfReduction_le ω W hW_cl hW_cofg hW_coiso Lbar
  refine ⟨fun hC ↦ ⟨?_, ?_⟩, fun hC ↦ ⟨?_, ?_⟩⟩
  · rw [Submodule.disjoint_def]; intro y hy₀ hy₁
    obtain ⟨x, hx, rfl⟩ := (mem_reductionLagSubmodule_iff ω W L.1.1 _).mp hy₀
    have hxL₁ : x ∈ L₁.1 := ⟨⟨x, hx.2⟩, hy₁, rfl⟩
    have hx0 : x = 0 := hC.disjoint.le_bot ⟨hx.1, hxL₁⟩
    subst hx0; rfl
  · rw [codisjoint_iff, eq_top_iff]; intro y _
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ y
    have hw_top : (w : E) ∈ L.1.1 ⊔ L₁.1 := by rw [hC.sup_eq_top]; trivial
    obtain ⟨a, haL, b, hbL₁, hsum⟩ := Submodule.mem_sup.mp hw_top
    have haW : a ∈ W := by
      rw [show a = (w : E) - b from eq_sub_of_add_eq hsum]
      exact W.sub_mem w.2 (hL₁_W hbL₁)
    obtain ⟨⟨b', hb'W⟩, hb'Lbar, hb'eq⟩ := Submodule.mem_map.mp hbL₁
    have hq_eq : reductionQuotCLM ω W w =
        reductionQuotCLM ω W ⟨a, haW⟩ + reductionQuotCLM ω W ⟨b', hb'W⟩ := by
      rw [← map_add]; apply congrArg (reductionQuotCLM ω W)
      change b' = b at hb'eq
      subst hb'eq
      exact Subtype.ext hsum.symm
    change reductionQuotCLM ω W w ∈ (reductionLag ω W hW_cl hW_cofg hW_coiso L).1 ⊔ Lbar.1
    rw [hq_eq]
    exact Submodule.add_mem_sup
      ((mem_reductionLagSubmodule_iff ω W L.1.1 _).mpr ⟨a, ⟨haL, haW⟩, rfl⟩) hb'Lbar
  · rw [Submodule.disjoint_def]; intro x hxL hxL₁
    have hxW : x ∈ W := hL₁_W hxL₁
    have hqx₀ : reductionQuotCLM ω W ⟨x, hxW⟩ ∈ (reductionLag ω W hW_cl hW_cofg hW_coiso L).1 :=
      (mem_reductionLagSubmodule_iff ω W L.1.1 _).mpr ⟨x, ⟨hxL, hxW⟩, rfl⟩
    obtain ⟨⟨u, huW⟩, huLbar, hu_eq⟩ := Submodule.mem_map.mp hxL₁
    have hqx₁ : reductionQuotCLM ω W ⟨x, hxW⟩ ∈ Lbar.1 := by
      have heq : (⟨x, hxW⟩ : W) = ⟨u, huW⟩ := Subtype.ext hu_eq.symm
      rw [heq]; exact huLbar
    have hq0 : reductionQuotCLM ω W ⟨x, hxW⟩ = 0 := hC.disjoint.le_bot ⟨hqx₀, hqx₁⟩
    have hx_orth : x ∈ ω.toSymplecticForm.orthogonal W :=
      (TauCeti.SymplecticForm.mem_ker_restrict_iff ω.toSymplecticForm W).mp
        ((Submodule.Quotient.mk_eq_zero _).mp hq0)
    exact L.2.le_bot ⟨hxL, hx_orth⟩
  · rw [codisjoint_iff, eq_top_iff]; intro z _
    have hz_top : z ∈ W ⊔ L.1.1 := by
      have : W.CoFG := hW_cofg
      rw [sup_eq_top_of_disjoint_orthogonal ω hW_cl L.1.2 L.2]; trivial
    obtain ⟨w, hwW, x₀, hx₀L, rfl⟩ := Submodule.mem_sup.mp hz_top
    have hqw_top : reductionQuotCLM ω W ⟨w, hwW⟩ ∈
        (reductionLag ω W hW_cl hW_cofg hW_coiso L).1 ⊔ Lbar.1 := by
      rw [hC.sup_eq_top]; trivial
    obtain ⟨y₀, hy₀, y₁, hy₁, hqsum⟩ := Submodule.mem_sup.mp hqw_top
    obtain ⟨v, hv, hqv⟩ := (mem_reductionLagSubmodule_iff ω W L.1.1 _).mp hy₀
    obtain ⟨w₁, hw₁⟩ := Submodule.mkQ_surjective _ y₁
    have hw₁' : reductionQuotCLM ω W w₁ = y₁ := hw₁
    have hw₁Lbar : reductionQuotCLM ω W w₁ ∈ Lbar.1 := by rw [hw₁']; exact hy₁
    have hdiff_ker : ⟨w, hwW⟩ - (⟨v, hv.2⟩ + w₁) ∈
        LinearMap.ker (ω.toSymplecticForm.toBilinForm.restrict W) := by
      rw [← Submodule.Quotient.mk_eq_zero]; change reductionQuotCLM ω W _ = 0
      rw [map_sub, map_add, hw₁', hqv, hqsum, sub_self]
    have hdiff_orth : w - (v + (w₁ : E)) ∈ ω.toSymplecticForm.orthogonal W :=
      (TauCeti.SymplecticForm.mem_ker_restrict_iff ω.toSymplecticForm W).mp hdiff_ker
    have hw₁L₁ : (w₁ : E) ∈ L₁.1 := ⟨w₁, hw₁Lbar, rfl⟩
    have hdecomp : w + x₀ = (v + x₀) + ((w₁ : E) + (w - (v + (w₁ : E)))) := by abel
    rw [hdecomp]
    exact Submodule.add_mem_sup (L.1.1.add_mem hv.1 hx₀L)
      (L₁.1.add_mem hw₁L₁ (hL₁_orth hdiff_orth))

/-- For every `L₀ ∈ reductionDomain ω W`, there exists a complementary Lagrangian `L₁`
satisfying `ω.toSymplecticForm.orthogonal W ≤ L₁.1` (and `L₁.1 ≤ W`). -/
theorem exists_isCompl_lagrangian_sup_orthogonal {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E)
    {W : Submodule ℝ E} (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) (L₀ : reductionDomain ω W) :
    ∃ L₁ : HilbertableLagrangianGrassmannian ω,
      IsCompl L₀.1.1 L₁.1 ∧ ω.toSymplecticForm.orthogonal W ≤ L₁.1 ∧ L₁.1 ≤ W := by
  have : W.CoFG := hW_cofg
  let Lbar₀ := reductionLag ω W hW_cl hW_cofg hW_coiso L₀
  obtain ⟨Lbar₁, hCbar⟩ := HilbertableLagrangianGrassmannian.exists_isCompl_lagrangian Lbar₀
  refine ⟨liftLagrangianOfReduction ω W hW_cl hW_cofg hW_coiso Lbar₁,
    (isCompl_liftLagrangianOfReduction_iff ω W hW_cl hW_cofg hW_coiso L₀ Lbar₁).mpr hCbar,
    orthogonal_le_liftLagrangianOfReduction ω W hW_cl hW_cofg hW_coiso Lbar₁,
    liftLagrangianOfReduction_le ω W hW_cl hW_cofg hW_coiso Lbar₁⟩

/-- Symplectic reduction of a Lagrangian `L₁` satisfying `ω.toSymplecticForm.orthogonal W ≤ L₁.1`
(`L₁.1 ≤ W`), sending `L₁` to `q(L₁) ≤ W / W^{⊥_ω}`. -/
def reductionComplementLagrangian {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W)
    {L₁ : HilbertableLagrangianGrassmannian ω}
    (hU_L₁ : ω.toSymplecticForm.orthogonal W ≤ L₁.1) :
    HilbertableLagrangianGrassmannian (reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso) :=
  ⟨(L₁.1.comap W.subtype).map (reductionQuotCLM ω W : W →ₗ[ℝ] _), by
    let ω_red := reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso
    have hL₁_W : L₁.1 ≤ W := lagrangian_le_of_orthogonal_le ω hW_cl hW_cofg hU_L₁
    rw [isLag_iff_eq_orthogonal']
    refine le_antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · induction y using Submodule.Quotient.induction_on with
      | H w =>
        rw [TauCeti.SymplecticForm.mem_orthogonal_iff] at hy
        have hwL₁ : (w : E) ∈ ω.toSymplecticForm.orthogonal L₁.1 := by
          rw [TauCeti.SymplecticForm.mem_orthogonal_iff]; intro v hv
          have hy0 := hy (reductionQuotCLM ω W ⟨v, hL₁_W hv⟩) ⟨⟨v, hL₁_W hv⟩, hv, rfl⟩
          change ω_red (reductionQuotCLM ω W ⟨v, hL₁_W hv⟩) (reductionQuotCLM ω W w) = 0 at hy0
          rwa [reducedSymplecticForm_mk] at hy0
        rw [eq_orthogonal_of_isLag' L₁.2] at hwL₁
        exact ⟨w, hwL₁, rfl⟩
    · rw [TauCeti.SymplecticForm.mem_orthogonal_iff]; intro z hz
      obtain ⟨u, huL₁, rfl⟩ := Submodule.mem_map.mp hz
      obtain ⟨v, hvL₁, rfl⟩ := Submodule.mem_map.mp hy
      change ω_red (reductionQuotCLM ω W u) (reductionQuotCLM ω W v) = 0
      rw [reducedSymplecticForm_mk]
      exact (TauCeti.SymplecticForm.mem_orthogonal_iff.mp
        (by rw [eq_orthogonal_of_isLag' L₁.2]; exact hvL₁)) u.1 huL₁⟩

@[simp] theorem coe_reductionComplementLagrangian {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E)
    (W : Submodule ℝ E) (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W)
    {L₁ : HilbertableLagrangianGrassmannian ω}
    (hU_L₁ : ω.toSymplecticForm.orthogonal W ≤ L₁.1) :
    (reductionComplementLagrangian ω W hW_cl hW_cofg hW_coiso hU_L₁).1 =
      (L₁.1.comap W.subtype).map (reductionQuotCLM ω W : W →ₗ[ℝ] _) := rfl

theorem liftLagrangianOfReduction_reductionComplementLagrangian {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [IsHilbertable ℝ E]
    (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E) (hW_cl : IsClosed (W : Set E))
    (hW_cofg : W.CoFG) (hW_coiso : ω.toSymplecticForm.IsCoisotropic W)
    {L₁ : HilbertableLagrangianGrassmannian ω}
    (hU_L₁ : ω.toSymplecticForm.orthogonal W ≤ L₁.1) :
    liftLagrangianOfReduction ω W hW_cl hW_cofg hW_coiso
      (reductionComplementLagrangian ω W hW_cl hW_cofg hW_coiso hU_L₁) = L₁ := by
  have hL₁_W : L₁.1 ≤ W := lagrangian_le_of_orthogonal_le ω hW_cl hW_cofg hU_L₁
  refine HilbertableLagrangianGrassmannian.ext ?_
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ⟨⟨x, hL₁_W hx⟩, ⟨⟨x, hL₁_W hx⟩, hx, rfl⟩, rfl⟩⟩
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨u, huL₁, huw⟩ := Submodule.mem_map.mp hw
  have huw' : Submodule.Quotient.mk u = Submodule.Quotient.mk w := huw
  have hdiff : (u : E) - (w : E) ∈ ω.toSymplecticForm.orthogonal W :=
    (TauCeti.SymplecticForm.mem_ker_restrict_iff ω.toSymplecticForm W).mp
      ((Submodule.Quotient.eq _).mp huw')
  change (w : E) ∈ L₁.1
  rw [show (w : E) = (u : E) - ((u : E) - (w : E)) by abel]
  exact L₁.1.sub_mem huL₁ (hU_L₁ hdiff)

end LiftingAndComplements

section ContinuityAndFredholm

private lemma continuous_restrictBilin_clm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (V : Submodule ℝ E) :
    Continuous fun Q : E →L[ℝ] E →L[ℝ] ℝ ↦ Q.restrictBilin V := by
  let rLin : (E →L[ℝ] E →L[ℝ] ℝ) →ₗ[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
    { toFun := fun B ↦ B.restrictBilin V
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  let rCLM : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
    LinearMap.mkContinuous rLin 1 fun B ↦
      opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg B)) fun u ↦
        opNorm_le_bound _ (mul_nonneg (mul_nonneg zero_le_one (norm_nonneg B)) (norm_nonneg u))
          fun v ↦ by
            change ‖B (u : E) (v : E)‖ ≤ 1 * ‖B‖ * ‖u‖ * ‖v‖
            rw [one_mul]; exact B.le_opNorm₂ (u : E) (v : E)
  exact rCLM.continuous

private lemma continuous_congrBilin_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : F ≃L[ℝ] E) :
    Continuous fun Q : E →L[ℝ] E →L[ℝ] ℝ ↦ Q.congrBilin e := by
  let cLin : (E →L[ℝ] E →L[ℝ] ℝ) →ₗ[ℝ] (F →L[ℝ] F →L[ℝ] ℝ) :=
    { toFun := fun B ↦ B.congrBilin e
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  let cCLM : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ) :=
    LinearMap.mkContinuous cLin (‖(e : F →L[ℝ] E)‖ ^ 2) fun B ↦
      opNorm_le_bound _ (mul_nonneg (sq_nonneg _) (norm_nonneg B)) fun u ↦
        opNorm_le_bound _ (mul_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg B)) (norm_nonneg u))
          fun v ↦ by
            change ‖B (e u) (e v)‖ ≤ ‖(e : F →L[ℝ] E)‖ ^ 2 * ‖B‖ * ‖u‖ * ‖v‖
            calc ‖B (e u) (e v)‖ ≤ ‖B‖ * ‖e u‖ * ‖e v‖ := B.le_opNorm₂ (e u) (e v)
              _ ≤ ‖B‖ * (‖(e : F →L[ℝ] E)‖ * ‖u‖) * (‖(e : F →L[ℝ] E)‖ * ‖v‖) := by
                  gcongr <;> exact ContinuousLinearMap.le_opNorm (e : F →L[ℝ] E) _
              _ = ‖(e : F →L[ℝ] E)‖ ^ 2 * ‖B‖ * ‖u‖ * ‖v‖ := by ring
  exact cCLM.continuous

/-- Canonical continuous linear equivalence `L₀ ∩ W ≃L[ℝ] q(L₀ ∩ W)` for `L₀ ∈ reductionDomain`. -/
def reductionChartPairEquiv {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) (L₀ : reductionDomain ω W) :
    (W.comap L₀.1.1.subtype) ≃L[ℝ] (reductionLag ω W hW_cl hW_cofg hW_coiso L₀).1 := by
  let V : Submodule ℝ L₀.1.1 := W.comap L₀.1.1.subtype
  have hV_cl : IsClosed (V : Set L₀.1.1) := hW_cl.preimage continuous_subtype_val
  have : CompleteSpace V := hV_cl.completeSpace_coe
  let Lbar₀ := reductionLag ω W hW_cl hW_cofg hW_coiso L₀
  have : CompleteSpace Lbar₀.1 := Lbar₀.instIsClosedVal.completeSpace_coe
  let toW : V →L[ℝ] W := (L₀.1.1.subtypeL ∘L V.subtypeL).codRestrict W fun v ↦ v.2
  let φ_lin : V →L[ℝ] Lbar₀.1 := (reductionQuotCLM ω W ∘L toW).codRestrict Lbar₀.1
    fun v ↦ (mem_reductionLagSubmodule_iff ω W L₀.1.1 _).mpr ⟨v.1.1, ⟨v.1.2, v.2⟩, rfl⟩
  have hinj : Function.Injective φ_lin := (injective_iff_map_eq_zero φ_lin).mpr fun v hv ↦ by
    have h0 : reductionQuotCLM ω W ⟨v.1.1, v.2⟩ = 0 := congrArg Subtype.val hv
    have hv_orth : (v.1 : E) ∈ ω.toSymplecticForm.orthogonal W :=
      (TauCeti.SymplecticForm.mem_ker_restrict_iff ω.toSymplecticForm W).mp
        ((Submodule.Quotient.mk_eq_zero _).mp h0)
    exact Subtype.ext (Subtype.ext (L₀.2.le_bot ⟨v.1.2, hv_orth⟩))
  have hsurj : Function.Surjective φ_lin := fun y ↦ by
    obtain ⟨x, hx, hy⟩ := (mem_reductionLagSubmodule_iff ω W L₀.1.1 _).mp y.2
    exact ⟨⟨⟨x, hx.1⟩, hx.2⟩, Subtype.ext hy⟩
  exact ContinuousLinearEquiv.ofBijective φ_lin
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)

theorem coe_reductionChartPairEquiv_apply {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E)
    (W : Submodule ℝ E) (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) (L₀ : reductionDomain ω W)
    (v : W.comap L₀.1.1.subtype) :
    ((reductionChartPairEquiv ω W hW_cl hW_cofg hW_coiso L₀ v :
        (reductionLag ω W hW_cl hW_cofg hW_coiso L₀).1) :
        ω.toSymplecticForm.ReducedSpace W) =
      reductionQuotCLM ω W ⟨v.1.1, v.2⟩ := rfl

/-- Claim in `lemmareduction`: on `graphChartDomain L₁` with `W^{⊥_ω} ≤ L₁`, the graph bilinear
form of `reductionLag L` is congruent via `reductionChartPairEquiv` to the restriction of the
ambient graph bilinear form to `W.comap L₀.1.1.subtype`. -/
theorem graphBilinForm_reductionLag_congr {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) {W : Submodule ℝ E}
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) (L₀ : reductionDomain ω W)
    {L₁ : HilbertableLagrangianGrassmannian ω} (hL₁_compl : IsCompl L₀.1.1 L₁.1)
    (hU_L₁ : ω.toSymplecticForm.orthogonal W ≤ L₁.1) :
    let Lbar₀ := reductionLag ω W hW_cl hW_cofg hW_coiso L₀
    let Lbar₁ := reductionComplementLagrangian ω W hW_cl hW_cofg hW_coiso hU_L₁
    let eV := reductionChartPairEquiv ω W hW_cl hW_cofg hW_coiso L₀
    IsCompl Lbar₀.1 Lbar₁.1 ∧
      ∀ L ∈ graphChartDomain L₁,
        ∃ hL_dom : L ∈ reductionDomain ω W,
          IsCompl (reductionLag ω W hW_cl hW_cofg hW_coiso ⟨L, hL_dom⟩).1 Lbar₁.1 ∧
          (graphBilinForm Lbar₀ Lbar₁
            (reductionLag ω W hW_cl hW_cofg hW_coiso ⟨L, hL_dom⟩)).congrBilin eV =
            (graphBilinForm L₀.1 L₁ L).restrictBilin (W.comap L₀.1.1.subtype) := by
  have : W.CoFG := hW_cofg
  have hL₁_W : L₁.1 ≤ W := lagrangian_le_of_orthogonal_le ω hW_cl hW_cofg hU_L₁
  let ω_red := reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso
  let Lbar₀ := reductionLag ω W hW_cl hW_cofg hW_coiso L₀
  let Lbar₁ := reductionComplementLagrangian ω W hW_cl hW_cofg hW_coiso hU_L₁
  let eV := reductionChartPairEquiv ω W hW_cl hW_cofg hW_coiso L₀
  have hL₁_lift : L₁ = liftLagrangianOfReduction ω W hW_cl hW_cofg hW_coiso Lbar₁ :=
    (liftLagrangianOfReduction_reductionComplementLagrangian ω W hW_cl hW_cofg hW_coiso hU_L₁).symm
  have hCbar₀ : IsCompl Lbar₀.1 Lbar₁.1 :=
    (isCompl_liftLagrangianOfReduction_iff ω W hW_cl hW_cofg hW_coiso L₀ Lbar₁).mp
      (hL₁_lift ▸ hL₁_compl)
  refine ⟨hCbar₀, fun L hL_mem ↦ ?_⟩
  have hL_compl : IsCompl L.1 L₁.1 := mem_graphChartDomain_iff.mp hL_mem
  have hL_dom : L ∈ reductionDomain ω W := hL_compl.disjoint.mono_right hU_L₁
  have hCbar : IsCompl (reductionLag ω W hW_cl hW_cofg hW_coiso ⟨L, hL_dom⟩).1 Lbar₁.1 :=
    (isCompl_liftLagrangianOfReduction_iff ω W hW_cl hW_cofg hW_coiso ⟨L, hL_dom⟩ Lbar₁).mp
      (hL₁_lift ▸ hL_compl)
  refine ⟨hL_dom, hCbar, ?_⟩
  let T : L₀.1.1 →L[ℝ] L₁.1 := graphOp L₀.1 L₁ L
  have hL_graph : CodimGrassmannian.graphSubmodule T = L.1 :=
    graphSubmodule_graphOp_eq hL₁_compl hL_compl
  let toW₁ : L₁.1 →L[ℝ] W := L₁.1.subtypeL.codRestrict W fun w ↦ hL₁_W w.2
  let qL₁ : L₁.1 →L[ℝ] Lbar₁.1 := (reductionQuotCLM ω W ∘L toW₁).codRestrict Lbar₁.1
    fun w ↦ ⟨⟨w.1, hL₁_W w.2⟩, w.2, rfl⟩
  let Tbar : Lbar₀.1 →L[ℝ] Lbar₁.1 := qL₁ ∘L T ∘L (W.comap L₀.1.1.subtype).subtypeL ∘L
    eV.symm.toContinuousLinearMap
  have hgraph_bar : CodimGrassmannian.graphSubmodule Tbar =
      (reductionLag ω W hW_cl hW_cofg hW_coiso ⟨L, hL_dom⟩).1 := by
    ext y; simp only [CodimGrassmannian.mem_graphSubmodule_iff,
      coe_reductionLag, mem_reductionLagSubmodule_iff]
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
    · let v := eV.symm u
      have hv_eq : eV v = u := eV.apply_symm_apply u
      have hv_sum : (v.1.1 : E) + (T v.1 : E) ∈ L.1 := by rw [← hL_graph]; exact ⟨v.1, rfl⟩
      have hv_W : (v.1.1 : E) + (T v.1 : E) ∈ W := W.add_mem v.2 (hL₁_W (T v.1).2)
      refine ⟨(v.1.1 : E) + (T v.1 : E), ⟨hv_sum, hv_W⟩, ?_⟩
      rw [← hu]
      have h1 : ((u : Lbar₀.1) : ω.toSymplecticForm.ReducedSpace W) =
          reductionQuotCLM ω W ⟨v.1.1, v.2⟩ := by
        rw [← hv_eq, coe_reductionChartPairEquiv_apply]
      have h2 : ((Tbar u : Lbar₁.1) : ω.toSymplecticForm.ReducedSpace W) =
          reductionQuotCLM ω W ⟨(T v.1 : E), hL₁_W (T v.1).2⟩ := rfl
      rw [h1, h2, ← map_add]; rfl
    · have hx_graph : x ∈ CodimGrassmannian.graphSubmodule T := hL_graph.symm ▸ hx.1
      obtain ⟨v₀, hv₀⟩ := (CodimGrassmannian.mem_graphSubmodule_iff T x).mp hx_graph
      have hv₀_W : v₀ ∈ W.comap L₀.1.1.subtype := by
        change (v₀ : E) ∈ W
        rw [show (v₀ : E) = x - (T v₀ : E) from eq_sub_of_add_eq hv₀]
        exact W.sub_mem hx.2 (hL₁_W (T v₀).2)
      let v : W.comap L₀.1.1.subtype := ⟨v₀, hv₀_W⟩
      refine ⟨eV v, ?_⟩
      have hTbar : ((Tbar (eV v) : Lbar₁.1) : ω.toSymplecticForm.ReducedSpace W) =
          reductionQuotCLM ω W ⟨(T v₀ : E), hL₁_W (T v₀).2⟩ := by
        have hsymm : eV.symm (eV v) = v := eV.symm_apply_apply v
        change ((qL₁ (T (eV.symm (eV v)).1) : Lbar₁.1) :
          ω.toSymplecticForm.ReducedSpace W) = _
        rw [hsymm]; rfl
      have hev : ((eV v : Lbar₀.1) : ω.toSymplecticForm.ReducedSpace W) =
          reductionQuotCLM ω W ⟨(v₀ : E), hv₀_W⟩ := rfl
      rw [hev, hTbar, ← map_add, ← hxy]
      exact congrArg (reductionQuotCLM ω W) (Subtype.ext hv₀)
  have hTbar_symm : (bilinOfGraphOp Lbar₀ Lbar₁ Tbar).toBilinForm.IsSymm := by
    rw [← isLagrangian_graphSubmodule_iff hCbar₀ Tbar, hgraph_bar]
    exact (reductionLag ω W hW_cl hW_cofg hW_coiso ⟨L, hL_dom⟩).2
  have hTbar_eq : graphOp Lbar₀ Lbar₁ (reductionLag ω W hW_cl hW_cofg hW_coiso ⟨L, hL_dom⟩) =
      Tbar := by
    have hgs := graphOp_graphSubmodule hCbar₀ hTbar_symm
    have hlag_eq : (⟨CodimGrassmannian.graphSubmodule Tbar,
        (isLagrangian_graphSubmodule_iff hCbar₀ Tbar).mpr hTbar_symm⟩ :
        HilbertableLagrangianGrassmannian ω_red) =
        reductionLag ω W hW_cl hW_cofg hW_coiso ⟨L, hL_dom⟩ :=
      HilbertableLagrangianGrassmannian.ext hgraph_bar
    rwa [hlag_eq] at hgs
  ext u v
  rw [congrBilin_apply, graphBilinForm_apply, restrictBilin_apply, graphBilinForm_apply, hTbar_eq]
  change ω_red ((Tbar (eV u) : Lbar₁.1) : ω.toSymplecticForm.ReducedSpace W)
      ((eV v : Lbar₀.1) : ω.toSymplecticForm.ReducedSpace W) =
    ω.toContinuousBilin (T u.1 : E) (v.1 : E)
  have h1 : ((Tbar (eV u) : Lbar₁.1) : ω.toSymplecticForm.ReducedSpace W) =
      reductionQuotCLM ω W ⟨(T u.1 : E), hL₁_W (T u.1).2⟩ := by
    have hs : eV.symm (eV u) = u := eV.symm_apply_apply u
    change ((qL₁ (T (eV.symm (eV u)).1) : Lbar₁.1) :
      ω.toSymplecticForm.ReducedSpace W) = _
    rw [hs]; rfl
  have h2 : ((eV v : Lbar₀.1) : ω.toSymplecticForm.ReducedSpace W) =
      reductionQuotCLM ω W ⟨(v.1 : E), v.2⟩ := rfl
  rw [h1, h2, reducedSymplecticForm_mk]

/-- **Lemma `lemmareduction` (Continuity)**: the symplectic reduction map
`L ↦ q(L ∩ W)` is continuous on `reductionDomain ω W`. -/
theorem continuous_reductionLag {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) :
    Continuous (reductionLag ω W hW_cl hW_cofg hW_coiso) := by
  have : W.CoFG := hW_cofg
  let ω_red := reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso
  rw [continuous_iff_continuousAt]
  intro L₀
  obtain ⟨L₁, hL₁_compl, hU_L₁, _⟩ :=
    exists_isCompl_lagrangian_sup_orthogonal ω hW_cl hW_cofg hW_coiso L₀
  obtain ⟨hCbar₀, hchart_eq⟩ :=
    graphBilinForm_reductionLag_congr ω hW_cl hW_cofg hW_coiso L₀ hL₁_compl hU_L₁
  let Lbar₀ := reductionLag ω W hW_cl hW_cofg hW_coiso L₀
  let Lbar₁ := reductionComplementLagrangian ω W hW_cl hW_cofg hW_coiso hU_L₁
  let eV := reductionChartPairEquiv ω W hW_cl hW_cofg hW_coiso L₀
  let dom₁ : Set (reductionDomain ω W) :=
    (Subtype.val : reductionDomain ω W → HilbertableLagrangianGrassmannian ω) ⁻¹'
      graphChartDomain L₁
  have hdom₁_open : IsOpen dom₁ := (isOpen_graphChartDomain L₁).preimage continuous_subtype_val
  have hL₀_dom₁ : L₀ ∈ dom₁ := hL₁_compl
  let chart₀ := graphChartHomeomorph L₀.1 L₁ hL₁_compl
  let chart_bar := graphChartHomeomorph Lbar₀ Lbar₁ hCbar₀
  let φ_dom : dom₁ → graphChartDomain L₁ := fun L ↦ ⟨L.1.1, L.2⟩
  have hφ_dom_cont : Continuous φ_dom :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let V : Submodule ℝ L₀.1.1 := W.comap L₀.1.1.subtype
  let resMap : (L₀.1.1 →L[ℝ] L₀.1.1 →L[ℝ] ℝ) → (Lbar₀.1 →L[ℝ] Lbar₀.1 →L[ℝ] ℝ) :=
    fun Q ↦ (Q.restrictBilin V).congrBilin eV.symm
  have hresMap_cont : Continuous resMap :=
    (continuous_congrBilin_clm eV.symm).comp (continuous_restrictBilin_clm V)
  have hres_eq (L : dom₁) :
      resMap (chart₀ (φ_dom L)).1 =
        graphBilinForm Lbar₀ Lbar₁ (reductionLag ω W hW_cl hW_cofg hW_coiso L.1) := by
    have heq_chart : (chart₀ (φ_dom L)).1 = graphBilinForm L₀.1 L₁ L.1.1 :=
      graphChartHomeomorph_coe L₀.1 L₁ hL₁_compl (φ_dom L)
    have hc := (hchart_eq L.1.1 L.2).2.2
    rw [heq_chart]
    ext x y
    change ((graphBilinForm L₀.1 L₁ L.1.1).restrictBilin V) (eV.symm x) (eV.symm y) = _
    rw [← hc, congrBilin_apply, eV.apply_symm_apply, eV.apply_symm_apply]
  let liftRes : dom₁ → {B : Lbar₀.1 →L[ℝ] Lbar₀.1 →L[ℝ] ℝ // B.toBilinForm.IsSymm} :=
    fun L ↦
      ⟨resMap (chart₀ (φ_dom L)).1,
       (hres_eq L).symm ▸ isSymm_graphBilinForm hCbar₀ (hchart_eq L.1.1 L.2).2.1⟩
  have hliftRes_cont : Continuous liftRes :=
    (hresMap_cont.comp (continuous_subtype_val.comp
      (chart₀.continuous.comp hφ_dom_cont))).subtype_mk _
  let g_dom : dom₁ → HilbertableLagrangianGrassmannian ω_red :=
    fun L ↦ (chart_bar.symm (liftRes L)).1
  have hg_cont : Continuous g_dom :=
    continuous_subtype_val.comp (chart_bar.symm.continuous.comp hliftRes_cont)
  have hg_eq (L : dom₁) : g_dom L = reductionLag ω W hW_cl hW_cofg hW_coiso L.1 := by
    have hL_bar_mem : IsCompl (reductionLag ω W hW_cl hW_cofg hW_coiso L.1).1 Lbar₁.1 :=
      (hchart_eq L.1.1 L.2).2.1
    have hlift_eq : liftRes L =
        chart_bar ⟨reductionLag ω W hW_cl hW_cofg hW_coiso L.1, hL_bar_mem⟩ :=
      Subtype.ext ((hres_eq L).trans
        (graphChartHomeomorph_coe Lbar₀ Lbar₁ hCbar₀
          ⟨reductionLag ω W hW_cl hW_cofg hW_coiso L.1, hL_bar_mem⟩).symm)
    exact (congrArg (fun b ↦ (chart_bar.symm b).1) hlift_eq).trans
      (congrArg Subtype.val (chart_bar.symm_apply_apply _))
  have hcont_within : ContinuousAt (fun L : dom₁ ↦ reductionLag ω W hW_cl hW_cofg hW_coiso L.1)
      ⟨L₀, hL₀_dom₁⟩ :=
    (hg_cont.congr hg_eq).continuousAt
  exact hdom₁_open.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨L₀, hL₀_dom₁⟩)
    |>.mp hcont_within

private lemma closedComplemented_of_finiteDimensional {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [CompleteSpace A] [IsHilbertable ℝ A] (K : Submodule ℝ A)
    [FiniteDimensional ℝ K] :
    K.ClosedComplemented := by
  let e := IsHilbertable.modelEquiv ℝ A
  let MA := HilbertableModel ℝ A
  let K' := K.map (e : A →ₗ[ℝ] MA)
  have : FiniteDimensional ℝ K' := Module.Finite.map K (e : A →ₗ[ℝ] MA)
  have hK'_cl : IsClosed (K' : Set MA) := Submodule.isClosed_of_finiteDimensional K'
  have : CompleteSpace K' := hK'_cl.completeSpace_coe
  let C : Submodule ℝ A := K'ᗮ.comap (e : A →ₗ[ℝ] MA)
  have hC_cl : IsClosed (C : Set A) := K'.isClosed_orthogonal.preimage e.continuous
  have hcompl : IsCompl K C := by
    have hmap : C.map (e : A →ₗ[ℝ] MA) = K'ᗮ :=
      Submodule.map_comap_eq_of_surjective e.surjective _
    have hc := K'.isCompl_orthogonal; rw [← hmap] at hc
    have hc' := Submodule.isCompl_map e.symm.toLinearEquiv hc
    have h1 : K'.map (e.symm : MA →ₗ[ℝ] A) = K := by ext x; simp [K']
    have h2 : (C.map (e : A →ₗ[ℝ] MA)).map (e.symm : MA →ₗ[ℝ] A) = C := by ext x; simp
    change IsCompl (K'.map _) ((C.map _).map _) at hc'
    rwa [h1, h2] at hc'
  exact Submodule.ClosedComplemented.of_isCompl_isClosed hcompl
    (Submodule.isClosed_of_finiteDimensional K) hC_cl

private lemma isFredholm_of_banach_parts_local {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [CompleteSpace A] [IsHilbertable ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] (T : A →L[ℝ] B) (hker : FiniteDimensional ℝ T.ker)
    (hclosed : IsClosed (T.range : Set B)) (hcofg : T.range.CoFG) : T.IsFredholm := by
  have : CompleteSpace T.range := hclosed.completeSpace_coe
  have hstrict : Topology.IsStrictMap T := by
    have h1 : (T : A → B) = Subtype.val ∘ T.rangeRestrict := rfl
    rw [h1, ← Topology.IsEmbedding.subtypeVal.isStrictMap_iff]
    exact (T.rangeRestrict.isOpenMap T.surjective_rangeRestrict).isStrictMap
      T.rangeRestrict.continuous
  exact ⟨hstrict, hclosed, hker, hcofg, closedComplemented_of_finiteDimensional T.ker⟩

private lemma comap_subtype_cofg_of_cofg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L W : Submodule ℝ E) (hW : W.CoFG) : (W.comap L.subtype).CoFG := by
  have : Module.Finite ℝ (E ⧸ W) := hW
  let V : Submodule ℝ L := W.comap L.subtype
  let f : (L ⧸ V) →ₗ[ℝ] (E ⧸ W) := V.liftQ (W.mkQ ∘ₗ L.subtype) fun u hu ↦ by
    change W.mkQ (u : E) = 0; rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Module.Finite.of_injective f ((injective_iff_map_eq_zero f).mpr fun q hq ↦ by
    obtain ⟨u, rfl⟩ := V.mkQ_surjective q
    change W.mkQ (u : E) = 0 at hq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq ⊢
    exact hq)

/-- **Lemma `lemmareduction` (Fredholm-pair preservation)**: if `L₀, L ∈ reductionDomain ω W` form
a Fredholm pair in `E`, then their reductions form a Fredholm pair in `W / W^{⊥_ω}`. -/
theorem isFredholmPair_reductionLag {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W)
    {L₀ L : reductionDomain ω W} (hFred : Submodule.IsFredholmPair L₀.1.1 L.1.1) :
    Submodule.IsFredholmPair
      (reductionLag ω W hW_cl hW_cofg hW_coiso L₀).1
      (reductionLag ω W hW_cl hW_cofg hW_coiso L).1 := by
  have : W.CoFG := hW_cofg
  have : IsHilbertable ℝ L₀.1.1 := IsHilbertable.submodule L₀.1.instIsClosedVal
  have : IsHilbertable ℝ L.1.1 := IsHilbertable.submodule L.1.instIsClosedVal
  have : CompleteSpace L₀.1.1 := L₀.1.instIsClosedVal.completeSpace_coe
  have : CompleteSpace L.1.1 := L.1.instIsClosedVal.completeSpace_coe
  let φ : (L₀.1.1 × L.1.1) →L[ℝ] E := L₀.1.1.subtypeL.coprod L.1.1.subtypeL
  have hφ_ker : φ.ker ≃ₗ[ℝ] ↥(L₀.1.1 ⊓ L.1.1) :=
    { toFun := fun p ↦ ⟨(p.1.1 : E), p.1.1.2, by
        have hsum : (p.1.1 : E) + (p.1.2 : E) = 0 := p.2
        rw [eq_neg_of_add_eq_zero_left hsum]
        exact L.1.1.neg_mem p.1.2.2⟩
      invFun := fun x ↦ ⟨(⟨x.1, x.2.1⟩, ⟨-x.1, L.1.1.neg_mem x.2.2⟩), by
        change (x.1 : E) + (-x.1 : E) = 0; abel⟩
      left_inv := fun p ↦ Subtype.ext <| Prod.ext (Subtype.ext rfl) (Subtype.ext <| by
        have hsum : (p.1.1 : E) + (p.1.2 : E) = 0 := p.2
        exact (eq_neg_of_add_eq_zero_right hsum).symm)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have hφ_ker_fin : FiniteDimensional ℝ φ.ker :=
    have : FiniteDimensional ℝ ↥(L₀.1.1 ⊓ L.1.1) := hFred.1
    hφ_ker.symm.finiteDimensional
  have hφ_range : φ.range = L₀.1.1 ⊔ L.1.1 := by
    ext x; simp only [LinearMap.mem_range, Submodule.mem_sup]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.1.1, p.1.2, p.2.1, p.2.2, hp⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨(⟨a, ha⟩, ⟨b, hb⟩), h⟩⟩
  have hφ_fred : φ.IsFredholm :=
    isFredholm_of_banach_parts_local φ hφ_ker_fin (hφ_range ▸ hFred.2.1) (hφ_range ▸ hFred.2.2)
  let V₀ : Submodule ℝ L₀.1.1 := W.comap L₀.1.1.subtype
  let V₁ : Submodule ℝ L.1.1 := W.comap L.1.1.subtype
  let V₀₁ : Submodule ℝ (L₀.1.1 × L.1.1) := V₀.prod V₁
  have hV₀_cl : IsClosed (V₀ : Set L₀.1.1) := hW_cl.preimage continuous_subtype_val
  have hV₁_cl : IsClosed (V₁ : Set L.1.1) := hW_cl.preimage continuous_subtype_val
  have hV₀₁_cl : IsClosed (V₀₁ : Set (L₀.1.1 × L.1.1)) := hV₀_cl.prod hV₁_cl
  have hV₀_cofg : V₀.CoFG := comap_subtype_cofg_of_cofg L₀.1.1 W hW_cofg
  have hV₁_cofg : V₁.CoFG := comap_subtype_cofg_of_cofg L.1.1 W hW_cofg
  have hV₀₁_cofg : V₀₁.CoFG := by
    let eQ : ((L₀.1.1 × L.1.1) ⧸ V₀₁) ≃ₗ[ℝ] (L₀.1.1 ⧸ V₀) × (L.1.1 ⧸ V₁) :=
      { toFun := V₀₁.liftQ (V₀.mkQ.prodMap V₁.mkQ) fun p hp ↦
          Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr hp.1)
            ((Submodule.Quotient.mk_eq_zero _).mpr hp.2)
        invFun := fun q ↦ V₀.liftQ (V₀₁.mkQ ∘ₗ LinearMap.inl ℝ L₀.1.1 L.1.1) (fun a ha ↦
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨ha, V₁.zero_mem⟩) q.1 +
          V₁.liftQ (V₀₁.mkQ ∘ₗ LinearMap.inr ℝ L₀.1.1 L.1.1) (fun b hb ↦
            (Submodule.Quotient.mk_eq_zero _).mpr ⟨V₀.zero_mem, hb⟩) q.2
        left_inv := fun q ↦ Submodule.Quotient.induction_on _ q fun ⟨a, b⟩ ↦ by
          change V₀₁.mkQ (a, 0) + V₀₁.mkQ (0, b) = V₀₁.mkQ (a, b)
          rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
        right_inv := fun ⟨q₁, q₂⟩ ↦ by
          obtain ⟨a, rfl⟩ := V₀.mkQ_surjective q₁
          obtain ⟨b, rfl⟩ := V₁.mkQ_surjective q₂
          change (V₀.mkQ.prodMap V₁.mkQ) (a, 0) + (V₀.mkQ.prodMap V₁.mkQ) (0, b) = _
          ext <;> simp
        map_add' := fun q₁ q₂ ↦ map_add _ q₁ q₂
        map_smul' := fun c q ↦ map_smul _ c q }
    have : Module.Finite ℝ (L₀.1.1 ⧸ V₀) := hV₀_cofg
    have : Module.Finite ℝ (L.1.1 ⧸ V₁) := hV₁_cofg
    exact eQ.symm.finiteDimensional
  have : V₀₁.CoFG := hV₀₁_cofg
  have : CompleteSpace V₀₁ := hV₀₁_cl.completeSpace_coe
  have : IsHilbertable ℝ V₀₁ := IsHilbertable.submodule hV₀₁_cl
  have hcomp_fred : (φ ∘L V₀₁.subtypeL).IsFredholm :=
    hφ_fred.comp (Submodule.isFredholm_subtypeL hV₀₁_cl)
  let φ_W : V₀₁ →L[ℝ] W := (φ ∘L V₀₁.subtypeL).codRestrict W fun ⟨⟨_, _⟩, hv⟩ ↦
    W.add_mem hv.1 hv.2
  have hφW_fred : φ_W.IsFredholm := by
    have hker_eq : φ_W.ker = (φ ∘L V₀₁.subtypeL).ker := by
      ext p; simp only [LinearMap.mem_ker, coe_coe, Subtype.ext_iff]; rfl
    have hmap_range : φ_W.range.map W.subtype = (φ ∘L V₀₁.subtypeL).range := by
      ext x; simp only [Submodule.mem_map, LinearMap.mem_range, coe_coe]
      exact ⟨fun ⟨_, ⟨p, hp⟩, hwx⟩ ↦ ⟨p, hwx ▸ congrArg Subtype.val hp⟩,
        fun ⟨p, hp⟩ ↦ ⟨φ_W p, ⟨p, rfl⟩, hp⟩⟩
    have hrange_cl : IsClosed (φ_W.range : Set W) := by
      have heq : (φ_W.range : Set W) = Subtype.val ⁻¹' ((φ ∘L V₀₁.subtypeL).range : Set E) := by
        ext ⟨w, hw⟩
        rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, ← hmap_range, Submodule.mem_map]
        exact ⟨fun h ↦ ⟨⟨w, hw⟩, h, rfl⟩, fun ⟨u, hu, huw⟩ ↦ (Subtype.ext huw : u = ⟨w, hw⟩) ▸ hu⟩
      exact heq ▸ hcomp_fred.isClosed_range.preimage continuous_subtype_val
    have hrange_cofg : φ_W.range.CoFG := by
      let f : (W ⧸ φ_W.range) →ₗ[ℝ] (E ⧸ (φ ∘L V₀₁.subtypeL).range) :=
        φ_W.range.liftQ ((φ ∘L V₀₁.subtypeL).range.mkQ ∘ₗ W.subtype) fun u hu ↦ by
          change (φ ∘L V₀₁.subtypeL).range.mkQ (u : E) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hmap_range]
          exact Submodule.mem_map_of_mem hu
      have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun q hq ↦ by
        obtain ⟨u, rfl⟩ := φ_W.range.mkQ_surjective q
        change (φ ∘L V₀₁.subtypeL).range.mkQ (u : E) = 0 at hq
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hmap_range,
          Submodule.mem_map] at hq
        obtain ⟨u', hu', huu'⟩ := hq
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact (Subtype.ext huu' : u' = u) ▸ hu'
      have : Module.Finite ℝ (E ⧸ (φ ∘L V₀₁.subtypeL).range) := hcomp_fred.finite_coker
      exact Module.Finite.of_injective f hinj
    exact isFredholm_of_banach_parts_local φ_W (hker_eq ▸ hcomp_fred.finite_ker)
      hrange_cl hrange_cofg
  let q := reductionQuotCLM ω W
  have hq_fred : q.IsFredholm := by
    let K_W := LinearMap.ker (ω.toSymplecticForm.toBilinForm.restrict W)
    have hK_fin : FiniteDimensional ℝ K_W := finiteDimensional_ker_restrict ω hW_cl hW_coiso
    have : IsHilbertable ℝ W := IsHilbertable.submodule hW_cl
    have hker_q : q.ker = K_W := by
      ext x; rw [LinearMap.mem_ker, coe_coe, reductionQuotCLM_apply]
      exact Submodule.Quotient.mk_eq_zero _
    have hrange_q : q.range = ⊤ := LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)
    exact isFredholm_of_banach_parts_local q (hker_q ▸ hK_fin)
      (hrange_q ▸ isClosed_univ) (hrange_q ▸ Submodule.CoFG.top)
  let ψ : V₀₁ →L[ℝ] ω.toSymplecticForm.ReducedSpace W := q ∘L φ_W
  have hψ_fred : ψ.IsFredholm := hq_fred.comp hφW_fred
  have hψ_range : ψ.range = (reductionLag ω W hW_cl hW_cofg hW_coiso L₀).1 ⊔
      (reductionLag ω W hW_cl hW_cofg hW_coiso L).1 := by
    ext y; simp only [LinearMap.mem_range, coe_coe, Submodule.mem_sup, coe_reductionLag,
      mem_reductionLagSubmodule_iff]
    refine ⟨fun ⟨p, hp⟩ ↦ ⟨q ⟨(p.1.1 : E), p.2.1⟩, ⟨(p.1.1 : E), ⟨p.1.1.2, p.2.1⟩, rfl⟩,
        q ⟨(p.1.2 : E), p.2.2⟩, ⟨(p.1.2 : E), ⟨p.1.2.2, p.2.2⟩, rfl⟩,
        by rw [← map_add]; exact hp⟩, ?_⟩
    rintro ⟨y₀, ⟨a, ⟨haL₀, haW⟩, rfl⟩, y₁, ⟨b, ⟨hbL, hbW⟩, rfl⟩, rfl⟩
    refine ⟨⟨(⟨a, haL₀⟩, ⟨b, hbL⟩), haW, hbW⟩, ?_⟩
    change q (⟨a, haW⟩ + ⟨b, hbW⟩) = _
    rw [map_add]
  let π_ker : ψ.ker →ₗ[ℝ] ↥((reductionLag ω W hW_cl hW_cofg hW_coiso L₀).1 ⊓
      (reductionLag ω W hW_cl hW_cofg hW_coiso L).1) :=
    { toFun := fun p ↦ ⟨q ⟨(p.1.1.1 : E), p.1.2.1⟩,
        (mem_reductionLagSubmodule_iff ω W L₀.1.1 _).mpr
          ⟨p.1.1.1, ⟨p.1.1.1.2, p.1.2.1⟩, rfl⟩,
        by
          have h0 : q ⟨(p.1.1.1 : E) + (p.1.1.2 : E), W.add_mem p.1.2.1 p.1.2.2⟩ = 0 := p.2
          have hadd : q ⟨(p.1.1.1 : E), p.1.2.1⟩ = -q ⟨(p.1.1.2 : E), p.1.2.2⟩ := by
            apply eq_neg_of_add_eq_zero_left
            rw [← map_add]
            exact h0
          rw [hadd]
          exact Submodule.neg_mem _ ((mem_reductionLagSubmodule_iff ω W L.1.1 _).mpr
            ⟨p.1.1.2, ⟨p.1.1.2.2, p.1.2.2⟩, rfl⟩)⟩
      map_add' := fun x y ↦ Subtype.ext <| by
        change q (⟨(x.1.1.1 : E), x.1.2.1⟩ + ⟨(y.1.1.1 : E), y.1.2.1⟩) =
          q ⟨(x.1.1.1 : E), x.1.2.1⟩ + q ⟨(y.1.1.1 : E), y.1.2.1⟩
        exact map_add q _ _
      map_smul' := fun c x ↦ Subtype.ext <| by
        change q (c • ⟨(x.1.1.1 : E), x.1.2.1⟩) = c • q ⟨(x.1.1.1 : E), x.1.2.1⟩
        exact map_smul q c _ }
  have hπ_surj : Function.Surjective π_ker := fun ⟨y, hy₀, hy₁⟩ ↦ by
    obtain ⟨a, ⟨haL₀, haW⟩, hqa⟩ := (mem_reductionLagSubmodule_iff ω W L₀.1.1 _).mp hy₀
    obtain ⟨b, ⟨hbL, hbW⟩, hqb⟩ := (mem_reductionLagSubmodule_iff ω W L.1.1 _).mp hy₁
    refine ⟨⟨⟨(⟨a, haL₀⟩, ⟨-b, L.1.1.neg_mem hbL⟩), haW, W.neg_mem hbW⟩, ?_⟩, Subtype.ext hqa⟩
    change q ⟨a + -b, W.add_mem haW (W.neg_mem hbW)⟩ = 0
    have hsplit : (⟨a + -b, W.add_mem haW (W.neg_mem hbW)⟩ : W) = ⟨a, haW⟩ - ⟨b, hbW⟩ :=
      Subtype.ext (sub_eq_add_neg a b).symm
    rw [hsplit, map_sub, hqa, hqb, sub_self]
  have : FiniteDimensional ℝ ψ.ker := hψ_fred.finite_ker
  exact ⟨Module.Finite.of_surjective π_ker hπ_surj,
    hψ_range ▸ hψ_fred.isClosed_range, hψ_range ▸ hψ_fred.finite_coker⟩

end ContinuityAndFredholm

end Papers.arxiv_2410_06930

end
