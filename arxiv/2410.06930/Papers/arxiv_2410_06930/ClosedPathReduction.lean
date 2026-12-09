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

public import Papers.arxiv_2410_06930.Prerequisites.Analysis.Spectral.SpectralFlow.SpectralFlowHomotopy
public import Papers.arxiv_2410_06930.ClosedPathInvariance

import Papers.arxiv_2410_06930.UnitaryConnected
import TauCeti.Analysis.Fredholm.Adjoint
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Non-Degenerate Endpoint Reduction of Spectral Flow

Formalizes Lemma `lemmanondegenerate` from Section 3.1 of Henrique Vitório,
*The Spectral Flow of a Restriction to a Subspace and the Maslov Indices in a Symplectic Reduction*
(`arXiv:2410.06930`):

* `spectralFlow_sub_restrictBilin_eq_of_disjoint`: for a strongly indefinite continuous path `Q`
  of symmetric Fredholm bilinear forms on a separable real Hilbertable space `E` and a closed
  finite-codimensional subspace `V ≤ E` that is non-degenerate for `Q a` and `Q b`,
  `sf(Q, [a, b]) - sf(Q|_V, [a, b]) = ind(Q_a|_{V^{⊥_{Q_a}}}) - ind(Q_b|_{V^{⊥_{Q_b}}})`.

## Source correspondence

Formalizes `Spectralflow_Maslovreduction.tex` (`sectionproof`):
* `lemmanondegenerate`: `spectralFlow_sub_restrictBilin_eq_of_disjoint`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2410_06930

open Module Submodule Topology TopologicalSpace Filter ContinuousLinearMap SpectralFlow
open LinearMap (BilinForm)
open scoped InnerProductSpace ENNReal

universe u

section NondegenerateEndpoints

private def orthoToSubmoduleEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {W U : Submodule ℝ H} (hW : IsClosed (W : Set H))
    (hTop : W.IsTopCompl U) : Wᗮ ≃L[ℝ] U where
  toFun z := U.projectionOntoL W hTop.symm (z : H)
  invFun u :=
    have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
    Wᗮ.orthogonalProjectionOnto (u : H)
  left_inv z := by
    have : CompleteSpace W := hW.completeSpace_coe
    have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
    apply Subtype.ext
    have hsplit : (z : H) = (W.projectionL U hTop (z : H)) + (U.projectionL W hTop.symm (z : H)) :=
      (Submodule.projectionL_add_projectionL_eq_self hTop (z : H)).symm
    have h1 := congrArg (fun x : H ↦ (Wᗮ.orthogonalProjectionOnto x : H)) hsplit
    have hW0 : (Wᗮ.orthogonalProjectionOnto (W.projectionL U hTop (z : H)) : H) = 0 := by
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact (Submodule.starProjection_apply_eq_zero_iff Wᗮ).mpr
        (W.le_orthogonal_orthogonal (Submodule.projectionL_apply_mem hTop _))
    have hz_self : (Wᗮ.orthogonalProjectionOnto (z : H) : H) = z := by
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact Submodule.starProjection_eq_self_iff.mpr z.2
    rw [hz_self, map_add, Submodule.coe_add, hW0, zero_add] at h1
    exact h1.symm
  right_inv u := by
    have : CompleteSpace W := hW.completeSpace_coe
    have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
    apply Subtype.ext
    have hsplit : (u : H) = (W.orthogonalProjectionOnto (u : H) : H) +
        (Wᗮ.orthogonalProjectionOnto (u : H) : H) := by
      rw [Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.coe_orthogonalProjectionOnto_apply]
      exact (Submodule.starProjection_add_starProjection_orthogonal (u : H)).symm
    have h1 := congrArg (fun x : H ↦ (U.projectionOntoL W hTop.symm x : H)) hsplit
    have hW0 : (U.projectionOntoL W hTop.symm (W.orthogonalProjectionOnto (u : H) : H) : H) = 0 :=
      congrArg Subtype.val
        (Submodule.projectionOntoL_apply_right hTop.symm (W.orthogonalProjectionOnto (u : H)))
    have hu_self : (U.projectionOntoL W hTop.symm (u : H) : H) = u :=
      congrArg Subtype.val (Submodule.projectionOntoL_apply_left hTop.symm u)
    rw [hu_self, map_add, Submodule.coe_add, hW0, zero_add] at h1
    exact h1.symm
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  continuous_toFun := (U.projectionOntoL W hTop.symm ∘L Wᗮ.subtypeL).continuous
  continuous_invFun := by
    have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
    exact (Wᗮ.orthogonalProjectionOnto ∘L U.subtypeL).continuous

private def shearComplementCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {W U : Submodule ℝ H} (hW : IsClosed (W : Set H))
    (hTop : W.IsTopCompl U) (τ : ℝ) : H →L[ℝ] H :=
  have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
  ContinuousLinearMap.id ℝ H -
    τ • (W.subtypeL ∘L W.projectionOntoL U hTop ∘L Wᗮ.subtypeL ∘L Wᗮ.orthogonalProjectionOnto)

private lemma shearComplementCLM_sq_nilp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {W U : Submodule ℝ H} (hTop : W.IsTopCompl U) (x : H) :
    have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
    let N : H →L[ℝ] H :=
      W.subtypeL ∘L W.projectionOntoL U hTop ∘L Wᗮ.subtypeL ∘L Wᗮ.orthogonalProjectionOnto
    N (N x) = 0 := by
  have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
  have hw0 (w : W) : Wᗮ.orthogonalProjectionOnto (w : H) = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact (Submodule.starProjection_apply_eq_zero_iff Wᗮ).mpr (W.le_orthogonal_orthogonal w.2)
  change (W.subtypeL ∘L W.projectionOntoL U hTop ∘L Wᗮ.subtypeL)
    (Wᗮ.orthogonalProjectionOnto
      ((W.projectionOntoL U hTop (Wᗮ.subtypeL (Wᗮ.orthogonalProjectionOnto x)) : W) : H)) = 0
  rw [hw0, map_zero]

private lemma isInvertible_shearComplementCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {W U : Submodule ℝ H} (hW : IsClosed (W : Set H))
    (hTop : W.IsTopCompl U) (τ : ℝ) :
    (shearComplementCLM hW hTop τ).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.equivOfInverse (shearComplementCLM hW hTop τ)
    (shearComplementCLM hW hTop (-τ)) (fun x ↦ ?_) (fun x ↦ ?_), rfl⟩
  · dsimp only [shearComplementCLM]
    simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, map_sub, map_smul]
    rw [shearComplementCLM_sq_nilp hTop x, smul_zero, sub_zero, neg_smul]; abel
  · dsimp only [shearComplementCLM]
    simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, map_sub, map_smul]
    rw [shearComplementCLM_sq_nilp hTop x, smul_zero, sub_zero, neg_smul]; abel

private lemma shearComplementCLM_apply_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {W U : Submodule ℝ H} (hW : IsClosed (W : Set H))
    (hTop : W.IsTopCompl U) (τ : ℝ) {w : H} (hw : w ∈ W) :
    shearComplementCLM hW hTop τ w = w := by
  have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
  have hw0 : Wᗮ.orthogonalProjectionOnto w = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact (Submodule.starProjection_apply_eq_zero_iff Wᗮ).mpr (W.le_orthogonal_orthogonal hw)
  dsimp only [shearComplementCLM]
  simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, comp_apply, hw0, map_zero,
    smul_zero, sub_zero]

private lemma shearComplementCLM_one_apply_orth {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {W U : Submodule ℝ H} (hW : IsClosed (W : Set H))
    (hTop : W.IsTopCompl U) (z : Wᗮ) :
    shearComplementCLM hW hTop 1 (z : H) = (orthoToSubmoduleEquiv hW hTop z : H) := by
  have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
  have hz : Wᗮ.orthogonalProjectionOnto (z : H) = z := by
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.starProjection_eq_self_iff.mpr z.2
  dsimp only [shearComplementCLM, orthoToSubmoduleEquiv]
  simp only [sub_apply, ContinuousLinearMap.id_apply, one_smul, comp_apply, hz,
    Submodule.coe_subtypeL, Submodule.coe_subtype]
  exact (eq_sub_of_add_eq' (Submodule.projectionL_add_projectionL_eq_self hTop (z : H))).symm

private lemma continuousOn_Icc_glue2 {E : Type*} [TopologicalSpace E]
    {a m b : ℝ} {f₁ f₂ : ℝ → E}
    (hf₁ : ContinuousOn f₁ (Set.Icc a m)) (hf₂ : ContinuousOn f₂ (Set.Icc m b))
    (h12 : f₁ m = f₂ m) :
    ContinuousOn (fun t ↦ if t ≤ m then f₁ t else f₂ t) (Set.Icc a b) := by
  refine ContinuousOn.if ?_ ?_ ?_
  · rintro t ⟨_, ht2⟩
    change t ∈ frontier (Set.Iic m) at ht2
    rw [frontier_Iic, Set.mem_singleton_iff] at ht2
    subst ht2
    exact h12
  · refine hf₁.mono fun t ⟨ht, hcl⟩ ↦ ⟨ht.1, ?_⟩
    change t ∈ closure (Set.Iic m) at hcl
    rwa [closure_Iic] at hcl
  · refine hf₂.mono fun t ⟨ht, hcl⟩ ↦ ⟨?_, ht.2⟩
    have hoi : {x : ℝ | ¬x ≤ m} = Set.Ioi m := Set.ext fun _ ↦ not_le
    change t ∈ closure {x : ℝ | ¬x ≤ m} at hcl
    rwa [hoi, closure_Ioi] at hcl

private lemma continuousOn_Icc_glue4 {E : Type*} [TopologicalSpace E]
    {a b : ℝ} {f₀ f₁ f₂ f₃ : ℝ → E}
    (hf₀ : ContinuousOn f₀ (Set.Icc a b))
    (hf₁ : ContinuousOn f₁ (Set.Icc b (b + 1)))
    (hf₂ : ContinuousOn f₂ (Set.Icc (b + 1) (b + 2)))
    (hf₃ : ContinuousOn f₃ (Set.Icc (b + 2) (b + 3)))
    (h01 : f₀ b = f₁ b) (h12 : f₁ (b + 1) = f₂ (b + 1)) (h23 : f₂ (b + 2) = f₃ (b + 2)) :
    ContinuousOn (fun t ↦
      if t ≤ b then f₀ t else if t ≤ b + 1 then f₁ t else if t ≤ b + 2 then f₂ t else f₃ t)
      (Set.Icc a (b + 3)) := by
  have hc23 := continuousOn_Icc_glue2 hf₂ hf₃ h23
  have hc13 := continuousOn_Icc_glue2 hf₁ hc23
    (by simp only [show b + 1 ≤ b + 2 by linarith, ↓reduceIte, h12])
  exact continuousOn_Icc_glue2 hf₀ hc13
    (by simp only [show b ≤ b + 1 by linarith, ↓reduceIte, h01])

private lemma shearSeg_props {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {W U : Submodule ℝ H} (hW : IsClosed (W : Set H))
    (hTop : W.IsTopCompl U) {L₀ : H →L[ℝ] H} (hL₀_sa : IsSelfAdjoint L₀)
    (hL₀_fred : L₀.IsFredholm) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc t₀ t₁)) :
    let seg : ℝ → H →L[ℝ] H := fun t ↦
      (shearComplementCLM hW hTop (f t)).adjoint ∘L L₀ ∘L shearComplementCLM hW hTop (f t)
    ContinuousOn seg (Set.Icc t₀ t₁) ∧
      (∀ t ∈ Set.Icc t₀ t₁, IsSelfAdjoint (seg t) ∧ (seg t).IsFredholm) ∧
      ContinuousLinearMap.spectralFlow seg t₀ t₁ = 0 := by
  intro seg
  have hshear_cont : Continuous (shearComplementCLM hW hTop) := by
    have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
    exact continuous_const.sub (continuous_id.smul continuous_const)
  have hc : ContinuousOn (fun t ↦ shearComplementCLM hW hTop (f t)) (Set.Icc t₀ t₁) :=
    hshear_cont.comp_continuousOn hf
  have hcont_seg : ContinuousOn seg (Set.Icc t₀ t₁) :=
    ((ContinuousLinearMap.adjoint : (H →L[ℝ] H) ≃ₗᵢ[ℝ] (H →L[ℝ] H)).continuous.comp_continuousOn
      hc).clm_comp (continuous_const.continuousOn.clm_comp hc)
  have hFred_seg : ∀ t ∈ Set.Icc t₀ t₁, IsSelfAdjoint (seg t) ∧ (seg t).IsFredholm := by
    intro t _
    obtain ⟨eM, heM⟩ := isInvertible_shearComplementCLM hW hTop (f t)
    refine ⟨?_, ?_⟩
    · dsimp only [seg]; rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, comp_assoc,
        hL₀_sa.adjoint_eq, adjoint_adjoint]
    · dsimp only [seg]; rw [← heM]
      exact (IsInvertible.isFredholm ⟨eM, rfl⟩).adjoint.comp (hL₀_fred.comp_equiv eM)
  refine ⟨hcont_seg, hFred_seg, ?_⟩
  refine spectralFlow_eq_zero_of_const_nullity (L := seg) ht hcont_seg hFred_seg fun tₐ _ tₑ _ ↦ ?_
  have hker_eq (t : ℝ) : Module.finrank ℝ (seg t).ker = Module.finrank ℝ L₀.ker := by
    obtain ⟨eM, heM⟩ := isInvertible_shearComplementCLM hW hTop (f t)
    have hker : (seg t).ker = L₀.ker.comap (eM : H →ₗ[ℝ] H) := by
      ext x; simp only [seg, LinearMap.mem_ker, Submodule.mem_comap, coe_coe, comp_apply,
        LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, ← heM]
      refine ⟨fun h ↦ ext_inner_right ℝ fun y ↦ ?_, fun h ↦ by
        change ContinuousLinearMap.adjoint (eM : H →L[ℝ] H) (L₀ (eM x)) = 0; rw [h, map_zero]⟩
      rw [inner_zero_left]
      have h0 : ⟪ContinuousLinearMap.adjoint (eM : H →L[ℝ] H) (L₀ ((eM : H →L[ℝ] H) x)),
          eM.symm y⟫_ℝ = 0 := by rw [h, inner_zero_left]
      rw [adjoint_inner_left] at h0
      change ⟪L₀ (eM x), eM (eM.symm y)⟫_ℝ = 0 at h0; rwa [eM.apply_symm_apply] at h0
    rw [hker, Submodule.comap_equiv_eq_map_symm eM.toLinearEquiv L₀.ker]
    exact (eM.symm.toLinearEquiv.submoduleMap L₀.ker).finrank_eq.symm
  rw [hker_eq tₐ, hker_eq tₑ]

private lemma diagSeg_props {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (W : Submodule ℝ H) (hW : IsClosed (W : Set H))
    [CompleteSpace W] [FiniteDimensional ℝ Wᗮ] [CompleteSpace Wᗮ]
    {γW : ℝ → W →L[ℝ] W} (hγW_cont : ContinuousOn γW (Set.Icc 0 1))
    (hγW_prop : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (γW t) ∧ (γW t).IsInvertible)
    {Qob Qoa : Wᗮ →L[ℝ] Wᗮ} (hQob_sa : IsSelfAdjoint Qob) (hQoa_sa : IsSelfAdjoint Qoa)
    (b : ℝ) :
    let Φc := (orthDirectSumEquiv W hW).toContinuousLinearEquiv
    let P_orth : ℝ → Wᗮ →L[ℝ] Wᗮ := fun t ↦
      (1 - (t - (b + 1))) • Qob + (t - (b + 1)) • Qoa
    let seg2 : ℝ → H →L[ℝ] H := fun t ↦
      (Φc : WithLp 2 (W × Wᗮ) →L[ℝ] H) ∘L
        prodOp (γW (t - (b + 1))) (P_orth t) ∘L (Φc.symm : H →L[ℝ] WithLp 2 (W × Wᗮ))
    ContinuousOn seg2 (Set.Icc (b + 1) (b + 2)) ∧
      (∀ t ∈ Set.Icc (b + 1) (b + 2), IsSelfAdjoint (seg2 t) ∧ (seg2 t).IsFredholm) ∧
      ContinuousLinearMap.spectralFlow seg2 (b + 1) (b + 2) =
        (Qob.negInertia.toNat : ℤ) - (Qoa.negInertia.toNat : ℤ) := by
  intro Φc P_orth seg2
  let Φ := orthDirectSumEquiv W hW
  have hΦ_adj :
      adjoint (Φc : WithLp 2 (W × Wᗮ) →L[ℝ] H) = (Φc.symm : H →L[ℝ] WithLp 2 (W × Wᗮ)) := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun u ↦ ?_
    rw [adjoint_inner_left]
    change ⟪x, Φ u⟫_ℝ = ⟪Φ.symm x, u⟫_ℝ
    rw [← Φ.inner_map_map (Φ.symm x) u, Φ.apply_symm_apply]
  have hΦ_symm_adj :
      adjoint (Φc.symm : H →L[ℝ] WithLp 2 (W × Wᗮ)) = (Φc : WithLp 2 (W × Wᗮ) →L[ℝ] H) := by
    rw [← hΦ_adj, adjoint_adjoint]
  have hmap : Set.MapsTo (fun t ↦ t - (b + 1)) (Set.Icc (b + 1) (b + 2)) (Set.Icc 0 1) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcontγ : ContinuousOn (fun t ↦ γW (t - (b + 1))) (Set.Icc (b + 1) (b + 2)) :=
    hγW_cont.comp (continuous_id.sub continuous_const).continuousOn hmap
  have hP_cont : ContinuousOn P_orth (Set.Icc (b + 1) (b + 2)) :=
    ((continuous_const.sub (continuous_id.sub continuous_const)).smul
      continuous_const).continuousOn.add
      ((continuous_id.sub continuous_const).smul continuous_const).continuousOn
  have hcontP : ContinuousOn (fun t ↦ prodOp (γW (t - (b + 1))) (P_orth t))
      (Set.Icc (b + 1) (b + 2)) := continuousOn_prodOp hcontγ hP_cont
  have hcont_seg2 : ContinuousOn seg2 (Set.Icc (b + 1) (b + 2)) :=
    continuous_const.continuousOn.clm_comp (hcontP.clm_comp continuous_const.continuousOn)
  have hFredγ : ∀ t ∈ Set.Icc (b + 1) (b + 2),
      IsSelfAdjoint (γW (t - (b + 1))) ∧ (γW (t - (b + 1))).IsFredholm := fun t ht ↦ by
    have hp := hγW_prop (t - (b + 1)) (hmap ht)
    exact ⟨hp.1, hp.2.isFredholm⟩
  have hP_Fred : ∀ t ∈ Set.Icc (b + 1) (b + 2), IsSelfAdjoint (P_orth t) ∧ (P_orth t).IsFredholm :=
    fun t _ ↦ ⟨isSelfAdjoint_iff'.mpr
        (by rw [map_add, map_smul, map_smul, hQob_sa.adjoint_eq, hQoa_sa.adjoint_eq]),
      isFredholm_of_finiteDimensional _⟩
  have hFredP : ∀ t ∈ Set.Icc (b + 1) (b + 2),
      IsSelfAdjoint (prodOp (γW (t - (b + 1))) (P_orth t)) ∧
      (prodOp (γW (t - (b + 1))) (P_orth t)).IsFredholm := fun t ht ↦
    ⟨isSelfAdjoint_prodOp (hFredγ t ht).1 (hP_Fred t ht).1,
     isFredholm_prodOp (hFredγ t ht).2 (hP_Fred t ht).2⟩
  have hFred_seg2 :
      ∀ t ∈ Set.Icc (b + 1) (b + 2), IsSelfAdjoint (seg2 t) ∧ (seg2 t).IsFredholm := fun t ht ↦
    ⟨by dsimp only [seg2]; rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, comp_assoc,
          (hFredP t ht).1.adjoint_eq, hΦ_symm_adj, hΦ_adj],
     (IsFredholm.comp_equiv (hFredP t ht).2 Φc.symm).equiv_comp Φc⟩
  refine ⟨hcont_seg2, hFred_seg2, ?_⟩
  have hseg2_eq : seg2 = fun t ↦ adjoint (Φc.symm : H →L[ℝ] WithLp 2 (W × Wᗮ)) ∘L
      prodOp (γW (t - (b + 1))) (P_orth t) ∘L (Φc.symm : H →L[ℝ] WithLp 2 (W × Wᗮ)) := by
    ext t x; simp [seg2, hΦ_symm_adj]
  rw [hseg2_eq,
    spectralFlow_congr (L := fun t ↦ prodOp (γW (t - (b + 1))) (P_orth t))
      (M := fun _ ↦ (Φc.symm : H →L[ℝ] WithLp 2 (W × Wᗮ)))
      (by linarith) hcontP hFredP continuousOn_const (fun _ _ ↦ ⟨Φc.symm, rfl⟩),
    spectralFlow_prod (L₁ := fun t ↦ γW (t - (b + 1))) (L₂ := P_orth)
      (by linarith) hcontγ hP_cont hFredγ hP_Fred,
    spectralFlow_eq_zero_of_isInvertible (L := fun t ↦ γW (t - (b + 1)))
      (by linarith) hcontγ hFredγ (fun t ht ↦ (hγW_prop (t - (b + 1)) (hmap ht)).2),
    zero_add,
    spectralFlow_eq_negInertia_sub (L := P_orth) (by linarith) hP_cont
      (fun t ht ↦ ⟨(hP_Fred t ht).1, (hP_Fred t ht).2, finite_negInertia_of_finDim _⟩)]
  have hP0 : P_orth (b + 1) = Qob := by dsimp only [P_orth]; ext x; simp
  have hP1 : P_orth (b + 2) = Qoa := by
    dsimp only [P_orth]; rw [show b + 2 - (b + 1) = 1 by ring]; ext x; simp
  rw [hP0, hP1]

private lemma glue4_spectralFlow_restrict_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (W : Submodule ℝ H) (hW_closed : IsClosed (W : Set H))
    [CompleteSpace W] [W.CoFG] {a b : ℝ} (hab : a ≤ b)
    {f₀ f₁ f₂ f₃ : ℝ → H →L[ℝ] H}
    (hf₀ : ContinuousOn f₀ (Set.Icc a b))
    (hf₁ : ContinuousOn f₁ (Set.Icc b (b + 1)))
    (hf₂ : ContinuousOn f₂ (Set.Icc (b + 1) (b + 2)))
    (hf₃ : ContinuousOn f₃ (Set.Icc (b + 2) (b + 3)))
    (hFred₀ : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (f₀ s) ∧ (f₀ s).IsFredholm)
    (hFred₁ : ∀ s ∈ Set.Icc b (b + 1), IsSelfAdjoint (f₁ s) ∧ (f₁ s).IsFredholm)
    (hFred₂ : ∀ s ∈ Set.Icc (b + 1) (b + 2), IsSelfAdjoint (f₂ s) ∧ (f₂ s).IsFredholm)
    (hFred₃ : ∀ s ∈ Set.Icc (b + 2) (b + 3), IsSelfAdjoint (f₃ s) ∧ (f₃ s).IsFredholm)
    (h01 : f₀ b = f₁ b) (h12 : f₁ (b + 1) = f₂ (b + 1))
    (h23 : f₂ (b + 2) = f₃ (b + 2)) (h30 : f₃ (b + 3) = f₀ a) :
    let compW (S : H →L[ℝ] H) : W →L[ℝ] W := W.orthogonalProjectionOnto ∘L S ∘L W.subtypeL
    ContinuousLinearMap.spectralFlow f₀ a b +
        ContinuousLinearMap.spectralFlow f₁ b (b + 1) +
        ContinuousLinearMap.spectralFlow f₂ (b + 1) (b + 2) +
        ContinuousLinearMap.spectralFlow f₃ (b + 2) (b + 3) =
      ContinuousLinearMap.spectralFlow (fun s ↦ compW (f₀ s)) a b +
        ContinuousLinearMap.spectralFlow (fun s ↦ compW (f₁ s)) b (b + 1) +
        ContinuousLinearMap.spectralFlow (fun s ↦ compW (f₂ s)) (b + 1) (b + 2) +
        ContinuousLinearMap.spectralFlow (fun s ↦ compW (f₃ s)) (b + 2) (b + 3) := by
  intro compW
  let L_tot (t : ℝ) : H →L[ℝ] H :=
    if t ≤ b then f₀ t else if t ≤ b + 1 then f₁ t else if t ≤ b + 2 then f₂ t else f₃ t
  have hcont_tot : ContinuousOn L_tot (Set.Icc a (b + 3)) :=
    continuousOn_Icc_glue4 hf₀ hf₁ hf₂ hf₃ h01 h12 h23
  have hFred_tot : ∀ t ∈ Set.Icc a (b + 3), IsSelfAdjoint (L_tot t) ∧ (L_tot t).IsFredholm := by
    intro t ht; dsimp only [L_tot]
    split_ifs with h0 h1 h2
    · exact hFred₀ t ⟨ht.1, h0⟩
    · exact hFred₁ t ⟨le_of_not_ge h0, h1⟩
    · exact hFred₂ t ⟨le_of_not_ge h1, h2⟩
    · exact hFred₃ t ⟨le_of_not_ge h2, ht.2⟩
  let Q_tot : ℝ → H →L[ℝ] H →L[ℝ] ℝ := fun t ↦ (L_tot t).bilinOfOp
  have hQ_tot_cont : ContinuousOn Q_tot (Set.Icc a (b + 3)) := continuousOn_bilinOfOp hcont_tot
  have hQ_tot_Fred : ∀ t ∈ Set.Icc a (b + 3),
      (Q_tot t).toBilinForm.IsSymm ∧ (Q_tot t).IsFredholm := fun t ht ↦
    ⟨(isSelfAdjoint_rieszOp_iff _).mp (by simpa [Q_tot] using (hFred_tot t ht).1),
     (isFredholm_rieszOp_iff _).mp (by simpa [Q_tot] using (hFred_tot t ht).2)⟩
  have hQ_tot_closed : Q_tot a = Q_tot (b + 3) := by
    have ha_val : L_tot a = f₀ a := by
      dsimp only [L_tot]; split_ifs; rfl
    have hb3_val : L_tot (b + 3) = f₀ a := by
      dsimp only [L_tot]; split_ifs <;> first | exact h30 | linarith
    simp only [Q_tot, ha_val, hb3_val]
  have hclosed_res := spectralFlow_restrictBilin_eq_of_closed_hilbert (by linarith : a ≤ b + 3)
    hQ_tot_cont hQ_tot_Fred hQ_tot_closed W hW_closed
  have hLHS_eq :
      ContinuousLinearMap.spectralFlow (fun s ↦ (Q_tot s).rieszOp) a (b + 3) =
      ContinuousLinearMap.spectralFlow L_tot a (b + 3) :=
    spectralFlow_congr_eqOn (L₁ := fun s ↦ (Q_tot s).rieszOp) (L₂ := L_tot) fun t _ ↦
      rieszOp_bilinOfOp (L_tot t)
  let LW_tot : ℝ → W →L[ℝ] W := fun t ↦ compW (L_tot t)
  have hres_riesz (S : H →L[ℝ] H) : (S.bilinOfOp.restrictBilin W).rieszOp = compW S := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    rw [inner_rieszOp_left, restrictBilin_apply, bilinOfOp_apply]
    exact (orthProj_inner_subtype W (S (u : H)) v).symm
  have hRHS_eq :
      ContinuousLinearMap.spectralFlow (fun s ↦ ((Q_tot s).restrictBilin W).rieszOp) a (b + 3) =
      ContinuousLinearMap.spectralFlow LW_tot a (b + 3) :=
    spectralFlow_congr_eqOn (L₁ := fun s ↦ ((Q_tot s).restrictBilin W).rieszOp) (L₂ := LW_tot)
      fun t _ ↦ hres_riesz (L_tot t)
  have hsplit_tot : ContinuousLinearMap.spectralFlow L_tot a (b + 3) =
      ContinuousLinearMap.spectralFlow L_tot a b +
      ContinuousLinearMap.spectralFlow L_tot b (b + 1) +
      ContinuousLinearMap.spectralFlow L_tot (b + 1) (b + 2) +
      ContinuousLinearMap.spectralFlow L_tot (b + 2) (b + 3) := by
    rw [spectralFlow_add_adjacent (L := L_tot) hab (by linarith : b ≤ b + 3) hcont_tot hFred_tot,
      spectralFlow_add_adjacent (L := L_tot) (by linarith : b ≤ b + 1) (by linarith : b + 1 ≤ b + 3)
        (hcont_tot.mono (Set.Icc_subset_Icc_left hab))
        (fun s hs ↦ hFred_tot s (Set.Icc_subset_Icc_left hab hs)),
      spectralFlow_add_adjacent (L := L_tot) (by linarith : b + 1 ≤ b + 2)
        (by linarith : b + 2 ≤ b + 3)
        (hcont_tot.mono (Set.Icc_subset_Icc_left (by linarith)))
        (fun s hs ↦ hFred_tot s (Set.Icc_subset_Icc_left (by linarith) hs))]
    ring
  have hcont_LW_tot : ContinuousOn LW_tot (Set.Icc a (b + 3)) :=
    continuous_const.continuousOn.clm_comp (hcont_tot.clm_comp continuous_const.continuousOn)
  have hFred_LW_tot : ∀ t ∈ Set.Icc a (b + 3), IsSelfAdjoint (LW_tot t) ∧ (LW_tot t).IsFredholm :=
    fun t ht ↦ by
      have hqt := hQ_tot_Fred t ht
      have heq : LW_tot t = ((Q_tot t).restrictBilin W).rieszOp := (hres_riesz (L_tot t)).symm
      rw [heq]
      exact ⟨(isSelfAdjoint_rieszOp_iff _).mpr (isSymm_toBilinForm_restrictBilin hqt.1 W),
        (isFredholm_rieszOp_iff _).mpr (hqt.2.restrictBilin hW_closed)⟩
  have hsplit_LW : ContinuousLinearMap.spectralFlow LW_tot a (b + 3) =
      ContinuousLinearMap.spectralFlow LW_tot a b +
      ContinuousLinearMap.spectralFlow LW_tot b (b + 1) +
      ContinuousLinearMap.spectralFlow LW_tot (b + 1) (b + 2) +
      ContinuousLinearMap.spectralFlow LW_tot (b + 2) (b + 3) := by
    rw [spectralFlow_add_adjacent (L := LW_tot) hab (by linarith : b ≤ b + 3)
        hcont_LW_tot hFred_LW_tot,
      spectralFlow_add_adjacent (L := LW_tot) (by linarith : b ≤ b + 1)
        (by linarith : b + 1 ≤ b + 3)
        (hcont_LW_tot.mono (Set.Icc_subset_Icc_left hab))
        (fun s hs ↦ hFred_LW_tot s (Set.Icc_subset_Icc_left hab hs)),
      spectralFlow_add_adjacent (L := LW_tot) (by linarith : b + 1 ≤ b + 2)
        (by linarith : b + 2 ≤ b + 3)
        (hcont_LW_tot.mono (Set.Icc_subset_Icc_left (by linarith)))
        (fun s hs ↦ hFred_LW_tot s (Set.Icc_subset_Icc_left (by linarith) hs))]
    ring
  have h_eq0 : Set.EqOn L_tot f₀ (Set.Icc a b) := fun t ht ↦ by
    dsimp only [L_tot]; split_ifs
    · rfl
    all_goals linarith [ht.1, ht.2]
  have h_eq1 : Set.EqOn L_tot f₁ (Set.Icc b (b + 1)) := fun t ht ↦ by
    dsimp only [L_tot]; split_ifs with h0
    · obtain rfl := le_antisymm h0 ht.1; exact h01
    · rfl
    all_goals linarith [ht.1, ht.2]
  have h_eq2 : Set.EqOn L_tot f₂ (Set.Icc (b + 1) (b + 2)) := fun t ht ↦ by
    dsimp only [L_tot]; split_ifs with h0 h1
    · linarith [ht.1, ht.2]
    · obtain rfl := le_antisymm h1 ht.1; exact h12
    · rfl
    · linarith [ht.1, ht.2]
  have h_eq3 : Set.EqOn L_tot f₃ (Set.Icc (b + 2) (b + 3)) := fun t ht ↦ by
    dsimp only [L_tot]; split_ifs with h0 h1 h2
    · linarith [ht.1, ht.2]
    · linarith [ht.1, ht.2]
    · obtain rfl := le_antisymm h2 ht.1; exact h23
    · rfl
  rw [hLHS_eq, hRHS_eq, hsplit_tot, hsplit_LW,
    spectralFlow_congr_eqOn (L₁ := L_tot) (L₂ := f₀) h_eq0,
    spectralFlow_congr_eqOn (L₁ := L_tot) (L₂ := f₁) h_eq1,
    spectralFlow_congr_eqOn (L₁ := L_tot) (L₂ := f₂) h_eq2,
    spectralFlow_congr_eqOn (L₁ := L_tot) (L₂ := f₃) h_eq3,
    spectralFlow_congr_eqOn (L₁ := LW_tot) (L₂ := fun s ↦ compW (f₀ s))
      (fun t ht ↦ congrArg compW (h_eq0 ht)),
    spectralFlow_congr_eqOn (L₁ := LW_tot) (L₂ := fun s ↦ compW (f₁ s))
      (fun t ht ↦ congrArg compW (h_eq1 ht)),
    spectralFlow_congr_eqOn (L₁ := LW_tot) (L₂ := fun s ↦ compW (f₂ s))
      (fun t ht ↦ congrArg compW (h_eq2 ht)),
    spectralFlow_congr_eqOn (L₁ := LW_tot) (L₂ := fun s ↦ compW (f₃ s))
      (fun t ht ↦ congrArg compW (h_eq3 ht))] at hclosed_res
  exact hclosed_res

private theorem spectralFlow_sub_restrictBilin_eq_of_disjoint_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    {Q : ℝ → H →L[ℝ] H →L[ℝ] ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn Q (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, (Q s).toBilinForm.IsSymm ∧ (Q s).IsFredholm)
    (hneg_a : (Q a).rieszOp.negInertia = ⊤) (hpos_a : (Q a).rieszOp.posInertia = ⊤)
    (hneg_b : (Q b).rieszOp.negInertia = ⊤) (hpos_b : (Q b).rieszOp.posInertia = ⊤)
    (W : Submodule ℝ H) (hW_closed : IsClosed (W : Set H)) [CompleteSpace W] [W.CoFG]
    (hdisj_a : Disjoint W ((Q a).toBilinForm.orthogonal W))
    (hdisj_b : Disjoint W ((Q b).toBilinForm.orthogonal W)) :
    ContinuousLinearMap.spectralFlow (fun s ↦ (Q s).rieszOp) a b -
        ContinuousLinearMap.spectralFlow (fun s ↦ ((Q s).restrictBilin W).rieszOp) a b =
      ((((Q a).restrictBilin ((Q a).toBilinForm.orthogonal W)).toBilinForm).negInertiaIndex ⊤ :
          ℤ) -
        ((((Q b).restrictBilin ((Q b).toBilinForm.orthogonal W)).toBilinForm).negInertiaIndex ⊤ :
          ℤ) := by
  have : FiniteDimensional ℝ Wᗮ := W.quotientEquivOrthogonal.toLinearEquiv.finiteDimensional
  have : CompleteSpace Wᗮ := FiniteDimensional.completeSpace ℝ Wᗮ
  have : SeparableSpace W := inferInstanceAs (SeparableSpace (W : Set H))
  let L : ℝ → H →L[ℝ] H := fun s ↦ (Q s).rieszOp
  let L_W : ℝ → W →L[ℝ] W := fun s ↦ ((Q s).restrictBilin W).rieszOp
  have hcontL : ContinuousOn L (Set.Icc a b) := continuousOn_rieszOp hcont
  have hFredL : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L s) ∧ (L s).IsFredholm := fun s hs ↦
    ⟨(isSelfAdjoint_rieszOp_iff _).mpr (hFred s hs).1,
     (isFredholm_rieszOp_iff _).mpr (hFred s hs).2⟩
  have hcontL_W : ContinuousOn L_W (Set.Icc a b) :=
    continuousOn_rieszOp (continuousOn_restrictBilin hcont W)
  have hFredL_W : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L_W s) ∧ (L_W s).IsFredholm := fun s hs ↦
    ⟨(isSelfAdjoint_rieszOp_iff _).mpr (isSymm_toBilinForm_restrictBilin (hFred s hs).1 W),
     (isFredholm_rieszOp_iff _).mpr ((hFred s hs).2.restrictBilin hW_closed)⟩
  have hLW_inv_a : (L_W a).IsInvertible := (isInvertible_rieszOp_iff _).mpr
    ((hFred a (Set.left_mem_Icc.mpr hab)).2.isInvertible_restrictBilin_of_disjoint
      (Or.inl (hFred a (Set.left_mem_Icc.mpr hab)).1) hW_closed hdisj_a)
  have hLW_inv_b : (L_W b).IsInvertible := (isInvertible_rieszOp_iff _).mpr
    ((hFred b (Set.right_mem_Icc.mpr hab)).2.isInvertible_restrictBilin_of_disjoint
      (Or.inl (hFred b (Set.right_mem_Icc.mpr hab)).1) hW_closed hdisj_b)
  obtain ⟨γW, hγW_cont, hγW_0, hγW_1, hγW_prop⟩ :=
    exists_path_isSelfAdjoint_isInvertible_of_stronglyIndefinite
      (hFredL_W b (Set.right_mem_Icc.mpr hab)).1 hLW_inv_b
      (negInertia_cofg_restrictBilin_eq_top (hFred b (Set.right_mem_Icc.mpr hab)).1 hneg_b)
      (posInertia_cofg_restrictBilin_eq_top (hFred b (Set.right_mem_Icc.mpr hab)).1 hpos_b)
      (hFredL_W a (Set.left_mem_Icc.mpr hab)).1 hLW_inv_a
      (negInertia_cofg_restrictBilin_eq_top (hFred a (Set.left_mem_Icc.mpr hab)).1 hneg_a)
      (posInertia_cofg_restrictBilin_eq_top (hFred a (Set.left_mem_Icc.mpr hab)).1 hpos_a)
  let Ua := (Q a).toBilinForm.orthogonal W
  let Ub := (Q b).toBilinForm.orthogonal W
  have hTop_a : W.IsTopCompl Ua :=
    (hFred a (Set.left_mem_Icc.mpr hab)).2.isTopCompl_orthogonal_of_disjoint
      (Or.inl (hFred a (Set.left_mem_Icc.mpr hab)).1) hW_closed hdisj_a
  have hTop_b : W.IsTopCompl Ub :=
    (hFred b (Set.right_mem_Icc.mpr hab)).2.isTopCompl_orthogonal_of_disjoint
      (Or.inl (hFred b (Set.right_mem_Icc.mpr hab)).1) hW_closed hdisj_b
  let ψa : Wᗮ ≃L[ℝ] Ua := orthoToSubmoduleEquiv hW_closed hTop_a
  let ψb : Wᗮ ≃L[ℝ] Ub := orthoToSubmoduleEquiv hW_closed hTop_b
  let Q_orth_a : Wᗮ →L[ℝ] Wᗮ := (((Q a).restrictBilin Ua).congrBilin ψa).rieszOp
  let Q_orth_b : Wᗮ →L[ℝ] Wᗮ := (((Q b).restrictBilin Ub).congrBilin ψb).rieszOp
  have hQoa_sa : IsSelfAdjoint Q_orth_a := (isSelfAdjoint_rieszOp_iff _).mpr
    ((isSymm_toBilinForm_congrBilin_iff ψa _).mpr
      (isSymm_toBilinForm_restrictBilin (hFred a (Set.left_mem_Icc.mpr hab)).1 Ua))
  have hQob_sa : IsSelfAdjoint Q_orth_b := (isSelfAdjoint_rieszOp_iff _).mpr
    ((isSymm_toBilinForm_congrBilin_iff ψb _).mpr
      (isSymm_toBilinForm_restrictBilin (hFred b (Set.right_mem_Icc.mpr hab)).1 Ub))
  let Φ : WithLp 2 (W × Wᗮ) ≃ₗᵢ[ℝ] H := orthDirectSumEquiv W hW_closed
  let Φc : WithLp 2 (W × Wᗮ) ≃L[ℝ] H := Φ.toContinuousLinearEquiv
  have hshear_prod (s : ℝ) (hs : s ∈ Set.Icc a b)
      (hDisj : Disjoint W ((Q s).toBilinForm.orthogonal W)) :
      let U := (Q s).toBilinForm.orthogonal W
      let hTop : W.IsTopCompl U :=
        (hFred s hs).2.isTopCompl_orthogonal_of_disjoint (Or.inl (hFred s hs).1) hW_closed hDisj
      let ψ : Wᗮ ≃L[ℝ] U := orthoToSubmoduleEquiv hW_closed hTop
      let M1 := shearComplementCLM hW_closed hTop 1
      let Q_orth : Wᗮ →L[ℝ] Wᗮ := (((Q s).restrictBilin U).congrBilin ψ).rieszOp
      M1.adjoint ∘L L s ∘L M1 =
        (Φc : WithLp 2 (W × Wᗮ) →L[ℝ] H) ∘L prodOp (L_W s) Q_orth ∘L
          (Φc.symm : H →L[ℝ] WithLp 2 (W × Wᗮ)) := by
    intro U hTop ψ M1 Q_orth
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
    obtain ⟨u, rfl⟩ := Φc.surjective x
    obtain ⟨v, rfl⟩ := Φc.surjective y
    have hΦ_coe (z : WithLp 2 (W × Wᗮ)) : (Φc z : H) = (z.ofLp.1 : H) + (z.ofLp.2 : H) := rfl
    rw [comp_apply, comp_apply, adjoint_inner_left, comp_apply, comp_apply]
    have hΦsymm_u : (Φc.symm : H →L[ℝ] WithLp 2 (W × Wᗮ)) (Φc u) = u := Φc.symm_apply_apply u
    rw [hΦsymm_u]
    change ⟪L s (M1 (Φc u)), M1 (Φc v)⟫_ℝ =
      ⟪(Φc : WithLp 2 (W × Wᗮ) →L[ℝ] H) (prodOp (L_W s) Q_orth u), Φc v⟫_ℝ
    have hM1 (z : WithLp 2 (W × Wᗮ)) :
        M1 (Φc z) = (z.ofLp.1 : H) + (ψ z.ofLp.2 : H) := by
      rw [hΦ_coe, map_add, shearComplementCLM_apply_mem hW_closed hTop 1 z.ofLp.1.2,
        shearComplementCLM_one_apply_orth hW_closed hTop z.ofLp.2]
    rw [hM1 u, hM1 v, inner_rieszOp_left]
    simp only [map_add, add_apply]
    have horth₁ : (Q s) (u.ofLp.1 : H) (ψ v.ofLp.2 : H) = 0 :=
      (ψ v.ofLp.2).2 u.ofLp.1.1 u.ofLp.1.2
    have horth₂ : (Q s) (ψ u.ofLp.2 : H) (v.ofLp.1 : H) = 0 := by
      rw [isSymm_toBilinForm_iff.mp (hFred s hs).1]
      exact (ψ u.ofLp.2).2 v.ofLp.1.1 v.ofLp.1.2
    rw [horth₁, horth₂, add_zero, zero_add]
    have hLHS1 : (Q s) (u.ofLp.1 : H) (v.ofLp.1 : H) = ⟪L_W s u.ofLp.1, v.ofLp.1⟫_ℝ := by
      rw [inner_rieszOp_left]; rfl
    have hLHS2 : (Q s) (ψ u.ofLp.2 : H) (ψ v.ofLp.2 : H) = ⟪Q_orth u.ofLp.2, v.ofLp.2⟫_ℝ := by
      rw [inner_rieszOp_left]; rfl
    rw [hLHS1, hLHS2]
    change _ = ⟪Φ (prodOp (L_W s) Q_orth u), Φ v⟫_ℝ
    rw [Φ.inner_map_map, WithLp.prod_inner_apply]; rfl
  let seg1 (t : ℝ) : H →L[ℝ] H :=
    (shearComplementCLM hW_closed hTop_b (t - b)).adjoint ∘L L b ∘L
      shearComplementCLM hW_closed hTop_b (t - b)
  let seg2 (t : ℝ) : H →L[ℝ] H :=
    (Φc : WithLp 2 (W × Wᗮ) →L[ℝ] H) ∘L
      prodOp (γW (t - (b + 1))) ((1 - (t - (b + 1))) • Q_orth_b + (t - (b + 1)) • Q_orth_a) ∘L
      (Φc.symm : H →L[ℝ] WithLp 2 (W × Wᗮ))
  let seg3 (t : ℝ) : H →L[ℝ] H :=
    (shearComplementCLM hW_closed hTop_a (b + 3 - t)).adjoint ∘L L a ∘L
      shearComplementCLM hW_closed hTop_a (b + 3 - t)
  have h0_eq : shearComplementCLM hW_closed hTop_b 0 = ContinuousLinearMap.id ℝ H := by
    ext x; simp [shearComplementCLM]
  have h0_eq_a : shearComplementCLM hW_closed hTop_a 0 = ContinuousLinearMap.id ℝ H := by
    ext x; simp [shearComplementCLM]
  have hb_eq : L b = seg1 b := by
    dsimp only [seg1]; rw [sub_self, h0_eq, adjoint_id]; ext x; simp
  have hb1_eq : seg1 (b + 1) = seg2 (b + 1) := by
    dsimp only [seg1, seg2]
    have hP0 : (1 - (b + 1 - (b + 1))) • Q_orth_b + (b + 1 - (b + 1)) • Q_orth_a = Q_orth_b := by
      ext x; simp
    change (shearComplementCLM hW_closed hTop_b (b + 1 - b)).adjoint ∘L L b ∘L
        shearComplementCLM hW_closed hTop_b (b + 1 - b) =
      (Φc : WithLp 2 (W × Wᗮ) →L[ℝ] H) ∘L
        prodOp (γW (b + 1 - (b + 1)))
          ((1 - (b + 1 - (b + 1))) • Q_orth_b + (b + 1 - (b + 1)) • Q_orth_a) ∘L
          (Φc.symm : H →L[ℝ] WithLp 2 (W × Wᗮ))
    rw [hP0, add_sub_cancel_left, sub_self, hγW_0]
    exact hshear_prod b (Set.right_mem_Icc.mpr hab) hdisj_b
  have hb2_eq : seg2 (b + 2) = seg3 (b + 2) := by
    dsimp only [seg2, seg3]
    have h12 : (b + 2) - (b + 1) = 1 := by ring
    have h32 : b + 3 - (b + 2) = 1 := by ring
    have hP1 : (1 - (b + 2 - (b + 1))) • Q_orth_b + (b + 2 - (b + 1)) • Q_orth_a = Q_orth_a := by
      rw [h12]; ext x; simp
    change (Φc : WithLp 2 (W × Wᗮ) →L[ℝ] H) ∘L
        prodOp (γW (b + 2 - (b + 1)))
          ((1 - (b + 2 - (b + 1))) • Q_orth_b + (b + 2 - (b + 1)) • Q_orth_a) ∘L
          (Φc.symm : H →L[ℝ] WithLp 2 (W × Wᗮ)) =
      (shearComplementCLM hW_closed hTop_a (b + 3 - (b + 2))).adjoint ∘L L a ∘L
        shearComplementCLM hW_closed hTop_a (b + 3 - (b + 2))
    rw [hP1, h12, h32, hγW_1]
    exact (hshear_prod a (Set.left_mem_Icc.mpr hab) hdisj_a).symm
  have hb3_eq : seg3 (b + 3) = L a := by
    dsimp only [seg3]; rw [sub_self, h0_eq_a, adjoint_id]; ext x; simp
  obtain ⟨hcont_seg1, hFred_seg1, hSF_seg1⟩ := shearSeg_props hW_closed hTop_b
    (hFredL b (Set.right_mem_Icc.mpr hab)).1 (hFredL b (Set.right_mem_Icc.mpr hab)).2
    (by linarith : b ≤ b + 1) (f := fun t ↦ t - b)
    (continuous_id.sub continuous_const).continuousOn
  obtain ⟨hcont_seg2, hFred_seg2, hSF_seg2⟩ := diagSeg_props W hW_closed hγW_cont hγW_prop
    hQob_sa hQoa_sa b
  obtain ⟨hcont_seg3, hFred_seg3, hSF_seg3⟩ := shearSeg_props hW_closed hTop_a
    (hFredL a (Set.left_mem_Icc.mpr hab)).1 (hFredL a (Set.left_mem_Icc.mpr hab)).2
    (by linarith : b + 2 ≤ b + 3) (f := fun t ↦ b + 3 - t)
    (continuous_const.sub continuous_id).continuousOn
  change ContinuousOn seg2 (Set.Icc (b + 1) (b + 2)) at hcont_seg2
  change ∀ t ∈ Set.Icc (b + 1) (b + 2), IsSelfAdjoint (seg2 t) ∧ (seg2 t).IsFredholm at hFred_seg2
  change ContinuousLinearMap.spectralFlow seg2 (b + 1) (b + 2) =
    (Q_orth_b.negInertia.toNat : ℤ) - (Q_orth_a.negInertia.toNat : ℤ) at hSF_seg2
  have hglue := glue4_spectralFlow_restrict_eq W hW_closed hab (f₀ := L) (f₁ := seg1) (f₂ := seg2)
    (f₃ := seg3) hcontL hcont_seg1 hcont_seg2 hcont_seg3 hFredL hFred_seg1 hFred_seg2 hFred_seg3
    hb_eq hb1_eq hb2_eq hb3_eq
  dsimp only at hglue
  let compW (S : H →L[ℝ] H) : W →L[ℝ] W := W.orthogonalProjectionOnto ∘L S ∘L W.subtypeL
  have hcomp_L (t : ℝ) : compW (L t) = L_W t := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    rw [inner_rieszOp_left, restrictBilin_apply, ← inner_rieszOp_left]
    exact orthProj_inner_subtype W (L t (u : H)) v
  have hcomp_seg1 (t : ℝ) : compW (seg1 t) = L_W b := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    rw [inner_rieszOp_left, restrictBilin_apply, ← inner_rieszOp_left]
    change ⟪W.orthogonalProjectionOnto (seg1 t (u : H)), v⟫_ℝ = _
    rw [orthProj_inner_subtype]; dsimp only [seg1]; rw [comp_apply, comp_apply, adjoint_inner_left,
      shearComplementCLM_apply_mem hW_closed hTop_b _ u.2,
      shearComplementCLM_apply_mem hW_closed hTop_b _ v.2]
  have hcomp_seg2 (t : ℝ) : compW (seg2 t) = γW (t - (b + 1)) := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    have hΦsymm (w : W) :
        (Φc.symm : H →L[ℝ] WithLp 2 (W × Wᗮ)) (w : H) = WithLp.toLp 2 (w, 0) :=
      Φc.injective (by
        change Φc (Φc.symm (w : H)) = Φc (WithLp.toLp 2 (w, 0))
        rw [Φc.apply_symm_apply]; change (w : H) = (w : H) + 0; rw [add_zero])
    change ⟪W.orthogonalProjectionOnto (seg2 t (u : H)), v⟫_ℝ = _
    rw [orthProj_inner_subtype]; dsimp only [seg2]; rw [comp_apply, comp_apply, hΦsymm u]
    change ⟪Φ (prodOp (γW (t - (b + 1))) _ (WithLp.toLp 2 (u, 0))), (v : H)⟫_ℝ = _
    rw [show (v : H) = Φ (WithLp.toLp 2 (v, 0)) from (add_zero (v : H)).symm,
      Φ.inner_map_map, WithLp.prod_inner_apply, prodOp_apply]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_right, add_zero]
  have hcomp_seg3 (t : ℝ) : compW (seg3 t) = L_W a := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    rw [inner_rieszOp_left, restrictBilin_apply, ← inner_rieszOp_left]
    change ⟪W.orthogonalProjectionOnto (seg3 t (u : H)), v⟫_ℝ = _
    rw [orthProj_inner_subtype]; dsimp only [seg3]; rw [comp_apply, comp_apply, adjoint_inner_left,
      shearComplementCLM_apply_mem hW_closed hTop_a _ u.2,
      shearComplementCLM_apply_mem hW_closed hTop_a _ v.2]
  have hLW_ab : ContinuousLinearMap.spectralFlow (fun s ↦ compW (L s)) a b =
      ContinuousLinearMap.spectralFlow L_W a b :=
    spectralFlow_congr_eqOn (L₁ := fun s ↦ compW (L s)) (L₂ := L_W) fun s _ ↦ hcomp_L s
  have hLW_b1 : ContinuousLinearMap.spectralFlow (fun s ↦ compW (seg1 s)) b (b + 1) = 0 := by
    rw [spectralFlow_congr_eqOn (L₁ := fun s ↦ compW (seg1 s)) (L₂ := fun _ ↦ L_W b)
      fun s _ ↦ hcomp_seg1 s, spectralFlow_const]
  have hLW_b2 : ContinuousLinearMap.spectralFlow (fun s ↦ compW (seg2 s)) (b + 1) (b + 2) = 0 := by
    rw [spectralFlow_congr_eqOn (L₁ := fun s ↦ compW (seg2 s))
      (L₂ := fun t ↦ γW (t - (b + 1))) fun s _ ↦ hcomp_seg2 s]
    exact spectralFlow_eq_zero_of_isInvertible (L := fun t ↦ γW (t - (b + 1))) (by linarith)
      (hγW_cont.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht ↦ by
        have hp := hγW_prop (t - (b + 1)) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact ⟨hp.1, hp.2.isFredholm⟩)
      (fun t ht ↦ (hγW_prop (t - (b + 1)) ⟨by linarith [ht.1], by linarith [ht.2]⟩).2)
  have hLW_b3 : ContinuousLinearMap.spectralFlow (fun s ↦ compW (seg3 s)) (b + 2) (b + 3) = 0 := by
    rw [spectralFlow_congr_eqOn (L₁ := fun s ↦ compW (seg3 s)) (L₂ := fun _ ↦ L_W a)
      fun s _ ↦ hcomp_seg3 s, spectralFlow_const]
  have hQoa_ind : Q_orth_a.negInertia.toNat =
      (((Q a).restrictBilin Ua).toBilinForm).negInertiaIndex ⊤ := by
    have : FiniteDimensional ℝ Ua := (ψa.toLinearEquiv).finiteDimensional
    rw [negInertia_toNat_eq_innerBilinForm_negInertiaIndex]
    exact negInertiaIndex_top_congr Q_orth_a.innerBilinForm (((Q a).restrictBilin Ua).toBilinForm)
      ψa.toLinearEquiv fun x y ↦ by
      rw [innerBilinForm_apply, real_inner_comm, inner_rieszOp_left,
        isSymm_toBilinForm_iff.mp ((isSymm_toBilinForm_congrBilin_iff ψa _).mpr
          (isSymm_toBilinForm_restrictBilin (hFred a (Set.left_mem_Icc.mpr hab)).1 Ua))]
      rfl
  have hQob_ind : Q_orth_b.negInertia.toNat =
      (((Q b).restrictBilin Ub).toBilinForm).negInertiaIndex ⊤ := by
    have : FiniteDimensional ℝ Ub := (ψb.toLinearEquiv).finiteDimensional
    rw [negInertia_toNat_eq_innerBilinForm_negInertiaIndex]
    exact negInertiaIndex_top_congr Q_orth_b.innerBilinForm (((Q b).restrictBilin Ub).toBilinForm)
      ψb.toLinearEquiv fun x y ↦ by
      rw [innerBilinForm_apply, real_inner_comm, inner_rieszOp_left,
        isSymm_toBilinForm_iff.mp ((isSymm_toBilinForm_congrBilin_iff ψb _).mpr
          (isSymm_toBilinForm_restrictBilin (hFred b (Set.right_mem_Icc.mpr hab)).1 Ub))]
      rfl
  rw [hSF_seg1, hSF_seg2, hSF_seg3, hLW_ab, hLW_b1, hLW_b2, hLW_b3, hQoa_ind, hQob_ind] at hglue
  change ContinuousLinearMap.spectralFlow L a b - ContinuousLinearMap.spectralFlow L_W a b = _
  linarith only [hglue]

/-- Lemma `lemmanondegenerate`: for a strongly indefinite continuous path `Q` of symmetric Fredholm
bilinear forms on a separable real Hilbertable space `E` and a closed finite-codimensional subspace
`V ≤ E` such that `V` is non-degenerate for `Q a` and `Q b`,
`sf(Q, [a, b]) - sf(Q|_V, [a, b]) = ind(Q_a|_{V^{⊥_{Q_a}}}) - ind(Q_b|_{V^{⊥_{Q_b}}})`. -/
theorem spectralFlow_sub_restrictBilin_eq_of_disjoint
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsHilbertable ℝ E] [SeparableSpace E]
    {Q : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn Q (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, (Q s).toBilinForm.IsSymm ∧ (Q s).IsFredholm)
    (hneg_a : (((Q a).congrBilin (IsHilbertable.modelEquiv ℝ E).symm).rieszOp).negInertia = ⊤)
    (hpos_a : (((Q a).congrBilin (IsHilbertable.modelEquiv ℝ E).symm).rieszOp).posInertia = ⊤)
    (hneg_b : (((Q b).congrBilin (IsHilbertable.modelEquiv ℝ E).symm).rieszOp).negInertia = ⊤)
    (hpos_b : (((Q b).congrBilin (IsHilbertable.modelEquiv ℝ E).symm).rieszOp).posInertia = ⊤)
    (V : Submodule ℝ E) (hV_closed : IsClosed (V : Set E)) (hV_cofg : V.CoFG)
    (hdisj_a : Disjoint V ((Q a).toBilinForm.orthogonal V))
    (hdisj_b : Disjoint V ((Q b).toBilinForm.orthogonal V)) :
    ContinuousLinearMap.bilinSpectralFlow Q a b -
        ContinuousLinearMap.bilinSpectralFlow (fun s ↦ (Q s).restrictBilin V) a b =
      ((((Q a).restrictBilin ((Q a).toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex ⊤ :
          ℤ) -
        ((((Q b).restrictBilin ((Q b).toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex ⊤ :
          ℤ) := by
  have : V.CoFG := hV_cofg
  have : IsHilbertable ℝ V := IsHilbertable.submodule hV_closed
  let H₀ := HilbertableModel ℝ E
  let e : H₀ ≃L[ℝ] E := (IsHilbertable.modelEquiv ℝ E).symm
  have : SeparableSpace H₀ := e.symm.surjective.denseRange.separableSpace e.symm.continuous
  let Q_H : ℝ → H₀ →L[ℝ] H₀ →L[ℝ] ℝ := fun s ↦ (Q s).congrBilin e
  let W : Submodule ℝ H₀ := V.map (e.symm : E →ₗ[ℝ] H₀)
  have hW_closed : IsClosed (W : Set H₀) := by
    rw [Submodule.map_coe]; exact e.symm.toHomeomorph.isClosed_image.mpr hV_closed
  have hW_cofg : W.CoFG := by
    have : Module.Finite ℝ (E ⧸ V) := hV_cofg
    exact (Submodule.Quotient.equiv V W e.symm.toLinearEquiv rfl).finiteDimensional
  have : CompleteSpace W := hW_closed.completeSpace_coe
  have hcont_H : ContinuousOn Q_H (Set.Icc a b) := continuousOn_congrBilin e hcont
  have hFred_H : ∀ s ∈ Set.Icc a b, (Q_H s).toBilinForm.IsSymm ∧ (Q_H s).IsFredholm := fun s hs ↦
    ⟨(isSymm_toBilinForm_congrBilin_iff e _).mpr (hFred s hs).1,
     (isFredholm_congrBilin_iff e _).mpr (hFred s hs).2⟩
  have hW_map : W.map (e : H₀ →ₗ[ℝ] E) = V := by
    ext x; simp only [W, Submodule.mem_map, LinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv]
    exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hvx⟩ ↦ by simpa [← hvx] using hv,
      fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩
  let toL : W →ₗ[ℝ] V :=
    { toFun := fun w ↦ ⟨e w.1, hW_map ▸ Submodule.mem_map_of_mem w.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let invL : V →ₗ[ℝ] W :=
    { toFun := fun v ↦ ⟨e.symm v.1, ⟨v.1, v.2, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let eW : W ≃L[ℝ] V :=
    ContinuousLinearEquiv.equivOfInverse
      (toL.mkContinuous ‖(e : H₀ →L[ℝ] E)‖ fun w ↦ e.toContinuousLinearMap.le_opNorm w.1)
      (invL.mkContinuous ‖(e.symm : E →L[ℝ] H₀)‖ fun v ↦ e.symm.toContinuousLinearMap.le_opNorm v.1)
      (fun _ ↦ Subtype.ext (e.symm_apply_apply _))
      (fun _ ↦ Subtype.ext (e.apply_symm_apply _))
  have hdisj_H (s : ℝ) (hD : Disjoint V ((Q s).toBilinForm.orthogonal V)) :
      Disjoint W ((Q_H s).toBilinForm.orthogonal W) := by
    rw [Submodule.disjoint_def] at hD ⊢; intro x hxW hxO
    have hxV : e x ∈ V := by rw [← hW_map]; exact ⟨x, hxW, rfl⟩
    have hxOV : e x ∈ (Q s).toBilinForm.orthogonal V := fun v hv ↦ by
      have h0 := hxO (e.symm v) ⟨v, hv, rfl⟩
      dsimp only [Q_H] at h0
      rw [ContinuousLinearMap.toBilinForm_apply, congrBilin_apply, e.apply_symm_apply] at h0
      exact h0
    exact e.injective ((hD (e x) hxV hxOV).trans (map_zero e).symm)
  have hH := spectralFlow_sub_restrictBilin_eq_of_disjoint_hilbert hab hcont_H hFred_H
    hneg_a hpos_a hneg_b hpos_b W hW_closed (hdisj_H a hdisj_a) (hdisj_H b hdisj_b)
  have hcont_V : ContinuousOn (fun s ↦ (Q s).restrictBilin V) (Set.Icc a b) :=
    continuousOn_restrictBilin hcont V
  have hFred_V : ∀ s ∈ Set.Icc a b,
      ((Q s).restrictBilin V).toBilinForm.IsSymm ∧ ((Q s).restrictBilin V).IsFredholm :=
    fun s hs ↦ ⟨isSymm_toBilinForm_restrictBilin (hFred s hs).1 V,
      (hFred s hs).2.restrictBilin hV_closed⟩
  have hres_eq (s : ℝ) : ((Q s).restrictBilin V).congrBilin eW = (Q_H s).restrictBilin W := by
    ext u v; rfl
  rw [bilinSpectralFlow_eq_spectralFlow e Q a b hab hcont hFred,
    bilinSpectralFlow_eq_spectralFlow (E := ↥V) (H' := ↥W) eW
      (fun s ↦ (Q s).restrictBilin V) a b hab hcont_V hFred_V]
  simp_rw [hres_eq]
  have hind_eq (s : ℝ) (hs : s ∈ Set.Icc a b) :
      ((((Q_H s).restrictBilin ((Q_H s).toBilinForm.orthogonal W)).toBilinForm).negInertiaIndex ⊤ :
          ℤ) =
      ((((Q s).restrictBilin ((Q s).toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex ⊤ :
          ℤ) := by
    have : FiniteDimensional ℝ ↥((Q_H s).toBilinForm.orthogonal W) :=
      (hFred_H s hs).2.finiteDimensional_orthogonal (Or.inl (hFred_H s hs).1) hW_closed
    have : FiniteDimensional ℝ ↥((Q s).toBilinForm.orthogonal V) :=
      (hFred s hs).2.finiteDimensional_orthogonal (Or.inl (hFred s hs).1) hV_closed
    have hmap_orth : ((Q_H s).toBilinForm.orthogonal W).map (e : H₀ →ₗ[ℝ] E) =
        (Q s).toBilinForm.orthogonal V := by
      ext y; simp only [Submodule.mem_map, LinearMap.BilinForm.mem_orthogonal_iff,
        ContinuousLinearMap.toBilinForm_apply, LinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_toLinearEquiv]
      refine ⟨fun ⟨x, hxO, hxy⟩ v hv ↦ ?_,
        fun hyO ↦ ⟨e.symm y, fun w hw ↦ ?_, e.apply_symm_apply y⟩⟩
      · rw [← hxy]
        have h0 := hxO (e.symm v) ⟨v, hv, rfl⟩
        dsimp only [Q_H] at h0
        rw [congrBilin_apply, e.apply_symm_apply] at h0
        exact h0
      · have hwV : e w ∈ V := by rw [← hW_map]; exact ⟨w, hw, rfl⟩
        change (Q s) (e w) (e (e.symm y)) = 0; rw [e.apply_symm_apply]; exact hyO (e w) hwV
    let ψO : ↥((Q_H s).toBilinForm.orthogonal W) ≃ₗ[ℝ] ↥((Q s).toBilinForm.orthogonal V) :=
      (e.toLinearEquiv.submoduleMap ((Q_H s).toBilinForm.orthogonal W)).trans
        (LinearEquiv.ofEq _ _ hmap_orth)
    exact congrArg Nat.cast (negInertiaIndex_top_congr _ _ ψO fun _ _ ↦ rfl)
  rw [hH, hind_eq a (Set.left_mem_Icc.mpr hab), hind_eq b (Set.right_mem_Icc.mpr hab)]

end NondegenerateEndpoints

end Papers.arxiv_2410_06930

end
