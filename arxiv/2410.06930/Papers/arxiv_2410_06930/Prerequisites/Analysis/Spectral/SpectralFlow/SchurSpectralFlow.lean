/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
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

public import PaperLib.Analysis.Spectral.SpectralFlow.Hilbertable
public import PaperLib.Analysis.Spectral.SpectralFlow.FiniteDimInertia
public import PaperLib.Analysis.Spectral.HilbertInertia
public import PaperLib.Analysis.Spectral.VariationalInertia
public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Fredholm.SmallPerturbation

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.Fredholm.Prod

/-!
# Schur-Complement Spectral Flow on Real Hilbert and Hilbertable Spaces

Develops the orthogonal direct-sum operator `ContinuousLinearMap.prodOp`, admissible Schur
subspaces `ContinuousLinearMap.IsAdmissibleSchurSubspace`, local Schur complements
`ContinuousLinearMap.schurComplementOp`, two-stage Schur inertia splitting, and the local
Schur-complement spectral flow `ContinuousLinearMap.spectralFlow` (and `bilinSpectralFlow` on real
Hilbertable Banach spaces) together with partition independence.

## Main declarations

* `ContinuousLinearMap.prodOp`, `ContinuousLinearMap.negInertia_prodOp`: orthogonal direct sum of
  bounded linear operators on `WithLp 2 (H₁ × H₂)` and additivity of `negInertia`.
* `ContinuousLinearMap.IsAdmissibleSchurSubspace`, `ContinuousLinearMap.schurComplementOp`,
  `ContinuousLinearMap.negInertia_eq_add_schurComplementOp`,
  `ContinuousLinearMap.kerSchurComplementEquiv`: local Schur-complement reduction and block inertia
  decomposition.
* `ContinuousLinearMap.IsAdmissibleSchurPartition`,
  `ContinuousLinearMap.exists_isAdmissibleSchurPartition`, `ContinuousLinearMap.spectralFlow`,
  `ContinuousLinearMap.spectralFlow_eq_sum_schur`, `ContinuousLinearMap.bilinSpectralFlow`:
  existence and partition independence of Schur-complement spectral flow, along with shared
  projection/congruence API lemmas (`conj_isometry_eq_of_inner`, `inverse_of_equiv_eq`,
  `orthProj_inner_subtype`, `isSelfAdjoint_compress`, `subinterval_subset_Icc`).
-/

@[expose] public section
noncomputable section

open Module Submodule Topology Filter SpectralFlow
open LinearMap (BilinForm)

namespace ContinuousLinearMap

/-! ## Section 1: Local Schur-Complement Operator and Block Inertia Decomposition -/

section LocalSchur

open scoped InnerProductSpace

lemma linearIsometryCLE_adjoint {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] (e : E₁ ≃ₗᵢ[ℝ] E₂) :
    ContinuousLinearMap.adjoint (e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂) =
      e.symm.toContinuousLinearEquiv :=
  ContinuousLinearMap.ext fun y ↦ ext_inner_right ℝ fun x ↦ by
    rw [adjoint_inner_left, ← e.toContinuousLinearEquiv.apply_symm_apply y]
    change ⟪e (e.symm y), e x⟫_ℝ = ⟪e.symm (e (e.symm y)), x⟫_ℝ
    rw [e.symm_apply_apply]; exact e.inner_map_map (e.symm y) x

lemma conj_isometry_eq_of_inner {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) (B : E₂ →L[ℝ] E₂) (A : E₁ →L[ℝ] E₁)
    (h : ∀ x y, ⟪B (e x), e y⟫_ℝ = ⟪A x, y⟫_ℝ) :
    (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁) ∘L B ∘L
      (e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂) = A :=
  ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ by
    rw [comp_apply, comp_apply, ← linearIsometryCLE_adjoint e, adjoint_inner_left]; exact h x y

lemma finite_negInertia_of_finDim {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : E →L[ℝ] E) : A.negInertia ≠ ⊤ := by
  intro htop; have hle : A.negInertia ≤ (Module.finrank ℝ E : ℕ∞) := negInertia_eq_iSup A ▸
    iSup₂_le fun V _ ↦ iSup_le fun _ ↦ Nat.cast_le.mpr (Submodule.finrank_le V)
  rw [htop, top_le_iff] at hle; exact ENat.natCast_ne_top _ hle

lemma inverse_of_equiv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : E →L[ℝ] E} {e : E ≃L[ℝ] E} (he : e.toContinuousLinearMap = D) :
    D.inverse = e.symm.toContinuousLinearMap := by rw [← he, ContinuousLinearMap.inverse_equiv]

lemma isInvertible_conj_cle {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (e : E₁ ≃L[ℝ] E₂) {A : E₁ →L[ℝ] E₁} {B : E₂ →L[ℝ] E₂}
    (hconj : (e.symm : E₂ →L[ℝ] E₁) ∘L B ∘L (e : E₁ →L[ℝ] E₂) = A) (hA : A.IsInvertible) :
    B.IsInvertible := by
  obtain ⟨eA, heA⟩ := hA; refine ⟨e.symm.trans (eA.trans e), ContinuousLinearMap.ext fun y ↦ ?_⟩
  have h1 := DFunLike.congr_fun hconj (e.symm y)
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply, ← heA] at h1
  change e (eA (e.symm y)) = B y; rw [← h1, e.apply_symm_apply]

section ProdOp

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Orthogonal block-diagonal operator `A₁ ⊕ A₂` on `WithLp 2 (H₁ × H₂)`. -/
def prodOp (A₁ : H₁ →L[ℝ] H₁) (A₂ : H₂ →L[ℝ] H₂) :
    WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap ∘L
    A₁.prodMap A₂ ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).toContinuousLinearMap

/-- Definitional unfolding of `ContinuousLinearMap.prodOp`. -/
theorem prodOp_def (A₁ : H₁ →L[ℝ] H₁) (A₂ : H₂ →L[ℝ] H₂) :
    prodOp A₁ A₂ = (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap ∘L
        A₁.prodMap A₂ ∘L
        (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).toContinuousLinearMap := rfl

@[simp, grind =]
theorem prodOp_apply (A₁ : H₁ →L[ℝ] H₁) (A₂ : H₂ →L[ℝ] H₂) (x : WithLp 2 (H₁ × H₂)) :
    prodOp A₁ A₂ x = WithLp.toLp 2 (A₁ x.fst, A₂ x.snd) := rfl

theorem inner_prodOp (A₁ : H₁ →L[ℝ] H₁) (A₂ : H₂ →L[ℝ] H₂) (x y : WithLp 2 (H₁ × H₂)) :
    ⟪x, prodOp A₁ A₂ y⟫_ℝ = ⟪x.fst, A₁ y.fst⟫_ℝ + ⟪x.snd, A₂ y.snd⟫_ℝ := by
  rw [WithLp.prod_inner_apply]; rfl

theorem isSelfAdjoint_prodOp [CompleteSpace H₁] [CompleteSpace H₂]
    {A₁ : H₁ →L[ℝ] H₁} {A₂ : H₂ →L[ℝ] H₂}
    (h₁ : IsSelfAdjoint A₁) (h₂ : IsSelfAdjoint A₂) : IsSelfAdjoint (prodOp A₁ A₂) := by
  rw [isSelfAdjoint_iff']; ext x; apply ext_inner_left ℝ; intro y
  rw [adjoint_inner_right, real_inner_comm x (prodOp A₁ A₂ y), inner_prodOp, inner_prodOp,
    ← h₁.adjoint_eq, ← h₂.adjoint_eq, adjoint_inner_right, adjoint_inner_right,
    real_inner_comm y.fst (A₁ x.fst), real_inner_comm y.snd (A₂ x.snd),
    h₁.adjoint_eq, h₂.adjoint_eq]

theorem isInvertible_prodOp {A₁ : H₁ →L[ℝ] H₁} {A₂ : H₂ →L[ℝ] H₂}
    (h₁ : A₁.IsInvertible) (h₂ : A₂.IsInvertible) : (prodOp A₁ A₂).IsInvertible := by
  obtain ⟨e₁, rfl⟩ := h₁; obtain ⟨e₂, rfl⟩ := h₂
  exact ⟨(WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).trans
    ((e₁.prodCongr e₂).trans (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm),
    ContinuousLinearMap.ext fun _ ↦ rfl⟩

private lemma negInertiaIndex_le_of_proj_emb {G₁ G₂ G : Type*}
    [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℝ G₂]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (A₁ : G₁ →L[ℝ] G₁) (A₂ : G₂ →L[ℝ] G₂) (AG : G →L[ℝ] G)
    (W : Submodule ℝ (WithLp 2 (G₁ × G₂))) [FiniteDimensional ℝ W]
    (Q : LinearMap.BilinForm ℝ W)
    (hQ_diag : ∀ w : W, Q w w = ⟪(w : WithLp 2 (G₁ × G₂)), prodOp A₁ A₂ w⟫_ℝ)
    (S : Submodule ℝ W) (emb : G →ₗ[ℝ] WithLp 2 (G₁ × G₂))
    (proj : WithLp 2 (G₁ × G₂) →ₗ[ℝ] G) (hpe : ∀ u, proj (emb u) = u)
    (hSm : ∀ w ∈ S, ∃ u, emb u = (w : WithLp 2 (G₁ × G₂)))
    (hq : ∀ u, ⟪emb u, prodOp A₁ A₂ (emb u)⟫_ℝ = ⟪u, AG u⟫_ℝ) :
    (Q.negInertiaIndex S : ℕ∞) ≤ AG.negInertia := by
  obtain ⟨N, hNS, _, hN_neg, hN_dim⟩ :=
    Nat.sSup_mem (Q.negDefDims_nonempty S) (Q.negDefDims_bddAbove_of_finite S)
  rw [← LinearMap.BilinForm.negInertiaIndex_def] at hN_dim
  let φ : N →ₗ[ℝ] G := proj.comp (W.subtype.comp N.subtype)
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun x hx ↦ by
    obtain ⟨u, hu⟩ := hSm x.1 (hNS x.2); have hu0 : u = 0 := by rw [← hpe u, hu]; exact hx
    exact Subtype.ext (Subtype.ext (by rw [← hu, hu0, map_zero]; rfl))
  rw [← hN_dim, ← LinearMap.finrank_range_of_inj hinj]
  refine le_negInertia_of_isNegDefOn (Module.Finite.range φ) fun y ⟨x, hx⟩ hyne ↦ ?_
  subst hx
  have hlt := hN_neg x.1 x.2 fun h ↦ hyne ((congrArg φ (Subtype.ext h)).trans (map_zero φ))
  obtain ⟨u, hu⟩ := hSm x.1 (hNS x.2); rw [hQ_diag, ← hu, hq] at hlt
  have hφx : φ x = u := by change proj (x.1 : WithLp 2 (G₁ × G₂)) = u; rw [← hu, hpe]
  rwa [innerBilinForm_apply, hφx]

private lemma exists_negDef_finrank_eq {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] (AG : G →L[ℝ] G) (ht : AG.negInertia ≠ ⊤) :
    ∃ (V : Submodule ℝ G) (_ : FiniteDimensional ℝ V)
      (_ : AG.innerBilinForm.IsNegDefOn V), Module.finrank ℝ V = AG.negInertia.toNat := by
  classical
  by_cases hz : AG.negInertia.toNat = 0
  · exact ⟨⊥, inferInstance, fun _ hx h ↦ absurd hx h, by simp [hz]⟩
  · by_contra hall
    have hle : ∀ (V : Submodule ℝ G) (_ : FiniteDimensional ℝ V)
        (_ : AG.innerBilinForm.IsNegDefOn V), Module.finrank ℝ V ≤ AG.negInertia.toNat - 1 := by
      intro V hf hn
      have h1 : (Module.finrank ℝ V : ℕ∞) ≤ AG.negInertia := le_negInertia_of_isNegDefOn hf hn
      rw [← ENat.natCast_toNat ht, Nat.cast_le] at h1
      have hne : Module.finrank ℝ V ≠ AG.negInertia.toNat := fun heq ↦ hall ⟨V, hf, hn, heq⟩
      omega
    have hle2 : AG.negInertia ≤ ((AG.negInertia.toNat - 1 : ℕ) : ℕ∞) :=
      negInertia_le_iff.mpr fun V hf hn ↦ Nat.cast_le.mpr (hle V hf hn)
    have hle3 : AG.negInertia.toNat ≤ AG.negInertia.toNat - 1 := by
      have h' := hle2
      conv_lhs at h' => rw [← ENat.natCast_toNat ht]
      exact Nat.cast_le.mp h'
    omega

/-- Additivity of `negInertia` under orthogonal direct sums `A₁ ⊕ A₂`. -/
theorem negInertia_prodOp (A₁ : H₁ →L[ℝ] H₁) (A₂ : H₂ →L[ℝ] H₂) :
    (prodOp A₁ A₂).negInertia = A₁.negInertia + A₂.negInertia := by
  classical
  let eLp := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
  let e₁ : H₁ →ₗ[ℝ] WithLp 2 (H₁ × H₂) := eLp.symm.toLinearMap.comp (LinearMap.inl ℝ H₁ H₂)
  let e₂ : H₂ →ₗ[ℝ] WithLp 2 (H₁ × H₂) := eLp.symm.toLinearMap.comp (LinearMap.inr ℝ H₁ H₂)
  refine le_antisymm ?_ ?_
  · rw [negInertia_le_iff]; intro V hfinV hNegV
    let W₁ := V.map (WithLp.fstL 2 ℝ H₁ H₂).toLinearMap
    let W₂ := V.map (WithLp.sndL 2 ℝ H₁ H₂).toLinearMap
    have : FiniteDimensional ℝ W₁ := Module.Finite.map V _
    have : FiniteDimensional ℝ W₂ := Module.Finite.map V _
    let W : Submodule ℝ (WithLp 2 (H₁ × H₂)) := W₁.map e₁ ⊔ W₂.map e₂
    have : FiniteDimensional ℝ W := Submodule.finite_sup (W₁.map e₁) (W₂.map e₂)
    have hVW : V ≤ W := fun x hx ↦ by
      rw [show x = e₁ x.fst + e₂ x.snd from eLp.injective (by ext <;> simp [eLp, e₁, e₂])]
      exact Submodule.add_mem_sup ⟨x.fst, ⟨x, hx, rfl⟩, rfl⟩ ⟨x.snd, ⟨x, hx, rfl⟩, rfl⟩
    let A : Submodule ℝ W := (W₁.map e₁).comap W.subtype
    let B : Submodule ℝ W := (W₂.map e₂).comap W.subtype
    have hComp : IsCompl A B := by
      refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun w hw ↦ ?_),
        codisjoint_iff.mpr (eq_top_iff.mpr fun w _ ↦ ?_)⟩
      · obtain ⟨u₁, _, hu⟩ := hw.1
        obtain ⟨u₂, _, hv⟩ := hw.2
        have hu' : e₁ u₁ = (w : WithLp 2 (H₁ × H₂)) := hu
        have hv' : e₂ u₂ = (w : WithLp 2 (H₁ × H₂)) := hv
        have hu1_0 : u₁ = 0 := congrArg WithLp.fst (hu'.trans hv'.symm)
        exact Subtype.ext (by rw [← hu', hu1_0, map_zero]; rfl)
      · obtain ⟨z₁, hz₁, z₂, hz₂, hsum⟩ := Submodule.mem_sup.mp w.2
        have hw_eq : w = ⟨z₁, Submodule.mem_sup_left hz₁⟩ + ⟨z₂, Submodule.mem_sup_right hz₂⟩ :=
          Subtype.ext hsum.symm
        rw [hw_eq]
        exact Submodule.add_mem_sup hz₁ hz₂
    let Q : LinearMap.BilinForm ℝ W := (1 / 2 : ℝ) • ((prodOp A₁ A₂).innerBilinForm.restrict W +
        ((prodOp A₁ A₂).innerBilinForm.restrict W).flip)
    have hQ_diag (w : W) : Q w w = ⟪(w : WithLp 2 (H₁ × H₂)), prodOp A₁ A₂ w⟫_ℝ := by
      simp only [Q, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.BilinForm.flip_apply,
        LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, innerBilinForm_apply,
        smul_eq_mul]; ring
    have hQ_symm : Q.IsSymm := ⟨fun x y ↦ by
      simp only [Q, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.BilinForm.flip_apply,
        smul_eq_mul]; ring⟩
    have hOrtho : Q.IsSubmoduleOrtho A B := by
      have hp (a b : W) (ha : a ∈ A) (hb : b ∈ B) :
          ⟪(a : WithLp 2 (H₁ × H₂)), prodOp A₁ A₂ b⟫_ℝ = 0 ∧
          ⟪(b : WithLp 2 (H₁ × H₂)), prodOp A₁ A₂ a⟫_ℝ = 0 := by
        obtain ⟨u₁, _, hu⟩ := ha; obtain ⟨u₂, _, hv⟩ := hb
        have ha1 : (a : WithLp 2 (H₁ × H₂)) = e₁ u₁ := hu.symm
        have hb1 : (b : WithLp 2 (H₁ × H₂)) = e₂ u₂ := hv.symm
        rw [ha1, hb1, inner_prodOp, inner_prodOp]; simp [e₁, e₂, eLp]
      refine ⟨fun a ha b hb ↦ ?_, fun b hb a ha ↦ ?_⟩
      all_goals obtain ⟨h1, h2⟩ := hp a b ha hb; simp only [Q, LinearMap.smul_apply,
        LinearMap.add_apply, LinearMap.BilinForm.flip_apply, LinearMap.BilinForm.restrict_apply,
        LinearMap.domRestrict_apply, innerBilinForm_apply, smul_eq_mul, h1, h2]; ring
    have hV_le_Q : Module.finrank ℝ V ≤ Q.negInertiaIndex ⊤ := by
      have hV_eq : (V.comap W.subtype).map W.subtype = V :=
        Submodule.map_comap_eq_of_le (W.range_subtype.symm ▸ hVW)
      rw [← hV_eq, Submodule.finrank_map_subtype_eq W (V.comap W.subtype)]
      exact Q.finrank_le_negInertiaIndex (Q.negDefDims_bddAbove_of_finite ⊤) le_top
        fun w hw hwne ↦ by
        rw [hQ_diag]; simpa [innerBilinForm_apply] using hNegV w.1 hw fun h ↦ hwne (Subtype.ext h)
    calc (Module.finrank ℝ V : ℕ∞) ≤ (Q.negInertiaIndex ⊤ : ℕ∞) := Nat.cast_le.mpr hV_le_Q
      _ = (Q.negInertiaIndex A : ℕ∞) + (Q.negInertiaIndex B : ℕ∞) := by
          rw [LinearMap.BilinForm.negInertiaIndex_top_eq_add_of_isCompl_of_ortho
            hQ_symm hComp hOrtho, Nat.cast_add]
      _ ≤ A₁.negInertia + A₂.negInertia := add_le_add
          (negInertiaIndex_le_of_proj_emb A₁ A₂ A₁ W Q hQ_diag A e₁
            (WithLp.fstL 2 ℝ H₁ H₂).toLinearMap (fun _ ↦ rfl) (fun w ⟨u, _, h⟩ ↦ ⟨u, h⟩) fun u ↦ by
              rw [inner_prodOp]; change ⟪u, A₁ u⟫_ℝ + ⟪(0 : H₂), A₂ 0⟫_ℝ = ⟪u, A₁ u⟫_ℝ; simp)
          (negInertiaIndex_le_of_proj_emb A₁ A₂ A₂ W Q hQ_diag B e₂
            (WithLp.sndL 2 ℝ H₁ H₂).toLinearMap (fun _ ↦ rfl) (fun w ⟨u, _, h⟩ ↦ ⟨u, h⟩) fun u ↦ by
              rw [inner_prodOp]; change ⟪(0 : H₁), A₁ 0⟫_ℝ + ⟪u, A₂ u⟫_ℝ = ⟪u, A₂ u⟫_ℝ; simp)
  · have hpair (V₁ : Submodule ℝ H₁) (hfin₁ : FiniteDimensional ℝ V₁)
        (hneg₁ : A₁.innerBilinForm.IsNegDefOn V₁) (V₂ : Submodule ℝ H₂)
        (hfin₂ : FiniteDimensional ℝ V₂) (hneg₂ : A₂.innerBilinForm.IsNegDefOn V₂) :
        ((Module.finrank ℝ V₁ + Module.finrank ℝ V₂ : ℕ) : ℕ∞) ≤ (prodOp A₁ A₂).negInertia := by
      have hdisj : Disjoint (V₁.map e₁) (V₂.map e₂) := Submodule.disjoint_def.mpr fun _ h1 h2 ↦ by
        obtain ⟨v₁, _, rfl⟩ := h1; obtain ⟨v₂, _, hv_eq⟩ := h2
        rw [show v₁ = 0 from congrArg WithLp.fst hv_eq.symm, map_zero]
      have hdimW : Module.finrank ℝ ↥(V₁.map e₁ ⊔ V₂.map e₂) =
          Module.finrank ℝ V₁ + Module.finrank ℝ V₂ := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq (V₁.map e₁) (V₂.map e₂)
        rw [hdisj.eq_bot, finrank_bot, add_zero,
          ← (Submodule.equivMapOfInjective e₁ (fun _ _ h ↦ congrArg WithLp.fst h) V₁).finrank_eq,
          ← (Submodule.equivMapOfInjective e₂ (fun _ _ h ↦ congrArg WithLp.snd h) V₂).finrank_eq]
          at hsup
        exact hsup
      rw [← hdimW]
      refine le_negInertia_of_isNegDefOn (Submodule.finite_sup (V₁.map e₁) (V₂.map e₂))
        fun x hx hwne ↦ by
          obtain ⟨_, ⟨v₁, hv₁, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
          rw [innerBilinForm_apply, inner_prodOp]
          change ⟪v₁ + 0, A₁ (v₁ + 0)⟫_ℝ + ⟪0 + v₂, A₂ (0 + v₂)⟫_ℝ < 0
          simp only [add_zero, zero_add]
          have h1 : ⟪v₁, A₁ v₁⟫_ℝ ≤ 0 := if h : v₁ = 0 then by simp [h] else by
            simpa [innerBilinForm_apply] using (hneg₁ v₁ hv₁ h).le
          have h2 : ⟪v₂, A₂ v₂⟫_ℝ ≤ 0 := if h : v₂ = 0 then by simp [h] else by
            simpa [innerBilinForm_apply] using (hneg₂ v₂ hv₂ h).le
          by_cases hv₁0 : v₁ = 0
          · have hlt := hneg₂ v₂ hv₂ fun h ↦ hwne (by simp [hv₁0, h])
            rw [innerBilinForm_apply] at hlt; linarith
          · have hlt := hneg₁ v₁ hv₁ hv₁0; rw [innerBilinForm_apply] at hlt; linarith
    by_cases htop1 : A₁.negInertia = ⊤
    · rw [htop1, top_add, top_le_iff, ENat.eq_top_iff_forall_gt]; intro n
      obtain ⟨V₁, hfin₁, hneg₁, hlt₁⟩ : ∃ (V₁ : Submodule ℝ H₁) (_ : FiniteDimensional ℝ V₁)
          (_ : A₁.innerBilinForm.IsNegDefOn V₁), (n : ℕ∞) < Module.finrank ℝ V₁ := by
        by_contra hall; push Not at hall
        have hle : A₁.negInertia ≤ n := negInertia_le_iff.mpr fun V hf hn ↦ hall V hf hn
        rw [htop1, top_le_iff] at hle; exact ENat.natCast_ne_top _ hle
      exact lt_of_lt_of_le hlt₁ (by
        have hp := hpair V₁ hfin₁ hneg₁ ⊥ inferInstance (fun _ hx h ↦ absurd hx h)
        simpa using hp)
    · by_cases htop2 : A₂.negInertia = ⊤
      · rw [htop2, add_top, top_le_iff, ENat.eq_top_iff_forall_gt]; intro n
        obtain ⟨V₂, hfin₂, hneg₂, hlt₂⟩ : ∃ (V₂ : Submodule ℝ H₂) (_ : FiniteDimensional ℝ V₂)
            (_ : A₂.innerBilinForm.IsNegDefOn V₂), (n : ℕ∞) < Module.finrank ℝ V₂ := by
          by_contra hall; push Not at hall
          have hle : A₂.negInertia ≤ n := negInertia_le_iff.mpr fun V hf hn ↦ hall V hf hn
          rw [htop2, top_le_iff] at hle; exact ENat.natCast_ne_top _ hle
        exact lt_of_lt_of_le hlt₂ (by
          have hp := hpair ⊥ inferInstance (fun _ hx h ↦ absurd hx h) V₂ hfin₂ hneg₂
          simpa using hp)
      · rw [← ENat.natCast_toNat htop1, ← ENat.natCast_toNat htop2, ← Nat.cast_add]
        obtain ⟨V₁, hf₁, hn₁, hd₁⟩ := exists_negDef_finrank_eq A₁ htop1
        obtain ⟨V₂, hf₂, hn₂, hd₂⟩ := exists_negDef_finrank_eq A₂ htop2
        rw [← hd₁, ← hd₂]; exact hpair V₁ hf₁ hn₁ V₂ hf₂ hn₂

end ProdOp

section SchurDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A finite-dimensional subspace `K ≤ H` is an *admissible Schur subspace* for `T : H →L[ℝ] H` if
the compression of `T` to `Kᗮ` is invertible. -/
def IsAdmissibleSchurSubspace (T : H →L[ℝ] H) (K : Submodule ℝ H) : Prop :=
  FiniteDimensional ℝ K ∧ (Kᗮ.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL).IsInvertible

/-- Definitional unfolding of `ContinuousLinearMap.IsAdmissibleSchurSubspace`. -/
theorem isAdmissibleSchurSubspace_def (T : H →L[ℝ] H) (K : Submodule ℝ H) :
    IsAdmissibleSchurSubspace T K ↔
      FiniteDimensional ℝ K ∧ (Kᗮ.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL).IsInvertible :=
  Iff.rfl

/-- For any self-adjoint Fredholm operator `T`, its kernel `T.ker` is an admissible Schur
subspace. -/
theorem isAdmissibleSchurSubspace_ker {T : H →L[ℝ] H}
    (hSA : IsSelfAdjoint T) (hF : T.IsFredholm) : IsAdmissibleSchurSubspace T T.ker := by
  let K : Submodule ℝ H := T.ker; have : FiniteDimensional ℝ K := hF.finite_ker
  refine ⟨inferInstance, ?_⟩
  let Q : H →L[ℝ] H →L[ℝ] ℝ := T.bilinOfOp
  have : FiniteDimensional ℝ (H ⧸ Kᗮ) :=
    Module.Finite.equiv (Submodule.quotientEquivOfIsCompl Kᗮ K K.isCompl_orthogonal.symm).symm
  have hdisj : Disjoint Kᗮ (Q.toBilinForm.orthogonal Kᗮ) :=
    Submodule.disjoint_def.mpr fun x hx1 hx2 ↦
      Submodule.disjoint_def.mp K.isCompl_orthogonal.disjoint x (LinearMap.mem_ker.mpr (by
        apply ext_inner_right ℝ; intro y; rw [inner_zero_left]
        obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.mp
          (K.isCompl_orthogonal.sup_eq_top ▸ Submodule.mem_top (x := y))
        rw [inner_add_right, ← hSA.adjoint_eq]
        change ⟪(ContinuousLinearMap.adjoint T) x, k⟫_ℝ +
          ⟪(ContinuousLinearMap.adjoint T) x, w⟫_ℝ = 0
        rw [adjoint_inner_left, adjoint_inner_left, show T k = 0 from hk,
          inner_zero_right, zero_add, real_inner_comm]; exact hx2 w hw)) hx1
  have hInvRes :=
    ((isFredholm_rieszOp_iff Q).mp (by simpa [Q] using hF)).isInvertible_restrictBilin_of_disjoint
      (W := Kᗮ) (Or.inl ((isSelfAdjoint_rieszOp_iff Q).mp (by simpa [Q] using hSA)))
      K.isClosed_orthogonal hdisj
  have hRiesz :
      (Q.restrictBilin Kᗮ).rieszOp = Kᗮ.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL :=
    ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ by
      rw [inner_rieszOp_left, restrictBilin_apply]
      simp only [Q, bilinOfOp_apply, comp_apply, Submodule.coe_inner,
        Submodule.coe_orthogonalProjectionOnto_apply, Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr v.2, Submodule.coe_subtypeL, Submodule.coe_subtype]
  rwa [← isInvertible_rieszOp_iff, hRiesz] at hInvRes

/-- Admissibility of a fixed finite-dimensional subspace `K` is an open condition in operator
norm. -/
theorem isOpen_setOf_isAdmissibleSchurSubspace {K : Submodule ℝ H}
    (hfin : FiniteDimensional ℝ K) : IsOpen {T : H →L[ℝ] H | IsAdmissibleSchurSubspace T K} := by
  rw [show {T : H →L[ℝ] H | IsAdmissibleSchurSubspace T K} =
      (fun T : H →L[ℝ] H ↦ Kᗮ.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL) ⁻¹'
        {D : Kᗮ →L[ℝ] Kᗮ | D.IsInvertible} by ext T; simp [IsAdmissibleSchurSubspace, hfin]]
  exact isOpen_setOfPred_isInvertible.preimage
    (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))

/-- The Schur complement `A - C D⁻¹ B : K →L[ℝ] K` of `T : H →L[ℝ] H` with respect to `K ≤ H`
when `K` admits an orthogonal projection and `D = P_{Kᗮ} T|_{Kᗮ}` is invertible (and `0`
otherwise). -/
def schurComplementOp (T : H →L[ℝ] H) (K : Submodule ℝ H) : K →L[ℝ] K := by
  classical
  let D := Kᗮ.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL
  exact if h : K.HasOrthogonalProjection ∧ D.IsInvertible then
    let _ := h.1
    (K.orthogonalProjectionOnto ∘L T ∘L K.subtypeL) -
      (K.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL) ∘L D.inverse ∘L
        (Kᗮ.orthogonalProjectionOnto ∘L T ∘L K.subtypeL)
  else 0

/-- Evaluates `schurComplementOp T K` explicitly when `K.HasOrthogonalProjection` and `D` is
invertible. -/
theorem schurComplementOp_eq (T : H →L[ℝ] H) (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (hD : (Kᗮ.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL).IsInvertible) :
    schurComplementOp T K = (K.orthogonalProjectionOnto ∘L T ∘L K.subtypeL) -
        (K.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL) ∘L
          (Kᗮ.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL).inverse ∘L
          (Kᗮ.orthogonalProjectionOnto ∘L T ∘L K.subtypeL) := by
  classical
  rw [schurComplementOp]; split_ifs with h
  · rfl
  · exact absurd ⟨‹K.HasOrthogonalProjection›, hD⟩ h

lemma inner_orthProj_eq {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (W : Submodule ℝ G) [W.HasOrthogonalProjection] (w : W) (y : G) :
    ⟪w, W.orthogonalProjectionOnto y⟫_ℝ = ⟪(w : G), y⟫_ℝ := by
  rw [Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply, real_inner_comm,
    Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr w.2,
    real_inner_comm]

lemma orthProj_inner_subtype {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (W : Submodule ℝ G) [W.HasOrthogonalProjection] (z : G) (w : W) :
    ⟪W.orthogonalProjectionOnto z, w⟫_ℝ = ⟪z, w.1⟫_ℝ := by
  rw [real_inner_comm, inner_orthProj_eq, real_inner_comm]

private lemma orthProj_coe_of_mem {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (W : Submodule ℝ G) [W.HasOrthogonalProjection] {x : G} (hx : x ∈ W) :
    (W.orthogonalProjectionOnto x : G) = x := by
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.mpr hx]

private lemma orthProj_coe_of_mem_orth {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (W : Submodule ℝ G) [W.HasOrthogonalProjection] {x : G} (hx : x ∈ Wᗮ) :
    (W.orthogonalProjectionOnto x : G) = 0 := by
  rw [Submodule.coe_orthogonalProjectionOnto_apply,
    (Submodule.starProjection_apply_eq_zero_iff W).mpr hx]

private lemma adjoint_proj_comp_subtype (T : H →L[ℝ] H) (U V : Submodule ℝ H)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] [CompleteSpace U] [CompleteSpace V] :
    (U.orthogonalProjectionOnto ∘L T ∘L V.subtypeL).adjoint =
      V.orthogonalProjectionOnto ∘L T.adjoint ∘L U.subtypeL := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [adjoint_inner_left, comp_apply, comp_apply, comp_apply, comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, Submodule.coe_subtypeL, Submodule.coe_subtype, inner_orthProj_eq,
    orthProj_inner_subtype, ← adjoint_inner_left]

lemma isSelfAdjoint_compress {T : H →L[ℝ] H} (hSA : IsSelfAdjoint T) (W : Submodule ℝ H)
    [W.HasOrthogonalProjection] [CompleteSpace W] :
    IsSelfAdjoint (W.orthogonalProjectionOnto ∘L T ∘L W.subtypeL) := by
  rw [isSelfAdjoint_iff', adjoint_proj_comp_subtype, hSA.adjoint_eq]

lemma fin_sum_sub {G : Type*} [AddCommGroup G] (N : ℕ) (f : Fin (N + 1) → G) :
    ∑ i : Fin N, (f i.castSucc - f i.succ) = f 0 - f (Fin.last N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc (n := N),
      show ∑ i : Fin N, (f i.castSucc.castSucc - f i.castSucc.succ) =
        ∑ i : Fin N, ((fun j : Fin (N + 1) ↦ f j.castSucc) i.castSucc -
          (fun j : Fin (N + 1) ↦ f j.castSucc) i.succ) from
        Finset.sum_congr rfl fun i _ ↦ by
          rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl],
      ih (fun j : Fin (N + 1) ↦ f j.castSucc), Fin.castSucc_zero,
      show (Fin.last N).succ = Fin.last (N + 1) from Fin.ext (by simp [Fin.val_last]),
      sub_add_sub_cancel]

omit [CompleteSpace H] in
lemma orthProj_add_orth_coe (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    [Kᗮ.HasOrthogonalProjection] (y : H) :
    (K.orthogonalProjectionOnto y : H) + (Kᗮ.orthogonalProjectionOnto y : H) = y := by
  change K.starProjection y + Kᗮ.starProjection y = y
  rw [Submodule.starProjection_orthogonal' K]; simp

private lemma adjoint_inverse_of_isSelfAdjoint {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] {D : G →L[ℝ] G}
    (hSA : IsSelfAdjoint D) (hD : D.IsInvertible) : IsSelfAdjoint D.inverse := by
  obtain ⟨e, rfl⟩ := hD; rw [ContinuousLinearMap.inverse_equiv, isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  calc ⟪e.symm.toContinuousLinearMap.adjoint x, y⟫_ℝ
      = ⟪x, e.symm y⟫_ℝ := adjoint_inner_left e.symm.toContinuousLinearMap y x
    _ = ⟪e (e.symm x), e.symm y⟫_ℝ := by rw [e.apply_symm_apply]
    _ = ⟪e.symm x, (e : G →L[ℝ] G).adjoint (e.symm y)⟫_ℝ :=
        (adjoint_inner_right (e : G →L[ℝ] G) (e.symm x) (e.symm y)).symm
    _ = ⟪e.symm x, y⟫_ℝ := by
        rw [hSA.adjoint_eq, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]

/-- Self-adjointness of `schurComplementOp T K` whenever `T` is self-adjoint and `K` is
admissible. -/
theorem isSelfAdjoint_schurComplementOp {T : H →L[ℝ] H} {K : Submodule ℝ H} [CompleteSpace K]
    (hSA : IsSelfAdjoint T) (hAdm : IsAdmissibleSchurSubspace T K) :
    IsSelfAdjoint (schurComplementOp T K) := by
  have : FiniteDimensional ℝ K := hAdm.1
  rw [schurComplementOp_eq T K hAdm.2, isSelfAdjoint_iff', map_sub, adjoint_proj_comp_subtype,
    hSA.adjoint_eq, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_proj_comp_subtype, adjoint_proj_comp_subtype, hSA.adjoint_eq,
    (adjoint_inverse_of_isSelfAdjoint (isSelfAdjoint_compress hSA Kᗮ) hAdm.2).adjoint_eq,
    comp_assoc]

/-- Continuity of `T ↦ schurComplementOp T K` at any operator `T₀` for which `K` is
admissible. -/
theorem continuousAt_schurComplementOp {T₀ : H →L[ℝ] H} {K : Submodule ℝ H}
    (hAdm : IsAdmissibleSchurSubspace T₀ K) : ContinuousAt (fun T ↦ schurComplementOp T K) T₀ := by
  have : FiniteDimensional ℝ K := hAdm.1
  have hclm {U V : Submodule ℝ H} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] :
      Continuous (fun T : H →L[ℝ] H ↦ U.orthogonalProjectionOnto ∘L T ∘L V.subtypeL) :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have hinv :
      ContinuousAt ContinuousLinearMap.inverse
        (Kᗮ.orthogonalProjectionOnto ∘L T₀ ∘L Kᗮ.subtypeL) := by
    have : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
    by_cases hG : Subsingleton Kᗮ
    · exact (continuous_const (y := (0 : Kᗮ →L[ℝ] Kᗮ)).congr
        fun _ ↦ Subsingleton.elim 0 _).continuousAt
    · have : Nontrivial Kᗮ := not_subsingleton_iff_nontrivial.mp hG
      obtain ⟨e, he⟩ := hAdm.2
      have hInvAt : ContinuousAt ContinuousLinearMap.inverse (e : Kᗮ →L[ℝ] Kᗮ) := by
        rw [← ContinuousLinearMap.ringInverse_eq_inverse]
        exact NormedRing.inverse_continuousAt ((ContinuousLinearEquiv.unitsEquiv ℝ Kᗮ).symm e)
      exact he ▸ hInvAt
  have hinv_comp :
      ContinuousAt (fun T : H →L[ℝ] H ↦ (Kᗮ.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL).inverse)
        T₀ :=
    ContinuousAt.comp (g := ContinuousLinearMap.inverse)
      (f := fun T : H →L[ℝ] H ↦ Kᗮ.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL)
      hinv (hclm (U := Kᗮ) (V := Kᗮ)).continuousAt
  refine ((hclm (U := K) (V := K)).continuousAt.sub
    ((hclm (U := K) (V := Kᗮ)).continuousAt.clm_comp
      (hinv_comp.clm_comp (hclm (U := Kᗮ) (V := K)).continuousAt))).congr ?_
  filter_upwards [(isOpen_setOf_isAdmissibleSchurSubspace hAdm.1).mem_nhds hAdm] with T hT
  exact (schurComplementOp_eq T K hT.2).symm

/-- **Block Schur congruence and inertia additivity.** For a self-adjoint operator `T` and an
admissible Schur subspace `K`, `T.negInertia = (schurComplementOp T K).negInertia + D.negInertia`
where `D = P_{Kᗮ} T|_{Kᗮ}`. -/
theorem negInertia_eq_add_schurComplementOp {T : H →L[ℝ] H} {K : Submodule ℝ H}
    (hSA : IsSelfAdjoint T) (hAdm : IsAdmissibleSchurSubspace T K) :
    T.negInertia = (schurComplementOp T K).negInertia +
      (Kᗮ.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL).negInertia := by
  have : FiniteDimensional ℝ K := hAdm.1; have : CompleteSpace K :=
    FiniteDimensional.completeSpace ℝ K
  let D := Kᗮ.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL
  let B := Kᗮ.orthogonalProjectionOnto ∘L T ∘L K.subtypeL
  let C := K.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL
  obtain ⟨eD, heD⟩ := hAdm.2; have hDinv := inverse_of_equiv_eq heD; let X := D.inverse ∘L B
  let M : WithLp 2 (K × Kᗮ) ≃L[ℝ] H := ContinuousLinearEquiv.equivOfInverse
    (K.subtypeL ∘L WithLp.fstL 2 ℝ K Kᗮ +
      Kᗮ.subtypeL ∘L (WithLp.sndL 2 ℝ K Kᗮ - X ∘L WithLp.fstL 2 ℝ K Kᗮ))
    ((WithLp.prodContinuousLinearEquiv 2 ℝ K Kᗮ).symm.toContinuousLinearMap ∘L
      K.orthogonalProjectionOnto.prod
        (Kᗮ.orthogonalProjectionOnto + X ∘L K.orthogonalProjectionOnto))
    (fun z ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ K Kᗮ).injective (by
      have hK : K.orthogonalProjectionOnto
          ((z.ofLp.1 : H) + ((z.ofLp.2 : H) - (X z.ofLp.1 : H))) = z.ofLp.1 := Subtype.ext (by
        rw [map_add, map_sub, Submodule.coe_add, Submodule.coe_sub,
          orthProj_coe_of_mem K z.ofLp.1.2, orthProj_coe_of_mem_orth K z.ofLp.2.2,
          orthProj_coe_of_mem_orth K (X z.ofLp.1).2]; abel)
      refine Prod.ext hK (Subtype.ext ?_)
      change (Kᗮ.orthogonalProjectionOnto
          ((z.ofLp.1 : H) + ((z.ofLp.2 : H) - (X z.ofLp.1 : H))) : H) +
        (X (K.orthogonalProjectionOnto
          ((z.ofLp.1 : H) + ((z.ofLp.2 : H) - (X z.ofLp.1 : H)))) : H) = z.ofLp.2
      rw [hK, map_add, map_sub, Submodule.coe_add, Submodule.coe_sub,
        orthProj_coe_of_mem_orth Kᗮ (K.le_orthogonal_orthogonal z.ofLp.1.2),
        orthProj_coe_of_mem Kᗮ z.ofLp.2.2, orthProj_coe_of_mem Kᗮ (X z.ofLp.1).2]; abel))
    (fun x ↦ by
      simp only [add_apply, comp_apply, sub_apply, prod_apply, WithLp.fstL_apply, WithLp.sndL_apply,
        Submodule.coe_subtypeL, Submodule.coe_subtype]
      change (K.orthogonalProjectionOnto x : H) +
        ((Kᗮ.orthogonalProjectionOnto x + X (K.orthogonalProjectionOnto x)) -
          X (K.orthogonalProjectionOnto x) : H) = x
      rw [add_sub_cancel_right]; exact orthProj_add_orth_coe K x)
  have hcongr : M.toContinuousLinearMap.adjoint ∘L T ∘L M.toContinuousLinearMap =
      prodOp (schurComplementOp T K) D := by
    ext z₁; apply ext_inner_left ℝ; intro z₂
    rw [comp_apply, comp_apply, adjoint_inner_right, inner_prodOp,
      schurComplementOp_eq T K ⟨eD, heD⟩]
    let w₁ : Kᗮ := z₁.snd - D.inverse (B z₁.fst); let w₂ : Kᗮ := z₂.snd - D.inverse (B z₂.fst)
    have hDinv_sa := adjoint_inverse_of_isSelfAdjoint (isSelfAdjoint_compress hSA Kᗮ) ⟨eD, heD⟩
    have hadjCB : C.adjoint = B := by rw [adjoint_proj_comp_subtype, hSA.adjoint_eq]
    have horth1 (a : K) (b : Kᗮ) : ⟪(a : H), (b : H)⟫_ℝ = 0 := b.2 a.1 a.2
    have horth2 (b : Kᗮ) (a : K) : ⟪(b : H), (a : H)⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (b.2 a.1 a.2)
    change ⟪(z₂.fst : H) + (w₂ : H), T ((z₁.fst : H) + (w₁ : H))⟫_ℝ = _
    rw [map_add, inner_add_left, inner_add_right, inner_add_right,
      ← orthProj_add_orth_coe K (T z₁.fst), ← orthProj_add_orth_coe K (T w₁),
      show Kᗮ.orthogonalProjectionOnto (T (w₁ : H)) = D z₁.snd - B z₁.fst by
        change D w₁ = _; dsimp only [w₁]; rw [map_sub, hDinv]; dsimp only [D]; rw [← heD]; simp,
      inner_add_right, inner_add_right, inner_add_right, inner_add_right, horth1, horth1,
      horth2, horth2,
      show (K.orthogonalProjectionOnto (T (w₁ : H)) : H) =
          (C z₁.snd : H) - ((C ∘L D.inverse ∘L B) z₁.fst : H) by
        change (C w₁ : H) = _; dsimp only [w₁]; rw [map_sub]; rfl]
    have h1 : ⟪(z₂.fst : H), (C z₁.snd : H)⟫_ℝ = ⟪(B z₂.fst : H), (z₁.snd : H)⟫_ℝ := by
      change ⟪z₂.fst, C z₁.snd⟫_ℝ = ⟪B z₂.fst, z₁.snd⟫_ℝ; rw [← adjoint_inner_left C, hadjCB]
    have h2 :
        ⟪(D.inverse (B z₂.fst) : H), (D z₁.snd : H)⟫_ℝ = ⟪(B z₂.fst : H), (z₁.snd : H)⟫_ℝ := by
      change ⟪D.inverse (B z₂.fst), D z₁.snd⟫_ℝ = ⟪B z₂.fst, z₁.snd⟫_ℝ
      rw [← adjoint_inner_right D.inverse, hDinv_sa.adjoint_eq, hDinv]
      dsimp only [D]; rw [← heD]; simp
    have h3 : ⟪(D.inverse (B z₂.fst) : H), (B z₁.fst : H)⟫_ℝ =
        ⟪(z₂.fst : H), ((C ∘L D.inverse ∘L B) z₁.fst : H)⟫_ℝ := by
      change ⟪D.inverse (B z₂.fst), B z₁.fst⟫_ℝ = ⟪z₂.fst, (C ∘L D.inverse ∘L B) z₁.fst⟫_ℝ
      rw [← hadjCB, ← adjoint_inner_right D.inverse, hDinv_sa.adjoint_eq, adjoint_inner_left C]; rfl
    dsimp only [w₂]
    simp only [sub_apply, AddSubgroupClass.coe_sub, inner_sub_right, inner_sub_left, add_zero,
      zero_add, Submodule.coe_inner]
    rw [show Kᗮ.orthogonalProjectionOnto (T (z₁.fst : H)) = B z₁.fst from rfl,
      show K.orthogonalProjectionOnto (T (z₁.fst : H)) =
        (K.orthogonalProjectionOnto ∘L T ∘L K.subtypeL) z₁.fst from rfl,
      show (K.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL) ∘L
        (Kᗮ.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL).inverse ∘L
        (Kᗮ.orthogonalProjectionOnto ∘L T ∘L K.subtypeL) = C ∘L D.inverse ∘L B from rfl,
      h1, h2, h3]; ring
  rw [← negInertia_adjoint_comp_eq T M, hcongr, negInertia_prodOp]

/-- Kernel isomorphism `(schurComplementOp T K).ker ≃ₗ[ℝ] T.ker` for any admissible Schur
subspace `K`. -/
def kerSchurComplementEquiv (T : H →L[ℝ] H) (K : Submodule ℝ H)
    (hAdm : IsAdmissibleSchurSubspace T K) : (schurComplementOp T K).ker ≃ₗ[ℝ] T.ker := by
  have : FiniteDimensional ℝ K := hAdm.1; let B := Kᗮ.orthogonalProjectionOnto ∘L T ∘L K.subtypeL
  let C := K.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL
  let D := Kᗮ.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL; let eD := Classical.choose hAdm.2
  have heD : eD.toContinuousLinearMap = D := Classical.choose_spec hAdm.2
  have hDinv := inverse_of_equiv_eq heD; have hkern_rel (x : T.ker) :
      (K.orthogonalProjectionOnto ∘L T ∘L K.subtypeL) (K.orthogonalProjectionOnto x.1) +
        C (Kᗮ.orthogonalProjectionOnto x.1) = 0 ∧
      Kᗮ.orthogonalProjectionOnto x.1 = -(D.inverse (B (K.orthogonalProjectionOnto x.1))) := by
    have hT0 :
        T (K.orthogonalProjectionOnto x.1 : H) + T (Kᗮ.orthogonalProjectionOnto x.1 : H) = 0 := by
      rw [← map_add, orthProj_add_orth_coe K x.1]; exact x.2
    have hKp0 : B (K.orthogonalProjectionOnto x.1) + D (Kᗮ.orthogonalProjectionOnto x.1) = 0 := by
      simpa only [B, D, comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype, map_add,
        map_zero] using congrArg Kᗮ.orthogonalProjectionOnto hT0
    refine ⟨by simpa only [C, comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      map_add, map_zero] using congrArg K.orthogonalProjectionOnto hT0, ?_⟩
    calc Kᗮ.orthogonalProjectionOnto x.1 = D.inverse (D (Kᗮ.orthogonalProjectionOnto x.1)) := by
          rw [hDinv, ← heD]; simp [eD.symm_apply_apply]
      _ = -(D.inverse (B (K.orthogonalProjectionOnto x.1))) := by
          rw [eq_neg_of_add_eq_zero_right hKp0, map_neg]
  exact
    { toFun := fun u ↦ ⟨(u.1 : H) - (D.inverse (B u.1) : H), by
        rw [LinearMap.mem_ker, coe_coe, map_sub, sub_eq_zero]
        set u₀ : K := u.1; have hu0 : (schurComplementOp T K) u₀ = 0 := u.2
        rw [schurComplementOp_eq T K ⟨eD, heD⟩, sub_apply, sub_eq_zero] at hu0
        have hDD' : Kᗮ.orthogonalProjectionOnto (T (D.inverse (B u₀) : H)) = B u₀ := by
          change D (D.inverse (B u₀)) = B u₀; rw [hDinv, ← heD]; simp [eD.apply_symm_apply]
        change T (u₀ : H) = T (D.inverse (B u₀) : H)
        rw [← orthProj_add_orth_coe K (T u₀.1), ← orthProj_add_orth_coe K (T (D.inverse (B u₀)).1),
          hDD']
        exact congrArg (fun k : K ↦ (k : H) + (B u₀ : H)) hu0⟩
      invFun := fun x ↦ ⟨K.orthogonalProjectionOnto x.1, by
        rw [LinearMap.mem_ker, coe_coe, schurComplementOp_eq T K ⟨eD, heD⟩, sub_apply, sub_eq_zero]
        obtain ⟨hK0, hw⟩ := hkern_rel x; rwa [hw, map_neg, add_neg_eq_zero] at hK0⟩
      left_inv := fun u ↦ Subtype.ext (Subtype.ext (by
        dsimp only; rw [map_sub, Submodule.coe_sub, orthProj_coe_of_mem K u.1.2,
          orthProj_coe_of_mem_orth K (D.inverse (B u.1)).2, sub_zero]))
      right_inv := fun x ↦ Subtype.ext (by
        dsimp only; obtain ⟨_, hw⟩ := hkern_rel x
        rw [sub_eq_add_neg, ← Submodule.coe_neg, ← hw, orthProj_add_orth_coe K x.1])
      map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add, sub_add_sub_comm])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul, smul_sub]) }

end SchurDef

section LocalConstancy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma negInertia_toNat_const_of_const_nullity {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [FiniteDimensional ℝ K] {s : Set ℝ} (hs : IsPreconnected s)
    {A : ℝ → K →L[ℝ] K} (hcont : ContinuousOn A s) (hSA : ∀ t ∈ s, IsSelfAdjoint (A t))
    (hker : ∀ t₁ ∈ s, ∀ t₂ ∈ s, Module.finrank ℝ (A t₁).ker = Module.finrank ℝ (A t₂).ker)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    (A t₁).negInertia.toNat = (A t₂).negInertia.toNat := by
  have hlsc (B : ℝ → K →L[ℝ] K) (hBcont : ContinuousOn B s) (t₀ : ℝ) (ht₀ : t₀ ∈ s) :
      ∀ᶠ t in 𝓝[s] t₀, (B t₀).negInertia.toNat ≤ (B t).negInertia.toNat := by
    rw [negInertia_toNat_eq_innerBilinForm_negInertiaIndex]
    obtain ⟨W, _, _, hWNeg, hWdim⟩ := Nat.sSup_mem
      ((B t₀).innerBilinForm.negDefDims_nonempty ⊤)
      ((B t₀).innerBilinForm.negDefDims_bddAbove_of_finite ⊤)
    rw [← LinearMap.BilinForm.negInertiaIndex_def] at hWdim
    by_cases hW : Nontrivial W
    · obtain ⟨w₀, hw₀_ne⟩ := exists_ne (0 : W)
      have hne_sph : (Metric.sphere (0 : W) 1).Nonempty := ⟨‖w₀‖⁻¹ • w₀, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]⟩
      let f : W → ℝ := fun w ↦ ⟪(w : K), B t₀ (w : K)⟫_ℝ
      obtain ⟨w_max, hw_sph, hw_max⟩ := (isCompact_sphere (0 : W) 1).exists_isMaxOn hne_sph
        (Continuous.continuousOn (Continuous.inner (𝕜 := ℝ) continuous_subtype_val
          ((B t₀).continuous.comp continuous_subtype_val)))
      have hw_ne : (w_max : K) ≠ 0 := fun h ↦ by
        have h1 : ‖w_max‖ = 1 := by simpa using hw_sph
        have hw0 : w_max = 0 := Subtype.ext h
        rw [hw0, norm_zero] at h1; exact zero_ne_one h1
      set ε := -f w_max
      have hε : 0 < ε :=
        neg_pos.mpr (by simpa [f, innerBilinForm_apply] using hWNeg w_max.1 w_max.2 hw_ne)
      filter_upwards [(hBcont t₀ ht₀).eventually (Metric.ball_mem_nhds (B t₀) hε)] with t ht
      have hnorm_lt : ‖B t - B t₀‖ < ε := by simpa [dist_eq_norm] using ht
      have hle := le_negInertia_of_isNegDefOn (H := K) inferInstance fun u hu hune ↦ by
        let u₁ : W := ‖u‖⁻¹ • ⟨u, hu⟩
        have hu₁_sph : u₁ ∈ Metric.sphere (0 : W) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hune)
        have hle_max : f u₁ ≤ -ε := by simpa [ε] using hw_max hu₁_sph
        have hscale : ⟪u, B t₀ u⟫_ℝ = ‖u‖ ^ 2 * f u₁ := by
          simp only [f, u₁, Submodule.coe_smul_of_tower, map_smul, inner_smul_left,
            inner_smul_right, RCLike.conj_to_real]
          change ⟪u, B t₀ u⟫_ℝ = ‖u‖ ^ 2 * (‖u‖⁻¹ * (‖u‖⁻¹ * ⟪u, B t₀ u⟫_ℝ))
          have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hune
          field_simp [hnu]
        have hdiff_bd : |⟪u, (B t - B t₀) u⟫_ℝ| ≤ ‖B t - B t₀‖ * ‖u‖ ^ 2 :=
          (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_left ((B t - B t₀).le_opNorm u) (norm_nonneg _)).trans_eq
              (by ring))
        have := le_of_abs_le hdiff_bd
        have := sq_pos_of_pos (norm_pos_iff.mpr hune)
        rw [innerBilinForm_apply, show B t u = B t₀ u + (B t - B t₀) u by simp,
          inner_add_right, hscale]; nlinarith
      rw [← ENat.natCast_toNat (finite_negInertia_of_finDim (B t)), Nat.cast_le] at hle; linarith
    · have : Subsingleton W := not_nontrivial_iff_subsingleton.mp hW
      have h0 : Module.finrank ℝ W = 0 := Module.finrank_zero_of_subsingleton
      filter_upwards with t; omega
  let _ : TopologicalSpace ℕ := ⊥; have : DiscreteTopology ℕ := ⟨rfl⟩
  refine hs.constant (f := fun t ↦ (A t).negInertia.toNat)
    (fun t₀ ht₀ ↦ tendsto_const_nhds.congr' (EventuallyEq.symm ?_)) ht₁ ht₂
  filter_upwards [hlsc A hcont t₀ ht₀, hlsc (fun t ↦ -A t) hcont.neg t₀ ht₀,
    self_mem_nhdsWithin] with t h1 h2 hts
  have hSyl (r : ℝ) (hr : r ∈ s) :
      (A r).negInertia.toNat + (-A r).negInertia.toNat + Module.finrank ℝ (A r).ker =
        Module.finrank ℝ K := by
    rw [negInertia_toNat_eq_innerBilinForm_negInertiaIndex,
      negInertia_toNat_eq_innerBilinForm_negInertiaIndex, innerBilinForm_neg]
    have hker_eq : LinearMap.ker (A r).innerBilinForm = (A r).ker := by
      ext x; simp only [LinearMap.mem_ker, LinearMap.ext_iff, innerBilinForm_apply,
        LinearMap.zero_apply, coe_coe]
      refine ⟨fun h ↦ ext_inner_right ℝ fun y ↦ ?_, fun h y ↦ ?_⟩
      · rw [show (A r) x = (A r).adjoint x by rw [(hSA r hr).adjoint_eq], adjoint_inner_left,
          h y, inner_zero_left]
      · rw [show (A r) y = (A r).adjoint y by rw [(hSA r hr).adjoint_eq], adjoint_inner_right,
          h, inner_zero_left]
    rw [← hker_eq]; exact LinearMap.BilinForm.negInertiaIndex_add_neg_add_finrank_ker
      (isSymm_innerBilinForm_of_isSelfAdjoint (hSA r hr))
  have hS0 := hSyl t₀ ht₀; have hSt := hSyl t hts; have hk := hker t₀ ht₀ t hts; omega

end LocalConstancy

section TwoStageSchur

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def orthComapEquiv {K U : Submodule ℝ H} [K.HasOrthogonalProjection] (hKU : K ≤ U) :
    Uᗮ ≃ₗᵢ[ℝ] (U.comap Kᗮ.subtype)ᗮ where
  toFun x := ⟨⟨x.1, Submodule.orthogonal_le hKU x.2⟩, fun z hz ↦ by
    change ⟪(z.1 : H), x.1⟫_ℝ = 0; exact x.2 (z.1 : H) hz⟩
  invFun y := ⟨y.1.1, fun u hu ↦ by
    have hz : Kᗮ.orthogonalProjectionOnto u ∈ U.comap Kᗮ.subtype := by
      change (Kᗮ.orthogonalProjectionOnto u : H) ∈ U
      have hsub : (Kᗮ.orthogonalProjectionOnto u : H) = u - (K.orthogonalProjectionOnto u : H) :=
        (sub_eq_of_eq_add ((orthProj_add_orth_coe K u).symm.trans (add_comm _ _))).symm
      rw [hsub]; exact U.sub_mem hu (hKU (K.orthogonalProjectionOnto u).2)
    rw [← orthProj_add_orth_coe K u, inner_add_left, y.1.2 _ (K.orthogonalProjectionOnto u).2,
      zero_add]; exact y.2 _ hz⟩
  left_inv _ := Subtype.ext rfl; right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_add' _ _ := Subtype.ext (Subtype.ext rfl); map_smul' _ _ := Subtype.ext (Subtype.ext rfl)
  norm_map' _ := rfl

private lemma orthComapEquiv_conj_compress (T : H →L[ℝ] H) {K U : Submodule ℝ H}
    [K.HasOrthogonalProjection] [U.HasOrthogonalProjection] (hKU : K ≤ U) :
    let ψ := (orthComapEquiv hKU).toContinuousLinearEquiv
    (ψ.symm : (U.comap Kᗮ.subtype)ᗮ →L[ℝ] Uᗮ) ∘L
      ((U.comap Kᗮ.subtype)ᗮ.orthogonalProjectionOnto ∘L
        (Kᗮ.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL) ∘L
        (U.comap Kᗮ.subtype)ᗮ.subtypeL) ∘L
      (ψ : Uᗮ →L[ℝ] (U.comap Kᗮ.subtype)ᗮ) =
    Uᗮ.orthogonalProjectionOnto ∘L T ∘L Uᗮ.subtypeL :=
  conj_isometry_eq_of_inner (orthComapEquiv hKU) _ _ fun x y ↦ by
    simp only [comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
    rw [orthProj_inner_subtype, orthProj_inner_subtype, orthProj_inner_subtype]; rfl

lemma schurComplementOp_inner_of_orth_eq_zero {T : H →L[ℝ] H} {K : Submodule ℝ H}
    (hAdm : IsAdmissibleSchurSubspace T K) (k₁ k₂ : K) {w : Kᗮ}
    (hw : Kᗮ.orthogonalProjectionOnto (T ((k₁ : H) + (w : H))) = 0) :
    ⟪schurComplementOp T K k₁, k₂⟫_ℝ = ⟪T ((k₁ : H) + (w : H)), (k₂ : H)⟫_ℝ := by
  have : FiniteDimensional ℝ K := hAdm.1; have : CompleteSpace K :=
    FiniteDimensional.completeSpace ℝ K
  let D := Kᗮ.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL; obtain ⟨eD, heD⟩ := hAdm.2
  have hw_eq : w = -(D.inverse ((Kᗮ.orthogonalProjectionOnto ∘L T ∘L K.subtypeL) k₁)) := by
    have hsum : D w + (Kᗮ.orthogonalProjectionOnto ∘L T ∘L K.subtypeL) k₁ = 0 := by
      change Kᗮ.orthogonalProjectionOnto (T w.1) + Kᗮ.orthogonalProjectionOnto (T k₁.1) = 0
      rw [← map_add, ← map_add, add_comm]; exact hw
    have h1 : D.inverse (D w) = w := by
      rw [inverse_of_equiv_eq heD]; dsimp only [D]; rw [← heD]; exact eD.symm_apply_apply w
    rw [← h1, eq_neg_of_add_eq_zero_right hsum, map_neg, neg_neg]
  rw [schurComplementOp_eq T K ⟨eD, heD⟩, sub_apply, inner_sub_left, map_add, inner_add_left]
  simp only [comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
  rw [real_inner_comm, orthProj_inner_subtype, real_inner_comm,
    real_inner_comm, inner_orthProj_eq, real_inner_comm]
  simp only [hw_eq, Submodule.coe_neg, map_neg, inner_neg_left]; ring_nf; rfl

private lemma two_stage_schurComplementOp {T : H →L[ℝ] H} {K U : Submodule ℝ H}
    (hSA : IsSelfAdjoint T) (hKU : K ≤ U)
    (hAdmK : IsAdmissibleSchurSubspace T K) (hAdmU : IsAdmissibleSchurSubspace T U) :
    IsAdmissibleSchurSubspace (Kᗮ.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL)
      (U.comap Kᗮ.subtype) ∧
    ((schurComplementOp T K).negInertia.toNat : ℤ) -
      ((schurComplementOp T U).negInertia.toNat : ℤ) =
    -((schurComplementOp (Kᗮ.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL)
      (U.comap Kᗮ.subtype)).negInertia.toNat : ℤ) := by
  have : FiniteDimensional ℝ K := hAdmK.1; have : CompleteSpace K :=
    FiniteDimensional.completeSpace ℝ K
  have : FiniteDimensional ℝ U := hAdmU.1; have : CompleteSpace U :=
    FiniteDimensional.completeSpace ℝ U
  let D_K := Kᗮ.orthogonalProjectionOnto ∘L T ∘L Kᗮ.subtypeL
  let D_U := Uᗮ.orthogonalProjectionOnto ∘L T ∘L Uᗮ.subtypeL
  let Z : Submodule ℝ Kᗮ := U.comap Kᗮ.subtype
  have hfinZ : FiniteDimensional ℝ Z := Module.Finite.of_injective
    ({ toFun := fun z ↦ ⟨(z.1 : H), z.2⟩,
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : Z →ₗ[ℝ] U)
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : U ↦ (u : H)) h))
  have : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
  let ψ := (orthComapEquiv hKU).toContinuousLinearEquiv
  let D_Z := Zᗮ.orthogonalProjectionOnto ∘L D_K ∘L Zᗮ.subtypeL
  obtain ⟨eK, heK⟩ := hAdmK.2; obtain ⟨eU, heU⟩ := hAdmU.2
  have hDZ_eq : (ψ.symm.trans (eU.trans ψ)).toContinuousLinearMap = D_Z := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    have h1 := DFunLike.congr_fun (orthComapEquiv_conj_compress T hKU) (ψ.symm z)
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe] at h1
    change ψ.symm (D_Z z) = D_U (ψ.symm z) at h1; dsimp only [D_U] at h1; rw [← heU] at h1
    exact (congrArg ψ h1).symm.trans (ψ.apply_symm_apply (D_Z z))
  have hAdmZ : IsAdmissibleSchurSubspace D_K Z := ⟨hfinZ, ⟨ψ.symm.trans (eU.trans ψ), hDZ_eq⟩⟩
  let S_U := schurComplementOp T U; let K_U : Submodule ℝ U := K.comap U.subtype
  have : FiniteDimensional ℝ K_U := Module.Finite.of_injective
    ({ toFun := fun k ↦ ⟨(k.1 : H), k.2⟩,
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : K_U →ₗ[ℝ] K)
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun k : K ↦ (k : H)) h))
  have : CompleteSpace K_U := FiniteDimensional.completeSpace ℝ K_U
  let φ : Z ≃ₗᵢ[ℝ] K_Uᗮ :=
    { toFun := fun z ↦ ⟨⟨(z.1 : H), z.2⟩, fun k hk ↦ by
        change ⟪(k.1 : H), (z.1 : H)⟫_ℝ = 0; exact z.1.2 (k.1 : H) hk⟩
      invFun := fun w ↦ ⟨⟨(w.1 : H), fun k hk ↦ w.2 ⟨k, hKU hk⟩ hk⟩, w.1.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl
      norm_map' := fun _ ↦ rfl }
  let φc := φ.toContinuousLinearEquiv
  let D_KU := K_Uᗮ.orthogonalProjectionOnto ∘L S_U ∘L K_Uᗮ.subtypeL
  let S_Z := schurComplementOp D_K Z
  have hDKU_conj : ContinuousLinearMap.adjoint (φc : Z →L[ℝ] K_Uᗮ) ∘L D_KU ∘L
      φc.toContinuousLinearMap = S_Z := by
    rw [linearIsometryCLE_adjoint φ]
    refine conj_isometry_eq_of_inner φ D_KU S_Z fun z₁ z₂ ↦ ?_
    let wZ : Zᗮ := -(D_Z.inverse ((Zᗮ.orthogonalProjectionOnto ∘L D_K ∘L Z.subtypeL) z₁))
    have hwZ : Zᗮ.orthogonalProjectionOnto (D_K ((z₁ : Kᗮ) + (wZ : Kᗮ))) = 0 := by
      have hsum : D_Z wZ + (Zᗮ.orthogonalProjectionOnto ∘L D_K ∘L Z.subtypeL) z₁ = 0 := by
        have hDZ_inv :
            D_Z (D_Z.inverse ((Zᗮ.orthogonalProjectionOnto ∘L D_K ∘L Z.subtypeL) z₁)) =
              (Zᗮ.orthogonalProjectionOnto ∘L D_K ∘L Z.subtypeL) z₁ := by
          rw [inverse_of_equiv_eq hDZ_eq, ← hDZ_eq]; simp
        dsimp only [wZ]; rw [map_neg, hDZ_inv, neg_add_cancel]
      change Zᗮ.orthogonalProjectionOnto (D_K wZ.1) + Zᗮ.orthogonalProjectionOnto (D_K z₁.1) = 0
        at hsum
      rw [map_add, map_add, add_comm]; exact hsum
    let vZ : Uᗮ := ψ.symm wZ
    have hwZ_val : (wZ.1 : H) = (vZ : H) :=
      congrArg (fun x : Kᗮ ↦ (x.1 : H)) (congrArg Subtype.val (ψ.apply_symm_apply wZ)).symm
    have hPU_z : Uᗮ.orthogonalProjectionOnto (T (((φ z₁ : U) : H) + (vZ : H))) = 0 := by
      apply ext_inner_right ℝ; intro u'; rw [orthProj_inner_subtype, inner_zero_left]
      have h0 : ⟪ψ u', Zᗮ.orthogonalProjectionOnto (D_K ((z₁ : Kᗮ) + (wZ : Kᗮ)))⟫_ℝ = 0 := by
        rw [hwZ, inner_zero_right]
      rw [inner_orthProj_eq] at h0
      change ⟪(⟨(u' : H), Submodule.orthogonal_le hKU u'.2⟩ : Kᗮ),
        Kᗮ.orthogonalProjectionOnto (T ((z₁.1 : H) + (wZ.1 : H)))⟫_ℝ = 0 at h0
      rw [inner_orthProj_eq] at h0
      change ⟪(u' : H), T ((z₁.1 : H) + (wZ.1 : H))⟫_ℝ = 0 at h0
      rw [hwZ_val, real_inner_comm] at h0; exact h0
    dsimp only [D_KU, S_Z, S_U]
    simp only [comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
    rw [orthProj_inner_subtype, schurComplementOp_inner_of_orth_eq_zero hAdmU _ _ hPU_z,
      schurComplementOp_inner_of_orth_eq_zero hAdmZ _ _ hwZ]
    change ⟪T ((z₁.1 : H) + (vZ : H)), (z₂.1 : H)⟫_ℝ =
      ⟪Kᗮ.orthogonalProjectionOnto (T ((z₁.1 : H) + (wZ.1 : H))), z₂.1⟫_ℝ
    rw [orthProj_inner_subtype, hwZ_val]
  have hSZ_inv : S_Z.IsInvertible := by
    have hinj : Function.Injective S_Z.toLinearMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz
      have h1 : eK (kerSchurComplementEquiv D_K Z hAdmZ ⟨z, hz⟩).1 = 0 := by
        rw [← ContinuousLinearEquiv.coe_coe, heK]
        exact (kerSchurComplementEquiv D_K Z hAdmZ ⟨z, hz⟩).2
      exact congrArg Subtype.val ((kerSchurComplementEquiv D_K Z hAdmZ).map_eq_zero_iff.mp
        (Subtype.ext (eK.map_eq_zero_iff.mp h1)))
    exact ⟨(LinearEquiv.ofInjectiveEndo S_Z.toLinearMap hinj).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ ↦ rfl⟩
  have hAdmKU : IsAdmissibleSchurSubspace S_U K_U := ⟨inferInstance,
      isInvertible_conj_cle φc ((linearIsometryCLE_adjoint φ).symm ▸ hDKU_conj) hSZ_inv⟩
  refine ⟨hAdmZ, ?_⟩
  let ιK : K ≃ₗᵢ[ℝ] K_U :=
    { toFun := fun k ↦ ⟨⟨k.1, hKU k.2⟩, k.2⟩, invFun := fun k ↦ ⟨(k.1 : H), k.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl), norm_map' := fun _ ↦ rfl }
  let ιKc := ιK.toContinuousLinearEquiv
  have hSKU_conj : ContinuousLinearMap.adjoint (ιKc : K →L[ℝ] K_U) ∘L
      schurComplementOp S_U K_U ∘L ιKc.toContinuousLinearMap = schurComplementOp T K := by
    rw [linearIsometryCLE_adjoint ιK]
    refine conj_isometry_eq_of_inner ιK (schurComplementOp S_U K_U) (schurComplementOp T K)
      fun k₁ k₂ ↦ ?_
    let wK : Kᗮ := -(D_K.inverse ((Kᗮ.orthogonalProjectionOnto ∘L T ∘L K.subtypeL) k₁))
    have hPKp0 : Kᗮ.orthogonalProjectionOnto (T ((k₁ : H) + (wK : H))) = 0 := by
      have hsum : D_K wK + (Kᗮ.orthogonalProjectionOnto ∘L T ∘L K.subtypeL) k₁ = 0 := by
        dsimp only [wK]; rw [map_neg, inverse_of_equiv_eq heK]; dsimp only [D_K]; rw [← heK]; simp
      change Kᗮ.orthogonalProjectionOnto (T wK.1) + Kᗮ.orthogonalProjectionOnto (T k₁.1) = 0 at hsum
      rw [map_add, map_add, add_comm]; exact hsum
    let zK : Z := Z.orthogonalProjectionOnto wK
    let vK : Uᗮ := ψ.symm (Zᗮ.orthogonalProjectionOnto wK)
    have hwK_split : (wK : H) = (zK.1 : H) + (vK : H) := by
      have hv : (ψ vK : Kᗮ) = Zᗮ.orthogonalProjectionOnto wK :=
        congrArg Subtype.val (ψ.apply_symm_apply _)
      rw [← orthProj_add_orth_coe Z wK, ← hv]; rfl
    have hsub_u : (((ιK k₁ : U) + (φ zK : U) : U) : H) + (vK : H) = (k₁ : H) + (wK : H) := by
      rw [hwK_split, ← add_assoc]; rfl
    have hPU0 :
        Uᗮ.orthogonalProjectionOnto (T (((ιK k₁ : U) + (φ zK : U) : U) + (vK : H))) = 0 := by
      apply ext_inner_right ℝ; intro u'; rw [orthProj_inner_subtype, hsub_u]
      have h0 : ⟪(⟨(u' : H), Submodule.orthogonal_le hKU u'.2⟩ : Kᗮ),
          Kᗮ.orthogonalProjectionOnto (T ((k₁ : H) + (wK : H)))⟫_ℝ = 0 := by
        rw [hPKp0, inner_zero_right]
      rw [inner_orthProj_eq, real_inner_comm] at h0; rw [inner_zero_left]; exact h0
    have hPKU0 : K_Uᗮ.orthogonalProjectionOnto (S_U ((ιK k₁ : U) + (φ zK : U))) = 0 := by
      apply ext_inner_right ℝ; intro w'; obtain ⟨z', rfl⟩ := φ.surjective w'
      rw [orthProj_inner_subtype]
      dsimp only [S_U]; rw [schurComplementOp_inner_of_orth_eq_zero hAdmU _ _ hPU0, hsub_u]
      have h0 : ⟪z'.1, Kᗮ.orthogonalProjectionOnto (T ((k₁ : H) + (wK : H)))⟫_ℝ = 0 := by
        rw [hPKp0, inner_zero_right]
      rw [inner_orthProj_eq, real_inner_comm] at h0; rw [inner_zero_left]; exact h0
    rw [schurComplementOp_inner_of_orth_eq_zero hAdmKU _ _ hPKU0,
      schurComplementOp_inner_of_orth_eq_zero hAdmK _ _ hPKp0]
    dsimp only [S_U]; rw [schurComplementOp_inner_of_orth_eq_zero hAdmU _ _ hPU0, hsub_u]; rfl
  have hInertia_eq : S_U.negInertia = (schurComplementOp T K).negInertia + S_Z.negInertia := by
    calc S_U.negInertia = (schurComplementOp S_U K_U).negInertia + D_KU.negInertia :=
          negInertia_eq_add_schurComplementOp (isSelfAdjoint_schurComplementOp hSA hAdmU) hAdmKU
      _ = (ContinuousLinearMap.adjoint (ιKc : K →L[ℝ] K_U) ∘L schurComplementOp S_U K_U ∘L
            ιKc.toContinuousLinearMap).negInertia +
          (ContinuousLinearMap.adjoint (φc : Z →L[ℝ] K_Uᗮ) ∘L D_KU ∘L
            φc.toContinuousLinearMap).negInertia := by
          rw [negInertia_adjoint_comp_eq _ ιKc, negInertia_adjoint_comp_eq _ φc]
      _ = (schurComplementOp T K).negInertia + S_Z.negInertia := by rw [hSKU_conj, hDKU_conj]
  have hfin_eq :
      S_U.negInertia.toNat = (schurComplementOp T K).negInertia.toNat + S_Z.negInertia.toNat := by
    rw [hInertia_eq, ENat.toNat_add (finite_negInertia_of_finDim _) (finite_negInertia_of_finDim _)]
  dsimp only [S_U, S_Z, D_K, Z] at hfin_eq; omega

end TwoStageSchur

/-! ## Section 3: Schur-Complement Spectral Flow and Homotopy Properties -/

section SpectralFlowDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma subinterval_subset_Icc {a b : ℝ} {N : ℕ} {t : Fin (N + 1) → ℝ}
    (h0 : t 0 = a) (hl : t (Fin.last N) = b) (hm : ∀ i : Fin N, t i.castSucc ≤ t i.succ)
    (i : Fin N) : Set.Icc (t i.castSucc) (t i.succ) ⊆ Set.Icc a b :=
  Set.Icc_subset_Icc (h0 ▸ Fin.monotone_iff_le_succ.mpr hm (Fin.zero_le _))
    (hl ▸ Fin.monotone_iff_le_succ.mpr hm (Fin.le_last _))

/-- An admissible Schur partition of `[a, b]` for `L : ℝ → H →L[ℝ] H` consists of grid points
`a = t₀ ≤ t₁ ≤ ⋯ ≤ t_N = b` and finite-dimensional subspaces `K_i ≤ H` that are admissible Schur
subspaces for `L s` throughout each subinterval `[t_i, t_{i+1}]`. -/
def IsAdmissibleSchurPartition (L : ℝ → H →L[ℝ] H) (a b : ℝ) (N : ℕ)
    (t : Fin (N + 1) → ℝ) (K : Fin N → Submodule ℝ H) : Prop :=
  t 0 = a ∧ t (Fin.last N) = b ∧ (∀ i : Fin N, t i.castSucc ≤ t i.succ) ∧
    ∀ i : Fin N, ∀ s ∈ Set.Icc (t i.castSucc) (t i.succ), IsAdmissibleSchurSubspace (L s) (K i)

/-- Definitional unfolding of `ContinuousLinearMap.IsAdmissibleSchurPartition`. -/
theorem isAdmissibleSchurPartition_def (L : ℝ → H →L[ℝ] H) (a b : ℝ) (N : ℕ)
    (t : Fin (N + 1) → ℝ) (K : Fin N → Submodule ℝ H) :
    IsAdmissibleSchurPartition L a b N t K ↔
      t 0 = a ∧ t (Fin.last N) = b ∧ (∀ i : Fin N, t i.castSucc ≤ t i.succ) ∧
        ∀ i : Fin N, ∀ s ∈ Set.Icc (t i.castSucc) (t i.succ),
          IsAdmissibleSchurSubspace (L s) (K i) :=
  Iff.rfl

private lemma exists_uniform_subdivision_of_nhdsWithin {a b : ℝ} (hab : a ≤ b)
    (U : Set.Icc a b → Set ℝ) (hU : ∀ x : Set.Icc a b, U x ∈ 𝓝[Set.Icc a b] x.1) :
    ∃ (N : ℕ) (t : Fin (N + 1) → ℝ) (idx : Fin N → Set.Icc a b),
      t 0 = a ∧ t (Fin.last N) = b ∧ (∀ j : Fin N, t j.castSucc ≤ t j.succ) ∧
      ∀ j : Fin N, Set.Icc (t j.castSucc) (t j.succ) ⊆ U (idx j) := by
  choose r hr using fun x : Set.Icc a b ↦ Metric.mem_nhdsWithin_iff.mp (hU x)
  have hr_pos (x : Set.Icc a b) : 0 < r x := (hr x).1
  have hr_sub (x : Set.Icc a b) : Metric.ball x.1 (r x) ∩ Set.Icc a b ⊆ U x := (hr x).2
  obtain ⟨δ, hδpos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (c := fun p : Set.Icc a b ↦ Metric.ball p.1 (r p)) (fun _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩)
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
  have hex (j : Fin N) := hδ (t j.castSucc) (ht_mem j.castSucc)
  let idx (j : Fin N) : Set.Icc a b := (hex j).choose
  have hidx (j : Fin N) : Set.Icc (t j.castSucc) (t j.succ) ⊆ U (idx j) := fun s hs ↦
    hr_sub (idx j) ⟨(hex j).choose_spec (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have : t j.succ - t j.castSucc = (b - a) / (N : ℝ) := by
        dsimp only [t, Fin.val_castSucc, Fin.val_succ]; push_cast; ring
      linarith [hs.2]),
      ⟨le_trans (ht_mem j.castSucc).1 hs.1, le_trans hs.2 (ht_mem j.succ).2⟩⟩
  exact ⟨N, t, idx, by simp [t], htl, ht_mono, hidx⟩

/-- Existence of an admissible Schur partition on `[a, b]` for any continuous path of self-adjoint
Fredholm operators. -/
theorem exists_isAdmissibleSchurPartition {L : ℝ → H →L[ℝ] H} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn L (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L s) ∧ (L s).IsFredholm) :
    ∃ (N : ℕ) (t : Fin (N + 1) → ℝ) (K : Fin N → Submodule ℝ H),
      IsAdmissibleSchurPartition L a b N t K := by
  obtain ⟨N, t, idx, ht0, htl, ht_mono, hsub⟩ := exists_uniform_subdivision_of_nhdsWithin hab
    (fun x : Set.Icc a b ↦ L ⁻¹' {T : H →L[ℝ] H | IsAdmissibleSchurSubspace T (L x.1).ker})
    fun x ↦ hcont x.1 x.2
      ((isOpen_setOf_isAdmissibleSchurSubspace (hFred x.1 x.2).2.finite_ker).mem_nhds
        (isAdmissibleSchurSubspace_ker (hFred x.1 x.2).1 (hFred x.1 x.2).2))
  exact ⟨N, t, fun j ↦ (L (idx j).1).ker, ht0, htl, ht_mono, fun j s hs ↦ hsub j hs⟩

/-- Local Schur-complement spectral flow of a continuous path `L : ℝ → H →L[ℝ] H` of self-adjoint
Fredholm operators on `[a, b]` (defined as `0` outside the domain `a ≤ b` of continuous
self-adjoint Fredholm paths). -/
def spectralFlow (L : ℝ → H →L[ℝ] H) (a b : ℝ) : ℤ := by
  classical
  exact if h : a ≤ b ∧ ContinuousOn L (Set.Icc a b) ∧
      ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L s) ∧ (L s).IsFredholm then
    let hex := exists_isAdmissibleSchurPartition h.1 h.2.1 h.2.2
    let N := Classical.choose hex; let t := Classical.choose (Classical.choose_spec hex)
    let K := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    ∑ i : Fin N, (((schurComplementOp (L (t i.castSucc)) (K i)).negInertia.toNat : ℤ) -
      ((schurComplementOp (L (t i.succ)) (K i)).negInertia.toNat : ℤ))
  else 0

/-- Outside the domain of continuous paths of self-adjoint Fredholm operators on `[a, b]`
with `a ≤ b`, `ContinuousLinearMap.spectralFlow` evaluates to `0`. -/
theorem spectralFlow_eq_zero_of_not {L : ℝ → H →L[ℝ] H} {a b : ℝ}
    (h : ¬ (a ≤ b ∧ ContinuousOn L (Set.Icc a b) ∧
      ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L s) ∧ (L s).IsFredholm)) :
    spectralFlow L a b = 0 := by
  classical
  rw [spectralFlow, dite_eq_right]
  exact fun h' ↦ False.elim (h h')

/-- Telescoping sum of Schur-complement negative inertia differences across `(N, t, K)`. -/
def schurDiffSum (L : ℝ → H →L[ℝ] H) (N : ℕ) (t : Fin (N + 1) → ℝ)
    (K : Fin N → Submodule ℝ H) : ℤ :=
  ∑ i : Fin N, (((schurComplementOp (L (t i.castSucc)) (K i)).negInertia.toNat : ℤ) -
    ((schurComplementOp (L (t i.succ)) (K i)).negInertia.toNat : ℤ))

/-- Definitional unfolding of `ContinuousLinearMap.schurDiffSum`. -/
theorem schurDiffSum_def (L : ℝ → H →L[ℝ] H) (N : ℕ) (t : Fin (N + 1) → ℝ)
    (K : Fin N → Submodule ℝ H) :
    schurDiffSum L N t K = ∑ i : Fin N,
      (((schurComplementOp (L (t i.castSucc)) (K i)).negInertia.toNat : ℤ) -
        ((schurComplementOp (L (t i.succ)) (K i)).negInertia.toNat : ℤ)) := rfl

private lemma fin_sum_sub_ico {R : ℕ} (f : Fin (R + 1) → ℤ) (p q : Fin (R + 1)) (hpq : p ≤ q) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ p.1 ≤ j.1 ∧ j.1 < q.1),
      (f j.castSucc - f j.succ) = f p - f q := by
  obtain ⟨pv, hpv⟩ := p; obtain ⟨m, hm⟩ := q; have hle : pv ≤ m := Fin.le_iff_val_le_val.mp hpq
  induction m generalizing pv with
  | zero => obtain rfl : pv = 0 := by omega
            rw [Finset.filter_eq_empty_iff.mpr (fun j _ ↦ by simp), Finset.sum_empty, sub_self]
  | succ m ih =>
    rcases eq_or_lt_of_le hle with rfl | hplt
    · rw [Finset.filter_eq_empty_iff.mpr (fun j _ ↦ by simp), Finset.sum_empty, sub_self]
    · let j₀ : Fin R := ⟨m, Nat.succ_lt_succ_iff.mp hm⟩
      have hfilt : Finset.univ.filter (fun j : Fin R ↦ pv ≤ j.1 ∧ j.1 < m + 1) =
          insert j₀ (Finset.univ.filter (fun j : Fin R ↦ pv ≤ j.1 ∧ j.1 < m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j₀]
        omega
      rw [hfilt, Finset.sum_insert (by simp [j₀]),
        ih pv hpv (Nat.lt_of_succ_lt hm) (Fin.mk_le_mk.mpr (by omega)) (by omega),
        show j₀.castSucc = ⟨m, Nat.lt_of_succ_lt hm⟩ from Fin.ext rfl,
        show j₀.succ = ⟨m + 1, hm⟩ from Fin.ext rfl]; ring

lemma exists_refine_to_finset {L : ℝ → H →L[ℝ] H} {a b : ℝ} (hab : a < b)
    {N : ℕ} {t : Fin (N + 1) → ℝ} {K : Fin N → Submodule ℝ H}
    (hP : IsAdmissibleSchurPartition L a b N t K)
    {S : Finset ℝ} (hsubS : Finset.univ.image t ⊆ S) (hS_Icc : ∀ x ∈ S, x ∈ Set.Icc a b)
    {R : ℕ} (hR : S.card = R + 1) :
    let v : Fin (R + 1) → ℝ := fun j ↦ ((S.orderIsoOfFin hR) j).1
    ∃ K' : Fin R → Submodule ℝ H,
      IsAdmissibleSchurPartition L a b R v K' ∧ schurDiffSum L R v K' = schurDiffSum L N t K := by
  intro v; let eS := S.orderIsoOfFin hR
  have hv_strict : StrictMono v := fun _ _ h ↦ eS.strictMono h
  let idx (k : Fin (N + 1)) : Fin (R + 1) :=
    eS.symm ⟨t k, hsubS (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩
  have hv_idx (k : Fin (N + 1)) : v (idx k) = t k := congrArg Subtype.val (eS.apply_symm_apply _)
  have hv0 : v 0 = a := le_antisymm
    (by have := hv_strict.monotone (Fin.zero_le (idx 0)); rwa [hv_idx 0, hP.1] at this)
    (hS_Icc (v 0) (eS 0).2).1
  have hvl : v (Fin.last R) = b := le_antisymm (hS_Icc (v (Fin.last R)) (eS (Fin.last R)).2).2
    (by have := hv_strict.monotone (Fin.le_last (idx (Fin.last N))); rwa [hv_idx _, hP.2.1] at this)
  have hidx0 : idx 0 = 0 := hv_strict.injective ((hv_idx 0).trans (hP.1.trans hv0.symm))
  have hidxl : idx (Fin.last N) = Fin.last R :=
    hv_strict.injective ((hv_idx (Fin.last N)).trans (hP.2.1.trans hvl.symm))
  have hN0 : 0 < N :=
    Nat.pos_of_ne_zero fun hN ↦ by subst hN; have := hP.1.symm.trans hP.2.1; linarith
  have hidx_mono : Monotone idx := fun _ _ h ↦
    eS.symm.monotone (Subtype.mk_le_mk.mpr (Fin.monotone_iff_le_succ.mpr hP.2.2.1 h))
  choose pick hpick using fun j : Fin R ↦
    show ∃ i : Fin N, idx i.castSucc ≤ j.castSucc ∧ j.succ ≤ idx i.succ by
      let Aj := Finset.univ.filter (fun i : Fin N ↦ idx i.castSucc ≤ j.castSucc)
      have hAj : Aj.Nonempty := ⟨⟨0, hN0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [show (⟨0, hN0⟩ : Fin N).castSucc = 0 from Fin.ext rfl, hidx0]; exact Fin.zero_le _⟩⟩
      let i := Aj.max' hAj; refine ⟨i, (Finset.mem_filter.mp (Finset.max'_mem Aj hAj)).2, ?_⟩
      by_cases hi1 : i.1 + 1 = N
      · rw [show i.succ = Fin.last N from Fin.ext hi1, hidxl]; exact Fin.le_last _
      · have hnot : ¬(idx (⟨i.1 + 1, by omega⟩ : Fin N).castSucc ≤ j.castSucc) := fun hle ↦
          not_lt_of_ge (Finset.le_max' Aj _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
            (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
        exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (not_le.mp hnot))
  let I (i : Fin N) : Finset (Fin R) :=
    Finset.univ.filter (fun j : Fin R ↦ (idx i.castSucc).1 ≤ j.1 ∧ j.1 < (idx i.succ).1)
  have hpick_eq {i : Fin N} {j : Fin R} (hj : j ∈ I i) : pick j = i := by
    obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2; refine Fin.ext (by_contra fun hne ↦ ?_)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := Fin.le_iff_val_le_val.mp ((hpick j).2.trans
        (hidx_mono (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt) :
          (pick j).succ ≤ i.castSucc)))
      simp only [Fin.val_succ] at h1; omega
    · have h1 := Fin.le_iff_val_le_val.mp ((hidx_mono
        (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hgt) :
          i.succ ≤ (pick j).castSucc)).trans (hpick j).1)
      change (idx i.succ).1 ≤ j.1 at h1; omega
  have hcov : Finset.univ.biUnion I = (Finset.univ : Finset (Fin R)) := by
    ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, I, Finset.mem_filter]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨pick j, (hpick j).1, ?_⟩⟩
    have h1 := (hpick j).2; simp [Fin.le_iff_val_le_val] at h1; omega
  refine ⟨fun j ↦ K (pick j), ⟨hv0, hvl, fun j ↦ (hv_strict (Fin.castSucc_lt_succ (i := j))).le,
    fun j s hs ↦ hP.2.2.2 (pick j) s ⟨le_trans (hv_idx _ ▸ hv_strict.monotone (hpick j).1) hs.1,
      le_trans hs.2 (hv_idx _ ▸ hv_strict.monotone (hpick j).2)⟩⟩, ?_⟩
  rw [schurDiffSum, ← hcov, Finset.sum_biUnion fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ absurd ((hpick_eq hj1).symm.trans (hpick_eq hj2)) hne]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl (fun j hj ↦ by rw [hpick_eq hj]), fin_sum_sub_ico
      (fun r : Fin (R + 1) ↦ ((schurComplementOp (L (v r)) (K i)).negInertia.toNat : ℤ))
      (idx i.castSucc) (idx i.succ) (hidx_mono (Fin.castSucc_le_succ i)),
    hv_idx, hv_idx]

private lemma local_subspace_indep_of_le {L : ℝ → H →L[ℝ] H} {x y : ℝ} (hxy : x ≤ y)
    (hcont : ContinuousOn L (Set.Icc x y))
    (hFred : ∀ s ∈ Set.Icc x y, IsSelfAdjoint (L s) ∧ (L s).IsFredholm)
    {K U : Submodule ℝ H} (hKU : K ≤ U)
    (hAdmK : ∀ s ∈ Set.Icc x y, IsAdmissibleSchurSubspace (L s) K)
    (hAdmU : ∀ s ∈ Set.Icc x y, IsAdmissibleSchurSubspace (L s) U) :
    ((schurComplementOp (L x) K).negInertia.toNat : ℤ) -
      ((schurComplementOp (L y) K).negInertia.toNat : ℤ) =
    ((schurComplementOp (L x) U).negInertia.toNat : ℤ) -
      ((schurComplementOp (L y) U).negInertia.toNat : ℤ) := by
  have hx := Set.left_mem_Icc.mpr hxy; have hy := Set.right_mem_Icc.mpr hxy
  have : FiniteDimensional ℝ K := (hAdmK x hx).1
  have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  let D_K : ℝ → Kᗮ →L[ℝ] Kᗮ := fun s ↦ Kᗮ.orthogonalProjectionOnto ∘L L s ∘L Kᗮ.subtypeL
  let Z : Submodule ℝ Kᗮ := U.comap Kᗮ.subtype
  have h2x := two_stage_schurComplementOp (hFred x hx).1 hKU (hAdmK x hx) (hAdmU x hx)
  have h2y := two_stage_schurComplementOp (hFred y hy).1 hKU (hAdmK y hy) (hAdmU y hy)
  have : FiniteDimensional ℝ Z := h2x.1.1; have : CompleteSpace Z :=
    FiniteDimensional.completeSpace ℝ Z
  have hconst := negInertia_toNat_const_of_const_nullity (s := Set.Icc x y) isPreconnected_Icc
    (fun s hs ↦ ContinuousAt.comp_continuousWithinAt (g := fun T ↦ schurComplementOp T Z)
      (continuousAt_schurComplementOp
        (two_stage_schurComplementOp (hFred s hs).1 hKU (hAdmK s hs) (hAdmU s hs)).1)
      ((continuous_const.continuousOn.clm_comp
        (hcont.clm_comp continuous_const.continuousOn)) s hs))
    (fun s hs ↦ isSelfAdjoint_schurComplementOp (isSelfAdjoint_compress (hFred s hs).1 Kᗮ)
      (two_stage_schurComplementOp (hFred s hs).1 hKU (hAdmK s hs) (hAdmU s hs)).1)
    (fun s₁ hs₁ s₂ hs₂ ↦ by
      have h0 (s : ℝ) (hs : s ∈ Set.Icc x y) :
          Module.finrank ℝ (schurComplementOp (D_K s) Z).ker = 0 := by
        rw [(kerSchurComplementEquiv (D_K s) Z
          (two_stage_schurComplementOp (hFred s hs).1 hKU (hAdmK s hs) (hAdmU s hs)).1).finrank_eq]
        obtain ⟨e, he⟩ := (hAdmK s hs).2
        rw [show (D_K s).ker = ⊥ from (Submodule.eq_bot_iff _).mpr fun z hz ↦
          e.injective (by rw [map_zero, ← ContinuousLinearEquiv.coe_coe, he]; exact hz),
          finrank_bot]
      dsimp only [Function.comp_apply]
      rw [h0 s₁ hs₁, h0 s₂ hs₂]) hx hy
  have h2x2 := h2x.2; have h2y2 := h2y.2
  dsimp only [Function.comp_apply, D_K, Z] at hconst h2x2 h2y2; rw [hconst] at h2x2; omega

private lemma isAdmissible_sup_ker_orth {T : H →L[ℝ] H} (hSA : IsSelfAdjoint T) (hF : T.IsFredholm)
    (W : Submodule ℝ H) [FiniteDimensional ℝ W] :
    IsAdmissibleSchurSubspace T
      (W ⊔ ((Wᗮ.orthogonalProjectionOnto ∘L T ∘L Wᗮ.subtypeL).ker).map Wᗮ.subtype) := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let D_W := Wᗮ.orthogonalProjectionOnto ∘L T ∘L Wᗮ.subtypeL; let U := W ⊔ D_W.ker.map Wᗮ.subtype
  have hDW_fred : D_W.IsFredholm := by
    have : Wᗮ.CoFG :=
      (Module.Finite.iff_fg.mp ‹FiniteDimensional ℝ W›).cofg_of_isCompl W.isCompl_orthogonal
    have hsub := Submodule.isFredholm_subtypeL W.isClosed_orthogonal
    have h1 : (Wᗮ.orthogonalProjectionOnto ∘L Wᗮ.subtypeL).IsFredholm := by
      rw [show Wᗮ.orthogonalProjectionOnto ∘L Wᗮ.subtypeL = 1 from ContinuousLinearMap.ext fun v ↦
        Subtype.ext (Submodule.starProjection_eq_self_iff.mpr v.2)]
      exact (ContinuousLinearEquiv.refl ℝ Wᗮ).isFredholm
    exact ((ContinuousLinearMap.IsFredholm.comp_iff_left hsub).mp h1).comp (hF.comp hsub)
  have hAdmZ₀ := isAdmissibleSchurSubspace_ker (isSelfAdjoint_compress hSA Wᗮ) hDW_fred
  have hfinU : FiniteDimensional ℝ U := by have := hAdmZ₀.1; exact Submodule.finite_sup W _
  have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  have hcomap_eq : U.comap Wᗮ.subtype = D_W.ker := by
    ext z; simp only [U, D_W, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.mem_sup, Submodule.mem_map]
    refine ⟨?_, fun hz ↦ ⟨0, W.zero_mem, (z : H), ⟨z, hz, rfl⟩, zero_add _⟩⟩
    rintro ⟨w, hw, _, ⟨z', hz', rfl⟩, heq⟩
    have hw0 : w = 0 := Submodule.disjoint_def.mp W.isCompl_orthogonal.disjoint w hw
      (by rw [show w = (z : H) - (z' : H) from eq_sub_of_add_eq heq]
          exact (Submodule.orthogonal W).sub_mem z.2 z'.2)
    subst hw0; rw [zero_add] at heq; exact (Subtype.ext heq : z' = z) ▸ hz'
  let e_map : D_W.kerᗮ ≃ₗᵢ[ℝ] (U.comap Wᗮ.subtype)ᗮ :=
    { toFun := fun x ↦ ⟨x.1, hcomap_eq.symm ▸ x.2⟩, invFun := fun x ↦ ⟨x.1, hcomap_eq ▸ x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl, map_smul' := fun _ _ ↦ Subtype.ext rfl
      norm_map' := fun _ ↦ rfl }
  let B_Z := (U.comap Wᗮ.subtype)ᗮ.orthogonalProjectionOnto ∘L D_W ∘L
    (U.comap Wᗮ.subtype)ᗮ.subtypeL
  have hDZ_inv := isInvertible_conj_cle e_map.toContinuousLinearEquiv
    (conj_isometry_eq_of_inner e_map B_Z _ fun v w ↦ by
      simp only [B_Z, comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
      rw [orthProj_inner_subtype ((U.comap Wᗮ.subtype)ᗮ), orthProj_inner_subtype (D_W.kerᗮ)]
      rfl) hAdmZ₀.2
  have hleWU : W ≤ U := le_sup_left; let ψ := (orthComapEquiv hleWU).toContinuousLinearEquiv
  have h1 := orthComapEquiv_conj_compress T hleWU; have hconjU :
      (ψ : _ →L[ℝ] _) ∘L (Uᗮ.orthogonalProjectionOnto ∘L T ∘L Uᗮ.subtypeL) ∘L (ψ.symm : _ →L[ℝ] _) =
      B_Z := by
    ext z; have hz := DFunLike.congr_fun h1 (ψ.symm z)
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe] at hz ⊢
    exact congrArg (fun w : (U.comap Wᗮ.subtype)ᗮ ↦ ((w : Wᗮ) : H))
      ((congrArg ψ hz).symm.trans (ψ.apply_symm_apply (B_Z z)))
  exact ⟨hfinU, isInvertible_conj_cle ψ.symm hconjU hDZ_inv⟩

private lemma local_subspace_indep {L : ℝ → H →L[ℝ] H} {x y : ℝ} (hxy : x ≤ y)
    (hcont : ContinuousOn L (Set.Icc x y))
    (hFred : ∀ s ∈ Set.Icc x y, IsSelfAdjoint (L s) ∧ (L s).IsFredholm)
    {K₁ K₂ : Submodule ℝ H}
    (hAdm₁ : ∀ s ∈ Set.Icc x y, IsAdmissibleSchurSubspace (L s) K₁)
    (hAdm₂ : ∀ s ∈ Set.Icc x y, IsAdmissibleSchurSubspace (L s) K₂) :
    ((schurComplementOp (L x) K₁).negInertia.toNat : ℤ) -
      ((schurComplementOp (L y) K₁).negInertia.toNat : ℤ) =
    ((schurComplementOp (L x) K₂).negInertia.toNat : ℤ) -
      ((schurComplementOp (L y) K₂).negInertia.toNat : ℤ) := by
  let W : Submodule ℝ H := K₁ ⊔ K₂; have hx := Set.left_mem_Icc.mpr hxy
  have hfinW : FiniteDimensional ℝ W := by
    have := (hAdm₁ x hx).1; have := (hAdm₂ x hx).1; exact Submodule.finite_sup K₁ K₂
  let U_pt (p : Set.Icc x y) : Submodule ℝ H :=
    W ⊔ ((Wᗮ.orthogonalProjectionOnto ∘L L p.1 ∘L Wᗮ.subtypeL).ker).map Wᗮ.subtype
  have hAdm_pt (p : Set.Icc x y) : IsAdmissibleSchurSubspace (L p.1) (U_pt p) :=
    isAdmissible_sup_ker_orth (hFred p.1 p.2).1 (hFred p.1 p.2).2 W
  obtain ⟨N, t, idx, ht0, htl, ht_mono, hsub⟩ := exists_uniform_subdivision_of_nhdsWithin hxy
    (fun p : Set.Icc x y ↦ L ⁻¹' {T : H →L[ℝ] H | IsAdmissibleSchurSubspace T (U_pt p)})
    fun p ↦ hcont p.1 p.2
      ((isOpen_setOf_isAdmissibleSchurSubspace (hAdm_pt p).1).mem_nhds (hAdm_pt p))
  have htel (K : Submodule ℝ H) :
      ∑ j : Fin N, (((schurComplementOp (L (t j.castSucc)) K).negInertia.toNat : ℤ) -
        ((schurComplementOp (L (t j.succ)) K).negInertia.toNat : ℤ)) =
      ((schurComplementOp (L x) K).negInertia.toNat : ℤ) -
        ((schurComplementOp (L y) K).negInertia.toNat : ℤ) := by
    rw [fin_sum_sub N
      (fun j : Fin (N + 1) ↦ ((schurComplementOp (L (t j)) K).negInertia.toNat : ℤ)), ht0, htl]
  rw [← htel K₁, ← htel K₂]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub_Icc := subinterval_subset_Icc ht0 htl ht_mono j
  exact (local_subspace_indep_of_le (ht_mono j) (hcont.mono hsub_Icc)
    (fun s hs ↦ hFred s (hsub_Icc hs)) (le_sup_left.trans le_sup_left : K₁ ≤ U_pt (idx j))
    (fun s hs ↦ hAdm₁ s (hsub_Icc hs)) (fun s hs ↦ hsub j hs)).trans
    (local_subspace_indep_of_le (ht_mono j) (hcont.mono hsub_Icc)
      (fun s hs ↦ hFred s (hsub_Icc hs)) (le_sup_right.trans le_sup_left : K₂ ≤ U_pt (idx j))
      (fun s hs ↦ hAdm₂ s (hsub_Icc hs)) (fun s hs ↦ hsub j hs)).symm

/-- Independence of `ContinuousLinearMap.spectralFlow` from the choice of admissible Schur
partition `(N, t, K)`. -/
theorem spectralFlow_eq_sum_schur {L : ℝ → H →L[ℝ] H} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn L (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L s) ∧ (L s).IsFredholm)
    {N : ℕ} {t : Fin (N + 1) → ℝ} {K : Fin N → Submodule ℝ H}
    (hPart : IsAdmissibleSchurPartition L a b N t K) :
    spectralFlow L a b = ∑ i : Fin N,
      (((schurComplementOp (L (t i.castSucc)) (K i)).negInertia.toNat : ℤ) -
        ((schurComplementOp (L (t i.succ)) (K i)).negInertia.toNat : ℤ)) := by
  classical
  have hcond : a ≤ b ∧ ContinuousOn L (Set.Icc a b) ∧
      ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L s) ∧ (L s).IsFredholm := ⟨hab, hcont, hFred⟩
  rw [spectralFlow]; split_ifs with h
  · set hex := exists_isAdmissibleSchurPartition h.1 h.2.1 h.2.2
    set N₀ := Classical.choose hex; set t₀ := Classical.choose (Classical.choose_spec hex)
    set K₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    have hPart₀ : IsAdmissibleSchurPartition L a b N₀ t₀ K₀ :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    change schurDiffSum L N₀ t₀ K₀ = schurDiffSum L N t K
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have hzero {M : ℕ} {u : Fin (M + 1) → ℝ} {K' : Fin M → Submodule ℝ H}
          (hP : IsAdmissibleSchurPartition L a a M u K') : schurDiffSum L M u K' = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have h1 : a ≤ u i.castSucc :=
            hP.1 ▸ Fin.monotone_iff_le_succ.mpr hP.2.2.1 (Fin.zero_le _)
          have h2 : u i.succ ≤ a := hP.2.1 ▸ Fin.monotone_iff_le_succ.mpr hP.2.2.1 (Fin.le_last _)
          rw [le_antisymm (hP.2.2.1 i) (le_trans h2 h1), sub_self]
      rw [hzero hPart₀, hzero hPart]
    · let S : Finset ℝ := Finset.univ.image t₀ ∪ Finset.univ.image t
      have hR : S.card = (S.card - 1) + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr
        ⟨a, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hPart₀.1⟩)⟩)).symm
      have hS_Icc : ∀ x ∈ S, x ∈ Set.Icc a b := fun x hx ↦ by
        rcases Finset.mem_union.mp hx with h1 | h2
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
          exact ⟨hPart₀.1 ▸ Fin.monotone_iff_le_succ.mpr hPart₀.2.2.1 (Fin.zero_le k),
            hPart₀.2.1 ▸ Fin.monotone_iff_le_succ.mpr hPart₀.2.2.1 (Fin.le_last k)⟩
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
          exact ⟨hPart.1 ▸ Fin.monotone_iff_le_succ.mpr hPart.2.2.1 (Fin.zero_le k),
            hPart.2.1 ▸ Fin.monotone_iff_le_succ.mpr hPart.2.2.1 (Fin.le_last k)⟩
      obtain ⟨L₁', hPR₁, hSum₁⟩ :=
        exists_refine_to_finset hlt hPart₀ Finset.subset_union_left hS_Icc hR
      obtain ⟨L₂', hPR₂, hSum₂⟩ :=
        exists_refine_to_finset hlt hPart Finset.subset_union_right hS_Icc hR
      refine hSum₁.symm.trans ((Finset.sum_congr rfl fun j _ ↦ ?_).trans hSum₂)
      have hsub_j := subinterval_subset_Icc
        (t := fun j ↦ ((S.orderIsoOfFin hR) j).1) hPR₁.1 hPR₁.2.1 hPR₁.2.2.1 j
      exact local_subspace_indep (hPR₁.2.2.1 j) (hcont.mono hsub_j) (fun s hs ↦ hFred s (hsub_j hs))
        (fun s hs ↦ hPR₁.2.2.2 j s hs) (fun s hs ↦ hPR₂.2.2.2 j s hs)
  · exact absurd hcond h

/-- Spectral flow of a continuous family of symmetric Fredholm bilinear forms on a real
Hilbertable Banach space `E`, computed via the canonical model `IsHilbertable.modelEquiv`. -/
def bilinSpectralFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsHilbertable ℝ E] (Q : ℝ → E →L[ℝ] E →L[ℝ] ℝ) (a b : ℝ) : ℤ :=
  spectralFlow (fun s ↦ ((Q s).congrBilin (IsHilbertable.modelEquiv ℝ E).symm).rieszOp) a b

/-- Definitional unfolding of `ContinuousLinearMap.bilinSpectralFlow`. -/
theorem bilinSpectralFlow_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsHilbertable ℝ E] (Q : ℝ → E →L[ℝ] E →L[ℝ] ℝ) (a b : ℝ) :
    bilinSpectralFlow Q a b =
      spectralFlow (fun s ↦ ((Q s).congrBilin (IsHilbertable.modelEquiv ℝ E).symm).rieszOp) a b :=
  rfl

end SpectralFlowDef

end LocalSchur

end ContinuousLinearMap
