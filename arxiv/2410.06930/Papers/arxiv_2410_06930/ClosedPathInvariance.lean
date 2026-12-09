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

import TauCeti.Analysis.Fredholm.Adjoint
import TauCeti.Analysis.Fredholm.Prod
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Kernel-Dimension Vanishing and Closed-Path Invariance of Spectral Flow

Formalizes `lemmakernel` and `lemmaclosedpath` from Sections 3 and 3.1 of Henrique Vitório,
*The Spectral Flow of a Restriction to a Subspace and the Maslov Indices in a Symplectic Reduction*
(`arXiv:2410.06930`), together with shared bilinear-continuity, direct-sum, and inertia-transfer
helpers reused across later sections:

* `bilinSpectralFlow_eq_zero_of_const_finrank_ker`: bilinear-form version of Lemma `lemmakernel`
  (constant kernel dimension implies vanishing spectral flow).
* `spectralFlow_restrictBilin_eq_of_closed`: Lemma `lemmaclosedpath` (spectral flow of a closed
  loop equals that of its restriction to any closed finite-codimensional subspace `V ≤ E`).

## Source correspondence

Formalizes `Spectralflow_Maslovreduction.tex`
(`sectionspectralflow`, `sectionproof`):
* `lemmakernel`: `bilinSpectralFlow_eq_zero_of_const_finrank_ker` (together with
  `ContinuousLinearMap.spectralFlow_eq_zero_of_const_nullity`).
* `lemmaclosedpath`: `spectralFlow_restrictBilin_eq_of_closed`.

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

section SharedHelpers

/-- Restriction of continuous bilinear forms to a submodule is continuous in the operator norm. -/
lemma continuousOn_restrictBilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {s : Set ℝ} (hcont : ContinuousOn Q s) (V : Submodule ℝ E) :
    ContinuousOn (fun t ↦ (Q t).restrictBilin V) s := by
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
  exact rCLM.continuous.comp_continuousOn hcont

/-- Pulling back continuous bilinear forms along a continuous linear equivalence is continuous. -/
lemma continuousOn_congrBilin {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : F ≃L[ℝ] E)
    {Q : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {s : Set ℝ} (hcont : ContinuousOn Q s) :
    ContinuousOn (fun t ↦ (Q t).congrBilin e) s := by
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
  exact cCLM.continuous.comp_continuousOn hcont

/-- The Riesz operator path `t ↦ (Q t).rieszOp` is continuous when `Q` is continuous. -/
lemma continuousOn_rieszOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Q : ℝ → H →L[ℝ] H →L[ℝ] ℝ} {s : Set ℝ}
    (hcont : ContinuousOn Q s) :
    ContinuousOn (fun t ↦ (Q t).rieszOp) s :=
  continuous_const.continuousOn.clm_comp hcont

/-- The continuous bilinear form path `t ↦ (L t).bilinOfOp` is continuous when `L` is continuous. -/
lemma continuousOn_bilinOfOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {L : ℝ → H →L[ℝ] H} {s : Set ℝ}
    (hcont : ContinuousOn L s) :
    ContinuousOn (fun t ↦ (L t).bilinOfOp) s :=
  continuous_const.continuousOn.clm_comp hcont

private lemma negInertiaIndex_top_le_of_equiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [Module.Finite ℝ V₂]
    (Q₁ : BilinForm ℝ V₁) (Q₂ : BilinForm ℝ V₂) (e : V₁ ≃ₗ[ℝ] V₂)
    (he : ∀ x y, Q₁ x y = Q₂ (e x) (e y)) :
    Q₁.negInertiaIndex ⊤ ≤ Q₂.negInertiaIndex ⊤ :=
  Q₁.negInertiaIndex_le_of_forall_le _ fun W _ _ hNeg ↦ by
    rw [(W.equivMapOfInjective e.toLinearMap e.injective).finrank_eq]
    exact Q₂.finrank_le_negInertiaIndex (Q₂.negDefDims_bddAbove_of_finite ⊤) le_top
      fun _ ⟨x, hx, hxe⟩ hne ↦ by
        subst hxe; change Q₂ (e x) (e x) < 0; rw [← he x x]
        exact hNeg x hx fun h ↦ hne (by simp [h])

/-- Invariance of the total finite-dimensional negative inertia index under linear equivalence. -/
lemma negInertiaIndex_top_congr {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [Module.Finite ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂] [Module.Finite ℝ V₂]
    (Q₁ : BilinForm ℝ V₁) (Q₂ : BilinForm ℝ V₂) (e : V₁ ≃ₗ[ℝ] V₂)
    (he : ∀ x y, Q₁ x y = Q₂ (e x) (e y)) :
    Q₁.negInertiaIndex ⊤ = Q₂.negInertiaIndex ⊤ :=
  le_antisymm (negInertiaIndex_top_le_of_equiv Q₁ Q₂ e he)
    (negInertiaIndex_top_le_of_equiv Q₂ Q₁ e.symm fun x y ↦ by
      rw [he, e.apply_symm_apply, e.apply_symm_apply])

/-- Restricting a symmetric bilinear form with infinite negative inertia to a closed
finite-codimensional subspace preserves infinite negative inertia. -/
lemma negInertia_cofg_restrictBilin_eq_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Q : H →L[ℝ] H →L[ℝ] ℝ}
    (hQ_symm : Q.toBilinForm.IsSymm) {W : Submodule ℝ H} [CompleteSpace W]
    [W.CoFG] (hneg : Q.rieszOp.negInertia = ⊤) :
    ((Q.restrictBilin W).rieszOp).negInertia = ⊤ := by
  by_contra hne
  let m : ℕ := ((Q.restrictBilin W).rieszOp).negInertia.toNat
  let k : ℕ := Module.finrank ℝ (H ⧸ W)
  have hex : ∃ Z : Submodule ℝ H, FiniteDimensional ℝ Z ∧ Q.rieszOp.innerBilinForm.IsNegDefOn Z ∧
      m + k + 1 ≤ Module.finrank ℝ Z := by
    by_contra hall; push Not at hall
    have hle : Q.rieszOp.negInertia ≤ ((m + k : ℕ) : ℕ∞) :=
      negInertia_le_iff.mpr fun Z hfinZ hNegZ ↦
        Nat.cast_le.mpr (Nat.lt_succ_iff.mp (hall Z hfinZ hNegZ))
    rw [hneg] at hle
    exact ENat.natCast_ne_top (m + k) (top_le_iff.mp hle)
  obtain ⟨Z, hfinZ, hNegZ, hdimZ⟩ := hex
  have hrank : Module.finrank ℝ ↥(Z.map W.mkQ) + Module.finrank ℝ ↥(Z ⊓ W) =
      Module.finrank ℝ Z := by
    have hr := LinearMap.finrank_range_add_finrank_ker (W.mkQ.domRestrict Z)
    have hrange : LinearMap.range (W.mkQ.domRestrict Z) = Z.map W.mkQ := by
      ext y; simp
    have hker : LinearMap.ker (W.mkQ.domRestrict Z) = (Z ⊓ W).comap Z.subtype := by
      ext x; simp [Submodule.Quotient.mk_eq_zero]
    have hker_dim : Module.finrank ℝ (LinearMap.ker (W.mkQ.domRestrict Z)) =
        Module.finrank ℝ ↥(Z ⊓ W) := by
      rw [hker, ← Submodule.finrank_map_subtype_eq Z _, Submodule.map_comap_eq_of_le (by simp)]
    rwa [hrange, hker_dim] at hr
  have hquot_le : Module.finrank ℝ ↥(Z.map W.mkQ) ≤ k := Submodule.finrank_le (Z.map W.mkQ)
  have hZW_dim : m + 1 ≤ Module.finrank ℝ ↥(Z ⊓ W) := by omega
  let Z' : Submodule ℝ W := (Z ⊓ W).comap W.subtype
  have hZ'_map : Z'.map W.subtype = Z ⊓ W := Submodule.map_comap_eq_of_le (by simp)
  have hZ'_dim : Module.finrank ℝ Z' = Module.finrank ℝ ↥(Z ⊓ W) := by
    rw [← Submodule.finrank_map_subtype_eq W Z', hZ'_map]
  have hZ'_fin : FiniteDimensional ℝ Z' :=
    Module.Finite.of_injective
      ({ toFun := fun u ↦ ⟨(u.1 : H), u.2⟩
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : Z' →ₗ[ℝ] ↥(Z ⊓ W))
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : ↥(Z ⊓ W) ↦ (x : H)) h))
  have hZ'_neg : ((Q.restrictBilin W).rieszOp).innerBilinForm.IsNegDefOn Z' := by
    intro u hu hune
    have hu0 : (u : H) ≠ 0 := fun h ↦ hune (Subtype.ext h)
    have hlt := hNegZ (u : H) hu.1 hu0
    rw [innerBilinForm_apply, real_inner_comm, inner_rieszOp_left,
      isSymm_toBilinForm_iff.mp hQ_symm] at hlt
    rw [innerBilinForm_apply, real_inner_comm, inner_rieszOp_left,
      isSymm_toBilinForm_iff.mp (isSymm_toBilinForm_restrictBilin hQ_symm W),
      restrictBilin_apply]
    exact hlt
  have hle_m := le_negInertia_of_isNegDefOn hZ'_fin hZ'_neg
  rw [← ENat.natCast_toNat hne] at hle_m
  have hle_nat := Nat.cast_le (α := ℕ∞).mp hle_m
  change Module.finrank ℝ Z' ≤ m at hle_nat
  omega

/-- Restricting a symmetric bilinear form with infinite positive inertia to a closed
finite-codimensional subspace preserves infinite positive inertia. -/
lemma posInertia_cofg_restrictBilin_eq_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Q : H →L[ℝ] H →L[ℝ] ℝ}
    (hQ_symm : Q.toBilinForm.IsSymm) {W : Submodule ℝ H} [CompleteSpace W]
    [W.CoFG] (hpos : Q.rieszOp.posInertia = ⊤) :
    ((Q.restrictBilin W).rieszOp).posInertia = ⊤ := by
  have hnegQ : (-Q).rieszOp = -Q.rieszOp := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    rw [inner_rieszOp_left, neg_apply, neg_apply, neg_apply, inner_neg_left, inner_rieszOp_left]
  have hresQ : ((-Q).restrictBilin W).rieszOp = -((Q.restrictBilin W).rieszOp) := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    rw [inner_rieszOp_left, neg_apply, inner_neg_left, inner_rieszOp_left,
      restrictBilin_apply, restrictBilin_apply, neg_apply, neg_apply]
  rw [← negInertia_neg ((Q.restrictBilin W).rieszOp), ← hresQ]
  exact negInertia_cofg_restrictBilin_eq_top hQ_symm.neg (by rwa [hnegQ, negInertia_neg])

/-- Orthogonal direct sum linear isometry `WithLp 2 (W × Wᗮ) ≃ₗᵢ[ℝ] H` for a closed submodule
`W ≤ H`. -/
def orthDirectSumEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (W : Submodule ℝ H) (hW : IsClosed (W : Set H)) :
    WithLp 2 (W × Wᗮ) ≃ₗᵢ[ℝ] H where
  toFun u := (u.ofLp.1 : H) + (u.ofLp.2 : H)
  invFun x :=
    have : CompleteSpace W := hW.completeSpace_coe
    have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
    WithLp.toLp 2 (W.orthogonalProjectionOnto x, Wᗮ.orthogonalProjectionOnto x)
  left_inv u := by
    have : CompleteSpace W := hW.completeSpace_coe
    have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
    apply WithLp.ofLp_injective; apply Prod.ext <;> apply Subtype.ext
    · rw [Submodule.coe_orthogonalProjectionOnto_apply, map_add,
        Submodule.starProjection_eq_self_iff.mpr u.ofLp.1.2,
        (Submodule.starProjection_apply_eq_zero_iff W).mpr u.ofLp.2.2, add_zero]
    · rw [Submodule.coe_orthogonalProjectionOnto_apply, map_add,
        (Submodule.starProjection_apply_eq_zero_iff Wᗮ).mpr
          (by rw [Submodule.orthogonal_orthogonal]; exact u.ofLp.1.2),
        Submodule.starProjection_eq_self_iff.mpr u.ofLp.2.2, zero_add]
  right_inv x := by
    have : CompleteSpace W := hW.completeSpace_coe
    exact Submodule.starProjection_add_starProjection_orthogonal x
  map_add' x y := by
    change ((x.ofLp.1 : H) + (y.ofLp.1 : H)) + ((x.ofLp.2 : H) + (y.ofLp.2 : H)) = _
    exact add_add_add_comm (x.ofLp.1 : H) (y.ofLp.1 : H) (x.ofLp.2 : H) (y.ofLp.2 : H)
  map_smul' c x := by
    change (c • (x.ofLp.1 : H)) + (c • (x.ofLp.2 : H)) = _
    exact (smul_add c (x.ofLp.1 : H) (x.ofLp.2 : H)).symm
  norm_map' u := by
    change ‖(u.ofLp.1 : H) + (u.ofLp.2 : H)‖ = ‖u‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    have horth : ⟪(u.ofLp.1 : H), (u.ofLp.2 : H)⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal u.ofLp.1.2 u.ofLp.2.2
    have horth' : ⟪(u.ofLp.2 : H), (u.ofLp.1 : H)⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact horth
    rw [inner_add_left, inner_add_right, inner_add_right, horth, horth', add_zero, zero_add]
    rfl

/-- Evaluation formula for `orthDirectSumEquiv`. -/
@[simp] lemma orthDirectSumEquiv_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (W : Submodule ℝ H) (hW : IsClosed (W : Set H))
    (u : WithLp 2 (W × Wᗮ)) :
    orthDirectSumEquiv W hW u = (u.ofLp.1 : H) + (u.ofLp.2 : H) := rfl

/-- Continuity of the block-diagonal operator family `t ↦ prodOp (A₁ t) (A₂ t)`. -/
lemma continuousOn_prodOp {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {A₁ : ℝ → H₁ →L[ℝ] H₁} {A₂ : ℝ → H₂ →L[ℝ] H₂} {s : Set ℝ}
    (h₁ : ContinuousOn A₁ s) (h₂ : ContinuousOn A₂ s) :
    ContinuousOn (fun t ↦ prodOp (A₁ t) (A₂ t)) s := by
  let eProd := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
  have hc₁ : ContinuousOn (fun t ↦ (eProd.symm : H₁ × H₂ →L[ℝ] WithLp 2 (H₁ × H₂)) ∘L
      ContinuousLinearMap.inl ℝ H₁ H₂ ∘L A₁ t ∘L WithLp.fstL 2 ℝ H₁ H₂) s :=
    continuous_const.continuousOn.clm_comp
      (continuous_const.continuousOn.clm_comp (h₁.clm_comp continuous_const.continuousOn))
  have hc₂ : ContinuousOn (fun t ↦ (eProd.symm : H₁ × H₂ →L[ℝ] WithLp 2 (H₁ × H₂)) ∘L
      ContinuousLinearMap.inr ℝ H₁ H₂ ∘L A₂ t ∘L WithLp.sndL 2 ℝ H₁ H₂) s :=
    continuous_const.continuousOn.clm_comp
      (continuous_const.continuousOn.clm_comp (h₂.clm_comp continuous_const.continuousOn))
  exact (hc₁.add hc₂).congr fun t _ ↦ ContinuousLinearMap.ext fun x ↦ eProd.injective
    (Prod.ext (by simp [eProd, prodOp_apply]) (by simp [eProd, prodOp_apply]))

/-- `prodOp A₁ A₂` is Fredholm whenever both diagonal blocks `A₁`, `A₂` are Fredholm. -/
lemma isFredholm_prodOp {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {A₁ : H₁ →L[ℝ] H₁} {A₂ : H₂ →L[ℝ] H₂}
    (h₁ : A₁.IsFredholm) (h₂ : A₂.IsFredholm) :
    (prodOp A₁ A₂).IsFredholm := by
  let eProd := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
  exact (isFredholm_equiv_comp (f' := eProd.symm)).mpr ((h₁.prodMap h₂).comp_equiv eProd)

end SharedHelpers

section LemmaKernel

/-- Bilinear-form version of Lemma `lemmakernel`: if `Module.finrank ℝ (Q s).ker` is constant
along `[a, b]`, then `bilinSpectralFlow Q a b = 0`. -/
theorem bilinSpectralFlow_eq_zero_of_const_finrank_ker
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsHilbertable ℝ E]
    {Q : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn Q (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, (Q s).toBilinForm.IsSymm ∧ (Q s).IsFredholm)
    (hker : ∀ s₁ ∈ Set.Icc a b, ∀ s₂ ∈ Set.Icc a b,
      Module.finrank ℝ (Q s₁).ker = Module.finrank ℝ (Q s₂).ker) :
    ContinuousLinearMap.bilinSpectralFlow Q a b = 0 := by
  let H₀ := HilbertableModel ℝ E
  let e : H₀ ≃L[ℝ] E := (IsHilbertable.modelEquiv ℝ E).symm
  let L : ℝ → H₀ →L[ℝ] H₀ := fun s ↦ ((Q s).congrBilin e).rieszOp
  rw [bilinSpectralFlow_eq_spectralFlow e Q a b hab hcont hFred]
  refine spectralFlow_eq_zero_of_const_nullity (L := L) hab
    (continuousOn_rieszOp (continuousOn_congrBilin e hcont))
    (fun s hs ↦ ⟨(isSelfAdjoint_rieszOp_iff _).mpr ((isSymm_toBilinForm_congrBilin_iff e _).mpr
        (hFred s hs).1),
      (isFredholm_rieszOp_iff _).mpr ((isFredholm_congrBilin_iff e _).mpr (hFred s hs).2)⟩)
    fun s₁ hs₁ s₂ hs₂ ↦ ?_
  have hker_eq (s : ℝ) : Module.finrank ℝ (L s).ker = Module.finrank ℝ (Q s).ker := by
    dsimp only [L]
    rw [ker_rieszOp, ker_congrBilin, Submodule.comap_equiv_eq_map_symm e.toLinearEquiv]
    exact (e.symm.toLinearEquiv.submoduleMap (Q s).ker).finrank_eq.symm
  rw [hker_eq s₁, hker_eq s₂]
  exact hker s₁ hs₁ s₂ hs₂

end LemmaKernel

section ClosedPath

private theorem isCompactOperator_of_comp_finDim {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : G →L[ℝ] F) (A : E →L[ℝ] G) : IsCompactOperator (B ∘L A) := by
  have hfin : FiniteDimensional ℝ (LinearMap.range ((B ∘L A : E →L[ℝ] F) : E →ₗ[ℝ] F)) := by
    have hle : LinearMap.range ((B ∘L A : E →L[ℝ] F) : E →ₗ[ℝ] F) ≤
        LinearMap.range (B : G →ₗ[ℝ] F) := by
      rintro _ ⟨x, rfl⟩; exact ⟨A x, rfl⟩
    have : FiniteDimensional ℝ (LinearMap.range (B : G →ₗ[ℝ] F)) :=
      Module.Finite.range (B : G →ₗ[ℝ] F)
    exact Submodule.finiteDimensional_of_le hle
  exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hfin)

private theorem isCompactOperator_offDiag_bilin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (W : Submodule ℝ H) (hW_closed : IsClosed (W : Set H))
    [FiniteDimensional ℝ Wᗮ] (Φ : WithLp 2 (W × Wᗮ) ≃L[ℝ] H)
    (hΦ : ∀ z : WithLp 2 (W × Wᗮ), Φ z = (z.ofLp.1 : H) + (z.ofLp.2 : H))
    (B : H →L[ℝ] H →L[ℝ] ℝ) :
    IsCompactOperator
      (adjoint (Φ : WithLp 2 (W × Wᗮ) →L[ℝ] H) ∘L B.rieszOp ∘L (Φ : WithLp 2 (W × Wᗮ) →L[ℝ] H) -
        prodOp ((B.restrictBilin W).rieszOp) (0 : Wᗮ →L[ℝ] Wᗮ)) := by
  have : CompleteSpace W := hW_closed.completeSpace_coe
  have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
  let eProd := WithLp.prodContinuousLinearEquiv 2 ℝ W Wᗮ
  let B₁ : Wᗮ →L[ℝ] WithLp 2 (W × Wᗮ) :=
    (eProd.symm : W × Wᗮ →L[ℝ] WithLp 2 (W × Wᗮ)) ∘L ContinuousLinearMap.inr ℝ W Wᗮ
  let A₁ : WithLp 2 (W × Wᗮ) →L[ℝ] Wᗮ :=
    Wᗮ.orthogonalProjectionOnto ∘L B.rieszOp ∘L W.subtypeL ∘L WithLp.fstL 2 ℝ W Wᗮ
  let B₂ : Wᗮ →L[ℝ] WithLp 2 (W × Wᗮ) :=
    (eProd.symm : W × Wᗮ →L[ℝ] WithLp 2 (W × Wᗮ)) ∘L ContinuousLinearMap.inl ℝ W Wᗮ ∘L
      W.orthogonalProjectionOnto ∘L B.rieszOp ∘L Wᗮ.subtypeL
  let A₂ : WithLp 2 (W × Wᗮ) →L[ℝ] Wᗮ := WithLp.sndL 2 ℝ W Wᗮ
  let B₃ : Wᗮ →L[ℝ] WithLp 2 (W × Wᗮ) :=
    (eProd.symm : W × Wᗮ →L[ℝ] WithLp 2 (W × Wᗮ)) ∘L ContinuousLinearMap.inr ℝ W Wᗮ
  let A₃ : WithLp 2 (W × Wᗮ) →L[ℝ] Wᗮ :=
    Wᗮ.orthogonalProjectionOnto ∘L B.rieszOp ∘L Wᗮ.subtypeL ∘L WithLp.sndL 2 ℝ W Wᗮ
  have hK_eq :
      adjoint (Φ : WithLp 2 (W × Wᗮ) →L[ℝ] H) ∘L B.rieszOp ∘L (Φ : WithLp 2 (W × Wᗮ) →L[ℝ] H) -
        prodOp ((B.restrictBilin W).rieszOp) (0 : Wᗮ →L[ℝ] Wᗮ) =
      B₁ ∘L A₁ + B₂ ∘L A₂ + B₃ ∘L A₃ := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    have hLprod :
        ⟪(adjoint (Φ : WithLp 2 (W × Wᗮ) →L[ℝ] H) ∘L B.rieszOp ∘L
          (Φ : WithLp 2 (W × Wᗮ) →L[ℝ] H)) u, v⟫_ℝ =
        ⟪B.rieszOp (u.ofLp.1 : H), (v.ofLp.1 : H)⟫_ℝ +
        ⟪B.rieszOp (u.ofLp.1 : H), (v.ofLp.2 : H)⟫_ℝ +
        ⟪B.rieszOp (u.ofLp.2 : H), (v.ofLp.1 : H)⟫_ℝ +
        ⟪B.rieszOp (u.ofLp.2 : H), (v.ofLp.2 : H)⟫_ℝ := by
      simp only [comp_apply, adjoint_inner_left]
      change ⟪B.rieszOp (Φ u), Φ v⟫_ℝ = _
      rw [hΦ u, hΦ v, map_add, inner_add_left, inner_add_right, inner_add_right]; ring
    have hN : ⟪prodOp ((B.restrictBilin W).rieszOp) (0 : Wᗮ →L[ℝ] Wᗮ) u, v⟫_ℝ =
        ⟪B.rieszOp (u.ofLp.1 : H), (v.ofLp.1 : H)⟫_ℝ := by
      rw [WithLp.prod_inner_apply]
      change ⟪(B.restrictBilin W).rieszOp u.ofLp.1, v.ofLp.1⟫_ℝ +
          ⟪(0 : Wᗮ →L[ℝ] Wᗮ) u.ofLp.2, v.ofLp.2⟫_ℝ = _
      rw [zero_apply, inner_zero_left, add_zero, inner_rieszOp_left,
        restrictBilin_apply, ← inner_rieszOp_left]
    have h1 : ⟪(B₁ ∘L A₁) u, v⟫_ℝ = ⟪B.rieszOp (u.ofLp.1 : H), (v.ofLp.2 : H)⟫_ℝ := by
      change
        ⟪WithLp.toLp 2 ((0 : W), Wᗮ.orthogonalProjectionOnto (B.rieszOp (u.ofLp.1 : H))), v⟫_ℝ =
        _
      rw [WithLp.prod_inner_apply, inner_zero_left, zero_add, orthProj_inner_subtype]
    have h2 : ⟪(B₂ ∘L A₂) u, v⟫_ℝ = ⟪B.rieszOp (u.ofLp.2 : H), (v.ofLp.1 : H)⟫_ℝ := by
      change
        ⟪WithLp.toLp 2 (W.orthogonalProjectionOnto (B.rieszOp (u.ofLp.2 : H)), (0 : Wᗮ)), v⟫_ℝ =
        _
      rw [WithLp.prod_inner_apply, inner_zero_left, add_zero, orthProj_inner_subtype]
    have h3 : ⟪(B₃ ∘L A₃) u, v⟫_ℝ = ⟪B.rieszOp (u.ofLp.2 : H), (v.ofLp.2 : H)⟫_ℝ := by
      change
        ⟪WithLp.toLp 2 ((0 : W), Wᗮ.orthogonalProjectionOnto (B.rieszOp (u.ofLp.2 : H))), v⟫_ℝ =
        _
      rw [WithLp.prod_inner_apply, inner_zero_left, zero_add, orthProj_inner_subtype]
    simp only [sub_apply, add_apply, inner_sub_left, inner_add_left, hLprod, hN, h1, h2, h3]
    ring
  rw [hK_eq]
  exact ((isCompactOperator_of_comp_finDim B₁ A₁).add
    (isCompactOperator_of_comp_finDim B₂ A₂)).add
    (isCompactOperator_of_comp_finDim B₃ A₃)

/-- Hilbert-space form of Lemma `lemmaclosedpath`: for a closed (`Q a = Q b`) continuous path of
symmetric Fredholm bilinear forms on a Hilbert space `H` and a closed finite-codimensional subspace
`W ≤ H`, `Q` and `s ↦ (Q s).restrictBilin W` have the same Riesz-operator spectral flow. -/
lemma spectralFlow_restrictBilin_eq_of_closed_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : ℝ → H →L[ℝ] H →L[ℝ] ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn Q (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, (Q s).toBilinForm.IsSymm ∧ (Q s).IsFredholm)
    (hclosed : Q a = Q b)
    (W : Submodule ℝ H) (hW_closed : IsClosed (W : Set H)) [W.CoFG] :
    ContinuousLinearMap.spectralFlow (fun s ↦ (Q s).rieszOp) a b =
      ContinuousLinearMap.spectralFlow (fun s ↦ ((Q s).restrictBilin W).rieszOp) a b := by
  have : CompleteSpace W := hW_closed.completeSpace_coe
  have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
  have : FiniteDimensional ℝ Wᗮ := W.quotientEquivOrthogonal.toLinearEquiv.finiteDimensional
  let Φ : WithLp 2 (W × Wᗮ) ≃L[ℝ] H := (orthDirectSumEquiv W hW_closed).toContinuousLinearEquiv
  let L : ℝ → H →L[ℝ] H := fun s ↦ (Q s).rieszOp
  have hcontL : ContinuousOn L (Set.Icc a b) := continuousOn_rieszOp hcont
  have hFredL : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L s) ∧ (L s).IsFredholm := fun s hs ↦
    ⟨(isSelfAdjoint_rieszOp_iff _).mpr (hFred s hs).1,
     (isFredholm_rieszOp_iff _).mpr (hFred s hs).2⟩
  let L_prod : ℝ → WithLp 2 (W × Wᗮ) →L[ℝ] WithLp 2 (W × Wᗮ) := fun s ↦
    adjoint (Φ : WithLp 2 (W × Wᗮ) →L[ℝ] H) ∘L L s ∘L (Φ : WithLp 2 (W × Wᗮ) →L[ℝ] H)
  have hL_eq :
      ContinuousLinearMap.spectralFlow L_prod a b = ContinuousLinearMap.spectralFlow L a b :=
    spectralFlow_congr (L := L) (M := fun _ ↦ (Φ : WithLp 2 (W × Wᗮ) →L[ℝ] H))
      hab hcontL hFredL continuousOn_const fun _ _ ↦ ⟨Φ, rfl⟩
  let L_W : ℝ → W →L[ℝ] W := fun s ↦ ((Q s).restrictBilin W).rieszOp
  have hcontL_W : ContinuousOn L_W (Set.Icc a b) :=
    continuousOn_rieszOp (continuousOn_restrictBilin hcont W)
  have hFredL_W : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L_W s) ∧ (L_W s).IsFredholm := fun s hs ↦
    ⟨(isSelfAdjoint_rieszOp_iff _).mpr (isSymm_toBilinForm_restrictBilin (hFred s hs).1 W),
     (isFredholm_rieszOp_iff _).mpr ((hFred s hs).2.restrictBilin hW_closed)⟩
  let N : ℝ → WithLp 2 (W × Wᗮ) →L[ℝ] WithLp 2 (W × Wᗮ) := fun s ↦
    prodOp (L_W s) (0 : Wᗮ →L[ℝ] Wᗮ)
  have hcontN : ContinuousOn N (Set.Icc a b) :=
    continuousOn_prodOp hcontL_W continuous_const.continuousOn
  have hFredN : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (N s) ∧ (N s).IsFredholm := fun s hs ↦
    ⟨isSelfAdjoint_prodOp (hFredL_W s hs).1 (IsSelfAdjoint.zero _),
     isFredholm_prodOp (hFredL_W s hs).2 (isFredholm_of_finiteDimensional 0)⟩
  have hN_eq : ContinuousLinearMap.spectralFlow N a b =
      ContinuousLinearMap.spectralFlow L_W a b := by
    have hprod := spectralFlow_prod (L₁ := L_W) (L₂ := fun _ : ℝ ↦ (0 : Wᗮ →L[ℝ] Wᗮ))
      hab hcontL_W continuous_const.continuousOn hFredL_W
      (fun _ _ ↦ ⟨IsSelfAdjoint.zero _, isFredholm_of_finiteDimensional 0⟩)
    have h0 := spectralFlow_eq_zero_of_const_nullity (L := fun _ : ℝ ↦ (0 : Wᗮ →L[ℝ] Wᗮ))
      hab continuous_const.continuousOn
      (fun _ _ ↦ ⟨IsSelfAdjoint.zero _, isFredholm_of_finiteDimensional 0⟩) fun _ _ _ _ ↦ rfl
    change ContinuousLinearMap.spectralFlow N a b =
      ContinuousLinearMap.spectralFlow L_W a b +
        ContinuousLinearMap.spectralFlow (fun _ : ℝ ↦ (0 : Wᗮ →L[ℝ] Wᗮ)) a b at hprod
    rw [hprod, h0, add_zero]
  let K : ℝ → WithLp 2 (W × Wᗮ) →L[ℝ] WithLp 2 (W × Wᗮ) := fun s ↦ L_prod s - N s
  have hcontL_prod : ContinuousOn L_prod (Set.Icc a b) :=
    continuous_const.continuousOn.clm_comp (hcontL.clm_comp continuous_const.continuousOn)
  have hcontK : ContinuousOn K (Set.Icc a b) := hcontL_prod.sub hcontN
  have hK_sa (s : ℝ) (hs : s ∈ Set.Icc a b) : IsSelfAdjoint (K s) := by
    have hLp_sa : IsSelfAdjoint (L_prod s) := by
      rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, comp_assoc, (hFredL s hs).1.adjoint_eq,
        adjoint_adjoint]
    exact hLp_sa.sub (hFredN s hs).1
  have hK_comp (s : ℝ) : IsCompactOperator (K s) :=
    isCompactOperator_offDiag_bilin W hW_closed Φ (fun _ ↦ rfl) (Q s)
  have hLab : L a = L b := by dsimp only [L]; rw [hclosed]
  have hNab : N a = N b := by dsimp only [N, L_W]; rw [hclosed]
  have hKab : K a = K b := by dsimp only [K, L_prod]; rw [hLab, hNab]
  have hsum_eq := spectralFlow_add_compact_of_eq_endpoints (L := N) (K := K) hab hcontN hFredN
    hcontK (fun s hs ↦ ⟨hK_sa s hs, hK_comp s⟩) (Or.inl ⟨hNab, hKab⟩)
  have hNK_eq : ContinuousLinearMap.spectralFlow (fun s ↦ N s + K s) a b =
      ContinuousLinearMap.spectralFlow L_prod a b :=
    spectralFlow_congr_eqOn (L₁ := fun s ↦ N s + K s) (L₂ := L_prod) fun s _ ↦ by
      dsimp only [K]; abel
  calc ContinuousLinearMap.spectralFlow L a b
      = ContinuousLinearMap.spectralFlow L_prod a b := hL_eq.symm
    _ = ContinuousLinearMap.spectralFlow (fun s ↦ N s + K s) a b := hNK_eq.symm
    _ = ContinuousLinearMap.spectralFlow N a b := hsum_eq
    _ = ContinuousLinearMap.spectralFlow L_W a b := hN_eq

/-- Lemma `lemmaclosedpath`: if `Q` is a closed (`Q a = Q b`) continuous path of symmetric
Fredholm bilinear forms on a real Hilbertable space `E` and `V ≤ E` is a closed
finite-codimensional subspace, then `Q` and its restriction `s ↦ (Q s).restrictBilin V` have the
same spectral flow on `[a, b]`. -/
theorem spectralFlow_restrictBilin_eq_of_closed
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsHilbertable ℝ E]
    {Q : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn Q (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, (Q s).toBilinForm.IsSymm ∧ (Q s).IsFredholm)
    (hclosed : Q a = Q b)
    (V : Submodule ℝ E) (hV_closed : IsClosed (V : Set E)) (hV_cofg : V.CoFG) :
    ContinuousLinearMap.bilinSpectralFlow Q a b =
      ContinuousLinearMap.bilinSpectralFlow (fun s ↦ (Q s).restrictBilin V) a b := by
  have : V.CoFG := hV_cofg
  have : IsHilbertable ℝ V := IsHilbertable.submodule hV_closed
  let H₀ := HilbertableModel ℝ E
  let e : H₀ ≃L[ℝ] E := (IsHilbertable.modelEquiv ℝ E).symm
  let Q_H : ℝ → H₀ →L[ℝ] H₀ →L[ℝ] ℝ := fun s ↦ (Q s).congrBilin e
  let W : Submodule ℝ H₀ := V.map (e.symm : E →ₗ[ℝ] H₀)
  have hW_closed : IsClosed (W : Set H₀) := by
    rw [Submodule.map_coe]; exact e.symm.toHomeomorph.isClosed_image.mpr hV_closed
  have : CompleteSpace W := hW_closed.completeSpace_coe
  have hW_cofg : W.CoFG := by
    have : Module.Finite ℝ (E ⧸ V) := hV_cofg
    exact (Submodule.Quotient.equiv V W e.symm.toLinearEquiv rfl).finiteDimensional
  have : FiniteDimensional ℝ Wᗮ := W.quotientEquivOrthogonal.toLinearEquiv.finiteDimensional
  have hcont_H : ContinuousOn Q_H (Set.Icc a b) := continuousOn_congrBilin e hcont
  have hFred_H : ∀ s ∈ Set.Icc a b, (Q_H s).toBilinForm.IsSymm ∧ (Q_H s).IsFredholm := fun s hs ↦
    ⟨(isSymm_toBilinForm_congrBilin_iff e _).mpr (hFred s hs).1,
     (isFredholm_congrBilin_iff e _).mpr (hFred s hs).2⟩
  have hclosed_H : Q_H a = Q_H b := by simp [Q_H, hclosed]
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
  exact spectralFlow_restrictBilin_eq_of_closed_hilbert hab hcont_H hFred_H hclosed_H W hW_closed

end ClosedPath

end Papers.arxiv_2410_06930

end
