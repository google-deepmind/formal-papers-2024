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
public import Mathlib.Analysis.Normed.Group.Quotient
public import TauCeti.Geometry.Symplectic.LinearReduction

import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Papers.arxiv_2410_06930.Preliminaries

/-!
# Symplectic Reduction on Hilbertable Spaces

Formalizes the first part of Section 4.2 of Henrique Vitório, *The Spectral Flow of a Restriction
to a Subspace and the Maslov Indices in a Symplectic Reduction* (`arXiv:2410.06930`):

* Continuous strongly non-degenerate symplectic form `reducedSymplecticForm` on the canonical
  symplectic reduction `ω.toSymplecticForm.ReducedSpace W = W ⧸ ker(ω|_{W×W})` of a closed
  finite-codimensional coisotropic subspace `W ≤ E`.
* Openness of the reduction locus `reductionDomain ω W := {L | Disjoint L (W^{⊥_ω})}` in
  `HilbertableLagrangianGrassmannian ω`.
* Subspace identities `sup_eq_top_of_disjoint_orthogonal` (`W ⊔ L = ⊤`) and
  `orthogonal_inf_subspace_eq_sup_orthogonal` (`(L ⊓ W)^{⊥_ω} = L ⊔ W^{⊥_ω}`).
* Lagrangian reduction map `reductionLag : reductionDomain ω W → HilbertableLagrangianGrassmannian`
  sending `L` to `q(L ∩ W)`.

## Main declarations

* `isClosed_ker_restrict`, `separableSpace_reducedSpace`: closedness of the radical and
  separability of the reduced space.
* `reducedSymplecticForm`, `reducedSymplecticForm_mk`, `toSymplecticForm_reducedSymplecticForm`:
  continuous symplectic form on `ω.toSymplecticForm.ReducedSpace W`.
* `reductionDomain`, `isOpen_reductionDomain`: open reduction locus `{L | Disjoint L (W^{⊥_ω})}`.
* `sup_eq_top_of_disjoint_orthogonal`, `orthogonal_inf_subspace_eq_sup_orthogonal`:
  codimension and double-orthogonal identities on `reductionDomain ω W`.
* `reductionLagSubmodule`, `isLagrangian_reductionLagSubmodule`, `reductionLag`,
  `coe_reductionLag`: Lagrangian reduction map `L ↦ q(L ∩ W)`.

## Source correspondence

Formalizes `Spectralflow_Maslovreduction.tex` (`sectionreduction`):
* Symplectic reduction `(W/W^{⊥_ω}, ω̄)` and open locus `𝒪`: `reducedSymplecticForm`,
  `reductionDomain`, `isOpen_reductionDomain`.
* Reduction of Lagrangians (`lemmareduction`): `reductionLagSubmodule`,
  `isLagrangian_reductionLagSubmodule`, `reductionLag`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2410_06930

open Module Submodule Topology TopologicalSpace ContinuousLinearMap SpectralFlow
open HilbertableLagrangianGrassmannian
open scoped InnerProductSpace

universe u

section ReductionSpace

private lemma eq_orthogonal_of_isLag {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : TauCeti.SymplecticForm V} {L : Submodule ℝ V} (hL : ω.IsLagrangian L) :
    ω.orthogonal L = L :=
  le_antisymm (TauCeti.SymplecticForm.isCoisotropic_iff_le.mp hL.isCoisotropic)
    (TauCeti.SymplecticForm.isIsotropic_iff_le.mp hL.isIsotropic)

private lemma isLag_iff_eq_orthogonal {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : TauCeti.SymplecticForm V} {L : Submodule ℝ V} :
    ω.IsLagrangian L ↔ ω.orthogonal L = L :=
  ⟨eq_orthogonal_of_isLag, fun h ↦ TauCeti.SymplecticForm.isLagrangian_iff.mpr
    ⟨TauCeti.SymplecticForm.isIsotropic_iff_le.mpr h.symm.le,
     TauCeti.SymplecticForm.isCoisotropic_iff_le.mpr h.le⟩⟩

private lemma orthogonal_symp_eq_toBilinForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : ContinuousSymplecticForm E) (S : Submodule ℝ E) :
    ω.toSymplecticForm.orthogonal S = ω.toContinuousBilin.toBilinForm.orthogonal S := by
  ext x
  simp only [TauCeti.SymplecticForm.mem_orthogonal_iff, LinearMap.BilinForm.mem_orthogonal_iff,
    ContinuousSymplecticForm.coe_toSymplecticForm, ContinuousSymplecticForm.coe_apply,
    toBilinForm_apply]

/-- For any submodule `W` of a normed space `(E, ω)`, the kernel of the restriction of `ω` to `W`
is closed in `W`. -/
lemma isClosed_ker_restrict {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E) :
    IsClosed ((LinearMap.ker (ω.toSymplecticForm.toBilinForm.restrict W)) : Set W) := by
  have heq : ((LinearMap.ker (ω.toSymplecticForm.toBilinForm.restrict W)) : Set W) =
      Subtype.val ⁻¹' (ω.toSymplecticForm.orthogonal W : Set E) := by
    ext ⟨u, hu⟩
    exact TauCeti.SymplecticForm.mem_ker_restrict_iff ω.toSymplecticForm W
  rw [heq]
  exact (ω.isClosed_orthogonal W).preimage continuous_subtype_val

/-- Scoped closedness instance for the radical of `ω` restricted to `W`. -/
scoped instance instIsClosedKerRestrict {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E) :
    IsClosed ((LinearMap.ker (ω.toSymplecticForm.toBilinForm.restrict W)) : Set W) :=
  isClosed_ker_restrict ω W

/-- Scoped completeness instance for closed submodules of a complete normed space. -/
scoped instance instCompleteSpaceOfIsClosed {E : Type u} [NormedAddCommGroup E] [Module ℝ E]
    [CompleteSpace E] (W : Submodule ℝ E) [hW : IsClosed (W : Set E)] : CompleteSpace W :=
  hW.completeSpace_coe

/-- Continuous quotient map `W →L[ℝ] ω.toSymplecticForm.ReducedSpace W`. -/
def reductionQuotCLM {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E) :
    W →L[ℝ] ω.toSymplecticForm.ReducedSpace W :=
  (LinearMap.ker (ω.toSymplecticForm.toBilinForm.restrict W)).mkQL

@[simp, grind =] theorem reductionQuotCLM_apply {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E) (u : W) :
    reductionQuotCLM ω W u = Submodule.Quotient.mk u := rfl

/-- Separability of the reduced space when `E` is separable. -/
theorem separableSpace_reducedSpace {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeparableSpace E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E) :
    SeparableSpace (ω.toSymplecticForm.ReducedSpace W) :=
  (Submodule.isQuotientMap_mkQL _).separableSpace

/-- Under coisotropicity `W^{⊥_ω} ≤ W`, the radical `ker (ω|_{W×W})` maps onto `W^{⊥_ω}`. -/
lemma map_subtype_ker_restrict_of_isCoisotropic {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ω : ContinuousSymplecticForm E) {W : Submodule ℝ E}
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) :
    (LinearMap.ker (ω.toSymplecticForm.toBilinForm.restrict W)).map W.subtype =
      ω.toSymplecticForm.orthogonal W := by
  rw [TauCeti.SymplecticForm.map_subtype_ker_restrict,
    inf_eq_right.mpr (TauCeti.SymplecticForm.isCoisotropic_iff_le.mp hW_coiso)]

/-- Symplectic orthogonal `ω.toSymplecticForm.orthogonal W` is finite-dimensional for any closed
`CoFG` subspace `W` of a Hilbertable space. -/
lemma finiteDimensional_orthogonal_symplectic {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) {W : Submodule ℝ E}
    (hW_cl : IsClosed (W : Set E)) [W.CoFG] :
    FiniteDimensional ℝ ↥(ω.toSymplecticForm.orthogonal W) := by
  rw [orthogonal_symp_eq_toBilinForm]
  exact ω.isInvertible.isFredholm.finiteDimensional_orthogonal (Or.inr ω.skew_symm) hW_cl

/-- The kernel `ker (ω|_{W×W})` is finite-dimensional for any closed `CoFG` coisotropic `W`. -/
lemma finiteDimensional_ker_restrict {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) {W : Submodule ℝ E}
    (hW_cl : IsClosed (W : Set E)) [W.CoFG] (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) :
    FiniteDimensional ℝ ↥(LinearMap.ker (ω.toSymplecticForm.toBilinForm.restrict W)) := by
  have : FiniteDimensional ℝ ↥(ω.toSymplecticForm.orthogonal W) :=
    finiteDimensional_orthogonal_symplectic ω hW_cl
  rw [← map_subtype_ker_restrict_of_isCoisotropic ω hW_coiso] at this
  let K := LinearMap.ker (ω.toSymplecticForm.toBilinForm.restrict W)
  exact (K.equivMapOfInjective W.subtype (Submodule.injective_subtype W)).symm.finiteDimensional

/-- Double symplectic orthogonal `(U^{⊥_ω})^{⊥_ω} = U` for finite-dimensional or closed `CoFG`
subspaces `U` of a Hilbertable space. -/
lemma orthogonal_orthogonal_symplectic {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) {U : Submodule ℝ E}
    (hU : FiniteDimensional ℝ U ∨ IsClosed (U : Set E) ∧ U.CoFG) :
    ω.toSymplecticForm.orthogonal (ω.toSymplecticForm.orthogonal U) = U := by
  rw [orthogonal_symp_eq_toBilinForm, orthogonal_symp_eq_toBilinForm,
    orthogonal_orthogonal_toBilinForm ω.isInvertible.isFredholm (Or.inr ω.skew_symm) hU]
  have hker : ω.toContinuousBilin.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr ω.isInvertible.injective
  rw [hker, sup_bot_eq]

private lemma cofg_map_subtype_red {X : Type*} [AddCommGroup X] [Module ℝ X]
    {M : Submodule ℝ X} (hM : M.CoFG) {N : Submodule ℝ M} (hN : N.CoFG) :
    (N.map M.subtype).CoFG := by
  have : Module.Finite ℝ (X ⧸ M) := hM
  have : Module.Finite ℝ (M ⧸ N) := hN
  set L : Submodule ℝ X := N.map M.subtype
  set K : Submodule ℝ (X ⧸ L) := M.map L.mkQ
  let φ : (M ⧸ N) →ₗ[ℝ] K :=
    LinearMap.codRestrict K (N.liftQ (L.mkQ ∘ₗ M.subtype) fun u hu ↦ by
      change L.mkQ (u : X) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_map_of_mem hu) (fun q ↦ by
        obtain ⟨m, rfl⟩ := N.mkQ_surjective q
        exact ⟨m.1, m.2, rfl⟩)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨_, ⟨x, hxM, rfl⟩⟩; exact ⟨N.mkQ ⟨x, hxM⟩, Subtype.ext rfl⟩
  have : Module.Finite ℝ K := Module.Finite.of_surjective φ hφ_surj
  have : Module.Finite ℝ ((X ⧸ L) ⧸ K) :=
    Module.Finite.equiv
      (Submodule.quotientQuotientEquivQuotient L M (Submodule.map_subtype_le M N)).symm
  exact Module.Finite.of_submodule_quotient K

/-- Bounded alternating bilinear form on `ω.toSymplecticForm.ReducedSpace W` induced by `ω`. -/
def reducedBilinForm {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E) :
    ω.toSymplecticForm.ReducedSpace W →L[ℝ] ω.toSymplecticForm.ReducedSpace W →L[ℝ] ℝ :=
  let ω_red := ω.toSymplecticForm.reduction W
  let K_W := LinearMap.ker (ω.toSymplecticForm.toBilinForm.restrict W)
  LinearMap.mkContinuous₂ ω_red.toBilinForm ‖ω.toContinuousBilin‖ fun x y ↦ by
    change |ω_red x y| ≤ ‖ω.toContinuousBilin‖ * ‖x‖ * ‖y‖
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hmul_cont : Continuous fun p : ℝ × ℝ ↦ ‖ω.toContinuousBilin‖ * p.1 * p.2 := by fun_prop
    have hlim := ((Metric.nhds_basis_ball.prod_nhds Metric.nhds_basis_ball).tendsto_iff
      Metric.nhds_basis_ball).mp (hmul_cont.tendsto (‖x‖, ‖y‖)) ε hε
    simp only [Set.mem_prod, Metric.mem_ball, and_imp, Prod.forall, Prod.exists] at hlim
    obtain ⟨δ₁, δ₂, ⟨hδ₁, hδ₂⟩, hbound⟩ := hlim
    obtain ⟨u, rfl, hu⟩ := Submodule.Quotient.norm_mk_lt x hδ₁
    obtain ⟨v, rfl, hv⟩ := Submodule.Quotient.norm_mk_lt y hδ₂
    simp only [Real.dist_eq, abs_sub_lt_iff] at hbound
    have hle_u : ‖(Submodule.Quotient.mk u : ω.toSymplecticForm.ReducedSpace W)‖ ≤ ‖u‖ :=
      Submodule.Quotient.norm_mk_le K_W u
    have hle_v : ‖(Submodule.Quotient.mk v : ω.toSymplecticForm.ReducedSpace W)‖ ≤ ‖v‖ :=
      Submodule.Quotient.norm_mk_le K_W v
    have hxy := hbound ‖u‖ ‖v‖ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have hω_le : |ω (u : E) (v : E)| ≤ ‖ω.toContinuousBilin‖ * ‖u‖ * ‖v‖ := by
      calc |ω.toContinuousBilin (u : E) (v : E)|
        _ ≤ ‖ω.toContinuousBilin (u : E)‖ * ‖(v : E)‖ :=
            (ω.toContinuousBilin (u : E)).le_opNorm _
        _ ≤ (‖ω.toContinuousBilin‖ * ‖(u : E)‖) * ‖(v : E)‖ :=
            mul_le_mul_of_nonneg_right (ω.toContinuousBilin.le_opNorm _) (norm_nonneg _)
        _ = ‖ω.toContinuousBilin‖ * ‖u‖ * ‖v‖ := by rw [norm_coe, norm_coe]
    change |ω_red (Submodule.Quotient.mk u) (Submodule.Quotient.mk v)| ≤
      ‖ω.toContinuousBilin‖ * ‖(Submodule.Quotient.mk u : ω.toSymplecticForm.ReducedSpace W)‖ *
        ‖(Submodule.Quotient.mk v : ω.toSymplecticForm.ReducedSpace W)‖ + ε
    rw [TauCeti.SymplecticForm.reduction_mk]
    change |ω (u : E) (v : E)| ≤ _
    linarith

/-- The continuous strongly non-degenerate symplectic form `ω̄` on the symplectic reduction
`ω.toSymplecticForm.ReducedSpace W = W ⧸ ker(ω|_{W×W})` of a closed finite-codimensional
coisotropic subspace `W ≤ E`. -/
def reducedSymplecticForm {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E)
    (W : Submodule ℝ E) (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) :
    ContinuousSymplecticForm (ω.toSymplecticForm.ReducedSpace W) where
  toContinuousBilin := reducedBilinForm ω W
  skew_symm x y := by
    rcases Submodule.Quotient.mk_surjective _ x with ⟨u, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ y with ⟨v, rfl⟩
    change ω.toSymplecticForm.reduction W (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      -ω.toSymplecticForm.reduction W (Submodule.Quotient.mk v) (Submodule.Quotient.mk u)
    rw [TauCeti.SymplecticForm.reduction_mk, TauCeti.SymplecticForm.reduction_mk]
    exact ω.skew_symm u.1 v.1
  isInvertible := by
    let K_W : Submodule ℝ W := LinearMap.ker (ω.toSymplecticForm.toBilinForm.restrict W)
    have : W.CoFG := hW_cofg
    have : IsClosed (W : Set E) := hW_cl
    have : IsHilbertable ℝ W := IsHilbertable.submodule hW_cl
    have : FiniteDimensional ℝ K_W := finiteDimensional_ker_restrict ω hW_cl hW_coiso
    let eW := IsHilbertable.modelEquiv ℝ W
    let MW := HilbertableModel ℝ W
    let K' : Submodule ℝ MW := K_W.map (eW : W →ₗ[ℝ] MW)
    have : FiniteDimensional ℝ K' := Module.Finite.map K_W (eW : W →ₗ[ℝ] MW)
    have hK'_cl : IsClosed (K' : Set MW) := Submodule.isClosed_of_finiteDimensional K'
    have : CompleteSpace K' := hK'_cl.completeSpace_coe
    let M : Submodule ℝ W := K'ᗮ.comap (eW : W →ₗ[ℝ] MW)
    have hM_cl : IsClosed (M : Set W) := K'.isClosed_orthogonal.preimage eW.continuous
    have hKM_compl : IsCompl K_W M := by
      have hmap : M.map (eW : W →ₗ[ℝ] MW) = K'ᗮ :=
        Submodule.map_comap_eq_of_surjective eW.surjective _
      have hc := K'.isCompl_orthogonal
      rw [← hmap] at hc
      have hc' := Submodule.isCompl_map eW.symm.toLinearEquiv hc
      have h1 : K'.map (eW.symm : MW →ₗ[ℝ] W) = K_W := by ext x; simp [K']
      have h2 : (M.map (eW : W →ₗ[ℝ] MW)).map (eW.symm : MW →ₗ[ℝ] W) = M := by ext x; simp
      change IsCompl (K'.map (eW.symm : MW →ₗ[ℝ] W))
        ((M.map (eW : W →ₗ[ℝ] MW)).map (eW.symm : MW →ₗ[ℝ] W)) at hc'
      rwa [h1, h2] at hc'
    have hK_cl : IsClosed (K_W : Set W) := isClosed_ker_restrict ω W
    have hTop : K_W.IsTopCompl M := Submodule.IsCompl.isTopCompl_of_isClosed hKM_compl hK_cl hM_cl
    let eM : (ω.toSymplecticForm.ReducedSpace W) ≃L[ℝ] M :=
      K_W.quotientEquivOfIsTopCompl M hTop
    have hM_cofg : M.CoFG :=
      (Submodule.quotientEquivOfIsCompl M K_W hKM_compl.symm).symm.finiteDimensional
    let M' : Submodule ℝ E := M.map W.subtype
    have hM'_cl : IsClosed (M' : Set E) := by
      rw [Submodule.map_coe]; exact hW_cl.isClosedEmbedding_subtypeVal.isClosedMap _ hM_cl
    have hM'_cofg : M'.CoFG := cofg_map_subtype_red hW_cofg hM_cofg
    let eMM' : M ≃L[ℝ] M' := ContinuousLinearEquiv.ofBijective
      ((W.subtypeL ∘L M.subtypeL).codRestrict M' fun u ↦ ⟨u.1, u.2, rfl⟩)
      (LinearMap.ker_eq_bot.mpr fun u v huv ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : M' ↦ (z : E)) huv)))
      (LinearMap.range_eq_top.mpr fun ⟨x, hx⟩ ↦ by
        obtain ⟨u, huM, hux⟩ := Submodule.mem_map.mp hx
        exact ⟨⟨u, huM⟩, Subtype.ext hux⟩)
    have hFred_M' : (ω.toContinuousBilin.restrictBilin M').IsFredholm :=
      have : M'.CoFG := hM'_cofg
      ω.isInvertible.isFredholm.restrictBilin hM'_cl
    have heq : (reducedBilinForm ω W).congrBilin (eMM'.symm.trans eM.symm) =
        ω.toContinuousBilin.restrictBilin M' := by
      ext u v
      change reducedBilinForm ω W (eM.symm (eMM'.symm u)) (eM.symm (eMM'.symm v)) = ω u.1 v.1
      have hmk (z : M') : eM.symm (eMM'.symm z) = Submodule.Quotient.mk (eMM'.symm z).1 := rfl
      rw [hmk u, hmk v]
      change ω.toSymplecticForm.reduction W (Submodule.Quotient.mk _) (Submodule.Quotient.mk _) = _
      rw [TauCeti.SymplecticForm.reduction_mk]
      have hval (z : M') : ((eMM'.symm z).1 : E) = (z : E) :=
        congrArg Subtype.val (eMM'.apply_symm_apply z)
      rw [hval u, hval v]; rfl
    have hFred_red : (reducedBilinForm ω W).IsFredholm := by
      rw [← isFredholm_congrBilin_iff (eMM'.symm.trans eM.symm) (reducedBilinForm ω W), heq]
      exact hFred_M'
    have hskew_red : ∀ x y : ω.toSymplecticForm.ReducedSpace W,
        reducedBilinForm ω W x y = -reducedBilinForm ω W y x := fun x y ↦ by
      rcases Submodule.Quotient.mk_surjective _ x with ⟨u, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ y with ⟨v, rfl⟩
      change ω.toSymplecticForm.reduction W (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
        -ω.toSymplecticForm.reduction W (Submodule.Quotient.mk v) (Submodule.Quotient.mk u)
      rw [TauCeti.SymplecticForm.reduction_mk, TauCeti.SymplecticForm.reduction_mk]
      exact ω.skew_symm u.1 v.1
    have hker_red : (reducedBilinForm ω W).ker = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro x hx
      rcases Submodule.Quotient.mk_surjective _ x with ⟨u, rfl⟩
      refine (ω.toSymplecticForm.reduction W).nondegenerate.1 (Submodule.Quotient.mk u) fun y ↦ ?_
      rcases Submodule.Quotient.mk_surjective _ y with ⟨v, rfl⟩
      exact DFunLike.congr_fun hx (Submodule.Quotient.mk v)
    exact hFred_red.isInvertible_of_ker_eq_bot (Or.inr hskew_red) hker_red

@[simp, grind =] theorem reducedSymplecticForm_toContinuousBilin_mk {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [IsHilbertable ℝ E]
    (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E) (hW_cl : IsClosed (W : Set E))
    (hW_cofg : W.CoFG) (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) (u v : W) :
    (reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso).toContinuousBilin
        (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      ω.toContinuousBilin u.1 v.1 := by
  change (ω.toSymplecticForm.reduction W) (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) = _
  rw [TauCeti.SymplecticForm.reduction_mk]; rfl

theorem reducedSymplecticForm_mk {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E)
    (W : Submodule ℝ E) (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) (u v : W) :
    reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso
        (reductionQuotCLM ω W u) (reductionQuotCLM ω W v) =
      ω u.1 v.1 :=
  reducedSymplecticForm_toContinuousBilin_mk ω W hW_cl hW_cofg hW_coiso u v

theorem toSymplecticForm_reducedSymplecticForm {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E)
    (W : Submodule ℝ E) (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) :
    (reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso).toSymplecticForm =
      ω.toSymplecticForm.reduction W := by
  apply TauCeti.SymplecticForm.toBilinForm_injective
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨u, rfl⟩
  rcases Submodule.Quotient.mk_surjective _ y with ⟨v, rfl⟩
  change (reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso)
      (reductionQuotCLM ω W u) (reductionQuotCLM ω W v) =
    (ω.toSymplecticForm.reduction W) (Submodule.Quotient.mk u) (Submodule.Quotient.mk v)
  rw [reducedSymplecticForm_mk, TauCeti.SymplecticForm.reduction_mk]; rfl

end ReductionSpace

section OpenDomainAndLagrangians

/-- The reduction locus `𝒪 = {L ∈ Λ(H) | L ∩ W^{⊥_ω} = {0}}` in
`HilbertableLagrangianGrassmannian ω`. -/
def reductionDomain {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E) :
    Set (HilbertableLagrangianGrassmannian ω) :=
  {L | Disjoint L.1 (ω.toSymplecticForm.orthogonal W)}

@[simp, grind =] theorem mem_reductionDomain_iff {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (L : HilbertableLagrangianGrassmannian ω) :
    L ∈ reductionDomain ω W ↔ Disjoint L.1 (ω.toSymplecticForm.orthogonal W) :=
  Iff.rfl

/-- `reductionDomain ω W` is an open subset of `HilbertableLagrangianGrassmannian ω`. -/
theorem isOpen_reductionDomain {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) {W : Submodule ℝ E}
    (hW_cl : IsClosed (W : Set E)) [W.CoFG] :
    IsOpen (reductionDomain ω W) := by
  let e := IsHilbertable.modelEquiv ℝ E
  let M := HilbertableModel ℝ E
  let U : Submodule ℝ E := ω.toSymplecticForm.orthogonal W
  have : FiniteDimensional ℝ U := finiteDimensional_orthogonal_symplectic ω hW_cl
  let U' : Submodule ℝ M := U.map (e : E →ₗ[ℝ] M)
  have : FiniteDimensional ℝ U' := Module.Finite.map U (e : E →ₗ[ℝ] M)
  have : IsClosed (U' : Set M) := Submodule.isClosed_of_finiteDimensional U'
  have : CompleteSpace U' := FiniteDimensional.completeSpace ℝ U'
  let S_op : (M →L[ℝ] M) → (U' →L[ℝ] U') := fun P ↦
    U'.orthogonalProjectionOnto ∘L (1 - P) ∘L U'.subtypeL
  have hS_cont : Continuous S_op := by fun_prop
  have hproj_cont : Continuous fun L : HilbertableLagrangianGrassmannian ω ↦
      (L.1.map (e : E →ₗ[ℝ] M)).starProjection :=
    isEmbedding_starProjection.continuous
  have hiff (L : HilbertableLagrangianGrassmannian ω) :
      Disjoint L.1 U ↔ (S_op (L.1.map (e : E →ₗ[ℝ] M)).starProjection).IsInvertible := by
    let L' : Submodule ℝ M := L.1.map (e : E →ₗ[ℝ] M)
    have hL'_cl : IsClosed (L' : Set M) := by
      rw [Submodule.map_coe]; exact e.toHomeomorph.isClosed_image.mpr L.instIsClosedVal
    have : CompleteSpace L' := hL'_cl.completeSpace_coe
    refine ⟨fun hDisj ↦ ?_, fun hInv ↦ ?_⟩
    · have hinj : Function.Injective (S_op L'.starProjection) :=
        (injective_iff_map_eq_zero _).mpr fun u hu ↦ by
          have h0 : ⟪S_op L'.starProjection u, u⟫_ℝ = 0 := by rw [hu, inner_zero_left]
          have hL0 : ⟪L'ᗮ.starProjection (u : M), (u : M)⟫_ℝ = 0 := by
            have hdecomp : (u : M) = L'.starProjection (u : M) + L'ᗮ.starProjection (u : M) :=
              (Submodule.starProjection_add_starProjection_orthogonal (K := L') (u : M)).symm
            have hsub : L'ᗮ.starProjection (u : M) = (1 - L'.starProjection) (u : M) := by
              rw [sub_apply, one_apply_eq_self]
              exact eq_sub_of_add_eq' hdecomp.symm
            have hU0 : ⟪U'.starProjection (L'ᗮ.starProjection (u : M)), (u : M)⟫_ℝ = 0 := by
              rw [hsub]; exact h0
            have hU_decomp : L'ᗮ.starProjection (u : M) =
                U'.starProjection (L'ᗮ.starProjection (u : M)) +
                  U'ᗮ.starProjection (L'ᗮ.starProjection (u : M)) :=
              (Submodule.starProjection_add_starProjection_orthogonal (K := U') _).symm
            have horth : ⟪U'ᗮ.starProjection (L'ᗮ.starProjection (u : M)), (u : M)⟫_ℝ = 0 := by
              rw [real_inner_comm]
              exact Submodule.inner_right_of_mem_orthogonal u.2 (U'ᗮ.starProjection_apply_mem _)
            conv_lhs => rw [hU_decomp, inner_add_left, hU0, horth, add_zero]
          have hnorm : ‖L'ᗮ.starProjection (u : M)‖ ^ 2 = 0 := by
            rw [← real_inner_self_eq_norm_sq]
            have hdecomp : (u : M) = L'.starProjection (u : M) + L'ᗮ.starProjection (u : M) :=
              (Submodule.starProjection_add_starProjection_orthogonal (K := L') (u : M)).symm
            have horth : ⟪L'ᗮ.starProjection (u : M), L'.starProjection (u : M)⟫_ℝ = 0 := by
              rw [real_inner_comm]
              exact Submodule.inner_right_of_mem_orthogonal (L'.starProjection_apply_mem _)
                (L'ᗮ.starProjection_apply_mem _)
            have hsum := congrArg (fun z ↦ ⟪L'ᗮ.starProjection (u : M), z⟫_ℝ) hdecomp
            rw [inner_add_right, horth, zero_add, hL0] at hsum
            exact hsum.symm
          have hperp0 : L'ᗮ.starProjection (u : M) = 0 :=
            norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
          have hu_L' : (u : M) ∈ L' := by
            have h1 := Submodule.starProjection_add_starProjection_orthogonal (K := L') (u : M)
            rw [hperp0, add_zero] at h1
            rw [← h1]; exact L'.starProjection_apply_mem _
          obtain ⟨x, hxL, hxe⟩ := Submodule.mem_map.mp hu_L'
          obtain ⟨y, hyU, hye⟩ := Submodule.mem_map.mp u.2
          have hxy : x = y := e.injective (hxe.trans hye.symm)
          have hx0 : x = 0 := hDisj.le_bot ⟨hxL, hxy ▸ hyU⟩
          exact Subtype.ext (by simp [← hxe, hx0])
      let lin : U' →ₗ[ℝ] U' := S_op L'.starProjection
      have hsurj : Function.Surjective lin :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
      exact ⟨(LinearEquiv.ofBijective lin ⟨hinj, hsurj⟩).toContinuousLinearEquiv, by ext; rfl⟩
    · rw [Submodule.disjoint_def]; intro x hxL hxU
      let u : U' := ⟨e x, Submodule.mem_map_of_mem hxU⟩
      have hu0 : S_op L'.starProjection u = 0 := Subtype.ext <| by
        have hxL' : e x ∈ L' := Submodule.mem_map_of_mem hxL
        change U'.starProjection ((1 - L'.starProjection) (e x)) = 0
        rw [sub_apply, one_apply_eq_self, Submodule.starProjection_eq_self_iff.mpr hxL',
          sub_self, map_zero]
      exact e.map_eq_zero_iff.mp
        (congrArg Subtype.val (hInv.injective (hu0.trans (map_zero _).symm)))
  have hpre : reductionDomain ω W =
      (fun L ↦ S_op (L.1.map (e : E →ₗ[ℝ] M)).starProjection) ⁻¹'
        {T : U' →L[ℝ] U' | T.IsInvertible} := by
    ext L; exact hiff L
  rw [hpre]
  exact isOpen_setOfPred_isInvertible.preimage (hS_cont.comp hproj_cont)

/-- When `L` is Lagrangian and disjoint from `W^{⊥_ω}` (`W` closed `CoFG`), `W ⊔ L = ⊤`. -/
lemma sup_eq_top_of_disjoint_orthogonal {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) {W L : Submodule ℝ E}
    (hW_cl : IsClosed (W : Set E)) [W.CoFG] (hL_lag : ω.toSymplecticForm.IsLagrangian L)
    (hDisj : Disjoint L (ω.toSymplecticForm.orthogonal W)) : W ⊔ L = ⊤ := by
  let S : Submodule ℝ E := W ⊔ L
  have hS_cofg : S.CoFG := Module.Finite.of_surjective (Submodule.factor le_sup_left)
    (Submodule.factor_surjective le_sup_left)
  have hS_cl : IsClosed (S : Set E) := by
    let e := IsHilbertable.modelEquiv ℝ E
    let M := HilbertableModel ℝ E
    let W' := W.map (e : E →ₗ[ℝ] M)
    let S' := S.map (e : E →ₗ[ℝ] M)
    have hW'_cl : IsClosed (W' : Set M) := by
      rw [Submodule.map_coe]; exact e.toHomeomorph.isClosed_image.mpr hW_cl
    have : CompleteSpace W' := hW'_cl.completeSpace_coe
    have : FiniteDimensional ℝ (M ⧸ W') :=
      (Submodule.Quotient.equiv W W' e.toLinearEquiv rfl).finiteDimensional
    have : FiniteDimensional ℝ W'ᗮ := W'.quotientEquivOrthogonal.toLinearEquiv.finiteDimensional
    have : CompleteSpace W'ᗮ := FiniteDimensional.completeSpace ℝ W'ᗮ
    have hW'S' : W' ≤ S' := Submodule.map_mono le_sup_left
    have hpre : (S' : Set M) = W'ᗮ.starProjection ⁻¹' ((S' ⊓ W'ᗮ : Submodule ℝ M) : Set M) := by
      ext y; simp only [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_inf]
      refine ⟨fun hy ↦ ⟨?_, W'ᗮ.starProjection_apply_mem y⟩, fun ⟨hyS, _⟩ ↦ ?_⟩
      · rw [eq_sub_of_add_eq' (Submodule.starProjection_add_starProjection_orthogonal (K := W') y)]
        exact S'.sub_mem hy (hW'S' (W'.starProjection_apply_mem y))
      · rw [← Submodule.starProjection_add_starProjection_orthogonal (K := W') y]
        exact S'.add_mem (hW'S' (W'.starProjection_apply_mem y)) hyS
    have : FiniteDimensional ℝ ↥(S' ⊓ W'ᗮ) := Submodule.finiteDimensional_inf_right S' W'ᗮ
    have hS'_cl : IsClosed (S' : Set M) := hpre ▸
      (Submodule.isClosed_of_finiteDimensional (S' ⊓ W'ᗮ)).preimage W'ᗮ.starProjection.continuous
    have heq : (S : Set E) = e ⁻¹' (S' : Set M) := by ext x; simp [S']
    exact heq ▸ hS'_cl.preimage e.continuous
  have hS_orth : ω.toSymplecticForm.orthogonal S = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    rw [TauCeti.SymplecticForm.mem_orthogonal_iff] at hx
    have hxW : x ∈ ω.toSymplecticForm.orthogonal W :=
      TauCeti.SymplecticForm.mem_orthogonal_iff.mpr fun y hy ↦ hx y (Submodule.mem_sup_left hy)
    have hxL : x ∈ ω.toSymplecticForm.orthogonal L :=
      TauCeti.SymplecticForm.mem_orthogonal_iff.mpr fun y hy ↦ hx y (Submodule.mem_sup_right hy)
    rw [eq_orthogonal_of_isLag hL_lag] at hxL
    exact hDisj.le_bot ⟨hxL, hxW⟩
  change S = ⊤
  rw [← orthogonal_orthogonal_symplectic ω (Or.inr ⟨hS_cl, hS_cofg⟩), hS_orth]
  exact Submodule.eq_top_iff'.mpr fun x ↦ TauCeti.SymplecticForm.mem_orthogonal_iff.mpr
    fun y hy ↦ by rw [(Submodule.mem_bot ℝ).mp hy]; exact LinearMap.BilinForm.zero_left x

/-- Key orthogonal identity for Lagrangian reduction: when `L` is Lagrangian and
`Disjoint L (W^{⊥_ω})`, `(L ⊓ W)^{⊥_ω} = L ⊔ W^{⊥_ω}`. -/
lemma orthogonal_inf_subspace_eq_sup_orthogonal {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) {W L : Submodule ℝ E}
    (hW_cl : IsClosed (W : Set E)) [W.CoFG] (hL_lag : ω.toSymplecticForm.IsLagrangian L)
    (hDisj : Disjoint L (ω.toSymplecticForm.orthogonal W)) :
    ω.toSymplecticForm.orthogonal (L ⊓ W) = L ⊔ ω.toSymplecticForm.orthogonal W := by
  let U : Submodule ℝ E := ω.toSymplecticForm.orthogonal W
  have : FiniteDimensional ℝ U := finiteDimensional_orthogonal_symplectic ω hW_cl
  have hL_orth : ω.toSymplecticForm.orthogonal L = L := eq_orthogonal_of_isLag hL_lag
  have hU_orth : ω.toSymplecticForm.orthogonal U = W :=
    orthogonal_orthogonal_symplectic ω (Or.inr ⟨hW_cl, inferInstance⟩)
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · let V_L : Submodule ℝ L := W.comap L.subtype
    have hVL_cofg : V_L.CoFG := by
      let φ : (L ⧸ V_L) →ₗ[ℝ] (E ⧸ W) :=
        V_L.liftQ (W.mkQ ∘ₗ L.subtype) fun u hu ↦ by
          change W.mkQ (u : E) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hu
      have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun q hq ↦ by
        obtain ⟨u, rfl⟩ := V_L.mkQ_surjective q
        change W.mkQ (u : E) = 0 at hq
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hq
      exact Module.Finite.of_injective φ hinj
    obtain ⟨K₀_sub, hK₀⟩ := Submodule.exists_isCompl V_L
    let K₀ : Submodule ℝ E := K₀_sub.map L.subtype
    have hK₀_fin : FiniteDimensional ℝ K₀ := by
      have : FiniteDimensional ℝ K₀_sub :=
        (V_L.quotientEquivOfIsCompl K₀_sub hK₀).finiteDimensional
      exact Module.Finite.map K₀_sub L.subtype
    have hL_split : L = (L ⊓ W) ⊔ K₀ := by
      have hV_map : V_L.map L.subtype = L ⊓ W := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype]
      rw [← hV_map, ← Submodule.map_sup, hK₀.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
    have hVK_disj : Disjoint (L ⊓ W) K₀ := by
      rw [Submodule.disjoint_def]; intro x ⟨hxL, hxW⟩ hxK
      obtain ⟨⟨k, hkL⟩, hk_sub, rfl⟩ := Submodule.mem_map.mp hxK
      exact congrArg Subtype.val (hK₀.disjoint.le_bot ⟨hxW, hk_sub⟩)
    let φU : U →ₗ[ℝ] Module.Dual ℝ K₀ :=
      { toFun := fun u ↦
          { toFun := fun k ↦ ω (k : E) (u : E)
            map_add' := fun k₁ k₂ ↦ by
              change ω.toContinuousBilin ((k₁ : E) + (k₂ : E)) (u : E) =
                ω.toContinuousBilin (k₁ : E) (u : E) + ω.toContinuousBilin (k₂ : E) (u : E)
              rw [map_add, add_apply]
            map_smul' := fun c k ↦ by
              change ω.toContinuousBilin (c • (k : E)) (u : E) =
                c • ω.toContinuousBilin (k : E) (u : E)
              rw [map_smul]; rfl }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun k ↦ by
          change ω.toContinuousBilin (k : E) ((u₁ : E) + (u₂ : E)) =
            ω.toContinuousBilin (k : E) (u₁ : E) + ω.toContinuousBilin (k : E) (u₂ : E)
          exact map_add (ω.toContinuousBilin (k : E)) _ _
        map_smul' := fun c u ↦ LinearMap.ext fun k ↦ by
          change ω.toContinuousBilin (k : E) (c • (u : E)) =
            c • ω.toContinuousBilin (k : E) (u : E)
          rw [(ω.toContinuousBilin (k : E)).map_smul, smul_eq_mul] }
    let φK : K₀ →ₗ[ℝ] Module.Dual ℝ U :=
      { toFun := fun k ↦
          { toFun := fun u ↦ ω (k : E) (u : E)
            map_add' := fun _ _ ↦ map_add _ _ _
            map_smul' := fun c u ↦ map_smul _ c _ }
        map_add' := fun k₁ k₂ ↦ LinearMap.ext fun u ↦ by
          change ω.toContinuousBilin ((k₁ : E) + (k₂ : E)) (u : E) =
            ω.toContinuousBilin (k₁ : E) (u : E) + ω.toContinuousBilin (k₂ : E) (u : E)
          rw [map_add, add_apply]
        map_smul' := fun c k ↦ LinearMap.ext fun u ↦ by
          change ω.toContinuousBilin (c • (k : E)) (u : E) =
            c • ω.toContinuousBilin (k : E) (u : E)
          rw [(ω.toContinuousBilin).map_smul]; rfl }
    have hφU_inj : Function.Injective φU := (injective_iff_map_eq_zero φU).mpr fun u hu ↦ by
      have hu_L : (u : E) ∈ L := by
        rw [← hL_orth, TauCeti.SymplecticForm.mem_orthogonal_iff]
        intro x hx; rw [hL_split] at hx
        obtain ⟨v, hv, k, hk, rfl⟩ := Submodule.mem_sup.mp hx
        have hvu : ω.toContinuousBilin v (u : E) = 0 :=
          (TauCeti.SymplecticForm.mem_orthogonal_iff.mp u.2) v hv.2
        have hku : ω.toContinuousBilin k (u : E) = 0 := LinearMap.congr_fun hu ⟨k, hk⟩
        change ω.toContinuousBilin (v + k) (u : E) = 0
        rw [map_add, add_apply, hvu, hku, add_zero]
      exact Subtype.ext (hDisj.le_bot ⟨hu_L, u.2⟩)
    have hφK_inj : Function.Injective φK := (injective_iff_map_eq_zero φK).mpr fun k hk ↦ by
      have hk_W : (k : E) ∈ W := by
        rw [← hU_orth, TauCeti.SymplecticForm.mem_orthogonal_iff]; intro u hu
        have hku : ω.toContinuousBilin (k : E) u = 0 := LinearMap.congr_fun hk ⟨u, hu⟩
        change ω.toContinuousBilin u (k : E) = 0
        rw [ω.skew_symm, hku, neg_zero]
      have hk_L : (k : E) ∈ L := by
        obtain ⟨w₀, _, hw₀⟩ := Submodule.mem_map.mp k.2
        exact hw₀ ▸ w₀.2
      exact Subtype.ext (hVK_disj.le_bot ⟨⟨hk_L, hk_W⟩, k.2⟩)
    have hdim_le1 : Module.finrank ℝ U ≤ Module.finrank ℝ K₀ := by
      have h1 := LinearMap.finrank_le_finrank_of_injective hφU_inj
      rwa [Subspace.dual_finrank_eq] at h1
    have hdim_le2 : Module.finrank ℝ K₀ ≤ Module.finrank ℝ U := by
      have h2 := LinearMap.finrank_le_finrank_of_injective hφK_inj
      rwa [Subspace.dual_finrank_eq] at h2
    have hdim_eq : Module.finrank ℝ U = Module.finrank ℝ (Module.Dual ℝ K₀) :=
      (le_antisymm hdim_le1 hdim_le2).trans (Subspace.dual_finrank_eq (K := ℝ) (V := K₀)).symm
    have hφU_surj : Function.Surjective φU :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hφU_inj
    intro w hw
    rw [TauCeti.SymplecticForm.mem_orthogonal_iff] at hw
    let f_w : Module.Dual ℝ K₀ :=
      { toFun := fun k ↦ ω (k : E) w
        map_add' := fun k₁ k₂ ↦ by
          change ω.toContinuousBilin ((k₁ : E) + (k₂ : E)) w =
            ω.toContinuousBilin (k₁ : E) w + ω.toContinuousBilin (k₂ : E) w
          rw [map_add, add_apply]
        map_smul' := fun c k ↦ by
          change ω.toContinuousBilin (c • (k : E)) w = c • ω.toContinuousBilin (k : E) w
          rw [map_smul]; rfl }
    obtain ⟨u, hu⟩ := hφU_surj f_w
    have hwu_L : w - (u : E) ∈ L := by
      rw [← hL_orth, TauCeti.SymplecticForm.mem_orthogonal_iff]
      intro x hx; rw [hL_split] at hx
      obtain ⟨v, hv, k, hk, rfl⟩ := Submodule.mem_sup.mp hx
      have hvw : ω.toContinuousBilin v w = 0 := hw v hv
      have hvu : ω.toContinuousBilin v (u : E) = 0 :=
        (TauCeti.SymplecticForm.mem_orthogonal_iff.mp u.2) v hv.2
      have hku : ω.toContinuousBilin k (u : E) = ω.toContinuousBilin k w :=
        LinearMap.congr_fun hu ⟨k, hk⟩
      change ω.toContinuousBilin (v + k) (w - u) = 0
      rw [map_add, add_apply, map_sub, map_sub, hvw, hvu, sub_zero, zero_add, hku, sub_self]
    rw [show w = (w - (u : E)) + (u : E) by abel]
    exact Submodule.add_mem_sup hwu_L u.2
  · exact hL_orth.symm.le.trans (ω.toSymplecticForm.orthogonal_le (inf_le_left : L ⊓ W ≤ L))
  · exact ω.toSymplecticForm.orthogonal_le inf_le_right

/-- Underlying reduced submodule `q(L ∩ W)` in `ω.toSymplecticForm.ReducedSpace W`. -/
def reductionLagSubmodule {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : ContinuousSymplecticForm E) (W L : Submodule ℝ E) :
    Submodule ℝ (ω.toSymplecticForm.ReducedSpace W) :=
  ((L ⊓ W).comap W.subtype).map (reductionQuotCLM ω W : W →ₗ[ℝ] _)

@[simp, grind =] theorem mem_reductionLagSubmodule_iff {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ω : ContinuousSymplecticForm E) (W L : Submodule ℝ E)
    (y : ω.toSymplecticForm.ReducedSpace W) :
    y ∈ reductionLagSubmodule ω W L ↔
      ∃ x : E, ∃ hx : x ∈ L ⊓ W, reductionQuotCLM ω W ⟨x, hx.2⟩ = y := by
  simp only [reductionLagSubmodule, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
    ContinuousLinearMap.coe_coe]
  exact ⟨fun ⟨u, hu, huy⟩ ↦ ⟨u.1, hu, huy⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hx.2⟩, hx, hxy⟩⟩

/-- Reduction of a Lagrangian `L ∈ reductionDomain ω W` is Lagrangian in `(W_red, ω_red)`. -/
theorem isLagrangian_reductionLagSubmodule {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) {W : Submodule ℝ E}
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) {L : Submodule ℝ E}
    (hL_lag : ω.toSymplecticForm.IsLagrangian L)
    (hDisj : Disjoint L (ω.toSymplecticForm.orthogonal W)) :
    (reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso).toSymplecticForm.IsLagrangian
      (reductionLagSubmodule ω W L) := by
  have : W.CoFG := hW_cofg
  let ω_red := reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso
  rw [isLag_iff_eq_orthogonal]
  refine le_antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · induction y using Submodule.Quotient.induction_on with
    | H w =>
      rw [TauCeti.SymplecticForm.mem_orthogonal_iff] at hy
      have hw_orth : (w : E) ∈ ω.toSymplecticForm.orthogonal (L ⊓ W) := by
        rw [TauCeti.SymplecticForm.mem_orthogonal_iff]; intro v hv
        have hy0 := hy (reductionQuotCLM ω W ⟨v, hv.2⟩)
          ((mem_reductionLagSubmodule_iff ω W L _).mpr ⟨v, hv, rfl⟩)
        change ω_red (reductionQuotCLM ω W ⟨v, hv.2⟩) (reductionQuotCLM ω W w) = 0 at hy0
        rwa [reducedSymplecticForm_mk] at hy0
      rw [orthogonal_inf_subspace_eq_sup_orthogonal ω hW_cl hL_lag hDisj] at hw_orth
      obtain ⟨l, hlL, u, huU, hsum⟩ := Submodule.mem_sup.mp hw_orth
      have hlW : l ∈ W := by
        have huW : u ∈ W := TauCeti.SymplecticForm.isCoisotropic_iff_le.mp hW_coiso huU
        rw [show l = (w : E) - u from eq_sub_of_add_eq hsum]
        exact W.sub_mem w.2 huW
      refine (mem_reductionLagSubmodule_iff ω W L _).mpr ⟨l, ⟨hlL, hlW⟩, ?_⟩
      change Submodule.Quotient.mk ⟨l, hlW⟩ = Submodule.Quotient.mk w
      rw [TauCeti.SymplecticForm.ReducedSpace.mk_eq_mk_iff]
      have hsub : l - (w : E) = -u := by rw [← hsum]; abel
      rw [hsub]; exact (ω.toSymplecticForm.orthogonal W).neg_mem huU
  · rw [TauCeti.SymplecticForm.mem_orthogonal_iff]; intro z hz
    obtain ⟨x, hx, rfl⟩ := (mem_reductionLagSubmodule_iff ω W L _).mp hz
    obtain ⟨y₀, hyL, rfl⟩ := (mem_reductionLagSubmodule_iff ω W L _).mp hy
    change ω_red (reductionQuotCLM ω W ⟨x, hx.2⟩) (reductionQuotCLM ω W ⟨y₀, hyL.2⟩) = 0
    rw [reducedSymplecticForm_mk]
    exact (TauCeti.SymplecticForm.mem_orthogonal_iff.mp
      (by rw [eq_orthogonal_of_isLag hL_lag]; exact hyL.1)) x hx.1

/-- Symplectic reduction map `λ : 𝒪 → Λ(W / W^{⊥_ω})` sending `L` to `q(L ∩ W)`. -/
def reductionLag {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) (L : reductionDomain ω W) :
    HilbertableLagrangianGrassmannian (reducedSymplecticForm ω W hW_cl hW_cofg hW_coiso) :=
  ⟨reductionLagSubmodule ω W L.1.1,
   isLagrangian_reductionLagSubmodule ω hW_cl hW_cofg hW_coiso L.1.2 L.2⟩

@[simp, grind =] theorem coe_reductionLag {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsHilbertable ℝ E] (ω : ContinuousSymplecticForm E) (W : Submodule ℝ E)
    (hW_cl : IsClosed (W : Set E)) (hW_cofg : W.CoFG)
    (hW_coiso : ω.toSymplecticForm.IsCoisotropic W) (L : reductionDomain ω W) :
    (reductionLag ω W hW_cl hW_cofg hW_coiso L).1 = reductionLagSubmodule ω W L.1.1 := rfl

end OpenDomainAndLagrangians

end Papers.arxiv_2410_06930

end
