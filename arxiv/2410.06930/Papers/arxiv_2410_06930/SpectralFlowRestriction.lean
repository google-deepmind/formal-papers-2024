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
public import Papers.arxiv_2410_06930.ClosedPathReduction
public import Papers.arxiv_2410_06930.EssentialInertia
public import Papers.arxiv_2410_06930.LpModels
public import Papers.arxiv_2410_06930.Preliminaries
public import Papers.arxiv_2410_06930.SignReversalInertia

import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Spectral Flow of a Restriction to a Finite-Codimensional Subspace

Formalizes Theorem 1.1 (`maintheorem` / Equation `(2)`) of Henrique Vitório,
*The Spectral Flow of a Restriction to a Subspace and the Maslov Indices in a Symplectic Reduction*
(`arXiv:2410.06930`), combining:

* `ClosedPathInvariance` and `ClosedPathReduction`: `lemmakernel`, `lemmaclosedpath`, and the
  non-degenerate-endpoint strongly indefinite reduction `lemmanondegenerate`;
* `Preliminaries`: `lemmaW` (`exists_le_isClosed_cofg_disjoint_orthogonal_pair`) and the subspace
  intersection identities `eq307`;
* `SignReversalInertia` and `EssentialInertia`: the sign-reversal spectral-flow identity and the
  Ballmann--Thorbergsson--Ziller finite-inertia formulas for essentially positive and essentially
  negative paths.

## Main declarations

* `spectralFlow_sub_restrictBilin_eq`: Theorem 1.1 (`maintheorem`, Equation `(2)`) for any
  continuous path of symmetric Fredholm bilinear forms on a separable real Hilbertable space `E`
  and any closed finite-codimensional subspace `V ≤ E`.
* `lp_restriction_spectralFlow_witness`: explicit strongly indefinite `ℓ²(ℕ)` non-vacuity witness
  verifying joint consistency of Theorem 1.1 on `lpCrossingPath 1` and `lpZeroCoordHyperplane`.

## Source correspondence

Formalizes `Spectralflow_Maslovreduction.tex`
(`sectionspectralflow`, `sectionproof`):
* `eq489` and Properties 1–5 (`invertibility`, `concatenationadditivity`, `directsumadditivity`,
  `cogredience`, `compactperturbation`): provided by
  `ContinuousLinearMap.spectralFlow_eq_negInertia_sub`, `spectralFlow_eq_zero_of_isInvertible`,
  `spectralFlow_add_adjacent`, `spectralFlow_prod`, `spectralFlow_congr`, and
  `spectralFlow_add_compact_of_eq_endpoints` in `SpectralFlowHomotopy`.
* `maintheorem`, `eq2`: `spectralFlow_sub_restrictBilin_eq`.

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

section MainTheorem

private lemma bilinSpectralFlow_congr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsHilbertable ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [IsHilbertable ℝ F]
    (e : F ≃L[ℝ] E) (Q : ℝ → E →L[ℝ] E →L[ℝ] ℝ) (a b : ℝ) (hab : a ≤ b)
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

private theorem spectralFlow_sub_restrictBilin_eq_hilbert {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    {Q : ℝ → H →L[ℝ] H →L[ℝ] ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn Q (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, (Q s).toBilinForm.IsSymm ∧ (Q s).IsFredholm)
    (V : Submodule ℝ H) (hV_closed : IsClosed (V : Set H)) [CompleteSpace V] [V.CoFG] :
    ContinuousLinearMap.bilinSpectralFlow Q a b -
        ContinuousLinearMap.bilinSpectralFlow (fun s ↦ (Q s).restrictBilin V) a b =
      ((((Q a).restrictBilin ((Q a).toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex ⊤ :
          ℤ) -
        ((((Q b).restrictBilin ((Q b).toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex ⊤ :
          ℤ) +
      (Module.finrank ℝ ↥(V ⊓ (Q a).toBilinForm.orthogonal V) : ℤ) -
      (Module.finrank ℝ ↥(V ⊓ (Q b).toBilinForm.orthogonal V) : ℤ) -
      (Module.finrank ℝ ↥(V ⊓ (Q a).ker) : ℤ) +
      (Module.finrank ℝ ↥(V ⊓ (Q b).ker) : ℤ) := by
  let L : ℝ → H →L[ℝ] H := fun s ↦ (Q s).rieszOp
  let Q_V : ℝ → V →L[ℝ] V →L[ℝ] ℝ := fun s ↦ (Q s).restrictBilin V
  let L_V : ℝ → V →L[ℝ] V := fun s ↦ (Q_V s).rieszOp
  have hcontL : ContinuousOn L (Set.Icc a b) := continuousOn_rieszOp hcont
  have hFredL : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L s) ∧ (L s).IsFredholm := fun s hs ↦
    ⟨(isSelfAdjoint_rieszOp_iff _).mpr (hFred s hs).1,
     (isFredholm_rieszOp_iff _).mpr (hFred s hs).2⟩
  have hcontQV : ContinuousOn Q_V (Set.Icc a b) := continuousOn_restrictBilin hcont V
  have hFredQV : ∀ s ∈ Set.Icc a b, (Q_V s).toBilinForm.IsSymm ∧ (Q_V s).IsFredholm :=
    fun s hs ↦ ⟨isSymm_toBilinForm_restrictBilin (hFred s hs).1 V,
      (hFred s hs).2.restrictBilin hV_closed⟩
  have hcontLV : ContinuousOn L_V (Set.Icc a b) := continuousOn_rieszOp hcontQV
  have hFredLV : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L_V s) ∧ (L_V s).IsFredholm := fun s hs ↦
    ⟨(isSelfAdjoint_rieszOp_iff _).mpr (hFredQV s hs).1,
     (isFredholm_rieszOp_iff _).mpr (hFredQV s hs).2⟩
  have hLHS_H : ContinuousLinearMap.bilinSpectralFlow Q a b =
      ContinuousLinearMap.spectralFlow L a b :=
    (bilinSpectralFlow_eq_spectralFlow (ContinuousLinearEquiv.refl ℝ H) Q a b hab hcont hFred).trans
      (spectralFlow_congr_eqOn
        (L₁ := fun s ↦ ((Q s).congrBilin (ContinuousLinearEquiv.refl ℝ H)).rieszOp)
        (L₂ := L) fun _ _ ↦ by ext x; apply ext_inner_right ℝ; intro y; simp [L])
  have hLHS_V : ContinuousLinearMap.bilinSpectralFlow Q_V a b =
      ContinuousLinearMap.spectralFlow L_V a b := by
    have : IsHilbertable ℝ V := inferInstance
    exact (bilinSpectralFlow_eq_spectralFlow (ContinuousLinearEquiv.refl ℝ V)
        Q_V a b hab hcontQV hFredQV).trans
      (spectralFlow_congr_eqOn
        (L₁ := fun s ↦ ((Q_V s).congrBilin (ContinuousLinearEquiv.refl ℝ V)).rieszOp)
        (L₂ := L_V) fun _ _ ↦ by ext x; apply ext_inner_right ℝ; intro y; simp [L_V])
  have h_ess_pos (Q' : ℝ → H →L[ℝ] H →L[ℝ] ℝ)
      (hcont' : ContinuousOn Q' (Set.Icc a b))
      (hFred' : ∀ s ∈ Set.Icc a b, (Q' s).toBilinForm.IsSymm ∧ (Q' s).IsFredholm)
      (hne' : ∀ s ∈ Set.Icc a b, (Q' s).rieszOp.negInertia ≠ ⊤) :
      ContinuousLinearMap.spectralFlow (fun s ↦ (Q' s).rieszOp) a b -
          ContinuousLinearMap.spectralFlow (fun s ↦ ((Q' s).restrictBilin V).rieszOp) a b =
        ((((Q' a).restrictBilin ((Q' a).toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex ⊤ :
            ℤ) -
          ((((Q' b).restrictBilin ((Q' b).toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex
              ⊤ : ℤ) +
        (Module.finrank ℝ ↥(V ⊓ (Q' a).toBilinForm.orthogonal V) : ℤ) -
        (Module.finrank ℝ ↥(V ⊓ (Q' b).toBilinForm.orthogonal V) : ℤ) -
        (Module.finrank ℝ ↥(V ⊓ (Q' a).ker) : ℤ) +
        (Module.finrank ℝ ↥(V ⊓ (Q' b).ker) : ℤ) := by
    have hc1 : ContinuousOn (fun s ↦ (Q' s).rieszOp) (Set.Icc a b) := continuousOn_rieszOp hcont'
    have hf1 : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (Q' s).rieszOp ∧ (Q' s).rieszOp.IsFredholm ∧
        (Q' s).rieszOp.negInertia ≠ ⊤ := fun s hs ↦
      ⟨(isSelfAdjoint_rieszOp_iff _).mpr (hFred' s hs).1,
       (isFredholm_rieszOp_iff _).mpr (hFred' s hs).2, hne' s hs⟩
    have hc2 : ContinuousOn (fun s ↦ ((Q' s).restrictBilin V).rieszOp) (Set.Icc a b) :=
      continuousOn_rieszOp (continuousOn_restrictBilin hcont' V)
    have hf2 : ∀ s ∈ Set.Icc a b, IsSelfAdjoint ((Q' s).restrictBilin V).rieszOp ∧
        ((Q' s).restrictBilin V).rieszOp.IsFredholm ∧
        ((Q' s).restrictBilin V).rieszOp.negInertia ≠ ⊤ := fun s hs ↦ by
      refine ⟨(isSelfAdjoint_rieszOp_iff _).mpr
          (isSymm_toBilinForm_restrictBilin (hFred' s hs).1 V),
        (isFredholm_rieszOp_iff _).mpr ((hFred' s hs).2.restrictBilin hV_closed), ?_⟩
      refine ne_top_of_le_ne_top (hne' s hs) ?_
      rw [show ((Q' s).restrictBilin V).rieszOp =
          ContinuousLinearMap.adjoint V.subtypeL ∘L (Q' s).rieszOp ∘L V.subtypeL from
        ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ by
          rw [inner_rieszOp_left, comp_apply, comp_apply, adjoint_inner_left,
            inner_rieszOp_left]; rfl]
      exact negInertia_adjoint_comp_le (Q' s).rieszOp V.subtypeL
    rw [spectralFlow_eq_negInertia_sub hab hc1 hf1, spectralFlow_eq_negInertia_sub hab hc2 hf2]
    have ha_id := negInertia_sub_restrictBilin_eq_of_ne_top
      (hFred' a (Set.left_mem_Icc.mpr hab)).1 (hFred' a (Set.left_mem_Icc.mpr hab)).2
      (hne' a (Set.left_mem_Icc.mpr hab)) V hV_closed
    have hb_id := negInertia_sub_restrictBilin_eq_of_ne_top
      (hFred' b (Set.right_mem_Icc.mpr hab)).1 (hFred' b (Set.right_mem_Icc.mpr hab)).2
      (hne' b (Set.right_mem_Icc.mpr hab)) V hV_closed
    linarith only [ha_id, hb_id]
  by_cases hex_neg : ∃ s₀ ∈ Set.Icc a b, (L s₀).negInertia ≠ ⊤
  · have hall := negInertia_ne_top_forall_of_exists hab hcontL hFredL hex_neg
    rw [hLHS_H, hLHS_V]
    exact h_ess_pos Q hcont hFred hall
  · push Not at hex_neg
    by_cases hex_pos : ∃ s₀ ∈ Set.Icc a b, (L s₀).posInertia ≠ ⊤
    · have hex_neg_op : ∃ s₀ ∈ Set.Icc a b, ((-L) s₀).negInertia ≠ ⊤ := by
        obtain ⟨s₀, hs₀, hne₀⟩ := hex_pos
        exact ⟨s₀, hs₀, by change (-L s₀).negInertia ≠ ⊤; rwa [negInertia_neg]⟩
      have hall_neg := negInertia_ne_top_forall_of_exists hab hcontL.neg
        (fun s hs ↦ ⟨(hFredL s hs).1.neg, (hFredL s hs).2.neg⟩) hex_neg_op
      have hnegQ_riesz (s : ℝ) : ((-Q) s).rieszOp = -L s :=
        ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ by
          rw [inner_rieszOp_left, Pi.neg_apply, neg_apply, neg_apply]
          change -(Q s u v) = ⟪-(L s u), v⟫_ℝ
          rw [inner_neg_left, inner_rieszOp_left]
      have hnegQV_riesz (s : ℝ) : (((-Q) s).restrictBilin V).rieszOp = -L_V s :=
        ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ by
          rw [inner_rieszOp_left, restrictBilin_apply, Pi.neg_apply, neg_apply, neg_apply]
          change -(Q s u.1 v.1) = ⟪-(L_V s u), v⟫_ℝ
          rw [inner_neg_left, inner_rieszOp_left]; rfl
      have hneg_res := h_ess_pos (-Q) hcont.neg
        (fun s hs ↦ ⟨(hFred s hs).1.neg, (hFred s hs).2.neg⟩)
        (fun s hs ↦ by rw [hnegQ_riesz s]; exact hall_neg s hs)
      rw [spectralFlow_congr_eqOn (L₁ := fun s ↦ ((-Q) s).rieszOp) (L₂ := -L)
          fun s _ ↦ hnegQ_riesz s,
        spectralFlow_congr_eqOn (L₁ := fun s ↦ (((-Q) s).restrictBilin V).rieszOp) (L₂ := -L_V)
          fun s _ ↦ hnegQV_riesz s] at hneg_res
      have hadd_H := spectralFlow_add_neg hab hcontL hFredL
      have hadd_V := spectralFlow_add_neg hab hcontLV hFredLV
      have hker_V (s : ℝ) (hs : s ∈ Set.Icc a b) :
          Module.finrank ℝ (L_V s).ker =
            Module.finrank ℝ ↥(V ⊓ (Q s).toBilinForm.orthogonal V) := by
        have hmap : (L_V s).ker.map V.subtype = V ⊓ (Q s).toBilinForm.orthogonal V := by
          dsimp only [L_V]
          rw [ker_rieszOp]
          ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, coe_coe, Submodule.mem_inf,
            LinearMap.BilinForm.mem_orthogonal_iff, toBilinForm_apply, Submodule.coe_subtype]
          refine ⟨fun ⟨v, hv, hvx⟩ ↦ ⟨hvx ▸ v.2, fun w hw ↦ ?_⟩,
            fun ⟨hxV, hxO⟩ ↦ ⟨⟨x, hxV⟩, ?_, rfl⟩⟩
          · rw [← hvx, isSymm_toBilinForm_iff.mp (hFred s hs).1]
            exact DFunLike.congr_fun hv ⟨w, hw⟩
          · ext w
            exact (isSymm_toBilinForm_iff.mp (hFred s hs).1 x w.1).trans (hxO w.1 w.2)
        rw [← Submodule.finrank_map_subtype_eq V _, hmap]
      have horth_neg (s : ℝ) :
          ((-Q) s).toBilinForm.orthogonal V = (Q s).toBilinForm.orthogonal V := by
        ext x; simp [LinearMap.BilinForm.mem_orthogonal_iff]
      have hSyl (s : ℝ) (hs : s ∈ Set.Icc a b) :
          -(Module.finrank ℝ (L s).ker : ℤ) -
            (BilinForm.negInertiaIndex
              ((((-Q) s).restrictBilin (((-Q) s).toBilinForm.orthogonal V)).toBilinForm) ⊤ : ℤ) +
            (Module.finrank ℝ ↥(V ⊓ ((-Q) s).ker) : ℤ) =
          (BilinForm.negInertiaIndex
              (((Q s).restrictBilin ((Q s).toBilinForm.orthogonal V)).toBilinForm) ⊤ : ℤ) +
            (Module.finrank ℝ ↥(V ⊓ (Q s).toBilinForm.orthogonal V) : ℤ) -
            (Module.finrank ℝ ↥(V ⊓ (Q s).ker) : ℤ) -
            (Module.finrank ℝ (H ⧸ V) : ℤ) := by
        let U := (Q s).toBilinForm.orthogonal V
        have hker_neg : ((-Q) s).ker = (Q s).ker := by
          ext x; simp [LinearMap.mem_ker, ContinuousLinearMap.ext_iff]
        have hLker_eq : (L s).ker = (Q s).ker := ker_rieszOp (Q s)
        obtain ⟨hU_fin, hU_dim, hker_U⟩ := finrank_orthogonal_and_ker_restrict_orthogonal
          (hFred s hs).1 (hFred s hs).2 V hV_closed
        have hSylU := LinearMap.BilinForm.negInertiaIndex_add_neg_add_finrank_ker
          (isSymm_toBilinForm_restrictBilin (hFred s hs).1 U)
        have hneg_ind :
            BilinForm.negInertiaIndex
                ((((-Q) s).restrictBilin (((-Q) s).toBilinForm.orthogonal V)).toBilinForm) ⊤ =
              BilinForm.negInertiaIndex (-(((Q s).restrictBilin U).toBilinForm)) ⊤ := by
          have : FiniteDimensional ℝ ↥(((-Q) s).toBilinForm.orthogonal V) := by
            rw [horth_neg s]; exact hU_fin
          exact negInertiaIndex_top_congr _ _ (LinearEquiv.ofEq _ _ (horth_neg s)) fun _ _ ↦ rfl
        rw [hneg_ind, hker_neg, hLker_eq]
        zify at hSylU hU_dim hker_U
        linarith only [hSylU, hU_dim, hker_U]
      have hSyl_a := hSyl a (Set.left_mem_Icc.mpr hab)
      have hSyl_b := hSyl b (Set.right_mem_Icc.mpr hab)
      rw [horth_neg a] at hSyl_a
      rw [horth_neg b] at hSyl_b
      rw [horth_neg a, horth_neg b] at hneg_res
      rw [hLHS_H, hLHS_V]
      rw [hker_V a (Set.left_mem_Icc.mpr hab), hker_V b (Set.right_mem_Icc.mpr hab)] at hadd_V
      linarith only [hneg_res, hadd_H, hadd_V, hSyl_a, hSyl_b]
    · push Not at hex_pos
      have hneg_a : (L a).negInertia = ⊤ := hex_neg a (Set.left_mem_Icc.mpr hab)
      have hpos_a : (L a).posInertia = ⊤ := hex_pos a (Set.left_mem_Icc.mpr hab)
      have hneg_b : (L b).negInertia = ⊤ := hex_neg b (Set.right_mem_Icc.mpr hab)
      have hpos_b : (L b).posInertia = ⊤ := hex_pos b (Set.right_mem_Icc.mpr hab)
      obtain ⟨W, hWV, hW_cl, hW_cofg, hW_da, hW_db⟩ :=
        exists_le_isClosed_cofg_disjoint_orthogonal_pair hV_closed inferInstance
          (hFred a (Set.left_mem_Icc.mpr hab)).1 (hFred a (Set.left_mem_Icc.mpr hab)).2
          (hFred b (Set.right_mem_Icc.mpr hab)).1 (hFred b (Set.right_mem_Icc.mpr hab)).2
      have h_ine_H (s : ℝ) (hneg_s : (L s).negInertia = ⊤) :
          (((Q s).congrBilin (IsHilbertable.modelEquiv ℝ H).symm).rieszOp).negInertia = ⊤ := by
        let eH := (IsHilbertable.modelEquiv ℝ H).symm
        have heq : ((Q s).congrBilin eH).rieszOp =
            ContinuousLinearMap.adjoint (eH : HilbertableModel ℝ H →L[ℝ] H) ∘L
              L s ∘L (eH : HilbertableModel ℝ H →L[ℝ] H) := by
          refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
          rw [inner_rieszOp_left, comp_apply, comp_apply, adjoint_inner_left,
            inner_rieszOp_left]; rfl
        rw [heq, negInertia_adjoint_comp_eq _ eH, hneg_s]
      have h_pos_H (s : ℝ) (hpos_s : (L s).posInertia = ⊤) :
          (((Q s).congrBilin (IsHilbertable.modelEquiv ℝ H).symm).rieszOp).posInertia = ⊤ := by
        let eH := (IsHilbertable.modelEquiv ℝ H).symm
        have heq : ((Q s).congrBilin eH).rieszOp =
            ContinuousLinearMap.adjoint (eH : HilbertableModel ℝ H →L[ℝ] H) ∘L
              L s ∘L (eH : HilbertableModel ℝ H →L[ℝ] H) := by
          refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
          rw [inner_rieszOp_left, comp_apply, comp_apply, adjoint_inner_left,
            inner_rieszOp_left]; rfl
        rw [heq, posInertia_adjoint_comp_eq _ eH, hpos_s]
      have hW_nd := spectralFlow_sub_restrictBilin_eq_of_disjoint hab hcont hFred
        (h_ine_H a hneg_a) (h_pos_H a hpos_a) (h_ine_H b hneg_b) (h_pos_H b hpos_b)
        W hW_cl hW_cofg hW_da hW_db
      let W_V : Submodule ℝ V := W.comap V.subtype
      have hWV_map : W_V.map V.subtype = W :=
        Submodule.map_comap_eq_of_le (V.range_subtype.symm ▸ hWV)
      have hWV_cl : IsClosed (W_V : Set V) := hW_cl.preimage continuous_subtype_val
      have hWV_cofg : W_V.CoFG := by
        let φ : (V ⧸ W_V) →ₗ[ℝ] (H ⧸ W) :=
          W_V.liftQ (W.mkQ ∘ₗ V.subtype) fun u hu ↦ by
            change W.mkQ (u : H) = 0; rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun q hq ↦ by
          obtain ⟨v, rfl⟩ := W_V.mkQ_surjective q
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          change W.mkQ (v : H) = 0 at hq
          rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
        exact Module.Finite.of_injective φ hinj
      have : W_V.CoFG := hWV_cofg
      have hdisj_V (s : ℝ) (hD : Disjoint W ((Q s).toBilinForm.orthogonal W)) :
          Disjoint W_V ((Q_V s).toBilinForm.orthogonal W_V) := by
        rw [Submodule.disjoint_def] at hD ⊢; intro x hxW hxO
        have hxH : (x : H) ∈ (Q s).toBilinForm.orthogonal W := by
          intro w hw; rw [← hWV_map] at hw; obtain ⟨w', hw', rfl⟩ := hw; exact hxO w' hw'
        exact Subtype.ext (hD (x : H) hxW hxH)
      have h_ine_V (s : ℝ) (hs : s ∈ Set.Icc a b) (hneg_s : (L s).negInertia = ⊤) :
          (((Q_V s).congrBilin (IsHilbertable.modelEquiv ℝ V).symm).rieszOp).negInertia = ⊤ := by
        have hLV_top : (L_V s).negInertia = ⊤ :=
          negInertia_cofg_restrictBilin_eq_top (hFred s hs).1 hneg_s
        let eV := (IsHilbertable.modelEquiv ℝ V).symm
        have heq : ((Q_V s).congrBilin eV).rieszOp =
            ContinuousLinearMap.adjoint (eV : HilbertableModel ℝ V →L[ℝ] V) ∘L
              L_V s ∘L (eV : HilbertableModel ℝ V →L[ℝ] V) := by
          refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
          rw [inner_rieszOp_left, comp_apply, comp_apply, adjoint_inner_left,
            inner_rieszOp_left]
          rfl
        rw [heq, negInertia_adjoint_comp_eq _ eV, hLV_top]
      have h_pos_V (s : ℝ) (hs : s ∈ Set.Icc a b) (hpos_s : (L s).posInertia = ⊤) :
          (((Q_V s).congrBilin (IsHilbertable.modelEquiv ℝ V).symm).rieszOp).posInertia = ⊤ := by
        have hLV_top : (L_V s).posInertia = ⊤ :=
          posInertia_cofg_restrictBilin_eq_top (hFred s hs).1 hpos_s
        let eV := (IsHilbertable.modelEquiv ℝ V).symm
        have heq : ((Q_V s).congrBilin eV).rieszOp =
            ContinuousLinearMap.adjoint (eV : HilbertableModel ℝ V →L[ℝ] V) ∘L
              L_V s ∘L (eV : HilbertableModel ℝ V →L[ℝ] V) := by
          refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
          rw [inner_rieszOp_left, comp_apply, comp_apply, adjoint_inner_left,
            inner_rieszOp_left]
          rfl
        rw [heq, posInertia_adjoint_comp_eq _ eV, hLV_top]
      have hWV_nd := spectralFlow_sub_restrictBilin_eq_of_disjoint hab hcontQV hFredQV
        (h_ine_V a (Set.left_mem_Icc.mpr hab) hneg_a)
        (h_pos_V a (Set.left_mem_Icc.mpr hab) hpos_a)
        (h_ine_V b (Set.right_mem_Icc.mpr hab) hneg_b)
        (h_pos_V b (Set.right_mem_Icc.mpr hab) hpos_b)
        W_V hWV_cl hWV_cofg (hdisj_V a hW_da) (hdisj_V b hW_db)
      let toL : W_V →ₗ[ℝ] W :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let invL : W →ₗ[ℝ] W_V :=
        { toFun := fun y ↦ ⟨⟨y.1, hWV y.2⟩, y.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let eW : W_V ≃L[ℝ] W :=
        ContinuousLinearEquiv.equivOfInverse
          (toL.mkContinuous 1 fun _ ↦ by rw [one_mul]; exact le_rfl)
          (invL.mkContinuous 1 fun _ ↦ by rw [one_mul]; exact le_rfl)
          (fun _ ↦ rfl) (fun _ ↦ rfl)
      have hres_W : ContinuousLinearMap.bilinSpectralFlow (fun s ↦ (Q_V s).restrictBilin W_V) a b =
          ContinuousLinearMap.bilinSpectralFlow (fun s ↦ (Q s).restrictBilin W) a b := by
        have : IsHilbertable ℝ W_V := IsHilbertable.submodule hWV_cl
        have : IsHilbertable ℝ W := IsHilbertable.submodule hW_cl
        have heq : (fun s ↦ (Q_V s).restrictBilin W_V) =
            (fun s ↦ ((Q s).restrictBilin W).congrBilin eW) := by ext s u v; rfl
        rw [heq]
        exact bilinSpectralFlow_congr (E := ↥W) (F := ↥W_V) eW _ a b hab
          (continuousOn_restrictBilin hcont W) fun s hs ↦
          ⟨isSymm_toBilinForm_restrictBilin (hFred s hs).1 W, (hFred s hs).2.restrictBilin hW_cl⟩
      have hBTZ_diff (s : ℝ) (hs : s ∈ Set.Icc a b)
          (hDs : Disjoint W ((Q s).toBilinForm.orthogonal W)) :
          (BilinForm.negInertiaIndex
              (((Q s).restrictBilin ((Q s).toBilinForm.orthogonal W)).toBilinForm) ⊤ : ℤ) -
            (BilinForm.negInertiaIndex
              (((Q_V s).restrictBilin ((Q_V s).toBilinForm.orthogonal W_V)).toBilinForm) ⊤ : ℤ) =
          (BilinForm.negInertiaIndex
              (((Q s).restrictBilin ((Q s).toBilinForm.orthogonal V)).toBilinForm) ⊤ : ℤ) +
            (Module.finrank ℝ ↥(V ⊓ (Q s).toBilinForm.orthogonal V) : ℤ) -
            (Module.finrank ℝ ↥(V ⊓ (Q s).ker) : ℤ) := by
        let Us := (Q s).toBilinForm.orthogonal W
        have : FiniteDimensional ℝ Us :=
          (hFred s hs).2.finiteDimensional_orthogonal (Or.inl (hFred s hs).1) hW_cl
        let Us_V := (Q_V s).toBilinForm.orthogonal W_V
        have : FiniteDimensional ℝ Us_V :=
          (hFredQV s hs).2.finiteDimensional_orthogonal (Or.inl (hFredQV s hs).1) hWV_cl
        let VU : Submodule ℝ Us := V.comap Us.subtype
        let ψU : Us_V ≃ₗ[ℝ] VU :=
          { toFun := fun u ↦ ⟨⟨u.1.1, fun w hw ↦ u.2 ⟨w, hWV hw⟩ hw⟩, u.1.2⟩
            invFun := fun v ↦ ⟨⟨v.1.1, v.2⟩, fun w hw ↦
              have hwW : (w : H) ∈ W := hw
              v.1.2 (w : H) hwW⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        have hind_UV :
            BilinForm.negInertiaIndex (((Q_V s).restrictBilin Us_V).toBilinForm) ⊤ =
              BilinForm.negInertiaIndex (((Q s).restrictBilin Us).toBilinForm.restrict VU) ⊤ :=
          negInertiaIndex_top_congr _ _ ψU fun _ _ ↦ rfl
        have hBTZ := LinearMap.BilinForm.negInertiaIndex_sub_restrict_eq
          (isSymm_toBilinForm_restrictBilin (hFred s hs).1 Us) VU
        have h1 := orthogonal_orthogonal_inf_inf_orthogonal_eq (hFred s hs).2
          (Or.inl (hFred s hs).1) hWV hW_cl hW_cofg hV_closed inferInstance hDs
        have h2 := inf_orthogonal_orthogonal_inf_eq (hFred s hs).2 (Or.inl (hFred s hs).1)
          hWV hW_cl hW_cofg hV_closed inferInstance hDs
        have h3 := map_subtype_inf_ker_restrictBilin_orthogonal (hFred s hs).2
          (Or.inl (hFred s hs).1) V hW_cl hW_cofg hDs
        have hVU_orth_map : (((Q s).restrictBilin Us).toBilinForm.orthogonal VU).map Us.subtype =
            (Q s).toBilinForm.orthogonal V := by
          rw [← h1, inf_comm]; ext x
          simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff,
            toBilinForm_apply, restrictBilin_apply, Submodule.coe_subtype, VU, Submodule.mem_comap]
          refine ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ ⟨u.2, fun w ⟨hwU, hwV⟩ ↦ hu ⟨w, hwU⟩ hwV⟩,
            fun ⟨hxU, hxO⟩ ↦ ⟨⟨x, hxU⟩, fun w hwV ↦ hxO w.1 ⟨w.2, hwV⟩, rfl⟩⟩
        have hVU_rad_map :
            (VU ⊓ ((Q s).restrictBilin Us).toBilinForm.orthogonal VU).map Us.subtype =
              V ⊓ (Q s).toBilinForm.orthogonal V := by
          rw [← h2]; ext x
          simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff,
            toBilinForm_apply, restrictBilin_apply, Submodule.coe_subtype, VU, Submodule.mem_comap]
          refine ⟨fun ⟨u, ⟨huV, huO⟩, hux⟩ ↦
              hux ▸ ⟨⟨u.2, huV⟩, fun w ⟨hwU, hwV⟩ ↦ huO ⟨w, hwU⟩ hwV⟩,
            fun ⟨⟨hxU, hxV⟩, hxO⟩ ↦ ⟨⟨x, hxU⟩, ⟨hxV, fun w hwV ↦ hxO w.1 ⟨w.2, hwV⟩⟩, rfl⟩⟩
        have hVU_ker_map :
            (VU ⊓ LinearMap.ker ((Q s).restrictBilin Us).toBilinForm).map Us.subtype =
              V ⊓ (Q s).ker := by
          rw [← h3]; congr 1
          ext u; simp only [Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_ker, coe_coe,
            Submodule.coe_subtype]
          refine ⟨fun ⟨huV, huK⟩ ↦ ⟨huV, ContinuousLinearMap.ext fun y ↦ DFunLike.congr_fun huK y⟩,
            fun ⟨huV, huK⟩ ↦ ⟨huV, LinearMap.ext fun y ↦ DFunLike.congr_fun huK y⟩⟩
        have horth_ind :
            ((((Q s).restrictBilin Us).toBilinForm.restrict
                (((Q s).restrictBilin Us).toBilinForm.orthogonal VU)).negInertiaIndex ⊤) =
            ((((Q s).restrictBilin ((Q s).toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex
                ⊤) := by
          let ψO : ↥(((Q s).restrictBilin Us).toBilinForm.orthogonal VU) ≃ₗ[ℝ]
              ↥((Q s).toBilinForm.orthogonal V) :=
            (Submodule.equivMapOfInjective Us.subtype (Submodule.injective_subtype Us) _).trans
              (LinearEquiv.ofEq _ _ hVU_orth_map)
          have : FiniteDimensional ℝ ↥((Q s).toBilinForm.orthogonal V) :=
            (hFred s hs).2.finiteDimensional_orthogonal (Or.inl (hFred s hs).1) hV_closed
          exact negInertiaIndex_top_congr _ _ ψO fun _ _ ↦ rfl
        have hrad_dim :
            Module.finrank ℝ ↥(VU ⊓ ((Q s).restrictBilin Us).toBilinForm.orthogonal VU) =
            Module.finrank ℝ ↥(V ⊓ (Q s).toBilinForm.orthogonal V) := by
          rw [← Submodule.finrank_map_subtype_eq Us _, hVU_rad_map]
        have hker_dim :
            Module.finrank ℝ ↥(VU ⊓ LinearMap.ker ((Q s).restrictBilin Us).toBilinForm) =
            Module.finrank ℝ ↥(V ⊓ (Q s).ker) := by
          rw [← Submodule.finrank_map_subtype_eq Us _, hVU_ker_map]
        rw [hind_UV, hBTZ, horth_ind, hrad_dim, hker_dim]
      have ha_diff := hBTZ_diff a (Set.left_mem_Icc.mpr hab) hW_da
      have hb_diff := hBTZ_diff b (Set.right_mem_Icc.mpr hab) hW_db
      rw [hres_W] at hWV_nd
      linarith only [hW_nd, hWV_nd, ha_diff, hb_diff]

/-- Theorem 1.1 (`maintheorem`, Equation `(2)`): for any continuous path `Q` of symmetric Fredholm
bilinear forms on a separable real Hilbertable space `E` and any closed finite-codimensional
subspace `V ≤ E`,
`sf(Q, [a, b]) - sf(Q|_V, [a, b]) = ind(Q_a|_{V^{⊥_{Q_a}}}) - ind(Q_b|_{V^{⊥_{Q_b}}})`
`+ dim(V ∩ V^{⊥_{Q_a}}) - dim(V ∩ V^{⊥_{Q_b}}) - dim(V ∩ ker Q_a) + dim(V ∩ ker Q_b)`. -/
theorem spectralFlow_sub_restrictBilin_eq
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsHilbertable ℝ E] [SeparableSpace E]
    {Q : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn Q (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, (Q s).toBilinForm.IsSymm ∧ (Q s).IsFredholm)
    (V : Submodule ℝ E) (hV_closed : IsClosed (V : Set E)) (hV_cofg : V.CoFG) :
    ContinuousLinearMap.bilinSpectralFlow Q a b -
        ContinuousLinearMap.bilinSpectralFlow (fun s ↦ (Q s).restrictBilin V) a b =
      ((((Q a).restrictBilin ((Q a).toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex ⊤ :
          ℤ) -
        ((((Q b).restrictBilin ((Q b).toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex ⊤ :
          ℤ) +
      (Module.finrank ℝ ↥(V ⊓ (Q a).toBilinForm.orthogonal V) : ℤ) -
      (Module.finrank ℝ ↥(V ⊓ (Q b).toBilinForm.orthogonal V) : ℤ) -
      (Module.finrank ℝ ↥(V ⊓ (Q a).ker) : ℤ) +
      (Module.finrank ℝ ↥(V ⊓ (Q b).ker) : ℤ) := by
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
  have hH := spectralFlow_sub_restrictBilin_eq_hilbert hab hcont_H hFred_H W hW_closed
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
  have hLHS_1 : ContinuousLinearMap.bilinSpectralFlow Q_H a b =
      ContinuousLinearMap.bilinSpectralFlow Q a b :=
    bilinSpectralFlow_congr (E := E) (F := H₀) e Q a b hab hcont hFred
  have hLHS_2 : ContinuousLinearMap.bilinSpectralFlow (fun s ↦ (Q_H s).restrictBilin W) a b =
      ContinuousLinearMap.bilinSpectralFlow (fun s ↦ (Q s).restrictBilin V) a b := by
    have : IsHilbertable ℝ W := IsHilbertable.submodule hW_closed
    have heq : (fun s ↦ (Q_H s).restrictBilin W) =
        (fun s ↦ ((Q s).restrictBilin V).congrBilin eW) := by ext s u v; rfl
    rw [heq]
    exact bilinSpectralFlow_congr (E := ↥V) (F := ↥W) eW (fun s ↦ (Q s).restrictBilin V) a b hab
      (continuousOn_restrictBilin hcont V) fun s hs ↦
      ⟨isSymm_toBilinForm_restrictBilin (hFred s hs).1 V, (hFred s hs).2.restrictBilin hV_closed⟩
  have hRHS_eq (s : ℝ) (hs : s ∈ Set.Icc a b) :
      ((((Q_H s).restrictBilin ((Q_H s).toBilinForm.orthogonal W)).toBilinForm).negInertiaIndex ⊤ :
          ℤ) +
        (Module.finrank ℝ ↥(W ⊓ (Q_H s).toBilinForm.orthogonal W) : ℤ) -
        (Module.finrank ℝ ↥(W ⊓ (Q_H s).ker) : ℤ) =
      ((((Q s).restrictBilin ((Q s).toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex ⊤ :
          ℤ) +
        (Module.finrank ℝ ↥(V ⊓ (Q s).toBilinForm.orthogonal V) : ℤ) -
        (Module.finrank ℝ ↥(V ⊓ (Q s).ker) : ℤ) := by
    have : FiniteDimensional ℝ ↥((Q_H s).toBilinForm.orthogonal W) :=
      (hFred_H s hs).2.finiteDimensional_orthogonal (Or.inl (hFred_H s hs).1) hW_closed
    have : FiniteDimensional ℝ ↥((Q s).toBilinForm.orthogonal V) :=
      (hFred s hs).2.finiteDimensional_orthogonal (Or.inl (hFred s hs).1) hV_closed
    have hmap_orth : ((Q_H s).toBilinForm.orthogonal W).map (e : H₀ →ₗ[ℝ] E) =
        (Q s).toBilinForm.orthogonal V := by
      ext y; simp only [Submodule.mem_map, LinearMap.BilinForm.mem_orthogonal_iff,
        toBilinForm_apply, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
      refine ⟨fun ⟨x, hxO, hxy⟩ v hv ↦ ?_,
        fun hyO ↦ ⟨e.symm y, fun w hw ↦ ?_, e.apply_symm_apply y⟩⟩
      · rw [← hxy]
        have h0 := hxO (e.symm v) ⟨v, hv, rfl⟩
        dsimp only [Q_H] at h0
        rw [congrBilin_apply, e.apply_symm_apply] at h0
        exact h0
      · have hwV : e w ∈ V := by rw [← hW_map]; exact ⟨w, hw, rfl⟩
        dsimp only [Q_H]
        rw [congrBilin_apply, e.apply_symm_apply]
        exact hyO (e w) hwV
    have hmap_rad : (W ⊓ (Q_H s).toBilinForm.orthogonal W).map (e : H₀ →ₗ[ℝ] E) =
        V ⊓ (Q s).toBilinForm.orthogonal V := by
      rw [Submodule.map_inf _ e.injective, hW_map, hmap_orth]
    have hmap_ker : (W ⊓ (Q_H s).ker).map (e : H₀ →ₗ[ℝ] E) = V ⊓ (Q s).ker := by
      have hker_map : ((Q_H s).ker).map (e : H₀ →ₗ[ℝ] E) = (Q s).ker := by
        ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, coe_coe,
          ContinuousLinearMap.ext_iff, Q_H, congrBilin_apply, LinearEquiv.coe_coe,
          ContinuousLinearEquiv.coe_toLinearEquiv]
        refine ⟨fun ⟨y, hy, hyx⟩ z ↦ hyx ▸ ?_,
          fun hx ↦ ⟨e.symm x, fun z ↦ ?_, e.apply_symm_apply x⟩⟩
        · simpa [e.apply_symm_apply] using hy (e.symm z)
        · simpa [e.apply_symm_apply] using hx (e z)
      rw [Submodule.map_inf _ e.injective, hW_map, hker_map]
    let ψO : ↥((Q_H s).toBilinForm.orthogonal W) ≃ₗ[ℝ] ↥((Q s).toBilinForm.orthogonal V) :=
      (e.toLinearEquiv.submoduleMap ((Q_H s).toBilinForm.orthogonal W)).trans
        (LinearEquiv.ofEq _ _ hmap_orth)
    have h1 :
        (((Q_H s).restrictBilin ((Q_H s).toBilinForm.orthogonal W)).toBilinForm).negInertiaIndex
            ⊤ =
          (((Q s).restrictBilin ((Q s).toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex
            ⊤ :=
      negInertiaIndex_top_congr _ _ ψO fun _ _ ↦ rfl
    have h2 : Module.finrank ℝ ↥(W ⊓ (Q_H s).toBilinForm.orthogonal W) =
        Module.finrank ℝ ↥(V ⊓ (Q s).toBilinForm.orthogonal V) := by
      rw [(e.toLinearEquiv.submoduleMap (W ⊓ (Q_H s).toBilinForm.orthogonal W)).finrank_eq]
      exact (LinearEquiv.ofEq _ _ hmap_rad).finrank_eq
    have h3 : Module.finrank ℝ ↥(W ⊓ (Q_H s).ker) = Module.finrank ℝ ↥(V ⊓ (Q s).ker) := by
      rw [(e.toLinearEquiv.submoduleMap (W ⊓ (Q_H s).ker)).finrank_eq]
      exact (LinearEquiv.ofEq _ _ hmap_ker).finrank_eq
    rw [h1, h2, h3]
  have ha := hRHS_eq a (Set.left_mem_Icc.mpr hab)
  have hb := hRHS_eq b (Set.right_mem_Icc.mpr hab)
  rw [hLHS_1, hLHS_2] at hH
  linarith only [hH, ha, hb]

end MainTheorem

section Witness

/-- Non-vacuity witness for Theorem 1.1 (`spectralFlow_sub_restrictBilin_eq`) on the separable
infinite-dimensional Hilbert space `ℓ²(ℕ)` (`lp (fun _ : ℕ ↦ ℝ) 2`) with `lpCrossingPath 1`
restricted to `lpZeroCoordHyperplane` on `[-1, 1]`. -/
theorem lp_restriction_spectralFlow_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let Q : ℝ → H →L[ℝ] H →L[ℝ] ℝ := fun s ↦ (lpCrossingPath 1 s).bilinOfOp
    let V : Submodule ℝ H := lpZeroCoordHyperplane.1
    ContinuousOn Q (Set.Icc (-1) 1) ∧
      (∀ s ∈ Set.Icc (-1 : ℝ) 1, (Q s).toBilinForm.IsSymm ∧ (Q s).IsFredholm) ∧
      ContinuousLinearMap.bilinSpectralFlow Q (-1) 1 = 1 ∧
      ContinuousLinearMap.bilinSpectralFlow (fun s ↦ (Q s).restrictBilin V) (-1) 1 = 0 ∧
      ((((Q (-1)).restrictBilin ((Q (-1)).toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex
          ⊤ : ℤ) = 1 ∧
      ((((Q 1).restrictBilin ((Q 1).toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex ⊤ :
          ℤ) = 0 ∧
      (Module.finrank ℝ ↥(V ⊓ (Q (-1)).toBilinForm.orthogonal V) : ℤ) = 0 ∧
      (Module.finrank ℝ ↥(V ⊓ (Q 1).toBilinForm.orthogonal V) : ℤ) = 0 ∧
      (Module.finrank ℝ ↥(V ⊓ (Q (-1)).ker) : ℤ) = 0 ∧
      (Module.finrank ℝ ↥(V ⊓ (Q 1).ker) : ℤ) = 0 := by
  intro H Q V
  have hcontQ : ContinuousOn Q (Set.Icc (-1) 1) :=
    continuousOn_bilinOfOp (continuous_lpCrossingPath 1).continuousOn
  have hFredQ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (Q s).toBilinForm.IsSymm ∧ (Q s).IsFredholm :=
    fun s _ ↦
      ⟨(isSelfAdjoint_rieszOp_iff (Q s)).mp
          (by simpa [Q] using isSelfAdjoint_lpCrossingPath 1 s),
       (isFredholm_rieszOp_iff (Q s)).mp (by simpa [Q] using isFredholm_lpCrossingPath 1 s)⟩
  have hSF : ContinuousLinearMap.bilinSpectralFlow Q (-1) 1 = 1 := by
    rw [bilinSpectralFlow_eq_spectralFlow (ContinuousLinearEquiv.refl ℝ H) Q (-1) 1
      (by norm_num) hcontQ hFredQ]
    rw [spectralFlow_congr_eqOn
      (L₁ := fun s ↦ ((Q s).congrBilin (ContinuousLinearEquiv.refl ℝ H)).rieszOp)
      (L₂ := lpCrossingPath 1) fun s _ ↦ by
        ext1 x; apply ext_inner_right ℝ; intro y; rw [inner_rieszOp_left]; rfl]
    simpa using spectralFlow_lpCrossingPath 1
  let e₀ : H := lp.single 2 0 (1 : ℝ)
  have hmem_V (x : H) : x ∈ V ↔ x 0 = 0 := by
    rw [show V = (ℝ ∙ e₀)ᗮ from coe_lpZeroCoordHyperplane,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪(lp.single 2 0 (1 : ℝ) : H), x⟫_ℝ = 0 ↔ x 0 = 0
    rw [lp.inner_single_left, RCLike.inner_apply, conj_trivial, mul_one]
  have hres_const (s : ℝ) : (Q s).restrictBilin V = (Q 0).restrictBilin V := by
    ext1 u; ext1 v
    simp only [restrictBilin_apply, Q, bilinOfOp_apply]
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    change ⟪lpCrossingPath 1 s (u : H) n, (v : H) n⟫_ℝ =
      ⟪lpCrossingPath 1 0 (u : H) n, (v : H) n⟫_ℝ
    rw [lpCrossingPath_apply, lpCrossingPath_apply]
    by_cases hn : n = 0
    · subst hn; have hu0 : (u : H) 0 = 0 := (hmem_V u.1).mp u.2; simp [hu0]
    · have hn1 : ¬ (n < 1) := by omega
      simp [lpCrossingSeq_def, hn1]
  have hV_closed : IsClosed (V : Set H) := by
    rw [show V = (ℝ ∙ e₀)ᗮ from coe_lpZeroCoordHyperplane]
    exact Submodule.isClosed_orthogonal _
  have : CompleteSpace V := hV_closed.completeSpace_coe
  have : V.CoFG := by
    have heq : (H ⧸ V) ≃ₗ[ℝ] ↥(ℝ ∙ e₀) :=
      V.quotientEquivOrthogonal.toLinearEquiv.trans
        (LinearEquiv.ofEq _ _ (by
          rw [show V = (ℝ ∙ e₀)ᗮ from coe_lpZeroCoordHyperplane,
            Submodule.orthogonal_orthogonal]))
    exact heq.symm.finiteDimensional
  have hSF_V :
      ContinuousLinearMap.bilinSpectralFlow (fun s ↦ (Q s).restrictBilin V) (-1) 1 = 0 := by
    have hcontV := continuousOn_restrictBilin hcontQ V
    have hFredV : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
        ((Q s).restrictBilin V).toBilinForm.IsSymm ∧ ((Q s).restrictBilin V).IsFredholm :=
      fun s hs ↦ ⟨isSymm_toBilinForm_restrictBilin (hFredQ s hs).1 V,
        (hFredQ s hs).2.restrictBilin hV_closed⟩
    rw [bilinSpectralFlow_eq_spectralFlow (ContinuousLinearEquiv.refl ℝ V) _ (-1) 1
      (by norm_num) hcontV hFredV]
    rw [spectralFlow_congr_eqOn
      (L₁ := fun s ↦ (((Q s).restrictBilin V).congrBilin
        (ContinuousLinearEquiv.refl ℝ V)).rieszOp)
      (L₂ := fun _ ↦ ((Q 0).restrictBilin V).rieszOp) fun s _ ↦ by
        ext1 x; apply ext_inner_right ℝ; intro y
        rw [inner_rieszOp_left, inner_rieszOp_left, congrBilin_apply,
          ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.refl_apply]
        change ((Q s).restrictBilin V x) y = ((Q 0).restrictBilin V x) y
        rw [hres_const s]]
    exact spectralFlow_const _ _ _
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun z : H ↦ z 0) h; simp [e₀, lp.single_apply] at this
  have hsymQ (s : ℝ) : (Q s).toBilinForm.IsSymm :=
    (isSelfAdjoint_rieszOp_iff (Q s)).mp (by simpa [Q] using isSelfAdjoint_lpCrossingPath 1 s)
  have horth_eq (s : ℝ) (hs : s ≠ 0) :
      (Q s).toBilinForm.orthogonal V = Submodule.span ℝ {e₀} := by
    ext w; simp only [LinearMap.BilinForm.mem_orthogonal_iff, toBilinForm_apply,
      Submodule.mem_span_singleton]
    refine ⟨fun hw ↦ ⟨w 0, ?_⟩, fun ⟨c, hc⟩ v hv ↦ ?_⟩
    · apply lp.ext; ext n; by_cases hn : n = 0
      · subst hn
        change w 0 * (lp.single 2 0 (1 : ℝ) : H) 0 = w 0
        rw [lp.single_apply, Pi.single_eq_same, mul_one]
      · have he_n : (lp.single 2 n (1 : ℝ) : H) ∈ V := by
          rw [hmem_V, lp.single_apply, Pi.single_eq_of_ne (Ne.symm hn)]
        have h0 : Q s w (lp.single 2 n (1 : ℝ)) = 0 :=
          (isSymm_toBilinForm_iff.mp (hsymQ s) w _).trans (hw _ he_n)
        dsimp only [Q] at h0
        rw [bilinOfOp_apply, lp.inner_eq_tsum] at h0
        have hterm (m : ℕ) :
            ⟪lpCrossingPath 1 s w m, (lp.single 2 n (1 : ℝ) : H) m⟫_ℝ =
              if m = n then lpCrossingSeq 1 s n * w n else 0 := by
          by_cases hm : m = n
          · subst hm; simp [lpCrossingPath_apply, lp.single_apply]
          · simp [lp.single_apply, hm]
        rw [tsum_congr hterm, tsum_ite_eq] at h0
        have hn1 : ¬ (n < 1) := by omega
        have hseq : lpCrossingSeq 1 s n = if Even (n - 1) then 1 else -1 := by
          simp [lpCrossingSeq_def, hn1]
        have hseq0 : lpCrossingSeq 1 s n ≠ 0 := by rw [hseq]; split_ifs <;> norm_num
        have hwn0 : w n = 0 := (mul_eq_zero.mp h0).resolve_left hseq0
        change w 0 * (lp.single 2 0 (1 : ℝ) : H) n = w n
        rw [lp.single_apply, Pi.single_eq_of_ne hn, mul_zero, hwn0]
    · subst hc; rw [map_smul, smul_eq_mul]
      have hQv : Q s v e₀ = 0 := by
        rw [isSymm_toBilinForm_iff.mp (hsymQ s)]
        dsimp only [Q]; rw [bilinOfOp_apply, lp.inner_eq_tsum]
        have hterm (n : ℕ) : ⟪lpCrossingPath 1 s e₀ n, v n⟫_ℝ = 0 := by
          rw [lpCrossingPath_apply]; by_cases hn : n = 0
          · subst hn; rw [(hmem_V v).mp hv]; simp
          · simp [e₀, lp.single_apply, hn]
        rw [tsum_congr hterm, tsum_zero]
      rw [hQv, mul_zero]
  have he₀_not_V : e₀ ∉ V := by rw [hmem_V]; simp [e₀, lp.single_apply]
  have hV_inf (s : ℝ) (hs : s ≠ 0) : V ⊓ (Q s).toBilinForm.orthogonal V = ⊥ := by
    rw [horth_eq s hs, Submodule.eq_bot_iff]; rintro x ⟨hxV, hxS⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxS
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd ((Submodule.smul_mem_iff V hc).mp hxV) he₀_not_V
  have hker_s (s : ℝ) (hs : s ≠ 0) : (Q s).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    apply lp.ext; ext n
    have h0 := DFunLike.congr_fun (show Q s x = 0 from hx) (lp.single 2 n (1 : ℝ))
    dsimp only [Q] at h0
    rw [bilinOfOp_apply, lp.inner_eq_tsum] at h0
    have hterm (m : ℕ) :
        ⟪lpCrossingPath 1 s x m, (lp.single 2 n (1 : ℝ) : H) m⟫_ℝ =
          if m = n then lpCrossingSeq 1 s n * x n else 0 := by
      by_cases hm : m = n
      · subst hm; simp [lpCrossingPath_apply, lp.single_apply]
      · simp [lp.single_apply, hm]
    rw [tsum_congr hterm, tsum_ite_eq] at h0
    have hseq0 : lpCrossingSeq 1 s n ≠ 0 := by
      rw [lpCrossingSeq_def]; split_ifs <;> [exact hs; norm_num; norm_num]
    exact (mul_eq_zero.mp h0).resolve_left hseq0
  have hQe₀ (s : ℝ) : Q s e₀ e₀ = s := by
    dsimp only [Q]; rw [bilinOfOp_apply, lp.inner_eq_tsum]
    have hterm (n : ℕ) : ⟪lpCrossingPath 1 s e₀ n, e₀ n⟫_ℝ = if n = 0 then s else 0 := by
      by_cases hn : n = 0
      · subst hn; simp [lpCrossingPath_apply, lpCrossingSeq_def, e₀, lp.single_apply]
      · simp [lpCrossingPath_apply, e₀, lp.single_apply, hn]
    rw [tsum_congr hterm, tsum_ite_eq]
  have hind_neg1 :
      (((Q (-1)).restrictBilin ((Q (-1)).toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex ⊤ =
        1 := by
    have hmem_e0 : e₀ ∈ (Q (-1)).toBilinForm.orthogonal V := by
      rw [horth_eq (-1) (by norm_num)]; exact Submodule.mem_span_singleton_self e₀
    have hspan_top : (⊤ : Submodule ℝ ↥((Q (-1)).toBilinForm.orthogonal V)) =
        Submodule.span ℝ {⟨e₀, hmem_e0⟩} := by
      symm; rw [eq_top_iff]; rintro ⟨x, hx⟩ _
      rw [horth_eq (-1) (by norm_num)] at hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
    let e₀U : ↥((Q (-1)).toBilinForm.orthogonal V) := ⟨e₀, hmem_e0⟩
    have he₀U_ne : e₀U ≠ 0 := fun h ↦ he₀_ne (congrArg Subtype.val h)
    have hle1 :
        BilinForm.negInertiaIndex
            (((Q (-1)).restrictBilin ((Q (-1)).toBilinForm.orthogonal V)).toBilinForm) ⊤ ≤ 1 := by
      have hfin : FiniteDimensional ℝ ↥((Q (-1)).toBilinForm.orthogonal V) := by
        rw [horth_eq (-1) (by norm_num)]; infer_instance
      refine LinearMap.BilinForm.negInertiaIndex_le_of_forall_le 1 fun W _ _ _ ↦ ?_
      have hdim_U : Module.finrank ℝ ↥((Q (-1)).toBilinForm.orthogonal V) = 1 := by
        rw [← finrank_top, hspan_top, finrank_span_singleton he₀U_ne]
      exact le_trans (Submodule.finrank_le W) hdim_U.le
    have hge1 :
        1 ≤ BilinForm.negInertiaIndex
            (((Q (-1)).restrictBilin ((Q (-1)).toBilinForm.orthogonal V)).toBilinForm) ⊤ := by
      have hfin : FiniteDimensional ℝ ↥((Q (-1)).toBilinForm.orthogonal V) := by
        rw [horth_eq (-1) (by norm_num)]; infer_instance
      have hspan_neg :
          (((Q (-1)).restrictBilin ((Q (-1)).toBilinForm.orthogonal V)).toBilinForm).IsNegDefOn
            (Submodule.span ℝ {e₀U}) := by
        intro x hx hx0
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        have hc : c ≠ 0 := fun h ↦ hx0 (by simp [h])
        have hsq : 0 < c * c := mul_self_pos.mpr hc
        change Q (-1) (c • e₀) (c • e₀) < 0
        rw [map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul, hQe₀]; nlinarith only [hsq]
      calc (1 : ℕ) = Module.finrank ℝ ↥(Submodule.span ℝ {e₀U}) :=
            (finrank_span_singleton he₀U_ne).symm
        _ ≤ _ := LinearMap.BilinForm.finrank_le_negInertiaIndex
            (LinearMap.BilinForm.negDefDims_bddAbove_of_finite _ ⊤) le_top hspan_neg
    omega
  have hind_1 :
      (((Q 1).restrictBilin ((Q 1).toBilinForm.orthogonal V)).toBilinForm).negInertiaIndex ⊤ =
        0 := by
    have hfin : FiniteDimensional ℝ ↥((Q 1).toBilinForm.orthogonal V) := by
      rw [horth_eq 1 (by norm_num)]; infer_instance
    refine Nat.eq_zero_of_le_zero (LinearMap.BilinForm.negInertiaIndex_le_of_forall_le 0
      fun W _ _ hWNeg ↦ ?_)
    have hbot : W = ⊥ := (Submodule.eq_bot_iff W).mpr fun x hx ↦ by
      by_contra hne
      have hlt : Q 1 (x : H) (x : H) < 0 := hWNeg x hx hne
      have hx_span : (x : H) ∈ Submodule.span ℝ {e₀} := by
        rw [← horth_eq 1 (by norm_num)]; exact x.2
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx_span
      rw [← hc, map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul, hQe₀] at hlt
      nlinarith only [hlt, mul_self_nonneg c]
    rw [hbot, finrank_bot]
  refine ⟨hcontQ, hFredQ, hSF, hSF_V, by exact_mod_cast hind_neg1, by exact_mod_cast hind_1,
    by rw [hV_inf (-1) (by norm_num), finrank_bot, Nat.cast_zero],
    by rw [hV_inf 1 (by norm_num), finrank_bot, Nat.cast_zero],
    by rw [hker_s (-1) (by norm_num), inf_bot_eq, finrank_bot, Nat.cast_zero],
    by rw [hker_s 1 (by norm_num), inf_bot_eq, finrank_bot, Nat.cast_zero]⟩

end Witness

end Papers.arxiv_2410_06930

end
