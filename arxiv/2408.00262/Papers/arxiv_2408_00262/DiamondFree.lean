module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim de Groot, Ian Shillito, Ranald
   Clouston, "Semantical Analysis of Intuitionistic Modal Logics between CK and IK",
   arXiv:2408.00262 (v3), https://arxiv.org/abs/2408.00262v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00262.Prerequisites.Logic.Intuitionistic.Modal.DiamondFree
public import Papers.arxiv_2408_00262.CanonicalCK
public import Papers.arxiv_2408_00262.Correspondence

/-!
# Comparison of Diamond-Free Fragments and Conservativity over $\mathsf{CK}_{\Box}$

Formalization of Section VII (`\label{sec:diamond-free}`, lines 1788–1955) of Jim de Groot,
Ian Shillito, and Ranald Clouston, *Semantical Analysis of Intuitionistic Modal Logics between
CK and IK*, `arXiv:2408.00262v3` (`LICS2025-revision.tex`).
All declarations and proofs hold unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Semantic conservativity via frame transformations**:
  `isConservativeOverCKBox_of_frameTransform`, `isConservativeOverCKBox_of_forall_derives`.
- **Conservativity of $\mathsf{CK} \oplus \mathrm{C}_\Diamond \oplus \mathrm{I}_{\Diamond\Box}$**:
  `cdIdbFrameFormer`, `cdIdbFrameFormer_satisfiesCdStrong`, `cdIdbFrameFormer_satisfiesIdbCorr`,
  `cdIdbValuationFormer`, `cdIdbValuationEquiv`, `cdIdbFrameFormer_forces_boxFormula_iff`,
  `cdIdbFrameFormer_forces_iff_of_isDiamondFree`, `ckCdIdb_isConservativeOverCKBox`,
  `ckIdb_isConservativeOverCKBox`.
- **Conservativity of $\mathsf{CK} \oplus \mathrm{C}_\Diamond \oplus \mathrm{N}_\Diamond$**:
  `TwinWorld`, `twinProj`, `cdNdFrameFormer`, `cdNdFrameFormer_satisfiesNdCorr`,
  `cdNdFrameFormer_satisfiesCdCorr`, `cdNdValuationFormer`,
  `cdNdFrameFormer_forces_boxFormula_iff`, `cdNdFrameFormer_forces_iff_of_isDiamondFree`,
  `ckCdNd_isConservativeOverCKBox`, `ckNdCd_isConservativeOverCKBox`,
  `ckCd_isConservativeOverCKBox`, `wk_isConservativeOverCKBox`.
- **Grefe's formula, non-conservativity, and complete characterization**:
  `grefeBoxFormula`, `ckNdIdb_derives_grefeFormula`, `ik_derives_grefeFormula`, `GrefeWorld`,
  `grefeCounterFrame`, `not_ckBoxDerives_grefeFormula`, `not_isConservativeOverCKBox_ckNdIdb`,
  `not_isConservativeOverCKBox_ik`, `conservative_over_ckBox_iff`.
- **Comparison of non-conservative extensions and open problems**:
  `ckNdIdb_diamondFreeFragmentSub_ik`, `OpenQuestion1Coincidence`,
  `OpenQuestion1FinAxiomatizableLeft`, `OpenQuestion1FinAxiomatizableRight`,
  `openQuestion1FinAxiomatizable_iff_of_coincidence`.

## Source correspondence

- `LICS2025-revision.tex`, Section VII
  (`\label{sec:diamond-free}`, lines 1788–1955):
  - Conservativity definitions and semantic strategy (lines 1793–1824):
    `IntModalFormula.IsConservativeOverCKBox`, `isConservativeOverCKBox_of_frameTransform`.
  - Proposition `\label{prop:k34}` (lines 1810–1859): `cdIdbFrameFormer`,
    `cdIdbFrameFormer_satisfiesCdStrong`, `cdIdbFrameFormer_satisfiesIdbCorr`,
    `cdIdbValuationFormer`, `cdIdbValuationEquiv`, `cdIdbFrameFormer_forces_boxFormula_iff`,
    `cdIdbFrameFormer_forces_iff_of_isDiamondFree`, `ckCdIdb_isConservativeOverCKBox`,
    `ckIdb_isConservativeOverCKBox`.
  - Proposition `\label{prop:k35}` (lines 1874–1920): `TwinWorld`, `twinProj`,
    `cdNdFrameFormer`, `cdNdFrameFormer_satisfiesNdCorr`, `cdNdFrameFormer_satisfiesCdCorr`,
    `cdNdValuationFormer`, `cdNdFrameFormer_forces_boxFormula_iff`,
    `cdNdFrameFormer_forces_iff_of_isDiamondFree`, `ckCdNd_isConservativeOverCKBox`,
    `ckCd_isConservativeOverCKBox`, `wk_isConservativeOverCKBox`.
  - Theorem `\label{thm:conservative}` and Grefe separation (lines 1924–1941):
    `grefeBoxFormula`, `ckNdIdb_derives_grefeFormula`, `ik_derives_grefeFormula`,
    `GrefeWorld`, `grefeCounterFrame`, `not_ckBoxDerives_grefeFormula`,
    `not_isConservativeOverCKBox_ckNdIdb`, `not_isConservativeOverCKBox_ik`,
    `conservative_over_ckBox_iff`.
  - Open Question `\label{open:1}` (lines 1943–1952): `ckNdIdb_diamondFreeFragmentSub_ik`,
    `OpenQuestion1Coincidence`, `OpenQuestion1FinAxiomatizableLeft`,
    `OpenQuestion1FinAxiomatizableRight`, `openQuestion1FinAxiomatizable_iff_of_coincidence`.
-/

public section

namespace Papers.arxiv_2408_00262

open PaperLib.IntuitionisticModal

universe u w

/-! ### General Semantic Conservativity Principle via Frame Transformations -/

section SemanticConservativity
variable {P : Type u}

/-- The exploding world `F.expl` forces every box-only formula `φ : IntBoxFormula P`. -/
theorem forces_boxFormula_expl {W : Type w} (F : CKFrame W) (V : CKValuation P F)
    (φ : IntBoxFormula P) : IntBoxFormula.CKForces F V F.expl φ :=
  (IntBoxFormula.ckForces_toIntModalFormula_iff F V F.expl φ).mp
    (IntModalFormula.ckForces_expl F V φ.toIntModalFormula)

/-- Semantic conservativity criterion over $\mathsf{CK}_{\Box}$: if for every $\mathsf{CK}$-frame
`F`, valuation `V`, and world `x`, there exist a frame `F'` validating `Ax`, a valuation `V'`, and
a world `x'` forcing the exact same `IntBoxFormula`s as `(F, V)` at `x`, then
$\mathsf{CK} \oplus \mathrm{Ax}$ is a conservative extension of $\mathsf{CK}_{\Box}$. -/
theorem isConservativeOverCKBox_of_frameTransform {Ax : Set (IntModalFormula P)}
    (htrans : ∀ {W : Type u} (F : CKFrame W) (V : CKValuation P F) (x : W),
      ∃ (W' : Type u) (F' : CKFrame W') (V' : CKValuation P F') (x' : W'),
        IntModalFormula.ValidOnFrameAxioms F' Ax ∧
          ∀ ψ : IntBoxFormula P,
            IntBoxFormula.CKForces F' V' x' ψ ↔ IntBoxFormula.CKForces F V x ψ) :
    IntModalFormula.IsConservativeOverCKBox Ax := by
  rw [IntModalFormula.isConservativeOverCKBox_iff]
  intro Γ φ
  refine ⟨fun hder ↦ ckBox_strong_completeness fun F V x hΓ ↦ ?_,
    fun hbox ↦ (CKDerives.toIntModalFormula_ckBoxDerives hbox).mono_ax (Set.empty_subset Ax)⟩
  obtain ⟨W', F', V', x', hvalid, hiff⟩ := htrans F V x
  refine (hiff φ).mp ((IntBoxFormula.ckForces_toIntModalFormula_iff F' V' x' φ).mp ?_)
  refine CKDerives.ckForces_of_forall_ckForces hvalid hder ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  exact (IntBoxFormula.ckForces_toIntModalFormula_iff F' V' x' ψ).mpr ((hiff ψ).mpr (hΓ ψ hψ))

/-- Sublogic conservativity under derivability: if every axiom in `Ax₁` is derivable from `∅` in
`CKDerives Ax₂` and `Ax₂` is conservative over $\mathsf{CK}_{\Box}$, then `Ax₁` is conservative
over $\mathsf{CK}_{\Box}$. -/
theorem isConservativeOverCKBox_of_forall_derives {Ax₁ Ax₂ : Set (IntModalFormula P)}
    (hder : ∀ α ∈ Ax₁, CKDerives Ax₂ ∅ α) (hcons : IntModalFormula.IsConservativeOverCKBox Ax₂) :
    IntModalFormula.IsConservativeOverCKBox Ax₁ := by
  have hsub : ∀ {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P},
      CKDerives Ax₁ Γ φ → CKDerives Ax₂ Γ φ := by
    intro Γ φ h
    induction h with
    | hyp hm => exact .hyp hm
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | axExt hm =>
      rcases IntModalFormula.mem_substClosure_iff.mp hm with ⟨α, hα, σ, rfl⟩
      have hα' := (hder α hα).subst σ
      rw [Set.image_empty] at hα'
      exact hα'.mono (Set.empty_subset _)
    | nec _ ih => exact .nec ih
    | _ =>
      first
      | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ | exact .axC3 _ _
      | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _
      | exact .axKd _ _
  rw [IntModalFormula.isConservativeOverCKBox_iff] at hcons ⊢
  exact fun Γ φ ↦ ⟨fun h ↦ (hcons Γ φ).mp (hsub h),
    fun h ↦ (CKDerives.toIntModalFormula_ckBoxDerives h).mono_ax (Set.empty_subset Ax₁)⟩

end SemanticConservativity

/-! ### Frame Transformation for $\mathsf{CK} \oplus \mathrm{C}_\Diamond \oplus
\mathrm{I}_{\Diamond\Box}$ -/

section CdIdbConservativity
variable {P : Type u} {W : Type w}

/-- Frame transformation mapping a $\mathsf{CK}$-frame `F = (W, expl, ≤, R)` to
`F' = (W, expl, ≼, ℛ)` where `x ≼ y ↔ x ≤ y ∨ y = expl` and `x ℛ y ↔ x R y ∨ y = expl`, making
`expl` a top element under `≼` and modally accessible from every world. -/
def cdIdbFrameFormer (F : CKFrame W) : CKFrame W where
  le x y := F.le x y ∨ y = F.expl
  le_refl x := Or.inl (F.le_refl x)
  le_trans hxy hyz :=
    hyz.elim
      (fun hyz' ↦ hxy.elim (fun hxy' ↦ Or.inl (F.le_trans hxy' hyz'))
        (fun hye ↦ Or.inr (F.eq_of_expl_le (hye ▸ hyz'))))
      Or.inr
  expl := F.expl
  eq_of_expl_le hx := hx.elim F.eq_of_expl_le id
  rel x y := F.rel x y ∨ y = F.expl
  rel_expl_iff := ⟨fun h ↦ h.elim F.rel_expl_iff.mp id, Or.inr⟩

/-- Intuitionistic accessibility on `cdIdbFrameFormer F`. -/
@[simp, grind =] theorem cdIdbFrameFormer_le (F : CKFrame W) (x y : W) :
    (cdIdbFrameFormer F).le x y ↔ F.le x y ∨ y = F.expl := by rfl
/-- Designated exploding world of `cdIdbFrameFormer F`. -/
@[simp, grind =] theorem cdIdbFrameFormer_expl (F : CKFrame W) :
    (cdIdbFrameFormer F).expl = F.expl := by rfl
/-- Modal accessibility on `cdIdbFrameFormer F`. -/
@[simp, grind =] theorem cdIdbFrameFormer_rel (F : CKFrame W) (x y : W) :
    (cdIdbFrameFormer F).rel x y ↔ F.rel x y ∨ y = F.expl := by rfl

/-- Every world in `cdIdbFrameFormer F` intuitionistically and modally accesses `F.expl`, so
`cdIdbFrameFormer F` satisfies `CKFrame.SatisfiesCdStrong`. -/
theorem cdIdbFrameFormer_satisfiesCdStrong (F : CKFrame W) :
    (cdIdbFrameFormer F).SatisfiesCdStrong := by
  rw [CKFrame.satisfiesCdStrong_iff]
  exact fun _ _ _ _ _ ↦ ⟨F.expl, Or.inr rfl, Or.inr rfl⟩
/-- `cdIdbFrameFormer F` satisfies `SatisfiesCdSuff`. -/
theorem cdIdbFrameFormer_satisfiesCdSuff (F : CKFrame W) :
    SatisfiesCdSuff (cdIdbFrameFormer F) :=
  satisfiesCdSuff_of_cdStrong (cdIdbFrameFormer_satisfiesCdStrong F)
/-- `cdIdbFrameFormer F` satisfies `SatisfiesCdCorr`. -/
theorem cdIdbFrameFormer_satisfiesCdCorr (F : CKFrame W) :
    SatisfiesCdCorr (cdIdbFrameFormer F) :=
  satisfiesCdCorr_of_cdSuff (cdIdbFrameFormer_satisfiesCdSuff F)
/-- `cdIdbFrameFormer F` validates every schema instance `axCdSchema φ ψ`. -/
theorem cdIdbFrameFormer_validOnFrame_axCdSchema (F : CKFrame W) (φ ψ : IntModalFormula P) :
    IntModalFormula.ValidOnFrame (cdIdbFrameFormer F) (IntModalFormula.axCdSchema φ ψ) :=
  validOnFrame_axCdSchema_of_cdCorr (cdIdbFrameFormer_satisfiesCdCorr F) φ ψ
/-- `cdIdbFrameFormer F` validates `axCdFormula p q` for any propositional variables `p, q`. -/
theorem cdIdbFrameFormer_validOnFrame_axCd (F : CKFrame W) (p q : P) :
    IntModalFormula.ValidOnFrame (cdIdbFrameFormer F) (IntModalFormula.axCdFormula p q) :=
  validOnFrame_axCdFormula_of_cdCorr (cdIdbFrameFormer_satisfiesCdCorr F) p q

/-- `cdIdbFrameFormer F` satisfies the exact Fischer Servi correspondence condition
`SatisfiesIdbCorr`: whenever `x ℛ y ≼ z`, choosing `u = x` and `v = y` yields `x ≼ x ℛ y ≼ z`
while every `s ≽ x` modally accesses `expl`. -/
theorem cdIdbFrameFormer_satisfiesIdbCorr (F : CKFrame W) :
    SatisfiesIdbCorr (cdIdbFrameFormer F) := by
  rw [satisfiesIdbCorr_iff]
  exact fun x y z hxy hyz _ ↦
    ⟨x, y, (cdIdbFrameFormer F).le_refl x, hxy, hyz, fun _ _ ↦ Or.inl (by simp)⟩
/-- `cdIdbFrameFormer F` validates every schema instance `axIdbSchema φ ψ`. -/
theorem cdIdbFrameFormer_validOnFrame_axIdbSchema (F : CKFrame W) (φ ψ : IntModalFormula P) :
    IntModalFormula.ValidOnFrame (cdIdbFrameFormer F) (IntModalFormula.axIdbSchema φ ψ) :=
  validOnFrame_axIdbSchema_of_idbCorr (cdIdbFrameFormer_satisfiesIdbCorr F) φ ψ
/-- `cdIdbFrameFormer F` validates `axIdbFormula p q` for any propositional variables `p, q`. -/
theorem cdIdbFrameFormer_validOnFrame_axIdb (F : CKFrame W) (p q : P) :
    IntModalFormula.ValidOnFrame (cdIdbFrameFormer F) (IntModalFormula.axIdbFormula p q) :=
  validOnFrame_axIdbFormula_of_idbCorr (cdIdbFrameFormer_satisfiesIdbCorr F) p q
/-- `cdIdbFrameFormer F` is a frame for
$\mathsf{CK} \oplus \mathrm{C}_\Diamond \oplus \mathrm{I}_{\Diamond\Box}$, validating
`{axCdFormula p q, axIdbFormula p q}`. -/
theorem cdIdbFrameFormer_validOnFrameAxioms_cdIdb (F : CKFrame W) (p q : P) :
    IntModalFormula.ValidOnFrameAxioms (cdIdbFrameFormer F)
      {IntModalFormula.axCdFormula p q, IntModalFormula.axIdbFormula p q} := by
  rw [IntModalFormula.validOnFrameAxioms_iff]
  rintro _ (rfl | rfl)
  · exact cdIdbFrameFormer_validOnFrame_axCd F p q
  · exact cdIdbFrameFormer_validOnFrame_axIdb F p q

/-- Transport a valuation `V : CKValuation P F` identically onto `cdIdbFrameFormer F`, using the
fact that `F.expl ∈ V p` absorbs all newly added pairs `x ≼ F.expl`. -/
def cdIdbValuationFormer {F : CKFrame W} (V : CKValuation P F) :
    CKValuation P (cdIdbFrameFormer F) where
  val := V
  val_upper p {_ _} hxy hx := hxy.elim (fun h ↦ V.upper p h hx) (fun hy ↦ hy ▸ V.expl_mem_coe p)
  expl_mem p := V.expl_mem_coe p
/-- Underlying function of `cdIdbValuationFormer V`. -/
theorem coe_cdIdbValuationFormer {F : CKFrame W} (V : CKValuation P F) :
    (cdIdbValuationFormer V : P → Set W) = V := by rfl
/-- Pointwise evaluation of `cdIdbValuationFormer V`. -/
@[simp, grind =] theorem cdIdbValuationFormer_apply {F : CKFrame W} (V : CKValuation P F)
    (p : P) : cdIdbValuationFormer V p = V p := by rfl

/-- Valuations on `F` and on `cdIdbFrameFormer F` coincide identically. -/
def cdIdbValuationEquiv (P : Type u) (F : CKFrame W) :
    CKValuation P F ≃ CKValuation P (cdIdbFrameFormer F) where
  toFun := cdIdbValuationFormer
  invFun V' :=
    { val := V'
      val_upper := fun p {_ _} hxy hx ↦ V'.upper p (Or.inl hxy) hx
      expl_mem := V'.expl_mem_coe }
  left_inv V := by cases V; rfl
  right_inv V' := by cases V'; rfl
/-- Evaluation of `cdIdbValuationEquiv` in the forward direction. -/
@[simp] theorem cdIdbValuationEquiv_apply (P : Type u) (F : CKFrame W) (V : CKValuation P F) :
    cdIdbValuationEquiv P F V = cdIdbValuationFormer V := by rfl

/-- Diamond-free forcing invariance for `cdIdbFrameFormer`: a world `x` forces a box-only formula
`φ : IntBoxFormula P` in `(cdIdbFrameFormer F, cdIdbValuationFormer V)` if and only if `x` forces
`φ` in `(F, V)`. -/
theorem cdIdbFrameFormer_forces_boxFormula_iff {F : CKFrame W} (V : CKValuation P F) (x : W)
    (φ : IntBoxFormula P) :
    IntBoxFormula.CKForces (cdIdbFrameFormer F) (cdIdbValuationFormer V) x φ ↔
      IntBoxFormula.CKForces F V x φ := by
  induction φ generalizing x with
  | var p => simp
  | bot => simp
  | and ψ χ ih₁ ih₂ => simp only [IntBoxFormula.ckForces_and, ih₁, ih₂]
  | or ψ χ ih₁ ih₂ => simp only [IntBoxFormula.ckForces_or, ih₁, ih₂]
  | imp ψ χ ih₁ ih₂ =>
    simp only [IntBoxFormula.ckForces_imp, cdIdbFrameFormer_le]
    refine ⟨fun h y hxy hyψ ↦ (ih₂ y).mp (h (Or.inl hxy) ((ih₁ y).mpr hyψ)),
      fun h y hxy hyψ ↦ hxy.elim
        (fun hxy' ↦ (ih₂ y).mpr (h hxy' ((ih₁ y).mp hyψ)))
        (fun hye ↦ hye ▸ forces_boxFormula_expl (cdIdbFrameFormer F) (cdIdbValuationFormer V) χ)⟩
  | box ψ ih =>
    simp only [IntBoxFormula.ckForces_box, cdIdbFrameFormer_le, cdIdbFrameFormer_rel]
    refine ⟨fun h y z hxy hyz ↦ (ih z).mp (h (Or.inl hxy) (Or.inl hyz)),
      fun h y z hxy hyz ↦ hyz.elim
        (fun hyz' ↦ hxy.elim (fun hxy' ↦ (ih z).mpr (h hxy' hyz')) fun hye ↦ by
          have hze : z = F.expl := F.rel_expl_iff.mp (hye ▸ hyz')
          exact hze ▸ forces_boxFormula_expl (cdIdbFrameFormer F) (cdIdbValuationFormer V) ψ)
        (fun hze ↦ hze ▸ forces_boxFormula_expl (cdIdbFrameFormer F) (cdIdbValuationFormer V) ψ)⟩

/-- Modal forcing invariance for `cdIdbFrameFormer` on all diamond-free formulas
`ψ : IntModalFormula P`. -/
theorem cdIdbFrameFormer_forces_iff_of_isDiamondFree {F : CKFrame W} (V : CKValuation P F)
    (x : W) {ψ : IntModalFormula P} (hψ : ψ.IsDiamondFree) :
    IntModalFormula.CKForces (cdIdbFrameFormer F) (cdIdbValuationFormer V) x ψ ↔
      IntModalFormula.CKForces F V x ψ := by
  conv_lhs => rw [← IntModalFormula.toIntModalFormula_eraseDiaBot_of_isDiamondFree hψ]
  conv_rhs => rw [← IntModalFormula.toIntModalFormula_eraseDiaBot_of_isDiamondFree hψ]
  rw [IntBoxFormula.ckForces_toIntModalFormula_iff, IntBoxFormula.ckForces_toIntModalFormula_iff]
  exact cdIdbFrameFormer_forces_boxFormula_iff V x ψ.eraseDiaBot

/-- **Conservativity of $\mathsf{CK} \oplus \mathrm{C}_\Diamond \oplus \mathrm{I}_{\Diamond\Box}$
over $\mathsf{CK}_{\Box}$**: the diamond-free fragment of
$\mathsf{CK} \oplus \mathrm{C}_\Diamond \oplus \mathrm{I}_{\Diamond\Box}$ coincides with
$\mathsf{CK}_{\Box}$. -/
theorem ckCdIdb_isConservativeOverCKBox (p q : P) :
    IntModalFormula.IsConservativeOverCKBox
      ({IntModalFormula.axCdFormula p q, IntModalFormula.axIdbFormula p q} :
        Set (IntModalFormula P)) :=
  isConservativeOverCKBox_of_frameTransform fun F V x ↦
    ⟨_, cdIdbFrameFormer F, cdIdbValuationFormer V, x,
      cdIdbFrameFormer_validOnFrameAxioms_cdIdb F p q,
      cdIdbFrameFormer_forces_boxFormula_iff V x⟩
/-- Coincidence of the diamond-free fragments of
$\mathsf{CK} \oplus \mathrm{C}_\Diamond \oplus \mathrm{I}_{\Diamond\Box}$ and $\mathsf{CK}$. -/
theorem ckCdIdb_sameDiamondFreeFragment_ck (p q : P) :
    IntModalFormula.SameDiamondFreeFragment
      ({IntModalFormula.axCdFormula p q, IntModalFormula.axIdbFormula p q} :
        Set (IntModalFormula P)) ∅ :=
  IntModalFormula.isConservativeOverCKBox_iff_sameDiamondFreeFragment_empty.mp
    (ckCdIdb_isConservativeOverCKBox p q)
/-- **Conservativity of $\mathsf{CK} \oplus \mathrm{I}_{\Diamond\Box}$ over
$\mathsf{CK}_{\Box}$**. -/
theorem ckIdb_isConservativeOverCKBox (p q : P) :
    IntModalFormula.IsConservativeOverCKBox
      ({IntModalFormula.axIdbFormula p q} : Set (IntModalFormula P)) :=
  (ckCdIdb_isConservativeOverCKBox p q).mono (by simp)
/-- Coincidence of the diamond-free fragments of $\mathsf{CK} \oplus \mathrm{I}_{\Diamond\Box}$
and $\mathsf{CK}$. -/
theorem ckIdb_sameDiamondFreeFragment_ck (p q : P) :
    IntModalFormula.SameDiamondFreeFragment
      ({IntModalFormula.axIdbFormula p q} : Set (IntModalFormula P)) ∅ :=
  IntModalFormula.isConservativeOverCKBox_iff_sameDiamondFreeFragment_empty.mp
    (ckIdb_isConservativeOverCKBox p q)

end CdIdbConservativity

/-! ### Twin-World Frame Transformation for $\mathsf{CK} \oplus \mathrm{C}_\Diamond \oplus
\mathrm{N}_\Diamond$ -/

section CdNdConservativity
variable {P : Type u} {W : Type w}

/-- Disjoint-union carrier `X ∪ X^+` of the twin-world frame construction for `F : CKFrame W`,
consisting of original worlds `Sum.inl x` (`x ∈ W`) and non-exploding twin copies
`Sum.inr ⟨x, hx⟩` (`x ∈ W \ {F.expl}`). -/
abbrev TwinWorld (F : CKFrame W) : Type w :=
  W ⊕ {x : W // x ≠ F.expl}

/-- Canonical projection `twinProj : TwinWorld F → W` sending both `x` and its twin copy `x^+` to
`x`. -/
def twinProj {F : CKFrame W} : TwinWorld F → W
  | Sum.inl x => x
  | Sum.inr x => x.1
/-- Definitional expansion of `twinProj`. -/
theorem twinProj_def {F : CKFrame W} (a : TwinWorld F) :
    twinProj a = match a with | Sum.inl x => x | Sum.inr x => x.1 := by cases a <;> rfl
/-- `twinProj` on an original world `Sum.inl x`. -/
@[simp, grind =] theorem twinProj_inl {F : CKFrame W} (x : W) :
    twinProj (F := F) (Sum.inl x) = x := by rfl
/-- `twinProj` on a twin world `Sum.inr x`. -/
@[simp, grind =] theorem twinProj_inr {F : CKFrame W} (x : {x : W // x ≠ F.expl}) :
    twinProj (F := F) (Sum.inr x) = x.1 := by rfl
/-- Every twin copy `Sum.inr x` projects to a non-exploding world of `F`. -/
theorem twinProj_inr_ne_expl {F : CKFrame W} (x : {x : W // x ≠ F.expl}) :
    twinProj (F := F) (Sum.inr x) ≠ F.expl := x.2
/-- A world `a : TwinWorld F` projects to `F.expl` if and only if `a = Sum.inl F.expl`. -/
@[simp, grind =] theorem twinProj_eq_expl_iff {F : CKFrame W} {a : TwinWorld F} :
    twinProj a = F.expl ↔ a = Sum.inl F.expl := by
  rcases a with x | ⟨x, hx⟩
  · exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
  · exact ⟨fun h ↦ False.elim (hx h), nofun⟩

/-- Twin-world frame transformation `cdNdFrameFormer F` on `TwinWorld F`, equipping `X ∪ X^+`
with the lifted intuitionistic preorder `a ≼ b ↔ twinProj a ≤ twinProj b`, exploding world
`Sum.inl F.expl`, and modal relation restricted to original worlds `Sum.inl x R Sum.inl y`. -/
def cdNdFrameFormer (F : CKFrame W) : CKFrame (TwinWorld F) where
  le a b := F.le (twinProj a) (twinProj b)
  le_refl a := F.le_refl (twinProj a)
  le_trans h₁ h₂ := F.le_trans h₁ h₂
  expl := Sum.inl F.expl
  eq_of_expl_le h := twinProj_eq_expl_iff.mp (F.eq_of_expl_le h)
  rel a b := ∃ x y : W, a = Sum.inl x ∧ b = Sum.inl y ∧ F.rel x y
  rel_expl_iff {b} := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_, y, hx, rfl, hrel⟩
      cases hx
      exact congrArg Sum.inl (F.rel_expl_iff.mp hrel)
    · rintro rfl
      exact ⟨F.expl, F.expl, rfl, rfl, F.rel_expl_self⟩
/-- Intuitionistic accessibility on `cdNdFrameFormer F`. -/
@[simp, grind =] theorem cdNdFrameFormer_le (F : CKFrame W) (a b : TwinWorld F) :
    (cdNdFrameFormer F).le a b ↔ F.le (twinProj a) (twinProj b) := by rfl
/-- Designated exploding world of `cdNdFrameFormer F`. -/
@[simp, grind =] theorem cdNdFrameFormer_expl (F : CKFrame W) :
    (cdNdFrameFormer F).expl = Sum.inl F.expl := by rfl
/-- Modal accessibility on `cdNdFrameFormer F`. -/
@[simp, grind =] theorem cdNdFrameFormer_rel (F : CKFrame W) (a b : TwinWorld F) :
    (cdNdFrameFormer F).rel a b ↔ ∃ x y : W, a = Sum.inl x ∧ b = Sum.inl y ∧ F.rel x y := by rfl
/-- Modal accessibility between original worlds `Sum.inl x` and `Sum.inl y` in
`cdNdFrameFormer F` coincides with `F.rel x y`. -/
theorem cdNdFrameFormer_rel_inl_inl (F : CKFrame W) (x y : W) :
    (cdNdFrameFormer F).rel (Sum.inl x) (Sum.inl y) ↔ F.rel x y := by
  rw [cdNdFrameFormer_rel]
  refine ⟨?_, fun h ↦ ⟨x, y, rfl, rfl, h⟩⟩
  rintro ⟨_, _, hx, hy, hrel⟩; cases hx; cases hy; exact hrel
/-- No twin world `Sum.inr x` has any modal successors in `cdNdFrameFormer F`. -/
theorem not_cdNdFrameFormer_rel_inr (F : CKFrame W) (x : {x : W // x ≠ F.expl})
    (b : TwinWorld F) : ¬ (cdNdFrameFormer F).rel (Sum.inr x) b := by
  rw [cdNdFrameFormer_rel]; rintro ⟨_, _, h, _, _⟩; cases h
/-- The modal successor set `R[x^+]` of every twin world `Sum.inr x` in `cdNdFrameFormer F` is
empty. -/
@[simp] theorem modalSucc_cdNdFrameFormer_inr (F : CKFrame W) (x : {x : W // x ≠ F.expl}) :
    modalSucc (cdNdFrameFormer F) (Sum.inr x) = ∅ := by
  ext b; simp only [mem_modalSucc_iff, Set.mem_empty_iff_false, iff_false]
  exact not_cdNdFrameFormer_rel_inr F x b

/-- `cdNdFrameFormer F` satisfies the exact correspondence condition `SatisfiesNdCorr`: any
non-exploding world `a` intuitionistically accesses its modally blind twin `Sum.inr ⟨twinProj a,
_⟩`, which cannot modally access `expl`. -/
theorem cdNdFrameFormer_satisfiesNdCorr (F : CKFrame W) :
    SatisfiesNdCorr (cdNdFrameFormer F) := by
  rw [satisfiesNdCorr_iff]
  intro a ha
  by_contra hne
  rw [cdNdFrameFormer_expl, ← twinProj_eq_expl_iff] at hne
  exact not_cdNdFrameFormer_rel_inr F ⟨twinProj a, hne⟩ _
    (ha (Sum.inr ⟨twinProj a, hne⟩) (F.le_refl (twinProj a)))
/-- `cdNdFrameFormer F` validates `axNdFormula` ($\Diamond\bot \to \bot$). -/
theorem cdNdFrameFormer_validOnFrame_axNd (F : CKFrame W) :
    IntModalFormula.ValidOnFrame (cdNdFrameFormer F)
      (IntModalFormula.axNdFormula : IntModalFormula P) :=
  correspond_Nd.mpr (cdNdFrameFormer_satisfiesNdCorr F)

/-- `cdNdFrameFormer F` satisfies the exact correspondence condition `SatisfiesCdCorr`: for any
`a ≼ b` and `a ≼ c` with `b ∉ R⁻¹(expl)`, `a` is non-exploding and its twin `x^+ ≽ a` has
`R[x^+] = ∅`, which is contained in both `↓R[b]` and `↓R[c]`. -/
theorem cdNdFrameFormer_satisfiesCdCorr (F : CKFrame W) :
    SatisfiesCdCorr (cdNdFrameFormer F) := by
  rw [satisfiesCdCorr_iff]
  intro a b c hb _ hab _
  have hne : twinProj a ≠ F.expl := fun hae ↦ by
    have ha : a = (cdNdFrameFormer F).expl := by
      rw [cdNdFrameFormer_expl]; exact twinProj_eq_expl_iff.mp hae
    have hb_eq : b = (cdNdFrameFormer F).expl := (cdNdFrameFormer F).eq_of_expl_le (ha ▸ hab)
    exact hb (hb_eq ▸ expl_mem_modalPred_expl (cdNdFrameFormer F))
  refine ⟨Sum.inr ⟨twinProj a, hne⟩, F.le_refl (twinProj a), ?_, ?_⟩ <;> simp
/-- `cdNdFrameFormer F` validates every schema instance `axCdSchema φ ψ`. -/
theorem cdNdFrameFormer_validOnFrame_axCdSchema (F : CKFrame W) (φ ψ : IntModalFormula P) :
    IntModalFormula.ValidOnFrame (cdNdFrameFormer F) (IntModalFormula.axCdSchema φ ψ) :=
  validOnFrame_axCdSchema_of_cdCorr (cdNdFrameFormer_satisfiesCdCorr F) φ ψ
/-- `cdNdFrameFormer F` validates `axCdFormula p q` for any propositional variables `p, q`. -/
theorem cdNdFrameFormer_validOnFrame_axCd (F : CKFrame W) (p q : P) :
    IntModalFormula.ValidOnFrame (cdNdFrameFormer F) (IntModalFormula.axCdFormula p q) :=
  validOnFrame_axCdFormula_of_cdCorr (cdNdFrameFormer_satisfiesCdCorr F) p q
/-- `cdNdFrameFormer F` is a frame for
$\mathsf{CK} \oplus \mathrm{C}_\Diamond \oplus \mathrm{N}_\Diamond$, validating
`{axCdFormula p q, axNdFormula}`. -/
theorem cdNdFrameFormer_validOnFrameAxioms_cdNd (F : CKFrame W) (p q : P) :
    IntModalFormula.ValidOnFrameAxioms (cdNdFrameFormer F)
      {IntModalFormula.axCdFormula p q, IntModalFormula.axNdFormula} := by
  rw [IntModalFormula.validOnFrameAxioms_iff]
  rintro _ (rfl | rfl)
  · exact cdNdFrameFormer_validOnFrame_axCd F p q
  · exact cdNdFrameFormer_validOnFrame_axNd F

/-- Lifted valuation `V'(p) = V(p) ∪ {x^+ | x ∈ V(p)} = {a | twinProj a ∈ V p}` on
`cdNdFrameFormer F`. -/
def cdNdValuationFormer {F : CKFrame W} (V : CKValuation P F) :
    CKValuation P (cdNdFrameFormer F) where
  val p := {a | twinProj a ∈ V p}
  val_upper p {_ _} hab ha := V.upper p hab ha
  expl_mem p := V.expl_mem_coe p
/-- Explicit set expansion of `cdNdValuationFormer V p`. -/
theorem cdNdValuationFormer_apply {F : CKFrame W} (V : CKValuation P F) (p : P) :
    cdNdValuationFormer V p = {a | twinProj a ∈ V p} := by rfl
/-- Membership characterization for `cdNdValuationFormer V`. -/
@[simp, grind =] theorem mem_cdNdValuationFormer_iff {F : CKFrame W} (V : CKValuation P F)
    (p : P) (a : TwinWorld F) : a ∈ cdNdValuationFormer V p ↔ twinProj a ∈ V p := by rfl

/-- Diamond-free forcing invariance for `cdNdFrameFormer`: every world `a : TwinWorld F` forces a
box-only formula `φ : IntBoxFormula P` in `(cdNdFrameFormer F, cdNdValuationFormer V)` if and only
if `twinProj a` forces `φ` in `(F, V)`. -/
theorem cdNdFrameFormer_forces_boxFormula_iff {F : CKFrame W} (V : CKValuation P F)
    (a : TwinWorld F) (φ : IntBoxFormula P) :
    IntBoxFormula.CKForces (cdNdFrameFormer F) (cdNdValuationFormer V) a φ ↔
      IntBoxFormula.CKForces F V (twinProj a) φ := by
  induction φ generalizing a with
  | var p => simp
  | bot => simp only [IntBoxFormula.ckForces_bot, cdNdFrameFormer_expl, twinProj_eq_expl_iff]
  | and ψ χ ih₁ ih₂ => simp only [IntBoxFormula.ckForces_and, ih₁, ih₂]
  | or ψ χ ih₁ ih₂ => simp only [IntBoxFormula.ckForces_or, ih₁, ih₂]
  | imp ψ χ ih₁ ih₂ =>
    simp only [IntBoxFormula.ckForces_imp, cdNdFrameFormer_le]
    refine ⟨fun h y hay hyψ ↦ (ih₂ (Sum.inl y)).mp (h hay ((ih₁ (Sum.inl y)).mpr hyψ)),
      fun h b hab hbψ ↦ (ih₂ b).mpr (h hab ((ih₁ b).mp hbψ))⟩
  | box ψ ih =>
    simp only [IntBoxFormula.ckForces_box, cdNdFrameFormer_le, cdNdFrameFormer_rel]
    refine ⟨fun h y z hay hyz ↦
        (ih (Sum.inl z)).mp (h (y := Sum.inl y) hay ⟨y, z, rfl, rfl, hyz⟩), ?_⟩
    rintro h b c hab ⟨x, y, rfl, rfl, hxy⟩
    exact (ih (Sum.inl y)).mpr (h hab hxy)
/-- Diamond-free forcing invariance at original worlds `Sum.inl x` in `cdNdFrameFormer F`. -/
theorem cdNdFrameFormer_forces_boxFormula_inl_iff {F : CKFrame W} (V : CKValuation P F) (x : W)
    (φ : IntBoxFormula P) :
    IntBoxFormula.CKForces (cdNdFrameFormer F) (cdNdValuationFormer V) (Sum.inl x) φ ↔
      IntBoxFormula.CKForces F V x φ :=
  cdNdFrameFormer_forces_boxFormula_iff V (Sum.inl x) φ
/-- Modal forcing invariance for `cdNdFrameFormer` on all diamond-free formulas
`ψ : IntModalFormula P`. -/
theorem cdNdFrameFormer_forces_iff_of_isDiamondFree {F : CKFrame W} (V : CKValuation P F)
    (a : TwinWorld F) {ψ : IntModalFormula P} (hψ : ψ.IsDiamondFree) :
    IntModalFormula.CKForces (cdNdFrameFormer F) (cdNdValuationFormer V) a ψ ↔
      IntModalFormula.CKForces F V (twinProj a) ψ := by
  conv_lhs => rw [← IntModalFormula.toIntModalFormula_eraseDiaBot_of_isDiamondFree hψ]
  conv_rhs => rw [← IntModalFormula.toIntModalFormula_eraseDiaBot_of_isDiamondFree hψ]
  rw [IntBoxFormula.ckForces_toIntModalFormula_iff, IntBoxFormula.ckForces_toIntModalFormula_iff]
  exact cdNdFrameFormer_forces_boxFormula_iff V a ψ.eraseDiaBot
/-- Modal forcing invariance at original worlds `Sum.inl x` in `cdNdFrameFormer F` for all
diamond-free formulas `ψ : IntModalFormula P`. -/
theorem cdNdFrameFormer_forces_inl_iff_of_isDiamondFree {F : CKFrame W} (V : CKValuation P F)
    (x : W) {ψ : IntModalFormula P} (hψ : ψ.IsDiamondFree) :
    IntModalFormula.CKForces (cdNdFrameFormer F) (cdNdValuationFormer V) (Sum.inl x) ψ ↔
      IntModalFormula.CKForces F V x ψ :=
  cdNdFrameFormer_forces_iff_of_isDiamondFree V (Sum.inl x) hψ

/-- **Conservativity of $\mathsf{CK} \oplus \mathrm{C}_\Diamond \oplus \mathrm{N}_\Diamond$ over
$\mathsf{CK}_{\Box}$**: the diamond-free fragment of
$\mathsf{CK} \oplus \mathrm{C}_\Diamond \oplus \mathrm{N}_\Diamond$ coincides with
$\mathsf{CK}_{\Box}$. -/
theorem ckCdNd_isConservativeOverCKBox (p q : P) :
    IntModalFormula.IsConservativeOverCKBox
      ({IntModalFormula.axCdFormula p q, IntModalFormula.axNdFormula} :
        Set (IntModalFormula P)) :=
  isConservativeOverCKBox_of_frameTransform fun F V x ↦
    ⟨TwinWorld F, cdNdFrameFormer F, cdNdValuationFormer V, Sum.inl x,
      cdNdFrameFormer_validOnFrameAxioms_cdNd F p q,
      cdNdFrameFormer_forces_boxFormula_inl_iff V x⟩
/-- Commuted-pair form of `ckCdNd_isConservativeOverCKBox` for
`{axNdFormula, axCdFormula p q}`. -/
theorem ckNdCd_isConservativeOverCKBox (p q : P) :
    IntModalFormula.IsConservativeOverCKBox
      ({IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q} :
        Set (IntModalFormula P)) := by
  rw [Set.pair_comm]; exact ckCdNd_isConservativeOverCKBox p q
/-- Coincidence of the diamond-free fragments of
$\mathsf{CK} \oplus \mathrm{C}_\Diamond \oplus \mathrm{N}_\Diamond$ and $\mathsf{CK}$. -/
theorem ckCdNd_sameDiamondFreeFragment_ck (p q : P) :
    IntModalFormula.SameDiamondFreeFragment
      ({IntModalFormula.axCdFormula p q, IntModalFormula.axNdFormula} :
        Set (IntModalFormula P)) ∅ :=
  IntModalFormula.isConservativeOverCKBox_iff_sameDiamondFreeFragment_empty.mp
    (ckCdNd_isConservativeOverCKBox p q)
/-- **Conservativity of $\mathsf{CK} \oplus \mathrm{C}_\Diamond$ over $\mathsf{CK}_{\Box}$**. -/
theorem ckCd_isConservativeOverCKBox (p q : P) :
    IntModalFormula.IsConservativeOverCKBox
      ({IntModalFormula.axCdFormula p q} : Set (IntModalFormula P)) :=
  (ckCdNd_isConservativeOverCKBox p q).mono (by simp)
/-- Coincidence of the diamond-free fragments of $\mathsf{CK} \oplus \mathrm{C}_\Diamond$ and
$\mathsf{CK}$. -/
theorem ckCd_sameDiamondFreeFragment_ck (p q : P) :
    IntModalFormula.SameDiamondFreeFragment
      ({IntModalFormula.axCdFormula p q} : Set (IntModalFormula P)) ∅ :=
  IntModalFormula.isConservativeOverCKBox_iff_sameDiamondFreeFragment_empty.mp
    (ckCd_isConservativeOverCKBox p q)
/-- **Conservativity of Wijesekera's logic $\mathsf{WK} = \mathsf{CK} \oplus \mathrm{N}_\Diamond$
over $\mathsf{CK}_{\Box}$** (uniform across all variable alphabets `P`, including empty `P`). -/
theorem wk_isConservativeOverCKBox :
    IntModalFormula.IsConservativeOverCKBox
      ({IntModalFormula.axNdFormula} : Set (IntModalFormula P)) :=
  isConservativeOverCKBox_of_frameTransform fun F V x ↦
    ⟨TwinWorld F, cdNdFrameFormer F, cdNdValuationFormer V, Sum.inl x,
      IntModalFormula.validOnFrameAxioms_iff.mpr
        (by rintro _ rfl; exact cdNdFrameFormer_validOnFrame_axNd F),
      cdNdFrameFormer_forces_boxFormula_inl_iff V x⟩
/-- Coincidence of the diamond-free fragments of $\mathsf{WK}$ and $\mathsf{CK}$. -/
theorem wk_sameDiamondFreeFragment_ck :
    IntModalFormula.SameDiamondFreeFragment
      ({IntModalFormula.axNdFormula} : Set (IntModalFormula P)) ∅ :=
  IntModalFormula.isConservativeOverCKBox_iff_sameDiamondFreeFragment_empty.mp
    wk_isConservativeOverCKBox

end CdNdConservativity

/-! ### Grefe's Formula, Non-Conservativity, and Full Conservativity Characterization -/

section ConservativityCharacterization
variable {P : Type u}

/-- Grefe's diamond-free formula `¬¬□⊥ → □⊥`, witnessing non-conservativity of
$\mathsf{CK} \oplus \mathrm{N}_\Diamond \oplus \mathrm{I}_{\Diamond\Box}$ and $\mathsf{IK}$ over
$\mathsf{CK}_{\Box}$. -/
def grefeBoxFormula : IntBoxFormula P :=
  IntBoxFormula.bot.box.neg.neg.imp IntBoxFormula.bot.box
/-- Definitional expansion of `grefeBoxFormula`. -/
theorem grefeBoxFormula_def :
    (grefeBoxFormula : IntBoxFormula P) =
      IntBoxFormula.bot.box.neg.neg.imp IntBoxFormula.bot.box := by rfl
/-- Modal embedding of `grefeBoxFormula` as `¬¬□⊥ → □⊥` in `IntModalFormula P`. -/
@[simp, grind =] theorem grefeBoxFormula_toIntModalFormula :
    (grefeBoxFormula : IntBoxFormula P).toIntModalFormula =
      IntModalFormula.bot.box.neg.neg.imp IntModalFormula.bot.box := by
  simp [grefeBoxFormula_def, IntBoxFormula.neg_def, IntModalFormula.neg_def]

/-- For distinct propositional variables `p ≠ q`, Grefe's formula `¬¬□⊥ → □⊥` is derivable in
$\mathsf{CK} \oplus \mathrm{N}_\Diamond \oplus \mathrm{I}_{\Diamond\Box}$. -/
theorem ckNdIdb_derives_grefeFormula {p q : P} (hpq : p ≠ q) :
    CKDerives ({IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula p q} :
      Set (IntModalFormula P)) ∅ (grefeBoxFormula : IntBoxFormula P).toIntModalFormula := by
  let Ax : Set (IntModalFormula P) :=
    {IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula p q}
  let B : IntModalFormula P := .bot
  let T : IntModalFormula P := .top
  rw [grefeBoxFormula_toIntModalFormula, ← CKDerives.insert_iff]
  have h₁ : CKDerives Ax ∅ (B.box.imp (T.dia.imp B.dia)) :=
    CKDerives.imp_trans (CKDerives.box_imp (.axEFQ (T.imp B))) (.axKd T B)
  have h₂ : CKDerives Ax ∅ (B.dia.imp B) := by
    rw [← IntModalFormula.axNdFormula_def]
    exact .axExt (IntModalFormula.subset_substClosure Ax (Set.mem_insert _ _))
  let Γ₁ : Set (IntModalFormula P) := insert B.box.neg.neg ∅
  let Γ₂ : Set (IntModalFormula P) := insert T.dia Γ₁
  let Γ₃ : Set (IntModalFormula P) := insert B.box Γ₂
  have hneg : CKDerives Ax Γ₂ B.box.neg := by
    rw [IntModalFormula.neg_def, ← CKDerives.insert_iff]
    have hBdia : CKDerives Ax Γ₃ B.dia :=
      .mp (.mp (h₁.mono (Set.empty_subset Γ₃)) (.hyp (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    exact .mp (h₂.mono (Set.empty_subset Γ₃)) hBdia
  have hnn : CKDerives Ax Γ₂ B.box.neg.neg :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hbot : CKDerives Ax Γ₂ B := by rw [IntModalFormula.neg_def] at hnn; exact .mp hnn hneg
  have h₃ : CKDerives Ax Γ₁ (T.dia.imp B.box) :=
    CKDerives.insert_iff.mp (CKDerives.efq B.box hbot)
  have hidb : CKDerives Ax Γ₁ ((T.dia.imp B.box).imp (T.imp B).box) := by
    rw [← IntModalFormula.axIdbSchema_def]
    exact .axExt (IntModalFormula.axIdbSchema_mem_substClosure hpq
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)) T B)
  have hTB : CKDerives Ax ∅ ((T.imp B).imp B) :=
    CKDerives.insert_iff.mp (.mp (.hyp (Set.mem_insert _ _)) CKDerives.top)
  exact .mp (CKDerives.box_imp hTB) (.mp hidb h₃)

/-- For distinct propositional variables `p ≠ q`, Grefe's formula `¬¬□⊥ → □⊥` is derivable in
$\mathsf{IK} = \mathsf{CK} \oplus \mathrm{N}_\Diamond \oplus \mathrm{C}_\Diamond \oplus
\mathrm{I}_{\Diamond\Box}$. -/
theorem ik_derives_grefeFormula {p q : P} (hpq : p ≠ q) :
    CKDerives ({IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
      IntModalFormula.axIdbFormula p q} : Set (IntModalFormula P)) ∅
      (grefeBoxFormula : IntBoxFormula P).toIntModalFormula :=
  (ckNdIdb_derives_grefeFormula hpq).mono_ax fun α hα ↦ by rcases hα with rfl | rfl <;> simp

/-- Three-world carrier `{x, y, expl}` for the birelational $\mathsf{CK}$-frame refuting Grefe's
formula `¬¬□⊥ → □⊥`. -/
inductive GrefeWorld : Type
  /-- Base world with `x ≤ y` and `x R y`, forcing `¬¬□⊥` while refuting `□⊥`. -/ | x
  /-- Intuitionistic and modal successor of `x` with empty modal successor set, forcing `□⊥`. -/
  | y
  /-- Designated exploding world with a modal self-loop. -/ | expl
  deriving DecidableEq
/-- Explicit `Fintype` instance on `GrefeWorld`. -/
instance instFintypeGrefeWorld : Fintype GrefeWorld where
  elems := {.x, .y, .expl}
  complete := by rintro (_ | _ | _) <;> simp
/-- `GrefeWorld` has exactly `3` worlds. -/
@[simp] theorem card_grefeWorld : Fintype.card GrefeWorld = 3 := by decide

/-- Three-world $\mathsf{CK}$-frame `grefeCounterFrame` with `x ≤ y`, `x R y`, and
`expl R expl`. -/
def grefeCounterFrame : CKFrame GrefeWorld where
  le a b := a = b ∨ (a = .x ∧ b = .y)
  le_refl _ := Or.inl rfl
  le_trans {a b c} hab hbc := by
    rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> rcases c with _ | _ | _ <;> simp_all
  expl := .expl
  eq_of_expl_le {a} h := by rcases a with _ | _ | _ <;> simp_all
  rel a b := (a = .x ∧ b = .y) ∨ (a = .expl ∧ b = .expl)
  rel_expl_iff {a} := by rcases a with _ | _ | _ <;> simp
/-- Designated exploding world of `grefeCounterFrame`. -/
@[simp] theorem grefeCounterFrame_expl : grefeCounterFrame.expl = .expl := by rfl
/-- Intuitionistic accessibility characterization on `grefeCounterFrame`. -/
@[simp] theorem grefeCounterFrame_le_iff (a b : GrefeWorld) :
    grefeCounterFrame.le a b ↔ a = b ∨ (a = .x ∧ b = .y) := by rfl
/-- Modal accessibility characterization on `grefeCounterFrame`. -/
@[simp] theorem grefeCounterFrame_rel_iff (a b : GrefeWorld) :
    grefeCounterFrame.rel a b ↔ (a = .x ∧ b = .y) ∨ (a = .expl ∧ b = .expl) := by rfl

/-- World `y` in `grefeCounterFrame` forces `□⊥` because it has no intuitionistic-modal
successors. -/
theorem grefeCounterFrame_forces_box_bot_y (V : CKValuation P grefeCounterFrame) :
    IntBoxFormula.CKForces grefeCounterFrame V .y IntBoxFormula.bot.box := by
  rw [IntBoxFormula.ckForces_box]; rintro u v huy huv; rcases u with _ | _ | _ <;> simp_all
/-- World `x` in `grefeCounterFrame` refutes `□⊥` because `x ≤ x R y` with `y ≠ expl`. -/
theorem grefeCounterFrame_not_forces_box_bot_x (V : CKValuation P grefeCounterFrame) :
    ¬ IntBoxFormula.CKForces grefeCounterFrame V .x IntBoxFormula.bot.box := by
  rw [IntBoxFormula.ckForces_box]; intro h
  have hy := h (grefeCounterFrame.le_refl .x) (by simp : grefeCounterFrame.rel .x .y)
  rw [IntBoxFormula.ckForces_bot, grefeCounterFrame_expl] at hy
  exact absurd hy (by decide)
/-- World `x` in `grefeCounterFrame` refutes Grefe's formula `¬¬□⊥ → □⊥` under any valuation
`V`. -/
theorem grefeCounterFrame_not_forces_grefeFormula (V : CKValuation P grefeCounterFrame) :
    ¬ IntBoxFormula.CKForces grefeCounterFrame V .x grefeBoxFormula := by
  rw [grefeBoxFormula_def, IntBoxFormula.ckForces_imp]; intro himp
  have hnn : IntBoxFormula.CKForces grefeCounterFrame V .x IntBoxFormula.bot.box.neg.neg := by
    rw [IntBoxFormula.ckForces_neg]; intro u hxu huneg
    rw [IntBoxFormula.ckForces_neg] at huneg
    rcases u with _ | _ | _
    · exact False.elim (absurd
        (huneg (by simp : grefeCounterFrame.le .x .y) (grefeCounterFrame_forces_box_bot_y V))
        (by decide))
    · exact False.elim (absurd
        (huneg (grefeCounterFrame.le_refl .y) (grefeCounterFrame_forces_box_bot_y V))
        (by decide))
    · simp at hxu
  exact grefeCounterFrame_not_forces_box_bot_x V (himp (grefeCounterFrame.le_refl .x) hnn)

/-- Grefe's formula `¬¬□⊥ → □⊥` is not derivable in $\mathsf{CK}_{\Box}$. -/
theorem not_ckBoxDerives_grefeFormula :
    ¬ CKBoxDerives (∅ : Set (IntBoxFormula P)) grefeBoxFormula := fun hder ↦
  grefeCounterFrame_not_forces_grefeFormula (CKValuation.constUniv P grefeCounterFrame)
    (CKBoxDerives.sound hder grefeCounterFrame (CKValuation.constUniv P grefeCounterFrame) .x
      fun _ hm ↦ hm.elim)
/-- Grefe's formula `¬¬□⊥ → □⊥` is not derivable in minimal constructive modal logic
$\mathsf{CK}$. -/
theorem not_ckDerives_empty_grefeFormula :
    ¬ CKDerives (∅ : Set (IntModalFormula P)) ∅
      (grefeBoxFormula : IntBoxFormula P).toIntModalFormula := fun hder ↦ by
  have hder' :
      CKDerives (∅ : Set (IntModalFormula P)) (IntBoxFormula.toIntModalFormula '' ∅)
        (grefeBoxFormula : IntBoxFormula P).toIntModalFormula := by simpa using hder
  exact not_ckBoxDerives_grefeFormula (CKDerives.ckDerives_empty_toIntModalFormula_iff.mp hder')

/-- Non-conservativity of
$\mathsf{CK} \oplus \mathrm{N}_\Diamond \oplus \mathrm{I}_{\Diamond\Box}$ over
$\mathsf{CK}_{\Box}$ for distinct propositional variables `p ≠ q`. -/
theorem not_isConservativeOverCKBox_ckNdIdb {p q : P} (hpq : p ≠ q) :
    ¬ IntModalFormula.IsConservativeOverCKBox
      ({IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula p q} :
        Set (IntModalFormula P)) := by
  rw [IntModalFormula.isConservativeOverCKBox_iff_empty]; intro hcons
  exact not_ckBoxDerives_grefeFormula
    ((hcons grefeBoxFormula).mp (ckNdIdb_derives_grefeFormula hpq))
/-- Non-conservativity of $\mathsf{IK} = \mathsf{CK} \oplus \mathrm{N}_\Diamond \oplus
\mathrm{C}_\Diamond \oplus \mathrm{I}_{\Diamond\Box}$ over $\mathsf{CK}_{\Box}$ for distinct
propositional variables `p ≠ q`. -/
theorem not_isConservativeOverCKBox_ik {p q : P} (hpq : p ≠ q) :
    ¬ IntModalFormula.IsConservativeOverCKBox
      ({IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q} : Set (IntModalFormula P)) := fun hcons ↦
  not_isConservativeOverCKBox_ckNdIdb hpq
    (hcons.mono fun α hα ↦ by rcases hα with rfl | rfl <;> simp)

private theorem isConservativeOverCKBox_of_subset_omitting {p q : P}
    {Ax : Set (IntModalFormula P)}
    (hAx : Ax ⊆ {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
      IntModalFormula.axIdbFormula p q})
    (hor : IntModalFormula.axNdFormula ∉ Ax ∨ IntModalFormula.axIdbFormula p q ∉ Ax) :
    IntModalFormula.IsConservativeOverCKBox Ax := by
  rcases hor with hnoNd | hnoIdb
  · refine (ckCdIdb_isConservativeOverCKBox p q).mono fun α hα ↦ ?_
    rcases hAx hα with rfl | rfl | rfl
    · exact False.elim (hnoNd hα)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · refine (ckCdNd_isConservativeOverCKBox p q).mono fun α hα ↦ ?_
    rcases hAx hα with rfl | rfl | rfl
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · exact Set.mem_insert _ _
    · exact False.elim (hnoIdb hα)

/-- **Characterization of Conservative Extensions over $\mathsf{CK}_{\Box}$**: for distinct
propositional variables `p ≠ q` and any `Ax ⊆ {axNdFormula, axCdFormula p q, axIdbFormula p q}`,
$\mathsf{CK} \oplus \mathrm{Ax}$ is a conservative extension of $\mathsf{CK}_{\Box}$ if and only
if `axNdFormula ∉ Ax` or `axIdbFormula p q ∉ Ax`. -/
theorem conservative_over_ckBox_iff {p q : P} (hpq : p ≠ q) {Ax : Set (IntModalFormula P)}
    (hAx : Ax ⊆ {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
      IntModalFormula.axIdbFormula p q}) :
    IntModalFormula.IsConservativeOverCKBox Ax ↔
      (IntModalFormula.axNdFormula ∉ Ax ∨ IntModalFormula.axIdbFormula p q ∉ Ax) := by
  refine ⟨fun hcons ↦ ?_, isConservativeOverCKBox_of_subset_omitting hAx⟩
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hNd, hIdb⟩
  exact not_isConservativeOverCKBox_ckNdIdb hpq (hcons.mono fun α hα ↦ by
    rcases hα with rfl | rfl <;> assumption)

/-- Every subset `Ax ⊆ {axNdFormula, axCdFormula p q, axIdbFormula p q}` omitting either
`axNdFormula` or `axIdbFormula p q` has a finitely axiomatizable diamond-free fragment over
$\mathsf{CK}_{\Box}$ (axiomatized by `∅`). -/
theorem hasFinAxiomatizableBoxFragment_of_conservative_subset {p q : P}
    {Ax : Set (IntModalFormula P)}
    (hAx : Ax ⊆ {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
      IntModalFormula.axIdbFormula p q})
    (hor : IntModalFormula.axNdFormula ∉ Ax ∨ IntModalFormula.axIdbFormula p q ∉ Ax) :
    IntModalFormula.HasFinAxiomatizableBoxFragment Ax :=
  (isConservativeOverCKBox_of_subset_omitting hAx hor).hasFinAxiomatizableBoxFragment

end ConservativityCharacterization

/-! ### Comparison of Non-Conservative Extensions and Open Problems -/

section OpenProblems

/-- Unconditional inclusion of the diamond-free fragment of
$\mathsf{CK} \oplus \mathrm{N}_\Diamond \oplus \mathrm{I}_{\Diamond\Box}$ in that of
$\mathsf{IK} = \mathsf{CK} \oplus \mathrm{N}_\Diamond \oplus \mathrm{C}_\Diamond \oplus
\mathrm{I}_{\Diamond\Box}$. -/
theorem ckNdIdb_diamondFreeFragmentSub_ik {P : Type u} (p q : P) :
    IntModalFormula.DiamondFreeFragmentSub
      ({IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula p q} :
        Set (IntModalFormula P))
      {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula p q,
        IntModalFormula.axIdbFormula p q} :=
  IntModalFormula.DiamondFreeFragmentSub.of_subset fun α hα ↦ by
    rcases hα with rfl | rfl <;> simp

/-- Open question asking whether the diamond-free fragments of
$\mathsf{CK} \oplus \mathrm{N}_\Diamond \oplus \mathrm{I}_{\Diamond\Box}$ and
$\mathsf{CK} \oplus \mathrm{N}_\Diamond \oplus \mathrm{C}_\Diamond \oplus
\mathrm{I}_{\Diamond\Box}$ coincide over a countably infinite propositional variable alphabet. -/
def OpenQuestion1Coincidence : Prop :=
  IntModalFormula.SameDiamondFreeFragment
    ({IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula (0 : ℕ) 1} :
      Set (IntModalFormula ℕ))
    {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula (0 : ℕ) 1,
      IntModalFormula.axIdbFormula (0 : ℕ) 1}
/-- Definitional expansion of `OpenQuestion1Coincidence`. -/
theorem openQuestion1Coincidence_def :
    OpenQuestion1Coincidence =
      IntModalFormula.SameDiamondFreeFragment
        ({IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula (0 : ℕ) 1} :
          Set (IntModalFormula ℕ))
        {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula (0 : ℕ) 1,
          IntModalFormula.axIdbFormula (0 : ℕ) 1} := by rfl
/-- Characterization of `OpenQuestion1Coincidence`. -/
@[simp, grind =] theorem openQuestion1Coincidence_iff :
    OpenQuestion1Coincidence ↔
      IntModalFormula.SameDiamondFreeFragment
        ({IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula (0 : ℕ) 1} :
          Set (IntModalFormula ℕ))
        {IntModalFormula.axNdFormula, IntModalFormula.axCdFormula (0 : ℕ) 1,
          IntModalFormula.axIdbFormula (0 : ℕ) 1} := by rfl
/-- Because $\mathsf{CK} \oplus \mathrm{N}_\Diamond \oplus \mathrm{I}_{\Diamond\Box}$ is included
in $\mathsf{IK}$, `OpenQuestion1Coincidence` is equivalent to the reverse diamond-free fragment
inclusion from $\mathsf{IK}$ into
$\mathsf{CK} \oplus \mathrm{N}_\Diamond \oplus \mathrm{I}_{\Diamond\Box}$. -/
theorem openQuestion1Coincidence_iff_reverse_sub :
    OpenQuestion1Coincidence ↔
      IntModalFormula.DiamondFreeFragmentSub
        ({IntModalFormula.axNdFormula, IntModalFormula.axCdFormula (0 : ℕ) 1,
          IntModalFormula.axIdbFormula (0 : ℕ) 1} : Set (IntModalFormula ℕ))
        {IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula (0 : ℕ) 1} := by
  rw [openQuestion1Coincidence_iff, IntModalFormula.sameDiamondFreeFragment_iff_sub_and_sub]
  exact ⟨And.right, fun h ↦ ⟨ckNdIdb_diamondFreeFragmentSub_ik 0 1, h⟩⟩

/-- Open question asking whether the diamond-free fragment of
$\mathsf{CK} \oplus \mathrm{N}_\Diamond \oplus \mathrm{I}_{\Diamond\Box}$ is finitely
axiomatizable over $\mathsf{CK}_{\Box}$ on a countably infinite propositional variable alphabet. -/
def OpenQuestion1FinAxiomatizableLeft : Prop :=
  IntModalFormula.HasFinAxiomatizableBoxFragment
    ({IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula (0 : ℕ) 1} :
      Set (IntModalFormula ℕ))
/-- Definitional expansion of `OpenQuestion1FinAxiomatizableLeft`. -/
theorem openQuestion1FinAxiomatizableLeft_def :
    OpenQuestion1FinAxiomatizableLeft =
      IntModalFormula.HasFinAxiomatizableBoxFragment
        ({IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula (0 : ℕ) 1} :
          Set (IntModalFormula ℕ)) := by rfl
/-- Characterization of `OpenQuestion1FinAxiomatizableLeft`. -/
@[simp, grind =] theorem openQuestion1FinAxiomatizableLeft_iff :
    OpenQuestion1FinAxiomatizableLeft ↔
      IntModalFormula.HasFinAxiomatizableBoxFragment
        ({IntModalFormula.axNdFormula, IntModalFormula.axIdbFormula (0 : ℕ) 1} :
          Set (IntModalFormula ℕ)) := by rfl

/-- Open question asking whether the diamond-free fragment of
$\mathsf{IK} = \mathsf{CK} \oplus \mathrm{N}_\Diamond \oplus \mathrm{C}_\Diamond \oplus
\mathrm{I}_{\Diamond\Box}$ is finitely axiomatizable over $\mathsf{CK}_{\Box}$ on a countably
infinite propositional variable alphabet. -/
def OpenQuestion1FinAxiomatizableRight : Prop :=
  IntModalFormula.HasFinAxiomatizableBoxFragment
    ({IntModalFormula.axNdFormula, IntModalFormula.axCdFormula (0 : ℕ) 1,
      IntModalFormula.axIdbFormula (0 : ℕ) 1} : Set (IntModalFormula ℕ))
/-- Definitional expansion of `OpenQuestion1FinAxiomatizableRight`. -/
theorem openQuestion1FinAxiomatizableRight_def :
    OpenQuestion1FinAxiomatizableRight =
      IntModalFormula.HasFinAxiomatizableBoxFragment
        ({IntModalFormula.axNdFormula, IntModalFormula.axCdFormula (0 : ℕ) 1,
          IntModalFormula.axIdbFormula (0 : ℕ) 1} : Set (IntModalFormula ℕ)) := by rfl
/-- Characterization of `OpenQuestion1FinAxiomatizableRight`. -/
@[simp, grind =] theorem openQuestion1FinAxiomatizableRight_iff :
    OpenQuestion1FinAxiomatizableRight ↔
      IntModalFormula.HasFinAxiomatizableBoxFragment
        ({IntModalFormula.axNdFormula, IntModalFormula.axCdFormula (0 : ℕ) 1,
          IntModalFormula.axIdbFormula (0 : ℕ) 1} : Set (IntModalFormula ℕ)) := by rfl

/-- If the diamond-free fragments of
$\mathsf{CK} \oplus \mathrm{N}_\Diamond \oplus \mathrm{I}_{\Diamond\Box}$ and $\mathsf{IK}$
coincide (`OpenQuestion1Coincidence`), then one fragment is finitely axiomatizable over
$\mathsf{CK}_{\Box}$ if and only if the other is. -/
theorem openQuestion1FinAxiomatizable_iff_of_coincidence
    (h : OpenQuestion1Coincidence) :
    OpenQuestion1FinAxiomatizableLeft ↔ OpenQuestion1FinAxiomatizableRight := by
  rw [openQuestion1Coincidence_iff, IntModalFormula.sameDiamondFreeFragment_iff] at h
  rw [openQuestion1FinAxiomatizableLeft_iff, openQuestion1FinAxiomatizableRight_iff,
    IntModalFormula.hasFinAxiomatizableBoxFragment_iff,
    IntModalFormula.hasFinAxiomatizableBoxFragment_iff]
  exact exists_congr fun _ ↦ forall_congr' fun Γ ↦ forall_congr' fun φ ↦
    iff_congr (h Γ φ) Iff.rfl

end OpenProblems

end Papers.arxiv_2408_00262
