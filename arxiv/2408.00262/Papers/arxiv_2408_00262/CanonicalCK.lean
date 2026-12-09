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

public import Papers.arxiv_2408_00262.Prerequisites.Logic.Intuitionistic.Modal.Syntax
public import Mathlib.Data.Fintype.Card

/-!
# Formal System, Segments, and Strong Completeness for Constructive Modal Logic `CK`

Formalization of Sections III and IV of Jim de Groot, Ian Shillito, and Ranald Clouston,
*"Semantical Analysis of Intuitionistic Modal Logics between CK and IK"*, `arXiv:2408.00262v3`
(`LICS2025-revision.tex`, lines 505–905), together with strong
completeness of the diamond-free fragment $\mathsf{CK}_{\Box}$ over birelational $\mathsf{CK}$
frames used in Section VII. All declarations and proofs hold unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Generalized Hilbert calculus, admissible rules, and prime theories**:
  - `ck_rule_ax`, `ck_rule_mp`, `ck_rule_nec`, `ck_rule_el`: inference rules of
    $\mathsf{CK} \oplus \mathsf{Ax}$.
  - `ck_monotone`, `ck_monotone_union`, `ck_compositional`, `ck_structural`, `ck_finitary`,
    `ck_deduction_detachment`, `ck_modal_k_rule`: admissible structural, deduction-detachment,
    finitariness, and modal $K$ rules.
  - `IsDeductiveTheory`, `IsPrimeSet`, `isDeductiveTheory_and_isPrimeSet_iff_exists_primeTheory`,
    `bot_mem_topTheory`, `inconsistent_primeTheory_exists`: deductively closed theories, prime
    sets, and inconsistent prime theories.
  - `primeTheory_pairDerives_iff`, `primeTheory_not_pairDerives_iff`, `lindenbaum_pair`,
    `lindenbaum_singleton`: Pair Lindenbaum Lemma and singleton specialization.
- **Relational semantics, persistence, and soundness**:
  - `persistence`: upward persistence of forcing along the intuitionistic preorder.
  - `ckAx_forces_of_derives`, `ckAx_soundness`, `ck_soundness`: soundness of
    $\mathsf{CK} \oplus \mathsf{Ax}$ and $\mathsf{CK}$ with respect to birelational frame
    classes.
- **Canonical segment model and strong completeness**:
  - `Segment`, `Segment.expl`, `Segment.eq_expl_iff_head_eq_topTheory`,
    `Segment.eq_expl_iff_bot_mem`: Wijesekera-style segments $(\Gamma, U)$ and uniqueness of the
    exploding segment $(\mathbf{L}, \{\mathbf{L}\})$.
  - `canonicalSegmentFrame`, `canonicalSegmentValuation`: canonical $\mathsf{CK}$-frame
    $\mathfrak{X}_{\mathsf{CK} \oplus \mathsf{Ax}}$ and canonical valuation
    $\mathfrak{M}_{\mathsf{CK} \oplus \mathsf{Ax}}$.
  - `not_derives_insert_boxPreimage_of_dia_not_mem`, `not_derives_boxPreimage_of_box_not_mem`,
    `exists_segment_avoiding`, `exists_segment_with_head`: diamond-avoiding segment construction
    and universal head realizability.
  - `segment_truth_lemma`, `validInConseq_canonicalSegmentModel_iff`: Segment Truth Lemma and
    exact consecution characterization in $\mathfrak{M}_{\mathsf{CK} \oplus \mathsf{Ax}}$.
  - `general_strong_completeness`, `general_sound_and_strongly_complete`,
    `general_strong_completeness_ulift`: general strong completeness for extensions
    $\mathsf{CK} \oplus \mathsf{Ax}$.
  - `ck_strong_completeness`, `ck_strong_completeness_ulift`, `ck_sound_and_strongly_complete`,
    `ck_sound_and_strongly_complete_ulift`, `ckBox_strong_completeness`,
    `ckBox_sound_and_strongly_complete`: strong completeness for $\mathsf{CK}$ and
    $\mathsf{CK}_{\Box}$ over all $\mathsf{CK}$-frames.

## Source correspondence

- Source file: `LICS2025-revision.tex` (`arXiv:2408.00262v3`).
- Section III (`\label{sec:consK}`, lines 505–658):
  - Generalized Hilbert rules `\label{rule:Ax}`,
    `\label{rule:El}` (lines 543–582): `ck_rule_ax`, `ck_rule_mp`, `ck_rule_nec`, `ck_rule_el`.
  - Admissible rules and finitariness (lines 588–636): `ck_monotone`, `ck_monotone_union`,
    `ck_compositional`, `ck_structural`, `ck_finitary`, `ck_deduction_detachment`,
    `ck_modal_k_rule`.
  - Definition `\label{def:theory}` and inconsistent prime theory remark (lines 638–647):
    `IsDeductiveTheory`, `IsPrimeSet`, `isDeductiveTheory_and_isPrimeSet_iff_exists_primeTheory`,
    `bot_mem_topTheory`, `inconsistent_primeTheory_exists`.
  - Lemma `\label{lem:Lind}` and singleton remark (lines 649–657): `lindenbaum_pair`,
    `lindenbaum_singleton`.
- Section IV (`\label{sec:rel-sem-CK}`, lines 661–905):
  - Persistence Lemma (lines 736–742): `persistence`.
  - Proposition `\label{prop:soundness}` (lines 744–751): `ck_soundness`, `ckAx_soundness`.
  - Definition `\label{def:segment}` and exploding segment characterization (lines 774–808):
    `Segment`, `Segment.expl`, `Segment.tail_eq_singleton_topTheory_of_head_eq_topTheory`,
    `Segment.eq_expl_iff_head_eq_topTheory`, `Segment.eq_expl_iff_bot_mem`,
    `canonicalSegmentFrame`, `canonicalSegmentValuation`.
  - Lemma `\label{lem:sigseg}` and head existence (lines 810–830): `exists_segment_avoiding`,
    `exists_segment_with_head`.
  - Truth Lemma (lines 832–859): `segment_truth_lemma`,
    `validInConseq_canonicalSegmentModel_iff`.
  - Theorem `\label{thm:completeness}` (lines 861–874): `general_strong_completeness`,
    `general_sound_and_strongly_complete`, `general_strong_completeness_ulift`.
  - Theorem `\label{thm:ck-completeness}` (lines 889–891) and Section VII box-fragment
    completeness (lines 1823–1824): `ck_strong_completeness`, `ck_strong_completeness_ulift`,
    `ck_sound_and_strongly_complete`, `ckBox_strong_completeness`,
    `ckBox_sound_and_strongly_complete`.
-/

public section

namespace PaperLib.IntuitionisticModal

section Semantics

universe u' v' w' w₁' w₂'

/-- Birelational Kripke frame for constructive modal logic $\mathsf{CK}$ with a designated
exploding world `expl`. -/
structure CKFrame (W : Type w') : Type w' where
  /-- Intuitionistic preorder relation `≤`. -/
  le : W → W → Prop
  /-- Reflexivity of `le`. -/
  le_refl : ∀ x, le x x
  /-- Transitivity of `le`. -/
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  /-- Designated exploding world `⊥`. -/
  expl : W
  /-- Maximality of `expl` under `le`. -/
  eq_of_expl_le : ∀ {x}, le expl x → x = expl
  /-- Modal accessibility relation `R`. -/
  rel : W → W → Prop
  /-- `expl` sees itself and nothing else under `rel`. -/
  rel_expl_iff : ∀ {x}, rel expl x ↔ x = expl

namespace CKFrame

/-- The exploding world is modally accessible from itself. -/
@[simp] theorem rel_expl_self {W : Type w'} (F : CKFrame W) : F.rel F.expl F.expl :=
  F.rel_expl_iff.mpr rfl

/-- Transport a `CKFrame` along an equivalence `e : W₁ ≃ W₂`. -/
@[expose] def mapEquiv {W₁ : Type w₁'} {W₂ : Type w₂'} (F : CKFrame W₁) (e : W₁ ≃ W₂) :
    CKFrame W₂ where
  le x y := F.le (e.symm x) (e.symm y)
  le_refl x := F.le_refl (e.symm x)
  le_trans h₁ h₂ := F.le_trans h₁ h₂
  expl := e F.expl
  eq_of_expl_le {x} h := by
    have hx := F.eq_of_expl_le (by simpa using h)
    exact (e.symm_apply_eq).mp hx
  rel x y := F.rel (e.symm x) (e.symm y)
  rel_expl_iff {x} := by simpa [e.symm_apply_eq] using F.rel_expl_iff (x := e.symm x)

/-- Intuitionistic relation of `F.mapEquiv e`. -/
@[simp, grind =] theorem mapEquiv_le {W₁ : Type w₁'} {W₂ : Type w₂'} (F : CKFrame W₁)
    (e : W₁ ≃ W₂) (x y : W₂) : (F.mapEquiv e).le x y ↔ F.le (e.symm x) (e.symm y) := Iff.rfl

/-- Modal relation of `F.mapEquiv e`. -/
@[simp, grind =] theorem mapEquiv_rel {W₁ : Type w₁'} {W₂ : Type w₂'} (F : CKFrame W₁)
    (e : W₁ ≃ W₂) (x y : W₂) : (F.mapEquiv e).rel x y ↔ F.rel (e.symm x) (e.symm y) := Iff.rfl

/-- Exploding world of `F.mapEquiv e`. -/
@[simp, grind =] theorem mapEquiv_expl {W₁ : Type w₁'} {W₂ : Type w₂'} (F : CKFrame W₁)
    (e : W₁ ≃ W₂) : (F.mapEquiv e).expl = e F.expl := rfl

/-- Universe-lifted `CKFrame`. -/
@[expose] def ulift.{v_l, w_l} {W : Type w_l} (F : CKFrame W) : CKFrame (ULift.{v_l} W) :=
  F.mapEquiv Equiv.ulift.symm

/-- `CKFrame.ulift` equals `CKFrame.mapEquiv Equiv.ulift.symm`. -/
theorem ulift_eq_mapEquiv.{v_l, w_l} {W : Type w_l} (F : CKFrame W) :
    CKFrame.ulift.{v_l} F = F.mapEquiv Equiv.ulift.symm := rfl

/-- Sufficient frame condition $(\mathrm{N}_\Diamond\text{-suff})$: only `expl` sees `expl`. -/
@[expose] def SatisfiesNdSuff {W : Type w'} (F : CKFrame W) : Prop :=
  ∀ x : W, F.rel x F.expl → x = F.expl

/-- Characterization of `CKFrame.SatisfiesNdSuff`. -/
@[grind =] theorem satisfiesNdSuff_iff {W : Type w'} {F : CKFrame W} :
    F.SatisfiesNdSuff ↔ ∀ x : W, F.rel x F.expl → x = F.expl := Iff.rfl

/-- Invariance of `CKFrame.SatisfiesNdSuff` under frame equivalence transport. -/
@[simp, grind =] theorem satisfiesNdSuff_mapEquiv_iff {W₁ : Type w₁'} {W₂ : Type w₂'}
    (e : W₁ ≃ W₂) (F : CKFrame W₁) : (F.mapEquiv e).SatisfiesNdSuff ↔ F.SatisfiesNdSuff := by
  rw [satisfiesNdSuff_iff, satisfiesNdSuff_iff]
  refine ⟨fun h x hx ↦ e.injective (h (e x) (by simpa using hx)), fun h x hx ↦ ?_⟩
  rw [mapEquiv_expl, ← e.symm_apply_eq]
  exact h (e.symm x) (by simpa using hx)

/-- Strong forward confluence $(\mathrm{C}_\Diamond\text{-strong})$: `≤ ∘ R ⊆ R ∘ ≤`. -/
@[expose] def SatisfiesCdStrong {W : Type w'} (F : CKFrame W) : Prop :=
  ∀ x y z : W, F.le x y → F.rel x z → ∃ u : W, F.rel y u ∧ F.le z u

/-- Characterization of `CKFrame.SatisfiesCdStrong`. -/
@[grind =] theorem satisfiesCdStrong_iff {W : Type w'} {F : CKFrame W} :
    F.SatisfiesCdStrong ↔ ∀ x y z : W, F.le x y → F.rel x z → ∃ u : W, F.rel y u ∧ F.le z u :=
  Iff.rfl

/-- Standard Fischer Servi backward confluence $(\mathrm{I}_{\Diamond\Box}\text{-weak})$. -/
@[expose] def SatisfiesIdbWeak {W : Type w'} (F : CKFrame W) : Prop :=
  ∀ x y z : W, F.rel x y → F.le y z → ∃ u : W, F.le x u ∧ F.rel u z

/-- Characterization of `CKFrame.SatisfiesIdbWeak`. -/
@[grind =] theorem satisfiesIdbWeak_iff {W : Type w'} {F : CKFrame W} :
    F.SatisfiesIdbWeak ↔ ∀ x y z : W, F.rel x y → F.le y z → ∃ u : W, F.le x u ∧ F.rel u z :=
  Iff.rfl

/-- Two-element boolean $\mathsf{IK}$-frame witnessing non-vacuity of all frame conditions. -/
@[expose] def boolIKFrame : CKFrame Bool where
  le x y := x = y ∨ y = true
  le_refl x := Or.inl rfl
  le_trans := by rintro _ _ _ (rfl | rfl) (rfl | rfl) <;> simp
  expl := true
  eq_of_expl_le {_} h := h.elim Eq.symm id
  rel x y := x = y
  rel_expl_iff := by intro x; exact eq_comm

/-- `boolIKFrame` satisfies `SatisfiesNdSuff`. -/
theorem boolIKFrame_satisfiesNdSuff : boolIKFrame.SatisfiesNdSuff := fun _ h ↦ h

/-- `boolIKFrame` satisfies `SatisfiesCdStrong`. -/
theorem boolIKFrame_satisfiesCdStrong : boolIKFrame.SatisfiesCdStrong := by
  rintro x y _ hxy rfl; exact ⟨y, rfl, hxy⟩

/-- `boolIKFrame` satisfies `SatisfiesIdbWeak`. -/
theorem boolIKFrame_satisfiesIdbWeak : boolIKFrame.SatisfiesIdbWeak := by
  rintro x _ z rfl hyz; exact ⟨z, hyz, rfl⟩

end CKFrame

/-- Persistent valuation on a `CKFrame F` mapping every atom to an upward-closed set containing
`F.expl`. -/
structure CKValuation (P : Type u') {W : Type w'} (F : CKFrame W) : Type (max u' w') where
  /-- Assignment of truth sets to propositional atoms. -/
  val : P → Set W
  /-- Upward persistence along `F.le`. -/
  val_upper : ∀ p {x y : W}, F.le x y → x ∈ val p → y ∈ val p
  /-- The exploding world satisfies every atom. -/
  expl_mem : ∀ p, F.expl ∈ val p

instance {P : Type u'} {W : Type w'} {F : CKFrame W} :
    CoeFun (CKValuation P F) (fun _ ↦ P → Set W) := ⟨CKValuation.val⟩

namespace CKValuation

/-- Upward persistence of a valuation `V` expressed via coercion `V p`. -/
theorem upper {P : Type u'} {W : Type w'} {F : CKFrame W} (V : CKValuation P F) (p : P)
    {x y : W} (hxy : F.le x y) (hx : x ∈ V p) : y ∈ V p :=
  V.val_upper p hxy hx

/-- The exploding world belongs to `V p` via coercion. -/
theorem expl_mem_coe {P : Type u'} {W : Type w'} {F : CKFrame W} (V : CKValuation P F) (p : P) :
    F.expl ∈ V p :=
  V.expl_mem p

/-- Constant valuation sending every propositional variable to `Set.univ`. -/
@[expose] def constUniv (P : Type u') {W : Type w'} (F : CKFrame W) : CKValuation P F where
  val _ := Set.univ
  val_upper _ {_ _} _ _ := trivial
  expl_mem _ := trivial

/-- Universe-lifted valuation on `CKFrame.ulift F`. -/
@[expose] def ulift.{v_l, u_l, w_l} {P : Type u_l} {W : Type w_l} {F : CKFrame W}
    (V : CKValuation P F) : CKValuation P (CKFrame.ulift.{v_l} F) where
  val p := {x | x.down ∈ V p}
  val_upper p {_ _} hxy hx := V.val_upper p hxy hx
  expl_mem p := V.expl_mem p

end CKValuation

namespace IntModalFormula

/-- Birelational Kripke forcing `F, V, x ⊩ φ` for `IntModalFormula`. -/
@[expose] def CKForces {P : Type u'} {W : Type w'} (F : CKFrame W) (V : CKValuation P F) :
    W → IntModalFormula P → Prop
  | x, var p => x ∈ V p
  | x, bot => x = F.expl
  | x, and φ ψ => CKForces F V x φ ∧ CKForces F V x ψ
  | x, or φ ψ => CKForces F V x φ ∨ CKForces F V x ψ
  | x, imp φ ψ => ∀ ⦃y : W⦄, F.le x y → CKForces F V y φ → CKForces F V y ψ
  | x, box φ => ∀ ⦃y z : W⦄, F.le x y → F.rel y z → CKForces F V z φ
  | x, dia φ => ∀ ⦃y : W⦄, F.le x y → ∃ z : W, F.rel y z ∧ CKForces F V z φ

/-- Forcing clause for `var`. -/
@[simp, grind =] theorem ckForces_var {P : Type u'} {W : Type w'} (F : CKFrame W)
    (V : CKValuation P F) (x : W) (p : P) : CKForces F V x (var p) ↔ x ∈ V p := Iff.rfl
/-- Forcing clause for `bot`. -/
@[simp, grind =] theorem ckForces_bot {P : Type u'} {W : Type w'} (F : CKFrame W)
    (V : CKValuation P F) (x : W) : CKForces F V x bot ↔ x = F.expl := Iff.rfl
/-- Forcing clause for `and`. -/
@[simp, grind =] theorem ckForces_and {P : Type u'} {W : Type w'} (F : CKFrame W)
    (V : CKValuation P F) (x : W) (φ ψ : IntModalFormula P) :
    CKForces F V x (φ.and ψ) ↔ CKForces F V x φ ∧ CKForces F V x ψ := Iff.rfl
/-- Forcing clause for `or`. -/
@[simp, grind =] theorem ckForces_or {P : Type u'} {W : Type w'} (F : CKFrame W)
    (V : CKValuation P F) (x : W) (φ ψ : IntModalFormula P) :
    CKForces F V x (φ.or ψ) ↔ CKForces F V x φ ∨ CKForces F V x ψ := Iff.rfl
/-- Forcing clause for `imp`. -/
@[simp, grind =] theorem ckForces_imp {P : Type u'} {W : Type w'} (F : CKFrame W)
    (V : CKValuation P F) (x : W) (φ ψ : IntModalFormula P) :
    CKForces F V x (φ.imp ψ) ↔ ∀ ⦃y : W⦄, F.le x y → CKForces F V y φ → CKForces F V y ψ :=
  Iff.rfl
/-- Forcing clause for `box`. -/
@[simp, grind =] theorem ckForces_box {P : Type u'} {W : Type w'} (F : CKFrame W)
    (V : CKValuation P F) (x : W) (φ : IntModalFormula P) :
    CKForces F V x φ.box ↔ ∀ ⦃y z : W⦄, F.le x y → F.rel y z → CKForces F V z φ := Iff.rfl
/-- Forcing clause for `dia`. -/
@[simp, grind =] theorem ckForces_dia {P : Type u'} {W : Type w'} (F : CKFrame W)
    (V : CKValuation P F) (x : W) (φ : IntModalFormula P) :
    CKForces F V x φ.dia ↔ ∀ ⦃y : W⦄, F.le x y → ∃ z : W, F.rel y z ∧ CKForces F V z φ :=
  Iff.rfl

/-- Upward persistence of birelational forcing along `F.le`. -/
theorem CKForces.mono {P : Type u'} {W : Type w'} {F : CKFrame W} {V : CKValuation P F}
    {x y : W} {φ : IntModalFormula P} (hxy : F.le x y) (h : CKForces F V x φ) :
    CKForces F V y φ := by
  induction φ generalizing x y with
  | var p => exact V.val_upper p hxy h
  | bot => exact F.eq_of_expl_le (h ▸ hxy)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hxy h.1, ih₂ hxy h.2⟩
  | or _ _ ih₁ ih₂ => exact h.imp (fun h' ↦ ih₁ hxy h') (fun h' ↦ ih₂ hxy h')
  | imp _ _ _ _ => exact fun _ hyz ↦ h (F.le_trans hxy hyz)
  | box _ _ => exact fun _ _ hyz hzw ↦ h (F.le_trans hxy hyz) hzw
  | dia _ _ => exact fun _ hyz ↦ h (F.le_trans hxy hyz)

/-- The exploding world `F.expl` forces every formula. -/
theorem ckForces_expl {P : Type u'} {W : Type w'} (F : CKFrame W) (V : CKValuation P F)
    (φ : IntModalFormula P) : CKForces F V F.expl φ := by
  induction φ with
  | var p => exact V.expl_mem p
  | bot => rfl
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | or _ _ ih₁ _ => exact Or.inl ih₁
  | imp _ _ _ ih₂ => intro y hy _; rw [F.eq_of_expl_le hy]; exact ih₂
  | box _ ih =>
    intro y z hy hrel
    rw [F.eq_of_expl_le hy, F.rel_expl_iff] at hrel
    rw [hrel]; exact ih
  | dia _ ih =>
    intro y hy
    rw [F.eq_of_expl_le hy]
    exact ⟨F.expl, F.rel_expl_iff.mpr rfl, ih⟩

/-- Forcing is invariant under universe lifting of frames and valuations. -/
theorem ckForces_ulift.{v_l, u_l, w_l} {P : Type u_l} {W : Type w_l} (F : CKFrame W)
    (V : CKValuation P F) (x : ULift.{v_l} W) (φ : IntModalFormula P) :
    CKForces (CKFrame.ulift.{v_l} F) V.ulift x φ ↔ CKForces F V x.down φ := by
  induction φ generalizing x with
  | var _ => rfl
  | bot => exact ⟨fun h ↦ congrArg ULift.down h, fun h ↦ ULift.ext h⟩
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ x) (ih₂ x)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ x) (ih₂ x)
  | imp _ _ ih₁ ih₂ =>
    refine ⟨fun h y hxy hφ ↦ (ih₂ (ULift.up y)).mp (h hxy ((ih₁ (ULift.up y)).mpr hφ)),
      fun h y hxy hφ ↦ (ih₂ y).mpr (h hxy ((ih₁ y).mp hφ))⟩
  | box _ ih =>
    refine ⟨fun h y z hxy hyz ↦ (ih (ULift.up z)).mp (h hxy hyz),
      fun h y z hxy hyz ↦ (ih z).mpr (h hxy hyz)⟩
  | dia _ ih =>
    refine ⟨fun h y hxy ↦ ?_, fun h y hxy ↦ ?_⟩
    · obtain ⟨z, hyz, hz⟩ := h (y := ULift.up y) hxy
      exact ⟨z.down, hyz, (ih z).mp hz⟩
    · obtain ⟨z, hyz, hz⟩ := h hxy
      exact ⟨ULift.up z, hyz, (ih (ULift.up z)).mpr hz⟩

private theorem ckForces_bind {P : Type u'} {W : Type w'} (F : CKFrame W) (V : CKValuation P F)
    (σ : P → IntModalFormula P) (x : W) (φ : IntModalFormula P) :
    CKForces F V x (φ.bind σ) ↔
      CKForces F ⟨fun p ↦ {w | CKForces F V w (σ p)}, fun _ _ _ hle h ↦ CKForces.mono hle h,
        fun _ ↦ ckForces_expl F V _⟩ x φ := by
  induction φ generalizing x with
  | var _ => rfl
  | bot => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ x) (ih₂ x)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ x) (ih₂ x)
  | imp _ _ ih₁ ih₂ =>
    exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ imp_congr (ih₁ y) (ih₂ y)
  | box _ ih =>
    exact forall_congr' fun _ ↦ forall_congr' fun z ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ ih z
  | dia _ ih =>
    exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦
      exists_congr fun z ↦ and_congr_right fun _ ↦ ih z

/-- Frame validity `F ⊩ φ`: `φ` is forced at every world under every valuation on `F`. -/
@[expose] def ValidOnFrame {P : Type u'} {W : Type w'} (F : CKFrame W)
    (φ : IntModalFormula P) : Prop :=
  ∀ (V : CKValuation P F) (x : W), CKForces F V x φ

/-- Characterization of `ValidOnFrame`. -/
@[grind =] theorem validOnFrame_iff {P : Type u'} {W : Type w'} {F : CKFrame W}
    {φ : IntModalFormula P} :
    ValidOnFrame F φ ↔ ∀ (V : CKValuation P F) (x : W), CKForces F V x φ := Iff.rfl

/-- Frame validity of an axiom set `Ax`. -/
@[expose] def ValidOnFrameAxioms {P : Type u'} {W : Type w'} (F : CKFrame W)
    (Ax : Set (IntModalFormula P)) : Prop :=
  ∀ α ∈ Ax, ValidOnFrame F α

/-- Characterization of `ValidOnFrameAxioms`. -/
@[grind =] theorem validOnFrameAxioms_iff {P : Type u'} {W : Type w'} {F : CKFrame W}
    {Ax : Set (IntModalFormula P)} :
    ValidOnFrameAxioms F Ax ↔ ∀ α ∈ Ax, ValidOnFrame F α := Iff.rfl

/-- Substitution instances of axioms validated by `F` are validated by `F`. -/
theorem ValidOnFrame.of_mem_substClosure {P : Type u'} {W : Type w'} {F : CKFrame W}
    {Ax : Set (IntModalFormula P)} {φ : IntModalFormula P}
    (hAx : ValidOnFrameAxioms F Ax) (hmem : φ ∈ substClosure Ax) : ValidOnFrame F φ := by
  rcases hmem with ⟨α, hα, σ, rfl⟩
  intro V x
  exact (ckForces_bind F V σ x α).mpr (hAx α hα _ x)

/-- Consecution validity in a model `(F, V)`: `F, V ⊩ Γ ⇒ φ`. -/
@[expose] def ValidInConseq {P : Type u'} {W : Type w'} (F : CKFrame W) (V : CKValuation P F)
    (Γ : Set (IntModalFormula P)) (φ : IntModalFormula P) : Prop :=
  ∀ x : W, (∀ ψ ∈ Γ, CKForces F V x ψ) → CKForces F V x φ

/-- Characterization of `ValidInConseq`. -/
@[grind =] theorem validInConseq_iff {P : Type u'} {W : Type w'} {F : CKFrame W}
    {V : CKValuation P F} {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    ValidInConseq F V Γ φ ↔ ∀ x : W, (∀ ψ ∈ Γ, CKForces F V x ψ) → CKForces F V x φ := Iff.rfl

/-- Semantic entailment `Γ ⊨_{FClass} φ` across a class of `CKFrame`s in `Type w'`. -/
@[expose] def CKEntails.{u_e, w_e} {P : Type u_e} (FClass : ∀ {W : Type w_e}, CKFrame W → Prop)
    (Γ : Set (IntModalFormula P)) (φ : IntModalFormula P) : Prop :=
  ∀ {W : Type w_e} (F : CKFrame W), FClass F →
    ∀ (V : CKValuation P F) (x : W), (∀ ψ ∈ Γ, CKForces F V x ψ) → CKForces F V x φ

/-- Characterization of `CKEntails`. -/
@[grind =] theorem ckEntails_iff.{u_e, w_e} {P : Type u_e}
    {FClass : ∀ {W : Type w_e}, CKFrame W → Prop} {Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P} :
    CKEntails.{u_e, w_e} FClass Γ φ ↔
      ∀ {W : Type w_e} (F : CKFrame W), FClass F →
        ∀ (V : CKValuation P F) (x : W), (∀ ψ ∈ Γ, CKForces F V x ψ) → CKForces F V x φ :=
  Iff.rfl

end IntModalFormula

namespace CKFrame

/-- Under `SatisfiesCdStrong`, `◇φ` reduces to a direct modal successor forcing `φ`. -/
theorem SatisfiesCdStrong.ckForces_dia_iff {P : Type u'} {W : Type w'} {F : CKFrame W}
    (hcd : F.SatisfiesCdStrong) (V : CKValuation P F) (x : W) (φ : IntModalFormula P) :
    IntModalFormula.CKForces F V x φ.dia ↔
      ∃ z : W, F.rel x z ∧ IntModalFormula.CKForces F V z φ := by
  refine ⟨fun h ↦ h (F.le_refl x), fun ⟨z, hxz, hz⟩ y hxy ↦ ?_⟩
  obtain ⟨u, hyu, hzu⟩ := hcd x y z hxy hxz
  exact ⟨u, hyu, IntModalFormula.CKForces.mono hzu hz⟩

/-- `SatisfiesNdSuff` validates `axNdFormula`. -/
theorem SatisfiesNdSuff.validOnFrame_axNdFormula {P : Type u'} {W : Type w'} {F : CKFrame W}
    (h : F.SatisfiesNdSuff) :
    IntModalFormula.ValidOnFrame F (IntModalFormula.axNdFormula : IntModalFormula P) := by
  intro V x y _ hdia
  obtain ⟨z, hyz, hz⟩ := hdia (F.le_refl y)
  exact h y (hz ▸ hyz)

/-- `SatisfiesCdStrong` validates `axCdFormula`. -/
theorem SatisfiesCdStrong.validOnFrame_axCdFormula {P : Type u'} {W : Type w'} {F : CKFrame W}
    (h : F.SatisfiesCdStrong) (p q : P) :
    IntModalFormula.ValidOnFrame F (IntModalFormula.axCdFormula p q) := by
  intro V x y _ hdia
  obtain ⟨z, hyz, hp | hq⟩ := (h.ckForces_dia_iff V y _).mp hdia
  · exact Or.inl ((h.ckForces_dia_iff V y _).mpr ⟨z, hyz, hp⟩)
  · exact Or.inr ((h.ckForces_dia_iff V y _).mpr ⟨z, hyz, hq⟩)

/-- `SatisfiesCdStrong` validates `axWCDFormula`. -/
theorem SatisfiesCdStrong.validOnFrame_axWCDFormula {P : Type u'} {W : Type w'} {F : CKFrame W}
    (h : F.SatisfiesCdStrong) (p q : P) :
    IntModalFormula.ValidOnFrame F (IntModalFormula.axWCDFormula p q) := by
  intro V x y _ hbox z hyz himp u v hzu huv
  rcases hbox (F.le_trans hyz hzu) huv with hp | hq
  · exact himp hzu ((h.ckForces_dia_iff V u _).mpr ⟨v, huv, hp⟩) (F.le_refl u) huv
  · exact hq

/-- Together with `SatisfiesCdStrong`, `SatisfiesIdbWeak` validates `axIdbFormula`. -/
theorem SatisfiesIdbWeak.validOnFrame_axIdbFormula_of_cdStrong {P : Type u'} {W : Type w'}
    {F : CKFrame W} (hidb : F.SatisfiesIdbWeak) (hcd : F.SatisfiesCdStrong) (p q : P) :
    IntModalFormula.ValidOnFrame F (IntModalFormula.axIdbFormula p q) := by
  intro V x y _ himp u v hyu huv w hvw hp
  obtain ⟨s, hus, hsw⟩ := hidb u v w huv hvw
  exact himp (F.le_trans hyu hus) ((hcd.ckForces_dia_iff V s _).mpr ⟨w, hsw, hp⟩)
    (F.le_refl s) hsw

end CKFrame

namespace IntBoxFormula

/-- Birelational Kripke forcing for diamond-free formulas `IntBoxFormula`. -/
@[expose] def CKForces {P : Type u'} {W : Type w'} (F : CKFrame W) (V : CKValuation P F)
    (x : W) (φ : IntBoxFormula P) : Prop :=
  IntModalFormula.CKForces F V x φ.toIntModalFormula

/-- Equivalence between `IntModalFormula.CKForces` on `φ.toIntModalFormula` and
`IntBoxFormula.CKForces`. -/
@[simp, grind =] theorem ckForces_toIntModalFormula_iff {P : Type u'} {W : Type w'}
    (F : CKFrame W) (V : CKValuation P F) (x : W) (φ : IntBoxFormula P) :
    IntModalFormula.CKForces F V x φ.toIntModalFormula ↔ CKForces F V x φ := Iff.rfl

/-- Forcing clause for `IntBoxFormula.var`. -/
@[simp, grind =] theorem ckForces_var {P : Type u'} {W : Type w'} (F : CKFrame W)
    (V : CKValuation P F) (x : W) (p : P) : CKForces F V x (var p) ↔ x ∈ V p := Iff.rfl
/-- Forcing clause for `IntBoxFormula.bot`. -/
@[simp, grind =] theorem ckForces_bot {P : Type u'} {W : Type w'} (F : CKFrame W)
    (V : CKValuation P F) (x : W) : CKForces F V x bot ↔ x = F.expl := Iff.rfl
/-- Forcing clause for `IntBoxFormula.and`. -/
@[simp, grind =] theorem ckForces_and {P : Type u'} {W : Type w'} (F : CKFrame W)
    (V : CKValuation P F) (x : W) (φ ψ : IntBoxFormula P) :
    CKForces F V x (φ.and ψ) ↔ CKForces F V x φ ∧ CKForces F V x ψ := Iff.rfl
/-- Forcing clause for `IntBoxFormula.or`. -/
@[simp, grind =] theorem ckForces_or {P : Type u'} {W : Type w'} (F : CKFrame W)
    (V : CKValuation P F) (x : W) (φ ψ : IntBoxFormula P) :
    CKForces F V x (φ.or ψ) ↔ CKForces F V x φ ∨ CKForces F V x ψ := Iff.rfl
/-- Forcing clause for `IntBoxFormula.imp`. -/
@[simp, grind =] theorem ckForces_imp {P : Type u'} {W : Type w'} (F : CKFrame W)
    (V : CKValuation P F) (x : W) (φ ψ : IntBoxFormula P) :
    CKForces F V x (φ.imp ψ) ↔ ∀ ⦃y : W⦄, F.le x y → CKForces F V y φ → CKForces F V y ψ :=
  Iff.rfl
/-- Forcing clause for `IntBoxFormula.neg`. -/
@[simp, grind =] theorem ckForces_neg {P : Type u'} {W : Type w'} (F : CKFrame W)
    (V : CKValuation P F) (x : W) (φ : IntBoxFormula P) :
    CKForces F V x φ.neg ↔ ∀ ⦃y : W⦄, F.le x y → CKForces F V y φ → y = F.expl := Iff.rfl
/-- Forcing clause for `IntBoxFormula.box`. -/
@[simp, grind =] theorem ckForces_box {P : Type u'} {W : Type w'} (F : CKFrame W)
    (V : CKValuation P F) (x : W) (φ : IntBoxFormula P) :
    CKForces F V x φ.box ↔ ∀ ⦃y z : W⦄, F.le x y → F.rel y z → CKForces F V z φ := Iff.rfl

end IntBoxFormula

/-- Soundness of `CKDerives` at a world `x` of any frame validating `Ax`. -/
theorem CKDerives.ckForces_of_forall_ckForces {P : Type u'} {W : Type w'} {F : CKFrame W}
    {V : CKValuation P F} {Ax Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} {x : W}
    (hAx : IntModalFormula.ValidOnFrameAxioms F Ax) (hder : CKDerives Ax Γ φ)
    (hΓ : ∀ ψ ∈ Γ, IntModalFormula.CKForces F V x ψ) :
    IntModalFormula.CKForces F V x φ := by
  induction hder generalizing x with
  | hyp hm => exact hΓ _ hm
  | mp _ _ ih₁ ih₂ => exact ih₁ hΓ (F.le_refl x) (ih₂ hΓ)
  | axI1 _ _ => exact fun _ _ hφ _ hyz _ ↦ IntModalFormula.CKForces.mono hyz hφ
  | axI2 _ _ _ =>
    exact fun _ _ h₁ _ hyz h₂ _ hzw h₃ ↦ h₁ (F.le_trans hyz hzw) h₃ (F.le_refl _) (h₂ hzw h₃)
  | axC1 _ _ => exact fun _ _ h ↦ h.1
  | axC2 _ _ => exact fun _ _ h ↦ h.2
  | axC3 _ _ => exact fun _ _ hφ _ hyz hψ ↦ ⟨IntModalFormula.CKForces.mono hyz hφ, hψ⟩
  | axD1 _ _ => exact fun _ _ hφ ↦ Or.inl hφ
  | axD2 _ _ => exact fun _ _ hψ ↦ Or.inr hψ
  | axD3 _ _ _ => exact fun _ _ h₁ _ hyz h₂ _ hzw h₃ ↦ h₃.elim (h₁ (F.le_trans hyz hzw)) (h₂ hzw)
  | axEFQ ψ =>
    intro _ _ hbot
    rw [IntModalFormula.ckForces_bot] at hbot
    rw [hbot]
    exact IntModalFormula.ckForces_expl F V ψ
  | axKb _ _ =>
    exact fun _ _ hbox _ hyz hφ _ _ hzu huv ↦
      hbox (F.le_trans hyz hzu) huv (F.le_refl _) (hφ hzu huv)
  | axKd _ _ =>
    intro _ _ hbox _ hyz hdia _ hzu
    obtain ⟨v, huv, hφ⟩ := hdia hzu
    exact ⟨v, huv, hbox (F.le_trans hyz hzu) huv (F.le_refl v) hφ⟩
  | axExt hmem => exact IntModalFormula.ValidOnFrame.of_mem_substClosure hAx hmem V x
  | nec _ ih => exact fun _ _ _ _ ↦ ih (fun _ hm ↦ False.elim hm)

/-- Soundness of `CKBoxDerives` over all birelational `CKFrame`s. -/
theorem CKBoxDerives.sound {P : Type u'} {W : Type w'} {Γ : Set (IntBoxFormula P)}
    {φ : IntBoxFormula P} (hder : CKBoxDerives Γ φ) (F : CKFrame W) (V : CKValuation P F)
    (x : W) (hΓ : ∀ ψ ∈ Γ, IntBoxFormula.CKForces F V x ψ) : IntBoxFormula.CKForces F V x φ := by
  exact (IntBoxFormula.ckForces_toIntModalFormula_iff F V x φ).mp <|
    CKDerives.ckForces_of_forall_ckForces (Ax := ∅) (fun _ h ↦ h.elim)
      (CKDerives.toIntModalFormula_ckBoxDerives hder)
      (fun _ ⟨ψ, hψ, h⟩ ↦
        h ▸ (IntBoxFormula.ckForces_toIntModalFormula_iff _ _ _ _).mpr (hΓ ψ hψ))

end Semantics

end PaperLib.IntuitionisticModal

namespace Papers.arxiv_2408_00262

open PaperLib.IntuitionisticModal

universe u v w

/-! ### Generalized Hilbert Calculus Rules and Admissible Structural Properties -/

section HilbertSystem
variable {P : Type u}

/-- Axiom-instance inference rule: every substitution instance of the base $\mathsf{CK}$ axioms
or of the extension axiom set `Ax` is derivable in any context `Γ`. -/
theorem ck_rule_ax {Ax Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} (p q r : P)
    (hφ : φ ∈ IntModalFormula.substClosure (IntModalFormula.ckAxiomSet p q r) ∪
      IntModalFormula.substClosure Ax) :
    CKDerives Ax Γ φ := by
  rw [← IntModalFormula.substClosure_union] at hφ
  exact (CKDerives.ckDerives_union_ckAxiomSet_iff p q r).mp (CKDerives.axExt hφ)

/-- Modus ponens inference rule for `CKDerives Ax`. -/
theorem ck_rule_mp {Ax Γ : Set (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (hφ : CKDerives Ax Γ φ) (himp : CKDerives Ax Γ (φ.imp ψ)) : CKDerives Ax Γ ψ := by
  exact CKDerives.mp himp hφ

/-- Necessitation inference rule: theoremhood from `∅ ⊢ φ` yields `Γ ⊢ □φ`. -/
theorem ck_rule_nec {Ax : Set (IntModalFormula P)} (Γ : Set (IntModalFormula P))
    {φ : IntModalFormula P} (hφ : CKDerives Ax ∅ φ) : CKDerives Ax Γ φ.box := by
  exact CKDerives.nec hφ

/-- Element (hypothesis) inference rule: membership `φ ∈ Γ` yields `Γ ⊢ φ`. -/
theorem ck_rule_el {Ax Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} (hφ : φ ∈ Γ) :
    CKDerives Ax Γ φ := by exact CKDerives.hyp hφ

/-- Admissible weakening (monotonicity) under context inclusion `Γ ⊆ Γ'`. -/
theorem ck_monotone {Ax Γ Γ' : Set (IntModalFormula P)} {φ : IntModalFormula P}
    (hsub : Γ ⊆ Γ') (h : CKDerives Ax Γ φ) : CKDerives Ax Γ' φ := by exact h.mono hsub

/-- Admissible weakening adding an arbitrary context `Γ'` via set union `Γ ∪ Γ'`. -/
theorem ck_monotone_union {Ax Γ : Set (IntModalFormula P)} (Γ' : Set (IntModalFormula P))
    {φ : IntModalFormula P} (h : CKDerives Ax Γ φ) : CKDerives Ax (Γ ∪ Γ') φ := by
  exact h.mono Set.subset_union_left

/-- Admissible compositionality (multicut) rule for `CKDerives Ax`. -/
theorem ck_compositional {Ax Γ Δ : Set (IntModalFormula P)} {φ : IntModalFormula P}
    (hΓ : ∀ δ ∈ Δ, CKDerives Ax Γ δ) (hΔ : CKDerives Ax Δ φ) : CKDerives Ax Γ φ := by
  exact hΔ.of_forall_derives hΓ

/-- Admissible structurality (uniform substitution) rule for `CKDerives Ax`. -/
theorem ck_structural {Ax Γ : Set (IntModalFormula P)} {φ : IntModalFormula P}
    (σ : P → IntModalFormula P) (h : CKDerives Ax Γ φ) :
    CKDerives Ax (IntModalFormula.bind σ '' Γ) (φ.bind σ) := by exact h.subst σ

/-- Finitariness (syntactic compactness) of `CKDerives Ax`: a formula is derivable from `Γ` if
and only if it is derivable from some finite subset `Γ' ⊆ Γ`. -/
theorem ck_finitary {Ax Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    CKDerives Ax Γ φ ↔
      ∃ Γ' : Finset (IntModalFormula P),
        (↑Γ' : Set (IntModalFormula P)) ⊆ Γ ∧ CKDerives Ax (↑Γ') φ := by
  exact CKDerives.iff_exists_finset_subset

/-- Bilateral deduction-detachment theorem for `CKDerives Ax`: `insert φ Γ ⊢ ψ` if and only if
`Γ ⊢ φ → ψ`. -/
theorem ck_deduction_detachment {Ax Γ : Set (IntModalFormula P)} {φ ψ : IntModalFormula P} :
    CKDerives Ax (insert φ Γ) ψ ↔ CKDerives Ax Γ (φ.imp ψ) := by exact CKDerives.insert_iff

/-- Admissible modal $K$-rule: `Γ ⊢ φ` entails `□(Γ) ⊢ □φ`. -/
theorem ck_modal_k_rule {Ax Γ : Set (IntModalFormula P)} {φ : IntModalFormula P}
    (h : CKDerives Ax Γ φ) : CKDerives Ax (IntModalFormula.boxImage Γ) φ.box := by
  exact h.box_image

/-! ### Deductive Theories, Prime Theories, and the Pair Lindenbaum Lemma -/

/-- A set of formulas `Γ` is a deductive theory over `Ax` when it is closed under
`CKDerives Ax`. -/
def IsDeductiveTheory (Ax Γ : Set (IntModalFormula P)) : Prop :=
  ∀ ⦃φ : IntModalFormula P⦄, CKDerives Ax Γ φ → φ ∈ Γ

/-- Definitional unfolding of `IsDeductiveTheory`. -/
lemma isDeductiveTheory_def (Ax Γ : Set (IntModalFormula P)) :
    IsDeductiveTheory Ax Γ = ∀ ⦃φ : IntModalFormula P⦄, CKDerives Ax Γ φ → φ ∈ Γ := by rfl

/-- Characterization of `IsDeductiveTheory`. -/
@[simp, grind =] theorem isDeductiveTheory_iff {Ax Γ : Set (IntModalFormula P)} :
    IsDeductiveTheory Ax Γ ↔ ∀ ⦃φ : IntModalFormula P⦄, CKDerives Ax Γ φ → φ ∈ Γ := by rfl

/-- A set of formulas `Γ` is prime when `φ ∨ ψ ∈ Γ` implies `φ ∈ Γ` or `ψ ∈ Γ`. -/
def IsPrimeSet (Γ : Set (IntModalFormula P)) : Prop :=
  ∀ ⦃φ ψ : IntModalFormula P⦄, φ.or ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ

/-- Definitional unfolding of `IsPrimeSet`. -/
lemma isPrimeSet_def (Γ : Set (IntModalFormula P)) :
    IsPrimeSet Γ = ∀ ⦃φ ψ : IntModalFormula P⦄, φ.or ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ := by rfl

/-- Characterization of `IsPrimeSet`. -/
@[simp, grind =] theorem isPrimeSet_iff {Γ : Set (IntModalFormula P)} :
    IsPrimeSet Γ ↔ ∀ ⦃φ ψ : IntModalFormula P⦄, φ.or ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ := by rfl

/-- Every `PrimeTheory Ax` is a deductive theory over `Ax`. -/
theorem PrimeTheory.isDeductiveTheory {Ax : Set (IntModalFormula P)} (T : PrimeTheory Ax) :
    IsDeductiveTheory Ax (T : Set (IntModalFormula P)) := by
  rw [isDeductiveTheory_iff]; exact fun _ hφ ↦ T.closed hφ

/-- Every `PrimeTheory Ax` has a prime underlying set of formulas. -/
theorem PrimeTheory.isPrimeSet {Ax : Set (IntModalFormula P)} (T : PrimeTheory Ax) :
    IsPrimeSet (T : Set (IntModalFormula P)) := by
  rw [isPrimeSet_iff]; exact fun _ _ h ↦ T.prime h

/-- A set of formulas `Γ` is both a deductive theory over `Ax` and prime if and only if `Γ` is
the carrier of a `PrimeTheory Ax`. -/
theorem isDeductiveTheory_and_isPrimeSet_iff_exists_primeTheory
    {Ax Γ : Set (IntModalFormula P)} :
    IsDeductiveTheory Ax Γ ∧ IsPrimeSet Γ ↔ ∃ T : PrimeTheory Ax, T.carrier = Γ := by
  rw [isDeductiveTheory_iff, isPrimeSet_iff]
  refine ⟨fun ⟨hcl, hpr⟩ ↦ ⟨⟨Γ, fun h ↦ hcl h, fun h ↦ hpr h⟩, rfl⟩, ?_⟩
  rintro ⟨T, rfl⟩; exact ⟨fun _ h ↦ T.closed h, fun _ _ h ↦ T.prime h⟩

/-- The full formula set `PrimeTheory.topTheory Ax` contains `⊥` and is an inconsistent prime
theory. -/
theorem bot_mem_topTheory (Ax : Set (IntModalFormula P)) :
    IntModalFormula.bot ∈ PrimeTheory.topTheory Ax := by
  exact PrimeTheory.mem_topTheory IntModalFormula.bot

/-- Inconsistent prime theories containing `⊥` exist for every axiom set `Ax`. -/
theorem inconsistent_primeTheory_exists (Ax : Set (IntModalFormula P)) :
    ∃ T : PrimeTheory Ax, IntModalFormula.bot ∈ T := by
  exact ⟨PrimeTheory.topTheory Ax, bot_mem_topTheory Ax⟩

private lemma mem_imp_disjList {Ax Γ : Set (IntModalFormula P)} {δ : IntModalFormula P}
    {L : List (IntModalFormula P)} (hδ : δ ∈ L) :
    CKDerives Ax Γ (δ.imp (IntModalFormula.disjList L)) := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil hδ)
  | cons a tl ih =>
    cases tl with
    | nil =>
      rw [List.mem_singleton.mp hδ, IntModalFormula.disjList_singleton]
      exact CKDerives.imp_self a
    | cons b rest =>
      rw [IntModalFormula.disjList_cons_cons]
      rcases List.mem_cons.mp hδ with rfl | htl
      · exact CKDerives.axD1 δ (IntModalFormula.disjList (b :: rest))
      · exact CKDerives.imp_trans (ih htl)
          (CKDerives.axD2 a (IntModalFormula.disjList (b :: rest)))

/-- Pair derivability from a prime theory `T` into `Δ` holds if and only if `T` is inconsistent
(`⊥ ∈ T`) or intersects `Δ`. -/
theorem primeTheory_pairDerives_iff {Ax : Set (IntModalFormula P)} (T : PrimeTheory Ax)
    (Δ : Set (IntModalFormula P)) :
    CKPairDerives Ax T.carrier Δ ↔ IntModalFormula.bot ∈ T ∨ ∃ δ ∈ Δ, δ ∈ T := by
  refine ⟨fun ⟨L, hL, hder⟩ ↦ ?_, ?_⟩
  · have hmem : IntModalFormula.disjList L ∈ T := T.closed hder
    by_cases hb : IntModalFormula.bot ∈ T
    · exact Or.inl hb
    · obtain ⟨δ, hδL, hδT⟩ := (PrimeTheory.disjList_mem_iff hb).mp hmem
      exact Or.inr ⟨δ, hL δ hδL, hδT⟩
  · rintro (hb | ⟨δ, hδΔ, hδT⟩)
    · exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), CKDerives.hyp hb⟩
    · exact CKPairDerives.of_mem hδT hδΔ

/-- Non-derivability of a set `Δ` from a prime theory `T` holds if and only if `T` is consistent
(`⊥ ∉ T`) and disjoint from `Δ`. -/
theorem primeTheory_not_pairDerives_iff {Ax : Set (IntModalFormula P)} (T : PrimeTheory Ax)
    (Δ : Set (IntModalFormula P)) :
    ¬ CKPairDerives Ax T.carrier Δ ↔ IntModalFormula.bot ∉ T ∧ ∀ δ ∈ Δ, δ ∉ T := by
  rw [primeTheory_pairDerives_iff, not_or, not_exists]; simp only [not_and]

/-- **Pair Lindenbaum Lemma**: if `Γ` does not pair-derive `Δ` in
$\mathsf{CK} \oplus \mathsf{Ax}$, then `Γ` extends to a prime theory `Γ'` that still does not
pair-derive `Δ` (and is therefore consistent and disjoint from `Δ`). -/
theorem lindenbaum_pair {Ax Γ Δ : Set (IntModalFormula P)} (hnot : ¬ CKPairDerives Ax Γ Δ) :
    ∃ Γ' : PrimeTheory Ax, Γ ⊆ Γ'.carrier ∧ ¬ CKPairDerives Ax Γ'.carrier Δ := by
  classical
  have hnot_bot : ¬ CKPairDerives Ax Γ (insert IntModalFormula.bot Δ) := by
    rintro ⟨L, hL, hder⟩
    let L' : List (IntModalFormula P) := L.filter fun x ↦ decide (x ≠ IntModalFormula.bot)
    have hL' : ∀ δ ∈ L', δ ∈ Δ := by
      intro δ hδ
      have hflt := List.mem_filter.mp hδ
      exact (Set.mem_insert_iff.mp (hL δ hflt.1)).resolve_left (of_decide_eq_true hflt.2)
    have himp : CKDerives Ax Γ
        ((IntModalFormula.disjList L).imp (IntModalFormula.disjList L')) :=
      CKDerives.disjList_imp_of_forall fun δ hδ ↦ by
        by_cases hEq : δ = IntModalFormula.bot
        · exact hEq ▸ CKDerives.axEFQ (IntModalFormula.disjList L')
        · exact mem_imp_disjList (List.mem_filter.mpr ⟨hδ, decide_eq_true hEq⟩)
    exact hnot ⟨L', hL', CKDerives.mp himp hder⟩
  obtain ⟨Γ', hsub, hdisj⟩ := CKDerives.exists_primeTheory_superset_not_pairDerives hnot_bot
  refine ⟨Γ', hsub, (primeTheory_not_pairDerives_iff Γ' Δ).mpr ⟨?_, ?_⟩⟩
  · exact hdisj IntModalFormula.bot (Set.mem_insert IntModalFormula.bot Δ)
  · exact fun δ hδ ↦ hdisj δ (Set.mem_insert_of_mem IntModalFormula.bot hδ)

/-- Singleton Lindenbaum specialization: if `Γ ⊬ φ` in $\mathsf{CK} \oplus \mathsf{Ax}$, then
`Γ` extends to a prime theory `Γ'` omitting `φ`. -/
theorem lindenbaum_singleton {Ax Γ : Set (IntModalFormula P)} {φ : IntModalFormula P}
    (hnot : ¬ CKDerives Ax Γ φ) :
    ∃ Γ' : PrimeTheory Ax, Γ ⊆ Γ'.carrier ∧ φ ∉ Γ' := by
  have hnp : ¬ CKPairDerives Ax Γ {φ} := by rw [CKPairDerives.singleton_iff]; exact hnot
  obtain ⟨Γ', hsub, hnot'⟩ := lindenbaum_pair hnp
  exact ⟨Γ', hsub, ((primeTheory_not_pairDerives_iff Γ' {φ}).mp hnot').2 φ rfl⟩

end HilbertSystem

/-! ### Relational Semantics: Persistence and Soundness -/

section PersistenceAndSoundness
variable {P : Type u}

/-- **Persistence Lemma**: birelational Kripke forcing is upward persistent along the frame
preorder `F.le`, using maximality of `F.expl` for the `⊥` clause. -/
theorem persistence {W : Type w} {F : CKFrame W} {V : CKValuation P F} {x y : W}
    {φ : IntModalFormula P} (hφ : IntModalFormula.CKForces F V x φ) (hxy : F.le x y) :
    IntModalFormula.CKForces F V y φ := by
  induction φ generalizing x y with
  | var p => exact V.val_upper p hxy hφ
  | bot =>
    rw [IntModalFormula.ckForces_bot] at hφ ⊢
    exact F.eq_of_expl_le (hφ ▸ hxy)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1 hxy, ih₂ hφ.2 hxy⟩
  | or _ _ ih₁ ih₂ => exact hφ.imp (fun h ↦ ih₁ h hxy) (fun h ↦ ih₂ h hxy)
  | imp _ _ _ _ => exact fun _ hyz ↦ hφ (F.le_trans hxy hyz)
  | box _ _ => exact fun _ _ hyz hzw ↦ hφ (F.le_trans hxy hyz) hzw
  | dia _ _ => exact fun _ hyz ↦ hφ (F.le_trans hxy hyz)

/-- Local soundness by structural induction on derivations in $\mathsf{CK} \oplus \mathsf{Ax}$
on any $\mathsf{CK}$-frame validating `Ax`. -/
theorem ckAx_forces_of_derives {W : Type w} {F : CKFrame W} {V : CKValuation P F}
    {Ax Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} {x : W}
    (hAx : IntModalFormula.ValidOnFrameAxioms F Ax) (hder : CKDerives Ax Γ φ)
    (hΓ : ∀ ψ ∈ Γ, IntModalFormula.CKForces F V x ψ) :
    IntModalFormula.CKForces F V x φ := by
  induction hder generalizing x with
  | hyp hm => exact hΓ _ hm
  | mp _ _ ih₁ ih₂ => exact ih₁ hΓ (F.le_refl x) (ih₂ hΓ)
  | axI1 φ ψ => exact fun y _ hφ _ hyz _ ↦ persistence hφ hyz
  | axI2 φ ψ χ =>
    exact fun y _ h₁ z hyz h₂ w hzw h₃ ↦ h₁ (F.le_trans hyz hzw) h₃ (F.le_refl w) (h₂ hzw h₃)
  | axC1 _ _ => exact fun _ _ h ↦ h.1
  | axC2 _ _ => exact fun _ _ h ↦ h.2
  | axC3 _ _ => exact fun _ _ hφ _ hyz hψ ↦ ⟨persistence hφ hyz, hψ⟩
  | axD1 _ _ => exact fun _ _ hφ ↦ Or.inl hφ
  | axD2 _ _ => exact fun _ _ hψ ↦ Or.inr hψ
  | axD3 _ _ _ => exact fun _ _ h₁ _ hyz h₂ _ hzw h₃ ↦ h₃.elim (h₁ (F.le_trans hyz hzw)) (h₂ hzw)
  | axEFQ ψ =>
    intro y _ hbot
    rw [IntModalFormula.ckForces_bot] at hbot
    rw [hbot]
    exact IntModalFormula.ckForces_expl F V ψ
  | axKb _ _ =>
    exact fun _ _ hbox _ hyz hφ u v hzu huv ↦
      hbox (F.le_trans hyz hzu) huv (F.le_refl v) (hφ hzu huv)
  | axKd _ _ =>
    intro _ _ hbox _ hyz hdia u hzu
    obtain ⟨v, huv, hφ⟩ := hdia hzu
    exact ⟨v, huv, hbox (F.le_trans hyz hzu) huv (F.le_refl v) hφ⟩
  | axExt hmem => exact IntModalFormula.ValidOnFrame.of_mem_substClosure hAx hmem V x
  | nec _ ih => exact fun _ _ _ _ ↦ ih (fun _ hm ↦ False.elim hm)

/-- **Soundness for Extensions**: if every frame in `FClass` validates `Ax`, then every
consecution derivable in $\mathsf{CK} \oplus \mathsf{Ax}$ is semantically entailed over
`FClass`. -/
theorem ckAx_soundness {Ax Γ : Set (IntModalFormula P)} {φ : IntModalFormula P}
    {FClass : ∀ {W : Type w}, CKFrame W → Prop}
    (hValid : ∀ {W : Type w} (F : CKFrame W), FClass F → IntModalFormula.ValidOnFrameAxioms F Ax)
    (hder : CKDerives Ax Γ φ) :
    IntModalFormula.CKEntails.{u, w} FClass Γ φ := by
  rw [IntModalFormula.ckEntails_iff]
  intro W F hF V x hΓ
  exact ckAx_forces_of_derives (hValid F hF) hder hΓ

/-- **Soundness for `CK`**: every consecution derivable in minimal constructive modal logic
$\mathsf{CK}$ (`Ax = ∅`) holds across the class of all $\mathsf{CK}$-frames. -/
theorem ck_soundness {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P}
    (hder : CKDerives ∅ Γ φ) :
    IntModalFormula.CKEntails.{u, w} (fun {_ : Type w} _ ↦ True) Γ φ := by
  exact ckAx_soundness (FClass := fun {_ : Type w} _ ↦ True) (fun _ _ _ hα ↦ False.elim hα) hder

end PersistenceAndSoundness

/-! ### Segments and the Canonical Segment Model -/

/-- A segment $(\Gamma, U)$ for $\mathsf{CK} \oplus \mathsf{Ax}$ consists of a prime theory
`head` together with a set `tail` of modal-successor prime theories reflecting `□`-formulas and
witnessing `◇`-formulas in `head`. -/
@[ext]
structure Segment {P : Type u} (Ax : Set (IntModalFormula P)) : Type u where
  /-- Prime theory `Γ` at the head of the segment. -/
  head : PrimeTheory Ax
  /-- Set `U` of modal-successor prime theories of the segment. -/
  tail : Set (PrimeTheory Ax)
  /-- Box reflection: if `□φ ∈ head`, then `φ ∈ Δ` for every `Δ ∈ tail`. -/
  box_mem : ∀ ⦃φ : IntModalFormula P⦄, φ.box ∈ head → ∀ ⦃Δ : PrimeTheory Ax⦄, Δ ∈ tail → φ ∈ Δ
  /-- Diamond witnessing: if `◇φ ∈ head`, then `φ ∈ Δ` for some `Δ ∈ tail`. -/
  dia_mem : ∀ ⦃φ : IntModalFormula P⦄, φ.dia ∈ head → ∃ Δ ∈ tail, φ ∈ Δ

namespace Segment
variable {P : Type u} {Ax : Set (IntModalFormula P)}

/-- Every prime theory in `S.tail` contains `IntModalFormula.boxPreimage S.head`. -/
theorem boxPreimage_subset_of_mem_tail (S : Segment Ax) {Δ : PrimeTheory Ax} (hΔ : Δ ∈ S.tail) :
    IntModalFormula.boxPreimage (S.head : Set (IntModalFormula P)) ⊆ Δ := by
  intro φ hφ
  exact S.box_mem hφ hΔ

/-- The designated exploding segment $(\mathbf{L}, \{\mathbf{L}\})$ whose head is
`PrimeTheory.topTheory Ax` and whose tail is `{PrimeTheory.topTheory Ax}`. -/
def expl (Ax : Set (IntModalFormula P)) : Segment Ax where
  head := PrimeTheory.topTheory Ax
  tail := {PrimeTheory.topTheory Ax}
  box_mem := fun {_} _ {Δ} hΔ ↦ by
    rw [Set.mem_singleton_iff.mp hΔ]
    exact PrimeTheory.mem_topTheory _
  dia_mem := fun {_} _ ↦
    ⟨PrimeTheory.topTheory Ax, Set.mem_singleton _, PrimeTheory.mem_topTheory _⟩

/-- Head of `Segment.expl Ax`. -/
@[simp, grind =] theorem expl_head (Ax : Set (IntModalFormula P)) :
    (Segment.expl Ax).head = PrimeTheory.topTheory Ax := by rfl

/-- Tail of `Segment.expl Ax`. -/
@[simp, grind =] theorem expl_tail (Ax : Set (IntModalFormula P)) :
    (Segment.expl Ax).tail = {PrimeTheory.topTheory Ax} := by rfl

/-- Default inhabitant of `Segment Ax` given by `Segment.expl Ax`. -/
instance instInhabited (Ax : Set (IntModalFormula P)) : Inhabited (Segment Ax) :=
  ⟨Segment.expl Ax⟩

/-- Any segment whose head is `PrimeTheory.topTheory Ax` necessarily has tail
`{PrimeTheory.topTheory Ax}`, since `◇⊥ ∈ topTheory Ax` forces `tail` to be nonempty and
`□⊥ ∈ topTheory Ax` forces every element of `tail` to contain `⊥`. -/
theorem tail_eq_singleton_topTheory_of_head_eq_topTheory {S : Segment Ax}
    (hhead : S.head = PrimeTheory.topTheory Ax) :
    S.tail = {PrimeTheory.topTheory Ax} := by
  have hdia_bot : (IntModalFormula.bot : IntModalFormula P).dia ∈ S.head :=
    hhead ▸ PrimeTheory.mem_topTheory _
  have hbox_bot : (IntModalFormula.bot : IntModalFormula P).box ∈ S.head :=
    hhead ▸ PrimeTheory.mem_topTheory _
  obtain ⟨Δ₀, hΔ₀, _⟩ := S.dia_mem hdia_bot
  have hall : ∀ Δ ∈ S.tail, Δ = PrimeTheory.topTheory Ax := fun Δ hΔ ↦
    PrimeTheory.eq_topTheory_iff_bot_mem.mpr (S.box_mem hbox_bot hΔ)
  ext Δ
  rw [Set.mem_singleton_iff]
  exact ⟨hall Δ, fun hEq ↦ hEq ▸ hall Δ₀ hΔ₀ ▸ hΔ₀⟩

/-- A segment equals `Segment.expl Ax` iff its head is `PrimeTheory.topTheory Ax`. -/
theorem eq_expl_iff_head_eq_topTheory {S : Segment Ax} :
    S = Segment.expl Ax ↔ S.head = PrimeTheory.topTheory Ax := by
  refine ⟨fun h ↦ h ▸ expl_head Ax, fun h ↦ ?_⟩
  ext1
  · rw [expl_head]; exact h
  · rw [expl_tail]; exact S.tail_eq_singleton_topTheory_of_head_eq_topTheory h

/-- A segment equals `Segment.expl Ax` if and only if `⊥` belongs to its head. -/
theorem eq_expl_iff_bot_mem {S : Segment Ax} :
    S = Segment.expl Ax ↔ IntModalFormula.bot ∈ S.head := by
  rw [eq_expl_iff_head_eq_topTheory, PrimeTheory.eq_topTheory_iff_bot_mem]

end Segment

section CanonicalSegmentModel
variable {P : Type u}

/-- Canonical segment $\mathsf{CK}$-frame $\mathfrak{X}_{\mathsf{CK} \oplus \mathsf{Ax}}$ on
`Segment Ax`, ordered by head inclusion `(Γ, U) ≲ (Γ', U') ↔ Γ ⊆ Γ'` with modal accessibility
`(Γ, U) R (Γ', U') ↔ Γ' ∈ U` and exploding world `Segment.expl Ax`. -/
def canonicalSegmentFrame (Ax : Set (IntModalFormula P)) : CKFrame (Segment Ax) where
  le S₁ S₂ := (S₁.head : Set (IntModalFormula P)) ⊆ S₂.head
  le_refl _ := Set.Subset.rfl
  le_trans h₁ h₂ := h₁.trans h₂
  expl := Segment.expl Ax
  eq_of_expl_le := fun {_} hle ↦
    Segment.eq_expl_iff_bot_mem.mpr (hle (by simp [Segment.expl_head]))
  rel S₁ S₂ := S₂.head ∈ S₁.tail
  rel_expl_iff := fun {_} ↦ by
    rw [Segment.expl_tail, Set.mem_singleton_iff, ← Segment.eq_expl_iff_head_eq_topTheory]

/-- Intuitionistic accessibility in `canonicalSegmentFrame Ax` is head inclusion. -/
@[simp, grind =] theorem canonicalSegmentFrame_le (Ax : Set (IntModalFormula P))
    (S₁ S₂ : Segment Ax) :
    (canonicalSegmentFrame Ax).le S₁ S₂ ↔ (S₁.head : Set (IntModalFormula P)) ⊆ S₂.head := by rfl

/-- Exploding world of `canonicalSegmentFrame Ax`. -/
@[simp, grind =] theorem canonicalSegmentFrame_expl (Ax : Set (IntModalFormula P)) :
    (canonicalSegmentFrame Ax).expl = Segment.expl Ax := by rfl

/-- Modal accessibility in `canonicalSegmentFrame Ax` is membership of `S₂.head` in
`S₁.tail`. -/
@[simp, grind =] theorem canonicalSegmentFrame_rel (Ax : Set (IntModalFormula P))
    (S₁ S₂ : Segment Ax) :
    (canonicalSegmentFrame Ax).rel S₁ S₂ ↔ S₂.head ∈ S₁.tail := by rfl

/-- Canonical valuation $V(p) = \{(\Gamma, U) \mid p \in \Gamma\}$ on
`canonicalSegmentFrame Ax`, forming the canonical model
$\mathfrak{M}_{\mathsf{CK} \oplus \mathsf{Ax}}$. -/
def canonicalSegmentValuation (Ax : Set (IntModalFormula P)) :
    CKValuation P (canonicalSegmentFrame Ax) where
  val p := {S : Segment Ax | IntModalFormula.var p ∈ S.head}
  val_upper _ := fun {_ _} hle hp ↦ hle hp
  expl_mem _ := by simp [canonicalSegmentFrame_expl, Segment.expl_head]

/-- Underlying set assigned to `p` by `canonicalSegmentValuation Ax`. -/
theorem canonicalSegmentValuation_apply (Ax : Set (IntModalFormula P)) (p : P) :
    canonicalSegmentValuation Ax p = {S : Segment Ax | IntModalFormula.var p ∈ S.head} := by rfl

/-- Membership characterization for `canonicalSegmentValuation Ax`. -/
@[simp, grind =] theorem mem_canonicalSegmentValuation_iff (Ax : Set (IntModalFormula P)) (p : P)
    (S : Segment Ax) :
    S ∈ canonicalSegmentValuation Ax p ↔ IntModalFormula.var p ∈ S.head := by rfl

/-! ### Diamond-Avoiding Segments, Truth Lemma, and Strong Completeness -/

/-- If `◇φ ∉ Γ` and `◇θ ∈ Γ` for a prime theory `Γ`, then `□⁻¹(Γ) ∪ {θ}` does not derive
`φ`. -/
theorem not_derives_insert_boxPreimage_of_dia_not_mem {Ax : Set (IntModalFormula P)}
    {Γ : PrimeTheory Ax} {φ θ : IntModalFormula P} (hφ : φ.dia ∉ Γ) (hθ : θ.dia ∈ Γ) :
    ¬ CKDerives Ax
        (insert θ (IntModalFormula.boxPreimage (Γ : Set (IntModalFormula P)))) φ := by
  intro hder
  have himp : CKDerives Ax (IntModalFormula.boxPreimage (Γ : Set (IntModalFormula P)))
      (θ.imp φ) := CKDerives.insert_iff.mp hder
  have hbox : CKDerives Ax (Γ : Set (IntModalFormula P)) (θ.imp φ).box :=
    himp.box_image.mono (IntModalFormula.boxImage_boxPreimage_subset _)
  have hdia : CKDerives Ax (Γ : Set (IntModalFormula P)) φ.dia :=
    CKDerives.mp (CKDerives.mp (CKDerives.axKd θ φ) hbox) (CKDerives.hyp hθ)
  exact hφ (Γ.closed hdia)

/-- If `□ψ ∉ Γ` for a prime theory `Γ`, then `□⁻¹(Γ)` does not derive `ψ`. -/
theorem not_derives_boxPreimage_of_box_not_mem {Ax : Set (IntModalFormula P)}
    {Γ : PrimeTheory Ax} {ψ : IntModalFormula P} (hψ : ψ.box ∉ Γ) :
    ¬ CKDerives Ax (IntModalFormula.boxPreimage (Γ : Set (IntModalFormula P))) ψ := by
  intro hder
  have hbox : CKDerives Ax (Γ : Set (IntModalFormula P)) ψ.box :=
    hder.box_image.mono (IntModalFormula.boxImage_boxPreimage_subset _)
  exact hψ (Γ.closed hbox)

/-- **Diamond-Avoiding Segment Lemma**: for any prime theory `Γ` and formula `φ` with `◇φ ∉ Γ`,
there exists a segment `S` with head `Γ` such that `φ ∉ Δ` for every `Δ ∈ S.tail`. -/
theorem exists_segment_avoiding {Ax : Set (IntModalFormula P)} (Γ : PrimeTheory Ax)
    {φ : IntModalFormula P} (hφ : φ.dia ∉ Γ) :
    ∃ S : Segment Ax, S.head = Γ ∧ ∀ Δ ∈ S.tail, φ ∉ Δ := by
  have hex : ∀ θ : {θ : IntModalFormula P // θ.dia ∈ Γ},
      ∃ Δ : PrimeTheory Ax,
        insert θ.1 (IntModalFormula.boxPreimage (Γ : Set (IntModalFormula P))) ⊆ Δ.carrier ∧
          φ ∉ Δ :=
    fun θ ↦ lindenbaum_singleton (not_derives_insert_boxPreimage_of_dia_not_mem hφ θ.2)
  let witness : {θ : IntModalFormula P // θ.dia ∈ Γ} → PrimeTheory Ax :=
    fun θ ↦ Classical.choose (hex θ)
  have hwit : ∀ θ : {θ : IntModalFormula P // θ.dia ∈ Γ},
      insert θ.1 (IntModalFormula.boxPreimage (Γ : Set (IntModalFormula P))) ⊆
        (witness θ).carrier ∧ φ ∉ witness θ :=
    fun θ ↦ Classical.choose_spec (hex θ)
  refine ⟨{
    head := Γ, tail := Set.range witness
    box_mem := by rintro ψ hψ _ ⟨θ, rfl⟩; exact (hwit θ).1 (Set.mem_insert_of_mem θ.1 hψ)
    dia_mem := fun θ hθ ↦
      ⟨witness ⟨θ, hθ⟩, ⟨⟨θ, hθ⟩, rfl⟩, (hwit ⟨θ, hθ⟩).1 (Set.mem_insert _ _)⟩
  }, rfl, ?_⟩
  rintro _ ⟨θ, rfl⟩; exact (hwit θ).2

/-- Every prime theory `Γ` occurs as the head of at least one segment `(Γ, U)`. -/
theorem exists_segment_with_head {Ax : Set (IntModalFormula P)} (Γ : PrimeTheory Ax) :
    ∃ S : Segment Ax, S.head = Γ := by
  by_cases hbot : (IntModalFormula.bot : IntModalFormula P).dia ∈ Γ
  · refine ⟨{
      head := Γ
      tail := {Δ : PrimeTheory Ax |
        IntModalFormula.boxPreimage (Γ : Set (IntModalFormula P)) ⊆ Δ}
      box_mem := fun {_} hφ {_} hΔ ↦ hΔ hφ
      dia_mem := fun {_} _ ↦
        ⟨PrimeTheory.topTheory Ax, fun _ _ ↦ PrimeTheory.mem_topTheory _,
          PrimeTheory.mem_topTheory _⟩
    }, rfl⟩
  · obtain ⟨S, hhead, _⟩ := exists_segment_avoiding Γ hbot
    exact ⟨S, hhead⟩

/-- Over empty axioms, `Segment ∅` is nontrivial: there exists a consistent segment distinct
from `Segment.expl ∅`. -/
instance Segment.instNontrivialEmpty :
    Nontrivial (Segment (∅ : Set (IntModalFormula P))) := by
  obtain ⟨Γ, _, hbot⟩ := lindenbaum_singleton (CKDerives.not_derives_empty_bot (P := P))
  obtain ⟨S, hhead⟩ := exists_segment_with_head Γ
  refine ⟨⟨S, Segment.expl ∅, fun hEq ↦ ?_⟩⟩
  exact hbot (hhead ▸ Segment.eq_expl_iff_bot_mem.mp hEq)

/-- **Segment Truth Lemma**: in the canonical segment model
$\mathfrak{M}_{\mathsf{CK} \oplus \mathsf{Ax}}$, a segment `S` forces `φ` if and only if
`φ ∈ S.head`. -/
theorem segment_truth_lemma {Ax : Set (IntModalFormula P)} (S : Segment Ax)
    (φ : IntModalFormula P) :
    IntModalFormula.CKForces (canonicalSegmentFrame Ax) (canonicalSegmentValuation Ax) S φ ↔
      φ ∈ S.head := by
  induction φ generalizing S with
  | var p => simp
  | bot =>
    rw [IntModalFormula.ckForces_bot, canonicalSegmentFrame_expl, Segment.eq_expl_iff_bot_mem]
  | and ψ χ ih₁ ih₂ => rw [IntModalFormula.ckForces_and, ih₁ S, ih₂ S, PrimeTheory.and_mem_iff]
  | or ψ χ ih₁ ih₂ => rw [IntModalFormula.ckForces_or, ih₁ S, ih₂ S, PrimeTheory.or_mem_iff]
  | imp ψ χ ih₁ ih₂ =>
    rw [IntModalFormula.ckForces_imp]
    refine ⟨fun h ↦ ?_, fun himp S' hle hψ ↦ ?_⟩
    · by_contra hnot
      obtain ⟨Γ', hsub, hψ, hχ⟩ :=
        (PrimeTheory.not_imp_mem_iff_exists_primeTheory S.head ψ χ).mp hnot
      obtain ⟨S', hhead⟩ := exists_segment_with_head Γ'
      have hle : (canonicalSegmentFrame Ax).le S S' := by
        rw [canonicalSegmentFrame_le, hhead]; exact hsub
      exact hχ (hhead ▸ (ih₂ S').mp (h hle ((ih₁ S').mpr (hhead.symm ▸ hψ))))
    · rw [canonicalSegmentFrame_le] at hle
      exact (ih₂ S').mpr (S'.head.mp_mem (hle himp) ((ih₁ S').mp hψ))
  | box ψ ih =>
    rw [IntModalFormula.ckForces_box]
    refine ⟨fun h ↦ ?_, fun hbox S' T hle hrel ↦ ?_⟩
    · by_contra hnot
      obtain ⟨Γψ, hsub, hψ⟩ :=
        lindenbaum_singleton (not_derives_boxPreimage_of_box_not_mem hnot)
      let S' : Segment Ax := {
        head := S.head, tail := S.tail ∪ {Γψ}
        box_mem := by
          rintro θ hθ Δ (hΔ | hEq)
          · exact S.box_mem hθ hΔ
          · rw [Set.mem_singleton_iff.mp hEq]; exact hsub hθ
        dia_mem := fun θ hθ ↦
          let ⟨Δ, hΔ, hθΔ⟩ := S.dia_mem hθ; ⟨Δ, Or.inl hΔ, hθΔ⟩
      }
      obtain ⟨T, hThead⟩ := exists_segment_with_head Γψ
      have hle : (canonicalSegmentFrame Ax).le S S' := Set.Subset.rfl
      have hrel : (canonicalSegmentFrame Ax).rel S' T := by
        rw [canonicalSegmentFrame_rel]; exact Or.inr (Set.mem_singleton_iff.mpr hThead)
      exact hψ (hThead ▸ (ih T).mp (h hle hrel))
    · rw [canonicalSegmentFrame_le] at hle; rw [canonicalSegmentFrame_rel] at hrel
      exact (ih T).mpr (S'.box_mem (hle hbox) hrel)
  | dia ψ ih =>
    rw [IntModalFormula.ckForces_dia]
    refine ⟨fun h ↦ ?_, fun hdia S' hle ↦ ?_⟩
    · by_contra hnot
      obtain ⟨S', hhead, havoid⟩ := exists_segment_avoiding S.head hnot
      have hle : (canonicalSegmentFrame Ax).le S S' := by rw [canonicalSegmentFrame_le, hhead]
      have hS' : IntModalFormula.CKForces (canonicalSegmentFrame Ax)
          (canonicalSegmentValuation Ax) S' ψ.dia :=
        persistence ((IntModalFormula.ckForces_dia _ _ _ _).mpr h) hle
      obtain ⟨T, hrel, hT⟩ := (IntModalFormula.ckForces_dia _ _ _ _).mp hS'
        ((canonicalSegmentFrame Ax).le_refl S')
      rw [canonicalSegmentFrame_rel] at hrel
      exact havoid T.head hrel ((ih T).mp hT)
    · rw [canonicalSegmentFrame_le] at hle
      obtain ⟨Δ, hΔ, hψΔ⟩ := S'.dia_mem (hle hdia)
      obtain ⟨T, hThead⟩ := exists_segment_with_head Δ
      refine ⟨T, ?_, (ih T).mpr (hThead.symm ▸ hψΔ)⟩
      rw [canonicalSegmentFrame_rel, hThead]; exact hΔ

/-- The canonical segment model $\mathfrak{M}_{\mathsf{CK} \oplus \mathsf{Ax}}$ validates
precisely the consecutions derivable in $\mathsf{CK} \oplus \mathsf{Ax}$. -/
theorem validInConseq_canonicalSegmentModel_iff {Ax Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P} :
    IntModalFormula.ValidInConseq (canonicalSegmentFrame Ax)
      (canonicalSegmentValuation Ax) Γ φ ↔ CKDerives Ax Γ φ := by
  rw [IntModalFormula.validInConseq_iff]
  refine ⟨fun hval ↦ ?_, fun hder S hΓ ↦ ?_⟩
  · by_contra hnot
    obtain ⟨Γ', hsub, hφ⟩ := lindenbaum_singleton hnot
    obtain ⟨S, hhead⟩ := exists_segment_with_head Γ'
    have hSφ : IntModalFormula.CKForces (canonicalSegmentFrame Ax) (canonicalSegmentValuation Ax)
        S φ := hval S fun ψ hψ ↦ (segment_truth_lemma S ψ).mpr (hhead.symm ▸ hsub hψ)
    exact hφ (hhead ▸ (segment_truth_lemma S φ).mp hSφ)
  · refine (segment_truth_lemma S φ).mpr (S.head.closed (hder.mono fun ψ hψ ↦ ?_))
    exact (segment_truth_lemma S ψ).mp (hΓ ψ hψ)

/-- **General Strong Completeness**: if a class `FClass` of $\mathsf{CK}$-frames contains
`canonicalSegmentFrame Ax`, then semantic entailment `Γ ⊩_{FClass} φ` implies derivability
`CKDerives Ax Γ φ`. -/
theorem general_strong_completeness {Ax Γ : Set (IntModalFormula P)} {φ : IntModalFormula P}
    {FClass : ∀ {W : Type u}, CKFrame W → Prop}
    (hCanon : FClass (canonicalSegmentFrame Ax))
    (hEnt : IntModalFormula.CKEntails.{u, u} FClass Γ φ) :
    CKDerives Ax Γ φ := by
  exact validInConseq_canonicalSegmentModel_iff.mp
    (hEnt (canonicalSegmentFrame Ax) hCanon (canonicalSegmentValuation Ax))

/-- **General Soundness and Strong Completeness**: if `FClass` contains
`canonicalSegmentFrame Ax` and every frame in `FClass` validates `Ax`, then `CKDerives Ax Γ φ`
coincides with semantic consequence `Γ ⊩_{FClass} φ`. -/
theorem general_sound_and_strongly_complete {Ax Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P} {FClass : ∀ {W : Type u}, CKFrame W → Prop}
    (hCanon : FClass (canonicalSegmentFrame Ax))
    (hValid : ∀ {W : Type u} (F : CKFrame W),
      FClass F → IntModalFormula.ValidOnFrameAxioms F Ax) :
    CKDerives Ax Γ φ ↔ IntModalFormula.CKEntails.{u, u} FClass Γ φ := by
  exact ⟨ckAx_soundness hValid, general_strong_completeness hCanon⟩

/-- Universe-lifted general strong completeness for frame classes in `Type (max u w)`. -/
theorem general_strong_completeness_ulift {Ax Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P} {FClass : ∀ {W : Type (max u w)}, CKFrame W → Prop}
    (hCanon : FClass (CKFrame.ulift.{w} (canonicalSegmentFrame Ax)))
    (hEnt : IntModalFormula.CKEntails.{u, max u w} FClass Γ φ) :
    CKDerives Ax Γ φ := by
  refine validInConseq_canonicalSegmentModel_iff.mp ?_
  rw [IntModalFormula.validInConseq_iff]
  intro S hΓ
  have hU := hEnt (CKFrame.ulift.{w} (canonicalSegmentFrame Ax)) hCanon
    (canonicalSegmentValuation Ax).ulift (ULift.up S)
  refine (IntModalFormula.ckForces_ulift (canonicalSegmentFrame Ax) (canonicalSegmentValuation Ax)
    (ULift.up S) φ).mp (hU fun ψ hψ ↦ ?_)
  exact (IntModalFormula.ckForces_ulift (canonicalSegmentFrame Ax) (canonicalSegmentValuation Ax)
    (ULift.up S) ψ).mpr (hΓ ψ hψ)

/-- **Strong Completeness for `CK`**: semantic entailment across all $\mathsf{CK}$-frames in
`Type u` implies derivability in $\mathsf{CK}$. -/
theorem ck_strong_completeness {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P}
    (hEnt : IntModalFormula.CKEntails.{u, u} (fun {_ : Type u} _ ↦ True) Γ φ) :
    CKDerives ∅ Γ φ := by exact general_strong_completeness trivial hEnt

/-- Universe-polymorphic strong completeness for $\mathsf{CK}$ across all $\mathsf{CK}$-frames
in `Type (max u w)`. -/
theorem ck_strong_completeness_ulift {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P}
    (hEnt : IntModalFormula.CKEntails.{u, max u w} (fun {_ : Type (max u w)} _ ↦ True) Γ φ) :
    CKDerives ∅ Γ φ := by exact general_strong_completeness_ulift trivial hEnt

/-- **Soundness and Strong Completeness for `CK`** in `Type u`. -/
theorem ck_sound_and_strongly_complete {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    CKDerives ∅ Γ φ ↔ IntModalFormula.CKEntails.{u, u} (fun {_ : Type u} _ ↦ True) Γ φ := by
  exact ⟨ck_soundness, ck_strong_completeness⟩

/-- **Soundness and Strong Completeness for `CK`** in `Type (max u w)`. -/
theorem ck_sound_and_strongly_complete_ulift {Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P} :
    CKDerives ∅ Γ φ ↔
      IntModalFormula.CKEntails.{u, max u w} (fun {_ : Type (max u w)} _ ↦ True) Γ φ := by
  exact ⟨ck_soundness, ck_strong_completeness_ulift⟩

/-- **Strong Completeness for `CK_□`**: if a diamond-free consecution `Γ ⊢ φ` holds at every
world of every $\mathsf{CK}$-frame in `Type u`, then `CKBoxDerives Γ φ`. -/
theorem ckBox_strong_completeness {Γ : Set (IntBoxFormula P)} {φ : IntBoxFormula P}
    (hEnt : ∀ {W : Type u} (F : CKFrame W) (V : CKValuation P F) (x : W),
      (∀ ψ ∈ Γ, IntBoxFormula.CKForces F V x ψ) → IntBoxFormula.CKForces F V x φ) :
    CKBoxDerives Γ φ := by
  refine CKDerives.ckDerives_empty_toIntModalFormula_iff.mp (ck_strong_completeness ?_)
  rw [IntModalFormula.ckEntails_iff]
  intro W F _ V x hΓ
  refine (IntBoxFormula.ckForces_toIntModalFormula_iff F V x φ).mpr (hEnt F V x fun ψ hψ ↦ ?_)
  exact (IntBoxFormula.ckForces_toIntModalFormula_iff F V x ψ).mp
    (hΓ ψ.toIntModalFormula (Set.mem_image_of_mem _ hψ))

/-- **Soundness and Strong Completeness for `CK_□`** over all $\mathsf{CK}$-frames in
`Type u`. -/
theorem ckBox_sound_and_strongly_complete {Γ : Set (IntBoxFormula P)} {φ : IntBoxFormula P} :
    CKBoxDerives Γ φ ↔
      ∀ {W : Type u} (F : CKFrame W) (V : CKValuation P F) (x : W),
        (∀ ψ ∈ Γ, IntBoxFormula.CKForces F V x ψ) → IntBoxFormula.CKForces F V x φ := by
  exact ⟨fun h {_} F V x hx ↦ CKBoxDerives.sound h F V x hx, ckBox_strong_completeness⟩

end CanonicalSegmentModel

end Papers.arxiv_2408_00262
