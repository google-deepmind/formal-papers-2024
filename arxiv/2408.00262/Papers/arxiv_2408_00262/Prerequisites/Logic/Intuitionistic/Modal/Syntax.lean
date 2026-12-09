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

public import PaperLib.Logic.Intuitionistic.Lindenbaum
public import PaperLib.Logic.Intuitionistic.Modal.Basic
public import Mathlib.Logic.Encodable.Basic

import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Order.Zorn

/-!
# Intuitionistic Modal Calculi, Diamond Erasure, and Prime Theories

Diamond-free fragment predicate (`IntModalFormula.IsDiamondFree`), box-only syntax
(`IntBoxFormula`), substitution closure, diamond-to-falsum erasure (`IntModalFormula.eraseDiaBot`),
generalized Hilbert calculi for $\mathsf{CK}$ (`CKDerives`) and $\mathsf{CK}_{\Box}$
(`CKBoxDerives`), admissible rules, syntactic conservativity over $\mathsf{CK}_{\Box}$, canonical
modal axioms, and the Pair Lindenbaum Extension Lemma for prime theories (`PrimeTheory`), built on
the shared formula carrier `IntModalFormula` from `PaperLib.Logic.Intuitionistic.Modal.Basic`.

## Main definitions

- `PaperLib.IntuitionisticModal.IntModalFormula.IsDiamondFree`,
  `PaperLib.IntuitionisticModal.IntModalFormula.substClosure`,
  `PaperLib.IntuitionisticModal.IntModalFormula.IsSubstClosed`,
  `PaperLib.IntuitionisticModal.IntModalFormula.boxImage`,
  `PaperLib.IntuitionisticModal.IntModalFormula.boxPreimage`,
  `PaperLib.IntuitionisticModal.IntModalFormula.diaImage`,
  `PaperLib.IntuitionisticModal.IntModalFormula.diaPreimage`,
  `PaperLib.IntuitionisticModal.IntModalFormula.ofIntFormula`,
  `PaperLib.IntuitionisticModal.IntModalFormula.instEncodable`,
  `PaperLib.IntuitionisticModal.IntModalFormula.instCountable`.
- `PaperLib.IntuitionisticModal.IntBoxFormula`,
  `PaperLib.IntuitionisticModal.IntBoxFormula.toIntModalFormula`,
  `PaperLib.IntuitionisticModal.IntModalFormula.eraseDiaBot`.
- `PaperLib.IntuitionisticModal.CKBoxDerives`,
  `PaperLib.IntuitionisticModal.CKDerives`,
  `PaperLib.IntuitionisticModal.CKPairDerives`,
  `PaperLib.IntuitionisticModal.IntModalFormula.axNdFormula`,
  `PaperLib.IntuitionisticModal.IntModalFormula.axCdFormula`,
  `PaperLib.IntuitionisticModal.IntModalFormula.axIdbFormula`,
  `PaperLib.IntuitionisticModal.IntModalFormula.axNdbFormula`,
  `PaperLib.IntuitionisticModal.IntModalFormula.axWCDFormula`,
  `PaperLib.IntuitionisticModal.IntModalFormula.ckAxiomSet`,
  `PaperLib.IntuitionisticModal.PrimeTheory`,
  `PaperLib.IntuitionisticModal.PrimeTheory.topTheory`.

## Main results

- `PaperLib.IntuitionisticModal.IntModalFormula.isDiamondFree_map`,
  `PaperLib.IntuitionisticModal.IntModalFormula.eraseDiaBot_toIntModalFormula`,
  `PaperLib.IntuitionisticModal.IntBoxFormula.mem_range_toIntModalFormula_iff`.
- `PaperLib.IntuitionisticModal.CKBoxDerives.of_forall_derives`,
  `PaperLib.IntuitionisticModal.CKBoxDerives.mono`,
  `PaperLib.IntuitionisticModal.CKBoxDerives.subst`,
  `PaperLib.IntuitionisticModal.CKBoxDerives.iff_exists_finset_subset`,
  `PaperLib.IntuitionisticModal.CKBoxDerives.insert_iff`,
  `PaperLib.IntuitionisticModal.CKBoxDerives.not_derives_empty_bot`.
- `PaperLib.IntuitionisticModal.CKDerives.of_forall_derives`,
  `PaperLib.IntuitionisticModal.CKDerives.mono`,
  `PaperLib.IntuitionisticModal.CKDerives.subst`,
  `PaperLib.IntuitionisticModal.CKDerives.iff_exists_finset_subset`,
  `PaperLib.IntuitionisticModal.CKDerives.insert_iff`,
  `PaperLib.IntuitionisticModal.CKDerives.box_image`,
  `PaperLib.IntuitionisticModal.CKDerives.eraseDiaBot_ckDerives_empty`,
  `PaperLib.IntuitionisticModal.CKDerives.ckDerives_empty_toIntModalFormula_iff`,
  `PaperLib.IntuitionisticModal.CKDerives.not_derives_empty_bot`.
- `PaperLib.IntuitionisticModal.CKDerives.exists_primeTheory_superset_not_pairDerives`,
  `PaperLib.IntuitionisticModal.CKDerives.exists_primeTheory_superset_not_derives`.

## References

- H. Ono, *On Some Intuitionistic Modal Logics*, Publ. RIMS **13** (1977), 687–722,
  `doi:10.2977/prims/1195189604`.
- J. M. Font, *Modality and possibility in some intuitionistic modal logics*, Notre Dame J. Formal
  Logic **27** (1986), 533–546, `doi:10.1305/ndjfl/1093636766`.
- D. Wijesekera, *Constructive modal logics I*, Ann. Pure Appl. Logic **50** (1990), 271–301,
  `doi:10.1016/0168-0072(90)90059-b`.
- F. Wolter and M. Zakharyaschev, *Intuitionistic Modal Logic*, in *Logic at Work*, Springer, 1999,
  pp. 227–238, `doi:10.1007/978-94-017-2109-7_17`.
- R. Arisaka, A. Das, and L. Straßburger, *On Nested Sequents for Constructive Modal Logics*,
  Log. Methods Comput. Sci. **11** (2015), no. 3, `doi:10.2168/lmcs-11(3:7)2015`.
-/

public section

universe u v w

namespace PaperLib.IntuitionisticModal

/-! ### Diamond-Free Predicate, Closures, Embeddings, and Encodability -/

namespace IntModalFormula
section Basic
variable {P : Type u} {Q : Type v} {R : Type w}

/-- Predicate selecting diamond-free (`◇`-free) modal formulas. -/
@[expose] def IsDiamondFree : IntModalFormula P → Prop
  | var _ | bot => True
  | and φ ψ | or φ ψ | imp φ ψ => φ.IsDiamondFree ∧ ψ.IsDiamondFree
  | box φ => φ.IsDiamondFree | dia _ => False
/-- Definitional unfolding of `IntModalFormula.IsDiamondFree`. -/
lemma isDiamondFree_def (φ : IntModalFormula P) : φ.IsDiamondFree = match φ with
    | var _ | bot => True | and a b | or a b | imp a b => a.IsDiamondFree ∧ b.IsDiamondFree
    | box a => a.IsDiamondFree | dia _ => False := by cases φ <;> rfl
/-- Atomic variables are diamond-free. -/
@[simp, grind =] lemma isDiamondFree_var (p : P) : (var p).IsDiamondFree ↔ True := Iff.rfl
/-- Falsum `bot` is diamond-free. -/
@[simp, grind =] lemma isDiamondFree_bot : (bot : IntModalFormula P).IsDiamondFree ↔ True := Iff.rfl
/-- Conjunction `φ.and ψ` is diamond-free iff both `φ` and `ψ` are diamond-free. -/
@[simp, grind =] lemma isDiamondFree_and (φ ψ : IntModalFormula P) :
    (φ.and ψ).IsDiamondFree ↔ φ.IsDiamondFree ∧ ψ.IsDiamondFree := Iff.rfl
/-- Disjunction `φ.or ψ` is diamond-free iff both `φ` and `ψ` are diamond-free. -/
@[simp, grind =] lemma isDiamondFree_or (φ ψ : IntModalFormula P) :
    (φ.or ψ).IsDiamondFree ↔ φ.IsDiamondFree ∧ ψ.IsDiamondFree := Iff.rfl
/-- Implication `φ.imp ψ` is diamond-free iff both `φ` and `ψ` are diamond-free. -/
@[simp, grind =] lemma isDiamondFree_imp (φ ψ : IntModalFormula P) :
    (φ.imp ψ).IsDiamondFree ↔ φ.IsDiamondFree ∧ ψ.IsDiamondFree := Iff.rfl
/-- Box `φ.box` is diamond-free iff `φ` is diamond-free. -/
@[simp, grind =] lemma isDiamondFree_box (φ : IntModalFormula P) :
    φ.box.IsDiamondFree ↔ φ.IsDiamondFree := Iff.rfl
/-- Diamond `φ.dia` is never diamond-free. -/
@[simp, grind =] lemma isDiamondFree_dia (φ : IntModalFormula P) :
    φ.dia.IsDiamondFree ↔ False := Iff.rfl
/-- Syntactic verum `top` is diamond-free. -/
@[simp, grind .] lemma isDiamondFree_top :
    (top : IntModalFormula P).IsDiamondFree := ⟨trivial, trivial⟩
/-- Negation `φ.neg` is diamond-free iff `φ` is diamond-free. -/
@[simp, grind =] lemma isDiamondFree_neg (φ : IntModalFormula P) :
    φ.neg.IsDiamondFree ↔ φ.IsDiamondFree := by simp [neg_def]
/-- Bi-implication `φ.biimp ψ` is diamond-free iff both `φ` and `ψ` are diamond-free. -/
@[simp, grind =] lemma isDiamondFree_biimp (φ ψ : IntModalFormula P) :
    (φ.biimp ψ).IsDiamondFree ↔ φ.IsDiamondFree ∧ ψ.IsDiamondFree := by simp [biimp_def, and_comm]
/-- List conjunction `conjList L` is diamond-free iff every member of `L` is diamond-free. -/
@[simp, grind =] theorem isDiamondFree_conjList (L : List (IntModalFormula P)) :
    (conjList L).IsDiamondFree ↔ ∀ φ ∈ L, φ.IsDiamondFree := by
  induction L with
  | nil => simp
  | cons φ tl ih => cases tl <;> simp [*]
/-- List disjunction `disjList L` is diamond-free iff every member of `L` is diamond-free. -/
@[simp, grind =] theorem isDiamondFree_disjList (L : List (IntModalFormula P)) :
    (disjList L).IsDiamondFree ↔ ∀ φ ∈ L, φ.IsDiamondFree := by
  induction L with
  | nil => simp
  | cons φ tl ih => cases tl <;> simp [*]
/-- Decidability of `IntModalFormula.IsDiamondFree`. -/
instance instDecidablePredIsDiamondFree : DecidablePred (IsDiamondFree (P := P))
  | var _ | bot => isTrue trivial
  | and φ ψ | or φ ψ | imp φ ψ =>
    @instDecidableAnd _ _ (instDecidablePredIsDiamondFree φ) (instDecidablePredIsDiamondFree ψ)
  | box φ => instDecidablePredIsDiamondFree φ | dia _ => isFalse id
/-- Variable renaming preserves `IsDiamondFree`. -/
@[simp, grind =] theorem isDiamondFree_map (f : P → Q) (φ : IntModalFormula P) :
    (φ.map f).IsDiamondFree ↔ φ.IsDiamondFree := by induction φ <;> simp [*]
end Basic

section ClosuresAndEmbedding
variable {P : Type u} {Q : Type v}
/-- Substitution closure $\mathcal{I}(\mathrm{Ax})$ of `Ax`. -/
@[expose] def substClosure (Ax : Set (IntModalFormula P)) : Set (IntModalFormula P) :=
  {φ | ∃ α ∈ Ax, ∃ σ : P → IntModalFormula P, φ = α.bind σ}
/-- Definitional unfolding of `IntModalFormula.substClosure`. -/
lemma substClosure_def (Ax : Set (IntModalFormula P)) :
    substClosure Ax = {φ | ∃ α ∈ Ax, ∃ σ : P → IntModalFormula P, φ = α.bind σ} := rfl
/-- Membership characterization for `IntModalFormula.substClosure Ax`. -/
@[grind =] theorem mem_substClosure_iff {Ax : Set (IntModalFormula P)}
    {φ : IntModalFormula P} : φ ∈ substClosure Ax ↔ ∃ α ∈ Ax, ∃ σ, φ = α.bind σ := Iff.rfl
/-- Every axiom in `Ax` belongs to `substClosure Ax`. -/
theorem subset_substClosure (Ax : Set (IntModalFormula P)) : Ax ⊆ substClosure Ax :=
  fun α hα ↦ ⟨α, hα, var, (bind_pure α).symm⟩
/-- Substitution closure contains every substitution instance `α.bind σ` of `α ∈ Ax`. -/
theorem bind_mem_substClosure {Ax : Set (IntModalFormula P)} {α : IntModalFormula P} (hα : α ∈ Ax)
    (σ : P → IntModalFormula P) : α.bind σ ∈ substClosure Ax := ⟨α, hα, σ, rfl⟩
/-- Monotonicity of `IntModalFormula.substClosure`. -/
theorem substClosure_mono {Ax₁ Ax₂ : Set (IntModalFormula P)} (h : Ax₁ ⊆ Ax₂) :
    substClosure Ax₁ ⊆ substClosure Ax₂ := fun _ ⟨α, hα, σ, hφ⟩ ↦ ⟨α, h hα, σ, hφ⟩
/-- Substitution closure of `∅` is `∅`. -/
@[simp, grind =] theorem substClosure_empty :
    substClosure (∅ : Set (IntModalFormula P)) = ∅ := by
  ext φ; simp [mem_substClosure_iff]
/-- Substitution closure distributes over binary unions. -/
theorem substClosure_union (Ax₁ Ax₂ : Set (IntModalFormula P)) :
    substClosure (Ax₁ ∪ Ax₂) = substClosure Ax₁ ∪ substClosure Ax₂ := by
  ext φ; constructor
  · rintro ⟨α, hα | hα, σ, rfl⟩; exacts [Or.inl ⟨α, hα, σ, rfl⟩, Or.inr ⟨α, hα, σ, rfl⟩]
  · rintro (⟨α, hα, σ, rfl⟩ | ⟨α, hα, σ, rfl⟩)
    exacts [⟨α, Or.inl hα, σ, rfl⟩, ⟨α, Or.inr hα, σ, rfl⟩]
/-- Predicate stating that `Ax` is closed under uniform substitution. -/
@[expose] def IsSubstClosed (Ax : Set (IntModalFormula P)) : Prop :=
  ∀ α ∈ Ax, ∀ σ : P → IntModalFormula P, α.bind σ ∈ Ax
/-- Definitional unfolding of `IntModalFormula.IsSubstClosed`. -/
lemma isSubstClosed_def (Ax : Set (IntModalFormula P)) :
    IsSubstClosed Ax = (∀ α ∈ Ax, ∀ σ : P → IntModalFormula P, α.bind σ ∈ Ax) := rfl
/-- Characterization of `IntModalFormula.IsSubstClosed`. -/
@[grind =] theorem isSubstClosed_iff {Ax : Set (IntModalFormula P)} :
    IsSubstClosed Ax ↔ ∀ α ∈ Ax, ∀ σ : P → IntModalFormula P, α.bind σ ∈ Ax := Iff.rfl
/-- `substClosure Ax` is closed under uniform substitution. -/
theorem isSubstClosed_substClosure (Ax : Set (IntModalFormula P)) :
    IsSubstClosed (substClosure Ax) := by
  rintro _ ⟨α, hα, τ, rfl⟩ σ; exact ⟨α, hα, fun p ↦ (τ p).bind σ, bind_bind σ τ α⟩
/-- Any substitution-closed set `Ax` coincides with `substClosure Ax`. -/
theorem IsSubstClosed.substClosure_eq {Ax : Set (IntModalFormula P)} (h : IsSubstClosed Ax) :
    substClosure Ax = Ax :=
  Set.Subset.antisymm (fun _ ⟨α, hα, σ, hφ⟩ ↦ hφ ▸ h α hα σ) (subset_substClosure Ax)
/-- `substClosure` is idempotent. -/
@[simp, grind =] theorem substClosure_idem (Ax : Set (IntModalFormula P)) :
    substClosure (substClosure Ax) = substClosure Ax :=
  (isSubstClosed_substClosure Ax).substClosure_eq

/-- Box image `□(Γ) := {□φ | φ ∈ Γ}`. -/
@[expose] def boxImage (Γ : Set (IntModalFormula P)) : Set (IntModalFormula P) := box '' Γ
/-- Definitional unfolding of `IntModalFormula.boxImage`. -/
lemma boxImage_def (Γ : Set (IntModalFormula P)) : boxImage Γ = box '' Γ := rfl
/-- Membership characterization for `IntModalFormula.boxImage Γ`. -/
@[grind =] theorem mem_boxImage_iff {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    φ ∈ boxImage Γ ↔ ∃ ψ ∈ Γ, ψ.box = φ := Iff.rfl
/-- `ψ.box ∈ boxImage Γ` iff `ψ ∈ Γ`. -/
@[simp, grind =] theorem box_mem_boxImage_iff {Γ : Set (IntModalFormula P)}
    {ψ : IntModalFormula P} : ψ.box ∈ boxImage Γ ↔ ψ ∈ Γ :=
  (show Function.Injective (box (P := P)) from fun _ _ h ↦ box.inj h).mem_set_image
/-- Monotonicity of `IntModalFormula.boxImage`. -/
theorem boxImage_mono {Γ Δ : Set (IntModalFormula P)} (h : Γ ⊆ Δ) :
    boxImage Γ ⊆ boxImage Δ := Set.image_mono h
/-- Box preimage `□⁻¹(Γ) := {φ | □φ ∈ Γ}`. -/
@[expose] def boxPreimage (Γ : Set (IntModalFormula P)) : Set (IntModalFormula P) := box ⁻¹' Γ
/-- Definitional unfolding of `IntModalFormula.boxPreimage`. -/
lemma boxPreimage_def (Γ : Set (IntModalFormula P)) : boxPreimage Γ = box ⁻¹' Γ := rfl
/-- Membership characterization for `IntModalFormula.boxPreimage Γ`. -/
@[simp, grind =] theorem mem_boxPreimage_iff {Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P} : φ ∈ boxPreimage Γ ↔ φ.box ∈ Γ := Iff.rfl
/-- Monotonicity of `IntModalFormula.boxPreimage`. -/
theorem boxPreimage_mono {Γ Δ : Set (IntModalFormula P)} (h : Γ ⊆ Δ) :
    boxPreimage Γ ⊆ boxPreimage Δ := Set.preimage_mono h
/-- `boxImage (boxPreimage Γ) ⊆ Γ`. -/
theorem boxImage_boxPreimage_subset (Γ : Set (IntModalFormula P)) :
    boxImage (boxPreimage Γ) ⊆ Γ := Set.image_preimage_subset box Γ
/-- `Γ ⊆ boxPreimage (boxImage Γ)`. -/
theorem subset_boxPreimage_boxImage (Γ : Set (IntModalFormula P)) :
    Γ ⊆ boxPreimage (boxImage Γ) := Set.subset_preimage_image box Γ
/-- Diamond image `◇(Γ) := {◇φ | φ ∈ Γ}`. -/
@[expose] def diaImage (Γ : Set (IntModalFormula P)) : Set (IntModalFormula P) := dia '' Γ
/-- Definitional unfolding of `IntModalFormula.diaImage`. -/
lemma diaImage_def (Γ : Set (IntModalFormula P)) : diaImage Γ = dia '' Γ := rfl
/-- Membership characterization for `IntModalFormula.diaImage Γ`. -/
@[grind =] theorem mem_diaImage_iff {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P} :
    φ ∈ diaImage Γ ↔ ∃ ψ ∈ Γ, ψ.dia = φ := Iff.rfl
/-- `ψ.dia ∈ diaImage Γ` iff `ψ ∈ Γ`. -/
@[simp, grind =] theorem dia_mem_diaImage_iff {Γ : Set (IntModalFormula P)}
    {ψ : IntModalFormula P} : ψ.dia ∈ diaImage Γ ↔ ψ ∈ Γ :=
  (show Function.Injective (dia (P := P)) from fun _ _ h ↦ dia.inj h).mem_set_image
/-- Monotonicity of `IntModalFormula.diaImage`. -/
theorem diaImage_mono {Γ Δ : Set (IntModalFormula P)} (h : Γ ⊆ Δ) :
    diaImage Γ ⊆ diaImage Δ := Set.image_mono h
/-- Diamond preimage `◇⁻¹(Γ) := {φ | ◇φ ∈ Γ}`. -/
@[expose] def diaPreimage (Γ : Set (IntModalFormula P)) : Set (IntModalFormula P) := dia ⁻¹' Γ
/-- Definitional unfolding of `IntModalFormula.diaPreimage`. -/
lemma diaPreimage_def (Γ : Set (IntModalFormula P)) : diaPreimage Γ = dia ⁻¹' Γ := rfl
/-- Membership characterization for `IntModalFormula.diaPreimage Γ`. -/
@[simp, grind =] theorem mem_diaPreimage_iff {Γ : Set (IntModalFormula P)}
    {φ : IntModalFormula P} : φ ∈ diaPreimage Γ ↔ φ.dia ∈ Γ := Iff.rfl
/-- Monotonicity of `IntModalFormula.diaPreimage`. -/
theorem diaPreimage_mono {Γ Δ : Set (IntModalFormula P)} (h : Γ ⊆ Δ) :
    diaPreimage Γ ⊆ diaPreimage Δ := Set.preimage_mono h
/-- `diaImage (diaPreimage Γ) ⊆ Γ`. -/
theorem diaImage_diaPreimage_subset (Γ : Set (IntModalFormula P)) :
    diaImage (diaPreimage Γ) ⊆ Γ := Set.image_preimage_subset dia Γ
/-- `Γ ⊆ diaPreimage (diaImage Γ)`. -/
theorem subset_diaPreimage_diaImage (Γ : Set (IntModalFormula P)) :
    Γ ⊆ diaPreimage (diaImage Γ) := Set.subset_preimage_image dia Γ

/-- Canonical embedding of `IntFormula P` into `IntModalFormula P`. -/
@[expose] def ofIntFormula : IntFormula P → IntModalFormula P
  | .var p => var p | .bot => bot | .and φ ψ => and (ofIntFormula φ) (ofIntFormula ψ)
  | .or φ ψ => or (ofIntFormula φ) (ofIntFormula ψ)
  | .imp φ ψ => imp (ofIntFormula φ) (ofIntFormula ψ)
/-- Definitional unfolding of `IntModalFormula.ofIntFormula`. -/
lemma ofIntFormula_def (φ : IntFormula P) : ofIntFormula φ = match φ with
    | .var p => var p | .bot => bot | .and a b => and (ofIntFormula a) (ofIntFormula b)
    | .or a b => or (ofIntFormula a) (ofIntFormula b)
    | .imp a b => imp (ofIntFormula a) (ofIntFormula b) := by cases φ <;> rfl
/-- Embedding of `IntFormula.var p`. -/
@[simp, grind =] lemma ofIntFormula_var (p : P) :
    ofIntFormula (.var p : IntFormula P) = var p := rfl
/-- Embedding of `IntFormula.bot`. -/
@[simp, grind =] lemma ofIntFormula_bot : ofIntFormula (.bot : IntFormula P) = bot := rfl
/-- Embedding commutes with conjunction. -/
@[simp, grind =] lemma ofIntFormula_and (φ ψ : IntFormula P) :
    ofIntFormula (φ.and ψ) = (ofIntFormula φ).and (ofIntFormula ψ) := rfl
/-- Embedding commutes with disjunction. -/
@[simp, grind =] lemma ofIntFormula_or (φ ψ : IntFormula P) :
    ofIntFormula (φ.or ψ) = (ofIntFormula φ).or (ofIntFormula ψ) := rfl
/-- Embedding commutes with implication. -/
@[simp, grind =] lemma ofIntFormula_imp (φ ψ : IntFormula P) :
    ofIntFormula (φ.imp ψ) = (ofIntFormula φ).imp (ofIntFormula ψ) := rfl
/-- Embedding preserves `top`. -/
@[simp, grind =] lemma ofIntFormula_top : ofIntFormula (.top : IntFormula P) = top := rfl
/-- Embedding commutes with `neg`. -/
@[simp, grind =] lemma ofIntFormula_neg (φ : IntFormula P) :
    ofIntFormula φ.neg = (ofIntFormula φ).neg := rfl
/-- Embedding commutes with `biimp`. -/
@[simp, grind =] lemma ofIntFormula_biimp (φ ψ : IntFormula P) :
    ofIntFormula (φ.biimp ψ) = (ofIntFormula φ).biimp (ofIntFormula ψ) := rfl
/-- Naturality of `IntModalFormula.ofIntFormula` under variable renaming. -/
@[simp, grind =] theorem ofIntFormula_map (f : P → Q) (φ : IntFormula P) :
    ofIntFormula (φ.map f) = (ofIntFormula φ).map f := by induction φ <;> simp [*]
/-- Naturality of `IntModalFormula.ofIntFormula` under simultaneous substitution. -/
@[simp, grind =] theorem ofIntFormula_bind (σ : P → IntFormula Q) (φ : IntFormula P) :
    ofIntFormula (φ.bind σ) =
      (ofIntFormula φ).bind (fun p ↦ ofIntFormula (σ p)) := by induction φ <;> simp [*]
/-- Every embedded intuitionistic propositional formula is diamond-free. -/
@[simp, grind .] theorem isDiamondFree_ofIntFormula (φ : IntFormula P) :
    (ofIntFormula φ).IsDiamondFree := by induction φ <;> simp [*]
/-- The propositional embedding `IntModalFormula.ofIntFormula` is injective. -/
theorem ofIntFormula_injective : Function.Injective (ofIntFormula (P := P)) := by
  intro φ ψ h; induction φ generalizing ψ with
  | var _ => cases ψ <;> simp only [ofIntFormula, var.injEq, reduceCtorEq] at h; rw [h]
  | bot => cases ψ <;> simp only [ofIntFormula, reduceCtorEq] at h; rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    cases ψ <;> simp only [ofIntFormula, and.injEq, or.injEq, imp.injEq, reduceCtorEq] at h
    rw [ih₁ h.1, ih₂ h.2]
/-- Injectivity iff for `IntModalFormula.ofIntFormula`. -/
@[simp, grind =] theorem ofIntFormula_inj {φ ψ : IntFormula P} :
    ofIntFormula φ = ofIntFormula ψ ↔ φ = ψ := ofIntFormula_injective.eq_iff
end ClosuresAndEmbedding

section Encoding
variable {P : Type u}
/-- Explicit Gödel encoding `encode : IntModalFormula P → ℕ` when `[Encodable P]`. -/
@[expose] def encode [Encodable P] : IntModalFormula P → ℕ
  | bot => 0 | var p => Nat.pair 0 (Encodable.encode p) + 1
  | box φ => Nat.pair 1 (encode φ) + 1 | dia φ => Nat.pair 2 (encode φ) + 1
  | and φ ψ => Nat.pair 3 (Nat.pair (encode φ) (encode ψ)) + 1
  | or φ ψ => Nat.pair 4 (Nat.pair (encode φ) (encode ψ)) + 1
  | imp φ ψ => Nat.pair 5 (Nat.pair (encode φ) (encode ψ)) + 1
/-- Partial inverse decoding `decode : ℕ → Option (IntModalFormula P)` when `[Encodable P]`. -/
@[expose] def decode [Encodable P] : ℕ → Option (IntModalFormula P)
  | 0 => some bot
  | n + 1 => match n.unpair.1 with
    | 0 => (Encodable.decode n.unpair.2).map var
    | 1 => (decode n.unpair.2).map box | 2 => (decode n.unpair.2).map dia
    | 3 => (decode n.unpair.2.unpair.1).bind ((decode n.unpair.2.unpair.2).map ∘ and)
    | 4 => (decode n.unpair.2.unpair.1).bind ((decode n.unpair.2.unpair.2).map ∘ or)
    | 5 => (decode n.unpair.2.unpair.1).bind ((decode n.unpair.2.unpair.2).map ∘ imp)
    | _ => none
termination_by c => c
decreasing_by
  all_goals first
    | exact Nat.lt_succ_of_le (Nat.unpair_right_le _)
    | exact lt_of_le_of_lt (Nat.unpair_left_le _) (Nat.lt_succ_of_le (Nat.unpair_right_le _))
    | exact lt_of_le_of_lt (Nat.unpair_right_le _) (Nat.lt_succ_of_le (Nat.unpair_right_le _))
/-- Left-inverse property `decode (encode φ) = some φ`. -/
@[simp, grind =] theorem decode_encode [Encodable P] (φ : IntModalFormula P) :
    decode (encode φ) = some φ := by induction φ <;> simp [encode, decode, *]
/-- Canonical `Encodable` instance on `IntModalFormula P` induced by `[Encodable P]`. -/
instance instEncodable [Encodable P] : Encodable (IntModalFormula P) where
  encode := encode; decode := decode; encodek := decode_encode
/-- Countability of `IntModalFormula P` whenever `P` is countable. -/
instance instCountable [Countable P] : Countable (IntModalFormula P) :=
  @Encodable.countable _ (@instEncodable P (Encodable.ofCountable P))
end Encoding
end IntModalFormula

/-! ### Diamond-Free Box-Only Syntax and Diamond-to-Falsum Erasure -/

/-- Diamond-free intuitionistic modal formulas over `P : Type u`. -/
inductive IntBoxFormula (P : Type u) : Type u where
  /-- Atomic propositional variable `p : P`. -/ | var (p : P) : IntBoxFormula P
  /-- Syntactic falsum constant `⊥`. -/ | bot : IntBoxFormula P
  /-- Binary conjunction `φ ∧ ψ`. -/ | and (φ ψ : IntBoxFormula P) : IntBoxFormula P
  /-- Binary disjunction `φ ∨ ψ`. -/ | or (φ ψ : IntBoxFormula P) : IntBoxFormula P
  /-- Binary intuitionistic implication `φ → ψ`. -/ | imp (φ ψ : IntBoxFormula P) : IntBoxFormula P
  /-- Necessity modality `□ φ`. -/ | box (φ : IntBoxFormula P) : IntBoxFormula P
  deriving DecidableEq

namespace IntBoxFormula
section Syntax
variable {P : Type u} {Q : Type v} {R : Type w}
/-- Default formula `IntBoxFormula.bot`. -/
instance instInhabited : Inhabited (IntBoxFormula P) := ⟨bot⟩
/-- Derived syntactic verum `⊤ := ⊥ → ⊥`. -/
@[expose] def top : IntBoxFormula P := imp bot bot
/-- Definitional unfolding of `IntBoxFormula.top`. -/
@[grind =] lemma top_def : (top : IntBoxFormula P) = imp bot bot := rfl
/-- Falsum `bot` and verum `top` are distinct. -/
theorem bot_ne_top : (bot : IntBoxFormula P) ≠ top := nofun
/-- Every `IntBoxFormula P` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial (IntBoxFormula P) := ⟨⟨bot, top, bot_ne_top⟩⟩
/-- Derived intuitionistic negation `¬ φ := φ → ⊥`. -/
@[expose] def neg (φ : IntBoxFormula P) : IntBoxFormula P := imp φ bot
/-- Definitional unfolding of `IntBoxFormula.neg`. -/
@[grind =] lemma neg_def (φ : IntBoxFormula P) : φ.neg = imp φ bot := rfl
/-- Syntactic negation `IntBoxFormula.neg` is injective. -/
@[simp, grind =] lemma neg_inj {φ ψ : IntBoxFormula P} : φ.neg = ψ.neg ↔ φ = ψ :=
  ⟨fun h ↦ (imp.inj h).1, congrArg neg⟩
/-- Derived intuitionistic bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
@[expose] def biimp (φ ψ : IntBoxFormula P) : IntBoxFormula P := and (imp φ ψ) (imp ψ φ)
/-- Definitional unfolding of `IntBoxFormula.biimp`. -/
@[grind =] lemma biimp_def (φ ψ : IntBoxFormula P) :
    φ.biimp ψ = and (imp φ ψ) (imp ψ φ) := rfl
/-- Finite list conjunction `⋀ L`, defaulting to `top` on `[]` and `φ` on `[φ]`. -/
@[expose] def conjList : List (IntBoxFormula P) → IntBoxFormula P
  | [] => top | [φ] => φ | φ :: ψ :: L => and φ (conjList (ψ :: L))
/-- Definitional unfolding of `IntBoxFormula.conjList`. -/
lemma conjList_def (L : List (IntBoxFormula P)) : conjList L =
    match L with | [] => top | [φ] => φ | φ :: ψ :: tl => and φ (conjList (ψ :: tl)) := by
  cases L with | nil => rfl | cons _ tl => cases tl <;> rfl
/-- Empty conjunction equals `IntBoxFormula.top`. -/
@[simp, grind =] lemma conjList_nil : (conjList ([] : List (IntBoxFormula P))) = top := rfl
/-- Singleton conjunction equals its sole element. -/
@[simp, grind =] lemma conjList_singleton (φ : IntBoxFormula P) : conjList [φ] = φ := rfl
/-- Cons clause for `IntBoxFormula.conjList` on lists of length at least two. -/
@[simp, grind =] lemma conjList_cons_cons (φ ψ : IntBoxFormula P) (L : List (IntBoxFormula P)) :
    conjList (φ :: ψ :: L) = and φ (conjList (ψ :: L)) := rfl
/-- Cons clause for `IntBoxFormula.conjList` on a nonempty tail. -/
@[simp, grind =] lemma conjList_cons_of_ne_nil (φ : IntBoxFormula P)
    {L : List (IntBoxFormula P)} (hL : L ≠ []) : conjList (φ :: L) = and φ (conjList L) := by
  cases L with | nil => exact (hL rfl).elim | cons _ _ => rfl
/-- Finite list disjunction `⋁ L`, defaulting to `bot` on `[]` and `φ` on `[φ]`. -/
@[expose] def disjList : List (IntBoxFormula P) → IntBoxFormula P
  | [] => bot | [φ] => φ | φ :: ψ :: L => or φ (disjList (ψ :: L))
/-- Definitional unfolding of `IntBoxFormula.disjList`. -/
lemma disjList_def (L : List (IntBoxFormula P)) : disjList L =
    match L with | [] => bot | [φ] => φ | φ :: ψ :: tl => or φ (disjList (ψ :: tl)) := by
  cases L with | nil => rfl | cons _ tl => cases tl <;> rfl
/-- Empty disjunction equals `IntBoxFormula.bot`. -/
@[simp, grind =] lemma disjList_nil : (disjList ([] : List (IntBoxFormula P))) = bot := rfl
/-- Singleton disjunction equals its sole element. -/
@[simp, grind =] lemma disjList_singleton (φ : IntBoxFormula P) : disjList [φ] = φ := rfl
/-- Cons clause for `IntBoxFormula.disjList` on lists of length at least two. -/
@[simp, grind =] lemma disjList_cons_cons (φ ψ : IntBoxFormula P) (L : List (IntBoxFormula P)) :
    disjList (φ :: ψ :: L) = or φ (disjList (ψ :: L)) := rfl
/-- Cons clause for `IntBoxFormula.disjList` on a nonempty tail. -/
@[simp, grind =] lemma disjList_cons_of_ne_nil (φ : IntBoxFormula P)
    {L : List (IntBoxFormula P)} (hL : L ≠ []) : disjList (φ :: L) = or φ (disjList L) := by
  cases L with | nil => exact (hL rfl).elim | cons _ _ => rfl

/-- Functorial variable renaming `f_* : IntBoxFormula P → IntBoxFormula Q`. -/
@[expose] def map (f : P → Q) : IntBoxFormula P → IntBoxFormula Q
  | var p => var (f p) | bot => bot
  | and φ ψ => and (φ.map f) (ψ.map f) | or φ ψ => or (φ.map f) (ψ.map f)
  | imp φ ψ => imp (φ.map f) (ψ.map f) | box φ => box (φ.map f)
/-- Definitional unfolding of `IntBoxFormula.map`. -/
lemma map_def (f : P → Q) (φ : IntBoxFormula P) : φ.map f = match φ with
    | var p => var (f p) | bot => bot | and a b => and (a.map f) (b.map f)
    | or a b => or (a.map f) (b.map f) | imp a b => imp (a.map f) (b.map f)
    | box a => box (a.map f) := by cases φ <;> rfl
/-- Variable renaming maps `var p` to `var (f p)`. -/
@[simp, grind =] lemma map_var (f : P → Q) (p : P) : (var p).map f = var (f p) := rfl
/-- Variable renaming fixes falsum `bot`. -/
@[simp, grind =] lemma map_bot (f : P → Q) : (bot : IntBoxFormula P).map f = bot := rfl
/-- Variable renaming commutes with conjunction. -/
@[simp, grind =] lemma map_and (f : P → Q) (φ ψ : IntBoxFormula P) :
    (φ.and ψ).map f = (φ.map f).and (ψ.map f) := rfl
/-- Variable renaming commutes with disjunction. -/
@[simp, grind =] lemma map_or (f : P → Q) (φ ψ : IntBoxFormula P) :
    (φ.or ψ).map f = (φ.map f).or (ψ.map f) := rfl
/-- Variable renaming commutes with implication. -/
@[simp, grind =] lemma map_imp (f : P → Q) (φ ψ : IntBoxFormula P) :
    (φ.imp ψ).map f = (φ.map f).imp (ψ.map f) := rfl
/-- Variable renaming commutes with `box`. -/
@[simp, grind =] lemma map_box (f : P → Q) (φ : IntBoxFormula P) :
    φ.box.map f = (φ.map f).box := rfl
/-- Renaming along `id` fixes every box-only formula. -/
@[simp, grind =] theorem map_id (φ : IntBoxFormula P) : φ.map id = φ := by induction φ <;> simp [*]
/-- Variable renaming commutes with function composition. -/
@[simp, grind =] theorem map_comp (g : Q → R) (f : P → Q) (φ : IntBoxFormula P) :
    φ.map (g ∘ f) = (φ.map f).map g := by induction φ <;> simp [*]

/-- Simultaneous substitution `φ.bind σ` on `IntBoxFormula`. -/
@[expose] def bind (σ : P → IntBoxFormula Q) : IntBoxFormula P → IntBoxFormula Q
  | var p => σ p | bot => bot
  | and φ ψ => and (φ.bind σ) (ψ.bind σ) | or φ ψ => or (φ.bind σ) (ψ.bind σ)
  | imp φ ψ => imp (φ.bind σ) (ψ.bind σ) | box φ => box (φ.bind σ)
/-- Definitional unfolding of `IntBoxFormula.bind`. -/
lemma bind_def (σ : P → IntBoxFormula Q) (φ : IntBoxFormula P) : φ.bind σ = match φ with
    | var p => σ p | bot => bot | and a b => and (a.bind σ) (b.bind σ)
    | or a b => or (a.bind σ) (b.bind σ) | imp a b => imp (a.bind σ) (b.bind σ)
    | box a => box (a.bind σ) := by cases φ <;> rfl
/-- Simultaneous substitution sends `var p` to `σ p`. -/
@[simp, grind =] lemma bind_var (σ : P → IntBoxFormula Q) (p : P) : (var p).bind σ = σ p := rfl
/-- Simultaneous substitution fixes falsum `bot`. -/
@[simp, grind =] lemma bind_bot (σ : P → IntBoxFormula Q) :
    (bot : IntBoxFormula P).bind σ = bot := rfl
/-- Simultaneous substitution commutes with conjunction. -/
@[simp, grind =] lemma bind_and (σ : P → IntBoxFormula Q) (φ ψ : IntBoxFormula P) :
    (φ.and ψ).bind σ = (φ.bind σ).and (ψ.bind σ) := rfl
/-- Simultaneous substitution commutes with disjunction. -/
@[simp, grind =] lemma bind_or (σ : P → IntBoxFormula Q) (φ ψ : IntBoxFormula P) :
    (φ.or ψ).bind σ = (φ.bind σ).or (ψ.bind σ) := rfl
/-- Simultaneous substitution commutes with implication. -/
@[simp, grind =] lemma bind_imp (σ : P → IntBoxFormula Q) (φ ψ : IntBoxFormula P) :
    (φ.imp ψ).bind σ = (φ.bind σ).imp (ψ.bind σ) := rfl
/-- Simultaneous substitution commutes with `box`. -/
@[simp, grind =] lemma bind_box (σ : P → IntBoxFormula Q) (φ : IntBoxFormula P) :
    φ.box.bind σ = (φ.bind σ).box := rfl
/-- Right monadic identity: substituting `var` fixes every box-only formula. -/
@[simp, grind =] theorem bind_pure (φ : IntBoxFormula P) :
    φ.bind var = φ := by induction φ <;> simp [*]
/-- Associativity of simultaneous substitution `IntBoxFormula.bind`. -/
@[simp, grind =] theorem bind_bind (τ : Q → IntBoxFormula R) (σ : P → IntBoxFormula Q)
    (φ : IntBoxFormula P) : (φ.bind σ).bind τ = φ.bind (fun p ↦ (σ p).bind τ) := by
  induction φ <;> simp [*]
/-- Variable renaming agrees with substitution along `var ∘ f`. -/
theorem map_eq_bind (f : P → Q) (φ : IntBoxFormula P) :
    φ.map f = φ.bind (var ∘ f) := by induction φ <;> simp [*]

/-- Canonical embedding `IntBoxFormula P → IntModalFormula P`. -/
@[expose] def toIntModalFormula : IntBoxFormula P → IntModalFormula P
  | var p => .var p | bot => .bot
  | and φ ψ => .and φ.toIntModalFormula ψ.toIntModalFormula
  | or φ ψ => .or φ.toIntModalFormula ψ.toIntModalFormula
  | imp φ ψ => .imp φ.toIntModalFormula ψ.toIntModalFormula
  | box φ => .box φ.toIntModalFormula
/-- Definitional unfolding of `IntBoxFormula.toIntModalFormula`. -/
lemma toIntModalFormula_def (φ : IntBoxFormula P) : φ.toIntModalFormula = match φ with
    | var p => .var p | bot => .bot | and a b => .and a.toIntModalFormula b.toIntModalFormula
    | or a b => .or a.toIntModalFormula b.toIntModalFormula
    | imp a b => .imp a.toIntModalFormula b.toIntModalFormula
    | box a => .box a.toIntModalFormula := by cases φ <;> rfl
/-- `toIntModalFormula` maps `var p` to `.var p`. -/
@[simp, grind =] lemma toIntModalFormula_var (p : P) : (var p).toIntModalFormula = .var p := rfl
/-- `toIntModalFormula` maps `bot` to `.bot`. -/
@[simp, grind =] lemma toIntModalFormula_bot :
    (bot : IntBoxFormula P).toIntModalFormula = .bot := rfl
/-- `toIntModalFormula` commutes with conjunction. -/
@[simp, grind =] lemma toIntModalFormula_and (φ ψ : IntBoxFormula P) :
    (φ.and ψ).toIntModalFormula = φ.toIntModalFormula.and ψ.toIntModalFormula := rfl
/-- `toIntModalFormula` commutes with disjunction. -/
@[simp, grind =] lemma toIntModalFormula_or (φ ψ : IntBoxFormula P) :
    (φ.or ψ).toIntModalFormula = φ.toIntModalFormula.or ψ.toIntModalFormula := rfl
/-- `toIntModalFormula` commutes with implication. -/
@[simp, grind =] lemma toIntModalFormula_imp (φ ψ : IntBoxFormula P) :
    (φ.imp ψ).toIntModalFormula = φ.toIntModalFormula.imp ψ.toIntModalFormula := rfl
/-- `toIntModalFormula` commutes with `box`. -/
@[simp, grind =] lemma toIntModalFormula_box (φ : IntBoxFormula P) :
    φ.box.toIntModalFormula = φ.toIntModalFormula.box := rfl
/-- `toIntModalFormula` preserves `top`. -/
@[simp, grind =] lemma toIntModalFormula_top :
    (top : IntBoxFormula P).toIntModalFormula = IntModalFormula.top := rfl
/-- `toIntModalFormula` commutes with `conjList`. -/
@[simp, grind =] theorem toIntModalFormula_conjList (L : List (IntBoxFormula P)) :
    (conjList L).toIntModalFormula = IntModalFormula.conjList (L.map toIntModalFormula) := by
  induction L with
  | nil => rfl
  | cons _ tl ih => cases tl with | nil => rfl | cons _ _ => simp [ih]
/-- `toIntModalFormula` commutes with `disjList`. -/
@[simp, grind =] theorem toIntModalFormula_disjList (L : List (IntBoxFormula P)) :
    (disjList L).toIntModalFormula = IntModalFormula.disjList (L.map toIntModalFormula) := by
  induction L with
  | nil => rfl
  | cons _ tl ih => cases tl with | nil => rfl | cons _ _ => simp [ih]
/-- Naturality of `IntBoxFormula.toIntModalFormula` under variable renaming. -/
@[simp, grind =] theorem toIntModalFormula_map (f : P → Q) (φ : IntBoxFormula P) :
    (φ.map f).toIntModalFormula = φ.toIntModalFormula.map f := by induction φ <;> simp [*]
/-- Naturality of `IntBoxFormula.toIntModalFormula` under simultaneous substitution. -/
@[simp, grind =] theorem toIntModalFormula_bind (σ : P → IntBoxFormula Q) (φ : IntBoxFormula P) :
    (φ.bind σ).toIntModalFormula = φ.toIntModalFormula.bind (fun p ↦ (σ p).toIntModalFormula) := by
  induction φ <;> simp [*]
/-- Every embedded `IntBoxFormula` is diamond-free. -/
@[simp, grind .] theorem isDiamondFree_toIntModalFormula (φ : IntBoxFormula P) :
    φ.toIntModalFormula.IsDiamondFree := by induction φ <;> simp [*]
end Syntax
end IntBoxFormula

namespace IntModalFormula
section DiamondErasure
variable {P : Type u} {Q : Type v}
/-- Diamond-to-falsum erasure `eraseDiaBot : IntModalFormula P → IntBoxFormula P`. -/
@[expose] def eraseDiaBot : IntModalFormula P → IntBoxFormula P
  | var p => .var p | bot => .bot
  | and φ ψ => .and φ.eraseDiaBot ψ.eraseDiaBot | or φ ψ => .or φ.eraseDiaBot ψ.eraseDiaBot
  | imp φ ψ => .imp φ.eraseDiaBot ψ.eraseDiaBot | box φ => .box φ.eraseDiaBot | dia _ => .bot
/-- Definitional unfolding of `IntModalFormula.eraseDiaBot`. -/
lemma eraseDiaBot_def (φ : IntModalFormula P) : φ.eraseDiaBot = match φ with
    | var p => .var p | bot => .bot | and a b => .and a.eraseDiaBot b.eraseDiaBot
    | or a b => .or a.eraseDiaBot b.eraseDiaBot | imp a b => .imp a.eraseDiaBot b.eraseDiaBot
    | box a => .box a.eraseDiaBot | dia _ => .bot := by cases φ <;> rfl
/-- `eraseDiaBot` maps `var p` to `IntBoxFormula.var p`. -/
@[simp, grind =] lemma eraseDiaBot_var (p : P) : (var p).eraseDiaBot = .var p := rfl
/-- `eraseDiaBot` maps `bot` to `IntBoxFormula.bot`. -/
@[simp, grind =] lemma eraseDiaBot_bot : (bot : IntModalFormula P).eraseDiaBot = .bot := rfl
/-- `eraseDiaBot` commutes with conjunction. -/
@[simp, grind =] lemma eraseDiaBot_and (φ ψ : IntModalFormula P) :
    (φ.and ψ).eraseDiaBot = φ.eraseDiaBot.and ψ.eraseDiaBot := rfl
/-- `eraseDiaBot` commutes with disjunction. -/
@[simp, grind =] lemma eraseDiaBot_or (φ ψ : IntModalFormula P) :
    (φ.or ψ).eraseDiaBot = φ.eraseDiaBot.or ψ.eraseDiaBot := rfl
/-- `eraseDiaBot` commutes with implication. -/
@[simp, grind =] lemma eraseDiaBot_imp (φ ψ : IntModalFormula P) :
    (φ.imp ψ).eraseDiaBot = φ.eraseDiaBot.imp ψ.eraseDiaBot := rfl
/-- `eraseDiaBot` commutes with `box`. -/
@[simp, grind =] lemma eraseDiaBot_box (φ : IntModalFormula P) :
    φ.box.eraseDiaBot = φ.eraseDiaBot.box := rfl
/-- `eraseDiaBot` collapses `dia φ` to `IntBoxFormula.bot`. -/
@[simp, grind =] lemma eraseDiaBot_dia (φ : IntModalFormula P) : φ.dia.eraseDiaBot = .bot := rfl
/-- `eraseDiaBot` preserves `top`. -/
@[simp, grind =] lemma eraseDiaBot_top : (top : IntModalFormula P).eraseDiaBot = .top := rfl
/-- `eraseDiaBot` commutes with `conjList`. -/
@[simp, grind =] theorem eraseDiaBot_conjList (L : List (IntModalFormula P)) :
    (conjList L).eraseDiaBot = IntBoxFormula.conjList (L.map eraseDiaBot) := by
  induction L with
  | nil => rfl
  | cons _ tl ih => cases tl with | nil => rfl | cons _ _ => simp [ih]
/-- `eraseDiaBot` commutes with `disjList`. -/
@[simp, grind =] theorem eraseDiaBot_disjList (L : List (IntModalFormula P)) :
    (disjList L).eraseDiaBot = IntBoxFormula.disjList (L.map eraseDiaBot) := by
  induction L with
  | nil => rfl
  | cons _ tl ih => cases tl with | nil => rfl | cons _ _ => simp [ih]
/-- Naturality of `IntModalFormula.eraseDiaBot` under variable renaming. -/
@[simp, grind =] theorem eraseDiaBot_map (f : P → Q) (φ : IntModalFormula P) :
    (φ.map f).eraseDiaBot = φ.eraseDiaBot.map f := by induction φ <;> simp [*]
/-- Naturality of `IntModalFormula.eraseDiaBot` under simultaneous substitution. -/
@[simp, grind =] theorem eraseDiaBot_bind (σ : P → IntModalFormula Q) (φ : IntModalFormula P) :
    (φ.bind σ).eraseDiaBot = φ.eraseDiaBot.bind (fun p ↦ (σ p).eraseDiaBot) := by
  induction φ <;> simp [*]
/-- Diamond-to-falsum erasure is a left inverse to `IntBoxFormula.toIntModalFormula`. -/
@[simp, grind =] theorem eraseDiaBot_toIntModalFormula (ψ : IntBoxFormula P) :
    ψ.toIntModalFormula.eraseDiaBot = ψ := by induction ψ <;> simp [*]
/-- On diamond-free formulas, `IntBoxFormula.toIntModalFormula` is a right inverse to
`eraseDiaBot`. -/
theorem toIntModalFormula_eraseDiaBot_of_isDiamondFree {φ : IntModalFormula P}
    (h : φ.IsDiamondFree) : φ.eraseDiaBot.toIntModalFormula = φ := by
  induction φ with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁ h.1, ih₂ h.2]
  | box _ ih => simp [ih h] | dia _ => exact h.elim
end DiamondErasure
end IntModalFormula

namespace IntBoxFormula
variable {P : Type u}
/-- `IntBoxFormula.toIntModalFormula` is injective. -/
theorem toIntModalFormula_injective : Function.Injective (toIntModalFormula (P := P)) :=
  Function.LeftInverse.injective IntModalFormula.eraseDiaBot_toIntModalFormula
/-- Injectivity iff for `IntBoxFormula.toIntModalFormula`. -/
@[simp, grind =] theorem toIntModalFormula_inj {φ ψ : IntBoxFormula P} :
    φ.toIntModalFormula = ψ.toIntModalFormula ↔ φ = ψ := toIntModalFormula_injective.eq_iff
/-- A modal formula lies in the range of `IntBoxFormula.toIntModalFormula` iff it is
diamond-free. -/
@[grind =] theorem mem_range_toIntModalFormula_iff {φ : IntModalFormula P} :
    φ ∈ Set.range (toIntModalFormula (P := P)) ↔ φ.IsDiamondFree :=
  ⟨fun ⟨ψ, hψ⟩ ↦ hψ ▸ ψ.isDiamondFree_toIntModalFormula,
    fun h ↦ ⟨φ.eraseDiaBot, IntModalFormula.toIntModalFormula_eraseDiaBot_of_isDiamondFree h⟩⟩
/-- The range of `IntBoxFormula.toIntModalFormula` is `{φ | φ.IsDiamondFree}`. -/
theorem range_toIntModalFormula :
    Set.range (toIntModalFormula (P := P)) = {φ | φ.IsDiamondFree} := by
  ext φ; exact mem_range_toIntModalFormula_iff
end IntBoxFormula

/-! ### Generalized Hilbert Calculi `CKBoxDerives`, `CKDerives`, and `CKPairDerives` -/

/-- Generalized Hilbert provability `CKBoxDerives Γ φ` in $\mathsf{CK}_{\Box}$. -/
inductive CKBoxDerives {P : Type u} : Set (IntBoxFormula P) → IntBoxFormula P → Prop where
  /-- Hypothesis rule `φ ∈ Γ`. -/ | hyp {Γ} {φ : IntBoxFormula P} (h : φ ∈ Γ) : CKBoxDerives Γ φ
  /-- Modus Ponens. -/ | mp {Γ} {φ ψ : IntBoxFormula P} :
      CKBoxDerives Γ (φ.imp ψ) → CKBoxDerives Γ φ → CKBoxDerives Γ ψ
  /-- Axiom `(I1)`. -/ | axI1 {Γ} (φ ψ : IntBoxFormula P) : CKBoxDerives Γ (φ.imp (ψ.imp φ))
  /-- Axiom `(I2)`. -/ | axI2 {Γ} (φ ψ χ : IntBoxFormula P) :
      CKBoxDerives Γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Axiom `(C1)`. -/ | axC1 {Γ} (φ ψ : IntBoxFormula P) : CKBoxDerives Γ ((φ.and ψ).imp φ)
  /-- Axiom `(C2)`. -/ | axC2 {Γ} (φ ψ : IntBoxFormula P) : CKBoxDerives Γ ((φ.and ψ).imp ψ)
  /-- Axiom `(C3)`. -/ | axC3 {Γ} (φ ψ : IntBoxFormula P) :
      CKBoxDerives Γ (φ.imp (ψ.imp (φ.and ψ)))
  /-- Axiom `(D1)`. -/ | axD1 {Γ} (φ ψ : IntBoxFormula P) : CKBoxDerives Γ (φ.imp (φ.or ψ))
  /-- Axiom `(D2)`. -/ | axD2 {Γ} (φ ψ : IntBoxFormula P) : CKBoxDerives Γ (ψ.imp (φ.or ψ))
  /-- Axiom `(D3)`. -/ | axD3 {Γ} (φ ψ χ : IntBoxFormula P) :
      CKBoxDerives Γ ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  /-- Axiom `(EFQ)`. -/ | axEFQ {Γ} (φ : IntBoxFormula P) :
      CKBoxDerives Γ (IntBoxFormula.bot.imp φ)
  /-- Axiom `(K_□)`. -/ | axKb {Γ} (φ ψ : IntBoxFormula P) :
      CKBoxDerives Γ ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  /-- Necessitation rule `∅ ⊢ φ → Γ ⊢ □φ`. -/ | nec {Γ} {φ : IntBoxFormula P}
      (h : CKBoxDerives ∅ φ) : CKBoxDerives Γ φ.box

namespace CKBoxDerives
variable {P : Type u} {Q : Type v} {Γ Δ : Set (IntBoxFormula P)} {φ ψ χ : IntBoxFormula P}
/-- Cut (compositionality) for `CKBoxDerives`. -/
theorem of_forall_derives (hΔ : CKBoxDerives Δ φ) (hΓ : ∀ θ ∈ Δ, CKBoxDerives Γ θ) :
    CKBoxDerives Γ φ := by
  induction hΔ with
  | hyp hm => exact hΓ _ hm | mp _ _ ih₁ ih₂ => exact .mp (ih₁ hΓ) (ih₂ hΓ)
  | nec h => exact .nec h
  | _ =>
    first
    | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ | exact .axC3 _ _
    | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _
/-- Weakening (monotonicity) of `CKBoxDerives` under `Γ ⊆ Δ`. -/
theorem mono (hsub : Γ ⊆ Δ) (h : CKBoxDerives Γ φ) : CKBoxDerives Δ φ :=
  h.of_forall_derives fun _ hm ↦ .hyp (hsub hm)
/-- Uniform substitution closure for `CKBoxDerives`. -/
theorem subst (σ : P → IntBoxFormula Q) (h : CKBoxDerives Γ φ) :
    CKBoxDerives (IntBoxFormula.bind σ '' Γ) (φ.bind σ) := by
  induction h with
  | hyp hm => exact .hyp (Set.mem_image_of_mem _ hm) | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec _ ih => rw [Set.image_empty] at ih; exact .nec ih
  | _ =>
    first
    | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ | exact .axC3 _ _
    | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _
/-- Reflexivity of implication in `CKBoxDerives`. -/
theorem imp_self (φ : IntBoxFormula P) : CKBoxDerives Γ (φ.imp φ) :=
  .mp (.mp (.axI2 φ (φ.imp φ) φ) (.axI1 φ (φ.imp φ))) (.axI1 φ φ)
/-- Deduction–Detachment Theorem for `CKBoxDerives`. -/
theorem insert_iff : CKBoxDerives (insert φ Γ) ψ ↔ CKBoxDerives Γ (φ.imp ψ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ))⟩
  have hgen : ∀ Θ ψ, CKBoxDerives Θ ψ → ∀ Γ, Θ = insert φ Γ → CKBoxDerives Γ (φ.imp ψ) := by
    intro Θ ψ h; induction h with
    | hyp hm =>
      intro Γ hEq; subst hEq; rcases Set.mem_insert_iff.mp hm with hEq | hΓ
      · rw [hEq]; exact imp_self φ
      · exact .mp (.axI1 _ φ) (.hyp hΓ)
    | mp _ _ ih₁ ih₂ => exact fun Γ hEq ↦ .mp (.mp (.axI2 φ _ _) (ih₁ Γ hEq)) (ih₂ Γ hEq)
    | nec h => exact fun _ _ ↦ .mp (.axI1 _ φ) (.nec h)
    | _ =>
      exact fun _ _ ↦ .mp (.axI1 _ φ) (by
        first
        | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _
        | exact .axC3 _ _ | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _
        | exact .axEFQ _ | exact .axKb _ _)
  exact hgen (insert φ Γ) ψ h Γ rfl
/-- Syntactic compactness (finitarity) of `CKBoxDerives`. -/
theorem iff_exists_finset_subset : CKBoxDerives Γ φ ↔
    ∃ Γ₀ : Finset (IntBoxFormula P), (↑Γ₀ : Set (IntBoxFormula P)) ⊆ Γ ∧ CKBoxDerives (↑Γ₀) φ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨_, hsub, h₀⟩ ↦ h₀.mono hsub⟩
  induction h with
  | @hyp Θ θ hm =>
    exact ⟨{θ}, by simpa using hm, .hyp (Finset.mem_coe.mpr (Finset.mem_singleton_self θ))⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, hs₁, h₁⟩; rcases ih₂ with ⟨Γ₂, hs₂, h₂⟩
    refine ⟨Γ₁ ∪ Γ₂, ?_, .mp (h₁.mono ?_) (h₂.mono ?_)⟩ <;> rw [Finset.coe_union]
    exacts [Set.union_subset hs₁ hs₂, Set.subset_union_left, Set.subset_union_right]
  | nec h => exact ⟨∅, by simp, .nec h⟩
  | _ =>
    exact ⟨∅, by simp, by
      first
      | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ | exact .axC3 _ _
      | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _⟩
private def boolEval : IntBoxFormula P → Bool
  | .var _ | .bot => false | .and a b => boolEval a && boolEval b
  | .or a b => boolEval a || boolEval b | .imp a b => (!boolEval a) || boolEval b
  | .box a => boolEval a
private lemma boolEval_eq_true {Θ : Set (IntBoxFormula P)} (h : CKBoxDerives Θ φ)
    (hΘ : Θ = ∅) : boolEval φ = true := by
  induction h with
  | hyp hm => subst hΘ; exact hm.elim
  | mp _ _ ih₁ ih₂ =>
    have h₁ := ih₁ hΘ; have h₂ := ih₂ hΘ
    simp only [boolEval, h₂, Bool.not_true, Bool.false_or] at h₁; exact h₁
  | axI1 a b | axC1 a b | axC2 a b | axC3 a b | axD1 a b | axD2 a b | axKb a b =>
    simp only [boolEval]; cases boolEval a <;> cases boolEval b <;> rfl
  | axI2 a b c | axD3 a b c =>
    simp only [boolEval]; cases boolEval a <;> cases boolEval b <;> cases boolEval c <;> rfl
  | axEFQ a => simp [boolEval] | nec _ ih => exact ih rfl
/-- Consistency of `CKBoxDerives`: `∅ ⊬_{CK_□} ⊥`. -/
theorem not_derives_empty_bot : ¬ CKBoxDerives (∅ : Set (IntBoxFormula P)) .bot := fun h ↦ by
  have hb := boolEval_eq_true h rfl; simp [boolEval] at hb
end CKBoxDerives

/-- Generalized Hilbert provability `CKDerives Ax Γ φ` (`Γ ⊢_{CK ⊕ Ax} φ`). -/
inductive CKDerives {P : Type u} (Ax : Set (IntModalFormula P)) :
    Set (IntModalFormula P) → IntModalFormula P → Prop where
  /-- Hypothesis rule `φ ∈ Γ`. -/ | hyp {Γ} {φ : IntModalFormula P} (h : φ ∈ Γ) : CKDerives Ax Γ φ
  /-- Modus Ponens. -/ | mp {Γ} {φ ψ : IntModalFormula P} :
      CKDerives Ax Γ (φ.imp ψ) → CKDerives Ax Γ φ → CKDerives Ax Γ ψ
  /-- Axiom `(I1)`. -/ | axI1 {Γ} (φ ψ : IntModalFormula P) : CKDerives Ax Γ (φ.imp (ψ.imp φ))
  /-- Axiom `(I2)`. -/ | axI2 {Γ} (φ ψ χ : IntModalFormula P) :
      CKDerives Ax Γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Axiom `(C1)`. -/ | axC1 {Γ} (φ ψ : IntModalFormula P) : CKDerives Ax Γ ((φ.and ψ).imp φ)
  /-- Axiom `(C2)`. -/ | axC2 {Γ} (φ ψ : IntModalFormula P) : CKDerives Ax Γ ((φ.and ψ).imp ψ)
  /-- Axiom `(C3)`. -/ | axC3 {Γ} (φ ψ : IntModalFormula P) :
      CKDerives Ax Γ (φ.imp (ψ.imp (φ.and ψ)))
  /-- Axiom `(D1)`. -/ | axD1 {Γ} (φ ψ : IntModalFormula P) : CKDerives Ax Γ (φ.imp (φ.or ψ))
  /-- Axiom `(D2)`. -/ | axD2 {Γ} (φ ψ : IntModalFormula P) : CKDerives Ax Γ (ψ.imp (φ.or ψ))
  /-- Axiom `(D3)`. -/ | axD3 {Γ} (φ ψ χ : IntModalFormula P) :
      CKDerives Ax Γ ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  /-- Axiom `(EFQ)`. -/ | axEFQ {Γ} (φ : IntModalFormula P) :
      CKDerives Ax Γ (IntModalFormula.bot.imp φ)
  /-- Axiom `(K_□)`. -/ | axKb {Γ} (φ ψ : IntModalFormula P) :
      CKDerives Ax Γ ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  /-- Axiom `(K_◇)`. -/ | axKd {Γ} (φ ψ : IntModalFormula P) :
      CKDerives Ax Γ ((φ.imp ψ).box.imp (φ.dia.imp ψ.dia))
  /-- External axiom `φ ∈ substClosure Ax`. -/ | axExt {Γ} {φ : IntModalFormula P}
      (h : φ ∈ IntModalFormula.substClosure Ax) : CKDerives Ax Γ φ
  /-- Necessitation rule `∅ ⊢ φ → Γ ⊢ □φ`. -/ | nec {Γ} {φ : IntModalFormula P}
      (h : CKDerives Ax ∅ φ) : CKDerives Ax Γ φ.box

/-- Pair derivability `CKPairDerives Ax Γ Δ`: some finite list `L` from `Δ` has `disjList L`
derivable from `Γ`. -/
@[expose] def CKPairDerives {P : Type u} (Ax Γ Δ : Set (IntModalFormula P)) : Prop :=
  ∃ L : List (IntModalFormula P), (∀ δ ∈ L, δ ∈ Δ) ∧ CKDerives Ax Γ (IntModalFormula.disjList L)
/-- Definitional unfolding of `CKPairDerives`. -/
lemma ckPairDerives_def {P : Type u} (Ax Γ Δ : Set (IntModalFormula P)) :
    CKPairDerives Ax Γ Δ = (∃ L : List (IntModalFormula P),
      (∀ δ ∈ L, δ ∈ Δ) ∧ CKDerives Ax Γ (IntModalFormula.disjList L)) := rfl
/-- Characterization of `CKPairDerives Ax Γ Δ`. -/
@[grind =] theorem ckPairDerives_iff {P : Type u} {Ax Γ Δ : Set (IntModalFormula P)} :
    CKPairDerives Ax Γ Δ ↔ ∃ L : List (IntModalFormula P),
      (∀ δ ∈ L, δ ∈ Δ) ∧ CKDerives Ax Γ (IntModalFormula.disjList L) := Iff.rfl

namespace IntModalFormula
section CanonicalAxioms
variable {P : Type u}
/-- Weak normality / nullary diamond axiom `axNdFormula := ◇⊥ → ⊥`. -/
@[expose] def axNdFormula : IntModalFormula P := (dia bot).imp bot
/-- Definitional unfolding of `IntModalFormula.axNdFormula`. -/
@[grind =] lemma axNdFormula_def : (axNdFormula : IntModalFormula P) = (dia bot).imp bot := rfl
/-- Diamond disjunction-distribution axiom `axCdFormula p q := ◇(p ∨ q) → ◇p ∨ ◇q`. -/
@[expose] def axCdFormula (p q : P) : IntModalFormula P :=
  ((var p).or (var q)).dia.imp ((var p).dia.or (var q).dia)
/-- Definitional unfolding of `IntModalFormula.axCdFormula`. -/
@[grind =] lemma axCdFormula_def (p q : P) :
    axCdFormula p q = ((var p).or (var q)).dia.imp ((var p).dia.or (var q).dia) := rfl
/-- Schema instance `axCdSchema φ ψ := ◇(φ ∨ ψ) → ◇φ ∨ ◇ψ`. -/
@[expose] def axCdSchema (φ ψ : IntModalFormula P) : IntModalFormula P :=
  (φ.or ψ).dia.imp (φ.dia.or ψ.dia)
/-- Definitional unfolding of `IntModalFormula.axCdSchema`. -/
@[grind =] lemma axCdSchema_def (φ ψ : IntModalFormula P) :
    axCdSchema φ ψ = (φ.or ψ).dia.imp (φ.dia.or ψ.dia) := rfl
/-- Fischer Servi interaction axiom `axIdbFormula p q := (◇p → □q) → □(p → q)`. -/
@[expose] def axIdbFormula (p q : P) : IntModalFormula P :=
  ((var p).dia.imp (var q).box).imp ((var p).imp (var q)).box
/-- Definitional unfolding of `IntModalFormula.axIdbFormula`. -/
@[grind =] lemma axIdbFormula_def (p q : P) :
    axIdbFormula p q = ((var p).dia.imp (var q).box).imp ((var p).imp (var q)).box := rfl
/-- Schema instance `axIdbSchema φ ψ := (◇φ → □ψ) → □(φ → ψ)`. -/
@[expose] def axIdbSchema (φ ψ : IntModalFormula P) : IntModalFormula P :=
  (φ.dia.imp ψ.box).imp (φ.imp ψ).box
/-- Definitional unfolding of `IntModalFormula.axIdbSchema`. -/
@[grind =] lemma axIdbSchema_def (φ ψ : IntModalFormula P) :
    axIdbSchema φ ψ = (φ.dia.imp ψ.box).imp (φ.imp ψ).box := rfl
/-- Kojima weak normality axiom `axNdbFormula := ◇⊥ → □⊥`. -/
@[expose] def axNdbFormula : IntModalFormula P := (dia bot).imp (box bot)
/-- Definitional unfolding of `IntModalFormula.axNdbFormula`. -/
@[grind =] lemma axNdbFormula_def :
    (axNdbFormula : IntModalFormula P) = (dia bot).imp (box bot) := rfl
/-- Weak constant domain axiom `axWCDFormula p q := □(p ∨ q) → ((◇p → □q) → □q)`. -/
@[expose] def axWCDFormula (p q : P) : IntModalFormula P :=
  ((var p).or (var q)).box.imp (((var p).dia.imp (var q).box).imp (var q).box)
/-- Definitional unfolding of `IntModalFormula.axWCDFormula`. -/
@[grind =] lemma axWCDFormula_def (p q : P) : axWCDFormula p q =
    ((var p).or (var q)).box.imp (((var p).dia.imp (var q).box).imp (var q).box) := rfl
/-- Schema instance `axWCDSchema φ ψ := □(φ ∨ ψ) → ((◇φ → □ψ) → □ψ)`. -/
@[expose] def axWCDSchema (φ ψ : IntModalFormula P) : IntModalFormula P :=
  (φ.or ψ).box.imp ((φ.dia.imp ψ.box).imp ψ.box)
/-- Definitional unfolding of `IntModalFormula.axWCDSchema`. -/
@[grind =] lemma axWCDSchema_def (φ ψ : IntModalFormula P) :
    axWCDSchema φ ψ = (φ.or ψ).box.imp ((φ.dia.imp ψ.box).imp ψ.box) := rfl
/-- When `p ≠ q`, `axCdSchema φ ψ` is a substitution instance of `axCdFormula p q`. -/
theorem axCdSchema_mem_substClosure {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (h : axCdFormula p q ∈ Ax) (φ ψ : IntModalFormula P) : axCdSchema φ ψ ∈ substClosure Ax := by
  classical
  exact ⟨axCdFormula p q, h, fun x ↦ if x = p then φ else ψ,
    by simp [axCdFormula, axCdSchema, hpq.symm]⟩
/-- When `p ≠ q`, `axIdbSchema φ ψ` is a substitution instance of `axIdbFormula p q`. -/
theorem axIdbSchema_mem_substClosure {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (h : axIdbFormula p q ∈ Ax) (φ ψ : IntModalFormula P) : axIdbSchema φ ψ ∈ substClosure Ax := by
  classical
  exact ⟨axIdbFormula p q, h, fun x ↦ if x = p then φ else ψ,
    by simp [axIdbFormula, axIdbSchema, hpq.symm]⟩
/-- When `p ≠ q`, `axWCDSchema φ ψ` is a substitution instance of `axWCDFormula p q`. -/
theorem axWCDSchema_mem_substClosure {Ax : Set (IntModalFormula P)} {p q : P} (hpq : p ≠ q)
    (h : axWCDFormula p q ∈ Ax) (φ ψ : IntModalFormula P) : axWCDSchema φ ψ ∈ substClosure Ax := by
  classical
  exact ⟨axWCDFormula p q, h, fun x ↦ if x = p then φ else ψ,
    by simp [axWCDFormula, axWCDSchema, hpq.symm]⟩
/-- Finite base axiom set generating constructive modal logic $\mathsf{CK}$ over `p q r : P`. -/
@[expose] def ckAxiomSet (p q r : P) : Set (IntModalFormula P) :=
  { (var p).imp ((var q).imp (var p)),
    ((var p).imp ((var q).imp (var r))).imp (((var p).imp (var q)).imp ((var p).imp (var r))),
    ((var p).and (var q)).imp (var p), ((var p).and (var q)).imp (var q),
    (var p).imp ((var q).imp ((var p).and (var q))), (var p).imp ((var p).or (var q)),
    (var q).imp ((var p).or (var q)),
    ((var p).imp (var r)).imp (((var q).imp (var r)).imp (((var p).or (var q)).imp (var r))),
    bot.imp (var p), ((var p).imp (var q)).box.imp ((var p).box.imp (var q).box),
    ((var p).imp (var q)).box.imp ((var p).dia.imp (var q).dia) }
/-- Definitional unfolding of `IntModalFormula.ckAxiomSet`. -/
lemma ckAxiomSet_def (p q r : P) : ckAxiomSet p q r =
    { (var p).imp ((var q).imp (var p)),
      ((var p).imp ((var q).imp (var r))).imp (((var p).imp (var q)).imp ((var p).imp (var r))),
      ((var p).and (var q)).imp (var p), ((var p).and (var q)).imp (var q),
      (var p).imp ((var q).imp ((var p).and (var q))), (var p).imp ((var p).or (var q)),
      (var q).imp ((var p).or (var q)),
      ((var p).imp (var r)).imp (((var q).imp (var r)).imp (((var p).or (var q)).imp (var r))),
      bot.imp (var p), ((var p).imp (var q)).box.imp ((var p).box.imp (var q).box),
      ((var p).imp (var q)).box.imp ((var p).dia.imp (var q).dia) } := rfl
end CanonicalAxioms
end IntModalFormula

namespace CKDerives
section AdmissibleRules
variable {P : Type u} {Q : Type v} {Ax Ax₁ Ax₂ : Set (IntModalFormula P)}
variable {Γ Δ : Set (IntModalFormula P)} {φ ψ χ : IntModalFormula P}

/-- Cut (compositionality) for `CKDerives`. -/
theorem of_forall_derives (hΔ : CKDerives Ax Δ φ) (hΓ : ∀ θ ∈ Δ, CKDerives Ax Γ θ) :
    CKDerives Ax Γ φ := by
  induction hΔ with
  | hyp hm => exact hΓ _ hm | mp _ _ ih₁ ih₂ => exact .mp (ih₁ hΓ) (ih₂ hΓ)
  | axExt h => exact .axExt h | nec h => exact .nec h
  | _ =>
    first
    | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ | exact .axC3 _ _
    | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _
    | exact .axKd _ _
/-- Weakening (monotonicity) of `CKDerives` under hypothesis inclusion `Γ ⊆ Δ`. -/
theorem mono (hsub : Γ ⊆ Δ) (h : CKDerives Ax Γ φ) : CKDerives Ax Δ φ :=
  h.of_forall_derives fun _ hm ↦ .hyp (hsub hm)
/-- Monotonicity of `CKDerives` under axiom-set inclusion `Ax₁ ⊆ Ax₂`. -/
theorem mono_ax (hax : Ax₁ ⊆ Ax₂) (h : CKDerives Ax₁ Γ φ) : CKDerives Ax₂ Γ φ := by
  induction h with
  | hyp hm => exact .hyp hm | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axExt h => exact .axExt (IntModalFormula.substClosure_mono hax h) | nec _ ih => exact .nec ih
  | _ =>
    first
    | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ | exact .axC3 _ _
    | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _
    | exact .axKd _ _
/-- Uniform substitution closure for `CKDerives Ax` along `σ : P → IntModalFormula P`. -/
theorem subst (σ : P → IntModalFormula P) (h : CKDerives Ax Γ φ) :
    CKDerives Ax (IntModalFormula.bind σ '' Γ) (φ.bind σ) := by
  induction h with
  | hyp hm => exact .hyp (Set.mem_image_of_mem _ hm) | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axExt h => exact .axExt (IntModalFormula.isSubstClosed_substClosure Ax _ h σ)
  | nec _ ih => rw [Set.image_empty] at ih; exact .nec ih
  | _ =>
    first
    | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ | exact .axC3 _ _
    | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _
    | exact .axKd _ _
/-- Cross-alphabet uniform substitution closure for `CKDerives ∅`. -/
theorem subst_empty (σ : P → IntModalFormula Q)
    (h : CKDerives (∅ : Set (IntModalFormula P)) Γ φ) :
    CKDerives (∅ : Set (IntModalFormula Q)) (IntModalFormula.bind σ '' Γ) (φ.bind σ) := by
  induction h with
  | hyp hm => exact .hyp (Set.mem_image_of_mem _ hm) | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axExt h => simp only [IntModalFormula.substClosure_empty, Set.mem_empty_iff_false] at h
  | nec _ ih => rw [Set.image_empty] at ih; exact .nec ih
  | _ =>
    first
    | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ | exact .axC3 _ _
    | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _
    | exact .axKd _ _
/-- Syntactic compactness (finitarity) of `CKDerives`. -/
theorem iff_exists_finset_subset : CKDerives Ax Γ φ ↔
    ∃ Γ₀ : Finset (IntModalFormula P),
      (↑Γ₀ : Set (IntModalFormula P)) ⊆ Γ ∧ CKDerives Ax (↑Γ₀) φ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨_, hsub, h₀⟩ ↦ h₀.mono hsub⟩
  induction h with
  | @hyp Θ θ hm =>
    exact ⟨{θ}, by simpa using hm, .hyp (Finset.mem_coe.mpr (Finset.mem_singleton_self θ))⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, hs₁, h₁⟩; rcases ih₂ with ⟨Γ₂, hs₂, h₂⟩
    refine ⟨Γ₁ ∪ Γ₂, ?_, .mp (h₁.mono ?_) (h₂.mono ?_)⟩ <;> rw [Finset.coe_union]
    exacts [Set.union_subset hs₁ hs₂, Set.subset_union_left, Set.subset_union_right]
  | axExt h => exact ⟨∅, by simp, .axExt h⟩ | nec h => exact ⟨∅, by simp, .nec h⟩
  | _ =>
    exact ⟨∅, by simp, by
      first
      | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ | exact .axC3 _ _
      | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _
      | exact .axKd _ _⟩
/-- Reflexivity of implication in `CKDerives`: `Γ ⊢_{CK ⊕ Ax} φ → φ`. -/
theorem imp_self (φ : IntModalFormula P) : CKDerives Ax Γ (φ.imp φ) :=
  .mp (.mp (.axI2 φ (φ.imp φ) φ) (.axI1 φ (φ.imp φ))) (.axI1 φ φ)
/-- Deduction–Detachment Theorem for `CKDerives`: `insert φ Γ ⊢ ψ ↔ Γ ⊢ φ → ψ`. -/
theorem insert_iff : CKDerives Ax (insert φ Γ) ψ ↔ CKDerives Ax Γ (φ.imp ψ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ))⟩
  have hgen : ∀ Θ ψ, CKDerives Ax Θ ψ → ∀ Γ, Θ = insert φ Γ → CKDerives Ax Γ (φ.imp ψ) := by
    intro Θ ψ h; induction h with
    | hyp hm =>
      intro Γ hEq; subst hEq; rcases Set.mem_insert_iff.mp hm with hEq | hΓ
      · rw [hEq]; exact imp_self φ
      · exact .mp (.axI1 _ φ) (.hyp hΓ)
    | mp _ _ ih₁ ih₂ => exact fun Γ hEq ↦ .mp (.mp (.axI2 φ _ _) (ih₁ Γ hEq)) (ih₂ Γ hEq)
    | axExt h => exact fun _ _ ↦ .mp (.axI1 _ φ) (.axExt h)
    | nec h => exact fun _ _ ↦ .mp (.axI1 _ φ) (.nec h)
    | _ =>
      exact fun _ _ ↦ .mp (.axI1 _ φ) (by
        first
        | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _
        | exact .axC3 _ _ | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _
        | exact .axEFQ _ | exact .axKb _ _ | exact .axKd _ _)
  exact hgen (insert φ Γ) ψ h Γ rfl
/-- Modal $K$-rule: `Γ ⊢_{CK ⊕ Ax} φ` implies `boxImage Γ ⊢_{CK ⊕ Ax} □φ`. -/
theorem box_image (h : CKDerives Ax Γ φ) : CKDerives Ax (IntModalFormula.boxImage Γ) φ.box := by
  induction h with
  | hyp hm => exact .hyp (IntModalFormula.box_mem_boxImage_iff.mpr hm)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.axKb _ _) ih₁) ih₂
  | axExt h => exact .nec (.axExt h) | nec h => exact .nec (.nec h)
  | _ =>
    exact .nec (by
      first
      | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ | exact .axC3 _ _
      | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _
      | exact .axKd _ _)
/-- Transitivity of derivable implication in `CKDerives`. -/
theorem imp_trans (h₁ : CKDerives Ax Γ (φ.imp ψ)) (h₂ : CKDerives Ax Γ (ψ.imp χ)) :
    CKDerives Ax Γ (φ.imp χ) :=
  insert_iff.mp (.mp (h₂.mono (Set.subset_insert φ Γ))
    (.mp (h₁.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ))))
/-- Syntactic verum `top` is derivable in `CKDerives`. -/
theorem top : CKDerives Ax Γ IntModalFormula.top := imp_self IntModalFormula.bot
/-- Conjunction introduction in `CKDerives`. -/
theorem and_intro (h₁ : CKDerives Ax Γ φ) (h₂ : CKDerives Ax Γ ψ) :
    CKDerives Ax Γ (φ.and ψ) := .mp (.mp (.axC3 φ ψ) h₁) h₂
/-- Conjunction left elimination in `CKDerives`. -/
theorem and_elim_left (h : CKDerives Ax Γ (φ.and ψ)) : CKDerives Ax Γ φ := .mp (.axC1 φ ψ) h
/-- Conjunction right elimination in `CKDerives`. -/
theorem and_elim_right (h : CKDerives Ax Γ (φ.and ψ)) : CKDerives Ax Γ ψ := .mp (.axC2 φ ψ) h
/-- Disjunction left introduction in `CKDerives`. -/
theorem or_intro_left (ψ : IntModalFormula P) (h : CKDerives Ax Γ φ) :
    CKDerives Ax Γ (φ.or ψ) := .mp (.axD1 φ ψ) h
/-- Disjunction right introduction in `CKDerives`. -/
theorem or_intro_right (φ : IntModalFormula P) (h : CKDerives Ax Γ ψ) :
    CKDerives Ax Γ (φ.or ψ) := .mp (.axD2 φ ψ) h
/-- Disjunction elimination in `CKDerives`. -/
theorem or_elim (h₁ : CKDerives Ax Γ (φ.imp χ)) (h₂ : CKDerives Ax Γ (ψ.imp χ))
    (h₃ : CKDerives Ax Γ (φ.or ψ)) : CKDerives Ax Γ χ := .mp (.mp (.mp (.axD3 φ ψ χ) h₁) h₂) h₃
/-- Ex falso quodlibet rule: `Γ ⊢ ⊥` implies `Γ ⊢ φ`. -/
theorem efq (φ : IntModalFormula P) (h : CKDerives Ax Γ IntModalFormula.bot) :
    CKDerives Ax Γ φ := .mp (.axEFQ φ) h
/-- Intuitionistic contraposition `(φ → ψ) → (¬ψ → ¬φ)` in `CKDerives`. -/
theorem contrapose (φ ψ : IntModalFormula P) :
    CKDerives Ax Γ ((φ.imp ψ).imp (ψ.neg.imp φ.neg)) := by
  rw [IntModalFormula.neg_def, IntModalFormula.neg_def, ← insert_iff, ← insert_iff, ← insert_iff]
  exact .mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (.mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ Γ))))
      (.hyp (Set.mem_insert _ _)))
/-- Intuitionistic double-negation introduction `φ → ¬¬φ` in `CKDerives`. -/
theorem neg_neg_intro (φ : IntModalFormula P) : CKDerives Ax Γ (φ.imp φ.neg.neg) := by
  rw [IntModalFormula.neg_def, IntModalFormula.neg_def, ← insert_iff, ← insert_iff]
  exact .mp (.hyp (Set.mem_insert _ _)) (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert φ Γ)))
/-- Bi-implication introduction in `CKDerives`. -/
theorem biimp_intro (h₁ : CKDerives Ax Γ (φ.imp ψ)) (h₂ : CKDerives Ax Γ (ψ.imp φ)) :
    CKDerives Ax Γ (φ.biimp ψ) := and_intro h₁ h₂
/-- Bi-implication left elimination in `CKDerives`. -/
theorem biimp_elim_left (h : CKDerives Ax Γ (φ.biimp ψ)) : CKDerives Ax Γ (φ.imp ψ) :=
  and_elim_left h
/-- Bi-implication right elimination in `CKDerives`. -/
theorem biimp_elim_right (h : CKDerives Ax Γ (φ.biimp ψ)) : CKDerives Ax Γ (ψ.imp φ) :=
  and_elim_right h
/-- Monotonicity of `□`: `∅ ⊢ φ → ψ` implies `Γ ⊢ □φ → □ψ`. -/
theorem box_imp (h : CKDerives Ax ∅ (φ.imp ψ)) : CKDerives Ax Γ (φ.box.imp ψ.box) :=
  .mp (.axKb φ ψ) (.nec h)
/-- Monotonicity of `◇`: `∅ ⊢ φ → ψ` implies `Γ ⊢ ◇φ → ◇ψ`. -/
theorem dia_imp (h : CKDerives Ax ∅ (φ.imp ψ)) : CKDerives Ax Γ (φ.dia.imp ψ.dia) :=
  .mp (.axKd φ ψ) (.nec h)
/-- Any member of `L` is implied by `conjList L` in `CKDerives`. -/
theorem conjList_imp_mem {L : List (IntModalFormula P)} (hmem : φ ∈ L) :
    CKDerives Ax Γ ((IntModalFormula.conjList L).imp φ) := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil hmem)
  | cons a tl ih =>
    cases tl with
    | nil =>
      rw [List.mem_singleton.mp hmem, IntModalFormula.conjList_singleton]; exact imp_self _
    | cons b rest =>
      rw [IntModalFormula.conjList_cons_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      exacts [.axC1 _ _, imp_trans (.axC2 a _) (ih htl)]
/-- If `Γ ⊢ φ → θ` for every `θ ∈ L`, then `Γ ⊢ φ → conjList L`. -/
theorem imp_conjList {L : List (IntModalFormula P)}
    (hL : ∀ θ ∈ L, CKDerives Ax Γ (φ.imp θ)) :
    CKDerives Ax Γ (φ.imp (IntModalFormula.conjList L)) := by
  induction L with
  | nil => exact .mp (.axI1 IntModalFormula.top φ) top
  | cons a tl ih =>
    cases tl with
    | nil => exact hL a List.mem_cons_self
    | cons b rest =>
      rw [IntModalFormula.conjList_cons_cons, ← insert_iff]
      exact and_intro (insert_iff.mpr (hL a List.mem_cons_self))
        (insert_iff.mpr (ih fun θ hθ ↦ hL θ (List.mem_cons_of_mem a hθ)))
/-- `□` distributes over finite conjunctions: `□(⋀ L) ↔ ⋀ (□ '' L)`. -/
theorem box_conjList_biimp (L : List (IntModalFormula P)) :
    CKDerives Ax Γ
      ((IntModalFormula.conjList L).box.biimp (IntModalFormula.conjList (L.map .box))) := by
  refine biimp_intro ?_ ?_
  · induction L with
    | nil => exact .mp (.axI1 _ _) top
    | cons a tl ih =>
      cases tl with
      | nil => exact imp_self _
      | cons b rest =>
        simp only [IntModalFormula.conjList_cons_cons, List.map_cons]; rw [← insert_iff]
        have hbox : CKDerives Ax
            (insert (a.and (IntModalFormula.conjList (b :: rest))).box Γ) _ :=
          .hyp (Set.mem_insert _ _)
        exact and_intro (.mp (box_imp (.axC1 a _)) hbox)
          (.mp (ih.mono (Set.subset_insert _ _)) (.mp (box_imp (.axC2 a _)) hbox))
  · induction L with
    | nil => exact .mp (.axI1 _ _) (.nec top)
    | cons a tl ih =>
      cases tl with
      | nil => exact imp_self _
      | cons b rest =>
        simp only [IntModalFormula.conjList_cons_cons, List.map_cons]; rw [← insert_iff]
        have hc : CKDerives Ax
            (insert (a.box.and (IntModalFormula.conjList ((b :: rest).map .box))) Γ) _ :=
          .hyp (Set.mem_insert _ _)
        exact .mp (.mp (imp_trans (box_imp (.axC3 a _)) (.axKb _ _)) (and_elim_left hc))
          (.mp (ih.mono (Set.subset_insert _ _)) (and_elim_right hc))
/-- `◇` distributes backward over finite disjunctions: `⋁ (◇ '' L) → ◇(⋁ L)`. -/
theorem disjList_dia_imp (L : List (IntModalFormula P)) :
    CKDerives Ax Γ
      ((IntModalFormula.disjList (L.map .dia)).imp (IntModalFormula.disjList L).dia) := by
  induction L with
  | nil => exact .axEFQ _
  | cons a tl ih =>
    cases tl with
    | nil => exact imp_self _
    | cons b rest =>
      simp only [IntModalFormula.disjList_cons_cons, List.map_cons]
      exact .mp (.mp (.axD3 _ _ _) (dia_imp (.axD1 a _))) (imp_trans ih (dia_imp (.axD2 a _)))
/-- `disjList L₁` implies `disjList (L₁ ++ L₂)` in `CKDerives`. -/
theorem disjList_append_left (L₁ L₂ : List (IntModalFormula P)) :
    CKDerives Ax Γ ((IntModalFormula.disjList L₁).imp (IntModalFormula.disjList (L₁ ++ L₂))) := by
  induction L₁ with
  | nil => exact .axEFQ _
  | cons a tl ih =>
    cases tl with
    | nil =>
      cases L₂ with
      | nil => exact imp_self _
      | cons b rest =>
        simp only [List.singleton_append, IntModalFormula.disjList_singleton,
          IntModalFormula.disjList_cons_of_ne_nil _ (List.cons_ne_nil _ _)]
        exact .axD1 a _
    | cons b rest =>
      simp only [List.cons_append,
        IntModalFormula.disjList_cons_of_ne_nil _ (List.cons_ne_nil _ _)]
      exact .mp (.mp (.axD3 _ _ _) (.axD1 a _)) (imp_trans ih (.axD2 a _))
/-- `disjList L₂` implies `disjList (L₁ ++ L₂)` in `CKDerives`. -/
theorem disjList_append_right (L₁ L₂ : List (IntModalFormula P)) :
    CKDerives Ax Γ ((IntModalFormula.disjList L₂).imp (IntModalFormula.disjList (L₁ ++ L₂))) := by
  induction L₁ with
  | nil => exact imp_self _
  | cons a tl ih =>
    cases hne : tl ++ L₂ with
    | nil =>
      have hL₂ : L₂ = [] := (List.append_eq_nil_iff.mp hne).2
      subst hL₂; exact .axEFQ _
    | cons b rest =>
      simp only [List.cons_append,
        IntModalFormula.disjList_cons_of_ne_nil _ (hne ▸ List.cons_ne_nil b rest)]
      exact imp_trans ih (.axD2 a _)
/-- If every `δ ∈ L` implies `ψ`, then `disjList L → ψ`. -/
theorem disjList_imp_of_forall {L : List (IntModalFormula P)}
    (hL : ∀ δ ∈ L, CKDerives Ax Γ (δ.imp ψ)) :
    CKDerives Ax Γ ((IntModalFormula.disjList L).imp ψ) := by
  induction L with
  | nil => exact .axEFQ ψ
  | cons a tl ih =>
    cases tl with
    | nil => exact hL a List.mem_cons_self
    | cons b rest =>
      rw [IntModalFormula.disjList_cons_cons]
      exact .mp (.mp (.axD3 _ _ _) (hL a List.mem_cons_self))
        (ih fun δ hδ ↦ hL δ (List.mem_cons_of_mem a hδ))
/-- Embedding of intuitionistic propositional proofs `IntProvable` into `CKDerives`. -/
theorem ofIntProvable {Γ₀ : Set (IntFormula P)} {φ₀ : IntFormula P} (h : IntProvable Γ₀ φ₀) :
    CKDerives Ax (IntModalFormula.ofIntFormula '' Γ₀) (IntModalFormula.ofIntFormula φ₀) := by
  induction h with
  | hyp hm => exact .hyp (Set.mem_image_of_mem _ hm) | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axI1 _ _ => exact .axI1 _ _ | axI2 _ _ _ => exact .axI2 _ _ _
  | axC1 _ _ => exact .axC1 _ _ | axC2 _ _ => exact .axC2 _ _ | axC3 _ _ => exact .axC3 _ _
  | axD1 _ _ => exact .axD1 _ _ | axD2 _ _ => exact .axD2 _ _ | axD3 _ _ _ => exact .axD3 _ _ _
  | axEFQ _ => exact .axEFQ _
/-- `axNdFormula` implies `axNdbFormula` in `CKDerives`. -/
theorem axNdb_of_axNd (h : IntModalFormula.axNdFormula ∈ Ax) :
    CKDerives Ax Γ IntModalFormula.axNdbFormula :=
  imp_trans (.axExt (IntModalFormula.subset_substClosure Ax h)) (.axEFQ (.box .bot))
/-- Adding the base axiom set `IntModalFormula.ckAxiomSet p q r` preserves `CKDerives`. -/
theorem ckDerives_union_ckAxiomSet_iff (p q r : P) :
    CKDerives (IntModalFormula.ckAxiomSet p q r ∪ Ax) Γ φ ↔ CKDerives Ax Γ φ := by
  refine ⟨fun h ↦ ?_, mono_ax Set.subset_union_right⟩
  induction h with
  | hyp hm => exact .hyp hm | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂ | nec _ ih => exact .nec ih
  | axExt h =>
    rw [IntModalFormula.substClosure_union] at h
    rcases h with ⟨α, hα, σ, rfl⟩ | hax
    · simp only [IntModalFormula.ckAxiomSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hα
      rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [IntModalFormula.bind_var, IntModalFormula.bind_bot, IntModalFormula.bind_and,
          IntModalFormula.bind_or, IntModalFormula.bind_imp, IntModalFormula.bind_dia,
          IntModalFormula.bind_box]
      exacts [.axI1 _ _, .axI2 _ _ _, .axC1 _ _, .axC2 _ _, .axC3 _ _, .axD1 _ _,
        .axD2 _ _, .axD3 _ _ _, .axEFQ _, .axKb _ _, .axKd _ _]
    · exact .axExt hax
  | _ =>
    first
    | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ | exact .axC3 _ _
    | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _
    | exact .axKd _ _
/-- When `p ≠ q`, `p ≠ r`, `q ≠ r`, base axiom `axI2` lies in `substClosure (ckAxiomSet p q r)`. -/
theorem axI2_mem_substClosure_ckAxiomSet {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (φ ψ χ : IntModalFormula P) :
    ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))) ∈
      IntModalFormula.substClosure (IntModalFormula.ckAxiomSet p q r) := by
  classical
  exact ⟨_, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
    fun x ↦ if x = p then φ else if x = q then ψ else χ, by simp [hpq.symm, hpr.symm, hqr.symm]⟩
/-- Diamond-to-falsum erasure translates `CKDerives ∅` proofs into `CKBoxDerives` proofs. -/
theorem eraseDiaBot_ckDerives_empty {Γ : Set (IntModalFormula P)} {φ : IntModalFormula P}
    (h : CKDerives (∅ : Set (IntModalFormula P)) Γ φ) :
    CKBoxDerives (IntModalFormula.eraseDiaBot '' Γ) φ.eraseDiaBot := by
  induction h with
  | hyp hm => exact .hyp (Set.mem_image_of_mem _ hm) | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axExt h => simp only [IntModalFormula.substClosure_empty, Set.mem_empty_iff_false] at h
  | nec _ ih => rw [Set.image_empty] at ih; exact .nec ih
  | axKd _ _ => exact .mp (.axI1 _ _) (CKBoxDerives.imp_self IntBoxFormula.bot)
  | _ =>
    first
    | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ | exact .axC3 _ _
    | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _
/-- Canonical embedding translates `CKBoxDerives` proofs into `CKDerives ∅` proofs. -/
theorem toIntModalFormula_ckBoxDerives {Γ : Set (IntBoxFormula P)} {φ : IntBoxFormula P}
    (h : CKBoxDerives Γ φ) :
    CKDerives (∅ : Set (IntModalFormula P)) (IntBoxFormula.toIntModalFormula '' Γ)
      φ.toIntModalFormula := by
  induction h with
  | hyp hm => exact .hyp (Set.mem_image_of_mem _ hm) | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec _ ih => rw [Set.image_empty] at ih; exact .nec ih
  | _ =>
    first
    | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ | exact .axC3 _ _
    | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _
/-- Syntactic conservativity of $\mathsf{CK}$ over $\mathsf{CK}_{\Box}$. -/
theorem ckDerives_empty_toIntModalFormula_iff {Γ : Set (IntBoxFormula P)} {φ : IntBoxFormula P} :
    CKDerives (∅ : Set (IntModalFormula P)) (IntBoxFormula.toIntModalFormula '' Γ)
      φ.toIntModalFormula ↔ CKBoxDerives Γ φ :=
  ⟨fun h ↦ by simpa [Set.image_image] using eraseDiaBot_ckDerives_empty h,
    toIntModalFormula_ckBoxDerives⟩
/-- Consistency of $\mathsf{CK}$: `∅ ⊬_{CK} ⊥`. -/
theorem not_derives_empty_bot : ¬ CKDerives (∅ : Set (IntModalFormula P)) ∅ .bot := fun h ↦ by
  have h' : CKDerives (∅ : Set (IntModalFormula P)) (IntBoxFormula.toIntModalFormula '' ∅)
      (IntBoxFormula.bot.toIntModalFormula) := by simpa using h
  exact CKBoxDerives.not_derives_empty_bot (ckDerives_empty_toIntModalFormula_iff.mp h')
end AdmissibleRules
end CKDerives

/-! ### Prime Theories and the Pair Lindenbaum Extension Lemma -/

namespace CKPairDerives
variable {P : Type u} {Ax Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ : Set (IntModalFormula P)} {φ : IntModalFormula P}
/-- Weakening (monotonicity) of `CKPairDerives` in both context and goal sets. -/
theorem mono (hΓ : Γ₁ ⊆ Γ₂) (hΔ : Δ₁ ⊆ Δ₂) (h : CKPairDerives Ax Γ₁ Δ₁) :
    CKPairDerives Ax Γ₂ Δ₂ :=
  let ⟨L, hL, hder⟩ := h; ⟨L, fun δ hδ ↦ hΔ (hL δ hδ), hder.mono hΓ⟩
/-- Any shared element `δ ∈ Γ ∩ Δ` witnesses `CKPairDerives Ax Γ Δ`. -/
theorem of_mem (hΓ : φ ∈ Γ) (hΔ : φ ∈ Δ) : CKPairDerives Ax Γ Δ :=
  ⟨[φ], fun _ h ↦ (List.mem_singleton.mp h) ▸ hΔ, by simpa using CKDerives.hyp hΓ⟩
/-- Pair derivability into a singleton `{φ}` coincides with `CKDerives Ax Γ φ`. -/
@[simp, grind =] theorem singleton_iff : CKPairDerives Ax Γ {φ} ↔ CKDerives Ax Γ φ := by
  refine ⟨fun ⟨L, hL, hder⟩ ↦ ?_, fun h ↦ ⟨[φ], by simp, by simpa using h⟩⟩
  refine .mp (CKDerives.disjList_imp_of_forall fun δ hδ ↦ ?_) hder
  rw [Set.mem_singleton_iff.mp (hL δ hδ)]; exact CKDerives.imp_self φ
end CKPairDerives

/-- Prime theory over `Ax`: deductively closed set with the disjunction property. -/
structure PrimeTheory {P : Type u} (Ax : Set (IntModalFormula P)) where
  /-- Underlying set of formulas of the prime theory. -/ carrier : Set (IntModalFormula P)
  /-- Deductive closure under `CKDerives Ax`. -/
  closed : ∀ {φ : IntModalFormula P}, CKDerives Ax carrier φ → φ ∈ carrier
  /-- Primality (disjunction property). -/
  prime : ∀ {φ ψ : IntModalFormula P}, φ.or ψ ∈ carrier → φ ∈ carrier ∨ ψ ∈ carrier

namespace PrimeTheory
variable {P : Type u} {Ax : Set (IntModalFormula P)}
/-- `SetLike` instance viewing `T : PrimeTheory Ax` as a subset of `IntModalFormula P`. -/
instance instSetLike : SetLike (PrimeTheory Ax) (IntModalFormula P) where
  coe := carrier; coe_injective T₁ T₂ h := by cases T₁; cases T₂; cases h; rfl
/-- Extensionality for `PrimeTheory Ax`. -/
@[ext] theorem ext {T₁ T₂ : PrimeTheory Ax} (h : ∀ φ, φ ∈ T₁ ↔ φ ∈ T₂) : T₁ = T₂ := SetLike.ext h
/-- Membership in `T : PrimeTheory Ax` matches membership in `T.carrier`. -/
@[simp, grind =] lemma mem_carrier {T : PrimeTheory Ax} {φ : IntModalFormula P} :
    φ ∈ T.carrier ↔ φ ∈ T := Iff.rfl
/-- The exploding (inconsistent) prime theory `Set.univ : Set (IntModalFormula P)`. -/
@[expose] def topTheory (Ax : Set (IntModalFormula P)) : PrimeTheory Ax where
  carrier := Set.univ; closed _ := trivial; prime _ := Or.inl trivial
/-- Membership in `PrimeTheory.topTheory Ax` holds for every formula. -/
@[simp, grind .] lemma mem_topTheory (φ : IntModalFormula P) : φ ∈ topTheory Ax := trivial
/-- Every `PrimeTheory Ax` type is inhabited by `topTheory Ax`. -/
instance instInhabited : Inhabited (PrimeTheory Ax) := ⟨topTheory Ax⟩
/-- A formula belongs to a prime theory `T` iff it is derivable from `T`. -/
@[simp, grind =] theorem closed_iff {T : PrimeTheory Ax} {φ : IntModalFormula P} :
    CKDerives Ax T φ ↔ φ ∈ T := ⟨T.closed, .hyp⟩
/-- `T = topTheory Ax` iff `IntModalFormula.bot ∈ T`. -/
theorem eq_topTheory_iff_bot_mem {T : PrimeTheory Ax} :
    T = topTheory Ax ↔ IntModalFormula.bot ∈ T :=
  ⟨fun h ↦ h ▸ trivial, fun hb ↦ ext fun φ ↦ ⟨fun _ ↦ trivial, fun _ ↦ T.closed (.efq φ (.hyp hb))⟩⟩
/-- Syntactic verum `top` belongs to every prime theory. -/
@[simp, grind .] theorem top_mem (T : PrimeTheory Ax) : IntModalFormula.top ∈ T :=
  T.closed CKDerives.top
/-- Modus ponens closure in a prime theory. -/
theorem mp_mem {T : PrimeTheory Ax} {φ ψ : IntModalFormula P} (h₁ : φ.imp ψ ∈ T) (h₂ : φ ∈ T) :
    ψ ∈ T := T.closed (.mp (.hyp h₁) (.hyp h₂))
/-- Conjunction membership in a prime theory. -/
@[simp, grind =] theorem and_mem_iff {T : PrimeTheory Ax} {φ ψ : IntModalFormula P} :
    φ.and ψ ∈ T ↔ φ ∈ T ∧ ψ ∈ T :=
  ⟨fun h ↦ ⟨T.closed (CKDerives.and_elim_left (.hyp h)),
      T.closed (CKDerives.and_elim_right (.hyp h))⟩,
    fun ⟨h₁, h₂⟩ ↦ T.closed (CKDerives.and_intro (.hyp h₁) (.hyp h₂))⟩
/-- Disjunction membership in a prime theory. -/
@[simp, grind =] theorem or_mem_iff {T : PrimeTheory Ax} {φ ψ : IntModalFormula P} :
    φ.or ψ ∈ T ↔ φ ∈ T ∨ ψ ∈ T :=
  ⟨T.prime, fun h ↦ h.elim (fun h₁ ↦ T.closed (CKDerives.or_intro_left ψ (.hyp h₁)))
    (fun h₂ ↦ T.closed (CKDerives.or_intro_right φ (.hyp h₂)))⟩
/-- List conjunction membership in a prime theory. -/
@[grind =] theorem conjList_mem_iff {T : PrimeTheory Ax} {L : List (IntModalFormula P)} :
    IntModalFormula.conjList L ∈ T ↔ ∀ φ ∈ L, φ ∈ T := by
  induction L with
  | nil => simp
  | cons a tl ih => cases tl with | nil => simp | cons b rest => simp [ih]
/-- Membership of any element of `L` in `T` implies `disjList L ∈ T`. -/
theorem disjList_mem_of_exists {T : PrimeTheory Ax} {L : List (IntModalFormula P)}
    (h : ∃ φ ∈ L, φ ∈ T) : IntModalFormula.disjList L ∈ T := by
  induction L with
  | nil => rcases h with ⟨_, hm, _⟩; exact False.elim (List.not_mem_nil hm)
  | cons a tl ih =>
    cases tl with
    | nil => rcases h with ⟨φ, hm, hφ⟩; rwa [List.mem_singleton.mp hm] at hφ
    | cons b rest =>
      rw [IntModalFormula.disjList_cons_cons]
      rcases h with ⟨φ, hmem, hφ⟩; rcases List.mem_cons.mp hmem with rfl | htl
      exacts [or_mem_iff.mpr (Or.inl hφ), or_mem_iff.mpr (Or.inr (ih ⟨φ, htl, hφ⟩))]
/-- List disjunction membership in a consistent prime theory (`bot ∉ T`). -/
theorem disjList_mem_iff {T : PrimeTheory Ax} (hbot : IntModalFormula.bot ∉ T)
    {L : List (IntModalFormula P)} : IntModalFormula.disjList L ∈ T ↔ ∃ φ ∈ L, φ ∈ T := by
  induction L with
  | nil => exact ⟨fun h ↦ False.elim (hbot h), fun ⟨_, hm, _⟩ ↦ False.elim (List.not_mem_nil hm)⟩
  | cons a tl ih => cases tl <;> simp [ih]
end PrimeTheory

private lemma finset_subset_sUnion_chain {α : Type*} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) (hcne : c.Nonempty) (F : Finset α) (hF : (F : Set α) ⊆ ⋃₀ c) :
    ∃ Θ ∈ c, (F : Set α) ⊆ Θ := by
  classical
  induction F using Finset.induction with
  | empty => rcases hcne with ⟨Θ, hΘ⟩; exact ⟨Θ, hΘ, by simp⟩
  | @insert x F _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hF
    obtain ⟨Θ₁, hΘ₁, hx⟩ := hF.1; obtain ⟨Θ₂, hΘ₂, hF₂⟩ := ih hF.2
    rcases hc.total hΘ₁ hΘ₂ with h₁₂ | h₂₁
    exacts [⟨Θ₂, hΘ₂, by rw [Finset.coe_insert]; exact Set.insert_subset (h₁₂ hx) hF₂⟩,
      ⟨Θ₁, hΘ₁, by rw [Finset.coe_insert]; exact Set.insert_subset hx (hF₂.trans h₂₁)⟩]

namespace CKDerives
variable {P : Type u} {Ax Γ Δ : Set (IntModalFormula P)} {φ : IntModalFormula P}

/-- **Pair Lindenbaum Extension Lemma**: if `¬ CKPairDerives Ax Γ Δ`, then `Γ` extends to a
prime theory `T : PrimeTheory Ax` disjoint from `Δ`. -/
theorem exists_primeTheory_superset_not_pairDerives (hnot : ¬ CKPairDerives Ax Γ Δ) :
    ∃ T : PrimeTheory Ax, Γ ⊆ T.carrier ∧ ∀ δ ∈ Δ, δ ∉ T := by
  let S : Set (Set (IntModalFormula P)) := {Θ | Γ ⊆ Θ ∧ ¬ CKPairDerives Ax Θ Δ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hch hcne; refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rcases hcne with ⟨Θ, hΘ⟩; exact (hcS hΘ).1.trans (Set.subset_sUnion_of_mem hΘ)
    · rintro ⟨L, hL, hder⟩; obtain ⟨F, hFsub, hFder⟩ := iff_exists_finset_subset.mp hder
      obtain ⟨Θ, hΘc, hFΘ⟩ := finset_subset_sUnion_chain hch hcne F hFsub
      exact (hcS hΘc).2 ⟨L, hL, hFder.mono hFΘ⟩
  obtain ⟨M, hΓM, hmax⟩ := zorn_subset_nonempty S hchain Γ ⟨Set.Subset.rfl, hnot⟩
  have hp : ∀ {θ}, θ ∉ M → CKPairDerives Ax (insert θ M) Δ := fun {θ} hθ ↦ by
    by_contra hnp; exact hθ (hmax.le_of_ge ⟨hmax.prop.1.trans (Set.subset_insert θ M), hnp⟩
      (Set.subset_insert θ M) (Set.mem_insert θ M))
  have hclosed : ∀ {ψ : IntModalFormula P}, CKDerives Ax M ψ → ψ ∈ M := fun {ψ} hψ ↦ by
    by_contra hnotM; obtain ⟨L, hL, hder⟩ := hp hnotM
    refine hmax.prop.2 ⟨L, hL, hder.of_forall_derives fun θ hθ ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hθ with rfl | hθM; exacts [hψ, .hyp hθM]
  have hprime : ∀ {ψ₁ ψ₂ : IntModalFormula P}, ψ₁.or ψ₂ ∈ M → ψ₁ ∈ M ∨ ψ₂ ∈ M :=
      fun {ψ₁ ψ₂} hor ↦ by
    by_contra hnotM; rw [not_or] at hnotM
    obtain ⟨L₁, hL₁, h₁⟩ := hp hnotM.1; obtain ⟨L₂, hL₂, h₂⟩ := hp hnotM.2
    refine hmax.prop.2 ⟨L₁ ++ L₂, fun δ hδ ↦ (List.mem_append.mp hδ).elim (hL₁ δ) (hL₂ δ),
      or_elim (imp_trans (insert_iff.mp h₁) (disjList_append_left L₁ L₂))
        (imp_trans (insert_iff.mp h₂) (disjList_append_right L₁ L₂)) (.hyp hor)⟩
  exact ⟨⟨M, hclosed, hprime⟩, hΓM, fun δ hδ hδM ↦ hmax.prop.2 (CKPairDerives.of_mem hδM hδ)⟩
/-- Single-conclusion Lindenbaum corollary: if `¬ CKDerives Ax Γ φ`, then `Γ` extends to a
prime theory `T : PrimeTheory Ax` with `φ ∉ T`. -/
theorem exists_primeTheory_superset_not_derives (hnot : ¬ CKDerives Ax Γ φ) :
    ∃ T : PrimeTheory Ax, Γ ⊆ T.carrier ∧ φ ∉ T := by
  have hnp : ¬ CKPairDerives Ax Γ {φ} := by rw [CKPairDerives.singleton_iff]; exact hnot
  obtain ⟨T, hΓT, hdisj⟩ := exists_primeTheory_superset_not_pairDerives hnp
  exact ⟨T, hΓT, hdisj φ rfl⟩
end CKDerives

namespace PrimeTheory
variable {P : Type u} {Ax : Set (IntModalFormula P)}
/-- Canonical implication characterization: `φ.imp ψ ∉ T` iff some extension `T' ≥ T` contains `φ`
and omits `ψ`. -/
theorem not_imp_mem_iff_exists_primeTheory (T : PrimeTheory Ax) (φ ψ : IntModalFormula P) :
    φ.imp ψ ∉ T ↔ ∃ T' : PrimeTheory Ax, T.carrier ⊆ T'.carrier ∧ φ ∈ T' ∧ ψ ∉ T' := by
  refine ⟨fun hnot ↦ ?_, fun ⟨T', hsub, hφ, hψ⟩ himp ↦ hψ (T'.mp_mem (hsub himp) hφ)⟩
  have hnd : ¬ CKDerives Ax (insert φ T.carrier) ψ := fun hder ↦
    hnot (T.closed (CKDerives.insert_iff.mp hder))
  obtain ⟨T', hsub, hψ⟩ := CKDerives.exists_primeTheory_superset_not_derives hnd
  exact ⟨T', (Set.subset_insert φ T.carrier).trans hsub, hsub (Set.mem_insert φ T.carrier), hψ⟩
/-- `PrimeTheory (∅ : Set (IntModalFormula P))` is nontrivial (`∃ T ≠ topTheory ∅`). -/
instance instNontrivialEmpty : Nontrivial (PrimeTheory (∅ : Set (IntModalFormula P))) := by
  obtain ⟨T, _, hbot⟩ := CKDerives.exists_primeTheory_superset_not_derives
    (CKDerives.not_derives_empty_bot (P := P))
  exact ⟨⟨T, topTheory ∅, fun h ↦ hbot (h ▸ mem_topTheory .bot)⟩⟩
end PrimeTheory

end PaperLib.IntuitionisticModal
