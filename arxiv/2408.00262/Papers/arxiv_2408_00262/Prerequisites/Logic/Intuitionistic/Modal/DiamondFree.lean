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

import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic

/-!
# Diamond-Free Fragments and Conservativity over $\mathsf{CK}_{\Box}$

Axiomatic extensions $\mathsf{CK}_{\Box} \oplus \mathrm{Ax}_{\Box}$ of the box-only intuitionistic
modal calculus (`CKBoxExtDerives`), inclusion and coincidence of diamond-free fragments
(`IntModalFormula.DiamondFreeFragmentSub`, `IntModalFormula.SameDiamondFreeFragment`), conservative
extensions over $\mathsf{CK}_{\Box}$ (`IntModalFormula.IsConservativeOverCKBox`), equivalence of
consecution-level and theorem-level agreement on $\mathcal{L}_{\Box}(P)$, and finite
axiomatizability of diamond-free fragments (`IntModalFormula.HasFinAxiomatizableBoxFragment`) under
standard Lean axioms.

## Main definitions

- `PaperLib.IntuitionisticModal.IntBoxFormula.substClosure`,
  `PaperLib.IntuitionisticModal.IntBoxFormula.IsSubstClosed`.
- `PaperLib.IntuitionisticModal.CKBoxExtDerives`.
- `PaperLib.IntuitionisticModal.IntModalFormula.DiamondFreeFragmentSub`,
  `PaperLib.IntuitionisticModal.IntModalFormula.SameDiamondFreeFragment`,
  `PaperLib.IntuitionisticModal.IntModalFormula.IsConservativeOverCKBox`,
  `PaperLib.IntuitionisticModal.IntModalFormula.HasFinAxiomatizableBoxFragment`.

## Main results

- `PaperLib.IntuitionisticModal.IntBoxFormula.toIntModalFormula_mem_substClosure`,
  `PaperLib.IntuitionisticModal.IntBoxFormula.isSubstClosed_substClosure`.
- `PaperLib.IntuitionisticModal.CKBoxExtDerives.iff_exists_finset_subset`,
  `PaperLib.IntuitionisticModal.CKBoxExtDerives.insert_iff`,
  `PaperLib.IntuitionisticModal.CKBoxExtDerives.empty_iff`,
  `PaperLib.IntuitionisticModal.CKBoxExtDerives.toIntModalFormula`.
- `PaperLib.IntuitionisticModal.IntModalFormula.diamondFreeFragmentSub_iff_empty`,
  `PaperLib.IntuitionisticModal.IntModalFormula.sameDiamondFreeFragment_iff_empty`,
  `PaperLib.IntuitionisticModal.IntModalFormula.isConservativeOverCKBox_iff_empty`,
  `PaperLib.IntuitionisticModal.IntModalFormula.isConservativeOverCKBox_empty`,
  `PaperLib.IntuitionisticModal.IntModalFormula.IsConservativeOverCKBox.mono`, and
  `IntModalFormula.IsConservativeOverCKBox.hasFinAxiomatizableBoxFragment`
  (in `PaperLib.IntuitionisticModal`).

## References

- H. Ono, *On Some Intuitionistic Modal Logics*, Publ. RIMS **13** (1977), 687–722,
  `doi:10.2977/prims/1195189604`.
- J. M. Font, *Modality and possibility in some intuitionistic modal logics*, Notre Dame J. Formal
  Logic **27** (1986), 533–546, `doi:10.1305/ndjfl/1093636766`.
- D. Wijesekera, *Constructive modal logics I*, Ann. Pure Appl. Logic **50** (1990), 271–301,
  `doi:10.1016/0168-0072(90)90059-b`.
- F. Wolter and M. Zakharyaschev, *Intuitionistic Modal Logic*, in *Logic at Work*, Springer, 1999,
  pp. 227–238, `doi:10.1007/978-94-017-2109-7_17`.
-/

public section

universe u

namespace PaperLib.IntuitionisticModal

namespace IntBoxFormula
variable {P : Type u}

/-- Substitution closure of a set of box-only formulas `AxBox : Set (IntBoxFormula P)`. -/
@[expose] def substClosure (AxBox : Set (IntBoxFormula P)) : Set (IntBoxFormula P) :=
  {ψ | ∃ α ∈ AxBox, ∃ σ : P → IntBoxFormula P, α.bind σ = ψ}

/-- Definitional unfolding of `IntBoxFormula.substClosure`. -/
lemma substClosure_def (AxBox : Set (IntBoxFormula P)) :
    substClosure AxBox = {ψ | ∃ α ∈ AxBox, ∃ σ : P → IntBoxFormula P, α.bind σ = ψ} := by
  rfl

/-- Membership characterization for `IntBoxFormula.substClosure`. -/
@[grind =] lemma mem_substClosure_iff {AxBox : Set (IntBoxFormula P)} {ψ : IntBoxFormula P} :
    ψ ∈ substClosure AxBox ↔ ∃ α ∈ AxBox, ∃ σ : P → IntBoxFormula P, α.bind σ = ψ := by
  rfl

/-- Every set of box-only formulas is contained in its substitution closure. -/
theorem subset_substClosure (AxBox : Set (IntBoxFormula P)) : AxBox ⊆ substClosure AxBox :=
  fun α hα ↦ ⟨α, hα, var, bind_pure α⟩

/-- Monotonicity of `IntBoxFormula.substClosure`. -/
theorem substClosure_mono {Ax₁ Ax₂ : Set (IntBoxFormula P)} (h : Ax₁ ⊆ Ax₂) :
    substClosure Ax₁ ⊆ substClosure Ax₂ :=
  fun _ ⟨α, hα, σ, hEq⟩ ↦ ⟨α, h hα, σ, hEq⟩

/-- The substitution closure of `∅` is `∅`. -/
@[simp, grind =] theorem substClosure_empty :
    substClosure (∅ : Set (IntBoxFormula P)) = ∅ := by
  ext; simp [mem_substClosure_iff]

/-- Predicate stating that `AxBox : Set (IntBoxFormula P)` is closed under substitution. -/
@[expose] def IsSubstClosed (AxBox : Set (IntBoxFormula P)) : Prop :=
  ∀ φ ∈ AxBox, ∀ σ : P → IntBoxFormula P, φ.bind σ ∈ AxBox

/-- Characterization of `IntBoxFormula.IsSubstClosed`. -/
@[grind =] theorem isSubstClosed_iff {AxBox : Set (IntBoxFormula P)} :
    IsSubstClosed AxBox ↔ ∀ φ ∈ AxBox, ∀ σ : P → IntBoxFormula P, φ.bind σ ∈ AxBox := by
  rfl

/-- `IntBoxFormula.substClosure AxBox` is always closed under substitution. -/
theorem isSubstClosed_substClosure (AxBox : Set (IntBoxFormula P)) :
    IsSubstClosed (substClosure AxBox) := by
  rintro _ ⟨α, hα, τ, rfl⟩ σ
  exact ⟨α, hα, fun p ↦ (τ p).bind σ, (bind_bind σ τ α).symm⟩

/-- `toIntModalFormula` maps `IntBoxFormula.substClosure AxBox` into
`IntModalFormula.substClosure (toIntModalFormula '' AxBox)`. -/
theorem toIntModalFormula_mem_substClosure {AxBox : Set (IntBoxFormula P)} {ψ : IntBoxFormula P}
    (h : ψ ∈ substClosure AxBox) :
    ψ.toIntModalFormula ∈ IntModalFormula.substClosure (toIntModalFormula '' AxBox) := by
  rcases h with ⟨α, hα, σ, rfl⟩
  exact ⟨α.toIntModalFormula, Set.mem_image_of_mem _ hα, fun p ↦ (σ p).toIntModalFormula,
    toIntModalFormula_bind σ α⟩

end IntBoxFormula

/-- Generalized Hilbert calculus $\mathsf{CK}_{\Box} \oplus \mathrm{Ax}_{\Box}$ extending
$\mathsf{CK}_{\Box}$ by all substitution instances of `AxBox : Set (IntBoxFormula P)`. -/
inductive CKBoxExtDerives {P : Type u} (AxBox : Set (IntBoxFormula P)) :
    Set (IntBoxFormula P) → IntBoxFormula P → Prop where
  /-- Hypothesis rule `φ ∈ Γ`. -/
  | hyp {Γ : Set (IntBoxFormula P)} {φ : IntBoxFormula P} : φ ∈ Γ → CKBoxExtDerives AxBox Γ φ
  /-- Modus ponens. -/
  | mp {Γ : Set (IntBoxFormula P)} {φ ψ : IntBoxFormula P} :
      CKBoxExtDerives AxBox Γ (φ.imp ψ) → CKBoxExtDerives AxBox Γ φ → CKBoxExtDerives AxBox Γ ψ
  /-- Intuitionistic axiom `φ → (ψ → φ)`. -/
  | axI1 {Γ : Set (IntBoxFormula P)} (φ ψ : IntBoxFormula P) :
      CKBoxExtDerives AxBox Γ (φ.imp (ψ.imp φ))
  /-- Intuitionistic axiom `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | axI2 {Γ : Set (IntBoxFormula P)} (φ ψ χ : IntBoxFormula P) :
      CKBoxExtDerives AxBox Γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Conjunction left projection `(φ ∧ ψ) → φ`. -/
  | axC1 {Γ : Set (IntBoxFormula P)} (φ ψ : IntBoxFormula P) :
      CKBoxExtDerives AxBox Γ ((φ.and ψ).imp φ)
  /-- Conjunction right projection `(φ ∧ ψ) → ψ`. -/
  | axC2 {Γ : Set (IntBoxFormula P)} (φ ψ : IntBoxFormula P) :
      CKBoxExtDerives AxBox Γ ((φ.and ψ).imp ψ)
  /-- Conjunction pairing `φ → (ψ → (φ ∧ ψ))`. -/
  | axC3 {Γ : Set (IntBoxFormula P)} (φ ψ : IntBoxFormula P) :
      CKBoxExtDerives AxBox Γ (φ.imp (ψ.imp (φ.and ψ)))
  /-- Disjunction left injection `φ → (φ ∨ ψ)`. -/
  | axD1 {Γ : Set (IntBoxFormula P)} (φ ψ : IntBoxFormula P) :
      CKBoxExtDerives AxBox Γ (φ.imp (φ.or ψ))
  /-- Disjunction right injection `ψ → (φ ∨ ψ)`. -/
  | axD2 {Γ : Set (IntBoxFormula P)} (φ ψ : IntBoxFormula P) :
      CKBoxExtDerives AxBox Γ (ψ.imp (φ.or ψ))
  /-- Disjunction case analysis `(φ → χ) → ((ψ → χ) → ((φ ∨ ψ) → χ))`. -/
  | axD3 {Γ : Set (IntBoxFormula P)} (φ ψ χ : IntBoxFormula P) :
      CKBoxExtDerives AxBox Γ ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  /-- Ex falso quodlibet `⊥ → φ`. -/
  | axEFQ {Γ : Set (IntBoxFormula P)} (φ : IntBoxFormula P) :
      CKBoxExtDerives AxBox Γ (IntBoxFormula.bot.imp φ)
  /-- Box distribution `□(φ → ψ) → (□φ → □ψ)`. -/
  | axKb {Γ : Set (IntBoxFormula P)} (φ ψ : IntBoxFormula P) :
      CKBoxExtDerives AxBox Γ ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  /-- External box-only axiom instance `φ ∈ IntBoxFormula.substClosure AxBox`. -/
  | axExt {Γ : Set (IntBoxFormula P)} {φ : IntBoxFormula P} :
      φ ∈ IntBoxFormula.substClosure AxBox → CKBoxExtDerives AxBox Γ φ
  /-- Necessitation rule: `∅ ⊢ φ` implies `Γ ⊢ □φ`. -/
  | nec {Γ : Set (IntBoxFormula P)} {φ : IntBoxFormula P} :
      CKBoxExtDerives AxBox ∅ φ → CKBoxExtDerives AxBox Γ φ.box

namespace CKBoxExtDerives
variable {P : Type u} {AxBox Ax₁ Ax₂ : Set (IntBoxFormula P)}
variable {Γ Δ : Set (IntBoxFormula P)} {φ ψ : IntBoxFormula P}

/-- Cut (compositionality) for `CKBoxExtDerives`. -/
theorem of_forall_derives (hΔ : CKBoxExtDerives AxBox Δ φ)
    (hΓ : ∀ θ ∈ Δ, CKBoxExtDerives AxBox Γ θ) : CKBoxExtDerives AxBox Γ φ := by
  induction hΔ with
  | hyp hm => exact hΓ _ hm | mp _ _ ih₁ ih₂ => exact .mp (ih₁ hΓ) (ih₂ hΓ)
  | axExt h => exact .axExt h | nec h => exact .nec h
  | _ =>
    first
    | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ | exact .axC3 _ _
    | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _

/-- Weakening under context inclusion `Γ ⊆ Δ`. -/
theorem mono (hsub : Γ ⊆ Δ) (h : CKBoxExtDerives AxBox Γ φ) : CKBoxExtDerives AxBox Δ φ :=
  h.of_forall_derives fun _ hm ↦ .hyp (hsub hm)

/-- Monotonicity under axiom-set inclusion `Ax₁ ⊆ Ax₂`. -/
theorem mono_ax (hax : Ax₁ ⊆ Ax₂) (h : CKBoxExtDerives Ax₁ Γ φ) : CKBoxExtDerives Ax₂ Γ φ := by
  induction h with
  | hyp hm => exact .hyp hm | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axExt h => exact .axExt (IntBoxFormula.substClosure_mono hax h) | nec _ ih => exact .nec ih
  | _ =>
    first
    | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ | exact .axC3 _ _
    | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _

/-- Syntactic compactness (finitariness) of `CKBoxExtDerives`. -/
theorem iff_exists_finset_subset : CKBoxExtDerives AxBox Γ φ ↔
    ∃ Γ₀ : Finset (IntBoxFormula P),
      (↑Γ₀ : Set (IntBoxFormula P)) ⊆ Γ ∧ CKBoxExtDerives AxBox (↑Γ₀) φ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨_, hsub, h₀⟩ ↦ h₀.mono hsub⟩
  induction h with
  | @hyp _ θ hm =>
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
      | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _⟩

/-- Reflexivity of implication in `CKBoxExtDerives`. -/
theorem imp_self (φ : IntBoxFormula P) : CKBoxExtDerives AxBox Γ (φ.imp φ) :=
  .mp (.mp (.axI2 φ (φ.imp φ) φ) (.axI1 φ (φ.imp φ))) (.axI1 φ φ)

/-- Deduction–Detachment Theorem for `CKBoxExtDerives`. -/
theorem insert_iff : CKBoxExtDerives AxBox (insert φ Γ) ψ ↔ CKBoxExtDerives AxBox Γ (φ.imp ψ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ))⟩
  have hgen : ∀ Θ ψ, CKBoxExtDerives AxBox Θ ψ → ∀ Γ, Θ = insert φ Γ →
      CKBoxExtDerives AxBox Γ (φ.imp ψ) := by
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
        | exact .axEFQ _ | exact .axKb _ _)
  exact hgen (insert φ Γ) ψ h Γ rfl

/-- At `AxBox = ∅`, `CKBoxExtDerives ∅` coincides with `CKBoxDerives`. -/
@[simp, grind =] theorem empty_iff :
    CKBoxExtDerives (∅ : Set (IntBoxFormula P)) Γ φ ↔ CKBoxDerives Γ φ := by
  constructor <;> intro h
  · induction h with
    | hyp hm => exact .hyp hm | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂ | nec _ ih => exact .nec ih
    | axExt h => simp at h
    | _ =>
      first
      | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ | exact .axC3 _ _
      | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _
  · induction h with
    | hyp hm => exact .hyp hm | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂ | nec _ ih => exact .nec ih
    | _ =>
      first
      | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ | exact .axC3 _ _
      | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _

/-- Canonical embedding translates `CKBoxExtDerives AxBox` into
`CKDerives (toIntModalFormula '' AxBox)`. -/
theorem toIntModalFormula (h : CKBoxExtDerives AxBox Γ φ) :
    CKDerives (IntBoxFormula.toIntModalFormula '' AxBox) (IntBoxFormula.toIntModalFormula '' Γ)
      φ.toIntModalFormula := by
  induction h with
  | hyp hm => exact .hyp (Set.mem_image_of_mem _ hm) | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axExt h => exact .axExt (IntBoxFormula.toIntModalFormula_mem_substClosure h)
  | nec _ ih => rw [Set.image_empty] at ih; exact .nec ih
  | _ =>
    first
    | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ | exact .axC3 _ _
    | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _ | exact .axKb _ _

end CKBoxExtDerives

namespace IntModalFormula
section DiamondFreeFragments
variable {P : Type u}

private lemma ckDerives_finset_to_empty {Ax₁ Ax₂ : Set (IntModalFormula P)}
    (hemp : ∀ φ : IntBoxFormula P,
      CKDerives Ax₁ ∅ φ.toIntModalFormula → CKDerives Ax₂ ∅ φ.toIntModalFormula)
    (G : Finset (IntBoxFormula P)) :
    ∀ φ : IntBoxFormula P,
      CKDerives Ax₁ (IntBoxFormula.toIntModalFormula '' (↑G : Set (IntBoxFormula P)))
        φ.toIntModalFormula →
      CKDerives Ax₂ (IntBoxFormula.toIntModalFormula '' (↑G : Set (IntBoxFormula P)))
        φ.toIntModalFormula := by
  classical
  induction G using Finset.induction with
  | empty =>
    intro φ hder
    simpa using hemp φ (by simpa using hder)
  | @insert ψ G _ ih =>
    intro φ hder
    rw [Finset.coe_insert, Set.image_insert_eq, CKDerives.insert_iff,
      ← IntBoxFormula.toIntModalFormula_imp] at hder ⊢
    exact ih (ψ.imp φ) hder

/-- Inclusion of diamond-free fragments: every diamond-free consecution derivable in
$\mathsf{CK} \oplus \mathrm{Ax}_1$ is derivable in $\mathsf{CK} \oplus \mathrm{Ax}_2$. -/
@[expose] def DiamondFreeFragmentSub (Ax₁ Ax₂ : Set (IntModalFormula P)) : Prop :=
  ∀ (Γ : Set (IntBoxFormula P)) (φ : IntBoxFormula P),
    CKDerives Ax₁ (IntBoxFormula.toIntModalFormula '' Γ) φ.toIntModalFormula →
      CKDerives Ax₂ (IntBoxFormula.toIntModalFormula '' Γ) φ.toIntModalFormula

/-- Characterization of `IntModalFormula.DiamondFreeFragmentSub`. -/
@[grind =] theorem diamondFreeFragmentSub_iff {Ax₁ Ax₂ : Set (IntModalFormula P)} :
    DiamondFreeFragmentSub Ax₁ Ax₂ ↔
      ∀ (Γ : Set (IntBoxFormula P)) (φ : IntBoxFormula P),
        CKDerives Ax₁ (IntBoxFormula.toIntModalFormula '' Γ) φ.toIntModalFormula →
          CKDerives Ax₂ (IntBoxFormula.toIntModalFormula '' Γ) φ.toIntModalFormula := by
  rfl

/-- Inclusion of diamond-free fragments on arbitrary consecutions is equivalent to inclusion on
empty-context diamond-free theorems. -/
theorem diamondFreeFragmentSub_iff_empty {Ax₁ Ax₂ : Set (IntModalFormula P)} :
    DiamondFreeFragmentSub Ax₁ Ax₂ ↔
      ∀ φ : IntBoxFormula P,
        CKDerives Ax₁ ∅ φ.toIntModalFormula → CKDerives Ax₂ ∅ φ.toIntModalFormula := by
  classical
  refine ⟨fun h φ hφ ↦ by simpa using h ∅ φ (by simpa using hφ), fun hemp Γ φ hder ↦ ?_⟩
  obtain ⟨F, hFsub, hFder⟩ := CKDerives.iff_exists_finset_subset.mp hder
  have hex : ∀ (F₀ : Finset (IntModalFormula P)),
      (↑F₀ : Set (IntModalFormula P)) ⊆ IntBoxFormula.toIntModalFormula '' Γ →
      ∃ G : Finset (IntBoxFormula P), (↑G : Set (IntBoxFormula P)) ⊆ Γ ∧
        (↑F₀ : Set (IntModalFormula P)) ⊆ IntBoxFormula.toIntModalFormula '' (↑G) := by
    intro F₀; induction F₀ using Finset.induction with
    | empty => exact fun _ ↦ ⟨∅, by simp, by simp⟩
    | @insert θ F₀ _ ih =>
      intro hsub
      rw [Finset.coe_insert, Set.insert_subset_iff] at hsub
      obtain ⟨ψ, hψΓ, rfl⟩ := hsub.1
      obtain ⟨G, hGΓ, hFG⟩ := ih hsub.2
      refine ⟨insert ψ G, ?_, ?_⟩
      · rw [Finset.coe_insert]; exact Set.insert_subset hψΓ hGΓ
      · rw [Finset.coe_insert, Finset.coe_insert, Set.image_insert_eq]
        exact Set.insert_subset_insert hFG
  obtain ⟨G, hGΓ, hFG⟩ := hex F hFsub
  exact (ckDerives_finset_to_empty hemp G φ (hFder.mono hFG)).mono (Set.image_mono hGΓ)

/-- Monotonicity of `DiamondFreeFragmentSub` from `Ax₁ ⊆ Ax₂`. -/
theorem DiamondFreeFragmentSub.of_subset {Ax₁ Ax₂ : Set (IntModalFormula P)} (h : Ax₁ ⊆ Ax₂) :
    DiamondFreeFragmentSub Ax₁ Ax₂ :=
  fun _ _ hder ↦ hder.mono_ax h

/-- Coincidence of the diamond-free fragments of $\mathsf{CK} \oplus \mathrm{Ax}_1$ and
$\mathsf{CK} \oplus \mathrm{Ax}_2$. -/
@[expose] def SameDiamondFreeFragment (Ax₁ Ax₂ : Set (IntModalFormula P)) : Prop :=
  ∀ (Γ : Set (IntBoxFormula P)) (φ : IntBoxFormula P),
    CKDerives Ax₁ (IntBoxFormula.toIntModalFormula '' Γ) φ.toIntModalFormula ↔
      CKDerives Ax₂ (IntBoxFormula.toIntModalFormula '' Γ) φ.toIntModalFormula

/-- Characterization of `IntModalFormula.SameDiamondFreeFragment`. -/
@[grind =] theorem sameDiamondFreeFragment_iff {Ax₁ Ax₂ : Set (IntModalFormula P)} :
    SameDiamondFreeFragment Ax₁ Ax₂ ↔
      ∀ (Γ : Set (IntBoxFormula P)) (φ : IntBoxFormula P),
        CKDerives Ax₁ (IntBoxFormula.toIntModalFormula '' Γ) φ.toIntModalFormula ↔
          CKDerives Ax₂ (IntBoxFormula.toIntModalFormula '' Γ) φ.toIntModalFormula := by
  rfl

/-- `SameDiamondFreeFragment` decomposes as mutual `DiamondFreeFragmentSub` inclusion. -/
theorem sameDiamondFreeFragment_iff_sub_and_sub {Ax₁ Ax₂ : Set (IntModalFormula P)} :
    SameDiamondFreeFragment Ax₁ Ax₂ ↔
      DiamondFreeFragmentSub Ax₁ Ax₂ ∧ DiamondFreeFragmentSub Ax₂ Ax₁ :=
  ⟨fun h ↦ ⟨fun Γ φ ↦ (h Γ φ).mp, fun Γ φ ↦ (h Γ φ).mpr⟩,
   fun ⟨h₁, h₂⟩ Γ φ ↦ ⟨h₁ Γ φ, h₂ Γ φ⟩⟩

/-- Coincidence of diamond-free fragments on arbitrary consecutions is equivalent to coincidence
on empty-context diamond-free theorems. -/
theorem sameDiamondFreeFragment_iff_empty {Ax₁ Ax₂ : Set (IntModalFormula P)} :
    SameDiamondFreeFragment Ax₁ Ax₂ ↔
      ∀ φ : IntBoxFormula P,
        CKDerives Ax₁ ∅ φ.toIntModalFormula ↔ CKDerives Ax₂ ∅ φ.toIntModalFormula := by
  rw [sameDiamondFreeFragment_iff_sub_and_sub, diamondFreeFragmentSub_iff_empty,
    diamondFreeFragmentSub_iff_empty]
  exact ⟨fun ⟨h₁, h₂⟩ φ ↦ ⟨h₁ φ, h₂ φ⟩, fun h ↦ ⟨fun φ ↦ (h φ).mp, fun φ ↦ (h φ).mpr⟩⟩

/-- Reflexivity of `SameDiamondFreeFragment`. -/
@[simp] theorem SameDiamondFreeFragment.refl (Ax : Set (IntModalFormula P)) :
    SameDiamondFreeFragment Ax Ax := fun _ _ ↦ Iff.rfl

/-- Symmetry of `SameDiamondFreeFragment`. -/
theorem SameDiamondFreeFragment.symm {Ax₁ Ax₂ : Set (IntModalFormula P)}
    (h : SameDiamondFreeFragment Ax₁ Ax₂) : SameDiamondFreeFragment Ax₂ Ax₁ :=
  fun Γ φ ↦ (h Γ φ).symm

/-- Transitivity of `SameDiamondFreeFragment`. -/
theorem SameDiamondFreeFragment.trans {Ax₁ Ax₂ Ax₃ : Set (IntModalFormula P)}
    (h₁₂ : SameDiamondFreeFragment Ax₁ Ax₂) (h₂₃ : SameDiamondFreeFragment Ax₂ Ax₃) :
    SameDiamondFreeFragment Ax₁ Ax₃ :=
  fun Γ φ ↦ (h₁₂ Γ φ).trans (h₂₃ Γ φ)

/-- Predicate stating that $\mathsf{CK} \oplus \mathrm{Ax}$ is a conservative extension of
$\mathsf{CK}_{\Box}$ (its diamond-free fragment coincides with $\mathsf{CK}_{\Box}$). -/
@[expose] def IsConservativeOverCKBox (Ax : Set (IntModalFormula P)) : Prop :=
  ∀ (Γ : Set (IntBoxFormula P)) (φ : IntBoxFormula P),
    CKDerives Ax (IntBoxFormula.toIntModalFormula '' Γ) φ.toIntModalFormula ↔ CKBoxDerives Γ φ

/-- Characterization of `IntModalFormula.IsConservativeOverCKBox`. -/
@[grind =] theorem isConservativeOverCKBox_iff {Ax : Set (IntModalFormula P)} :
    IsConservativeOverCKBox Ax ↔
      ∀ (Γ : Set (IntBoxFormula P)) (φ : IntBoxFormula P),
        CKDerives Ax (IntBoxFormula.toIntModalFormula '' Γ) φ.toIntModalFormula ↔
          CKBoxDerives Γ φ := by
  rfl

/-- Conservativity over $\mathsf{CK}_{\Box}$ is equivalent to having the same diamond-free fragment
as $\mathsf{CK}$ (`Ax = ∅`). -/
theorem isConservativeOverCKBox_iff_sameDiamondFreeFragment_empty {Ax : Set (IntModalFormula P)} :
    IsConservativeOverCKBox Ax ↔ SameDiamondFreeFragment Ax ∅ := by
  simp only [isConservativeOverCKBox_iff, sameDiamondFreeFragment_iff,
    CKDerives.ckDerives_empty_toIntModalFormula_iff]

/-- Conservativity over $\mathsf{CK}_{\Box}$ is equivalent to empty-context conservativity on
diamond-free theorems. -/
theorem isConservativeOverCKBox_iff_empty {Ax : Set (IntModalFormula P)} :
    IsConservativeOverCKBox Ax ↔
      ∀ φ : IntBoxFormula P, CKDerives Ax ∅ φ.toIntModalFormula ↔ CKBoxDerives ∅ φ := by
  rw [isConservativeOverCKBox_iff_sameDiamondFreeFragment_empty, sameDiamondFreeFragment_iff_empty]
  refine forall_congr' fun φ ↦ ?_
  have h := CKDerives.ckDerives_empty_toIntModalFormula_iff (Γ := (∅ : Set (IntBoxFormula P)))
    (φ := φ)
  rw [Set.image_empty] at h
  exact iff_congr Iff.rfl h

/-- Base constructive modal logic $\mathsf{CK}$ (`Ax = ∅`) is conservative over
$\mathsf{CK}_{\Box}$. -/
@[simp, grind .] theorem isConservativeOverCKBox_empty :
    IsConservativeOverCKBox (∅ : Set (IntModalFormula P)) :=
  fun _ _ ↦ CKDerives.ckDerives_empty_toIntModalFormula_iff

/-- Any sublogic of a conservative extension over $\mathsf{CK}_{\Box}$ is also conservative over
$\mathsf{CK}_{\Box}$. -/
theorem IsConservativeOverCKBox.mono {Ax₁ Ax₂ : Set (IntModalFormula P)} (hsub : Ax₁ ⊆ Ax₂)
    (h₂ : IsConservativeOverCKBox Ax₂) : IsConservativeOverCKBox Ax₁ :=
  fun Γ φ ↦ ⟨fun h ↦ (h₂ Γ φ).mp (h.mono_ax hsub),
    fun h ↦ (CKDerives.toIntModalFormula_ckBoxDerives h).mono_ax (Set.empty_subset Ax₁)⟩

/-- Predicate stating that the diamond-free fragment of $\mathsf{CK} \oplus \mathrm{Ax}$ is
finitely axiomatizable as an axiomatic extension $\mathsf{CK}_{\Box} \oplus \mathrm{Ax}_0$ over
$\mathsf{CK}_{\Box}$. -/
@[expose] def HasFinAxiomatizableBoxFragment (Ax : Set (IntModalFormula P)) : Prop :=
  ∃ Ax₀ : Finset (IntBoxFormula P),
    ∀ (Γ : Set (IntBoxFormula P)) (φ : IntBoxFormula P),
      CKDerives Ax (IntBoxFormula.toIntModalFormula '' Γ) φ.toIntModalFormula ↔
        CKBoxExtDerives (↑Ax₀) Γ φ

/-- Characterization of `IntModalFormula.HasFinAxiomatizableBoxFragment`. -/
@[grind =] theorem hasFinAxiomatizableBoxFragment_iff {Ax : Set (IntModalFormula P)} :
    HasFinAxiomatizableBoxFragment Ax ↔
      ∃ Ax₀ : Finset (IntBoxFormula P),
        ∀ (Γ : Set (IntBoxFormula P)) (φ : IntBoxFormula P),
          CKDerives Ax (IntBoxFormula.toIntModalFormula '' Γ) φ.toIntModalFormula ↔
            CKBoxExtDerives (↑Ax₀) Γ φ := by
  rfl

/-- Every conservative extension of $\mathsf{CK}_{\Box}$ has a finitely axiomatizable diamond-free
fragment (witnessed by `Ax₀ = ∅`). -/
theorem IsConservativeOverCKBox.hasFinAxiomatizableBoxFragment {Ax : Set (IntModalFormula P)}
    (h : IsConservativeOverCKBox Ax) : HasFinAxiomatizableBoxFragment Ax :=
  ⟨∅, fun Γ φ ↦ by simpa using h Γ φ⟩

end DiamondFreeFragments
end IntModalFormula

end PaperLib.IntuitionisticModal
