module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Mojtahedi, Konstantinos
   Papafilippou, "Projectivity meets Uniform Post-Interpolant: Classical and Intuitionistic
   Logic", arXiv:2403.19525, https://arxiv.org/abs/2403.19525. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19525.Prerequisites.Logic.Intuitionistic.BoundedBisimulation

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Parametric Language, Substitutions, Relative Projectivity, and Uniqueness of Projections

Foundational definitions and basic properties for parametric relative projectivity and unification
in intuitionistic and classical propositional logic over a disjoint sum `Var ⊕ Par` of variables
and parameters: propositional equivalence helpers, finite list/finset conjunctions and
disjunctions, the parametric sublanguage (`IsParametric`, `parSubset`), parameter-fixing
substitutions (`substLift`, `substApply`, `substId`, `substComp`) and Kripke pullbacks
(`kripkeSubst`), substitution-closed background theories and `par`-extensions
(`IsParamSubstClosed`, `ipcExt`, `cpcExt`), relative projectivity, unifiers, generality, and
unification types, uniqueness of projections, and the motivating `p ∧ x` witness.

## Main declarations

- `biimp_refl`, `biimp_symm`, `biimp_trans`, `biimp_top_iff`,
  `biimp_congr_and`, `biimp_congr_or`, `biimp_congr_imp`, `biimp_congr_biimp`,
  `biimp_bind_of_forall_biimp`: propositional equivalence calculus helpers.
- `bigAndList`, `bigOrList`, `bigAndFinset`, `bigOrFinset`: finite conjunctions and disjunctions
  with provability, Kripke forcing/validity, depth, substitution, and parametricity APIs.
- `varAtom`, `parAtom`, `parAtomSet`, `IsParametric`, `parSubset`: two-sorted parametric language.
- `substLift`, `substApply`, `substId`, `substComp`, `kripkeSubst`,
  `kripkeSubst_substComp_forces_iff`, `kripkeSubst_isEquivOn_parAtomSet`: parametric substitutions
  and their contravariant Kripke pullback action.
- `IsParamSubstClosed`, `ipcExt`, `cpcExt`, `isParamSubstClosed_empty`,
  `isParamSubstClosed_dneSet`, `isParamSubstClosed_insert_of_isParametric`,
  `intProvable_ipcExt_iff`, `intProvable_cpcExt_iff`, `intProvable_dneSet_iff`:
  substitution-closed theories and parameter extensions.
- `MoreGeneral`, `IsAIdentity`, `IsEFier`, `IsGammaFier`, `IsUnifier`, `IsParametrifier`,
  `IsProjectiveEFier`, `IsProjectiveGammaFier`, `IsEProjective`, `IsGammaProjective`,
  `IsParProjective`, `IsProjective`, `IsCompleteUnifierSet`, `HasUnitaryUnification`,
  `HasFinitaryUnification`: relative projectivity and unification types.
- `projection_unique`, `projection_unique_ipc`, `projection_unique_cpc`: uniqueness of projections
  modulo provable equivalence.
- `isEProjective_parAtom_and_varAtom`, `not_exists_isUnifier_parAtom_and_varAtom_cpc`,
  `not_exists_isUnifier_parAtom_and_varAtom_ipc`, `parAtom_and_varAtom_witness`: motivating
  example `p ∧ x`.

## Source correspondence

- `aiml.tex` (`arXiv:2403.19525v2`):
  - Section 2 (`aiml.tex:1673–1785`, Language, Kripke models, Substitutions, Relative
    projectivity): `varAtom`, `parAtom`, `parAtomSet`, `IsParametric`, `parSubset`, `substLift`,
    `substApply`, `substId`, `substComp`, `kripkeSubst`, `IsParamSubstClosed`, `ipcExt`, `cpcExt`,
    `MoreGeneral`, `IsAIdentity`, `IsEFier`, `IsGammaFier`, `IsUnifier`, `IsParametrifier`,
    `IsProjectiveEFier`, `IsProjectiveGammaFier`, `IsEProjective`, `IsGammaProjective`,
    `IsParProjective`, `IsProjective`, `IsCompleteUnifierSet`, `HasUnitaryUnification`,
    `HasFinitaryUnification`.
  - Lemma 1 (`aiml.tex:1787–1801`): `projection_unique`, `projection_unique_ipc`,
    `projection_unique_cpc`.
-/

public section

universe u v w

namespace Papers.arxiv_2403_19525

open IntFormula

/-! ### Propositional Equivalence Helpers -/

section PropositionalHelpers
variable {P Q : Type u} {Γ : Set (IntFormula P)}

/-- Reflexivity of provable bi-implication: `Γ ⊢_IPC φ ↔ φ`. -/
theorem biimp_refl (φ : IntFormula P) : IntProvable Γ (φ.biimp φ) :=
  IntLindenbaum.mk_eq_mk_iff.mp rfl

/-- Symmetry of provable bi-implication. -/
theorem biimp_symm {φ ψ : IntFormula P} (h : IntProvable Γ (φ.biimp ψ)) :
    IntProvable Γ (ψ.biimp φ) :=
  IntLindenbaum.mk_eq_mk_iff.mp (IntLindenbaum.mk_eq_mk_iff.mpr h).symm

/-- Transitivity of provable bi-implication. -/
theorem biimp_trans {φ ψ χ : IntFormula P} (h₁ : IntProvable Γ (φ.biimp ψ))
    (h₂ : IntProvable Γ (ψ.biimp χ)) : IntProvable Γ (φ.biimp χ) :=
  IntLindenbaum.mk_eq_mk_iff.mp
    ((IntLindenbaum.mk_eq_mk_iff.mpr h₁).trans (IntLindenbaum.mk_eq_mk_iff.mpr h₂))

/-- Introduction rule for provable bi-implication from mutual provable implications. -/
theorem biimp_of_imp_of_imp {φ ψ : IntFormula P} (h₁ : IntProvable Γ (φ.imp ψ))
    (h₂ : IntProvable Γ (ψ.imp φ)) : IntProvable Γ (φ.biimp ψ) :=
  .and_intro h₁ h₂

/-- Characterization of provable bi-implication as a pair of provable implications. -/
theorem biimp_iff_imp_and_imp {φ ψ : IntFormula P} :
    IntProvable Γ (φ.biimp ψ) ↔ IntProvable Γ (φ.imp ψ) ∧ IntProvable Γ (ψ.imp φ) :=
  ⟨fun h ↦ ⟨h.and_elim_left, h.and_elim_right⟩, fun ⟨h₁, h₂⟩ ↦ .and_intro h₁ h₂⟩

/-- Left-to-right modus ponens along a provable bi-implication. -/
theorem mp_of_biimp_left {φ ψ : IntFormula P} (h : IntProvable Γ (φ.biimp ψ))
    (hφ : IntProvable Γ φ) : IntProvable Γ ψ :=
  .mp h.and_elim_left hφ

/-- Right-to-left modus ponens along a provable bi-implication. -/
theorem mp_of_biimp_right {φ ψ : IntFormula P} (h : IntProvable Γ (φ.biimp ψ))
    (hψ : IntProvable Γ ψ) : IntProvable Γ φ :=
  .mp h.and_elim_right hψ

/-- Provable equivalence with verum `⊤` coincides with provability. -/
theorem biimp_top_iff {φ : IntFormula P} :
    IntProvable Γ (φ.biimp .top) ↔ IntProvable Γ φ := by
  rw [← IntLindenbaum.mk_eq_mk_iff, IntLindenbaum.mk_top, IntLindenbaum.mk_eq_top_iff]

/-- Congruence of conjunction under provable bi-implication. -/
theorem biimp_congr_and {φ₁ ψ₁ φ₂ ψ₂ : IntFormula P} (h₁ : IntProvable Γ (φ₁.biimp ψ₁))
    (h₂ : IntProvable Γ (φ₂.biimp ψ₂)) :
    IntProvable Γ ((φ₁.and φ₂).biimp (ψ₁.and ψ₂)) := by
  rw [← IntLindenbaum.mk_eq_mk_iff] at h₁ h₂ ⊢
  rw [IntLindenbaum.mk_inf, IntLindenbaum.mk_inf, h₁, h₂]

/-- Congruence of disjunction under provable bi-implication. -/
theorem biimp_congr_or {φ₁ ψ₁ φ₂ ψ₂ : IntFormula P} (h₁ : IntProvable Γ (φ₁.biimp ψ₁))
    (h₂ : IntProvable Γ (φ₂.biimp ψ₂)) :
    IntProvable Γ ((φ₁.or φ₂).biimp (ψ₁.or ψ₂)) := by
  rw [← IntLindenbaum.mk_eq_mk_iff] at h₁ h₂ ⊢
  rw [IntLindenbaum.mk_sup, IntLindenbaum.mk_sup, h₁, h₂]

/-- Congruence of implication under provable bi-implication. -/
theorem biimp_congr_imp {φ₁ ψ₁ φ₂ ψ₂ : IntFormula P} (h₁ : IntProvable Γ (φ₁.biimp ψ₁))
    (h₂ : IntProvable Γ (φ₂.biimp ψ₂)) :
    IntProvable Γ ((φ₁.imp φ₂).biimp (ψ₁.imp ψ₂)) := by
  rw [← IntLindenbaum.mk_eq_mk_iff] at h₁ h₂ ⊢
  rw [IntLindenbaum.mk_himp, IntLindenbaum.mk_himp, h₁, h₂]

/-- Congruence of negation under provable bi-implication. -/
theorem biimp_congr_neg {φ ψ : IntFormula P} (h : IntProvable Γ (φ.biimp ψ)) :
    IntProvable Γ (φ.neg.biimp ψ.neg) :=
  biimp_congr_imp h (biimp_refl .bot)

/-- Congruence of bi-implication under provable bi-implication. -/
theorem biimp_congr_biimp {φ₁ ψ₁ φ₂ ψ₂ : IntFormula P} (h₁ : IntProvable Γ (φ₁.biimp ψ₁))
    (h₂ : IntProvable Γ (φ₂.biimp ψ₂)) :
    IntProvable Γ ((φ₁.biimp φ₂).biimp (ψ₁.biimp ψ₂)) :=
  biimp_congr_and (biimp_congr_imp h₁ h₂) (biimp_congr_imp h₂ h₁)

/-- Simultaneous substitution congruence: if two substitutions are provably equivalent on every
atom, then their applications to any formula `φ` are provably equivalent. -/
theorem biimp_bind_of_forall_biimp {σ τ : P → IntFormula Q} {Δ : Set (IntFormula Q)}
    (h : ∀ p : P, IntProvable Δ ((σ p).biimp (τ p))) (φ : IntFormula P) :
    IntProvable Δ ((φ.bind σ).biimp (φ.bind τ)) := by
  induction φ with
  | var p => exact h p
  | bot => exact biimp_refl .bot
  | and _ _ ih₁ ih₂ => exact biimp_congr_and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact biimp_congr_or ih₁ ih₂
  | imp _ _ ih₁ ih₂ => exact biimp_congr_imp ih₁ ih₂

/-- Replacing an inserted hypothesis by a provably equivalent formula preserves provability. -/
theorem intProvable_insert_iff_of_biimp {A B φ : IntFormula P} (hAB : IntProvable Γ (A.biimp B)) :
    IntProvable (insert A Γ) φ ↔ IntProvable (insert B Γ) φ := by
  rw [IntProvable.insert_iff, IntProvable.insert_iff]
  exact ⟨fun h ↦ hAB.and_elim_right.imp_trans h, fun h ↦ hAB.and_elim_left.imp_trans h⟩

end PropositionalHelpers

/-! ### Finite Conjunctions and Disjunctions -/

section FiniteConnectives
variable {P Q : Type u}

/-- Finite conjunction of a list of intuitionistic formulas (`[] ↦ ⊤`, `φ :: l ↦ φ ∧ ⋀ l`). -/
@[expose] def bigAndList : List (IntFormula P) → IntFormula P
  | [] => .top
  | φ :: l => φ.and (bigAndList l)

/-- Definitional unfolding of `bigAndList` on `[]`. -/
@[simp, grind =] lemma bigAndList_nil : (bigAndList [] : IntFormula P) = .top := rfl

/-- Definitional unfolding of `bigAndList` on `φ :: l`. -/
@[simp, grind =] lemma bigAndList_cons (φ : IntFormula P) (l : List (IntFormula P)) :
    bigAndList (φ :: l) = φ.and (bigAndList l) := rfl

/-- Implication depth of `bigAndList l` is bounded by `n` whenever `1 ≤ n` and every element of
`l` has implication depth `≤ n`. -/
theorem impDepth_bigAndList_le {n : ℕ} (hn : 1 ≤ n) {l : List (IntFormula P)}
    (hl : ∀ φ ∈ l, φ.impDepth ≤ n) : (bigAndList l).impDepth ≤ n := by
  induction l with
  | nil => exact hn
  | cons φ l ih =>
    simp only [bigAndList_cons, IntFormula.impDepth_and]
    exact max_le (hl φ List.mem_cons_self) (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ))

/-- Variable membership in `bigAndList l`. -/
@[simp, grind =] theorem mem_varSet_bigAndList_iff {l : List (IntFormula P)} {p : P} :
    p ∈ (bigAndList l).varSet ↔ ∃ φ ∈ l, p ∈ φ.varSet := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

/-- Simultaneous substitution commutes with `bigAndList`. -/
@[simp, grind =] theorem bind_bigAndList (σ : P → IntFormula Q) (l : List (IntFormula P)) :
    (bigAndList l).bind σ = bigAndList (l.map (IntFormula.bind σ)) := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp [ih]

/-- Kripke forcing of `bigAndList l` holds iff every formula in `l` is forced. -/
@[simp, grind =] theorem forces_bigAndList_iff (K : RootedKripkePoset.{u, v} P) (w : K.World)
    (l : List (IntFormula P)) : K.Forces w (bigAndList l) ↔ ∀ φ ∈ l, K.Forces w φ := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

/-- Validity of `bigAndList l` in `K` holds iff every formula in `l` is valid in `K`. -/
@[grind =] theorem valid_bigAndList_iff (K : RootedKripkePoset.{u, v} P)
    (l : List (IntFormula P)) : K.Valid (bigAndList l) ↔ ∀ φ ∈ l, K.Valid φ := by
  simp only [RootedKripkePoset.valid_iff_forces_root, forces_bigAndList_iff]

/-- Provability of `bigAndList l` from `Γ` holds iff every member of `l` is provable from `Γ`. -/
theorem intProvable_bigAndList_iff {Γ : Set (IntFormula P)} (l : List (IntFormula P)) :
    IntProvable Γ (bigAndList l) ↔ ∀ φ ∈ l, IntProvable Γ φ := by
  induction l with
  | nil => simp [IntProvable.top]
  | cons φ l ih =>
    refine ⟨fun h ψ hψ ↦ ?_, fun h ↦ .and_intro (h φ List.mem_cons_self)
      (ih.mpr fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ))⟩
    rcases List.mem_cons.mp hψ with rfl | hmem
    · exact h.and_elim_left
    · exact ih.mp h.and_elim_right ψ hmem

/-- Provable implication into `bigAndList l` holds iff `φ` provably implies every member of `l`. -/
theorem intProvable_imp_bigAndList_iff {Γ : Set (IntFormula P)} (φ : IntFormula P)
    (l : List (IntFormula P)) :
    IntProvable Γ (φ.imp (bigAndList l)) ↔ ∀ ψ ∈ l, IntProvable Γ (φ.imp ψ) := by
  simp only [← IntProvable.insert_iff, intProvable_bigAndList_iff]

/-- `bigAndList l` provably implies each of its members. -/
theorem intProvable_bigAndList_imp_of_mem {Γ : Set (IntFormula P)} {φ : IntFormula P}
    {l : List (IntFormula P)} (h : φ ∈ l) : IntProvable Γ ((bigAndList l).imp φ) := by
  rw [← IntProvable.insert_iff]
  exact (intProvable_bigAndList_iff l).mp (.hyp (Set.mem_insert _ Γ)) φ h

/-- Finite disjunction of a list of intuitionistic formulas (`[] ↦ ⊥`, `φ :: l ↦ φ ∨ ⋁ l`). -/
@[expose] def bigOrList : List (IntFormula P) → IntFormula P
  | [] => .bot
  | φ :: l => φ.or (bigOrList l)

/-- Definitional unfolding of `bigOrList` on `[]`. -/
@[simp, grind =] lemma bigOrList_nil : (bigOrList [] : IntFormula P) = .bot := rfl

/-- Definitional unfolding of `bigOrList` on `φ :: l`. -/
@[simp, grind =] lemma bigOrList_cons (φ : IntFormula P) (l : List (IntFormula P)) :
    bigOrList (φ :: l) = φ.or (bigOrList l) := rfl

/-- Implication depth of `bigOrList l` is bounded by `n` whenever every element of `l` has
implication depth `≤ n`. -/
theorem impDepth_bigOrList_le {n : ℕ} {l : List (IntFormula P)}
    (hl : ∀ φ ∈ l, φ.impDepth ≤ n) : (bigOrList l).impDepth ≤ n := by
  induction l with
  | nil => exact Nat.zero_le n
  | cons φ l ih =>
    simp only [bigOrList_cons, IntFormula.impDepth_or]
    exact max_le (hl φ List.mem_cons_self) (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ))

/-- Variable membership in `bigOrList l`. -/
@[simp, grind =] theorem mem_varSet_bigOrList_iff {l : List (IntFormula P)} {p : P} :
    p ∈ (bigOrList l).varSet ↔ ∃ φ ∈ l, p ∈ φ.varSet := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

/-- Simultaneous substitution commutes with `bigOrList`. -/
@[simp, grind =] theorem bind_bigOrList (σ : P → IntFormula Q) (l : List (IntFormula P)) :
    (bigOrList l).bind σ = bigOrList (l.map (IntFormula.bind σ)) := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp [ih]

/-- Kripke forcing of `bigOrList l` holds iff some formula in `l` is forced. -/
@[simp, grind =] theorem forces_bigOrList_iff (K : RootedKripkePoset.{u, v} P) (w : K.World)
    (l : List (IntFormula P)) : K.Forces w (bigOrList l) ↔ ∃ φ ∈ l, K.Forces w φ := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

/-- Validity of `bigOrList l` in `K` holds iff some formula in `l` is valid in `K`. -/
@[grind =] theorem valid_bigOrList_iff (K : RootedKripkePoset.{u, v} P)
    (l : List (IntFormula P)) : K.Valid (bigOrList l) ↔ ∃ φ ∈ l, K.Valid φ := by
  simp only [RootedKripkePoset.valid_iff_forces_root, forces_bigOrList_iff]

/-- Provable implication out of `bigOrList l` holds iff every member of `l` provably implies `ψ`. -/
theorem intProvable_bigOrList_imp_iff {Γ : Set (IntFormula P)} (l : List (IntFormula P))
    (ψ : IntFormula P) :
    IntProvable Γ ((bigOrList l).imp ψ) ↔ ∀ φ ∈ l, IntProvable Γ (φ.imp ψ) := by
  induction l with
  | nil => simp [IntProvable.axEFQ]
  | cons φ l ih =>
    rw [bigOrList_cons, IntProvable.or_imp_iff, ih]
    simp

/-- Each member of `l` provably implies `bigOrList l`. -/
theorem intProvable_imp_bigOrList_of_mem {Γ : Set (IntFormula P)} {φ : IntFormula P}
    {l : List (IntFormula P)} (h : φ ∈ l) : IntProvable Γ (φ.imp (bigOrList l)) := by
  induction l with
  | nil => exact (List.not_mem_nil h).elim
  | cons ψ l ih =>
    rcases List.mem_cons.mp h with rfl | hmem
    · exact .axD1 φ (bigOrList l)
    · exact (ih hmem).imp_trans (.axD2 ψ (bigOrList l))

/-- Finite conjunction of a `Finset` of intuitionistic formulas. -/
@[expose] noncomputable def bigAndFinset (s : Finset (IntFormula P)) : IntFormula P :=
  bigAndList s.toList

/-- Definitional unfolding of `bigAndFinset`. -/
lemma bigAndFinset_def (s : Finset (IntFormula P)) : bigAndFinset s = bigAndList s.toList := rfl

/-- Implication depth of `bigAndFinset s` is bounded by `n` whenever `1 ≤ n` and every formula in
`s` has implication depth `≤ n`. -/
theorem impDepth_bigAndFinset_le {n : ℕ} (hn : 1 ≤ n) {s : Finset (IntFormula P)}
    (hs : ∀ φ ∈ s, φ.impDepth ≤ n) : (bigAndFinset s).impDepth ≤ n :=
  impDepth_bigAndList_le hn fun φ hφ ↦ hs φ (Finset.mem_toList.mp hφ)

/-- Kripke forcing of `bigAndFinset s` holds iff every formula in `s` is forced. -/
@[simp, grind =] theorem forces_bigAndFinset_iff (K : RootedKripkePoset.{u, v} P) (w : K.World)
    (s : Finset (IntFormula P)) : K.Forces w (bigAndFinset s) ↔ ∀ φ ∈ s, K.Forces w φ := by
  simp [bigAndFinset_def]

/-- Validity of `bigAndFinset s` in `K` holds iff every formula in `s` is valid in `K`. -/
@[grind =] theorem valid_bigAndFinset_iff (K : RootedKripkePoset.{u, v} P)
    (s : Finset (IntFormula P)) : K.Valid (bigAndFinset s) ↔ ∀ φ ∈ s, K.Valid φ := by
  simp only [RootedKripkePoset.valid_iff_forces_root, forces_bigAndFinset_iff]

/-- Provability of `bigAndFinset s` from `Γ` holds iff every member of `s` is provable. -/
theorem intProvable_bigAndFinset_iff {Γ : Set (IntFormula P)} (s : Finset (IntFormula P)) :
    IntProvable Γ (bigAndFinset s) ↔ ∀ φ ∈ s, IntProvable Γ φ := by
  simp [bigAndFinset_def, intProvable_bigAndList_iff]

/-- Provable implication into `bigAndFinset s`. -/
theorem intProvable_imp_bigAndFinset_iff {Γ : Set (IntFormula P)} (φ : IntFormula P)
    (s : Finset (IntFormula P)) :
    IntProvable Γ (φ.imp (bigAndFinset s)) ↔ ∀ ψ ∈ s, IntProvable Γ (φ.imp ψ) := by
  simp [bigAndFinset_def, intProvable_imp_bigAndList_iff]

/-- `bigAndFinset s` provably implies each of its members. -/
theorem intProvable_bigAndFinset_imp_of_mem {Γ : Set (IntFormula P)} {φ : IntFormula P}
    {s : Finset (IntFormula P)} (h : φ ∈ s) : IntProvable Γ ((bigAndFinset s).imp φ) :=
  intProvable_bigAndList_imp_of_mem (Finset.mem_toList.mpr h)

/-- Finite disjunction of a `Finset` of intuitionistic formulas. -/
@[expose] noncomputable def bigOrFinset (s : Finset (IntFormula P)) : IntFormula P :=
  bigOrList s.toList

/-- Definitional unfolding of `bigOrFinset`. -/
lemma bigOrFinset_def (s : Finset (IntFormula P)) : bigOrFinset s = bigOrList s.toList := rfl

/-- Implication depth of `bigOrFinset s` is bounded by `n` whenever every formula in `s` has
implication depth `≤ n`. -/
theorem impDepth_bigOrFinset_le {n : ℕ} {s : Finset (IntFormula P)}
    (hs : ∀ φ ∈ s, φ.impDepth ≤ n) : (bigOrFinset s).impDepth ≤ n :=
  impDepth_bigOrList_le fun φ hφ ↦ hs φ (Finset.mem_toList.mp hφ)

/-- Kripke forcing of `bigOrFinset s` holds iff some formula in `s` is forced. -/
@[simp, grind =] theorem forces_bigOrFinset_iff (K : RootedKripkePoset.{u, v} P) (w : K.World)
    (s : Finset (IntFormula P)) : K.Forces w (bigOrFinset s) ↔ ∃ φ ∈ s, K.Forces w φ := by
  simp [bigOrFinset_def]

/-- Validity of `bigOrFinset s` in `K` holds iff some formula in `s` is valid in `K`. -/
@[grind =] theorem valid_bigOrFinset_iff (K : RootedKripkePoset.{u, v} P)
    (s : Finset (IntFormula P)) : K.Valid (bigOrFinset s) ↔ ∃ φ ∈ s, K.Valid φ := by
  simp only [RootedKripkePoset.valid_iff_forces_root, forces_bigOrFinset_iff]

/-- Provable implication out of `bigOrFinset s`. -/
theorem intProvable_bigOrFinset_imp_iff {Γ : Set (IntFormula P)} (s : Finset (IntFormula P))
    (ψ : IntFormula P) :
    IntProvable Γ ((bigOrFinset s).imp ψ) ↔ ∀ φ ∈ s, IntProvable Γ (φ.imp ψ) := by
  simp [bigOrFinset_def, intProvable_bigOrList_imp_iff]

/-- Each member of `s` provably implies `bigOrFinset s`. -/
theorem intProvable_imp_bigOrFinset_of_mem {Γ : Set (IntFormula P)} {φ : IntFormula P}
    {s : Finset (IntFormula P)} (h : φ ∈ s) : IntProvable Γ (φ.imp (bigOrFinset s)) :=
  intProvable_imp_bigOrList_of_mem (Finset.mem_toList.mpr h)

end FiniteConnectives

/-! ### Two-Sorted Parametric Language -/

section ParametricLanguage
variable {Var Par : Type u}

/-- Atomic variable formula `var (.inl x)` in the two-sorted language `IntFormula (Var ⊕ Par)`. -/
@[expose] def varAtom (x : Var) : IntFormula (Var ⊕ Par) := .var (.inl x)

/-- Definitional unfolding of `varAtom`. -/
lemma varAtom_def (x : Var) : (varAtom x : IntFormula (Var ⊕ Par)) = .var (.inl x) := rfl

/-- Atomic parameter formula `var (.inr p)` in the two-sorted language `IntFormula (Var ⊕ Par)`. -/
@[expose] def parAtom (p : Par) : IntFormula (Var ⊕ Par) := .var (.inr p)

/-- Definitional unfolding of `parAtom`. -/
lemma parAtom_def (p : Par) : (parAtom p : IntFormula (Var ⊕ Par)) = .var (.inr p) := rfl

/-- Set of all parameter atoms `Set.range Sum.inr` inside `Var ⊕ Par`. -/
@[expose] def parAtomSet (Var Par : Type u) : Set (Var ⊕ Par) := Set.range Sum.inr

/-- Definitional unfolding of `parAtomSet`. -/
lemma parAtomSet_def : parAtomSet Var Par = Set.range Sum.inr := rfl

/-- No variable atom `Sum.inl x` belongs to `parAtomSet Var Par`. -/
@[simp] lemma inl_not_mem_parAtomSet (x : Var) :
    (Sum.inl x : Var ⊕ Par) ∉ parAtomSet Var Par := by
  rintro ⟨_, hp⟩; cases hp

/-- Every parameter atom `Sum.inr p` belongs to `parAtomSet Var Par`. -/
@[simp] lemma inr_mem_parAtomSet (p : Par) :
    (Sum.inr p : Var ⊕ Par) ∈ parAtomSet Var Par := ⟨p, rfl⟩

/-- A formula `φ : IntFormula (Var ⊕ Par)` is *parametric* (`φ ∈ ℒ(par)`) if all its atomic
propositions are parameters (`φ.varSet ⊆ parAtomSet Var Par`). -/
@[expose] def IsParametric (φ : IntFormula (Var ⊕ Par)) : Prop :=
  φ.varSet ⊆ parAtomSet Var Par

/-- Definitional unfolding of `IsParametric`. -/
lemma isParametric_def (φ : IntFormula (Var ⊕ Par)) :
    IsParametric φ = (φ.varSet ⊆ parAtomSet Var Par) := rfl

/-- Characterization of `IsParametric` by absence of variable atoms in `φ.varSet`. -/
theorem isParametric_iff_not_mem_varSet {φ : IntFormula (Var ⊕ Par)} :
    IsParametric φ ↔ ∀ x : Var, Sum.inl x ∉ φ.varSet := by
  refine ⟨fun h x hx ↦ inl_not_mem_parAtomSet x (h hx), fun h a ha ↦ ?_⟩
  cases a with
  | inl x => exact (h x ha).elim
  | inr p => exact inr_mem_parAtomSet p

/-- No atomic variable formula `varAtom x` is parametric. -/
@[simp] theorem isParametric_varAtom (x : Var) :
    ¬ IsParametric (varAtom x : IntFormula (Var ⊕ Par)) := by
  intro h; exact inl_not_mem_parAtomSet x (h (Set.mem_singleton _))

/-- Every atomic parameter formula `parAtom p` is parametric. -/
@[simp] theorem isParametric_parAtom (p : Par) :
    IsParametric (parAtom p : IntFormula (Var ⊕ Par)) := by
  intro a ha; rcases Set.mem_singleton_iff.mp ha with rfl; exact inr_mem_parAtomSet p

/-- Falsum `bot` is parametric. -/
@[simp] theorem isParametric_bot : IsParametric (IntFormula.bot : IntFormula (Var ⊕ Par)) :=
  Set.empty_subset _

/-- Verum `top` is parametric. -/
@[simp] theorem isParametric_top : IsParametric (IntFormula.top : IntFormula (Var ⊕ Par)) := by
  simp [isParametric_def]

/-- A conjunction is parametric iff both conjuncts are parametric. -/
@[simp, grind =] theorem isParametric_and {φ ψ : IntFormula (Var ⊕ Par)} :
    IsParametric (φ.and ψ) ↔ IsParametric φ ∧ IsParametric ψ := by
  simp [isParametric_def, Set.union_subset_iff]

/-- A disjunction is parametric iff both disjuncts are parametric. -/
@[simp, grind =] theorem isParametric_or {φ ψ : IntFormula (Var ⊕ Par)} :
    IsParametric (φ.or ψ) ↔ IsParametric φ ∧ IsParametric ψ := by
  simp [isParametric_def, Set.union_subset_iff]

/-- An implication is parametric iff both components are parametric. -/
@[simp, grind =] theorem isParametric_imp {φ ψ : IntFormula (Var ⊕ Par)} :
    IsParametric (φ.imp ψ) ↔ IsParametric φ ∧ IsParametric ψ := by
  simp [isParametric_def, Set.union_subset_iff]

/-- A negation `φ.neg` is parametric iff `φ` is parametric. -/
@[simp, grind =] theorem isParametric_neg {φ : IntFormula (Var ⊕ Par)} :
    IsParametric φ.neg ↔ IsParametric φ := by
  simp [IntFormula.neg_def]

/-- A bi-implication `φ.biimp ψ` is parametric iff both sides are parametric. -/
@[simp, grind =] theorem isParametric_biimp {φ ψ : IntFormula (Var ⊕ Par)} :
    IsParametric (φ.biimp ψ) ↔ IsParametric φ ∧ IsParametric ψ := by
  simp [IntFormula.biimp_def, and_comm]

/-- A finite list conjunction is parametric iff every member is parametric. -/
@[simp, grind =] theorem isParametric_bigAndList_iff {l : List (IntFormula (Var ⊕ Par))} :
    IsParametric (bigAndList l) ↔ ∀ φ ∈ l, IsParametric φ := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

/-- A finite list disjunction is parametric iff every member is parametric. -/
@[simp, grind =] theorem isParametric_bigOrList_iff {l : List (IntFormula (Var ⊕ Par))} :
    IsParametric (bigOrList l) ↔ ∀ φ ∈ l, IsParametric φ := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

/-- A finite `Finset` conjunction is parametric iff every member is parametric. -/
@[simp, grind =] theorem isParametric_bigAndFinset_iff {s : Finset (IntFormula (Var ⊕ Par))} :
    IsParametric (bigAndFinset s) ↔ ∀ φ ∈ s, IsParametric φ := by
  simp [bigAndFinset_def]

/-- A finite `Finset` disjunction is parametric iff every member is parametric. -/
@[simp, grind =] theorem isParametric_bigOrFinset_iff {s : Finset (IntFormula (Var ⊕ Par))} :
    IsParametric (bigOrFinset s) ↔ ∀ φ ∈ s, IsParametric φ := by
  simp [bigOrFinset_def]

/-- Parametric fragment `Γ^par = Γ ∩ ℒ(par)` of a formula set `Γ`. -/
@[expose] def parSubset (Γ : Set (IntFormula (Var ⊕ Par))) : Set (IntFormula (Var ⊕ Par)) :=
  {E ∈ Γ | IsParametric E}

/-- Definitional unfolding of `parSubset`. -/
lemma parSubset_def (Γ : Set (IntFormula (Var ⊕ Par))) :
    parSubset Γ = {E ∈ Γ | IsParametric E} := rfl

/-- Membership characterization for `parSubset`. -/
@[simp, grind =] lemma mem_parSubset_iff {Γ : Set (IntFormula (Var ⊕ Par))}
    {E : IntFormula (Var ⊕ Par)} : E ∈ parSubset Γ ↔ E ∈ Γ ∧ IsParametric E := Iff.rfl

end ParametricLanguage

/-! ### Parametric Substitutions and Kripke Pullback -/

section Substitutions
variable {Var Par : Type u}

/-- Lift a variable assignment `θ : Var → IntFormula (Var ⊕ Par)` to all atoms `Var ⊕ Par`,
fixing every parameter `p : Par`. -/
@[expose] def substLift (θ : Var → IntFormula (Var ⊕ Par)) : Var ⊕ Par → IntFormula (Var ⊕ Par) :=
  Sum.elim θ parAtom

/-- Definitional unfolding of `substLift`. -/
lemma substLift_def (θ : Var → IntFormula (Var ⊕ Par)) : substLift θ = Sum.elim θ parAtom := rfl

/-- Action of `substLift θ` on a variable atom `.inl x`. -/
@[simp, grind =] lemma substLift_inl (θ : Var → IntFormula (Var ⊕ Par)) (x : Var) :
    substLift θ (.inl x) = θ x := rfl

/-- Action of `substLift θ` on a parameter atom `.inr p`. -/
@[simp, grind =] lemma substLift_inr (θ : Var → IntFormula (Var ⊕ Par)) (p : Par) :
    substLift θ (.inr p) = parAtom p := rfl

/-- Apply a parametric substitution `θ : Var → IntFormula (Var ⊕ Par)` to a formula `φ`. -/
@[expose] def substApply (θ : Var → IntFormula (Var ⊕ Par)) (φ : IntFormula (Var ⊕ Par)) :
    IntFormula (Var ⊕ Par) :=
  φ.bind (substLift θ)

/-- Definitional unfolding of `substApply`. -/
lemma substApply_def (θ : Var → IntFormula (Var ⊕ Par)) (φ : IntFormula (Var ⊕ Par)) :
    substApply θ φ = φ.bind (substLift θ) := rfl

/-- `substApply θ` sends `varAtom x` to `θ x`. -/
@[simp, grind =] lemma substApply_varAtom (θ : Var → IntFormula (Var ⊕ Par)) (x : Var) :
    substApply θ (varAtom x) = θ x := rfl

/-- `substApply θ` fixes every parameter atom `parAtom p`. -/
@[simp, grind =] lemma substApply_parAtom (θ : Var → IntFormula (Var ⊕ Par)) (p : Par) :
    substApply θ (parAtom p) = parAtom p := rfl

/-- `substApply θ` fixes `bot`. -/
@[simp, grind =] lemma substApply_bot (θ : Var → IntFormula (Var ⊕ Par)) :
    substApply θ .bot = .bot := rfl

/-- `substApply θ` fixes `top`. -/
@[simp, grind =] lemma substApply_top (θ : Var → IntFormula (Var ⊕ Par)) :
    substApply θ .top = .top := rfl

/-- `substApply θ` commutes with conjunction. -/
@[simp, grind =] lemma substApply_and (θ : Var → IntFormula (Var ⊕ Par))
    (φ ψ : IntFormula (Var ⊕ Par)) :
    substApply θ (φ.and ψ) = (substApply θ φ).and (substApply θ ψ) := rfl

/-- `substApply θ` commutes with disjunction. -/
@[simp, grind =] lemma substApply_or (θ : Var → IntFormula (Var ⊕ Par))
    (φ ψ : IntFormula (Var ⊕ Par)) :
    substApply θ (φ.or ψ) = (substApply θ φ).or (substApply θ ψ) := rfl

/-- `substApply θ` commutes with implication. -/
@[simp, grind =] lemma substApply_imp (θ : Var → IntFormula (Var ⊕ Par))
    (φ ψ : IntFormula (Var ⊕ Par)) :
    substApply θ (φ.imp ψ) = (substApply θ φ).imp (substApply θ ψ) := rfl

/-- `substApply θ` commutes with negation. -/
@[simp, grind =] lemma substApply_neg (θ : Var → IntFormula (Var ⊕ Par))
    (φ : IntFormula (Var ⊕ Par)) :
    substApply θ φ.neg = (substApply θ φ).neg := rfl

/-- `substApply θ` commutes with bi-implication. -/
@[simp, grind =] lemma substApply_biimp (θ : Var → IntFormula (Var ⊕ Par))
    (φ ψ : IntFormula (Var ⊕ Par)) :
    substApply θ (φ.biimp ψ) = (substApply θ φ).biimp (substApply θ ψ) := rfl

/-- `substApply θ` commutes with `bigAndList`. -/
@[simp, grind =] theorem substApply_bigAndList (θ : Var → IntFormula (Var ⊕ Par))
    (l : List (IntFormula (Var ⊕ Par))) :
    substApply θ (bigAndList l) = bigAndList (l.map (substApply θ)) :=
  bind_bigAndList (substLift θ) l

/-- `substApply θ` commutes with `bigOrList`. -/
@[simp, grind =] theorem substApply_bigOrList (θ : Var → IntFormula (Var ⊕ Par))
    (l : List (IntFormula (Var ⊕ Par))) :
    substApply θ (bigOrList l) = bigOrList (l.map (substApply θ)) :=
  bind_bigOrList (substLift θ) l

/-- Every parametric substitution fixes every parametric formula `E ∈ ℒ(par)`. -/
theorem substApply_of_isParametric (θ : Var → IntFormula (Var ⊕ Par))
    {E : IntFormula (Var ⊕ Par)} (hE : IsParametric E) : substApply θ E = E := by
  induction E with
  | var a =>
    cases a with
    | inl x => exact (isParametric_varAtom x hE).elim
    | inr p => rfl
  | bot => rfl
  | and _ _ ih₁ ih₂ =>
    rcases isParametric_and.mp hE with ⟨h₁, h₂⟩
    simp [ih₁ h₁, ih₂ h₂]
  | or _ _ ih₁ ih₂ =>
    rcases isParametric_or.mp hE with ⟨h₁, h₂⟩
    simp [ih₁ h₁, ih₂ h₂]
  | imp _ _ ih₁ ih₂ =>
    rcases isParametric_imp.mp hE with ⟨h₁, h₂⟩
    simp [ih₁ h₁, ih₂ h₂]

/-- Identity parametric substitution sending each variable `x` to `varAtom x`. -/
@[expose] def substId : Var → IntFormula (Var ⊕ Par) := varAtom

/-- Definitional unfolding of `substId`. -/
lemma substId_def : (substId : Var → IntFormula (Var ⊕ Par)) = varAtom := rfl

/-- Pointwise evaluation of `substId`. -/
@[simp, grind =] lemma substId_apply (x : Var) :
    (substId x : IntFormula (Var ⊕ Par)) = varAtom x := rfl

/-- Lifting `substId` recovers `IntFormula.var`. -/
@[simp, grind =] theorem substLift_substId :
    substLift (substId : Var → IntFormula (Var ⊕ Par)) = IntFormula.var := by
  funext a; cases a <;> rfl

/-- Applying `substId` fixes every formula. -/
@[simp, grind =] theorem substApply_substId (φ : IntFormula (Var ⊕ Par)) :
    substApply substId φ = φ := by
  rw [substApply_def, substLift_substId, IntFormula.bind_pure]

/-- Composition `θ ∘ γ` of parametric substitutions: `(substComp θ γ) x := substApply θ (γ x)`. -/
@[expose] def substComp (θ γ : Var → IntFormula (Var ⊕ Par)) : Var → IntFormula (Var ⊕ Par) :=
  fun x ↦ substApply θ (γ x)

/-- Definitional unfolding of `substComp`. -/
lemma substComp_def (θ γ : Var → IntFormula (Var ⊕ Par)) :
    substComp θ γ = fun x ↦ substApply θ (γ x) := rfl

/-- Pointwise evaluation of `substComp`. -/
@[simp, grind =] lemma substComp_apply (θ γ : Var → IntFormula (Var ⊕ Par)) (x : Var) :
    substComp θ γ x = substApply θ (γ x) := rfl

/-- Applying a composite substitution `substComp θ γ` applies `γ` first and then `θ`. -/
@[simp, grind =] theorem substApply_substComp (θ γ : Var → IntFormula (Var ⊕ Par))
    (φ : IntFormula (Var ⊕ Par)) :
    substApply (substComp θ γ) φ = substApply θ (substApply γ φ) := by
  rw [substApply_def, substApply_def, substApply_def, IntFormula.bind_bind]
  congr 1
  funext a
  cases a with
  | inl x => rfl
  | inr p => rfl

/-- Associativity of parametric substitution composition. -/
theorem substComp_assoc (θ γ σ : Var → IntFormula (Var ⊕ Par)) :
    substComp (substComp θ γ) σ = substComp θ (substComp γ σ) := by
  funext x
  exact substApply_substComp θ γ (σ x)

/-- Left identity law for `substComp`. -/
@[simp, grind =] theorem substComp_id_left (θ : Var → IntFormula (Var ⊕ Par)) :
    substComp substId θ = θ := by
  funext x; exact substApply_substId (θ x)

/-- Right identity law for `substComp`. -/
@[simp, grind =] theorem substComp_id_right (θ : Var → IntFormula (Var ⊕ Par)) :
    substComp θ substId = θ := rfl

/-- Parametric substitution congruence: provably equivalent substitutions yield provably equivalent
results on any formula `φ`. -/
theorem biimp_substApply_of_forall_biimp {Γ : Set (IntFormula (Var ⊕ Par))}
    {θ γ : Var → IntFormula (Var ⊕ Par)}
    (h : ∀ x : Var, IntProvable Γ ((θ x).biimp (γ x))) (φ : IntFormula (Var ⊕ Par)) :
    IntProvable Γ ((substApply θ φ).biimp (substApply γ φ)) :=
  biimp_bind_of_forall_biimp (fun a ↦ by
    cases a with
    | inl x => exact h x
    | inr p => exact biimp_refl (parAtom p)) φ

/-- Contravariant Kripke pullback `θ*(K)` of a finite rooted Kripke poset `K` along a parametric
substitution `θ`. -/
@[expose] def kripkeSubst (θ : Var → IntFormula (Var ⊕ Par))
    (K : RootedKripkePoset.{u, v} (Var ⊕ Par)) : RootedKripkePoset.{u, v} (Var ⊕ Par) :=
  K.pullback (substLift θ)

/-- Definitional unfolding of `kripkeSubst`. -/
lemma kripkeSubst_def (θ : Var → IntFormula (Var ⊕ Par))
    (K : RootedKripkePoset.{u, v} (Var ⊕ Par)) :
    kripkeSubst θ K = K.pullback (substLift θ) := rfl

/-- Forcing `φ` in `kripkeSubst θ K` coincides with forcing `substApply θ φ` in `K`. -/
@[simp, grind =] theorem forces_kripkeSubst_iff (θ : Var → IntFormula (Var ⊕ Par))
    (K : RootedKripkePoset.{u, v} (Var ⊕ Par)) (w : K.World) (φ : IntFormula (Var ⊕ Par)) :
    (kripkeSubst θ K).Forces w φ ↔ K.Forces w (substApply θ φ) :=
  K.forces_pullback_iff (substLift θ) w φ

/-- Validity of `φ` in `kripkeSubst θ K` coincides with validity of `substApply θ φ` in `K`. -/
@[grind =] theorem valid_kripkeSubst_iff (θ : Var → IntFormula (Var ⊕ Par))
    (K : RootedKripkePoset.{u, v} (Var ⊕ Par)) (φ : IntFormula (Var ⊕ Par)) :
    (kripkeSubst θ K).Valid φ ↔ K.Valid (substApply θ φ) :=
  K.valid_pullback_iff (substLift θ) φ

/-- Weak validity of `φ` in `kripkeSubst θ K` coincides with weak validity of `substApply θ φ`
in `K`. -/
@[simp, grind =] theorem weaklyValid_kripkeSubst_iff (θ : Var → IntFormula (Var ⊕ Par))
    (K : RootedKripkePoset.{u, v} (Var ⊕ Par)) (φ : IntFormula (Var ⊕ Par)) :
    (kripkeSubst θ K).WeaklyValid φ ↔ K.WeaklyValid (substApply θ φ) :=
  K.weaklyValid_pullback_iff (substLift θ) φ

/-- Contravariance of Kripke pullback under substitution composition:
`(θ ∘ γ)*(K), w ⊩ φ ↔ γ*(θ*(K)), w ⊩ φ`. -/
theorem kripkeSubst_substComp_forces_iff (θ γ : Var → IntFormula (Var ⊕ Par))
    (K : RootedKripkePoset.{u, v} (Var ⊕ Par)) (w : K.World) (φ : IntFormula (Var ⊕ Par)) :
    (kripkeSubst (substComp θ γ) K).Forces w φ ↔
      (kripkeSubst γ (kripkeSubst θ K)).Forces w φ := by
  rw [forces_kripkeSubst_iff, substApply_substComp]
  exact (forces_kripkeSubst_iff θ K w (substApply γ φ)).symm.trans
    (forces_kripkeSubst_iff γ (kripkeSubst θ K) w φ).symm

/-- Every Kripke pullback `kripkeSubst θ K` is `parAtomSet`-equivalent to `K`. -/
theorem kripkeSubst_isEquivOn_parAtomSet (θ : Var → IntFormula (Var ⊕ Par))
    (K : RootedKripkePoset.{u, v} (Var ⊕ Par)) :
    (kripkeSubst θ K).IsEquivOn (parAtomSet Var Par) K := by
  refine ⟨OrderIso.refl K.World, fun w a ha ↦ ?_⟩
  rcases ha with ⟨p, rfl⟩
  rfl

/-- Parameter-equivalent finite rooted Kripke posets agree on the validity of every parametric
formula `E ∈ ℒ(par)`. -/
theorem valid_iff_of_isEquivOn_parAtomSet {K₁ : RootedKripkePoset.{u, v} (Var ⊕ Par)}
    {K₂ : RootedKripkePoset.{u, w} (Var ⊕ Par)}
    (h : K₁.IsEquivOn (parAtomSet Var Par) K₂) {E : IntFormula (Var ⊕ Par)}
    (hE : IsParametric E) : K₁.Valid E ↔ K₂.Valid E := by
  rcases h with ⟨e, he⟩
  have hforce : ∀ {φ : IntFormula (Var ⊕ Par)}, IsParametric φ →
      ∀ u : K₁.World, K₁.Forces u φ ↔ K₂.Forces (e u) φ := by
    intro φ hφ
    induction φ with
    | var a =>
      intro u
      exact he u a (hφ (Set.mem_singleton a))
    | bot => intro _; exact Iff.rfl
    | and _ _ ih₁ ih₂ =>
      rcases isParametric_and.mp hφ with ⟨h₁, h₂⟩
      intro u; exact and_congr (ih₁ h₁ u) (ih₂ h₂ u)
    | or _ _ ih₁ ih₂ =>
      rcases isParametric_or.mp hφ with ⟨h₁, h₂⟩
      intro u; exact or_congr (ih₁ h₁ u) (ih₂ h₂ u)
    | imp φ₁ ψ₁ ih₁ ih₂ =>
      rcases isParametric_imp.mp hφ with ⟨h₁, h₂⟩
      intro u
      rw [RootedKripkePoset.forces_imp, RootedKripkePoset.forces_imp]
      refine ⟨fun h₁₂ v' huv' hv'₁ ↦ ?_, fun h₁₂ v huv hv₁ ↦ ?_⟩
      · have hle : u ≤ e.symm v' := by
          have := e.symm.monotone huv'
          rwa [e.symm_apply_apply] at this
        have hv'₁' : K₂.Forces (e (e.symm v')) φ₁ := by
          simpa only [e.apply_symm_apply] using hv'₁
        have hv₁ : K₁.Forces (e.symm v') φ₁ := (ih₁ h₁ (e.symm v')).mpr hv'₁'
        have hv₂ : K₂.Forces (e (e.symm v')) ψ₁ := (ih₂ h₂ (e.symm v')).mp (h₁₂ hle hv₁)
        simpa only [e.apply_symm_apply] using hv₂
      · exact (ih₂ h₂ v).mpr (h₁₂ (e.monotone huv) ((ih₁ h₁ v).mp hv₁))
  rw [RootedKripkePoset.valid_iff_forces_root, RootedKripkePoset.valid_iff_forces_root,
    ← RootedKripkePoset.orderIso_map_root e]
  exact hforce hE K₁.root

end Substitutions

/-! ### Substitution-Closed Background Theories and Parameter Extensions -/

section BackgroundTheories
variable {Var Par : Type u}

/-- A background theory `T` is closed under parametric substitutions if `T ⊢_IPC φ` implies
`T ⊢_IPC substApply θ φ` for every parametric substitution `θ`. -/
@[expose] def IsParamSubstClosed (T : Set (IntFormula (Var ⊕ Par))) : Prop :=
  ∀ (θ : Var → IntFormula (Var ⊕ Par)) {φ : IntFormula (Var ⊕ Par)},
    IntProvable T φ → IntProvable T (substApply θ φ)

/-- Definitional unfolding of `IsParamSubstClosed`. -/
lemma isParamSubstClosed_def (T : Set (IntFormula (Var ⊕ Par))) :
    IsParamSubstClosed T =
      ∀ (θ : Var → IntFormula (Var ⊕ Par)) {φ : IntFormula (Var ⊕ Par)},
        IntProvable T φ → IntProvable T (substApply θ φ) := rfl

/-- Applying `IsParamSubstClosed` to a derivation `IntProvable T φ`. -/
theorem IsParamSubstClosed.substApply {T : Set (IntFormula (Var ⊕ Par))}
    (hT : IsParamSubstClosed T) (θ : Var → IntFormula (Var ⊕ Par))
    {φ : IntFormula (Var ⊕ Par)} (h : IntProvable T φ) :
    IntProvable T (substApply θ φ) :=
  hT θ h

/-- Pure intuitionistic propositional logic (`∅`) is closed under parametric substitutions. -/
theorem isParamSubstClosed_empty :
    IsParamSubstClosed (∅ : Set (IntFormula (Var ⊕ Par))) := fun θ _ h ↦ by
  rw [substApply_def]
  simpa only [Set.image_empty] using h.bind (substLift θ)

/-- Classical propositional logic (`ClassicIntProvable.dneSet`) is closed under parametric
substitutions. -/
theorem isParamSubstClosed_dneSet :
    IsParamSubstClosed (ClassicIntProvable.dneSet (Var ⊕ Par)) := fun θ _ h ↦ by
  refine (h.bind (substLift θ)).mono ?_
  rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩
  exact ⟨α.bind (substLift θ), rfl⟩

/-- Adjoining a single parametric formula `E ∈ ℒ(par)` preserves closure under parametric
substitutions. -/
theorem isParamSubstClosed_insert_of_isParametric {T : Set (IntFormula (Var ⊕ Par))}
    (hT : IsParamSubstClosed T) {E : IntFormula (Var ⊕ Par)} (hE : IsParametric E) :
    IsParamSubstClosed (insert E T) := fun θ _ h ↦ by
  rw [IntProvable.insert_iff] at h ⊢
  have h' := hT θ h
  rwa [substApply_imp, substApply_of_isParametric θ hE] at h'

/-- Intuitionistic `par`-extension obtained by adjoining a single axiom `E`. -/
@[expose] def ipcExt (E : IntFormula (Var ⊕ Par)) : Set (IntFormula (Var ⊕ Par)) := {E}

/-- Definitional unfolding of `ipcExt`. -/
lemma ipcExt_def (E : IntFormula (Var ⊕ Par)) : ipcExt E = {E} := rfl

/-- Classical `par`-extension obtained by adjoining `E` to `ClassicIntProvable.dneSet`. -/
@[expose] def cpcExt (E : IntFormula (Var ⊕ Par)) : Set (IntFormula (Var ⊕ Par)) :=
  insert E (ClassicIntProvable.dneSet (Var ⊕ Par))

/-- Definitional unfolding of `cpcExt`. -/
lemma cpcExt_def (E : IntFormula (Var ⊕ Par)) :
    cpcExt E = insert E (ClassicIntProvable.dneSet (Var ⊕ Par)) := rfl

/-- Intuitionistic provability from `dneSet` coincides with `ClassicIntProvable ∅`. -/
theorem intProvable_dneSet_iff {φ : IntFormula (Var ⊕ Par)} :
    IntProvable (ClassicIntProvable.dneSet (Var ⊕ Par)) φ ↔
      ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par))) φ := by
  rw [classicIntProvable_iff, Set.empty_union]

/-- Intuitionistic provability in `ipcExt E` coincides with `∅ ⊢_IPC E → φ`. -/
theorem intProvable_ipcExt_iff {E φ : IntFormula (Var ⊕ Par)} :
    IntProvable (ipcExt E) φ ↔ IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp φ) := by
  have hsing : ipcExt E = insert E (∅ : Set (IntFormula (Var ⊕ Par))) := by
    ext x; simp [ipcExt_def]
  rw [hsing, IntProvable.insert_iff]

/-- Intuitionistic provability in `cpcExt E` coincides with `∅ ⊢_CPC E → φ`. -/
theorem intProvable_cpcExt_iff {E φ : IntFormula (Var ⊕ Par)} :
    IntProvable (cpcExt E) φ ↔ ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp φ) := by
  rw [cpcExt_def, IntProvable.insert_iff, intProvable_dneSet_iff]

/-- Every intuitionistic `par`-extension `ipcExt E` (`E ∈ ℒ(par)`) is closed under parametric
substitutions. -/
theorem isParamSubstClosed_ipcExt {E : IntFormula (Var ⊕ Par)} (hE : IsParametric E) :
    IsParamSubstClosed (ipcExt E) := by
  have hsing : ipcExt E = insert E (∅ : Set (IntFormula (Var ⊕ Par))) := by
    ext x; simp [ipcExt_def]
  rw [hsing]
  exact isParamSubstClosed_insert_of_isParametric isParamSubstClosed_empty hE

/-- Every classical `par`-extension `cpcExt E` (`E ∈ ℒ(par)`) is closed under parametric
substitutions. -/
theorem isParamSubstClosed_cpcExt {E : IntFormula (Var ⊕ Par)} (hE : IsParametric E) :
    IsParamSubstClosed (cpcExt E) :=
  isParamSubstClosed_insert_of_isParametric isParamSubstClosed_dneSet hE

end BackgroundTheories

/-! ### Relative Projectivity, Unifiers, Generality, and Unification Types -/

section RelativeProjectivity
variable {Var Par : Type u}

/-- Generality preorder on parametric substitutions relative to `T`: `MoreGeneral T γ θ`
(`γ ≤ θ`, i.e., `θ` is more general than `γ`) holds if there is `σ` with
`T ⊢ γ(x) ↔ σ(θ(x))` for every variable `x`. -/
@[expose] def MoreGeneral (T : Set (IntFormula (Var ⊕ Par)))
    (γ θ : Var → IntFormula (Var ⊕ Par)) : Prop :=
  ∃ σ : Var → IntFormula (Var ⊕ Par),
    ∀ x : Var, IntProvable T ((γ x).biimp (substApply σ (θ x)))

/-- Definitional unfolding of `MoreGeneral`. -/
lemma moreGeneral_def (T : Set (IntFormula (Var ⊕ Par)))
    (γ θ : Var → IntFormula (Var ⊕ Par)) :
    MoreGeneral T γ θ =
      ∃ σ : Var → IntFormula (Var ⊕ Par),
        ∀ x : Var, IntProvable T ((γ x).biimp (substApply σ (θ x))) := rfl

/-- Reflexivity of `MoreGeneral T`. -/
theorem MoreGeneral.refl (T : Set (IntFormula (Var ⊕ Par)))
    (θ : Var → IntFormula (Var ⊕ Par)) : MoreGeneral T θ θ :=
  ⟨substId, fun x ↦ by rw [substApply_substId]; exact biimp_refl (θ x)⟩

/-- Transitivity of `MoreGeneral T` for substitution-closed `T`. -/
theorem MoreGeneral.trans {T : Set (IntFormula (Var ⊕ Par))} (hT : IsParamSubstClosed T)
    {γ θ τ : Var → IntFormula (Var ⊕ Par)}
    (h₁ : MoreGeneral T γ θ) (h₂ : MoreGeneral T θ τ) : MoreGeneral T γ τ := by
  rcases h₁ with ⟨σ₁, hσ₁⟩
  rcases h₂ with ⟨σ₂, hσ₂⟩
  refine ⟨substComp σ₁ σ₂, fun x ↦ ?_⟩
  rw [substApply_substComp]
  have hstep : IntProvable T ((substApply σ₁ (θ x)).biimp (substApply σ₁ (substApply σ₂ (τ x)))) :=
    by simpa only [substApply_biimp] using hT σ₁ (hσ₂ x)
  exact biimp_trans (hσ₁ x) hstep

/-- An `A`-identity relative to `T`: a parametric substitution `θ` such that
`A, T ⊢ θ(a) ↔ a` for every atom `a : Var ⊕ Par`. -/
@[expose] def IsAIdentity (T : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par))
    (θ : Var → IntFormula (Var ⊕ Par)) : Prop :=
  ∀ a : Var ⊕ Par, IntProvable (insert A T) ((substLift θ a).biimp (.var a))

/-- Definitional unfolding of `IsAIdentity`. -/
lemma isAIdentity_def (T : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par))
    (θ : Var → IntFormula (Var ⊕ Par)) :
    IsAIdentity T A θ =
      ∀ a : Var ⊕ Par, IntProvable (insert A T) ((substLift θ a).biimp (.var a)) := rfl

/-- Since parametric substitutions fix parameters, `IsAIdentity T A θ` reduces to variable atoms. -/
theorem isAIdentity_iff_vars {T : Set (IntFormula (Var ⊕ Par))} {A : IntFormula (Var ⊕ Par)}
    {θ : Var → IntFormula (Var ⊕ Par)} :
    IsAIdentity T A θ ↔ ∀ x : Var, IntProvable (insert A T) ((θ x).biimp (varAtom x)) := by
  refine ⟨fun h x ↦ h (.inl x), fun h a ↦ ?_⟩
  cases a with
  | inl x => exact h x
  | inr p => exact biimp_refl (parAtom p)

/-- An `A`-identity satisfies `A, T ⊢ θ(B) ↔ B` for every formula `B`. -/
theorem IsAIdentity.biimp_apply {T : Set (IntFormula (Var ⊕ Par))} {A : IntFormula (Var ⊕ Par)}
    {θ : Var → IntFormula (Var ⊕ Par)} (h : IsAIdentity T A θ) (B : IntFormula (Var ⊕ Par)) :
    IntProvable (insert A T) ((substApply θ B).biimp B) := by
  simpa only [substApply_def, IntFormula.bind_pure] using biimp_bind_of_forall_biimp h B

/-- An `A`-identity satisfies `T ⊢ A → θ(A)`. -/
theorem IsAIdentity.imp_apply_self {T : Set (IntFormula (Var ⊕ Par))} {A : IntFormula (Var ⊕ Par)}
    {θ : Var → IntFormula (Var ⊕ Par)} (h : IsAIdentity T A θ) :
    IntProvable T (A.imp (substApply θ A)) := by
  rw [← IntProvable.insert_iff]
  exact mp_of_biimp_right (h.biimp_apply A) (.hyp (Set.mem_insert A T))

/-- The identity substitution `substId` is an `A`-identity for every `T` and `A`. -/
theorem IsAIdentity.id (T : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par)) :
    IsAIdentity T A substId :=
  isAIdentity_iff_vars.mpr fun x ↦ biimp_refl (varAtom x)

/-- Composition of `A`-identities is an `A`-identity when `T` is substitution-closed. -/
theorem IsAIdentity.comp {T : Set (IntFormula (Var ⊕ Par))} (hT : IsParamSubstClosed T)
    {A : IntFormula (Var ⊕ Par)} {θ γ : Var → IntFormula (Var ⊕ Par)}
    (hθ : IsAIdentity T A θ) (hγ : IsAIdentity T A γ) :
    IsAIdentity T A (substComp θ γ) := by
  refine isAIdentity_iff_vars.mpr fun x ↦ ?_
  have h1 : IntProvable T (A.imp ((γ x).biimp (varAtom x))) :=
    IntProvable.insert_iff.mp (hγ (.inl x))
  have h2 : IntProvable T ((substApply θ A).imp ((substApply θ (γ x)).biimp (θ x))) := by
    simpa only [substApply_imp, substApply_biimp, substApply_varAtom] using hT θ h1
  have h3 : IntProvable (insert A T) ((substApply θ (γ x)).biimp (θ x)) :=
    IntProvable.insert_iff.mpr (hθ.imp_apply_self.imp_trans h2)
  exact biimp_trans h3 (hθ (.inl x))

/-- An `E`-fier of `A` relative to `T`: a substitution `θ` with `T ⊢ θ(A) ↔ E`. -/
@[expose] def IsEFier (T : Set (IntFormula (Var ⊕ Par))) (E A : IntFormula (Var ⊕ Par))
    (θ : Var → IntFormula (Var ⊕ Par)) : Prop :=
  IntProvable T ((substApply θ A).biimp E)

/-- Definitional unfolding of `IsEFier`. -/
lemma isEFier_def (T : Set (IntFormula (Var ⊕ Par))) (E A : IntFormula (Var ⊕ Par))
    (θ : Var → IntFormula (Var ⊕ Par)) :
    IsEFier T E A θ = IntProvable T ((substApply θ A).biimp E) := rfl

/-- A `Γ`-fier of `A` relative to `T`: an `E`-fier of `A` for some `E ∈ Γ^par`. -/
@[expose] def IsGammaFier (T : Set (IntFormula (Var ⊕ Par))) (Γ : Set (IntFormula (Var ⊕ Par)))
    (A : IntFormula (Var ⊕ Par)) (θ : Var → IntFormula (Var ⊕ Par)) : Prop :=
  ∃ E ∈ parSubset Γ, IsEFier T E A θ

/-- Definitional unfolding of `IsGammaFier`. -/
lemma isGammaFier_def (T : Set (IntFormula (Var ⊕ Par))) (Γ : Set (IntFormula (Var ⊕ Par)))
    (A : IntFormula (Var ⊕ Par)) (θ : Var → IntFormula (Var ⊕ Par)) :
    IsGammaFier T Γ A θ = ∃ E ∈ parSubset Γ, IsEFier T E A θ := rfl

/-- A unifier of `A` relative to `T`: a substitution `θ` with `T ⊢ θ(A)`. -/
@[expose] def IsUnifier (T : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par))
    (θ : Var → IntFormula (Var ⊕ Par)) : Prop :=
  IntProvable T (substApply θ A)

/-- Definitional unfolding of `IsUnifier`. -/
lemma isUnifier_def (T : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par))
    (θ : Var → IntFormula (Var ⊕ Par)) :
    IsUnifier T A θ = IntProvable T (substApply θ A) := rfl

/-- Being a unifier of `A` coincides with being a `⊤`-fier of `A`. -/
theorem isUnifier_iff_isEFier_top {T : Set (IntFormula (Var ⊕ Par))}
    {A : IntFormula (Var ⊕ Par)} {θ : Var → IntFormula (Var ⊕ Par)} :
    IsUnifier T A θ ↔ IsEFier T .top A θ :=
  biimp_top_iff.symm

/-- A parametrifier of `A` relative to `T`: a `Set.univ`-fier (i.e., an `E`-fier for some
parametric `E ∈ ℒ(par)`). -/
@[expose] def IsParametrifier (T : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par))
    (θ : Var → IntFormula (Var ⊕ Par)) : Prop :=
  IsGammaFier T Set.univ A θ

/-- Definitional unfolding of `IsParametrifier`. -/
lemma isParametrifier_def (T : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par))
    (θ : Var → IntFormula (Var ⊕ Par)) :
    IsParametrifier T A θ = IsGammaFier T Set.univ A θ := rfl

/-- Characterization of `IsParametrifier` via existential parametric target `E`. -/
theorem isParametrifier_iff {T : Set (IntFormula (Var ⊕ Par))} {A : IntFormula (Var ⊕ Par)}
    {θ : Var → IntFormula (Var ⊕ Par)} :
    IsParametrifier T A θ ↔ ∃ E : IntFormula (Var ⊕ Par), IsParametric E ∧ IsEFier T E A θ := by
  simp [isParametrifier_def, isGammaFier_def]

/-- A projective `E`-fier of `A` relative to `T`: both an `A`-identity and an `E`-fier of `A`. -/
@[expose] def IsProjectiveEFier (T : Set (IntFormula (Var ⊕ Par))) (E A : IntFormula (Var ⊕ Par))
    (θ : Var → IntFormula (Var ⊕ Par)) : Prop :=
  IsAIdentity T A θ ∧ IsEFier T E A θ

/-- Definitional unfolding of `IsProjectiveEFier`. -/
lemma isProjectiveEFier_def (T : Set (IntFormula (Var ⊕ Par))) (E A : IntFormula (Var ⊕ Par))
    (θ : Var → IntFormula (Var ⊕ Par)) :
    IsProjectiveEFier T E A θ = (IsAIdentity T A θ ∧ IsEFier T E A θ) := rfl

/-- Every projective `E`-fier of `A` witnesses `T ⊢ A → E`. -/
theorem IsProjectiveEFier.imp_target {T : Set (IntFormula (Var ⊕ Par))}
    {E A : IntFormula (Var ⊕ Par)} {θ : Var → IntFormula (Var ⊕ Par)}
    (h : IsProjectiveEFier T E A θ) : IntProvable T (A.imp E) :=
  h.1.imp_apply_self.imp_trans h.2.and_elim_left

/-- Every projective unifier (`⊤`-fier) of `A` is more general than every unifier of `A` when `T`
is closed under parametric substitutions. -/
theorem IsProjectiveEFier.moreGeneral_of_isUnifier {T : Set (IntFormula (Var ⊕ Par))}
    (hT : IsParamSubstClosed T) {A : IntFormula (Var ⊕ Par)}
    {θ γ : Var → IntFormula (Var ⊕ Par)}
    (hθ : IsProjectiveEFier T .top A θ) (hγ : IsUnifier T A γ) :
    MoreGeneral T γ θ := by
  refine ⟨γ, fun x ↦ ?_⟩
  have h1 : IntProvable T (A.imp ((θ x).biimp (varAtom x))) :=
    IntProvable.insert_iff.mp (hθ.1 (.inl x))
  have h2 : IntProvable T ((substApply γ A).imp ((substApply γ (θ x)).biimp (γ x))) := by
    simpa only [substApply_imp, substApply_biimp, substApply_varAtom] using hT γ h1
  exact biimp_symm (.mp h2 hγ)

/-- A projective `Γ`-fier of `A` relative to `T`: both an `A`-identity and a `Γ`-fier of `A`. -/
@[expose] def IsProjectiveGammaFier (T : Set (IntFormula (Var ⊕ Par)))
    (Γ : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par))
    (θ : Var → IntFormula (Var ⊕ Par)) : Prop :=
  IsAIdentity T A θ ∧ IsGammaFier T Γ A θ

/-- Definitional unfolding of `IsProjectiveGammaFier`. -/
lemma isProjectiveGammaFier_def (T : Set (IntFormula (Var ⊕ Par)))
    (Γ : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par))
    (θ : Var → IntFormula (Var ⊕ Par)) :
    IsProjectiveGammaFier T Γ A θ = (IsAIdentity T A θ ∧ IsGammaFier T Γ A θ) := rfl

/-- `A` is `E`-projective relative to `T` if `A` admits a projective `E`-fier. -/
@[expose]
def IsEProjective (T : Set (IntFormula (Var ⊕ Par))) (E A : IntFormula (Var ⊕ Par)) : Prop :=
  ∃ θ : Var → IntFormula (Var ⊕ Par), IsProjectiveEFier T E A θ

/-- Definitional unfolding of `IsEProjective`. -/
lemma isEProjective_def (T : Set (IntFormula (Var ⊕ Par))) (E A : IntFormula (Var ⊕ Par)) :
    IsEProjective T E A = ∃ θ : Var → IntFormula (Var ⊕ Par), IsProjectiveEFier T E A θ := rfl

/-- `IsEProjective T E A` implies `T ⊢ A → E`. -/
theorem IsEProjective.imp_target {T : Set (IntFormula (Var ⊕ Par))}
    {E A : IntFormula (Var ⊕ Par)} (h : IsEProjective T E A) : IntProvable T (A.imp E) :=
  let ⟨_, hθ⟩ := h; hθ.imp_target

/-- `IsEProjective` is invariant under provable equivalence of the target formula `E`. -/
theorem IsEProjective.of_biimp_target {T : Set (IntFormula (Var ⊕ Par))}
    {E₁ E₂ A : IntFormula (Var ⊕ Par)} (hE : IntProvable T (E₁.biimp E₂)) :
    IsEProjective T E₁ A ↔ IsEProjective T E₂ A :=
  ⟨fun ⟨θ, h₁, h₂⟩ ↦ ⟨θ, h₁, biimp_trans h₂ hE⟩,
    fun ⟨θ, h₁, h₂⟩ ↦ ⟨θ, h₁, biimp_trans h₂ (biimp_symm hE)⟩⟩

/-- `IsEProjective` is invariant under provable equivalence of `A` when `T` is
substitution-closed. -/
theorem IsEProjective.of_biimp {T : Set (IntFormula (Var ⊕ Par))} (hT : IsParamSubstClosed T)
    {E A B : IntFormula (Var ⊕ Par)} (hAB : IntProvable T (A.biimp B)) :
    IsEProjective T E A ↔ IsEProjective T E B := by
  have fwd : ∀ {X Y : IntFormula (Var ⊕ Par)}, IntProvable T (X.biimp Y) →
      IsEProjective T E X → IsEProjective T E Y := by
    intro X Y hXY ⟨θ, hid, hef⟩
    refine ⟨θ, fun a ↦ (intProvable_insert_iff_of_biimp hXY).mp (hid a), ?_⟩
    have hθXY : IntProvable T ((substApply θ X).biimp (substApply θ Y)) := by
      simpa only [substApply_biimp] using hT θ hXY
    exact biimp_trans (biimp_symm hθXY) hef
  exact ⟨fwd hAB, fwd (biimp_symm hAB)⟩

/-- `A` is `Γ`-projective relative to `T` if `A` is `E`-projective for some `E ∈ Γ^par`. -/
@[expose]
def IsGammaProjective (T : Set (IntFormula (Var ⊕ Par))) (Γ : Set (IntFormula (Var ⊕ Par)))
    (A : IntFormula (Var ⊕ Par)) : Prop :=
  ∃ E ∈ parSubset Γ, IsEProjective T E A

/-- Definitional unfolding of `IsGammaProjective`. -/
lemma isGammaProjective_def (T : Set (IntFormula (Var ⊕ Par))) (Γ : Set (IntFormula (Var ⊕ Par)))
    (A : IntFormula (Var ⊕ Par)) :
    IsGammaProjective T Γ A = ∃ E ∈ parSubset Γ, IsEProjective T E A := rfl

/-- `A` is `Γ`-projective iff `A` admits a projective `Γ`-fier. -/
theorem isGammaProjective_iff_exists_isProjectiveGammaFier {T : Set (IntFormula (Var ⊕ Par))}
    {Γ : Set (IntFormula (Var ⊕ Par))} {A : IntFormula (Var ⊕ Par)} :
    IsGammaProjective T Γ A ↔ ∃ θ, IsProjectiveGammaFier T Γ A θ :=
  ⟨fun ⟨E, hE, θ, hid, hef⟩ ↦ ⟨θ, hid, E, hE, hef⟩,
    fun ⟨θ, hid, E, hE, hef⟩ ↦ ⟨E, hE, θ, hid, hef⟩⟩

/-- `IsGammaProjective` is invariant under provable equivalence of `A` when `T` is
substitution-closed. -/
theorem IsGammaProjective.of_biimp {T : Set (IntFormula (Var ⊕ Par))} (hT : IsParamSubstClosed T)
    {Γ : Set (IntFormula (Var ⊕ Par))} {A B : IntFormula (Var ⊕ Par)}
    (hAB : IntProvable T (A.biimp B)) :
    IsGammaProjective T Γ A ↔ IsGammaProjective T Γ B :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ IsEProjective.of_biimp hT hAB

/-- `A` is `par`-projective (`ℒ`-projective) relative to `T` if `A` is `E`-projective for some
parametric formula `E ∈ ℒ(par)`. -/
@[expose]
def IsParProjective (T : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par)) : Prop :=
  IsGammaProjective T Set.univ A

/-- Definitional unfolding of `IsParProjective`. -/
lemma isParProjective_def (T : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par)) :
    IsParProjective T A = IsGammaProjective T Set.univ A := rfl

/-- Characterization of `IsParProjective` via existential parametric target `E`. -/
theorem isParProjective_iff {T : Set (IntFormula (Var ⊕ Par))} {A : IntFormula (Var ⊕ Par)} :
    IsParProjective T A ↔ ∃ E : IntFormula (Var ⊕ Par), IsParametric E ∧ IsEProjective T E A := by
  simp [isParProjective_def, isGammaProjective_def]

/-- Ghilardi projectivity (`⊤`-projectivity) relative to `T`. -/
@[expose] def IsProjective (T : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par)) : Prop :=
  IsEProjective T .top A

/-- Definitional unfolding of `IsProjective`. -/
lemma isProjective_def (T : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par)) :
    IsProjective T A = IsEProjective T .top A := rfl

/-- Characterization of `IsProjective` via projective unifiers. -/
theorem isProjective_iff {T : Set (IntFormula (Var ⊕ Par))} {A : IntFormula (Var ⊕ Par)} :
    IsProjective T A ↔ ∃ θ, IsAIdentity T A θ ∧ IsUnifier T A θ := by
  simp only [isProjective_def, isEProjective_def, isProjectiveEFier_def, isUnifier_iff_isEFier_top]

/-- A set `Θ` of parametric substitutions is a *complete set of unifiers* of `A` relative to `T`
if every `θ ∈ Θ` unifies `A` and every unifier of `A` is less general than some `θ ∈ Θ`. -/
@[expose] def IsCompleteUnifierSet (T : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par))
    (Θ : Set (Var → IntFormula (Var ⊕ Par))) : Prop :=
  (∀ θ ∈ Θ, IsUnifier T A θ) ∧ ∀ γ, IsUnifier T A γ → ∃ θ ∈ Θ, MoreGeneral T γ θ

/-- Definitional unfolding of `IsCompleteUnifierSet`. -/
lemma isCompleteUnifierSet_def (T : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par))
    (Θ : Set (Var → IntFormula (Var ⊕ Par))) :
    IsCompleteUnifierSet T A Θ =
      ((∀ θ ∈ Θ, IsUnifier T A θ) ∧ ∀ γ, IsUnifier T A γ → ∃ θ ∈ Θ, MoreGeneral T γ θ) := rfl

/-- Every projective unifier of `A` forms a singleton complete set of unifiers when `T` is closed
under parametric substitutions. -/
theorem IsProjectiveEFier.isCompleteUnifierSet_singleton {T : Set (IntFormula (Var ⊕ Par))}
    (hT : IsParamSubstClosed T) {A : IntFormula (Var ⊕ Par)}
    {θ : Var → IntFormula (Var ⊕ Par)} (hθ : IsProjectiveEFier T .top A θ) :
    IsCompleteUnifierSet T A {θ} :=
  ⟨fun _ hmem ↦ (Set.mem_singleton_iff.mp hmem) ▸ isUnifier_iff_isEFier_top.mpr hθ.2,
    fun _ hγ ↦ ⟨θ, Set.mem_singleton θ, hθ.moreGeneral_of_isUnifier hT hγ⟩⟩

/-- Unitary unification type for `T`: every unifiable formula admits a singleton complete set of
unifiers. -/
@[expose] def HasUnitaryUnification (T : Set (IntFormula (Var ⊕ Par))) : Prop :=
  ∀ A : IntFormula (Var ⊕ Par), (∃ γ, IsUnifier T A γ) → ∃ θ, IsCompleteUnifierSet T A {θ}

/-- Definitional unfolding of `HasUnitaryUnification`. -/
lemma hasUnitaryUnification_def (T : Set (IntFormula (Var ⊕ Par))) :
    HasUnitaryUnification T =
      ∀ A : IntFormula (Var ⊕ Par), (∃ γ, IsUnifier T A γ) →
        ∃ θ, IsCompleteUnifierSet T A {θ} := rfl

/-- Finitary unification type for `T`: every unifiable formula admits a finite complete set of
unifiers. -/
@[expose] def HasFinitaryUnification (T : Set (IntFormula (Var ⊕ Par))) : Prop :=
  ∀ A : IntFormula (Var ⊕ Par), (∃ γ, IsUnifier T A γ) →
    ∃ Θ, Θ.Finite ∧ IsCompleteUnifierSet T A Θ

/-- Definitional unfolding of `HasFinitaryUnification`. -/
lemma hasFinitaryUnification_def (T : Set (IntFormula (Var ⊕ Par))) :
    HasFinitaryUnification T =
      ∀ A : IntFormula (Var ⊕ Par), (∃ γ, IsUnifier T A γ) →
        ∃ Θ, Θ.Finite ∧ IsCompleteUnifierSet T A Θ := rfl

/-- Unitary unification implies finitary unification. -/
theorem HasUnitaryUnification.hasFinitaryUnification {T : Set (IntFormula (Var ⊕ Par))}
    (h : HasUnitaryUnification T) : HasFinitaryUnification T := fun A hunif ↦
  let ⟨θ, hθ⟩ := h A hunif
  ⟨{θ}, Set.finite_singleton θ, hθ⟩

end RelativeProjectivity

/-! ### Uniqueness of Projections -/

section ProjectionUniqueness
variable {Var Par : Type u}

/-- **Uniqueness of Projections** (general substitution-closed theory `T`): if `A` is both
`B₁`-projective and `B₂`-projective relative to `T` with `B₁, B₂ ∈ ℒ(par)`, then
`T ⊢ B₁ ↔ B₂`. -/
theorem projection_unique {T : Set (IntFormula (Var ⊕ Par))} (hT : IsParamSubstClosed T)
    {A B₁ B₂ : IntFormula (Var ⊕ Par)} (hB₁ : IsParametric B₁) (hB₂ : IsParametric B₂)
    (h₁ : IsEProjective T B₁ A) (h₂ : IsEProjective T B₂ A) :
    IntProvable T (B₁.biimp B₂) := by
  have dir : ∀ {C₁ C₂ : IntFormula (Var ⊕ Par)}, IsParametric C₁ →
      IsEProjective T C₁ A → IsEProjective T C₂ A → IntProvable T (C₂.imp C₁) := by
    intro C₁ C₂ hC₁ hP₁ ⟨θ₂, _, hEF₂⟩
    have hAC₁ : IntProvable T (A.imp C₁) := hP₁.imp_target
    have hθ : IntProvable T ((substApply θ₂ A).imp C₁) := by
      simpa only [substApply_imp, substApply_of_isParametric θ₂ hC₁] using hT θ₂ hAC₁
    exact hEF₂.and_elim_right.imp_trans hθ
  exact biimp_of_imp_of_imp (dir hB₂ h₂ h₁) (dir hB₁ h₁ h₂)

/-- **Uniqueness of Projections in IPC**: if `A` is both `B₁`-projective and `B₂`-projective in
intuitionistic propositional logic with `B₁, B₂ ∈ ℒ(par)`, then `∅ ⊢_IPC B₁ ↔ B₂`. -/
theorem projection_unique_ipc {A B₁ B₂ : IntFormula (Var ⊕ Par)}
    (hB₁ : IsParametric B₁) (hB₂ : IsParametric B₂)
    (h₁ : IsEProjective (∅ : Set (IntFormula (Var ⊕ Par))) B₁ A)
    (h₂ : IsEProjective (∅ : Set (IntFormula (Var ⊕ Par))) B₂ A) :
    IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (B₁.biimp B₂) :=
  projection_unique isParamSubstClosed_empty hB₁ hB₂ h₁ h₂

/-- **Uniqueness of Projections in CPC**: if `A` is both `B₁`-projective and `B₂`-projective in
classical propositional logic with `B₁, B₂ ∈ ℒ(par)`, then `∅ ⊢_CPC B₁ ↔ B₂`. -/
theorem projection_unique_cpc {A B₁ B₂ : IntFormula (Var ⊕ Par)}
    (hB₁ : IsParametric B₁) (hB₂ : IsParametric B₂)
    (h₁ : IsEProjective (ClassicIntProvable.dneSet (Var ⊕ Par)) B₁ A)
    (h₂ : IsEProjective (ClassicIntProvable.dneSet (Var ⊕ Par)) B₂ A) :
    ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (B₁.biimp B₂) :=
  intProvable_dneSet_iff.mp (projection_unique isParamSubstClosed_dneSet hB₁ hB₂ h₁ h₂)

end ProjectionUniqueness

/-! ### Motivating Example: `p ∧ x` Is `p`-Projective Yet Not Unifiable -/

section MotivatingWitness
variable {Var Par : Type u}

/-- For any parameter `p : Par`, variable `x : Var`, and background theory `T`, the formula
`parAtom p ∧ varAtom x` is `parAtom p`-projective relative to `T`. -/
theorem isEProjective_parAtom_and_varAtom (T : Set (IntFormula (Var ⊕ Par)))
    (p : Par) (x : Var) :
    IsEProjective T (parAtom p) ((parAtom p).and (varAtom x)) := by
  classical
  let θ : Var → IntFormula (Var ⊕ Par) := fun y ↦ if y = x then .top else varAtom y
  refine ⟨θ, isAIdentity_iff_vars.mpr fun y ↦ ?_, ?_⟩
  · by_cases hy : y = x
    · subst hy
      simp only [θ, ↓reduceIte]
      have hx : IntProvable (insert ((parAtom p).and (varAtom y)) T) (varAtom y) :=
        (IntProvable.hyp (Set.mem_insert _ T)).and_elim_right
      exact biimp_of_imp_of_imp (.mp (.axI1 _ _) hx) (.mp (.axI1 _ _) .top)
    · simp only [θ, hy, ↓reduceIte]
      exact biimp_refl (varAtom y)
  · simp only [IsEFier, substApply_and, substApply_parAtom, substApply_varAtom, θ, ↓reduceIte]
    exact biimp_of_imp_of_imp (.axC1 _ _)
      (IntProvable.imp_and_iff.mpr ⟨.imp_refl _, .mp (.axI1 _ _) .top⟩)

/-- For any parameter `p : Par` and variable `x : Var`, `parAtom p ∧ varAtom x` is not classically
unifiable. -/
theorem not_exists_isUnifier_parAtom_and_varAtom_cpc (p : Par) (x : Var) :
    ¬ ∃ θ : Var → IntFormula (Var ⊕ Par),
      IsUnifier (ClassicIntProvable.dneSet (Var ⊕ Par)) ((parAtom p).and (varAtom x)) θ := by
  rintro ⟨θ, hθ⟩
  have hcp : ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (parAtom p) :=
    intProvable_dneSet_iff.mp hθ.and_elim_left
  exact ClassicIntProvable.not_classicIntProvable_empty_var (Sum.inr p) hcp

/-- For any parameter `p : Par` and variable `x : Var`, `parAtom p ∧ varAtom x` is not
intuitionistically unifiable. -/
theorem not_exists_isUnifier_parAtom_and_varAtom_ipc (p : Par) (x : Var) :
    ¬ ∃ θ : Var → IntFormula (Var ⊕ Par),
      IsUnifier (∅ : Set (IntFormula (Var ⊕ Par))) ((parAtom p).and (varAtom x)) θ := by
  rintro ⟨θ, hθ⟩
  exact not_exists_isUnifier_parAtom_and_varAtom_cpc p x
    ⟨θ, intProvable_dneSet_iff.mpr hθ.toClassic⟩

/-- Intended-domain witness separating `E`-projectivity from unifiability (hence from Ghilardi
projectivity) in both IPC and CPC: `parAtom p ∧ varAtom x` is `parAtom p`-projective in both IPC
and CPC while admitting no unifier in either logic. -/
theorem parAtom_and_varAtom_witness (p : Par) (x : Var) :
    let A : IntFormula (Var ⊕ Par) := (parAtom p).and (varAtom x)
    IsEProjective (∅ : Set (IntFormula (Var ⊕ Par))) (parAtom p) A ∧
      IsEProjective (ClassicIntProvable.dneSet (Var ⊕ Par)) (parAtom p) A ∧
      (¬ ∃ θ, IsUnifier (∅ : Set (IntFormula (Var ⊕ Par))) A θ) ∧
      (¬ ∃ θ, IsUnifier (ClassicIntProvable.dneSet (Var ⊕ Par)) A θ) :=
  ⟨isEProjective_parAtom_and_varAtom ∅ p x,
    isEProjective_parAtom_and_varAtom (ClassicIntProvable.dneSet (Var ⊕ Par)) p x,
    not_exists_isUnifier_parAtom_and_varAtom_ipc p x,
    not_exists_isUnifier_parAtom_and_varAtom_cpc p x⟩

end MotivatingWitness
end Papers.arxiv_2403_19525
