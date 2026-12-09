module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, Tao Gu, David J.
   Pym, "Inferentialist Resource Semantics", arXiv:2402.09217 (v6),
   https://arxiv.org/abs/2402.09217v6, DOI: https://doi.org/10.46298/entics.14727. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Set.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Embedding.Set

/-!
# Base-Extension Semantics for IMALL

This module formalizes the syntax, natural deduction calculus, substructural atomic bases, and
base-extension semantics (B-eS) of Intuitionistic Multiplicative-Additive Linear Logic (IMALL),
and proves the Soundness and Completeness theorems under standard Lean axioms.

## Main declarations

- `LinearLogic.IMALLFormula`: inductive syntax of IMALL formulas over atomic propositions `α`,
  with `varFinset`, `subformulas`, and functorial variable renaming `map`.
- `LinearLogic.IMALLDeriv`: natural deduction calculus `Γ ⊢ φ` for IMALL (`id`, `lolliIntro`,
  `lolliElim`, `tensorIntro`, `tensorElim`, `plusInl`, `plusInr`, `plusElim`, `withIntro`,
  `withFst`, `withSnd`, `oneIntro`, `oneElim`, `zeroElim`), together with derived `IMALLDeriv.cut`
  and `IMALLDeriv.map`.
- `LinearLogic.LinearAtomicRule`, `LinearLogic.LinearAtomicBase`, `LinearLogic.LinearBaseDerives`:
  grouped atomic natural deduction rules (`axiomRule`, `rule`), atomic bases, and linear base
  derivability `S ⊢_B p`, with monotonicity (`LinearBaseDerives.mono_base`) and list-indexed rule
  application (`LinearBaseDerives.ruleAppList`).
- `LinearLogic.IMALLFormula.BaseSupports`, `LinearLogic.IMALLFormula.BaseSupportsCtx`,
  `LinearLogic.IMALLFormula.BaseEntailsIn`, `LinearLogic.IMALLFormula.BaseEntails`: resource-indexed
  base-extension support and semantic entailment.
- `LinearLogic.IMALLDeriv.baseEntails`: Soundness of IMALL natural deduction with respect to
  base-extension entailment, plus `LinearLogic.IMALLFormula.not_sound_atomicZero_clause`
  establishing sharpness of surrounding-resource quantification in the additive-zero clause.
- `LinearLogic.IMALLFormula.BaseEntails.imallDeriv`,
  `LinearLogic.IMALLFormula.imallDeriv_iff_baseEntails`: Completeness and exact equivalence for
  infinite atomic types `[Infinite α]`.

## Source correspondence

- Girard, *Linear Logic*, Theoretical Computer Science 50:1–101, 1987.
- Negri, *A Normalizing System of Natural Deduction for Intuitionistic Linear Logic*, Archive for
  Mathematical Logic 41:789–810, 2002.
- Gheorghiu, Gu, and Pym, *Proof-theoretic Semantics for Intuitionistic Multiplicative Linear
  Logic*, TABLEAUX 2023, LNCS 14278, pp. 367–385, Springer, 2023.
- Gheorghiu, Gu, and Pym, *Inferentialist Resource Semantics*, Electronic Notes in Theoretical
  Informatics and Computer Science, Vol. 4 (MFPS XL), 2024.
-/

@[expose] public section

universe u v

namespace LinearLogic

/-! ### IMALL Formulas -/

/-- Inductive syntax of Intuitionistic Multiplicative-Additive Linear Logic (IMALL) formulas over
atomic propositions `α`. -/
inductive IMALLFormula (α : Type u) : Type u where
  /-- Atomic proposition `p`. -/
  | var (p : α) : IMALLFormula α
  /-- Linear implication `φ ⊸ ψ`. -/
  | lolli (φ ψ : IMALLFormula α) : IMALLFormula α
  /-- Multiplicative conjunction (tensor) `φ ⊗ ψ`. -/
  | tensor (φ ψ : IMALLFormula α) : IMALLFormula α
  /-- Additive disjunction `φ ⊕ ψ`. -/
  | plus (φ ψ : IMALLFormula α) : IMALLFormula α
  /-- Additive conjunction `φ & ψ`. -/
  | «with» (φ ψ : IMALLFormula α) : IMALLFormula α
  /-- Multiplicative unit `1`. -/
  | one : IMALLFormula α
  /-- Additive falsity `0`. -/
  | zero : IMALLFormula α
  deriving DecidableEq

namespace IMALLFormula

section Syntax

variable {α : Type u} {β : Type v}

/-- The finite set of atomic variables occurring in an IMALL formula. -/
def varFinset [DecidableEq α] : IMALLFormula α → Finset α
  | var p => {p}
  | lolli φ ψ | tensor φ ψ | plus φ ψ | «with» φ ψ => varFinset φ ∪ varFinset ψ
  | one | zero => ∅

@[simp] theorem varFinset_var [DecidableEq α] (p : α) : (var p).varFinset = {p} := rfl

@[simp] theorem varFinset_lolli [DecidableEq α] (φ ψ : IMALLFormula α) :
    (lolli φ ψ).varFinset = φ.varFinset ∪ ψ.varFinset := rfl

@[simp] theorem varFinset_tensor [DecidableEq α] (φ ψ : IMALLFormula α) :
    (tensor φ ψ).varFinset = φ.varFinset ∪ ψ.varFinset := rfl

@[simp] theorem varFinset_plus [DecidableEq α] (φ ψ : IMALLFormula α) :
    (plus φ ψ).varFinset = φ.varFinset ∪ ψ.varFinset := rfl

@[simp] theorem varFinset_with [DecidableEq α] (φ ψ : IMALLFormula α) :
    («with» φ ψ).varFinset = φ.varFinset ∪ ψ.varFinset := rfl

@[simp] theorem varFinset_one [DecidableEq α] : (one : IMALLFormula α).varFinset = ∅ := rfl

@[simp] theorem varFinset_zero [DecidableEq α] : (zero : IMALLFormula α).varFinset = ∅ := rfl

/-- The finite set of all subformulas of an IMALL formula (including itself). -/
def subformulas [DecidableEq α] : IMALLFormula α → Finset (IMALLFormula α)
  | var p => {var p}
  | lolli φ ψ => insert (lolli φ ψ) (subformulas φ ∪ subformulas ψ)
  | tensor φ ψ => insert (tensor φ ψ) (subformulas φ ∪ subformulas ψ)
  | plus φ ψ => insert (plus φ ψ) (subformulas φ ∪ subformulas ψ)
  | «with» φ ψ => insert («with» φ ψ) (subformulas φ ∪ subformulas ψ)
  | one => {one}
  | zero => {zero}

@[simp] theorem subformulas_var [DecidableEq α] (p : α) : (var p).subformulas = {var p} := rfl

@[simp] theorem subformulas_lolli [DecidableEq α] (φ ψ : IMALLFormula α) :
    (lolli φ ψ).subformulas = insert (lolli φ ψ) (φ.subformulas ∪ ψ.subformulas) := rfl

@[simp] theorem subformulas_tensor [DecidableEq α] (φ ψ : IMALLFormula α) :
    (tensor φ ψ).subformulas = insert (tensor φ ψ) (φ.subformulas ∪ ψ.subformulas) := rfl

@[simp] theorem subformulas_plus [DecidableEq α] (φ ψ : IMALLFormula α) :
    (plus φ ψ).subformulas = insert (plus φ ψ) (φ.subformulas ∪ ψ.subformulas) := rfl

@[simp] theorem subformulas_with [DecidableEq α] (φ ψ : IMALLFormula α) :
    («with» φ ψ).subformulas = insert («with» φ ψ) (φ.subformulas ∪ ψ.subformulas) := rfl

@[simp] theorem subformulas_one [DecidableEq α] : (one : IMALLFormula α).subformulas = {one} := rfl

@[simp] theorem subformulas_zero [DecidableEq α] :
    (zero : IMALLFormula α).subformulas = {zero} := rfl

/-- Every formula belongs to its own `subformulas` finset. -/
@[simp] theorem self_mem_subformulas [DecidableEq α] (φ : IMALLFormula α) :
    φ ∈ φ.subformulas := by cases φ <;> simp

/-- Every subformula has its `varFinset` contained in the parent formula's `varFinset`. -/
theorem varFinset_subset_of_mem_subformulas [DecidableEq α] {φ ψ : IMALLFormula α}
    (h : ψ ∈ φ.subformulas) : ψ.varFinset ⊆ φ.varFinset := by
  induction φ with
  | var _ | one | zero =>
      simp only [subformulas_var, subformulas_one, subformulas_zero, Finset.mem_singleton] at h
      subst h; exact Finset.Subset.rfl
  | lolli _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | plus _ _ ih₁ ih₂ | «with» _ _ ih₁ ih₂ =>
      simp only [subformulas_lolli, subformulas_tensor, subformulas_plus, subformulas_with,
        Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h₁ | h₂
      · exact Finset.Subset.rfl
      · exact (ih₁ h₁).trans Finset.subset_union_left
      · exact (ih₂ h₂).trans Finset.subset_union_right

/-- Functorial renaming of atomic variables in an IMALL formula along `f : α → β`. -/
def map (f : α → β) : IMALLFormula α → IMALLFormula β
  | var p => var (f p)
  | lolli φ ψ => lolli (map f φ) (map f ψ)
  | tensor φ ψ => tensor (map f φ) (map f ψ)
  | plus φ ψ => plus (map f φ) (map f ψ)
  | «with» φ ψ => «with» (map f φ) (map f ψ)
  | one => one
  | zero => zero

@[simp] theorem map_var (f : α → β) (p : α) : (var p).map f = var (f p) := rfl

@[simp] theorem map_lolli (f : α → β) (φ ψ : IMALLFormula α) :
    (lolli φ ψ).map f = lolli (φ.map f) (ψ.map f) := rfl

@[simp] theorem map_tensor (f : α → β) (φ ψ : IMALLFormula α) :
    (tensor φ ψ).map f = tensor (φ.map f) (ψ.map f) := rfl

@[simp] theorem map_plus (f : α → β) (φ ψ : IMALLFormula α) :
    (plus φ ψ).map f = plus (φ.map f) (ψ.map f) := rfl

@[simp] theorem map_with (f : α → β) (φ ψ : IMALLFormula α) :
    («with» φ ψ).map f = «with» (φ.map f) (ψ.map f) := rfl

@[simp] theorem map_one (f : α → β) : (one : IMALLFormula α).map f = one := rfl

@[simp] theorem map_zero (f : α → β) : (zero : IMALLFormula α).map f = zero := rfl

/-- Renaming along `_root_.id` fixes every IMALL formula. -/
@[simp] theorem map_id (φ : IMALLFormula α) : φ.map _root_.id = φ := by induction φ <;> simp [*]

/-- Functoriality of `IMALLFormula.map` under function composition. -/
@[simp] theorem map_comp {γ : Type*} (g : β → γ) (f : α → β) (φ : IMALLFormula α) :
    φ.map (g ∘ f) = (φ.map f).map g := by induction φ <;> simp [*]

/-- Image of `varFinset` under variable renaming `IMALLFormula.map`. -/
@[simp] theorem varFinset_map [DecidableEq α] [DecidableEq β] (f : α → β) (φ : IMALLFormula α) :
    (φ.map f).varFinset = φ.varFinset.image f := by
  induction φ <;> simp [Finset.image_union, *]

end Syntax

end IMALLFormula

/-! ### Natural Deduction for IMALL -/

/-- Natural deduction derivability `IMALLDeriv Γ φ` (`Γ ⊢ φ`) for IMALL with multiset contexts. -/
inductive IMALLDeriv {α : Type u} : Multiset (IMALLFormula α) → IMALLFormula α → Prop where
  /-- Hypothesis identity rule `{φ} ⊢ φ`. -/
  | id (φ : IMALLFormula α) : IMALLDeriv {φ} φ
  /-- Linear implication introduction: from `φ ::ₘ Γ ⊢ ψ`, derive `Γ ⊢ φ ⊸ ψ`. -/
  | lolliIntro {Γ : Multiset (IMALLFormula α)} {φ ψ : IMALLFormula α} :
      IMALLDeriv (φ ::ₘ Γ) ψ → IMALLDeriv Γ (IMALLFormula.lolli φ ψ)
  /-- Linear implication elimination: from `Γ ⊢ φ ⊸ ψ` and `Δ ⊢ φ`, derive `Γ + Δ ⊢ ψ`. -/
  | lolliElim {Γ Δ : Multiset (IMALLFormula α)} {φ ψ : IMALLFormula α} :
      IMALLDeriv Γ (IMALLFormula.lolli φ ψ) → IMALLDeriv Δ φ → IMALLDeriv (Γ + Δ) ψ
  /-- Tensor introduction: from `Γ ⊢ φ` and `Δ ⊢ ψ`, derive `Γ + Δ ⊢ φ ⊗ ψ`. -/
  | tensorIntro {Γ Δ : Multiset (IMALLFormula α)} {φ ψ : IMALLFormula α} :
      IMALLDeriv Γ φ → IMALLDeriv Δ ψ → IMALLDeriv (Γ + Δ) (IMALLFormula.tensor φ ψ)
  /-- Tensor elimination: from `Γ ⊢ φ ⊗ ψ` and `φ ::ₘ ψ ::ₘ Δ ⊢ χ`, derive `Γ + Δ ⊢ χ`. -/
  | tensorElim {Γ Δ : Multiset (IMALLFormula α)} {φ ψ χ : IMALLFormula α} :
      IMALLDeriv Γ (IMALLFormula.tensor φ ψ) →
      IMALLDeriv (φ ::ₘ ψ ::ₘ Δ) χ → IMALLDeriv (Γ + Δ) χ
  /-- Left additive disjunction introduction: from `Γ ⊢ φ`, derive `Γ ⊢ φ ⊕ ψ`. -/
  | plusInl {Γ : Multiset (IMALLFormula α)} {φ ψ : IMALLFormula α} :
      IMALLDeriv Γ φ → IMALLDeriv Γ (IMALLFormula.plus φ ψ)
  /-- Right additive disjunction introduction: from `Γ ⊢ ψ`, derive `Γ ⊢ φ ⊕ ψ`. -/
  | plusInr {Γ : Multiset (IMALLFormula α)} {φ ψ : IMALLFormula α} :
      IMALLDeriv Γ ψ → IMALLDeriv Γ (IMALLFormula.plus φ ψ)
  /-- Additive disjunction elimination with shared side context `Δ`. -/
  | plusElim {Γ Δ : Multiset (IMALLFormula α)} {φ ψ χ : IMALLFormula α} :
      IMALLDeriv Γ (IMALLFormula.plus φ ψ) →
      IMALLDeriv (φ ::ₘ Δ) χ → IMALLDeriv (ψ ::ₘ Δ) χ → IMALLDeriv (Γ + Δ) χ
  /-- Additive conjunction introduction: from `Γ ⊢ φ` and `Γ ⊢ ψ`, derive `Γ ⊢ φ & ψ`. -/
  | withIntro {Γ : Multiset (IMALLFormula α)} {φ ψ : IMALLFormula α} :
      IMALLDeriv Γ φ → IMALLDeriv Γ ψ → IMALLDeriv Γ (IMALLFormula.«with» φ ψ)
  /-- First projection for additive conjunction: from `Γ ⊢ φ & ψ`, derive `Γ ⊢ φ`. -/
  | withFst {Γ : Multiset (IMALLFormula α)} {φ ψ : IMALLFormula α} :
      IMALLDeriv Γ (IMALLFormula.«with» φ ψ) → IMALLDeriv Γ φ
  /-- Second projection for additive conjunction: from `Γ ⊢ φ & ψ`, derive `Γ ⊢ ψ`. -/
  | withSnd {Γ : Multiset (IMALLFormula α)} {φ ψ : IMALLFormula α} :
      IMALLDeriv Γ (IMALLFormula.«with» φ ψ) → IMALLDeriv Γ ψ
  /-- Multiplicative unit introduction `0 ⊢ 1`. -/
  | oneIntro : IMALLDeriv 0 IMALLFormula.one
  /-- Multiplicative unit elimination: from `Γ ⊢ 1` and `Δ ⊢ φ`, derive `Γ + Δ ⊢ φ`. -/
  | oneElim {Γ Δ : Multiset (IMALLFormula α)} {φ : IMALLFormula α} :
      IMALLDeriv Γ IMALLFormula.one → IMALLDeriv Δ φ → IMALLDeriv (Γ + Δ) φ
  /-- Additive falsity elimination: from `Γ ⊢ 0`, derive `Γ ⊢ φ`. -/
  | zeroElim {Γ : Multiset (IMALLFormula α)} {φ : IMALLFormula α} :
      IMALLDeriv Γ IMALLFormula.zero → IMALLDeriv Γ φ

namespace IMALLDeriv

/-- Derived cut rule for IMALL natural deduction: from `Γ ⊢ φ` and `φ ::ₘ Δ ⊢ ψ`, derive
`Γ + Δ ⊢ ψ`. -/
theorem cut {α : Type u} {Γ Δ : Multiset (IMALLFormula α)} {φ ψ : IMALLFormula α}
    (hφ : IMALLDeriv Γ φ) (hψ : IMALLDeriv (φ ::ₘ Δ) ψ) : IMALLDeriv (Γ + Δ) ψ := by
  rw [add_comm]; exact lolliElim (lolliIntro hψ) hφ

/-- Functorial variable renaming on IMALL natural deduction derivations. -/
theorem map {α : Type u} {β : Type v} (f : α → β)
    {Γ : Multiset (IMALLFormula α)} {φ : IMALLFormula α} (h : IMALLDeriv Γ φ) :
    IMALLDeriv (Γ.map (IMALLFormula.map f)) (φ.map f) := by
  induction h with
  | id φ => simpa using id (φ.map f)
  | lolliIntro _ ih => exact lolliIntro (by simpa using ih)
  | lolliElim _ _ ih₁ ih₂ => simpa using lolliElim ih₁ ih₂
  | tensorIntro _ _ ih₁ ih₂ => simpa using tensorIntro ih₁ ih₂
  | tensorElim _ _ ih₁ ih₂ => rw [Multiset.map_add]; exact tensorElim ih₁ (by simpa using ih₂)
  | plusInl _ ih => exact plusInl ih
  | plusInr _ ih => exact plusInr ih
  | plusElim _ _ _ ih₁ ih₂ ih₃ =>
      rw [Multiset.map_add]; exact plusElim ih₁ (by simpa using ih₂) (by simpa using ih₃)
  | withIntro _ _ ih₁ ih₂ => exact withIntro ih₁ ih₂
  | withFst _ ih => exact withFst ih
  | withSnd _ ih => exact withSnd ih
  | oneIntro => exact oneIntro
  | oneElim _ _ ih₁ ih₂ => simpa using oneElim ih₁ ih₂
  | zeroElim _ ih => exact zeroElim ih

/-- Derived context absorption under `0`: from `Γ ⊢ 0`, derive `Γ + Δ ⊢ φ` for any context `Δ`. -/
theorem zeroElim_add {α : Type u} {Γ : Multiset (IMALLFormula α)}
    (h : IMALLDeriv Γ IMALLFormula.zero) (Δ : Multiset (IMALLFormula α))
    (φ : IMALLFormula α) : IMALLDeriv (Γ + Δ) φ := by
  induction Δ using Multiset.induction_on generalizing φ with
  | empty => simpa using zeroElim h
  | cons ψ Δ' ih =>
      have hImp := lolliElim (ih (IMALLFormula.lolli ψ φ)) (id ψ)
      rwa [add_assoc, add_comm Δ' {ψ}, Multiset.singleton_add] at hImp

end IMALLDeriv

/-! ### Linear Atomic Bases and Base Derivability -/

/-- An atomic natural deduction rule in Bierman–Negri grouped format over `α`: a conclusion atom
`concl` together with a list of premise groups, where premises in the same inner list share a
common multiset context and distinct outer groups have their contexts summed. -/
@[ext]
structure LinearAtomicRule (α : Type u) where
  /-- The atomic conclusion of the rule. -/
  concl : α
  /-- Grouped premises `(discharged, subgoal)` of the rule. -/
  premises : List (List (Multiset α × α))
  deriving DecidableEq

namespace LinearAtomicRule

/-- Zero-premise atomic rule concluding `p`. -/
def axiomRule {α : Type u} (p : α) : LinearAtomicRule α := ⟨p, []⟩

/-- Atomic inference rule concluding `p` from grouped discharged-hypothesis premises. -/
def rule {α : Type u} (p : α) (premises : List (List (Multiset α × α))) : LinearAtomicRule α :=
  ⟨p, premises⟩

@[simp] theorem axiomRule_concl {α : Type u} (p : α) : (axiomRule p).concl = p := rfl

@[simp] theorem axiomRule_premises {α : Type u} (p : α) : (axiomRule p).premises = [] := rfl

@[simp] theorem rule_concl {α : Type u} (p : α) (premises : List (List (Multiset α × α))) :
    (rule p premises).concl = p := rfl

@[simp] theorem rule_premises {α : Type u} (p : α) (premises : List (List (Multiset α × α))) :
    (rule p premises).premises = premises := rfl

end LinearAtomicRule

/-- A linear atomic base is a set of grouped atomic natural deduction rules. -/
abbrev LinearAtomicBase (α : Type u) := Set (LinearAtomicRule α)

/-- Linear derivability `LinearBaseDerives B S p` (`S ⊢_B p`) of an atom `p` from a multiset of
atomic resources `S` in a base `B`. -/
inductive LinearBaseDerives {α : Type u} (B : LinearAtomicBase α) : Multiset α → α → Prop where
  /-- Reflexivity / atomic assumption `{p} ⊢_B p`. -/
  | ref (p : α) : LinearBaseDerives B {p} p
  /-- Application of a zero-premise atomic rule `axiomRule p ∈ B` to derive `0 ⊢_B p`. -/
  | axiomApp {p : α} (h : LinearAtomicRule.axiomRule p ∈ B) : LinearBaseDerives B 0 p
  /-- Application of a grouped atomic rule `rule p groups ∈ B` summing group contexts `C i`. -/
  | ruleApp {p : α} {groups : List (List (Multiset α × α))}
      (h : LinearAtomicRule.rule p groups ∈ B) (C : Fin groups.length → Multiset α)
      (hpre : ∀ i : Fin groups.length, ∀ pr ∈ groups[i],
        LinearBaseDerives B (C i + pr.1) pr.2) :
      LinearBaseDerives B (∑ i : Fin groups.length, C i) p

namespace LinearBaseDerives

/-- Monotonicity of base derivability under base extension `B ⊆ C`. -/
theorem mono_base {α : Type u} {B C : LinearAtomicBase α} (hBC : B ⊆ C)
    {S : Multiset α} {p : α} (h : LinearBaseDerives B S p) : LinearBaseDerives C S p := by
  induction h with
  | ref p => exact ref p
  | axiomApp hp => exact axiomApp (hBC hp)
  | ruleApp hr ctx _ ih => exact ruleApp (hBC hr) ctx ih

/-- List-indexed helper for `LinearBaseDerives.ruleApp`, pairing each premise group with its
local multiset context. -/
theorem ruleAppList {α : Type u} {B : LinearAtomicBase α} {p : α}
    (groups : List (Multiset α × List (Multiset α × α)))
    (h : LinearAtomicRule.rule p (groups.map Prod.snd) ∈ B)
    (hpre : ∀ g ∈ groups, ∀ pr ∈ g.2, LinearBaseDerives B (g.1 + pr.1) pr.2) :
    LinearBaseDerives B (groups.map Prod.fst).sum p := by
  have hlen : (groups.map Prod.snd).length = groups.length := List.length_map _
  let C : Fin (groups.map Prod.snd).length → Multiset α := fun i ↦ (groups[i.1]'(hlen ▸ i.2)).1
  have hsum : (∑ i : Fin (groups.map Prod.snd).length, C i) = (groups.map Prod.fst).sum := by
    rw [← Fin.sum_ofFn]; congr 1
    exact List.ext_get (by simp) fun i _ _ ↦ by simp [C]
  rw [← hsum]
  refine ruleApp h C fun i pr hpr ↦
    hpre _ (List.getElem_mem _) pr (by simpa using hpr)

private lemma ruleApp_one {α : Type u} {B : LinearAtomicBase α} {p : α}
    (S : Multiset α) (prems : List (Multiset α × α))
    (h : LinearAtomicRule.rule p [prems] ∈ B)
    (hpre : ∀ pr ∈ prems, LinearBaseDerives B (S + pr.1) pr.2) :
    LinearBaseDerives B S p := by
  simpa using ruleAppList [(S, prems)] h fun g hg pr hpr ↦ by
    rcases List.mem_singleton.mp hg with rfl; exact hpre pr hpr

private lemma ruleApp_one_single {α : Type u} {B : LinearAtomicBase α} {p : α}
    (S P : Multiset α) (q : α) (h : LinearAtomicRule.rule p [[(P, q)]] ∈ B)
    (hpre : LinearBaseDerives B (S + P) q) : LinearBaseDerives B S p :=
  ruleApp_one S [(P, q)] h fun _ hpr ↦ (List.mem_singleton.mp hpr) ▸ hpre

private lemma ruleApp_two_single {α : Type u} {B : LinearAtomicBase α} {p : α}
    (S₁ S₂ P₁ P₂ : Multiset α) (q₁ q₂ : α)
    (h : LinearAtomicRule.rule p [[(P₁, q₁)], [(P₂, q₂)]] ∈ B)
    (hpre₁ : LinearBaseDerives B (S₁ + P₁) q₁) (hpre₂ : LinearBaseDerives B (S₂ + P₂) q₂) :
    LinearBaseDerives B (S₁ + S₂) p := by
  simpa using ruleAppList [(S₁, [(P₁, q₁)]), (S₂, [(P₂, q₂)])] h fun g hg _ hpr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> rw [List.mem_singleton.mp hpr]
    · exact hpre₁
    · exact hpre₂

end LinearBaseDerives

/-! ### Base-Extension Semantics for IMALL -/

namespace IMALLFormula

/-- Base-extension support `BaseSupports B S φ` (`B; S ⊩ φ`) of an IMALL formula `φ` relative to
atomic base `B` and atomic resource multiset `S`. -/
def BaseSupports {α : Type u} (B : LinearAtomicBase α) :
    Multiset α → IMALLFormula α → Prop
  | S, var p => LinearBaseDerives B S p
  | S, lolli φ ψ =>
      ∀ C : LinearAtomicBase α, B ⊆ C →
        ∀ U : Multiset α, BaseSupports C U φ → BaseSupports C (S + U) ψ
  | S, tensor φ ψ =>
      ∀ C : LinearAtomicBase α, B ⊆ C →
        ∀ U : Multiset α, ∀ p : α,
          (∀ D : LinearAtomicBase α, C ⊆ D →
            ∀ V : Multiset α,
              (∃ V₁ V₂, V = V₁ + V₂ ∧ BaseSupports D V₁ φ ∧ BaseSupports D V₂ ψ) →
              LinearBaseDerives D (U + V) p) →
          LinearBaseDerives C (S + U) p
  | S, plus φ ψ =>
      ∀ C : LinearAtomicBase α, B ⊆ C →
        ∀ U : Multiset α, ∀ p : α,
          (∀ D : LinearAtomicBase α, C ⊆ D →
            ∀ V : Multiset α, BaseSupports D V φ → LinearBaseDerives D (U + V) p) →
          (∀ D : LinearAtomicBase α, C ⊆ D →
            ∀ V : Multiset α, BaseSupports D V ψ → LinearBaseDerives D (U + V) p) →
          LinearBaseDerives C (S + U) p
  | S, «with» φ ψ => BaseSupports B S φ ∧ BaseSupports B S ψ
  | S, one =>
      ∀ C : LinearAtomicBase α, B ⊆ C →
        ∀ U : Multiset α, ∀ p : α,
          LinearBaseDerives C U p → LinearBaseDerives C (S + U) p
  | S, zero =>
      ∀ C : LinearAtomicBase α, B ⊆ C →
        ∀ U : Multiset α, ∀ p : α, LinearBaseDerives C (S + U) p

@[simp] theorem baseSupports_var {α : Type u} (B : LinearAtomicBase α) (S : Multiset α) (p : α) :
    BaseSupports B S (var p) ↔ LinearBaseDerives B S p := Iff.rfl

@[simp] theorem baseSupports_lolli {α : Type u} (B : LinearAtomicBase α) (S : Multiset α)
    (φ ψ : IMALLFormula α) :
    BaseSupports B S (lolli φ ψ) ↔
      ∀ C : LinearAtomicBase α, B ⊆ C →
        ∀ U : Multiset α, BaseSupports C U φ → BaseSupports C (S + U) ψ := Iff.rfl

@[simp] theorem baseSupports_tensor {α : Type u} (B : LinearAtomicBase α) (S : Multiset α)
    (φ ψ : IMALLFormula α) :
    BaseSupports B S (tensor φ ψ) ↔
      ∀ C : LinearAtomicBase α, B ⊆ C →
        ∀ U : Multiset α, ∀ p : α,
          (∀ D : LinearAtomicBase α, C ⊆ D →
            ∀ V : Multiset α,
              (∃ V₁ V₂, V = V₁ + V₂ ∧ BaseSupports D V₁ φ ∧ BaseSupports D V₂ ψ) →
              LinearBaseDerives D (U + V) p) →
          LinearBaseDerives C (S + U) p := Iff.rfl

@[simp] theorem baseSupports_plus {α : Type u} (B : LinearAtomicBase α) (S : Multiset α)
    (φ ψ : IMALLFormula α) :
    BaseSupports B S (plus φ ψ) ↔
      ∀ C : LinearAtomicBase α, B ⊆ C →
        ∀ U : Multiset α, ∀ p : α,
          (∀ D : LinearAtomicBase α, C ⊆ D →
            ∀ V : Multiset α, BaseSupports D V φ → LinearBaseDerives D (U + V) p) →
          (∀ D : LinearAtomicBase α, C ⊆ D →
            ∀ V : Multiset α, BaseSupports D V ψ → LinearBaseDerives D (U + V) p) →
          LinearBaseDerives C (S + U) p := Iff.rfl

@[simp] theorem baseSupports_with {α : Type u} (B : LinearAtomicBase α) (S : Multiset α)
    (φ ψ : IMALLFormula α) :
    BaseSupports B S («with» φ ψ) ↔ BaseSupports B S φ ∧ BaseSupports B S ψ := Iff.rfl

@[simp] theorem baseSupports_one {α : Type u} (B : LinearAtomicBase α) (S : Multiset α) :
    BaseSupports B S one ↔
      ∀ C : LinearAtomicBase α, B ⊆ C →
        ∀ U : Multiset α, ∀ p : α,
          LinearBaseDerives C U p → LinearBaseDerives C (S + U) p := Iff.rfl

@[simp] theorem baseSupports_zero {α : Type u} (B : LinearAtomicBase α) (S : Multiset α) :
    BaseSupports B S zero ↔
      ∀ C : LinearAtomicBase α, B ⊆ C →
        ∀ U : Multiset α, ∀ p : α, LinearBaseDerives C (S + U) p := Iff.rfl

/-- Characterization of `BaseSupports B S zero` without quantifying over extensions `C ⊇ B`. -/
theorem baseSupports_zero_iff_forall_add {α : Type u} (B : LinearAtomicBase α) (S : Multiset α) :
    BaseSupports B S zero ↔ ∀ U : Multiset α, ∀ p : α, LinearBaseDerives B (S + U) p :=
  ⟨fun h U p ↦ h B Set.Subset.rfl U p, fun h _ hBC U p ↦ (h U p).mono_base hBC⟩

/-- Monotonicity of `BaseSupports` under base extension `B ⊆ C`. -/
theorem BaseSupports.mono_base {α : Type u} {B C : LinearAtomicBase α} (hBC : B ⊆ C)
    {S : Multiset α} {φ : IMALLFormula α} (h : BaseSupports B S φ) : BaseSupports C S φ := by
  induction φ generalizing B C S with
  | var p => exact LinearBaseDerives.mono_base hBC h
  | lolli _ _ _ _ => exact fun D hCD U hU ↦ h D (hBC.trans hCD) U hU
  | tensor _ _ _ _ => exact fun D hCD U p hpre ↦ h D (hBC.trans hCD) U p hpre
  | plus _ _ _ _ => exact fun D hCD U p h₁ h₂ ↦ h D (hBC.trans hCD) U p h₁ h₂
  | «with» _ _ ih₁ ih₂ => exact ⟨ih₁ hBC h.1, ih₂ hBC h.2⟩
  | one => exact fun D hCD U p hp ↦ h D (hBC.trans hCD) U p hp
  | zero => exact fun D hCD U p ↦ h D (hBC.trans hCD) U p

private def LiftSupport {α : Type u} (R : LinearAtomicBase α → Multiset α → Prop)
    (C : LinearAtomicBase α) (U : Multiset α) (χ : IMALLFormula α) : Prop :=
  ∀ D : LinearAtomicBase α, C ⊆ D → ∀ V : Multiset α, R D V → BaseSupports D (U + V) χ

private lemma liftSupport_lolli {α : Type u} {R : LinearAtomicBase α → Multiset α → Prop}
    {C : LinearAtomicBase α} {U W : Multiset α} {χ₁ χ₂ : IMALLFormula α}
    (h : LiftSupport R C U (lolli χ₁ χ₂)) (hW : BaseSupports C W χ₁) :
    LiftSupport R C (U + W) χ₂ := fun D hCD V hV ↦ by
  simpa [add_right_comm] using (h D hCD V hV) D Set.Subset.rfl W (hW.mono_base hCD)

private lemma liftSupport_tensor {α : Type u} {R : LinearAtomicBase α → Multiset α → Prop}
    {C : LinearAtomicBase α} {U W : Multiset α} {χ₁ χ₂ : IMALLFormula α} {p : α}
    (h : LiftSupport R C U (tensor χ₁ χ₂))
    (hpre : ∀ D : LinearAtomicBase α, C ⊆ D → ∀ V : Multiset α,
      (∃ V₁ V₂, V = V₁ + V₂ ∧ BaseSupports D V₁ χ₁ ∧ BaseSupports D V₂ χ₂) →
      LinearBaseDerives D (W + V) p) :
    LiftSupport R C (U + W) (var p) := fun D hCD V hV ↦ by
  simpa [add_right_comm] using (h D hCD V hV) D Set.Subset.rfl W p
    fun E hDE V' hV' ↦ hpre E (hCD.trans hDE) V' hV'

private lemma liftSupport_plus {α : Type u} {R : LinearAtomicBase α → Multiset α → Prop}
    {C : LinearAtomicBase α} {U W : Multiset α} {χ₁ χ₂ : IMALLFormula α} {p : α}
    (h : LiftSupport R C U (plus χ₁ χ₂))
    (h₁ : ∀ D : LinearAtomicBase α, C ⊆ D →
      ∀ V : Multiset α, BaseSupports D V χ₁ → LinearBaseDerives D (W + V) p)
    (h₂ : ∀ D : LinearAtomicBase α, C ⊆ D →
      ∀ V : Multiset α, BaseSupports D V χ₂ → LinearBaseDerives D (W + V) p) :
    LiftSupport R C (U + W) (var p) := fun D hCD V hV ↦ by
  simpa [add_right_comm] using (h D hCD V hV) D Set.Subset.rfl W p
    (fun E hDE V' hV' ↦ h₁ E (hCD.trans hDE) V' hV')
    (fun E hDE V' hV' ↦ h₂ E (hCD.trans hDE) V' hV')

private lemma baseSupports_lift_elim {α : Type u} {B : LinearAtomicBase α} {S₁ : Multiset α}
    {R₁ R₂ : LinearAtomicBase α → Multiset α → Prop}
    (hElim : ∀ C : LinearAtomicBase α, B ⊆ C →
      ∀ U : Multiset α, ∀ p : α,
        LiftSupport R₁ C U (var p) → LiftSupport R₂ C U (var p) →
        LinearBaseDerives C (S₁ + U) p)
    (S₂ : Multiset α) (χ : IMALLFormula α)
    (h₁ : LiftSupport R₁ B S₂ χ) (h₂ : LiftSupport R₂ B S₂ χ) :
    BaseSupports B (S₁ + S₂) χ := by
  induction χ generalizing B S₁ S₂ with
  | var p => exact hElim B Set.Subset.rfl S₂ p h₁ h₂
  | lolli _ _ _ ih₂ =>
      intro C hBC W hW; rw [add_assoc]
      exact ih₂ (fun D hCD ↦ hElim D (hBC.trans hCD)) (S₂ + W)
        (liftSupport_lolli (fun D hCD ↦ h₁ D (hBC.trans hCD)) hW)
        (liftSupport_lolli (fun D hCD ↦ h₂ D (hBC.trans hCD)) hW)
  | tensor _ _ _ _ =>
      intro C hBC W p hχ; rw [add_assoc]
      exact hElim C hBC (S₂ + W) p
        (liftSupport_tensor (fun D hCD ↦ h₁ D (hBC.trans hCD)) hχ)
        (liftSupport_tensor (fun D hCD ↦ h₂ D (hBC.trans hCD)) hχ)
  | plus _ _ _ _ =>
      intro C hBC W p hL hR; rw [add_assoc]
      exact hElim C hBC (S₂ + W) p
        (liftSupport_plus (fun D hCD ↦ h₁ D (hBC.trans hCD)) hL hR)
        (liftSupport_plus (fun D hCD ↦ h₂ D (hBC.trans hCD)) hL hR)
  | «with» _ _ ih₁ ih₂ =>
      exact ⟨ih₁ hElim S₂ (fun D hBD V hV ↦ (h₁ D hBD V hV).1)
          (fun D hBD V hV ↦ (h₂ D hBD V hV).1),
        ih₂ hElim S₂ (fun D hBD V hV ↦ (h₁ D hBD V hV).2)
          (fun D hBD V hV ↦ (h₂ D hBD V hV).2)⟩
  | one =>
      intro C hBC W p hp; rw [add_assoc]
      exact hElim C hBC (S₂ + W) p
        (fun D hCD V hV ↦ by
          simpa [add_right_comm] using
            (h₁ D (hBC.trans hCD) V hV) D Set.Subset.rfl W p (hp.mono_base hCD))
        (fun D hCD V hV ↦ by
          simpa [add_right_comm] using
            (h₂ D (hBC.trans hCD) V hV) D Set.Subset.rfl W p (hp.mono_base hCD))
  | zero =>
      intro C hBC W p; rw [add_assoc]
      exact hElim C hBC (S₂ + W) p
        (fun D hCD V hV ↦ by
          simpa [add_right_comm] using (h₁ D (hBC.trans hCD) V hV) D Set.Subset.rfl W p)
        (fun D hCD V hV ↦ by
          simpa [add_right_comm] using (h₂ D (hBC.trans hCD) V hV) D Set.Subset.rfl W p)

/-- General elimination principle for `tensor` in `BaseSupports` with arbitrary formula
conclusion `χ`. -/
theorem BaseSupports.tensor_elim {α : Type u} {B : LinearAtomicBase α} {S₁ S₂ : Multiset α}
    {φ ψ χ : IMALLFormula α} (h : BaseSupports B S₁ (tensor φ ψ))
    (hpre : ∀ C : LinearAtomicBase α, B ⊆ C →
      ∀ V₁ V₂ : Multiset α, BaseSupports C V₁ φ → BaseSupports C V₂ ψ →
        BaseSupports C (S₂ + (V₁ + V₂)) χ) :
    BaseSupports B (S₁ + S₂) χ := by
  let R : LinearAtomicBase α → Multiset α → Prop :=
    fun D V ↦ ∃ V₁ V₂, V = V₁ + V₂ ∧ BaseSupports D V₁ φ ∧ BaseSupports D V₂ ψ
  refine baseSupports_lift_elim (R₁ := R) (R₂ := R)
    (fun C hBC U p hL _ ↦ h C hBC U p hL) S₂ χ ?_ ?_ <;>
    exact fun D hBD V ⟨V₁, V₂, hV, h₁, h₂⟩ ↦ hV ▸ hpre D hBD V₁ V₂ h₁ h₂

/-- General elimination principle for `plus` in `BaseSupports` with arbitrary formula
conclusion `χ`. -/
theorem BaseSupports.plus_elim {α : Type u} {B : LinearAtomicBase α} {S₁ S₂ : Multiset α}
    {φ ψ χ : IMALLFormula α} (h : BaseSupports B S₁ (plus φ ψ))
    (hφ : ∀ C : LinearAtomicBase α, B ⊆ C →
      ∀ V : Multiset α, BaseSupports C V φ → BaseSupports C (S₂ + V) χ)
    (hψ : ∀ C : LinearAtomicBase α, B ⊆ C →
      ∀ V : Multiset α, BaseSupports C V ψ → BaseSupports C (S₂ + V) χ) :
    BaseSupports B (S₁ + S₂) χ :=
  baseSupports_lift_elim (R₁ := fun D V ↦ BaseSupports D V φ)
    (R₂ := fun D V ↦ BaseSupports D V ψ)
    (fun C hBC U p hL hR ↦ h C hBC U p hL hR) S₂ χ hφ hψ

/-- General elimination principle for `one` in `BaseSupports` with arbitrary formula
conclusion `χ`. -/
theorem BaseSupports.one_elim {α : Type u} {B : LinearAtomicBase α} {S₁ S₂ : Multiset α}
    {χ : IMALLFormula α} (h : BaseSupports B S₁ one) (hχ : BaseSupports B S₂ χ) :
    BaseSupports B (S₁ + S₂) χ := by
  let R : LinearAtomicBase α → Multiset α → Prop := fun _ V ↦ V = 0
  refine baseSupports_lift_elim (R₁ := R) (R₂ := R)
    (fun C hBC U p hL _ ↦ h C hBC U p (by simpa using hL C Set.Subset.rfl 0 rfl)) S₂ χ ?_ ?_ <;>
    exact fun D hBD V hV ↦ by subst hV; simpa using hχ.mono_base hBD

/-- General elimination principle for `zero` in `BaseSupports` with arbitrary formula
conclusion `φ`. -/
theorem BaseSupports.zero_elim {α : Type u} {B : LinearAtomicBase α} {S : Multiset α}
    (h : BaseSupports B S zero) (φ : IMALLFormula α) : BaseSupports B S φ := by
  let R : LinearAtomicBase α → Multiset α → Prop := fun _ _ ↦ False
  simpa using baseSupports_lift_elim (R₁ := R) (R₂ := R)
    (fun C hBC U p _ _ ↦ h C hBC U p) 0 φ
    (fun _ _ _ hF ↦ False.elim hF) (fun _ _ _ hF ↦ False.elim hF)

/-- Context support `BaseSupportsCtx B S Γ` (`B; S ⊩ Γ`) lifting `BaseSupports` to multiset
contexts by partitioning the atomic resource multiset `S` across `Γ`. -/
inductive BaseSupportsCtx {α : Type u} (B : LinearAtomicBase α) :
    Multiset α → Multiset (IMALLFormula α) → Prop where
  /-- Empty context `0` is supported by empty resource multiset `0`. -/
  | empty : BaseSupportsCtx B 0 0
  /-- Consing `φ` onto `Γ` sums their supporting resource multisets `U + V`. -/
  | cons {U V : Multiset α} {φ : IMALLFormula α} {Γ : Multiset (IMALLFormula α)} :
      BaseSupports B U φ → BaseSupportsCtx B V Γ → BaseSupportsCtx B (U + V) (φ ::ₘ Γ)

@[simp] theorem baseSupportsCtx_zero {α : Type u} (B : LinearAtomicBase α) (S : Multiset α) :
    BaseSupportsCtx B S 0 ↔ S = 0 := by
  constructor
  · suffices ∀ Δ, BaseSupportsCtx B S Δ → Δ = 0 → S = 0 from fun h ↦ this 0 h rfl
    intro Δ h
    induction h with
    | empty => intro _; rfl
    | cons _ _ _ => intro hEq; exact False.elim (Multiset.zero_ne_cons hEq.symm)
  · rintro rfl; exact BaseSupportsCtx.empty

/-- Decomposition of `BaseSupportsCtx B S (φ ::ₘ Γ)` into supporting resource multisets for `φ`
and `Γ`. -/
theorem baseSupportsCtx_cons {α : Type u} (B : LinearAtomicBase α) (S : Multiset α)
    (φ : IMALLFormula α) (Γ : Multiset (IMALLFormula α)) :
    BaseSupportsCtx B S (φ ::ₘ Γ) ↔
      ∃ U V, S = U + V ∧ BaseSupports B U φ ∧ BaseSupportsCtx B V Γ := by
  constructor
  · suffices ∀ Δ, BaseSupportsCtx B S Δ → ∀ φ Γ, Δ = φ ::ₘ Γ →
        ∃ U V, S = U + V ∧ BaseSupports B U φ ∧ BaseSupportsCtx B V Γ from
      fun h ↦ this (φ ::ₘ Γ) h φ Γ rfl
    intro Δ h
    induction h with
    | empty => intro φ Γ hEq; exact False.elim (Multiset.zero_ne_cons hEq)
    | @cons U V ψ Γ' hU hV ih =>
        intro φ Γ hEq
        rcases Multiset.cons_eq_cons.mp hEq with ⟨rfl, rfl⟩ | ⟨_, Γ'', hΓ', hΓ⟩
        · exact ⟨U, V, rfl, hU, hV⟩
        · rcases ih φ Γ'' hΓ' with ⟨U₁, V₁, rfl, hU₁, hV₁⟩
          exact ⟨U₁, U + V₁, add_left_comm U U₁ V₁, hU₁, hΓ ▸ BaseSupportsCtx.cons hU hV₁⟩
  · rintro ⟨U, V, rfl, hU, hV⟩; exact BaseSupportsCtx.cons hU hV

@[simp] theorem baseSupportsCtx_singleton {α : Type u} (B : LinearAtomicBase α) (S : Multiset α)
    (φ : IMALLFormula α) : BaseSupportsCtx B S {φ} ↔ BaseSupports B S φ := by
  rw [show ({φ} : Multiset (IMALLFormula α)) = φ ::ₘ 0 from rfl, baseSupportsCtx_cons]
  constructor
  · rintro ⟨U, V, rfl, hU, hV⟩; rw [baseSupportsCtx_zero] at hV; subst hV; simpa using hU
  · intro h; exact ⟨S, 0, (add_zero S).symm, h, BaseSupportsCtx.empty⟩

@[simp] theorem baseSupportsCtx_add {α : Type u} (B : LinearAtomicBase α) (S : Multiset α)
    (Γ Δ : Multiset (IMALLFormula α)) :
    BaseSupportsCtx B S (Γ + Δ) ↔
      ∃ U V, S = U + V ∧ BaseSupportsCtx B U Γ ∧ BaseSupportsCtx B V Δ := by
  induction Γ using Multiset.induction_on generalizing S with
  | empty =>
      simp only [zero_add, baseSupportsCtx_zero]
      exact ⟨fun h ↦ ⟨0, S, (zero_add S).symm, rfl, h⟩,
        by rintro ⟨U, V, rfl, rfl, hV⟩; simpa using hV⟩
  | cons φ Γ' ih =>
      rw [Multiset.cons_add, baseSupportsCtx_cons]
      constructor
      · rintro ⟨U₁, W, rfl, hU₁, hW⟩
        rcases (ih W).mp hW with ⟨U₂, V, rfl, hU₂, hV⟩
        exact ⟨U₁ + U₂, V, (add_assoc U₁ U₂ V).symm, BaseSupportsCtx.cons hU₁ hU₂, hV⟩
      · rintro ⟨U, V, rfl, hU, hV⟩
        rcases (baseSupportsCtx_cons B U φ Γ').mp hU with ⟨U₁, U₂, rfl, hU₁, hU₂⟩
        exact ⟨U₁, U₂ + V, add_assoc U₁ U₂ V, hU₁, (ih (U₂ + V)).mpr ⟨U₂, V, rfl, hU₂, hV⟩⟩

/-- Monotonicity of context support `BaseSupportsCtx` under base extension `B ⊆ C`. -/
theorem BaseSupportsCtx.mono_base {α : Type u} {B C : LinearAtomicBase α} (hBC : B ⊆ C)
    {S : Multiset α} {Γ : Multiset (IMALLFormula α)} (h : BaseSupportsCtx B S Γ) :
    BaseSupportsCtx C S Γ := by
  induction h with
  | empty => exact BaseSupportsCtx.empty
  | cons hU _ ih => exact BaseSupportsCtx.cons (hU.mono_base hBC) ih

/-- Semantic entailment `BaseEntailsIn B S Γ φ` (`Γ ⊩_B^S φ`): in every base extension
`C ⊇ B`, any resource multiset `U` supporting `Γ` combines with `S` to support `φ`. -/
def BaseEntailsIn {α : Type u} (B : LinearAtomicBase α) (S : Multiset α)
    (Γ : Multiset (IMALLFormula α)) (φ : IMALLFormula α) : Prop :=
  ∀ C : LinearAtomicBase α, B ⊆ C → ∀ U : Multiset α, BaseSupportsCtx C U Γ →
    BaseSupports C (S + U) φ

/-- Valid semantic entailment `BaseEntails Γ φ` (`Γ ⊩ φ`): `BaseEntailsIn B 0 Γ φ` for every
atomic base `B`. -/
def BaseEntails {α : Type u} (Γ : Multiset (IMALLFormula α)) (φ : IMALLFormula α) : Prop :=
  ∀ B : LinearAtomicBase α, BaseEntailsIn B 0 Γ φ

end IMALLFormula

/-! ### Soundness of IMALL Natural Deduction -/

namespace IMALLDeriv

/-- Soundness of IMALL natural deduction with respect to base-extension semantics: every
derivable sequent `Γ ⊢ φ` is semantically valid (`Γ ⊩ φ`). -/
theorem baseEntails {α : Type u} {Γ : Multiset (IMALLFormula α)} {φ : IMALLFormula α}
    (h : IMALLDeriv Γ φ) : IMALLFormula.BaseEntails Γ φ := by
  intro B
  induction h with
  | id φ =>
      intro C _ U hU; rw [IMALLFormula.baseSupportsCtx_singleton] at hU; simpa using hU
  | lolliIntro _ ih =>
      intro C hBC U hU D hCD V hV
      simpa [add_comm] using
        ih D (hBC.trans hCD) (V + U) (IMALLFormula.BaseSupportsCtx.cons hV (hU.mono_base hCD))
  | lolliElim _ _ ih₁ ih₂ =>
      intro C hBC U hU
      obtain ⟨U₁, U₂, rfl, hU₁, hU₂⟩ := (IMALLFormula.baseSupportsCtx_add C U _ _).mp hU
      have hF := ih₁ C hBC U₁ hU₁; have hA := ih₂ C hBC U₂ hU₂
      simp only [zero_add] at hF hA ⊢; exact hF C Set.Subset.rfl U₂ hA
  | tensorIntro _ _ ih₁ ih₂ =>
      intro C hBC U hU
      obtain ⟨U₁, U₂, rfl, hU₁, hU₂⟩ := (IMALLFormula.baseSupportsCtx_add C U _ _).mp hU
      have hF₁ := ih₁ C hBC U₁ hU₁; have hF₂ := ih₂ C hBC U₂ hU₂
      simp only [zero_add] at hF₁ hF₂ ⊢
      intro D hCD W p hpre
      simpa [add_comm, add_assoc, add_left_comm] using
        hpre D Set.Subset.rfl (U₁ + U₂) ⟨U₁, U₂, rfl, hF₁.mono_base hCD, hF₂.mono_base hCD⟩
  | tensorElim _ _ ih₁ ih₂ =>
      intro C hBC U hU
      obtain ⟨U₁, U₂, rfl, hU₁, hU₂⟩ := (IMALLFormula.baseSupportsCtx_add C U _ _).mp hU
      have hP := ih₁ C hBC U₁ hU₁; simp only [zero_add] at hP ⊢
      refine hP.tensor_elim fun D hCD V₁ V₂ hV₁ hV₂ ↦ ?_
      simpa [add_comm, add_assoc, add_left_comm] using ih₂ D (hBC.trans hCD) (V₁ + (V₂ + U₂))
        (IMALLFormula.BaseSupportsCtx.cons hV₁
          (IMALLFormula.BaseSupportsCtx.cons hV₂ (hU₂.mono_base hCD)))
  | plusInl _ ih =>
      intro C hBC U hU D hCD W p hL _
      have hF := ih C hBC U hU; simp only [zero_add] at hF
      simpa [add_comm] using hL D Set.Subset.rfl U (hF.mono_base hCD)
  | plusInr _ ih =>
      intro C hBC U hU D hCD W p _ hR
      have hF := ih C hBC U hU; simp only [zero_add] at hF
      simpa [add_comm] using hR D Set.Subset.rfl U (hF.mono_base hCD)
  | plusElim _ _ _ ih₁ ih₂ ih₃ =>
      intro C hBC U hU
      obtain ⟨U₁, U₂, rfl, hU₁, hU₂⟩ := (IMALLFormula.baseSupportsCtx_add C U _ _).mp hU
      have hS := ih₁ C hBC U₁ hU₁; simp only [zero_add] at hS ⊢
      refine hS.plus_elim
        (fun D hCD V hV ↦ by
          simpa [add_comm] using ih₂ D (hBC.trans hCD) (V + U₂)
            (IMALLFormula.BaseSupportsCtx.cons hV (hU₂.mono_base hCD)))
        (fun D hCD V hV ↦ by
          simpa [add_comm] using ih₃ D (hBC.trans hCD) (V + U₂)
            (IMALLFormula.BaseSupportsCtx.cons hV (hU₂.mono_base hCD)))
  | withIntro _ _ ih₁ ih₂ => intro C hBC U hU; exact ⟨ih₁ C hBC U hU, ih₂ C hBC U hU⟩
  | withFst _ ih => intro C hBC U hU; exact (ih C hBC U hU).1
  | withSnd _ ih => intro C hBC U hU; exact (ih C hBC U hU).2
  | oneIntro =>
      intro C _ U hU; rw [IMALLFormula.baseSupportsCtx_zero] at hU; subst hU
      intro D _ W p hp; simpa using hp
  | oneElim _ _ ih₁ ih₂ =>
      intro C hBC U hU
      obtain ⟨U₁, U₂, rfl, hU₁, hU₂⟩ := (IMALLFormula.baseSupportsCtx_add C U _ _).mp hU
      have h1 := ih₁ C hBC U₁ hU₁; have h2 := ih₂ C hBC U₂ hU₂
      simp only [zero_add] at h1 h2 ⊢; exact h1.one_elim h2
  | zeroElim _ ih =>
      intro C hBC U hU
      have hZ := ih C hBC U hU; simp only [zero_add] at hZ ⊢; exact hZ.zero_elim _

end IMALLDeriv

/-! ### Sharpness of Surrounding-Resource Quantification in the Zero Clause -/

namespace IMALLFormula

private lemma allAxiomsBase_derives_eq {S : Multiset ℕ} {q : ℕ}
    (h : LinearBaseDerives (Set.range LinearAtomicRule.axiomRule) S q) :
    S = 0 ∨ S = {q} := by
  induction h with
  | ref p => exact Or.inr rfl
  | axiomApp _ => exact Or.inl rfl
  | @ruleApp p groups hmem C _ _ =>
      rcases hmem with ⟨n, hn⟩
      have hgroups : groups = [] := by simpa using (congrArg LinearAtomicRule.premises hn).symm
      subst hgroups; exact Or.inl rfl

/-- Counterexample showing why the `(0)` clause requires quantification over surrounding resource
multisets `U`: the sequent `{0, var 0} ⊢ var 1` is derivable in IMALL, yet on the base
`B = Set.range LinearAtomicRule.axiomRule` over `ℕ`, `0` derives every atom (`∀ p, 0 ⊢_B p`) and
`{0}` derives `0`, while `{0} ⊢_B 1` fails. -/
theorem not_sound_atomicZero_clause :
    IMALLDeriv (zero ::ₘ var 0 ::ₘ 0) (var (1 : ℕ)) ∧
      ∃ B : LinearAtomicBase ℕ,
        (∀ p : ℕ, LinearBaseDerives B 0 p) ∧
        LinearBaseDerives B {0} 0 ∧
        ¬ LinearBaseDerives B {0} 1 := by
  refine ⟨?_, Set.range LinearAtomicRule.axiomRule,
    fun p ↦ LinearBaseDerives.axiomApp ⟨p, rfl⟩, LinearBaseDerives.ref 0, fun hDer ↦ ?_⟩
  · have h0 : IMALLDeriv (zero ::ₘ var 0 ::ₘ 0) zero := by
      simpa using (IMALLDeriv.id (zero : IMALLFormula ℕ)).zeroElim_add {var 0} zero
    exact h0.zeroElim
  · rcases allAxiomsBase_derives_eq hDer with h0 | h1
    · exact Multiset.singleton_ne_zero 0 h0
    · exact absurd (Multiset.singleton_inj.mp h1) (by decide)

end IMALLFormula

/-! ### Completeness of IMALL Base-Extension Semantics -/

section Completeness

private def encodeFormula {α : Type*} (idx : α → ℕ) : IMALLFormula α → ℕ
  | .var p => Nat.pair 0 (idx p)
  | .lolli φ ψ => Nat.pair 1 (Nat.pair (encodeFormula idx φ) (encodeFormula idx ψ))
  | .tensor φ ψ => Nat.pair 2 (Nat.pair (encodeFormula idx φ) (encodeFormula idx ψ))
  | .plus φ ψ => Nat.pair 3 (Nat.pair (encodeFormula idx φ) (encodeFormula idx ψ))
  | .«with» φ ψ => Nat.pair 4 (Nat.pair (encodeFormula idx φ) (encodeFormula idx ψ))
  | .one => Nat.pair 5 0
  | .zero => Nat.pair 6 0

private lemma encodeFormula_bin_inj {α : Type*} {idx : α → ℕ} {t : ℕ}
    {φ₁ φ₂ ψ₁ ψ₂ : IMALLFormula α}
    (h : Nat.pair t (Nat.pair (encodeFormula idx φ₁) (encodeFormula idx φ₂)) =
         Nat.pair t (Nat.pair (encodeFormula idx ψ₁) (encodeFormula idx ψ₂))) :
    encodeFormula idx φ₁ = encodeFormula idx ψ₁ ∧
      encodeFormula idx φ₂ = encodeFormula idx ψ₂ :=
  Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2

private lemma encodeFormula_injective {α : Type*} {idx : α → ℕ}
    (hidx : Function.Injective idx) : Function.Injective (encodeFormula idx) := by
  intro φ
  induction φ with
  | var p =>
      intro ψ h; cases ψ <;> simp only [encodeFormula] at h
      case var q => exact congrArg IMALLFormula.var (hidx (Nat.pair_eq_pair.mp h).2)
      all_goals exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | lolli _ _ ih₁ ih₂ =>
      intro ψ h; cases ψ <;> simp only [encodeFormula] at h
      case lolli _ _ => have h' := encodeFormula_bin_inj h; exact congrArg₂ _ (ih₁ h'.1) (ih₂ h'.2)
      all_goals exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | tensor _ _ ih₁ ih₂ =>
      intro ψ h; cases ψ <;> simp only [encodeFormula] at h
      case tensor _ _ => have h' := encodeFormula_bin_inj h; exact congrArg₂ _ (ih₁ h'.1) (ih₂ h'.2)
      all_goals exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | plus _ _ ih₁ ih₂ =>
      intro ψ h; cases ψ <;> simp only [encodeFormula] at h
      case plus _ _ => have h' := encodeFormula_bin_inj h; exact congrArg₂ _ (ih₁ h'.1) (ih₂ h'.2)
      all_goals exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | «with» _ _ ih₁ ih₂ =>
      intro ψ h; cases ψ <;> simp only [encodeFormula] at h
      case «with» _ _ => have h' := encodeFormula_bin_inj h; exact congrArg₂ _ (ih₁ h'.1) (ih₂ h'.2)
      all_goals exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | one =>
      intro ψ h; cases ψ <;> simp only [encodeFormula] at h
      case one => rfl
      all_goals exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | zero =>
      intro ψ h; cases ψ <;> simp only [encodeFormula] at h
      case zero => rfl
      all_goals exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)

private lemma exists_map_subtype_of_varFinset_subset {α : Type u} [DecidableEq α]
    (V₀ : Finset α) (φ : IMALLFormula α) (h : φ.varFinset ⊆ V₀) :
    ∃ φ₀ : IMALLFormula V₀, φ₀.map Subtype.val = φ := by
  induction φ with
  | var p => exact ⟨.var ⟨p, h (Finset.mem_singleton_self p)⟩, rfl⟩
  | lolli _ _ ih₁ ih₂ =>
      obtain ⟨a, rfl⟩ := ih₁ (Finset.Subset.trans Finset.subset_union_left h)
      obtain ⟨b, rfl⟩ := ih₂ (Finset.Subset.trans Finset.subset_union_right h)
      exact ⟨.lolli a b, rfl⟩
  | tensor _ _ ih₁ ih₂ =>
      obtain ⟨a, rfl⟩ := ih₁ (Finset.Subset.trans Finset.subset_union_left h)
      obtain ⟨b, rfl⟩ := ih₂ (Finset.Subset.trans Finset.subset_union_right h)
      exact ⟨.tensor a b, rfl⟩
  | plus _ _ ih₁ ih₂ =>
      obtain ⟨a, rfl⟩ := ih₁ (Finset.Subset.trans Finset.subset_union_left h)
      obtain ⟨b, rfl⟩ := ih₂ (Finset.Subset.trans Finset.subset_union_right h)
      exact ⟨.plus a b, rfl⟩
  | «with» _ _ ih₁ ih₂ =>
      obtain ⟨a, rfl⟩ := ih₁ (Finset.Subset.trans Finset.subset_union_left h)
      obtain ⟨b, rfl⟩ := ih₂ (Finset.Subset.trans Finset.subset_union_right h)
      exact ⟨.«with» a b, rfl⟩
  | one => exact ⟨.one, rfl⟩
  | zero => exact ⟨.zero, rfl⟩

private lemma exists_ctx_map_subtype {α : Type u} [DecidableEq α]
    (V₀ : Finset α) (Γ : Multiset (IMALLFormula α)) (h : ∀ ψ ∈ Γ, ψ.varFinset ⊆ V₀) :
    ∃ Γ₀ : Multiset (IMALLFormula V₀), Γ₀.map (IMALLFormula.map Subtype.val) = Γ := by
  induction Γ using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons ψ Γ' ih =>
      obtain ⟨ψ₀, rfl⟩ := exists_map_subtype_of_varFinset_subset V₀ ψ
        (h ψ (Multiset.mem_cons_self ψ Γ'))
      obtain ⟨Γ'₀, rfl⟩ := ih (fun χ hχ ↦ h χ (Multiset.mem_cons_of_mem hχ))
      exact ⟨ψ₀ ::ₘ Γ'₀, by simp⟩

private inductive SimCode (α : Type u) (V₀ : Type*) where
  | lolliIntro (φ ψ : IMALLFormula V₀) | lolliElim (φ ψ : IMALLFormula V₀)
  | tensorIntro (φ ψ : IMALLFormula V₀) | tensorElim (φ ψ : IMALLFormula V₀) (p : α)
  | plusInl (φ ψ : IMALLFormula V₀) | plusInr (φ ψ : IMALLFormula V₀)
  | plusElim (φ ψ : IMALLFormula V₀) (p : α) | withIntro (φ ψ : IMALLFormula V₀)
  | withFst (φ ψ : IMALLFormula V₀) | withSnd (φ ψ : IMALLFormula V₀)
  | oneIntro | oneElim (p : α) | zeroElim (L : List α) (p : α)

private def SimCode.toRule {α : Type u} {V₀ : Type*} (atomOf : IMALLFormula V₀ → α) :
    SimCode α V₀ → LinearAtomicRule α
  | .lolliIntro φ ψ => LinearAtomicRule.rule (atomOf (.lolli φ ψ)) [[({atomOf φ}, atomOf ψ)]]
  | .lolliElim φ ψ => LinearAtomicRule.rule (atomOf ψ) [[(0, atomOf (.lolli φ ψ))], [(0, atomOf φ)]]
  | .tensorIntro φ ψ =>
      LinearAtomicRule.rule (atomOf (.tensor φ ψ)) [[(0, atomOf φ)], [(0, atomOf ψ)]]
  | .tensorElim φ ψ p =>
      LinearAtomicRule.rule p [[(0, atomOf (.tensor φ ψ))], [({atomOf φ, atomOf ψ}, p)]]
  | .plusInl φ ψ => LinearAtomicRule.rule (atomOf (.plus φ ψ)) [[(0, atomOf φ)]]
  | .plusInr φ ψ => LinearAtomicRule.rule (atomOf (.plus φ ψ)) [[(0, atomOf ψ)]]
  | .plusElim φ ψ p =>
      LinearAtomicRule.rule p [[(0, atomOf (.plus φ ψ))], [({atomOf φ}, p), ({atomOf ψ}, p)]]
  | .withIntro φ ψ =>
      LinearAtomicRule.rule (atomOf (.«with» φ ψ)) [[(0, atomOf φ), (0, atomOf ψ)]]
  | .withFst φ ψ => LinearAtomicRule.rule (atomOf φ) [[(0, atomOf (.«with» φ ψ))]]
  | .withSnd φ ψ => LinearAtomicRule.rule (atomOf ψ) [[(0, atomOf (.«with» φ ψ))]]
  | .oneIntro => LinearAtomicRule.axiomRule (atomOf .one)
  | .oneElim p => LinearAtomicRule.rule p [[(0, atomOf .one)], [(0, p)]]
  | .zeroElim L p => LinearAtomicRule.rule p ([(0, atomOf .zero)] :: L.map (fun q ↦ [(0, q)]))

private lemma sim_iff {α : Type u} {V₀ : Finset α}
    (atomOf : IMALLFormula V₀ → α) (hatomVar : ∀ v : V₀, atomOf (.var v) = v.1)
    (C : LinearAtomicBase α) (hC : Set.range (SimCode.toRule atomOf) ⊆ C)
    (ψ : IMALLFormula V₀) (S : Multiset α) :
    IMALLFormula.BaseSupports C S (ψ.map Subtype.val) ↔ LinearBaseDerives C S (atomOf ψ) := by
  induction ψ generalizing C S with
  | var v => simp [hatomVar v]
  | lolli ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [IMALLFormula.map_lolli, IMALLFormula.baseSupports_lolli]
      constructor
      · intro h
        have hSup₁ := (ih₁ C hC {atomOf ψ₁}).mpr (LinearBaseDerives.ref (atomOf ψ₁))
        have hDer₂ := (ih₂ C hC (S + {atomOf ψ₁})).mp (h C Set.Subset.rfl {atomOf ψ₁} hSup₁)
        exact LinearBaseDerives.ruleApp_one_single S {atomOf ψ₁} (atomOf ψ₂)
          (hC ⟨.lolliIntro ψ₁ ψ₂, rfl⟩) hDer₂
      · intro h D hCD U hU
        have hDer₁ := (ih₁ D (hC.trans hCD) U).mp hU
        exact (ih₂ D (hC.trans hCD) (S + U)).mpr
          (LinearBaseDerives.ruleApp_two_single S U 0 0 (atomOf (.lolli ψ₁ ψ₂)) (atomOf ψ₁)
            (hCD (hC ⟨.lolliElim ψ₁ ψ₂, rfl⟩))
            (by simpa using h.mono_base hCD) (by simpa using hDer₁))
  | tensor ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [IMALLFormula.map_tensor, IMALLFormula.baseSupports_tensor]
      constructor
      · intro h
        simpa using h C Set.Subset.rfl 0 (atomOf (.tensor ψ₁ ψ₂))
          fun D hCD V ⟨V₁, V₂, hV, h₁, h₂⟩ ↦ by
            rw [zero_add, hV]
            exact LinearBaseDerives.ruleApp_two_single V₁ V₂ 0 0 (atomOf ψ₁) (atomOf ψ₂)
              (hCD (hC ⟨.tensorIntro ψ₁ ψ₂, rfl⟩))
              (by simpa using (ih₁ D (hC.trans hCD) V₁).mp h₁)
              (by simpa using (ih₂ D (hC.trans hCD) V₂).mp h₂)
      · intro h D hCD U p hpre
        have hBody := hpre D Set.Subset.rfl {atomOf ψ₁, atomOf ψ₂}
          ⟨{atomOf ψ₁}, {atomOf ψ₂}, rfl,
            (ih₁ D (hC.trans hCD) {atomOf ψ₁}).mpr (LinearBaseDerives.ref _),
            (ih₂ D (hC.trans hCD) {atomOf ψ₂}).mpr (LinearBaseDerives.ref _)⟩
        exact LinearBaseDerives.ruleApp_two_single S U 0 {atomOf ψ₁, atomOf ψ₂}
          (atomOf (.tensor ψ₁ ψ₂)) p (hCD (hC ⟨.tensorElim ψ₁ ψ₂ p, rfl⟩))
          (by simpa using h.mono_base hCD) hBody
  | plus ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [IMALLFormula.map_plus, IMALLFormula.baseSupports_plus]
      constructor
      · intro h
        simpa using h C Set.Subset.rfl 0 (atomOf (.plus ψ₁ ψ₂))
          (fun D hCD V hV ↦ by
            rw [zero_add]
            exact LinearBaseDerives.ruleApp_one_single V 0 (atomOf ψ₁)
              (hCD (hC ⟨.plusInl ψ₁ ψ₂, rfl⟩))
              (by simpa using (ih₁ D (hC.trans hCD) V).mp hV))
          (fun D hCD V hV ↦ by
            rw [zero_add]
            exact LinearBaseDerives.ruleApp_one_single V 0 (atomOf ψ₂)
              (hCD (hC ⟨.plusInr ψ₁ ψ₂, rfl⟩))
              (by simpa using (ih₂ D (hC.trans hCD) V).mp hV))
      · intro h D hCD U p hL hR
        have h1 := hL D Set.Subset.rfl {atomOf ψ₁}
          ((ih₁ D (hC.trans hCD) {atomOf ψ₁}).mpr (LinearBaseDerives.ref _))
        have h2 := hR D Set.Subset.rfl {atomOf ψ₂}
          ((ih₂ D (hC.trans hCD) {atomOf ψ₂}).mpr (LinearBaseDerives.ref _))
        simpa using LinearBaseDerives.ruleAppList
          [(S, [(0, atomOf (.plus ψ₁ ψ₂))]), (U, [({atomOf ψ₁}, p), ({atomOf ψ₂}, p)])]
          (hCD (hC ⟨.plusElim ψ₁ ψ₂ p, rfl⟩)) fun g hg _ hpr ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · rw [List.mem_singleton.mp hpr]; simpa using h.mono_base hCD
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
              rcases hpr with rfl | rfl <;> assumption
  | «with» ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [IMALLFormula.map_with, IMALLFormula.baseSupports_with]
      constructor
      · rintro ⟨h₁, h₂⟩
        refine LinearBaseDerives.ruleApp_one S [(0, atomOf ψ₁), (0, atomOf ψ₂)]
          (hC ⟨.withIntro ψ₁ ψ₂, rfl⟩) fun _ hpr ↦ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl
        · simpa using (ih₁ C hC S).mp h₁
        · simpa using (ih₂ C hC S).mp h₂
      · intro h
        exact ⟨(ih₁ C hC S).mpr (LinearBaseDerives.ruleApp_one_single S 0 (atomOf (.«with» ψ₁ ψ₂))
            (hC ⟨.withFst ψ₁ ψ₂, rfl⟩) (by simpa using h)),
          (ih₂ C hC S).mpr (LinearBaseDerives.ruleApp_one_single S 0 (atomOf (.«with» ψ₁ ψ₂))
            (hC ⟨.withSnd ψ₁ ψ₂, rfl⟩) (by simpa using h))⟩
  | one =>
      simp only [IMALLFormula.map_one, IMALLFormula.baseSupports_one]
      constructor
      · intro h
        simpa using h C Set.Subset.rfl 0 (atomOf .one)
          (LinearBaseDerives.axiomApp (hC ⟨.oneIntro, rfl⟩))
      · intro h D hCD U p hp
        exact LinearBaseDerives.ruleApp_two_single S U 0 0 (atomOf .one) p
          (hCD (hC ⟨.oneElim p, rfl⟩)) (by simpa using h.mono_base hCD) (by simpa using hp)
  | zero =>
      simp only [IMALLFormula.map_zero, IMALLFormula.baseSupports_zero]
      constructor
      · intro h; simpa using h C Set.Subset.rfl 0 (atomOf .zero)
      · intro h D hCD U p
        let L : List α := U.toList
        let groups : List (Multiset α × List (Multiset α × α)) :=
          (S, [(0, atomOf .zero)]) :: L.map (fun q ↦ ({q}, [(0, q)]))
        have hMem : LinearAtomicRule.rule p (groups.map Prod.snd) ∈ D := by
          have hSnd : groups.map Prod.snd =
              [(0, atomOf .zero)] :: L.map (fun q ↦ [(0, q)]) := by
            simp [groups, Function.comp_def]
          rw [hSnd]; exact hCD (hC ⟨.zeroElim L p, rfl⟩)
        have hSum : (groups.map Prod.fst).sum = S + U := by
          simp [groups, L, Function.comp_def, Multiset.sum_map_singleton]
        rw [← hSum]
        refine LinearBaseDerives.ruleAppList groups hMem fun g hg _ hpr ↦ ?_
        simp only [groups, List.mem_cons, List.mem_map] at hg
        rcases hg with rfl | ⟨q, _, rfl⟩
        · rw [List.mem_singleton.mp hpr]; simpa using h.mono_base hCD
        · rw [List.mem_singleton.mp hpr]; simpa using LinearBaseDerives.ref q

private lemma not_mem_range_add {α β : Type*} {f : β → α} {U₁ U₂ : Multiset α}
    (h₁ : ∀ x ∈ U₁, x ∉ Set.range f) (h₂ : ∀ x ∈ U₂, x ∉ Set.range f) :
    ∀ x ∈ U₁ + U₂, x ∉ Set.range f := fun x hx ↦
  (Multiset.mem_add.mp hx).elim (h₁ x) (h₂ x)

private lemma multiset_map_add_eq_split {α : Type u} {β : Type*}
    {f : β → α} (hf : Function.Injective f) {Δ₁ Δ₂ : Multiset β} {U₁ U₂ : Multiset α}
    (hU₁ : ∀ x ∈ U₁, x ∉ Set.range f) (hU₂ : ∀ x ∈ U₂, x ∉ Set.range f)
    (hEq : Δ₁.map f + U₁ = Δ₂.map f + U₂) : Δ₁ = Δ₂ ∧ U₁ = U₂ := by
  classical
  have hMap : Δ₁.map f = Δ₂.map f := by
    ext a
    by_cases ha : a ∈ Set.range f
    · have ha₁ : Multiset.count a U₁ = 0 := Multiset.count_eq_zero.mpr fun hm ↦ hU₁ a hm ha
      have ha₂ : Multiset.count a U₂ = 0 := Multiset.count_eq_zero.mpr fun hm ↦ hU₂ a hm ha
      simpa [ha₁, ha₂] using congrArg (Multiset.count a) hEq
    · have ha₁ : Multiset.count a (Δ₁.map f) = 0 := Multiset.count_eq_zero.mpr fun hm ↦ by
        rcases Multiset.mem_map.mp hm with ⟨b, _, hb⟩; exact ha ⟨b, hb⟩
      have ha₂ : Multiset.count a (Δ₂.map f) = 0 := Multiset.count_eq_zero.mpr fun hm ↦ by
        rcases Multiset.mem_map.mp hm with ⟨b, _, hb⟩; exact ha ⟨b, hb⟩
      rw [ha₁, ha₂]
  refine ⟨Multiset.map_injective hf hMap, ?_⟩
  rw [hMap] at hEq; exact add_left_cancel hEq

private lemma peel_atomOf {α : Type u} {β : Type*}
    {f : β → α} (hf : Function.Injective f) (b : β)
    {C : Multiset α} {Δ' : Multiset β} {U : Multiset α}
    (hU : ∀ x ∈ U, x ∉ Set.range f) (hEq : C + {f b} = Δ'.map f + U) :
    ∃ Δ : Multiset β, Δ' = b ::ₘ Δ ∧ C = Δ.map f + U := by
  classical
  have hMem : f b ∈ Δ'.map f + U := by
    rw [← hEq]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self (f b)))
  rcases Multiset.mem_add.mp hMem with hMap | hMemU
  · rcases Multiset.mem_map.mp hMap with ⟨b', hb', hbb'⟩
    obtain rfl : b = b' := (hf hbb').symm
    rcases Multiset.exists_cons_of_mem hb' with ⟨Δ, rfl⟩
    refine ⟨Δ, rfl, ?_⟩
    rw [Multiset.map_cons, ← Multiset.singleton_add, add_assoc,
      add_comm {f b} (Δ.map f + U)] at hEq
    exact add_right_cancel hEq
  · exact False.elim (hU (f b) hMemU ⟨b, rfl⟩)

private lemma mem_finset_sum_multiset {ι α : Type*} (s : Finset ι) (f : ι → Multiset α)
    {x : α} (hx : x ∈ ∑ i ∈ s, f i) : ∃ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hx
  | @insert a s' ha ih =>
      rw [Finset.sum_insert ha] at hx
      rcases Multiset.mem_add.mp hx with hxa | hxs
      · exact ⟨a, Finset.mem_insert_self a s', hxa⟩
      · rcases ih hxs with ⟨i, his, hxi⟩; exact ⟨i, Finset.mem_insert_of_mem his, hxi⟩

private lemma multiset_map_finset_sum {ι α β : Type*} (s : Finset ι) (f : ι → Multiset α)
    (g : α → β) : (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih => simp [Finset.sum_insert ha, ih]

private lemma split_sum_two {α : Type u} {V₀ : Type*} {atomOf : IMALLFormula V₀ → α}
    (C : Fin 2 → Multiset α) {Δ₀ Δ₁ : Multiset (IMALLFormula V₀)} {U₀ U₁ : Multiset α}
    (h₀ : C 0 = Δ₀.map atomOf + U₀) (h₁ : C 1 = Δ₁.map atomOf + U₁) :
    ∑ i : Fin 2, C i = (Δ₀ + Δ₁).map atomOf + (U₀ + U₁) := by
  rw [Fin.sum_univ_two, h₀, h₁, Multiset.map_add]
  exact add_add_add_comm (Δ₀.map atomOf) U₀ (Δ₁.map atomOf) U₁

private lemma simCode_toRule_eq_axiomRule {α : Type u} {V₀ : Type*}
    {atomOf : IMALLFormula V₀ → α} {code : SimCode α V₀} {q : α}
    (h : SimCode.toRule atomOf code = LinearAtomicRule.axiomRule q) :
    code = .oneIntro ∧ q = atomOf .one := by
  cases code <;> simp [SimCode.toRule, LinearAtomicRule.rule, LinearAtomicRule.axiomRule] at h
  case oneIntro => exact ⟨rfl, h.symm⟩

private lemma rule_eq_inv {α : Type u} {p q : α} {ps groups : List (List (Multiset α × α))}
    (h : LinearAtomicRule.rule p ps = LinearAtomicRule.rule q groups) :
    p = q ∧ ps = groups := by
  cases h; exact ⟨rfl, rfl⟩

private lemma fin_sum_cons {α : Type*} [AddCommMonoid α] {β : Type*} (x : β) (xs : List β)
    (f : Fin (x :: xs).length → α) :
    ∑ i : Fin (x :: xs).length, f i =
      f ⟨0, Nat.zero_lt_succ xs.length⟩ +
        ∑ k : Fin xs.length, f ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ :=
  Fin.sum_univ_succ f

private lemma simBase_sound_unary {α : Type u} {V₀ : Finset α}
    {atomOf : IMALLFormula V₀ → α} (hatom : Function.Injective atomOf)
    {a b : IMALLFormula V₀} (C : Fin 1 → Multiset α)
    (ih0 : ∃ Δ U, (∀ x ∈ U, x ∉ Set.range atomOf) ∧
      C 0 + 0 = Δ.map atomOf + U ∧
      (∀ χ, atomOf a = atomOf χ → IMALLDeriv Δ χ) ∧
      (atomOf a ∉ Set.range atomOf → IMALLDeriv Δ .one))
    (hStep : ∀ {Δ}, IMALLDeriv Δ a → IMALLDeriv Δ b) :
    ∃ Δ U, (∀ x ∈ U, x ∉ Set.range atomOf) ∧
      ∑ i : Fin 1, C i = Δ.map atomOf + U ∧
      (∀ χ, atomOf b = atomOf χ → IMALLDeriv Δ χ) ∧
      (atomOf b ∉ Set.range atomOf → IMALLDeriv Δ .one) := by
  rcases ih0 with ⟨Δ, U, hU, hC, hD, _⟩
  rw [Fin.sum_univ_one]
  exact ⟨Δ, U, hU, by simpa using hC, fun χ hEq ↦ hatom hEq.symm ▸ hStep (hD a rfl),
    fun hN ↦ False.elim (hN ⟨b, rfl⟩)⟩

private lemma simBase_sound_binary {α : Type u} {V₀ : Finset α}
    {atomOf : IMALLFormula V₀ → α} (hatom : Function.Injective atomOf)
    {a b c : IMALLFormula V₀} (C : Fin 2 → Multiset α)
    (ih0 : ∃ Δ U, (∀ x ∈ U, x ∉ Set.range atomOf) ∧
      C 0 + 0 = Δ.map atomOf + U ∧
      (∀ χ, atomOf a = atomOf χ → IMALLDeriv Δ χ) ∧
      (atomOf a ∉ Set.range atomOf → IMALLDeriv Δ .one))
    (ih1 : ∃ Δ U, (∀ x ∈ U, x ∉ Set.range atomOf) ∧
      C 1 + 0 = Δ.map atomOf + U ∧
      (∀ χ, atomOf b = atomOf χ → IMALLDeriv Δ χ) ∧
      (atomOf b ∉ Set.range atomOf → IMALLDeriv Δ .one))
    (hStep : ∀ {Δ₀ Δ₁}, IMALLDeriv Δ₀ a → IMALLDeriv Δ₁ b → IMALLDeriv (Δ₀ + Δ₁) c) :
    ∃ Δ U, (∀ x ∈ U, x ∉ Set.range atomOf) ∧
      ∑ i : Fin 2, C i = Δ.map atomOf + U ∧
      (∀ χ, atomOf c = atomOf χ → IMALLDeriv Δ χ) ∧
      (atomOf c ∉ Set.range atomOf → IMALLDeriv Δ .one) := by
  rcases ih0 with ⟨Δ₀, U₀, hU₀, hC0, hD₀, _⟩
  rcases ih1 with ⟨Δ₁, U₁, hU₁, hC1, hD₁, _⟩
  exact ⟨Δ₀ + Δ₁, U₀ + U₁, not_mem_range_add hU₀ hU₁,
    split_sum_two C (by simpa using hC0) (by simpa using hC1),
    fun χ hEq ↦ hatom hEq ▸ hStep (hD₀ a rfl) (hD₁ b rfl),
    fun hN ↦ False.elim (hN ⟨c, rfl⟩)⟩

private lemma simBase_sound {α : Type u} {V₀ : Finset α}
    (atomOf : IMALLFormula V₀ → α) (hatom : Function.Injective atomOf)
    {S : Multiset α} {p : α}
    (h : LinearBaseDerives (Set.range (SimCode.toRule atomOf)) S p) :
    ∃ (Δ : Multiset (IMALLFormula V₀)) (U : Multiset α),
      (∀ x ∈ U, x ∉ Set.range atomOf) ∧
      S = Δ.map atomOf + U ∧
      (∀ χ, p = atomOf χ → IMALLDeriv Δ χ) ∧
      (p ∉ Set.range atomOf → IMALLDeriv Δ .one) := by
  induction h with
  | ref q =>
      by_cases hq : q ∈ Set.range atomOf
      · rcases hq with ⟨χ, rfl⟩
        exact ⟨{χ}, 0, by simp, by simp, fun χ' hEq ↦ hatom hEq ▸ IMALLDeriv.id χ,
          fun hN ↦ False.elim (hN ⟨χ, rfl⟩)⟩
      · exact ⟨0, {q}, fun x hx ↦ (Multiset.mem_singleton.mp hx).symm ▸ hq, by simp,
          fun χ hEq ↦ False.elim (hq ⟨χ, hEq.symm⟩), fun _ ↦ IMALLDeriv.oneIntro⟩
  | @axiomApp q hmem =>
      rcases hmem with ⟨code, hcode⟩
      rcases simCode_toRule_eq_axiomRule hcode with ⟨rfl, hq⟩; subst hq
      exact ⟨0, 0, by simp, by simp, fun χ hEq ↦ hatom hEq ▸ IMALLDeriv.oneIntro,
        fun hN ↦ False.elim (hN ⟨.one, rfl⟩)⟩
  | @ruleApp q groups hmem C _ ih =>
      rcases hmem with ⟨code, hcode⟩
      cases code with
      | lolliIntro φ ψ =>
          obtain ⟨rfl, rfl⟩ := rule_eq_inv hcode
          rcases ih ⟨0, by simp⟩ ({atomOf φ}, atomOf ψ) (by simp) with
            ⟨Δ', U, hU, hEq, hDeriv, _⟩
          rcases peel_atomOf hatom φ hU hEq with ⟨Δ, rfl, hC0⟩
          exact ⟨Δ, U, hU, by simpa using hC0,
            fun χ hEq' ↦ hatom hEq' ▸ IMALLDeriv.lolliIntro (hDeriv ψ rfl),
            fun hN ↦ False.elim (hN ⟨.lolli φ ψ, rfl⟩)⟩
      | lolliElim φ ψ =>
          obtain ⟨rfl, rfl⟩ := rule_eq_inv hcode
          exact simBase_sound_binary hatom C
            (ih ⟨0, by simp⟩ (0, atomOf (.lolli φ ψ)) (by simp))
            (ih ⟨1, by simp⟩ (0, atomOf φ) (by simp)) IMALLDeriv.lolliElim
      | tensorIntro φ ψ =>
          obtain ⟨rfl, rfl⟩ := rule_eq_inv hcode
          exact simBase_sound_binary hatom C
            (ih ⟨0, by simp⟩ (0, atomOf φ) (by simp))
            (ih ⟨1, by simp⟩ (0, atomOf ψ) (by simp)) IMALLDeriv.tensorIntro
      | tensorElim φ ψ p =>
          obtain ⟨rfl, rfl⟩ := rule_eq_inv hcode
          rcases ih ⟨0, by simp⟩ (0, atomOf (.tensor φ ψ)) (by simp) with
            ⟨Δ₀, U₀, hU₀, hC0, hD₀, _⟩
          rcases ih ⟨1, by simp⟩ ({atomOf φ, atomOf ψ}, p) (by simp) with
            ⟨Δ', U₁, hU₁, hC1, hD₁, hN₁⟩
          have hC1' : (C 1 + {atomOf ψ}) + {atomOf φ} = Δ'.map atomOf + U₁ := by
            rw [Multiset.insert_eq_cons, ← Multiset.singleton_add,
              add_comm {atomOf φ} {atomOf ψ}, ← add_assoc] at hC1
            exact hC1
          rcases peel_atomOf hatom φ hU₁ hC1' with ⟨Δ'', rfl, hC1''⟩
          rcases peel_atomOf hatom ψ hU₁ hC1'' with ⟨Δ₁, rfl, hC1'''⟩
          exact ⟨Δ₀ + Δ₁, U₀ + U₁, not_mem_range_add hU₀ hU₁,
            split_sum_two C (by simpa using hC0) hC1''',
            fun χ hEq ↦ IMALLDeriv.tensorElim (hD₀ (.tensor φ ψ) rfl) (hD₁ χ hEq),
            fun hN ↦ IMALLDeriv.tensorElim (hD₀ (.tensor φ ψ) rfl) (hN₁ hN)⟩
      | plusInl φ ψ =>
          obtain ⟨rfl, rfl⟩ := rule_eq_inv hcode
          exact simBase_sound_unary hatom C (ih ⟨0, by simp⟩ (0, atomOf φ) (by simp))
            IMALLDeriv.plusInl
      | plusInr φ ψ =>
          obtain ⟨rfl, rfl⟩ := rule_eq_inv hcode
          exact simBase_sound_unary hatom C (ih ⟨0, by simp⟩ (0, atomOf ψ) (by simp))
            IMALLDeriv.plusInr
      | plusElim φ ψ p =>
          obtain ⟨rfl, rfl⟩ := rule_eq_inv hcode
          rcases ih ⟨0, by simp⟩ (0, atomOf (.plus φ ψ)) (by simp) with
            ⟨Δ₀, U₀, hU₀, hC0, hD₀, _⟩
          rcases ih ⟨1, by simp⟩ ({atomOf φ}, p) (by simp) with
            ⟨Δ'₁, U₁, hU₁, hC1, hD₁, hN₁⟩
          rcases ih ⟨1, by simp⟩ ({atomOf ψ}, p) (by simp) with
            ⟨Δ'₂, U₂, hU₂, hC2, hD₂, hN₂⟩
          rcases peel_atomOf hatom φ hU₁ hC1 with ⟨Δ₁, rfl, hC1'⟩
          have hC2' : (ψ ::ₘ Δ₁).map atomOf + U₁ = Δ'₂.map atomOf + U₂ := by
            rw [Multiset.map_cons, ← Multiset.singleton_add,
              add_comm {atomOf ψ} (Δ₁.map atomOf), add_right_comm (Δ₁.map atomOf) {atomOf ψ} U₁,
              ← hC1']
            exact hC2
          rcases multiset_map_add_eq_split hatom hU₁ hU₂ hC2' with ⟨hΔEq, _⟩
          rw [← hΔEq] at hD₂ hN₂
          exact ⟨Δ₀ + Δ₁, U₀ + U₁, not_mem_range_add hU₀ hU₁,
            split_sum_two C (by simpa using hC0) hC1',
            fun χ hEq ↦ IMALLDeriv.plusElim (hD₀ (.plus φ ψ) rfl) (hD₁ χ hEq) (hD₂ χ hEq),
            fun hN ↦ IMALLDeriv.plusElim (hD₀ (.plus φ ψ) rfl) (hN₁ hN) (hN₂ hN)⟩
      | withIntro φ ψ =>
          obtain ⟨rfl, rfl⟩ := rule_eq_inv hcode
          rcases ih ⟨0, by simp⟩ (0, atomOf φ) (by simp) with ⟨Δ₀, U₀, hU₀, hC0, hD₀, _⟩
          rcases ih ⟨0, by simp⟩ (0, atomOf ψ) (by simp) with ⟨Δ₁, U₁, hU₁, hC1, hD₁, _⟩
          have hEq : Δ₀.map atomOf + U₀ = Δ₁.map atomOf + U₁ := by simpa using hC0.symm.trans hC1
          rcases multiset_map_add_eq_split hatom hU₀ hU₁ hEq with ⟨rfl, rfl⟩
          exact ⟨Δ₀, U₀, hU₀, by simpa using hC0,
            fun χ hEq' ↦ hatom hEq' ▸ IMALLDeriv.withIntro (hD₀ φ rfl) (hD₁ ψ rfl),
            fun hN ↦ False.elim (hN ⟨.«with» φ ψ, rfl⟩)⟩
      | withFst φ ψ =>
          obtain ⟨rfl, rfl⟩ := rule_eq_inv hcode
          exact simBase_sound_unary hatom C
            (ih ⟨0, by simp⟩ (0, atomOf (.«with» φ ψ)) (by simp)) IMALLDeriv.withFst
      | withSnd φ ψ =>
          obtain ⟨rfl, rfl⟩ := rule_eq_inv hcode
          exact simBase_sound_unary hatom C
            (ih ⟨0, by simp⟩ (0, atomOf (.«with» φ ψ)) (by simp)) IMALLDeriv.withSnd
      | oneIntro =>
          obtain ⟨rfl, rfl⟩ := rule_eq_inv hcode
          exact ⟨0, 0, by simp, by simp, fun χ hEq ↦ hatom hEq ▸ IMALLDeriv.oneIntro,
            fun hN ↦ False.elim (hN ⟨.one, rfl⟩)⟩
      | oneElim p =>
          obtain ⟨rfl, rfl⟩ := rule_eq_inv hcode
          rcases ih ⟨0, by simp⟩ (0, atomOf .one) (by simp) with ⟨Δ₀, U₀, hU₀, hC0, hD₀, _⟩
          rcases ih ⟨1, by simp⟩ (0, p) (by simp) with ⟨Δ₁, U₁, hU₁, hC1, hD₁, hN₁⟩
          exact ⟨Δ₀ + Δ₁, U₀ + U₁, not_mem_range_add hU₀ hU₁,
            split_sum_two C (by simpa using hC0) (by simpa using hC1),
            fun χ hEq ↦ IMALLDeriv.oneElim (hD₀ .one rfl) (hD₁ χ hEq),
            fun hN ↦ IMALLDeriv.oneElim (hD₀ .one rfl) (hN₁ hN)⟩
      | zeroElim L p =>
          obtain ⟨rfl, rfl⟩ := rule_eq_inv hcode
          rcases ih ⟨0, Nat.zero_lt_succ _⟩ (0, atomOf .zero) (by simp) with
            ⟨Δ₀, U₀, hU₀, hC0, hD₀, _⟩
          have hZero : IMALLDeriv Δ₀ .zero := hD₀ .zero rfl
          have hTail : ∀ k : Fin (L.map (fun r ↦ [((0 : Multiset α), r)])).length,
              ∃ (Δk : Multiset (IMALLFormula V₀)) (Uk : Multiset α),
                (∀ x ∈ Uk, x ∉ Set.range atomOf) ∧
                C ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ = Δk.map atomOf + Uk := by
            intro k
            rcases ih ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ (0, L[k.1]'(by simpa using k.2))
                (by simp) with ⟨Δk, Uk, hUk, hCk, _, _⟩
            exact ⟨Δk, Uk, hUk, by simpa using hCk⟩
          classical
          choose Δf Uf hUf hCf using hTail
          refine ⟨Δ₀ + ∑ k, Δf k, U₀ + ∑ k, Uf k,
            not_mem_range_add hU₀ (fun x hx ↦ by
              rcases mem_finset_sum_multiset Finset.univ Uf hx with ⟨k, _, hxk⟩
              exact hUf k x hxk),
            ?_, fun χ _ ↦ hZero.zeroElim_add _ χ, fun _ ↦ hZero.zeroElim_add _ .one⟩
          rw [fin_sum_cons]
          have hC0' : C ⟨0, Nat.zero_lt_succ _⟩ = Δ₀.map atomOf + U₀ := by simpa using hC0
          have hTailEq : (∑ k : Fin (L.map (fun r ↦ [((0 : Multiset α), r)])).length,
              C ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) =
              ∑ k, ((Δf k).map atomOf + Uf k) :=
            Finset.sum_congr rfl fun k _ ↦ hCf k
          rw [hC0', hTailEq, Finset.sum_add_distrib, ← multiset_map_finset_sum, Multiset.map_add]
          exact add_add_add_comm (Δ₀.map atomOf) U₀
            ((∑ x, Δf x).map atomOf) (∑ x, Uf x)

private lemma fresh_ne_coe {α : Type u} {V₀ : Finset α}
    (fresh : ℕ ↪ ↑((Set.univ : Set α) \ (V₀ : Set α))) (v : V₀) (n : ℕ) :
    v.1 ≠ (fresh n).1 := fun hEq ↦ (fresh n).2.2 (hEq ▸ v.2)

private lemma baseSupportsCtx_simBase {α : Type u} {V₀ : Finset α}
    (atomOf : IMALLFormula V₀ → α) (hatomVar : ∀ v : V₀, atomOf (.var v) = v.1)
    (Δ : Multiset (IMALLFormula V₀)) :
    IMALLFormula.BaseSupportsCtx (Set.range (SimCode.toRule atomOf)) (Δ.map atomOf)
      (Δ.map (IMALLFormula.map Subtype.val)) := by
  induction Δ using Multiset.induction_on with
  | empty => exact IMALLFormula.BaseSupportsCtx.empty
  | cons ψ Δ' ih =>
      rw [Multiset.map_cons, Multiset.map_cons, ← Multiset.singleton_add]
      exact IMALLFormula.BaseSupportsCtx.cons
        ((sim_iff atomOf hatomVar _ Set.Subset.rfl ψ {atomOf ψ}).mpr
          (LinearBaseDerives.ref (atomOf ψ))) ih

end Completeness

namespace IMALLFormula

/-- Completeness of IMALL natural deduction with respect to base-extension semantics over any
infinite atomic proposition type `α`: every semantically valid sequent `Γ ⊩ φ` is derivable
(`Γ ⊢ φ`). -/
theorem BaseEntails.imallDeriv {α : Type u} [Infinite α]
    {Γ : Multiset (IMALLFormula α)} {φ : IMALLFormula α}
    (h : BaseEntails Γ φ) : IMALLDeriv Γ φ := by
  classical
  let V₀ : Finset α := (Γ.bind (fun ψ ↦ ψ.varFinset.val)).toFinset ∪ φ.varFinset
  have hΓV : ∀ ψ ∈ Γ, ψ.varFinset ⊆ V₀ := fun ψ hψ a ha ↦
    Finset.mem_union_left _ (Multiset.mem_toFinset.mpr (Multiset.mem_bind.mpr ⟨ψ, hψ, ha⟩))
  rcases exists_ctx_map_subtype V₀ Γ hΓV with ⟨Γ₀, hΓ₀⟩
  rcases exists_map_subtype_of_varFinset_subset V₀ φ Finset.subset_union_right with ⟨φ₀, hφ₀⟩
  let eV := Fintype.equivFin V₀
  let idx : V₀ → ℕ := fun v ↦ (eV v).1
  have hidx : Function.Injective idx := fun v₁ v₂ hEq ↦ eV.injective (Fin.ext hEq)
  let fresh : ℕ ↪ ↑((Set.univ : Set α) \ (V₀ : Set α)) :=
    (Set.infinite_univ.sdiff V₀.finite_toSet).natEmbedding
  let atomOf : IMALLFormula V₀ → α
    | .var v => v.1
    | ψ => (fresh (encodeFormula idx ψ)).1
  have hatomVar : ∀ v : V₀, atomOf (.var v) = v.1 := fun _ ↦ rfl
  have hatom : Function.Injective atomOf := by
    intro ψ₁ ψ₂ hEq
    cases ψ₁ with
    | var v₁ =>
        cases ψ₂ with
        | var v₂ => exact congrArg var (Subtype.ext hEq)
        | _ => exact absurd hEq (fresh_ne_coe fresh v₁ _)
    | _ =>
        cases ψ₂ with
        | var v₂ => exact absurd hEq.symm (fresh_ne_coe fresh v₂ _)
        | _ => exact encodeFormula_injective hidx (fresh.injective (Subtype.ext hEq))
  let simBase : LinearAtomicBase α := Set.range (SimCode.toRule atomOf)
  have hCtx : BaseSupportsCtx simBase (Γ₀.map atomOf) Γ :=
    hΓ₀ ▸ baseSupportsCtx_simBase atomOf hatomVar Γ₀
  have hSup : BaseSupports simBase (Γ₀.map atomOf) (φ₀.map Subtype.val) := by
    simpa [hφ₀] using h simBase simBase Set.Subset.rfl (Γ₀.map atomOf) hCtx
  have hDer : LinearBaseDerives simBase (Γ₀.map atomOf) (atomOf φ₀) :=
    (sim_iff atomOf hatomVar simBase Set.Subset.rfl φ₀ (Γ₀.map atomOf)).mp hSup
  rcases simBase_sound atomOf hatom hDer with ⟨Δ, U, hU, hEq, hDeriv, _⟩
  have hU0 : U = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hxMem : x ∈ Γ₀.map atomOf := by rw [hEq]; exact Multiset.mem_add.mpr (Or.inr hx)
    rcases Multiset.mem_map.mp hxMem with ⟨ψ, _, rfl⟩
    exact hU (atomOf ψ) hx ⟨ψ, rfl⟩
  subst hU0
  rw [add_zero] at hEq
  obtain rfl : Γ₀ = Δ := Multiset.map_injective hatom hEq
  rw [← hΓ₀, ← hφ₀]
  exact (hDeriv φ₀ rfl).map Subtype.val

/-- Soundness and completeness of IMALL natural deduction with respect to base-extension
semantics over any infinite atomic proposition type `α`. -/
theorem imallDeriv_iff_baseEntails {α : Type u} [Infinite α]
    (Γ : Multiset (IMALLFormula α)) (φ : IMALLFormula α) :
    IMALLDeriv Γ φ ↔ BaseEntails Γ φ :=
  ⟨IMALLDeriv.baseEntails, BaseEntails.imallDeriv⟩

end IMALLFormula

end LinearLogic
