module

/- Source paper attribution (adapted work):
Title: Logics for Contravariant Simulations
Authors: Ignacio Fábregas, David de Frutos Escrig (David de Frutos-Escrig), Miguel Palomino
Source: arXiv:2402.00964v1, https://arxiv.org/abs/2402.00964v1
Publication: FMOODS 2010 / FORTE 2010, DOI: 10.1007/978-3-642-13464-7_18
Copyright: Copyright (c) 2010, 2024 Ignacio Fábregas, David de Frutos Escrig, Miguel Palomino
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2402_00964.Prerequisites.Logic.TransitionSystem.SimulationLogic

/-!
# Covariant-Contravariant Simulations and Logic $\mathcal{L}_{CC}$

Formalization of Sections 2 and 3.1 of *Logics for Contravariant Simulations*
(`arXiv:2402.00964v1`, `main.tex`, Definition 1, Definition 3
`\label{def-sem clas CC}`, and Proposition 1):
- Action partitions (`SetRel.ActionRole`, `SetRel.IsActionPartition`).
- Covariant-contravariant $(A^r, A^l)$-simulations (`SetRel.IsCoCoSimulation`) and the
  covariant-contravariant simulation preorder `SetRel.CoCoSimulates` ($\lesssim_{CC}$), together
  with closure under identity, composition, and arbitrary unions, and exact specialization to
  plain simulation ($A^r = A$), dual simulation ($A^l = A$), and labeled bisimilarity
  ($A^{\mathit{bi}} = A$).
- The infinitary covariant-contravariant modal logic $\mathcal{L}_{CC}$ (`CoCoFormula`), its
  satisfaction relation (`CoCoFormula.Satisfies`), satisfied-formula theories
  (`CoCoFormula.satisfiedFormulas`, $\mathcal{S}_{CC}$), and logical preorder
  (`CoCoFormula.CoCoPreorder`, $\preceq_{CC}$).
- Proposition 1 (`SetRel.coCoSimulates_iff_coCoPreorder`): $p \lesssim_{CC} q \iff p \preceq_{CC}
  q$ for arbitrary labeled transition systems without finitary assumptions.

## Main declarations

- `SetRel.ActionRole`, `SetRel.IsActionPartition`, `SetRel.IsCoCoSimulation`,
  `SetRel.CoCoSimulates`: action partitions and Definition 1 covariant-contravariant simulations.
- `SetRel.coCoSimulates_univ_empty_empty_iff_simulates`,
  `SetRel.coCoSimulates_empty_univ_empty_iff_simulates_swap`,
  `SetRel.coCoSimulates_empty_empty_univ_iff_labeledBisimilar`: classical specializations.
- `CoCoFormula`, `CoCoFormula.Satisfies`, `CoCoFormula.satisfiedFormulas`,
  `CoCoFormula.CoCoPreorder`: Definition 3 syntax and semantics of $\mathcal{L}_{CC}$.
- `SetRel.CoCoSimulates.coCoPreorder`, `CoCoFormula.isCoCoSimulation_coCoPreorder`,
  `SetRel.coCoSimulates_iff_coCoPreorder`: Proposition 1 soundness and completeness.

## Source correspondence

- `main.tex` (Definition 1, lines 115–123):
  `SetRel.IsActionPartition`, `SetRel.IsCoCoSimulation`, `SetRel.CoCoSimulates`.
- `main.tex` (Section 3.1, line 152):
  `SetRel.coCoSimulates_empty_univ_empty_iff_simulates_swap`.
- `main.tex` (Definition 3, `\label{def-sem clas CC}`, lines
  156–183): `CoCoFormula`, `CoCoFormula.Satisfies`, `CoCoFormula.satisfiedFormulas`,
  `CoCoFormula.CoCoPreorder`.
- `main.tex` (Proposition 1, lines 189–217):
  `SetRel.CoCoSimulates.coCoPreorder`, `CoCoFormula.isCoCoSimulation_coCoPreorder`,
  `SetRel.coCoSimulates_iff_coCoPreorder`.
-/

@[expose] public section

namespace Papers.arxiv_2402_00964

section CovariantContravariant

universe u v w w₁ w₂ w₃ ι

namespace SetRel

open _root_.SetRel

section PartitionsAndSimulations

variable {A : Type v} {P : Type w} {Q : Type w₁} {R : Type w₂}

/-- Three-way classification tag of actions into covariant (`right`, $A^r$), contravariant
(`left`, $A^l$), and symmetric (`bi`, $A^{\mathit{bi}}$). -/
inductive ActionRole : Type
  /-- Covariant action in $A^r$ (simulated by the right process). -/
  | right : ActionRole
  /-- Contravariant action in $A^l$ (simulated by the left process). -/
  | left : ActionRole
  /-- Bidirectional action in $A^{\mathit{bi}}$ (simulated symmetrically). -/
  | bi : ActionRole

/-- A triple `{Ar, Al, Abi}` forms a three-way partition of action alphabet `A`. -/
def IsActionPartition (Ar Al Abi : Set A) : Prop :=
  Ar ∪ Al ∪ Abi = Set.univ ∧ Disjoint Ar Al ∧ Disjoint Ar Abi ∧ Disjoint Al Abi

lemma isActionPartition_def (Ar Al Abi : Set A) :
    IsActionPartition Ar Al Abi =
      (Ar ∪ Al ∪ Abi = Set.univ ∧ Disjoint Ar Al ∧ Disjoint Ar Abi ∧ Disjoint Al Abi) := rfl

@[simp, grind =]
theorem isActionPartition_iff {Ar Al Abi : Set A} :
    IsActionPartition Ar Al Abi ↔
      Ar ∪ Al ∪ Abi = Set.univ ∧ Disjoint Ar Al ∧ Disjoint Ar Abi ∧ Disjoint Al Abi := Iff.rfl

/-- Every classification map `role : A → ActionRole` induces a canonical partition `{Ar, Al, Abi}`
of `A`. -/
theorem isActionPartition_of_role (role : A → ActionRole) :
    IsActionPartition {a | role a = .right} {a | role a = .left} {a | role a = .bi} := by
  refine ⟨Set.eq_univ_iff_forall.mpr fun a ↦ ?_,
    Set.disjoint_left.mpr fun a h₁ h₂ ↦ ?_,
    Set.disjoint_left.mpr fun a h₁ h₂ ↦ ?_,
    Set.disjoint_left.mpr fun a h₁ h₂ ↦ ?_⟩
  · cases h : role a
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · exact ActionRole.noConfusion (h₁.symm.trans h₂)
  · exact ActionRole.noConfusion (h₁.symm.trans h₂)
  · exact ActionRole.noConfusion (h₁.symm.trans h₂)

/-- Definition 1 (`arXiv:2402.00964v1`, lines 115–123): a relation `S : SetRel P Q` is an
$(A^r, A^l)$-simulation (covariant-contravariant simulation) between `(P, TP)` and `(Q, TQ)` if
for every `(p, q) ∈ S`:
- for all $a \in A^r \cup A^{\mathit{bi}}$ and $p \stackrel{a}{\to} p'$, there exists
  $q \stackrel{a}{\to} q'$ with $(p', q') \in S$;
- for all $a \in A^l \cup A^{\mathit{bi}}$ and $q \stackrel{a}{\to} q'$, there exists
  $p \stackrel{a}{\to} p'$ with $(p', q') \in S$. -/
def IsCoCoSimulation (Ar Al Abi : Set A) (TP : A → SetRel P P) (TQ : A → SetRel Q Q)
    (S : SetRel P Q) : Prop :=
  ∀ p q, (p, q) ∈ S →
    (∀ a ∈ Ar ∪ Abi, ∀ p', (p, p') ∈ TP a → ∃ q', (q, q') ∈ TQ a ∧ (p', q') ∈ S) ∧
    (∀ a ∈ Al ∪ Abi, ∀ q', (q, q') ∈ TQ a → ∃ p', (p, p') ∈ TP a ∧ (p', q') ∈ S)

lemma isCoCoSimulation_def (Ar Al Abi : Set A) (TP : A → SetRel P P) (TQ : A → SetRel Q Q)
    (S : SetRel P Q) :
    IsCoCoSimulation Ar Al Abi TP TQ S =
      (∀ p q, (p, q) ∈ S →
        (∀ a ∈ Ar ∪ Abi, ∀ p', (p, p') ∈ TP a → ∃ q', (q, q') ∈ TQ a ∧ (p', q') ∈ S) ∧
        (∀ a ∈ Al ∪ Abi, ∀ q', (q, q') ∈ TQ a → ∃ p', (p, p') ∈ TP a ∧ (p', q') ∈ S)) := rfl

@[simp, grind =]
theorem isCoCoSimulation_iff {Ar Al Abi : Set A} {TP : A → SetRel P P} {TQ : A → SetRel Q Q}
    {S : SetRel P Q} :
    IsCoCoSimulation Ar Al Abi TP TQ S ↔
      ∀ p q, (p, q) ∈ S →
        (∀ a ∈ Ar ∪ Abi, ∀ p', (p, p') ∈ TP a → ∃ q', (q, q') ∈ TQ a ∧ (p', q') ∈ S) ∧
        (∀ a ∈ Al ∪ Abi, ∀ q', (q, q') ∈ TQ a → ∃ p', (p, p') ∈ TP a ∧ (p', q') ∈ S) :=
  Iff.rfl

lemma IsCoCoSimulation.forth {Ar Al Abi : Set A} {TP : A → SetRel P P} {TQ : A → SetRel Q Q}
    {S : SetRel P Q} (hS : IsCoCoSimulation Ar Al Abi TP TQ S) {p p' : P} {q : Q}
    (hpq : (p, q) ∈ S) {a : A} (ha : a ∈ Ar ∪ Abi) (hp : (p, p') ∈ TP a) :
    ∃ q' : Q, (q, q') ∈ TQ a ∧ (p', q') ∈ S :=
  (hS p q hpq).1 a ha p' hp

lemma IsCoCoSimulation.back {Ar Al Abi : Set A} {TP : A → SetRel P P} {TQ : A → SetRel Q Q}
    {S : SetRel P Q} (hS : IsCoCoSimulation Ar Al Abi TP TQ S) {p : P} {q q' : Q}
    (hpq : (p, q) ∈ S) {a : A} (ha : a ∈ Al ∪ Abi) (hq : (q, q') ∈ TQ a) :
    ∃ p' : P, (p, p') ∈ TP a ∧ (p', q') ∈ S :=
  (hS p q hpq).2 a ha q' hq

/-- The diagonal identity relation `SetRel.id` is a covariant-contravariant simulation. -/
theorem isCoCoSimulation_id (Ar Al Abi : Set A) (T : A → SetRel P P) :
    IsCoCoSimulation Ar Al Abi T T _root_.SetRel.id := by
  rintro p q (rfl : p = q)
  exact ⟨fun _ _ p' hp' ↦ ⟨p', hp', rfl⟩, fun _ _ q' hq' ↦ ⟨q', hq', rfl⟩⟩

/-- Relational composition of covariant-contravariant simulations is a covariant-contravariant
simulation. -/
theorem IsCoCoSimulation.comp {Ar Al Abi : Set A} {TP : A → SetRel P P} {TQ : A → SetRel Q Q}
    {TR : A → SetRel R R} {S₁ : SetRel P Q} {S₂ : SetRel Q R}
    (h₁ : IsCoCoSimulation Ar Al Abi TP TQ S₁) (h₂ : IsCoCoSimulation Ar Al Abi TQ TR S₂) :
    IsCoCoSimulation Ar Al Abi TP TR (S₁.comp S₂) := by
  rintro p r ⟨q, h₁₂, h₂₃⟩
  refine ⟨fun a ha p' hp' ↦ ?_, fun a ha r' hr' ↦ ?_⟩
  · obtain ⟨q', hq', hpq'⟩ := h₁.forth h₁₂ ha hp'
    obtain ⟨r', hr', hqr'⟩ := h₂.forth h₂₃ ha hq'
    exact ⟨r', hr', ⟨q', hpq', hqr'⟩⟩
  · obtain ⟨q', hq', hqr'⟩ := h₂.back h₂₃ ha hr'
    obtain ⟨p', hp', hpq'⟩ := h₁.back h₁₂ ha hq'
    exact ⟨p', hp', ⟨q', hpq', hqr'⟩⟩

/-- Binary union of covariant-contravariant simulations is a covariant-contravariant simulation. -/
theorem IsCoCoSimulation.union {Ar Al Abi : Set A} {TP : A → SetRel P P} {TQ : A → SetRel Q Q}
    {S₁ S₂ : SetRel P Q} (h₁ : IsCoCoSimulation Ar Al Abi TP TQ S₁)
    (h₂ : IsCoCoSimulation Ar Al Abi TP TQ S₂) :
    IsCoCoSimulation Ar Al Abi TP TQ (S₁ ∪ S₂) := by
  rintro p q (h | h)
  · refine ⟨fun a ha p' hp' ↦ ?_, fun a ha q' hq' ↦ ?_⟩
    · obtain ⟨q', hq', hpq'⟩ := h₁.forth h ha hp'; exact ⟨q', hq', Or.inl hpq'⟩
    · obtain ⟨p', hp', hpq'⟩ := h₁.back h ha hq'; exact ⟨p', hp', Or.inl hpq'⟩
  · refine ⟨fun a ha p' hp' ↦ ?_, fun a ha q' hq' ↦ ?_⟩
    · obtain ⟨q', hq', hpq'⟩ := h₂.forth h ha hp'; exact ⟨q', hq', Or.inr hpq'⟩
    · obtain ⟨p', hp', hpq'⟩ := h₂.back h ha hq'; exact ⟨p', hp', Or.inr hpq'⟩

/-- Set-theoretic union of covariant-contravariant simulations is a covariant-contravariant
simulation. -/
theorem isCoCoSimulation_sUnion {Ar Al Abi : Set A} {TP : A → SetRel P P} {TQ : A → SetRel Q Q}
    {𝒮 : Set (SetRel P Q)} (h𝒮 : ∀ S ∈ 𝒮, IsCoCoSimulation Ar Al Abi TP TQ S) :
    IsCoCoSimulation Ar Al Abi TP TQ (⋃₀ 𝒮) := by
  rintro p q ⟨S, hSmem, hpq⟩
  refine ⟨fun a ha p' hp' ↦ ?_, fun a ha q' hq' ↦ ?_⟩
  · obtain ⟨q', hq', hpq'⟩ := (h𝒮 S hSmem).forth hpq ha hp'
    exact ⟨q', hq', ⟨S, hSmem, hpq'⟩⟩
  · obtain ⟨p', hp', hpq'⟩ := (h𝒮 S hSmem).back hpq ha hq'
    exact ⟨p', hp', ⟨S, hSmem, hpq'⟩⟩

/-- Indexed union of covariant-contravariant simulations is a covariant-contravariant simulation. -/
theorem isCoCoSimulation_iUnion {ι : Sort u} {Ar Al Abi : Set A} {TP : A → SetRel P P}
    {TQ : A → SetRel Q Q} {S : ι → SetRel P Q}
    (hS : ∀ i, IsCoCoSimulation Ar Al Abi TP TQ (S i)) :
    IsCoCoSimulation Ar Al Abi TP TQ (⋃ i, S i) :=
  isCoCoSimulation_sUnion (by rintro _ ⟨i, rfl⟩; exact hS i)

/-- Covariant-contravariant simulation preorder $p \lesssim_{CC} q$: there exists a
covariant-contravariant simulation relating `(p, q)`. -/
def CoCoSimulates (Ar Al Abi : Set A) (TP : A → SetRel P P) (p : P)
    (TQ : A → SetRel Q Q) (q : Q) : Prop :=
  ∃ S : SetRel P Q, IsCoCoSimulation Ar Al Abi TP TQ S ∧ (p, q) ∈ S

lemma coCoSimulates_def (Ar Al Abi : Set A) (TP : A → SetRel P P) (p : P)
    (TQ : A → SetRel Q Q) (q : Q) :
    CoCoSimulates Ar Al Abi TP p TQ q =
      (∃ S : SetRel P Q, IsCoCoSimulation Ar Al Abi TP TQ S ∧ (p, q) ∈ S) := rfl

@[simp, grind =]
theorem coCoSimulates_iff {Ar Al Abi : Set A} {TP : A → SetRel P P} {p : P}
    {TQ : A → SetRel Q Q} {q : Q} :
    CoCoSimulates Ar Al Abi TP p TQ q ↔
      ∃ S : SetRel P Q, IsCoCoSimulation Ar Al Abi TP TQ S ∧ (p, q) ∈ S := Iff.rfl

/-- Reflexivity of `SetRel.CoCoSimulates`. -/
theorem CoCoSimulates.refl (Ar Al Abi : Set A) (T : A → SetRel P P) (p : P) :
    CoCoSimulates Ar Al Abi T p T p :=
  ⟨_root_.SetRel.id, isCoCoSimulation_id Ar Al Abi T, rfl⟩

/-- Transitivity of `SetRel.CoCoSimulates`. -/
theorem CoCoSimulates.trans {Ar Al Abi : Set A} {TP : A → SetRel P P} {p : P}
    {TQ : A → SetRel Q Q} {q : Q} {TR : A → SetRel R R} {r : R}
    (h₁₂ : CoCoSimulates Ar Al Abi TP p TQ q) (h₂₃ : CoCoSimulates Ar Al Abi TQ q TR r) :
    CoCoSimulates Ar Al Abi TP p TR r := by
  obtain ⟨S₁, hS₁, hm₁⟩ := h₁₂
  obtain ⟨S₂, hS₂, hm₂⟩ := h₂₃
  exact ⟨S₁.comp S₂, hS₁.comp hS₂, ⟨q, hm₁, hm₂⟩⟩

/-- `SetRel.CoCoSimulates` is itself the greatest covariant-contravariant simulation. -/
theorem isCoCoSimulation_coCoSimulates (Ar Al Abi : Set A) (TP : A → SetRel P P)
    (TQ : A → SetRel Q Q) :
    IsCoCoSimulation Ar Al Abi TP TQ
      {r : P × Q | CoCoSimulates Ar Al Abi TP r.1 TQ r.2} := by
  rintro p q ⟨S, hS, hpq⟩
  refine ⟨fun a ha p' hp' ↦ ?_, fun a ha q' hq' ↦ ?_⟩
  · obtain ⟨q', hq', hpq'⟩ := hS.forth hpq ha hp'; exact ⟨q', hq', ⟨S, hS, hpq'⟩⟩
  · obtain ⟨p', hp', hpq'⟩ := hS.back hpq ha hq'; exact ⟨p', hp', ⟨S, hS, hpq'⟩⟩

/-- When all actions are covariant ($A^r = A$, $A^l = A^{\mathit{bi}} = \emptyset$),
covariant-contravariant simulation coincides with plain simulation $\lesssim_S$. -/
theorem coCoSimulates_univ_empty_empty_iff_simulates {TP : A → SetRel P P} {p : P}
    {TQ : A → SetRel Q Q} {q : Q} :
    CoCoSimulates Set.univ ∅ ∅ TP p TQ q ↔ Simulates TP p TQ q := by
  refine ⟨fun ⟨S, hS, hpq⟩ ↦ ⟨S, ?_, hpq⟩, fun ⟨S, hS, hpq⟩ ↦ ⟨S, ?_, hpq⟩⟩
  · intro x y hxy a x' hx'
    exact hS.forth hxy (Or.inl (Set.mem_univ a)) hx'
  · intro x y hxy
    refine ⟨fun a _ x' hx' ↦ hS.step hxy hx', fun a ha _ _ ↦ ?_⟩
    simp at ha

/-- When all actions are contravariant ($A^l = A$, $A^r = A^{\mathit{bi}} = \emptyset$),
covariant-contravariant simulation becomes the inverse simulation preorder $\lesssim_S^{-1}$
(`arXiv:2402.00964v1`, Section 3.1, line 152). -/
theorem coCoSimulates_empty_univ_empty_iff_simulates_swap {TP : A → SetRel P P} {p : P}
    {TQ : A → SetRel Q Q} {q : Q} :
    CoCoSimulates ∅ Set.univ ∅ TP p TQ q ↔ Simulates TQ q TP p := by
  refine ⟨fun ⟨S, hS, hpq⟩ ↦ ⟨S.inv, ?_, hpq⟩, fun ⟨S, hS, hqp⟩ ↦ ⟨S.inv, ?_, hqp⟩⟩
  · intro y x hyx a y' hy'
    obtain ⟨x', hx', hx'y'⟩ := hS.back hyx (Or.inl (Set.mem_univ a)) hy'
    exact ⟨x', hx', hx'y'⟩
  · intro x y hxy
    refine ⟨fun a ha _ _ ↦ by simp at ha, fun a _ y' hy' ↦ ?_⟩
    obtain ⟨x', hx', hy'x'⟩ := hS.step hxy hy'
    exact ⟨x', hx', hy'x'⟩

/-- When all actions are bidirectional ($A^{\mathit{bi}} = A$, $A^r = A^l = \emptyset$),
covariant-contravariant simulation coincides with labeled bisimilarity $\sim$
(`arXiv:2402.00964v1`, Section 1, lines 97–98). -/
theorem coCoSimulates_empty_empty_univ_iff_labeledBisimilar {TP : A → SetRel P P} {p : P}
    {TQ : A → SetRel Q Q} {q : Q} :
    CoCoSimulates ∅ ∅ Set.univ TP p TQ q ↔ LabeledBisimilar TP p TQ q := by
  refine ⟨fun ⟨S, hS, hpq⟩ ↦ ⟨S, ⟨?_, ?_⟩, hpq⟩, fun ⟨B, hB, hpq⟩ ↦ ⟨B, ?_, hpq⟩⟩
  · intro x y hxy a x' hx'
    exact hS.forth hxy (Or.inr (Set.mem_univ a)) hx'
  · intro y x hyx a y' hy'
    exact hS.back hyx (Or.inr (Set.mem_univ a)) hy'
  · intro x y hxy
    exact ⟨fun a _ x' hx' ↦ hB.1.step hxy hx', fun a _ y' hy' ↦ hB.2.step hxy hy'⟩

end PartitionsAndSimulations

end SetRel

section CoCoLogic

/-- Definition 3 (`\label{def-sem clas CC}`, lines 156–166): the class $\mathcal{L}_{CC}$ of
covariant-contravariant simulation formulas over action alphabet `A : Type v` and sets
`Ar Al Abi : Set A`, with conjunctions and disjunctions indexed by `I : Type u`. -/
inductive CoCoFormula {A : Type v} (Ar Al Abi : Set A) : Type (max v (u + 1)) where
  /-- Verum $\true$. -/
  | tt : CoCoFormula Ar Al Abi
  /-- Falsum $\false$. -/
  | ff : CoCoFormula Ar Al Abi
  /-- Infinitary conjunction $\bigwedge_{i \in I} \varphi_i$. -/
  | conj {I : Type u} (φ : I → CoCoFormula Ar Al Abi) : CoCoFormula Ar Al Abi
  /-- Infinitary disjunction $\bigvee_{i \in I} \varphi_i$. -/
  | disj {I : Type u} (φ : I → CoCoFormula Ar Al Abi) : CoCoFormula Ar Al Abi
  /-- Existential modality $\langle a \rangle \varphi$ for $a \in A^r \cup A^{\mathit{bi}}$. -/
  | dia (a : A) (ha : a ∈ Ar ∪ Abi) (φ : CoCoFormula Ar Al Abi) : CoCoFormula Ar Al Abi
  /-- Universal modality $[a]\varphi$ for $a \in A^l \cup A^{\mathit{bi}}$. -/
  | box (a : A) (ha : a ∈ Al ∪ Abi) (φ : CoCoFormula Ar Al Abi) : CoCoFormula Ar Al Abi

namespace CoCoFormula

instance instInhabited {A : Type v} (Ar Al Abi : Set A) :
    Inhabited (CoCoFormula.{u, v} Ar Al Abi) := ⟨.tt⟩

instance instNontrivial {A : Type v} (Ar Al Abi : Set A) :
    Nontrivial (CoCoFormula.{u, v} Ar Al Abi) := ⟨⟨.tt, .ff, by rintro ⟨⟩⟩⟩

variable {A : Type v} {Ar Al Abi : Set A} {P : Type w} {Q : Type w₁} {R : Type w₂}

/-- Definition 3 satisfaction relation `p ⊨ φ` (`arXiv:2402.00964v1`, lines 168–180). -/
def Satisfies (T : A → SetRel P P) : P → CoCoFormula.{u, v} Ar Al Abi → Prop
  | _, .tt => True
  | _, .ff => False
  | p, .conj φ => ∀ i, Satisfies T p (φ i)
  | p, .disj φ => ∃ i, Satisfies T p (φ i)
  | p, .dia a _ φ => ∃ p' : P, (p, p') ∈ T a ∧ Satisfies T p' φ
  | p, .box a _ φ => ∀ p' : P, (p, p') ∈ T a → Satisfies T p' φ

lemma satisfies_def (T : A → SetRel P P) (p : P) (φ : CoCoFormula.{u, v} Ar Al Abi) :
    φ.Satisfies T p = match φ with
      | .tt => True
      | .ff => False
      | .conj ψ => ∀ i, (ψ i).Satisfies T p
      | .disj ψ => ∃ i, (ψ i).Satisfies T p
      | .dia a _ ψ => ∃ p' : P, (p, p') ∈ T a ∧ ψ.Satisfies T p'
      | .box a _ ψ => ∀ p' : P, (p, p') ∈ T a → ψ.Satisfies T p' := by
  cases φ <;> rfl

@[simp]
theorem satisfies_tt (T : A → SetRel P P) (p : P) :
    (tt : CoCoFormula.{u, v} Ar Al Abi).Satisfies T p := trivial

@[simp]
theorem satisfies_ff (T : A → SetRel P P) (p : P) :
    ¬ (ff : CoCoFormula.{u, v} Ar Al Abi).Satisfies T p := id

@[simp, grind =]
theorem satisfies_conj {T : A → SetRel P P} {p : P} {I : Type u}
    {φ : I → CoCoFormula.{u, v} Ar Al Abi} :
    (conj φ).Satisfies T p ↔ ∀ i, (φ i).Satisfies T p := Iff.rfl

@[simp, grind =]
theorem satisfies_disj {T : A → SetRel P P} {p : P} {I : Type u}
    {φ : I → CoCoFormula.{u, v} Ar Al Abi} :
    (disj φ).Satisfies T p ↔ ∃ i, (φ i).Satisfies T p := Iff.rfl

@[simp, grind =]
theorem satisfies_dia {T : A → SetRel P P} {p : P} {a : A} {ha : a ∈ Ar ∪ Abi}
    {φ : CoCoFormula.{u, v} Ar Al Abi} :
    (dia a ha φ).Satisfies T p ↔ ∃ p' : P, (p, p') ∈ T a ∧ φ.Satisfies T p' := Iff.rfl

@[simp, grind =]
theorem satisfies_box {T : A → SetRel P P} {p : P} {a : A} {ha : a ∈ Al ∪ Abi}
    {φ : CoCoFormula.{u, v} Ar Al Abi} :
    (box a ha φ).Satisfies T p ↔ ∀ p' : P, (p, p') ∈ T a → φ.Satisfies T p' := Iff.rfl

/-- The class $\mathcal{S}_{CC}(p) = \{\varphi \in \mathcal{L}_{CC} \mid p \models \varphi\}$
(`arXiv:2402.00964v1`, lines 181–182). -/
def satisfiedFormulas (T : A → SetRel P P) (p : P) : Set (CoCoFormula.{u, v} Ar Al Abi) :=
  {φ | φ.Satisfies T p}

lemma satisfiedFormulas_def (T : A → SetRel P P) (p : P) :
    satisfiedFormulas (Ar := Ar) (Al := Al) (Abi := Abi) T p =
      {φ : CoCoFormula.{u, v} Ar Al Abi | φ.Satisfies T p} := rfl

@[simp, grind =]
theorem mem_satisfiedFormulas_iff {T : A → SetRel P P} {p : P}
    {φ : CoCoFormula.{u, v} Ar Al Abi} :
    φ ∈ satisfiedFormulas (Ar := Ar) (Al := Al) (Abi := Abi) T p ↔ φ.Satisfies T p := Iff.rfl

/-- Logical preorder $p \preceq_{CC} q$ defined by $\mathcal{S}_{CC}(p) \subseteq
\mathcal{S}_{CC}(q)$ (`arXiv:2402.00964v1`, line 182). -/
def CoCoPreorder (Ar Al Abi : Set A) (TP : A → SetRel P P) (p : P)
    (TQ : A → SetRel Q Q) (q : Q) : Prop :=
  ∀ φ : CoCoFormula.{u, v} Ar Al Abi, φ.Satisfies TP p → φ.Satisfies TQ q

lemma coCoPreorder_def (Ar Al Abi : Set A) (TP : A → SetRel P P) (p : P)
    (TQ : A → SetRel Q Q) (q : Q) :
    CoCoPreorder.{u, v} Ar Al Abi TP p TQ q =
      (∀ φ : CoCoFormula.{u, v} Ar Al Abi, φ.Satisfies TP p → φ.Satisfies TQ q) := rfl

@[simp, grind =]
theorem coCoPreorder_iff {TP : A → SetRel P P} {p : P} {TQ : A → SetRel Q Q} {q : Q} :
    CoCoPreorder.{u, v} Ar Al Abi TP p TQ q ↔
      ∀ φ : CoCoFormula.{u, v} Ar Al Abi, φ.Satisfies TP p → φ.Satisfies TQ q := Iff.rfl

theorem coCoPreorder_iff_subset {TP : A → SetRel P P} {p : P} {TQ : A → SetRel Q Q} {q : Q} :
    CoCoPreorder.{u, v} Ar Al Abi TP p TQ q ↔
      satisfiedFormulas.{u, v} (Ar := Ar) (Al := Al) (Abi := Abi) TP p ⊆
        satisfiedFormulas.{u, v} (Ar := Ar) (Al := Al) (Abi := Abi) TQ q :=
  Iff.rfl

theorem CoCoPreorder.refl (Ar Al Abi : Set A) (T : A → SetRel P P) (p : P) :
    CoCoPreorder.{u, v} Ar Al Abi T p T p := fun _ h ↦ h

theorem CoCoPreorder.trans {TP : A → SetRel P P} {p : P} {TQ : A → SetRel Q Q} {q : Q}
    {TR : A → SetRel R R} {r : R}
    (h₁₂ : CoCoPreorder.{u, v} Ar Al Abi TP p TQ q)
    (h₂₃ : CoCoPreorder.{u, v} Ar Al Abi TQ q TR r) :
    CoCoPreorder.{u, v} Ar Al Abi TP p TR r :=
  fun φ h ↦ h₂₃ φ (h₁₂ φ h)

end CoCoFormula

section CoCoBridges

open CoCoFormula

variable {A : Type v} {Ar Al Abi : Set A} {P : Type w} {Q : Type w₁}

/-- Every covariant-contravariant simulation preserves $\mathcal{L}_{CC}$-satisfaction
(Proposition 1, left-to-right inductive step, lines 194–210). -/
theorem SetRel.IsCoCoSimulation.satisfies_coCoFormula {TP : A → SetRel P P}
    {TQ : A → SetRel Q Q} {S : SetRel P Q} (hS : SetRel.IsCoCoSimulation Ar Al Abi TP TQ S)
    {p : P} {q : Q} (hpq : (p, q) ∈ S) (φ : CoCoFormula.{u, v} Ar Al Abi) :
    φ.Satisfies TP p → φ.Satisfies TQ q := by
  induction φ generalizing p q with
  | tt => intro _; trivial
  | ff => exact False.elim
  | conj _ ih => intro h i; exact ih i hpq (h i)
  | disj _ ih => rintro ⟨i, hi⟩; exact ⟨i, ih i hpq hi⟩
  | dia a ha _ ih =>
    rintro ⟨p', hp', hφ⟩
    obtain ⟨q', hq', hpq'⟩ := hS.forth hpq ha hp'
    exact ⟨q', hq', ih hpq' hφ⟩
  | box a ha _ ih =>
    intro h q' hq'
    obtain ⟨p', hp', hpq'⟩ := hS.back hpq ha hq'
    exact ih hpq' (h p' hp')

/-- Proposition 1 (soundness, arbitrary index universe `u`):
$p \lesssim_{CC} q \implies p \preceq_{CC} q$. -/
theorem SetRel.CoCoSimulates.coCoPreorder {TP : A → SetRel P P} {p : P}
    {TQ : A → SetRel Q Q} {q : Q} (h : SetRel.CoCoSimulates Ar Al Abi TP p TQ q) :
    CoCoPreorder.{u, v} Ar Al Abi TP p TQ q := by
  obtain ⟨S, hS, hpq⟩ := h
  exact fun φ hφ ↦ hS.satisfies_coCoFormula hpq φ hφ

/-- Proposition 1 (completeness relation, lines 212–216): at index universe `max w w₁`, the
logical preorder $\preceq_{CC}$ is itself a covariant-contravariant simulation. -/
theorem CoCoFormula.isCoCoSimulation_coCoPreorder (Ar Al Abi : Set A) (TP : A → SetRel P P)
    (TQ : A → SetRel Q Q) :
    SetRel.IsCoCoSimulation Ar Al Abi TP TQ
      {r : P × Q | CoCoPreorder.{max w w₁, v} Ar Al Abi TP r.1 TQ r.2} := by
  classical
  rintro p q hpre
  constructor
  · intro a ha p' hp'
    by_contra hnone
    push Not at hnone
    have hsep : ∀ q' : {q' : Q // (q, q') ∈ TQ a},
        ∃ φ : CoCoFormula.{max w w₁, v} Ar Al Abi,
          φ.Satisfies TP p' ∧ ¬ φ.Satisfies TQ q'.1 := by
      intro q'
      have hnot : ¬ CoCoPreorder.{max w w₁, v} Ar Al Abi TP p' TQ q'.1 :=
        fun hq ↦ hnone q'.1 q'.2 hq
      simp only [coCoPreorder_iff] at hnot
      push Not at hnot
      exact hnot
    choose φ hφp hφq using hsep
    let ι := ULift.{max w w₁} {q' : Q // (q, q') ∈ TQ a}
    let big : CoCoFormula.{max w w₁, v} Ar Al Abi := .dia a ha (.conj fun x : ι ↦ φ x.down)
    have hpsat : big.Satisfies TP p := ⟨p', hp', fun x ↦ hφp x.down⟩
    obtain ⟨q₀, hq₀, hconj⟩ := satisfies_dia.mp (hpre big hpsat)
    exact hφq ⟨q₀, hq₀⟩ (hconj ⟨⟨q₀, hq₀⟩⟩)
  · intro a ha q' hq'
    by_contra hnone
    push Not at hnone
    have hsep : ∀ p' : {p' : P // (p, p') ∈ TP a},
        ∃ φ : CoCoFormula.{max w w₁, v} Ar Al Abi,
          φ.Satisfies TP p'.1 ∧ ¬ φ.Satisfies TQ q' := by
      intro p'
      have hnot : ¬ CoCoPreorder.{max w w₁, v} Ar Al Abi TP p'.1 TQ q' :=
        fun hp ↦ hnone p'.1 p'.2 hp
      simp only [coCoPreorder_iff] at hnot
      push Not at hnot
      exact hnot
    choose φ hφp hφq using hsep
    let ι := ULift.{max w w₁} {p' : P // (p, p') ∈ TP a}
    let big : CoCoFormula.{max w w₁, v} Ar Al Abi := .box a ha (.disj fun x : ι ↦ φ x.down)
    have hpsat : big.Satisfies TP p := fun p' hp' ↦ ⟨⟨⟨p', hp'⟩⟩, hφp ⟨p', hp'⟩⟩
    obtain ⟨x, hx⟩ := satisfies_box.mp (hpre big hpsat) q' hq'
    exact hφq x.down hx

/-- Proposition 1 (`arXiv:2402.00964v1`, lines 189–217):
$p \lesssim_{CC} q \Longleftrightarrow p \preceq_{CC} q$. -/
theorem SetRel.coCoSimulates_iff_coCoPreorder {TP : A → SetRel P P} {p : P}
    {TQ : A → SetRel Q Q} {q : Q} :
    SetRel.CoCoSimulates Ar Al Abi TP p TQ q ↔
      CoCoPreorder.{max w w₁, v} Ar Al Abi TP p TQ q :=
  ⟨SetRel.CoCoSimulates.coCoPreorder, fun hpre ↦
    ⟨{r | CoCoPreorder.{max w w₁, v} Ar Al Abi TP r.1 TQ r.2},
      isCoCoSimulation_coCoPreorder Ar Al Abi TP TQ, hpre⟩⟩

end CoCoBridges

section Witnesses

/-- Non-vacuity and separation witness on the infinite carrier $\mathbb{Z}$: with mixed action
partition `Ar = {false}`, `Al = {true}`, `Abi = ∅`, distinct states `0 ≠ 1` satisfy `0 ≲_CC 1`
and `1 ≰_CC 0`, while `1 ≲_S 0` holds in the opposite direction for plain simulation. -/
theorem exists_nontrivial_coCoSimulates_separation :
    ∃ (A P : Type) (_ : Nontrivial P) (_ : Infinite P) (Ar Al Abi : Set A)
      (_ : SetRel.IsActionPartition Ar Al Abi) (T : A → SetRel P P) (p q : P) (_ : p ≠ q),
      SetRel.CoCoSimulates Ar Al Abi T p T q ∧
        ¬ SetRel.CoCoSimulates Ar Al Abi T q T p ∧
        _root_.SetRel.Simulates T q T p := by
  let Ar : Set Bool := {false}
  let Al : Set Bool := {true}
  let Abi : Set Bool := ∅
  let T : Bool → SetRel ℤ ℤ := fun b ↦
    if b then {r : ℤ × ℤ | r.1 = 0 ∧ r.2 = 1} else ∅
  have hpart : SetRel.IsActionPartition Ar Al Abi := by
    refine ⟨Set.eq_univ_iff_forall.mpr fun b ↦ ?_,
      Set.disjoint_left.mpr fun b h₁ h₂ ↦ ?_, Set.disjoint_empty _, Set.disjoint_empty _⟩
    · cases b
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
    · rw [Set.mem_singleton_iff] at h₁ h₂
      cases h₁.symm.trans h₂
  refine ⟨Bool, ℤ, inferInstance, inferInstance, Ar, Al, Abi, hpart, T, 0, 1, by decide,
    ?_, ?_, ?_⟩
  · refine ⟨{(0, 1)}, ?_, Set.mem_singleton _⟩
    rintro x y hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hmem)
    refine ⟨fun a ha x' hx' ↦ ?_, fun a ha y' hy' ↦ ?_⟩
    · rcases ha with ha | ha
      · rw [Set.mem_singleton_iff] at ha
        cases ha
        exact False.elim hx'
      · exact False.elim ha
    · rcases ha with ha | ha
      · rw [Set.mem_singleton_iff] at ha
        cases ha
        dsimp only [T] at hy'
        simp only [ite_true, Set.mem_ofPred_eq] at hy'
        exact absurd hy'.1 (by omega)
      · exact False.elim ha
  · intro hcoco
    have hpre := hcoco.coCoPreorder.{0}
    let φ : CoCoFormula.{0, 0} Ar Al Abi := .box true (Or.inl rfl) .ff
    have hsat1 : φ.Satisfies T (1 : ℤ) := by
      intro x hx
      dsimp only [T] at hx
      simp only [ite_true, Set.mem_ofPred_eq] at hx
      exact absurd hx.1 (by omega)
    have hsat0 : φ.Satisfies T (0 : ℤ) := hpre φ hsat1
    exact hsat0 1 (by simp [T])
  · refine ⟨{(1, 0)}, ?_, Set.mem_singleton _⟩
    rintro x y hmem b x' hx'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hmem)
    cases b
    · exact False.elim hx'
    · dsimp only [T] at hx'
      simp only [ite_true, Set.mem_ofPred_eq] at hx'
      exact absurd hx'.1 (by omega)

end Witnesses

end CoCoLogic

end CovariantContravariant

end Papers.arxiv_2402_00964
