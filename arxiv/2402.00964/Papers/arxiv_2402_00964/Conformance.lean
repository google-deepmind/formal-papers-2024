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
# Conformance Simulations and Logic $\mathcal{L}_{CS}$

Formalization of Sections 2 and 3.2 of *Logics for Contravariant Simulations*
(`arXiv:2402.00964v1`, `main.tex`, Definition 2, Definition 4
`\label{def-sem clas}`, and Proposition 2):
- Conformance simulations (`SetRel.IsConformanceSimulation`), the conformance simulation preorder
  `SetRel.ConformanceSimulates` ($\lesssim_{CS}$), and conformance equivalence
  `SetRel.ConformanceEquiv` ($=_{CS}$), together with closure under identity, composition, and
  arbitrary unions, initial-action inclusion $I(p) \subseteq I(q)$, and embedding of labeled
  bisimilarity.
- The infinitary conformance modal logic $\mathcal{L}_{CS}$ (`ConformanceFormula`) with $\true$,
  $\bigwedge_{i \in I}$, $\bigvee_{i \in I}$, and the mixed modality $a\varphi$, its alternative
  conjunctive characterization $\langle a \rangle \varphi \land [a]\varphi$, satisfied-formula
  theories (`ConformanceFormula.satisfiedFormulas`, $\mathcal{S}_{CS}$), and logical preorder
  (`ConformanceFormula.ConformancePreorder`, $\preceq_{CS}$).
- Proposition 2 (`SetRel.conformanceSimulates_iff_conformancePreorder`): $p \lesssim_{CS} q \iff
  p \preceq_{CS} q$ for arbitrary labeled transition systems.

## Main declarations

- `SetRel.IsConformanceSimulation`, `SetRel.ConformanceSimulates`, `SetRel.ConformanceEquiv`:
  Definition 2 conformance simulation relations, preorder, and equivalence.
- `ConformanceFormula`, `ConformanceFormula.ff`, `ConformanceFormula.Satisfies`,
  `ConformanceFormula.satisfies_step_iff_dia_and_box`, `ConformanceFormula.satisfiedFormulas`,
  `ConformanceFormula.ConformancePreorder`: Definition 4 syntax and semantics of $\mathcal{L}_{CS}$.
- `SetRel.ConformanceSimulates.conformancePreorder`,
  `ConformanceFormula.isConformanceSimulation_conformancePreorder`,
  `SetRel.conformanceSimulates_iff_conformancePreorder`: Proposition 2 soundness and completeness.

## Source correspondence

- `main.tex` (Definition 2, lines 127–138):
  `SetRel.IsConformanceSimulation`, `SetRel.ConformanceSimulates`, `SetRel.ConformanceEquiv`.
- `main.tex` (Section 3.2, line 225):
  `ConformanceFormula.satisfies_step_iff_dia_and_box`.
- `main.tex` (Definition 4, `\label{def-sem clas}`, lines
  228–250): `ConformanceFormula`, `ConformanceFormula.Satisfies`,
  `ConformanceFormula.satisfiedFormulas`, `ConformanceFormula.ConformancePreorder`.
- `main.tex` (Proposition 2, lines 254–277):
  `SetRel.ConformanceSimulates.conformancePreorder`,
  `ConformanceFormula.isConformanceSimulation_conformancePreorder`,
  `SetRel.conformanceSimulates_iff_conformancePreorder`.
-/

@[expose] public section

namespace Papers.arxiv_2402_00964

section Conformance

universe u v w w₁ w₂ w₃ ι

namespace SetRel

open _root_.SetRel

section ConformanceSimulations

variable {A : Type v} {P : Type w} {Q : Type w₁} {R : Type w₂}

/-- Definition 2 (`arXiv:2402.00964v1`, lines 127–138): a relation `S : SetRel P Q` is a
*conformance simulation* between `(P, TP)` and `(Q, TQ)` if whenever `(p, q) ∈ S`:
- for all $a \in A$, if $p \stackrel{a}{\to}$ then $q \stackrel{a}{\to}$ ($I(p) \subseteq I(q)$);
- for all $a \in A$ such that $q \stackrel{a}{\to} q'$ and $p \stackrel{a}{\to}$, there exists
  $p'$ with $p \stackrel{a}{\to} p'$ and $(p', q') \in S$. -/
def IsConformanceSimulation (TP : A → SetRel P P) (TQ : A → SetRel Q Q) (S : SetRel P Q) :
    Prop :=
  ∀ p q, (p, q) ∈ S →
    (∀ a, (∃ p', (p, p') ∈ TP a) → ∃ q', (q, q') ∈ TQ a) ∧
    (∀ a q', (q, q') ∈ TQ a → (∃ p', (p, p') ∈ TP a) → ∃ p', (p, p') ∈ TP a ∧ (p', q') ∈ S)

lemma isConformanceSimulation_def (TP : A → SetRel P P) (TQ : A → SetRel Q Q) (S : SetRel P Q) :
    IsConformanceSimulation TP TQ S =
      (∀ p q, (p, q) ∈ S →
        (∀ a, (∃ p', (p, p') ∈ TP a) → ∃ q', (q, q') ∈ TQ a) ∧
        (∀ a q', (q, q') ∈ TQ a → (∃ p', (p, p') ∈ TP a) →
          ∃ p', (p, p') ∈ TP a ∧ (p', q') ∈ S)) := rfl

@[simp, grind =]
theorem isConformanceSimulation_iff {TP : A → SetRel P P} {TQ : A → SetRel Q Q}
    {S : SetRel P Q} :
    IsConformanceSimulation TP TQ S ↔
      ∀ p q, (p, q) ∈ S →
        (∀ a, (∃ p', (p, p') ∈ TP a) → ∃ q', (q, q') ∈ TQ a) ∧
        (∀ a q', (q, q') ∈ TQ a → (∃ p', (p, p') ∈ TP a) →
          ∃ p', (p, p') ∈ TP a ∧ (p', q') ∈ S) := Iff.rfl

lemma IsConformanceSimulation.initActions_subset {TP : A → SetRel P P} {TQ : A → SetRel Q Q}
    {S : SetRel P Q} (hS : IsConformanceSimulation TP TQ S) {p : P} {q : Q} (hpq : (p, q) ∈ S) :
    initActions TP p ⊆ initActions TQ q :=
  fun a ha ↦ (hS p q hpq).1 a ha

lemma IsConformanceSimulation.back {TP : A → SetRel P P} {TQ : A → SetRel Q Q}
    {S : SetRel P Q} (hS : IsConformanceSimulation TP TQ S) {p : P} {q q' : Q}
    (hpq : (p, q) ∈ S) {a : A} (hq' : (q, q') ∈ TQ a) (hp : ∃ p', (p, p') ∈ TP a) :
    ∃ p' : P, (p, p') ∈ TP a ∧ (p', q') ∈ S :=
  (hS p q hpq).2 a q' hq' hp

/-- The diagonal identity relation is a conformance simulation. -/
theorem isConformanceSimulation_id (T : A → SetRel P P) :
    IsConformanceSimulation T T _root_.SetRel.id := by
  rintro p q (rfl : p = q)
  exact ⟨fun _ hp ↦ hp, fun _ q' hq' _ ↦ ⟨q', hq', rfl⟩⟩

/-- Relational composition of conformance simulations is a conformance simulation. -/
theorem IsConformanceSimulation.comp {TP : A → SetRel P P} {TQ : A → SetRel Q Q}
    {TR : A → SetRel R R} {S₁ : SetRel P Q} {S₂ : SetRel Q R}
    (h₁ : IsConformanceSimulation TP TQ S₁) (h₂ : IsConformanceSimulation TQ TR S₂) :
    IsConformanceSimulation TP TR (S₁.comp S₂) := by
  rintro p r ⟨q, h₁₂, h₂₃⟩
  refine ⟨fun a hp ↦ h₂.initActions_subset h₂₃ (h₁.initActions_subset h₁₂ hp),
    fun a r' hr' hp ↦ ?_⟩
  obtain ⟨q', hq', hqr'⟩ := h₂.back h₂₃ hr' (h₁.initActions_subset h₁₂ hp)
  obtain ⟨p', hp', hpq'⟩ := h₁.back h₁₂ hq' hp
  exact ⟨p', hp', ⟨q', hpq', hqr'⟩⟩

/-- Binary union of conformance simulations is a conformance simulation. -/
theorem IsConformanceSimulation.union {TP : A → SetRel P P} {TQ : A → SetRel Q Q}
    {S₁ S₂ : SetRel P Q} (h₁ : IsConformanceSimulation TP TQ S₁)
    (h₂ : IsConformanceSimulation TP TQ S₂) :
    IsConformanceSimulation TP TQ (S₁ ∪ S₂) := by
  rintro p q (h | h)
  · refine ⟨h₁.initActions_subset h, fun a q' hq' hp ↦ ?_⟩
    obtain ⟨p', hp', hpq'⟩ := h₁.back h hq' hp; exact ⟨p', hp', Or.inl hpq'⟩
  · refine ⟨h₂.initActions_subset h, fun a q' hq' hp ↦ ?_⟩
    obtain ⟨p', hp', hpq'⟩ := h₂.back h hq' hp; exact ⟨p', hp', Or.inr hpq'⟩

/-- Set-theoretic union of conformance simulations is a conformance simulation. -/
theorem isConformanceSimulation_sUnion {TP : A → SetRel P P} {TQ : A → SetRel Q Q}
    {𝒮 : Set (SetRel P Q)} (h𝒮 : ∀ S ∈ 𝒮, IsConformanceSimulation TP TQ S) :
    IsConformanceSimulation TP TQ (⋃₀ 𝒮) := by
  rintro p q ⟨S, hSmem, hpq⟩
  refine ⟨(h𝒮 S hSmem).initActions_subset hpq, fun a q' hq' hp ↦ ?_⟩
  obtain ⟨p', hp', hpq'⟩ := (h𝒮 S hSmem).back hpq hq' hp
  exact ⟨p', hp', ⟨S, hSmem, hpq'⟩⟩

/-- Indexed union of conformance simulations is a conformance simulation. -/
theorem isConformanceSimulation_iUnion {ι : Sort u} {TP : A → SetRel P P} {TQ : A → SetRel Q Q}
    {S : ι → SetRel P Q} (hS : ∀ i, IsConformanceSimulation TP TQ (S i)) :
    IsConformanceSimulation TP TQ (⋃ i, S i) :=
  isConformanceSimulation_sUnion (by rintro _ ⟨i, rfl⟩; exact hS i)

/-- Conformance simulation preorder $p \lesssim_{CS} q$ (`arXiv:2402.00964v1`, line 137):
there exists a conformance simulation relating `(p, q)`. -/
def ConformanceSimulates (TP : A → SetRel P P) (p : P) (TQ : A → SetRel Q Q) (q : Q) : Prop :=
  ∃ S : SetRel P Q, IsConformanceSimulation TP TQ S ∧ (p, q) ∈ S

lemma conformanceSimulates_def (TP : A → SetRel P P) (p : P) (TQ : A → SetRel Q Q) (q : Q) :
    ConformanceSimulates TP p TQ q =
      (∃ S : SetRel P Q, IsConformanceSimulation TP TQ S ∧ (p, q) ∈ S) := rfl

@[simp, grind =]
theorem conformanceSimulates_iff {TP : A → SetRel P P} {p : P} {TQ : A → SetRel Q Q} {q : Q} :
    ConformanceSimulates TP p TQ q ↔
      ∃ S : SetRel P Q, IsConformanceSimulation TP TQ S ∧ (p, q) ∈ S := Iff.rfl

/-- Mutual conformance simulation equivalence $p =_{CS} q$ (`arXiv:2402.00964v1`, line 305). -/
def ConformanceEquiv (TP : A → SetRel P P) (p : P) (TQ : A → SetRel Q Q) (q : Q) : Prop :=
  ConformanceSimulates TP p TQ q ∧ ConformanceSimulates TQ q TP p

lemma conformanceEquiv_def (TP : A → SetRel P P) (p : P) (TQ : A → SetRel Q Q) (q : Q) :
    ConformanceEquiv TP p TQ q =
      (ConformanceSimulates TP p TQ q ∧ ConformanceSimulates TQ q TP p) := rfl

@[simp, grind =]
theorem conformanceEquiv_iff {TP : A → SetRel P P} {p : P} {TQ : A → SetRel Q Q} {q : Q} :
    ConformanceEquiv TP p TQ q ↔
      ConformanceSimulates TP p TQ q ∧ ConformanceSimulates TQ q TP p := Iff.rfl

/-- Reflexivity of `SetRel.ConformanceSimulates`. -/
theorem ConformanceSimulates.refl (T : A → SetRel P P) (p : P) :
    ConformanceSimulates T p T p :=
  ⟨_root_.SetRel.id, isConformanceSimulation_id T, rfl⟩

/-- Transitivity of `SetRel.ConformanceSimulates`. -/
theorem ConformanceSimulates.trans {TP : A → SetRel P P} {p : P} {TQ : A → SetRel Q Q} {q : Q}
    {TR : A → SetRel R R} {r : R}
    (h₁₂ : ConformanceSimulates TP p TQ q) (h₂₃ : ConformanceSimulates TQ q TR r) :
    ConformanceSimulates TP p TR r := by
  obtain ⟨S₁, hS₁, hm₁⟩ := h₁₂
  obtain ⟨S₂, hS₂, hm₂⟩ := h₂₃
  exact ⟨S₁.comp S₂, hS₁.comp hS₂, ⟨q, hm₁, hm₂⟩⟩

/-- Reflexivity of `SetRel.ConformanceEquiv`. -/
theorem ConformanceEquiv.refl (T : A → SetRel P P) (p : P) : ConformanceEquiv T p T p :=
  ⟨ConformanceSimulates.refl T p, ConformanceSimulates.refl T p⟩

/-- Symmetry of `SetRel.ConformanceEquiv`. -/
theorem ConformanceEquiv.symm {TP : A → SetRel P P} {p : P} {TQ : A → SetRel Q Q} {q : Q}
    (h : ConformanceEquiv TP p TQ q) : ConformanceEquiv TQ q TP p :=
  ⟨h.2, h.1⟩

/-- Transitivity of `SetRel.ConformanceEquiv`. -/
theorem ConformanceEquiv.trans {TP : A → SetRel P P} {p : P} {TQ : A → SetRel Q Q} {q : Q}
    {TR : A → SetRel R R} {r : R}
    (h₁₂ : ConformanceEquiv TP p TQ q) (h₂₃ : ConformanceEquiv TQ q TR r) :
    ConformanceEquiv TP p TR r :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- `SetRel.ConformanceSimulates` is itself the greatest conformance simulation. -/
theorem isConformanceSimulation_conformanceSimulates (TP : A → SetRel P P)
    (TQ : A → SetRel Q Q) :
    IsConformanceSimulation TP TQ
      {r : P × Q | ConformanceSimulates TP r.1 TQ r.2} := by
  rintro p q ⟨S, hS, hpq⟩
  refine ⟨hS.initActions_subset hpq, fun a q' hq' hp ↦ ?_⟩
  obtain ⟨p', hp', hpq'⟩ := hS.back hpq hq' hp
  exact ⟨p', hp', ⟨S, hS, hpq'⟩⟩

/-- Conformance simulation preserves initially enabled actions: $p \lesssim_{CS} q \implies
I(p) \subseteq I(q)$. -/
theorem ConformanceSimulates.initActions_subset {TP : A → SetRel P P} {p : P}
    {TQ : A → SetRel Q Q} {q : Q} (h : ConformanceSimulates TP p TQ q) :
    initActions TP p ⊆ initActions TQ q := by
  obtain ⟨S, hS, hpq⟩ := h
  exact hS.initActions_subset hpq

/-- Every labeled bisimulation is a conformance simulation. -/
theorem LabeledBisimilar.conformanceSimulates {TP : A → SetRel P P} {p : P}
    {TQ : A → SetRel Q Q} {q : Q} (h : LabeledBisimilar TP p TQ q) :
    ConformanceSimulates TP p TQ q := by
  obtain ⟨B, hB, hpq⟩ := h
  refine ⟨B, ?_, hpq⟩
  intro x y hxy
  refine ⟨fun a ⟨x', hx'⟩ ↦ ?_, fun a y' hy' _ ↦ ?_⟩
  · obtain ⟨y', hy', -⟩ := hB.1.step hxy hx'
    exact ⟨y', hy'⟩
  · obtain ⟨x', hx', hy'x'⟩ := hB.2.step hxy hy'
    exact ⟨x', hx', hy'x'⟩

end ConformanceSimulations

end SetRel

section ConformanceLogic

/-- Definition 4 (`\label{def-sem clas}`, lines 228–235): the class $\mathcal{L}_{CS}$ of
conformance simulation formulas over action alphabet `A : Type v`, with conjunctions and
disjunctions indexed by `I : Type u`. -/
inductive ConformanceFormula (A : Type v) : Type (max v (u + 1)) where
  /-- Verum $\true$. -/
  | tt : ConformanceFormula A
  /-- Infinitary conjunction $\bigwedge_{i \in I} \varphi_i$. -/
  | conj {I : Type u} (φ : I → ConformanceFormula A) : ConformanceFormula A
  /-- Infinitary disjunction $\bigvee_{i \in I} \varphi_i$. -/
  | disj {I : Type u} (φ : I → ConformanceFormula A) : ConformanceFormula A
  /-- Mixed conformance modality $a\varphi$. -/
  | step (a : A) (φ : ConformanceFormula A) : ConformanceFormula A

namespace ConformanceFormula

instance instInhabited (A : Type v) : Inhabited (ConformanceFormula.{u, v} A) := ⟨.tt⟩

/-- Derived falsum formula $\bot := \bigvee_{\emptyset} \varphi_i$ in $\mathcal{L}_{CS}$. -/
def ff {A : Type v} : ConformanceFormula.{u, v} A :=
  .disj (fun x : ULift.{u} PEmpty ↦ PEmpty.elim x.down)

instance instNontrivial (A : Type v) : Nontrivial (ConformanceFormula.{u, v} A) :=
  ⟨⟨.tt, .ff, by rintro ⟨⟩⟩⟩

variable {A : Type v} {P : Type w} {Q : Type w₁} {R : Type w₂}

/-- Definition 4 satisfaction relation `p ⊨ φ` (`arXiv:2402.00964v1`, lines 237–247). -/
def Satisfies (T : A → SetRel P P) : P → ConformanceFormula.{u, v} A → Prop
  | _, .tt => True
  | p, .conj φ => ∀ i, Satisfies T p (φ i)
  | p, .disj φ => ∃ i, Satisfies T p (φ i)
  | p, .step a φ => (∃ p' : P, (p, p') ∈ T a) ∧ ∀ p' : P, (p, p') ∈ T a → Satisfies T p' φ

lemma satisfies_def (T : A → SetRel P P) (p : P) (φ : ConformanceFormula.{u, v} A) :
    φ.Satisfies T p = match φ with
      | .tt => True
      | .conj ψ => ∀ i, (ψ i).Satisfies T p
      | .disj ψ => ∃ i, (ψ i).Satisfies T p
      | .step a ψ =>
        (∃ p' : P, (p, p') ∈ T a) ∧ ∀ p' : P, (p, p') ∈ T a → ψ.Satisfies T p' := by
  cases φ <;> rfl

@[simp]
theorem satisfies_tt (T : A → SetRel P P) (p : P) :
    (tt : ConformanceFormula.{u, v} A).Satisfies T p := trivial

@[simp]
theorem satisfies_ff (T : A → SetRel P P) (p : P) :
    ¬ (ff : ConformanceFormula.{u, v} A).Satisfies T p := by
  rintro ⟨x, _⟩
  exact PEmpty.elim x.down

@[simp, grind =]
theorem satisfies_conj {T : A → SetRel P P} {p : P} {I : Type u}
    {φ : I → ConformanceFormula.{u, v} A} :
    (conj φ).Satisfies T p ↔ ∀ i, (φ i).Satisfies T p := Iff.rfl

@[simp, grind =]
theorem satisfies_disj {T : A → SetRel P P} {p : P} {I : Type u}
    {φ : I → ConformanceFormula.{u, v} A} :
    (disj φ).Satisfies T p ↔ ∃ i, (φ i).Satisfies T p := Iff.rfl

@[simp, grind =]
theorem satisfies_step {T : A → SetRel P P} {p : P} {a : A} {φ : ConformanceFormula.{u, v} A} :
    (step a φ).Satisfies T p ↔
      (∃ p' : P, (p, p') ∈ T a) ∧ ∀ p' : P, (p, p') ∈ T a → φ.Satisfies T p' := Iff.rfl

/-- Alternative characterization of the mixed conformance modality as
`⟨a⟩φ ∧ [a]φ` (`arXiv:2402.00964v1`, Section 3.2, line 225):
$p \models a\varphi \iff (p \models \langle a \rangle \varphi \land p \models [a]\varphi)$. -/
theorem satisfies_step_iff_dia_and_box {T : A → SetRel P P} {p : P} {a : A}
    {φ : ConformanceFormula.{u, v} A} :
    (step a φ).Satisfies T p ↔
      (∃ p' : P, (p, p') ∈ T a ∧ φ.Satisfies T p') ∧
        (∀ p' : P, (p, p') ∈ T a → φ.Satisfies T p') :=
  ⟨fun ⟨⟨p', hp'⟩, hall⟩ ↦ ⟨⟨p', hp', hall p' hp'⟩, hall⟩,
    fun ⟨⟨p', hp', _⟩, hall⟩ ↦ ⟨⟨p', hp'⟩, hall⟩⟩

/-- The class $\mathcal{S}_{CS}(p) = \{\varphi \in \mathcal{L}_{CS} \mid p \models \varphi\}$
(`arXiv:2402.00964v1`, lines 248–249). -/
def satisfiedFormulas (T : A → SetRel P P) (p : P) : Set (ConformanceFormula.{u, v} A) :=
  {φ | φ.Satisfies T p}

lemma satisfiedFormulas_def (T : A → SetRel P P) (p : P) :
    satisfiedFormulas T p = {φ : ConformanceFormula.{u, v} A | φ.Satisfies T p} := rfl

@[simp, grind =]
theorem mem_satisfiedFormulas_iff {T : A → SetRel P P} {p : P}
    {φ : ConformanceFormula.{u, v} A} :
    φ ∈ satisfiedFormulas T p ↔ φ.Satisfies T p := Iff.rfl

/-- Logical preorder $p \preceq_{CS} q$ defined by $\mathcal{S}_{CS}(p) \subseteq
\mathcal{S}_{CS}(q)$ (`arXiv:2402.00964v1`, line 249). -/
def ConformancePreorder (TP : A → SetRel P P) (p : P) (TQ : A → SetRel Q Q) (q : Q) : Prop :=
  ∀ φ : ConformanceFormula.{u, v} A, φ.Satisfies TP p → φ.Satisfies TQ q

lemma conformancePreorder_def (TP : A → SetRel P P) (p : P) (TQ : A → SetRel Q Q) (q : Q) :
    ConformancePreorder.{u, v} TP p TQ q =
      (∀ φ : ConformanceFormula.{u, v} A, φ.Satisfies TP p → φ.Satisfies TQ q) := rfl

@[simp, grind =]
theorem conformancePreorder_iff {TP : A → SetRel P P} {p : P} {TQ : A → SetRel Q Q} {q : Q} :
    ConformancePreorder.{u, v} TP p TQ q ↔
      ∀ φ : ConformanceFormula.{u, v} A, φ.Satisfies TP p → φ.Satisfies TQ q := Iff.rfl

theorem conformancePreorder_iff_subset {TP : A → SetRel P P} {p : P}
    {TQ : A → SetRel Q Q} {q : Q} :
    ConformancePreorder.{u, v} TP p TQ q ↔
      satisfiedFormulas.{u, v} TP p ⊆ satisfiedFormulas.{u, v} TQ q := Iff.rfl

theorem ConformancePreorder.refl (T : A → SetRel P P) (p : P) :
    ConformancePreorder.{u, v} T p T p := fun _ h ↦ h

theorem ConformancePreorder.trans {TP : A → SetRel P P} {p : P} {TQ : A → SetRel Q Q} {q : Q}
    {TR : A → SetRel R R} {r : R}
    (h₁₂ : ConformancePreorder.{u, v} TP p TQ q)
    (h₂₃ : ConformancePreorder.{u, v} TQ q TR r) :
    ConformancePreorder.{u, v} TP p TR r :=
  fun φ h ↦ h₂₃ φ (h₁₂ φ h)

end ConformanceFormula

section ConformanceBridges

open ConformanceFormula

variable {A : Type v} {P : Type w} {Q : Type w₁}

/-- Every conformance simulation preserves $\mathcal{L}_{CS}$-satisfaction
(Proposition 2, left-to-right inductive step, lines 259–273). -/
theorem SetRel.IsConformanceSimulation.satisfies_conformanceFormula {TP : A → SetRel P P}
    {TQ : A → SetRel Q Q} {S : SetRel P Q} (hS : SetRel.IsConformanceSimulation TP TQ S)
    {p : P} {q : Q} (hpq : (p, q) ∈ S) (φ : ConformanceFormula.{u, v} A) :
    φ.Satisfies TP p → φ.Satisfies TQ q := by
  induction φ generalizing p q with
  | tt => intro _; trivial
  | conj _ ih => intro h i; exact ih i hpq (h i)
  | disj _ ih => rintro ⟨i, hi⟩; exact ⟨i, ih i hpq hi⟩
  | step a _ ih =>
    rintro ⟨hp, hall⟩
    refine ⟨hS.initActions_subset hpq hp, fun q' hq' ↦ ?_⟩
    obtain ⟨p', hp', hpq'⟩ := hS.back hpq hq' hp
    exact ih hpq' (hall p' hp')

/-- Proposition 2 (soundness, arbitrary index universe `u`):
$p \lesssim_{CS} q \implies p \preceq_{CS} q$. -/
theorem SetRel.ConformanceSimulates.conformancePreorder {TP : A → SetRel P P} {p : P}
    {TQ : A → SetRel Q Q} {q : Q} (h : SetRel.ConformanceSimulates TP p TQ q) :
    ConformancePreorder.{u, v} TP p TQ q := by
  obtain ⟨S, hS, hpq⟩ := h
  exact fun φ hφ ↦ hS.satisfies_conformanceFormula hpq φ hφ

/-- Proposition 2 (completeness relation, lines 275–277): at index universe `max w w₁`, the
logical preorder $\preceq_{CS}$ is itself a conformance simulation. -/
theorem ConformanceFormula.isConformanceSimulation_conformancePreorder (TP : A → SetRel P P)
    (TQ : A → SetRel Q Q) :
    SetRel.IsConformanceSimulation TP TQ
      {r : P × Q | ConformancePreorder.{max w w₁, v} TP r.1 TQ r.2} := by
  classical
  rintro p q hpre
  constructor
  · intro a hp
    have hsatp : (step a (.tt : ConformanceFormula.{max w w₁, v} A)).Satisfies TP p :=
      ⟨hp, fun _ _ ↦ trivial⟩
    exact (satisfies_step.mp (hpre _ hsatp)).1
  · intro a q' hq' hp
    by_contra hnone
    push Not at hnone
    have hsep : ∀ p' : {p' : P // (p, p') ∈ TP a},
        ∃ φ : ConformanceFormula.{max w w₁, v} A,
          φ.Satisfies TP p'.1 ∧ ¬ φ.Satisfies TQ q' := by
      intro p'
      have hnot : ¬ ConformancePreorder.{max w w₁, v} TP p'.1 TQ q' :=
        fun h ↦ hnone p'.1 p'.2 h
      simp only [conformancePreorder_iff] at hnot
      push Not at hnot
      exact hnot
    choose φ hφp hφq using hsep
    let ι := ULift.{max w w₁} {p' : P // (p, p') ∈ TP a}
    let big : ConformanceFormula.{max w w₁, v} A := .step a (.disj fun x : ι ↦ φ x.down)
    have hpsat : big.Satisfies TP p := ⟨hp, fun p' hp' ↦ ⟨⟨⟨p', hp'⟩⟩, hφp ⟨p', hp'⟩⟩⟩
    obtain ⟨_, hall⟩ := satisfies_step.mp (hpre big hpsat)
    obtain ⟨x, hx⟩ := hall q' hq'
    exact hφq x.down hx

/-- Proposition 2 (`arXiv:2402.00964v1`, lines 254–277):
$p \lesssim_{CS} q \Longleftrightarrow p \preceq_{CS} q$. -/
theorem SetRel.conformanceSimulates_iff_conformancePreorder {TP : A → SetRel P P} {p : P}
    {TQ : A → SetRel Q Q} {q : Q} :
    SetRel.ConformanceSimulates TP p TQ q ↔
      ConformancePreorder.{max w w₁, v} TP p TQ q :=
  ⟨SetRel.ConformanceSimulates.conformancePreorder, fun hpre ↦
    ⟨{r | ConformancePreorder.{max w w₁, v} TP r.1 TQ r.2},
      isConformanceSimulation_conformancePreorder TP TQ, hpre⟩⟩

/-- Logical equivalence characterization of conformance simulation equivalence $=_{CS}$. -/
theorem SetRel.conformanceEquiv_iff_forall_iff {TP : A → SetRel P P} {p : P}
    {TQ : A → SetRel Q Q} {q : Q} :
    SetRel.ConformanceEquiv TP p TQ q ↔
      ∀ φ : ConformanceFormula.{max w w₁, v} A, φ.Satisfies TP p ↔ φ.Satisfies TQ q := by
  rw [SetRel.conformanceEquiv_iff, SetRel.conformanceSimulates_iff_conformancePreorder,
    SetRel.conformanceSimulates_iff_conformancePreorder]
  exact ⟨fun ⟨h₁, h₂⟩ φ ↦ ⟨h₁ φ, h₂ φ⟩, fun h ↦ ⟨fun φ ↦ (h φ).mp, fun φ ↦ (h φ).mpr⟩⟩

end ConformanceBridges

section Witnesses

/-- Non-vacuity and separation witness on the infinite carrier $\mathbb{Z}$: distinct states
`0 ≠ 1` satisfy `0 ≲_CS 1`, `1 ≰_CS 0`, and `1 ≲_S 0`, demonstrating that conformance
simulation is distinct from both plain simulation and labeled bisimilarity. -/
theorem exists_nontrivial_conformanceSimulates_separation :
    ∃ (A P : Type) (_ : Nontrivial P) (_ : Infinite P) (T : A → SetRel P P) (p q : P)
      (_ : p ≠ q), SetRel.ConformanceSimulates T p T q ∧
        ¬ SetRel.ConformanceSimulates T q T p ∧
        _root_.SetRel.Simulates T q T p := by
  let T : Bool → SetRel ℤ ℤ := fun b ↦
    if b then {r : ℤ × ℤ | r = (3, 3)}
    else {r : ℤ × ℤ | r = (0, 2) ∨ r = (0, 3) ∨ r = (1, 3)}
  refine ⟨Bool, ℤ, inferInstance, inferInstance, T, 0, 1, by decide, ?_, ?_, ?_⟩
  · refine ⟨{(0, 1), (3, 3)}, ?_, Set.mem_insert _ _⟩
    rintro x y hmem
    rcases hmem with h₀₁ | h₃₃
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₀₁
      refine ⟨fun b ⟨x', hx'⟩ ↦ ?_, fun b y' hy' _ ↦ ?_⟩
      · cases b
        · exact ⟨3, by simp [T]⟩
        · dsimp only [T] at hx'; simp only [ite_true, Set.mem_ofPred_eq] at hx'
          exact absurd (Prod.mk.inj hx').1 (by omega)
      · cases b
        · dsimp only [T] at hy'; simp only [Bool.false_eq_true, ite_false, Set.mem_ofPred_eq] at hy'
          rcases hy' with h | h | h
          · exact absurd (Prod.mk.inj h).1 (by omega)
          · exact absurd (Prod.mk.inj h).1 (by omega)
          · obtain ⟨_, rfl⟩ := Prod.mk.inj h
            exact ⟨3, by simp [T], Or.inr (Set.mem_singleton _)⟩
        · dsimp only [T] at hy'; simp only [ite_true, Set.mem_ofPred_eq] at hy'
          exact absurd (Prod.mk.inj hy').1 (by omega)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h₃₃)
      refine ⟨fun b ⟨x', hx'⟩ ↦ ⟨x', hx'⟩, fun b y' hy' _ ↦ ?_⟩
      cases b
      · dsimp only [T] at hy'; simp only [Bool.false_eq_true, ite_false, Set.mem_ofPred_eq] at hy'
        rcases hy' with h | h | h <;> exact absurd (Prod.mk.inj h).1 (by omega)
      · dsimp only [T] at hy'; simp only [ite_true, Set.mem_ofPred_eq] at hy'
        obtain ⟨_, rfl⟩ := Prod.mk.inj hy'
        exact ⟨3, by simp [T], Or.inr (Set.mem_singleton _)⟩
  · intro hcs
    let φ : ConformanceFormula.{0, 0} Bool := .step false (.step true .tt)
    have hsat1 : φ.Satisfies T (1 : ℤ) := by
      refine ⟨⟨3, by simp [T]⟩, fun x hx ↦ ?_⟩
      dsimp only [T] at hx; simp only [Bool.false_eq_true, ite_false, Set.mem_ofPred_eq] at hx
      rcases hx with h | h | h
      · exact absurd (Prod.mk.inj h).1 (by omega)
      · exact absurd (Prod.mk.inj h).1 (by omega)
      · obtain ⟨_, rfl⟩ := Prod.mk.inj h
        exact ⟨⟨3, by simp [T]⟩, fun _ _ ↦ trivial⟩
    have hsat0 := hcs.conformancePreorder.{0} φ hsat1
    obtain ⟨-, hall⟩ := hsat0
    have h2 : (∃ z, (2, z) ∈ T true) ∧ ∀ z, (2, z) ∈ T true → True := hall 2 (by simp [T])
    obtain ⟨z, hz⟩ := h2.1
    dsimp only [T] at hz; simp only [ite_true, Set.mem_ofPred_eq] at hz
    exact absurd (Prod.mk.inj hz).1 (by omega)
  · refine ⟨{(1, 0), (3, 3)}, ?_, Set.mem_insert _ _⟩
    rintro x y hmem b x' hx'
    rcases hmem with h₁₀ | h₃₃
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁₀
      cases b
      · dsimp only [T] at hx'; simp only [Bool.false_eq_true, ite_false, Set.mem_ofPred_eq] at hx'
        rcases hx' with h | h | h
        · exact absurd (Prod.mk.inj h).1 (by omega)
        · exact absurd (Prod.mk.inj h).1 (by omega)
        · obtain ⟨_, rfl⟩ := Prod.mk.inj h
          exact ⟨3, by simp [T], Or.inr (Set.mem_singleton _)⟩
      · dsimp only [T] at hx'; simp only [ite_true, Set.mem_ofPred_eq] at hx'
        exact absurd (Prod.mk.inj hx').1 (by omega)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h₃₃)
      cases b
      · dsimp only [T] at hx'; simp only [Bool.false_eq_true, ite_false, Set.mem_ofPred_eq] at hx'
        rcases hx' with h | h | h <;> exact absurd (Prod.mk.inj h).1 (by omega)
      · dsimp only [T] at hx'; simp only [ite_true, Set.mem_ofPred_eq] at hx'
        obtain ⟨_, rfl⟩ := Prod.mk.inj hx'
        exact ⟨3, by simp [T], Or.inr (Set.mem_singleton _)⟩

end Witnesses

end ConformanceLogic

end Conformance

end Papers.arxiv_2402_00964
