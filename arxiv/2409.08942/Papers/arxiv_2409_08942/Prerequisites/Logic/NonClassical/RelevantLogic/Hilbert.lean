module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shawn Standefer, Shay Allen Logan, Thomas
   Macaulay Ferguson, "Topics, Non-Uniform Substitutions, and Variable Sharing",
   arXiv:2409.08942v1, https://arxiv.org/abs/2409.08942v1, DOI:
   https://doi.org/10.1017/s1755020325100725. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08942.Prerequisites.Logic.NonClassical.RelevantLogic.Syntax
public import PaperLib.Order.Lattice.InvolutionLattice

/-!
# Hilbert Calculi and Matrix Semantics of Relevant Logics $\mathbf{BM}$ and $\mathbf{B}$

Hilbert-style proof systems for Fuhrmann's basic De Morgan relevant logic $\mathbf{BM}$
(`RelevantLogic.RelevantFormula.BMProvable`, `RelevantLogic.RelevantFormula.bmLogic`), Routley and
Meyer's basement relevant logic $\mathbf{B}$ (`RelevantLogic.RelevantFormula.BProvable`,
`RelevantLogic.RelevantFormula.bLogic`), and the minimal calculus $\mathbf{B}_{\mathrm{min}}$
(`RelevantLogic.RelevantFormula.BMinProvable`, `RelevantLogic.RelevantFormula.bMinLogic`) over an
arbitrary universe-polymorphic variable carrier `α : Type u`, together with equivalence of
$\mathbf{B}_{\mathrm{min}}$ and $\mathbf{B}$, substitution and renaming invariance, classical
Boolean soundness, algebraic matrix semantics (`RelevantLogic.RelevantMatrix`,
`RelevantLogic.RelevantMatrix.IsBMMatrix`, `RelevantLogic.RelevantMatrix.IsBMatrix`),
order-determined matrices (`RelevantLogic.RelevantMatrix.orderMatrix`), and explicit finite
separating matrices establishing $\mathbf{BM} \subsetneq \mathbf{B} \subsetneq \mathbf{CL}$ and
refuting classical fallacies of relevance under standard Lean axioms.

## Main declarations

- `RelevantLogic.RelevantFormula.BMProvable`, `RelevantLogic.RelevantFormula.BProvable`,
  `RelevantLogic.RelevantFormula.BMinProvable`, `RelevantLogic.RelevantFormula.bmLogic`,
  `RelevantLogic.RelevantFormula.bLogic`, `RelevantLogic.RelevantFormula.bMinLogic`.
- `RelevantLogic.RelevantFormula.BMProvable.prefixing`,
  `RelevantLogic.RelevantFormula.BMProvable.suffixing`,
  `RelevantLogic.RelevantFormula.BMProvable.trans`,
  `RelevantLogic.RelevantFormula.BMProvable.and_mono`,
  `RelevantLogic.RelevantFormula.BMProvable.or_mono`,
  `RelevantLogic.RelevantFormula.BMProvable.distrib_converse`,
  `RelevantLogic.RelevantFormula.BMinProvable.dni`,
  `RelevantLogic.RelevantFormula.BMinProvable.r3`,
  `RelevantLogic.RelevantFormula.BMinProvable.a8`,
  `RelevantLogic.RelevantFormula.BMinProvable.a7`.
- `RelevantLogic.RelevantFormula.bMinProvable_iff_bProvable`,
  `RelevantLogic.RelevantFormula.bMinLogic_eq_bLogic`,
  `RelevantLogic.RelevantFormula.BMProvable.toBProvable`,
  `RelevantLogic.RelevantFormula.bmLogic_subset_bLogic`,
  `RelevantLogic.RelevantFormula.BMProvable.subst`,
  `RelevantLogic.RelevantFormula.BProvable.subst`,
  `RelevantLogic.RelevantFormula.isPlainSubstClosed_bmLogic`,
  `RelevantLogic.RelevantFormula.isPlainSubstClosed_bLogic`,
  `RelevantLogic.RelevantFormula.BMProvable.isClassicalTautology`,
  `RelevantLogic.RelevantFormula.BProvable.isClassicalTautology`,
  `RelevantLogic.RelevantFormula.bmLogic_subset_classicalLogic`,
  `RelevantLogic.RelevantFormula.bLogic_subset_classicalLogic`.
- `RelevantLogic.RelevantMatrix`, `RelevantLogic.RelevantMatrix.eval`,
  `RelevantLogic.RelevantMatrix.ValidOn`, `RelevantLogic.RelevantMatrix.IsBMMatrix`,
  `RelevantLogic.RelevantMatrix.IsBMatrix`, `RelevantLogic.RelevantMatrix.IsBMatrix.ofBMin`,
  `RelevantLogic.RelevantFormula.BMProvable.validOn_of_isBMMatrix`,
  `RelevantLogic.RelevantFormula.BProvable.validOn_of_isBMatrix`,
  `RelevantLogic.RelevantMatrix.orderMatrix`,
  `RelevantLogic.RelevantMatrix.isBMMatrix_orderMatrix_iff`,
  `RelevantLogic.RelevantMatrix.isBMatrix_orderMatrix_iff`,
  `RelevantLogic.RelevantMatrix.instIsBMatrixOrderMatrixDeMorgan`,
  `RelevantLogic.RelevantMatrix.threeElemChainMatrix`,
  `RelevantLogic.RelevantMatrix.fourElemDiamondMatrix`,
  `RelevantLogic.RelevantMatrix.fiveElemChainBMatrix`.
- `RelevantLogic.RelevantFormula.not_bmProvable_dne`,
  `RelevantLogic.RelevantFormula.bmLogic_ssubset_bLogic`,
  `RelevantLogic.RelevantFormula.not_bProvable_imp_or_imp`,
  `RelevantLogic.RelevantFormula.bLogic_ssubset_classicalLogic`,
  `RelevantLogic.RelevantFormula.not_bProvable_lem`,
  `RelevantLogic.RelevantFormula.not_bProvable_positive_paradox`,
  `RelevantLogic.RelevantFormula.not_bProvable_efq`,
  `RelevantLogic.RelevantFormula.not_bProvable_disjunctive_syllogism`,
  `RelevantLogic.RelevantFormula.not_bProvable_verum_imp`,
  `RelevantLogic.RelevantFormula.not_bProvable_negative_paradox`,
  `RelevantLogic.RelevantFormula.not_bProvable_contraposition_axiom`.
-/

@[expose] public section

universe u v

namespace RelevantLogic

namespace RelevantFormula

/-! ### Hilbert Calculi for $\mathbf{BM}$, $\mathbf{B}$, and $\mathbf{B}_{\mathrm{min}}$ -/

/-- Hilbert provability $\vdash_{\mathbf{BM}} \varphi$ in Fuhrmann's basic De Morgan relevant logic
$\mathbf{BM}$, generated by axiom schemata (A1)–(A8) and inference rules (R1)–(R4). -/
inductive BMProvable {α : Type u} : RelevantFormula α → Prop
  /-- Axiom (A1), identity: $A \to A$. -/
  | a1 (A : RelevantFormula α) : BMProvable (A.imp A)
  /-- Left axiom (A2), conjunction elimination: $(A \land B) \to A$. -/
  | a2Left (A B : RelevantFormula α) : BMProvable ((A.and B).imp A)
  /-- Right axiom (A2), conjunction elimination: $(A \land B) \to B$. -/
  | a2Right (A B : RelevantFormula α) : BMProvable ((A.and B).imp B)
  /-- Left axiom (A3), disjunction introduction: $A \to (A \lor B)$. -/
  | a3Left (A B : RelevantFormula α) : BMProvable (A.imp (A.or B))
  /-- Right axiom (A3), disjunction introduction: $B \to (A \lor B)$. -/
  | a3Right (A B : RelevantFormula α) : BMProvable (B.imp (A.or B))
  /-- Axiom (A4), distributivity: $A \land (B \lor C) \to (A \land B) \lor (A \land C)$. -/
  | a4 (A B C : RelevantFormula α) : BMProvable ((A.and (B.or C)).imp ((A.and B).or (A.and C)))
  /-- Axiom (A5), consequent conjunction: $((A \to B) \land (A \to C)) \to (A \to (B \land C))$. -/
  | a5 (A B C : RelevantFormula α) : BMProvable (((A.imp B).and (A.imp C)).imp (A.imp (B.and C)))
  /-- Axiom (A6), antecedent disjunction: $((A \to C) \land (B \to C)) \to ((A \lor B) \to C)$. -/
  | a6 (A B C : RelevantFormula α) : BMProvable (((A.imp C).and (B.imp C)).imp ((A.or B).imp C))
  /-- Axiom (A7), first De Morgan implication: $\neg(A \land B) \to (\neg A \lor \neg B)$. -/
  | a7 (A B : RelevantFormula α) : BMProvable ((A.and B).neg.imp (A.neg.or B.neg))
  /-- Axiom (A8), second De Morgan implication: $(\neg A \land \neg B) \to \neg(A \lor B)$. -/
  | a8 (A B : RelevantFormula α) : BMProvable ((A.neg.and B.neg).imp (A.or B).neg)
  /-- Rule (R1), adjunction: from $A$ and $B$, infer $A \land B$. -/
  | r1 {A B : RelevantFormula α} : BMProvable A → BMProvable B → BMProvable (A.and B)
  /-- Rule (R2), modus ponens: from $A$ and $A \to B$, infer $B$. -/
  | r2 {A B : RelevantFormula α} : BMProvable A → BMProvable (A.imp B) → BMProvable B
  /-- Rule (R3), contraposition: from $A \to B$, infer $\neg B \to \neg A$. -/
  | r3 {A B : RelevantFormula α} : BMProvable (A.imp B) → BMProvable (B.neg.imp A.neg)
  /-- Rule (R4), affixing: from $A \to B$ and $C \to D$, infer $(B \to C) \to (A \to D)$. -/
  | r4 {A B C D : RelevantFormula α} :
      BMProvable (A.imp B) → BMProvable (C.imp D) → BMProvable ((B.imp C).imp (A.imp D))

/-- Hilbert provability $\vdash_{\mathbf{B}} \varphi$ in Routley and Meyer's basement relevant
logic $\mathbf{B}$, extending $\mathbf{BM}$ with double-negation elimination (A9) and rule
antilogism (R5). -/
inductive BProvable {α : Type u} : RelevantFormula α → Prop
  /-- Axiom (A1), identity: $A \to A$. -/
  | a1 (A : RelevantFormula α) : BProvable (A.imp A)
  /-- Left axiom (A2), conjunction elimination: $(A \land B) \to A$. -/
  | a2Left (A B : RelevantFormula α) : BProvable ((A.and B).imp A)
  /-- Right axiom (A2), conjunction elimination: $(A \land B) \to B$. -/
  | a2Right (A B : RelevantFormula α) : BProvable ((A.and B).imp B)
  /-- Left axiom (A3), disjunction introduction: $A \to (A \lor B)$. -/
  | a3Left (A B : RelevantFormula α) : BProvable (A.imp (A.or B))
  /-- Right axiom (A3), disjunction introduction: $B \to (A \lor B)$. -/
  | a3Right (A B : RelevantFormula α) : BProvable (B.imp (A.or B))
  /-- Axiom (A4), distributivity: $A \land (B \lor C) \to (A \land B) \lor (A \land C)$. -/
  | a4 (A B C : RelevantFormula α) : BProvable ((A.and (B.or C)).imp ((A.and B).or (A.and C)))
  /-- Axiom (A5), consequent conjunction: $((A \to B) \land (A \to C)) \to (A \to (B \land C))$. -/
  | a5 (A B C : RelevantFormula α) : BProvable (((A.imp B).and (A.imp C)).imp (A.imp (B.and C)))
  /-- Axiom (A6), antecedent disjunction: $((A \to C) \land (B \to C)) \to ((A \lor B) \to C)$. -/
  | a6 (A B C : RelevantFormula α) : BProvable (((A.imp C).and (B.imp C)).imp ((A.or B).imp C))
  /-- Axiom (A7), first De Morgan implication: $\neg(A \land B) \to (\neg A \lor \neg B)$. -/
  | a7 (A B : RelevantFormula α) : BProvable ((A.and B).neg.imp (A.neg.or B.neg))
  /-- Axiom (A8), second De Morgan implication: $(\neg A \land \neg B) \to \neg(A \lor B)$. -/
  | a8 (A B : RelevantFormula α) : BProvable ((A.neg.and B.neg).imp (A.or B).neg)
  /-- Axiom (A9), double-negation elimination: $\neg\neg A \to A$. -/
  | a9 (A : RelevantFormula α) : BProvable (A.neg.neg.imp A)
  /-- Rule (R1), adjunction: from $A$ and $B$, infer $A \land B$. -/
  | r1 {A B : RelevantFormula α} : BProvable A → BProvable B → BProvable (A.and B)
  /-- Rule (R2), modus ponens: from $A$ and $A \to B$, infer $B$. -/
  | r2 {A B : RelevantFormula α} : BProvable A → BProvable (A.imp B) → BProvable B
  /-- Rule (R3), contraposition: from $A \to B$, infer $\neg B \to \neg A$. -/
  | r3 {A B : RelevantFormula α} : BProvable (A.imp B) → BProvable (B.neg.imp A.neg)
  /-- Rule (R4), affixing: from $A \to B$ and $C \to D$, infer $(B \to C) \to (A \to D)$. -/
  | r4 {A B C D : RelevantFormula α} :
      BProvable (A.imp B) → BProvable (C.imp D) → BProvable ((B.imp C).imp (A.imp D))
  /-- Rule (R5), rule antilogism: from $A \to \neg B$, infer $B \to \neg A$. -/
  | r5 {A B : RelevantFormula α} : BProvable (A.imp B.neg) → BProvable (B.imp A.neg)

/-- Hilbert provability $\vdash_{\mathbf{B}_{\mathrm{min}}} \varphi$ in the minimal presentation
$\mathbf{B}_{\mathrm{min}}$ of $\mathbf{B}$, retaining only axioms (A1)–(A6), (A9) and rules
(R1), (R2), (R4), (R5) while omitting (A7), (A8), and (R3). -/
inductive BMinProvable {α : Type u} : RelevantFormula α → Prop
  /-- Axiom (A1), identity: $A \to A$. -/
  | a1 (A : RelevantFormula α) : BMinProvable (A.imp A)
  /-- Left axiom (A2), conjunction elimination: $(A \land B) \to A$. -/
  | a2Left (A B : RelevantFormula α) : BMinProvable ((A.and B).imp A)
  /-- Right axiom (A2), conjunction elimination: $(A \land B) \to B$. -/
  | a2Right (A B : RelevantFormula α) : BMinProvable ((A.and B).imp B)
  /-- Left axiom (A3), disjunction introduction: $A \to (A \lor B)$. -/
  | a3Left (A B : RelevantFormula α) : BMinProvable (A.imp (A.or B))
  /-- Right axiom (A3), disjunction introduction: $B \to (A \lor B)$. -/
  | a3Right (A B : RelevantFormula α) : BMinProvable (B.imp (A.or B))
  /-- Axiom (A4), distributivity: $A \land (B \lor C) \to (A \land B) \lor (A \land C)$. -/
  | a4 (A B C : RelevantFormula α) :
      BMinProvable ((A.and (B.or C)).imp ((A.and B).or (A.and C)))
  /-- Axiom (A5), consequent conjunction: $((A \to B) \land (A \to C)) \to (A \to (B \land C))$. -/
  | a5 (A B C : RelevantFormula α) :
      BMinProvable (((A.imp B).and (A.imp C)).imp (A.imp (B.and C)))
  /-- Axiom (A6), antecedent disjunction: $((A \to C) \land (B \to C)) \to ((A \lor B) \to C)$. -/
  | a6 (A B C : RelevantFormula α) :
      BMinProvable (((A.imp C).and (B.imp C)).imp ((A.or B).imp C))
  /-- Axiom (A9), double-negation elimination: $\neg\neg A \to A$. -/
  | a9 (A : RelevantFormula α) : BMinProvable (A.neg.neg.imp A)
  /-- Rule (R1), adjunction: from $A$ and $B$, infer $A \land B$. -/
  | r1 {A B : RelevantFormula α} : BMinProvable A → BMinProvable B → BMinProvable (A.and B)
  /-- Rule (R2), modus ponens: from $A$ and $A \to B$, infer $B$. -/
  | r2 {A B : RelevantFormula α} : BMinProvable A → BMinProvable (A.imp B) → BMinProvable B
  /-- Rule (R4), affixing: from $A \to B$ and $C \to D$, infer $(B \to C) \to (A \to D)$. -/
  | r4 {A B C D : RelevantFormula α} :
      BMinProvable (A.imp B) → BMinProvable (C.imp D) → BMinProvable ((B.imp C).imp (A.imp D))
  /-- Rule (R5), rule antilogism: from $A \to \neg B$, infer $B \to \neg A$. -/
  | r5 {A B : RelevantFormula α} : BMinProvable (A.imp B.neg) → BMinProvable (B.imp A.neg)

section TheoremSets

variable {α : Type u}

/-- Theorem set $\mathbf{BM}(\alpha)$ of Fuhrmann's relevant logic $\mathbf{BM}$ over `α`. -/
def bmLogic (α : Type u) : Set (RelevantFormula α) := {φ | φ.BMProvable}

lemma bmLogic_def (α : Type u) : bmLogic α = {φ | φ.BMProvable} := rfl

@[simp, grind =] theorem mem_bmLogic_iff {φ : RelevantFormula α} :
    φ ∈ bmLogic α ↔ φ.BMProvable := Iff.rfl

/-- Theorem set $\mathbf{B}(\alpha)$ of Routley and Meyer's relevant logic $\mathbf{B}$ over `α`. -/
def bLogic (α : Type u) : Set (RelevantFormula α) := {φ | φ.BProvable}

lemma bLogic_def (α : Type u) : bLogic α = {φ | φ.BProvable} := rfl

@[simp, grind =] theorem mem_bLogic_iff {φ : RelevantFormula α} :
    φ ∈ bLogic α ↔ φ.BProvable := Iff.rfl

/-- Theorem set $\mathbf{B}_{\mathrm{min}}(\alpha)$ of $\mathbf{B}_{\mathrm{min}}$ over `α`. -/
def bMinLogic (α : Type u) : Set (RelevantFormula α) := {φ | φ.BMinProvable}

lemma bMinLogic_def (α : Type u) : bMinLogic α = {φ | φ.BMinProvable} := rfl

@[simp, grind =] theorem mem_bMinLogic_iff {φ : RelevantFormula α} :
    φ ∈ bMinLogic α ↔ φ.BMinProvable := Iff.rfl

end TheoremSets

/-! ### Derived Rules, Minimal Axiomatization of $\mathbf{B}$, and Classical Soundness -/

namespace BMProvable

variable {α : Type u} {β : Type v}

/-- Rule prefixing in $\mathbf{BM}$: from $C \to D$, infer $(B \to C) \to (B \to D)$. -/
theorem prefixing {C D : RelevantFormula α} (B : RelevantFormula α) (h : BMProvable (C.imp D)) :
    BMProvable ((B.imp C).imp (B.imp D)) := .r4 (.a1 B) h

/-- Rule suffixing in $\mathbf{BM}$: from $A \to B$, infer $(B \to C) \to (A \to C)$. -/
theorem suffixing {A B : RelevantFormula α} (C : RelevantFormula α) (h : BMProvable (A.imp B)) :
    BMProvable ((B.imp C).imp (A.imp C)) := .r4 h (.a1 C)

/-- Rule transitivity in $\mathbf{BM}$: from $A \to B$ and $B \to C$, infer $A \to C$. -/
theorem trans {A B C : RelevantFormula α} (h₁ : BMProvable (A.imp B))
    (h₂ : BMProvable (B.imp C)) : BMProvable (A.imp C) := .r2 (.a1 B) (.r4 h₁ h₂)

/-- Left conjunction elimination rule in $\mathbf{BM}$: from $A \land B$, infer $A$. -/
theorem and_elim_left {A B : RelevantFormula α} (h : BMProvable (A.and B)) : BMProvable A :=
  .r2 h (.a2Left A B)

/-- Right conjunction elimination rule in $\mathbf{BM}$: from $A \land B$, infer $B$. -/
theorem and_elim_right {A B : RelevantFormula α} (h : BMProvable (A.and B)) : BMProvable B :=
  .r2 h (.a2Right A B)

/-- Left disjunction introduction rule in $\mathbf{BM}$: from $A$, infer $A \lor B$. -/
theorem or_intro_left {A B : RelevantFormula α} (h : BMProvable A) : BMProvable (A.or B) :=
  .r2 h (.a3Left A B)

/-- Right disjunction introduction rule in $\mathbf{BM}$: from $B$, infer $A \lor B$. -/
theorem or_intro_right {A B : RelevantFormula α} (h : BMProvable B) : BMProvable (A.or B) :=
  .r2 h (.a3Right A B)

/-- Consequent conjunction rule in $\mathbf{BM}$: from $C \to A$ and $C \to B$, infer
$C \to (A \land B)$. -/
theorem and_intro_imp {A B C : RelevantFormula α} (h₁ : BMProvable (C.imp A))
    (h₂ : BMProvable (C.imp B)) : BMProvable (C.imp (A.and B)) := .r2 (.r1 h₁ h₂) (.a5 C A B)

/-- Antecedent disjunction rule in $\mathbf{BM}$: from $A \to C$ and $B \to C$, infer
$(A \lor B) \to C$. -/
theorem or_elim_imp {A B C : RelevantFormula α} (h₁ : BMProvable (A.imp C))
    (h₂ : BMProvable (B.imp C)) : BMProvable ((A.or B).imp C) := .r2 (.r1 h₁ h₂) (.a6 A B C)

/-- Monotonicity of conjunction in $\mathbf{BM}$: from $A \to C$ and $B \to D$, infer
$(A \land B) \to (C \land D)$. -/
theorem and_mono {A B C D : RelevantFormula α} (h₁ : BMProvable (A.imp C))
    (h₂ : BMProvable (B.imp D)) : BMProvable ((A.and B).imp (C.and D)) :=
  and_intro_imp ((a2Left A B).trans h₁) ((a2Right A B).trans h₂)

/-- Monotonicity of disjunction in $\mathbf{BM}$: from $A \to C$ and $B \to D$, infer
$(A \lor B) \to (C \lor D)$. -/
theorem or_mono {A B C D : RelevantFormula α} (h₁ : BMProvable (A.imp C))
    (h₂ : BMProvable (B.imp D)) : BMProvable ((A.or B).imp (C.or D)) :=
  or_elim_imp (h₁.trans (.a3Left C D)) (h₂.trans (.a3Right C D))

/-- Converse distributivity in $\mathbf{BM}$:
$(A \land B) \lor (A \land C) \to A \land (B \lor C)$. -/
theorem distrib_converse (A B C : RelevantFormula α) :
    BMProvable (((A.and B).or (A.and C)).imp (A.and (B.or C))) :=
  or_elim_imp (and_intro_imp (.a2Left A B) ((a2Right A B).trans (.a3Left B C)))
    (and_intro_imp (.a2Left A C) ((a2Right A C).trans (.a3Right B C)))

/-- Every theorem of $\mathbf{BM}$ is a theorem of $\mathbf{B}$. -/
theorem toBProvable {φ : RelevantFormula α} (h : φ.BMProvable) : φ.BProvable := by
  induction h with
  | a1 A => exact .a1 A
  | a2Left A B => exact .a2Left A B
  | a2Right A B => exact .a2Right A B
  | a3Left A B => exact .a3Left A B
  | a3Right A B => exact .a3Right A B
  | a4 A B C => exact .a4 A B C
  | a5 A B C => exact .a5 A B C
  | a6 A B C => exact .a6 A B C
  | a7 A B => exact .a7 A B
  | a8 A B => exact .a8 A B
  | r1 _ _ ih₁ ih₂ => exact .r1 ih₁ ih₂
  | r2 _ _ ih₁ ih₂ => exact .r2 ih₁ ih₂
  | r3 _ ih => exact .r3 ih
  | r4 _ _ ih₁ ih₂ => exact .r4 ih₁ ih₂

/-- Provability in $\mathbf{BM}$ is preserved under plain uniform substitutions. -/
theorem subst {φ : RelevantFormula α} (h : φ.BMProvable) (σ : α → RelevantFormula β) :
    (φ.subst σ).BMProvable := by
  induction h with
  | a1 A => exact .a1 (A.subst σ)
  | a2Left A B => exact .a2Left (A.subst σ) (B.subst σ)
  | a2Right A B => exact .a2Right (A.subst σ) (B.subst σ)
  | a3Left A B => exact .a3Left (A.subst σ) (B.subst σ)
  | a3Right A B => exact .a3Right (A.subst σ) (B.subst σ)
  | a4 A B C => exact .a4 (A.subst σ) (B.subst σ) (C.subst σ)
  | a5 A B C => exact .a5 (A.subst σ) (B.subst σ) (C.subst σ)
  | a6 A B C => exact .a6 (A.subst σ) (B.subst σ) (C.subst σ)
  | a7 A B => exact .a7 (A.subst σ) (B.subst σ)
  | a8 A B => exact .a8 (A.subst σ) (B.subst σ)
  | r1 _ _ ih₁ ih₂ => exact .r1 ih₁ ih₂
  | r2 _ _ ih₁ ih₂ => exact .r2 ih₁ ih₂
  | r3 _ ih => exact .r3 ih
  | r4 _ _ ih₁ ih₂ => exact .r4 ih₁ ih₂

/-- Provability in $\mathbf{BM}$ is preserved under variable renamings. -/
theorem map {φ : RelevantFormula α} (h : φ.BMProvable) (f : α → β) :
    (φ.map f).BMProvable := by rw [map_eq_subst]; exact h.subst fun a ↦ var (f a)

end BMProvable

namespace BMinProvable

variable {α : Type u} {β : Type v}

/-- Rule prefixing in `BMinProvable`: from $C \to D$, infer $(B \to C) \to (B \to D)$. -/
theorem prefixing {C D : RelevantFormula α} (B : RelevantFormula α) (h : BMinProvable (C.imp D)) :
    BMinProvable ((B.imp C).imp (B.imp D)) := .r4 (.a1 B) h

/-- Rule suffixing in `BMinProvable`: from $A \to B$, infer $(B \to C) \to (A \to C)$. -/
theorem suffixing {A B : RelevantFormula α} (C : RelevantFormula α) (h : BMinProvable (A.imp B)) :
    BMinProvable ((B.imp C).imp (A.imp C)) := .r4 h (.a1 C)

/-- Rule transitivity in `BMinProvable`: from $A \to B$ and $B \to C$, infer $A \to C$. -/
theorem trans {A B C : RelevantFormula α} (h₁ : BMinProvable (A.imp B))
    (h₂ : BMinProvable (B.imp C)) : BMinProvable (A.imp C) := .r2 (.a1 B) (.r4 h₁ h₂)

/-- Left conjunction elimination rule in `BMinProvable`: from $A \land B$, infer $A$. -/
theorem and_elim_left {A B : RelevantFormula α} (h : BMinProvable (A.and B)) : BMinProvable A :=
  .r2 h (.a2Left A B)

/-- Right conjunction elimination rule in `BMinProvable`: from $A \land B$, infer $B$. -/
theorem and_elim_right {A B : RelevantFormula α} (h : BMinProvable (A.and B)) : BMinProvable B :=
  .r2 h (.a2Right A B)

/-- Left disjunction introduction rule in `BMinProvable`: from $A$, infer $A \lor B$. -/
theorem or_intro_left {A B : RelevantFormula α} (h : BMinProvable A) : BMinProvable (A.or B) :=
  .r2 h (.a3Left A B)

/-- Right disjunction introduction rule in `BMinProvable`: from $B$, infer $A \lor B$. -/
theorem or_intro_right {A B : RelevantFormula α} (h : BMinProvable B) : BMinProvable (A.or B) :=
  .r2 h (.a3Right A B)

/-- Consequent conjunction rule in `BMinProvable`: from $C \to A$ and $C \to B$, infer
$C \to (A \land B)$. -/
theorem and_intro_imp {A B C : RelevantFormula α} (h₁ : BMinProvable (C.imp A))
    (h₂ : BMinProvable (C.imp B)) : BMinProvable (C.imp (A.and B)) := .r2 (.r1 h₁ h₂) (.a5 C A B)

/-- Antecedent disjunction rule in `BMinProvable`: from $A \to C$ and $B \to C$, infer
$(A \lor B) \to C$. -/
theorem or_elim_imp {A B C : RelevantFormula α} (h₁ : BMinProvable (A.imp C))
    (h₂ : BMinProvable (B.imp C)) : BMinProvable ((A.or B).imp C) := .r2 (.r1 h₁ h₂) (.a6 A B C)

/-- Monotonicity of conjunction in `BMinProvable`: from $A \to C$ and $B \to D$, infer
$(A \land B) \to (C \land D)$. -/
theorem and_mono {A B C D : RelevantFormula α} (h₁ : BMinProvable (A.imp C))
    (h₂ : BMinProvable (B.imp D)) : BMinProvable ((A.and B).imp (C.and D)) :=
  and_intro_imp ((a2Left A B).trans h₁) ((a2Right A B).trans h₂)

/-- Monotonicity of disjunction in `BMinProvable`: from $A \to C$ and $B \to D$, infer
$(A \lor B) \to (C \lor D)$. -/
theorem or_mono {A B C D : RelevantFormula α} (h₁ : BMinProvable (A.imp C))
    (h₂ : BMinProvable (B.imp D)) : BMinProvable ((A.or B).imp (C.or D)) :=
  or_elim_imp (h₁.trans (.a3Left C D)) (h₂.trans (.a3Right C D))

/-- Converse distributivity in `BMinProvable`:
$(A \land B) \lor (A \land C) \to A \land (B \lor C)$. -/
theorem distrib_converse (A B C : RelevantFormula α) :
    BMinProvable (((A.and B).or (A.and C)).imp (A.and (B.or C))) :=
  or_elim_imp (and_intro_imp (.a2Left A B) ((a2Right A B).trans (.a3Left B C)))
    (and_intro_imp (.a2Left A C) ((a2Right A C).trans (.a3Right B C)))

/-- Double-negation introduction in `BMinProvable`: $A \to \neg\neg A$. -/
theorem dni (A : RelevantFormula α) : BMinProvable (A.imp A.neg.neg) := .r5 (.a1 A.neg)

/-- Admissibility of contraposition (R3) in `BMinProvable`: from $A \to B$, infer
$\neg B \to \neg A$. -/
theorem r3 {A B : RelevantFormula α} (h : BMinProvable (A.imp B)) :
    BMinProvable (B.neg.imp A.neg) := .r5 (h.trans (dni B))

/-- Derivability of (A8) in `BMinProvable`: $(\neg A \land \neg B) \to \neg(A \lor B)$. -/
theorem a8 (A B : RelevantFormula α) : BMinProvable ((A.neg.and B.neg).imp (A.or B).neg) :=
  .r5 (or_elim_imp (.r5 (.a2Left A.neg B.neg)) (.r5 (.a2Right A.neg B.neg)))

/-- Derivability of (A7) in `BMinProvable`: $\neg(A \land B) \to (\neg A \lor \neg B)$. -/
theorem a7 (A B : RelevantFormula α) : BMinProvable ((A.and B).neg.imp (A.neg.or B.neg)) :=
  (and_intro_imp ((a3Left A.neg B.neg).r3.trans (.a9 A))
    ((a3Right A.neg B.neg).r3.trans (.a9 B))).r3.trans (.a9 (A.neg.or B.neg))

/-- Every theorem of $\mathbf{B}_{\mathrm{min}}$ is a theorem of $\mathbf{B}$. -/
theorem toBProvable {φ : RelevantFormula α} (h : φ.BMinProvable) : φ.BProvable := by
  induction h with
  | a1 A => exact .a1 A
  | a2Left A B => exact .a2Left A B
  | a2Right A B => exact .a2Right A B
  | a3Left A B => exact .a3Left A B
  | a3Right A B => exact .a3Right A B
  | a4 A B C => exact .a4 A B C
  | a5 A B C => exact .a5 A B C
  | a6 A B C => exact .a6 A B C
  | a9 A => exact .a9 A
  | r1 _ _ ih₁ ih₂ => exact .r1 ih₁ ih₂
  | r2 _ _ ih₁ ih₂ => exact .r2 ih₁ ih₂
  | r4 _ _ ih₁ ih₂ => exact .r4 ih₁ ih₂
  | r5 _ ih => exact .r5 ih

/-- Provability in $\mathbf{B}_{\mathrm{min}}$ is preserved under plain uniform substitutions. -/
theorem subst {φ : RelevantFormula α} (h : φ.BMinProvable) (σ : α → RelevantFormula β) :
    (φ.subst σ).BMinProvable := by
  induction h with
  | a1 A => exact .a1 (A.subst σ)
  | a2Left A B => exact .a2Left (A.subst σ) (B.subst σ)
  | a2Right A B => exact .a2Right (A.subst σ) (B.subst σ)
  | a3Left A B => exact .a3Left (A.subst σ) (B.subst σ)
  | a3Right A B => exact .a3Right (A.subst σ) (B.subst σ)
  | a4 A B C => exact .a4 (A.subst σ) (B.subst σ) (C.subst σ)
  | a5 A B C => exact .a5 (A.subst σ) (B.subst σ) (C.subst σ)
  | a6 A B C => exact .a6 (A.subst σ) (B.subst σ) (C.subst σ)
  | a9 A => exact .a9 (A.subst σ)
  | r1 _ _ ih₁ ih₂ => exact .r1 ih₁ ih₂
  | r2 _ _ ih₁ ih₂ => exact .r2 ih₁ ih₂
  | r4 _ _ ih₁ ih₂ => exact .r4 ih₁ ih₂
  | r5 _ ih => exact .r5 ih

/-- Classical Boolean soundness of $\mathbf{B}_{\mathrm{min}}$. -/
theorem isClassicalTautology {φ : RelevantFormula α} (h : φ.BMinProvable) :
    φ.IsClassicalTautology := by
  rw [isClassicalTautology_iff]; intro v
  induction h with
  | a1 A | a9 A => simp only [evalBool_imp, evalBool_neg]; cases A.evalBool v <;> rfl
  | a2Left A B | a2Right A B | a3Left A B | a3Right A B =>
    simp only [evalBool_imp, evalBool_and, evalBool_or]
    cases A.evalBool v <;> cases B.evalBool v <;> rfl
  | a4 A B C | a5 A B C | a6 A B C =>
    simp only [evalBool_imp, evalBool_and, evalBool_or]
    cases A.evalBool v <;> cases B.evalBool v <;> cases C.evalBool v <;> rfl
  | r1 _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | r2 _ _ ih₁ ih₂ => exact (evalBool_imp_eq_true_iff v _ _).mp ih₂ ih₁
  | r4 _ _ ih₁ ih₂ =>
    rename_i A B C D _ _
    cases hA : A.evalBool v <;> cases hB : B.evalBool v <;>
      cases hC : C.evalBool v <;> cases hD : D.evalBool v <;> simp_all
  | r5 _ ih =>
    rename_i A B _; cases hA : A.evalBool v <;> cases hB : B.evalBool v <;> simp_all

end BMinProvable

namespace BProvable

variable {α : Type u} {β : Type v}

/-- Every theorem of $\mathbf{B}$ is derivable in $\mathbf{B}_{\mathrm{min}}$. -/
theorem toBMinProvable {φ : RelevantFormula α} (h : φ.BProvable) : φ.BMinProvable := by
  induction h with
  | a1 A => exact .a1 A
  | a2Left A B => exact .a2Left A B
  | a2Right A B => exact .a2Right A B
  | a3Left A B => exact .a3Left A B
  | a3Right A B => exact .a3Right A B
  | a4 A B C => exact .a4 A B C
  | a5 A B C => exact .a5 A B C
  | a6 A B C => exact .a6 A B C
  | a7 A B => exact .a7 A B
  | a8 A B => exact .a8 A B
  | a9 A => exact .a9 A
  | r1 _ _ ih₁ ih₂ => exact .r1 ih₁ ih₂
  | r2 _ _ ih₁ ih₂ => exact .r2 ih₁ ih₂
  | r3 _ ih => exact ih.r3
  | r4 _ _ ih₁ ih₂ => exact .r4 ih₁ ih₂
  | r5 _ ih => exact .r5 ih

/-- Provability in $\mathbf{B}$ is preserved under plain uniform substitutions. -/
theorem subst {φ : RelevantFormula α} (h : φ.BProvable) (σ : α → RelevantFormula β) :
    (φ.subst σ).BProvable := (h.toBMinProvable.subst σ).toBProvable

/-- Provability in $\mathbf{B}$ is preserved under variable renamings. -/
theorem map {φ : RelevantFormula α} (h : φ.BProvable) (f : α → β) :
    (φ.map f).BProvable := by rw [map_eq_subst]; exact h.subst fun a ↦ var (f a)

/-- Classical Boolean soundness of $\mathbf{B}$. -/
theorem isClassicalTautology {φ : RelevantFormula α} (h : φ.BProvable) :
    φ.IsClassicalTautology := h.toBMinProvable.isClassicalTautology

end BProvable

/-- Classical Boolean soundness of $\mathbf{BM}$. -/
theorem BMProvable.isClassicalTautology {α : Type u} {φ : RelevantFormula α} (h : φ.BMProvable) :
    φ.IsClassicalTautology := h.toBProvable.isClassicalTautology

section MinimalAndClosure

variable {α : Type u} {β : Type v}

/-- Equivalence of provability in $\mathbf{B}_{\mathrm{min}}$ and $\mathbf{B}$. -/
theorem bMinProvable_iff_bProvable {φ : RelevantFormula α} :
    φ.BMinProvable ↔ φ.BProvable := ⟨BMinProvable.toBProvable, BProvable.toBMinProvable⟩

/-- Equality of theorem sets $\mathbf{B}_{\mathrm{min}}(\alpha) = \mathbf{B}(\alpha)$. -/
theorem bMinLogic_eq_bLogic : bMinLogic α = bLogic α := Set.ext fun _ ↦ bMinProvable_iff_bProvable

/-- Inclusion of theorem sets $\mathbf{BM}(\alpha) \subseteq \mathbf{B}(\alpha)$. -/
theorem bmLogic_subset_bLogic : bmLogic α ⊆ bLogic α := fun _ h ↦ h.toBProvable

/-- Functoriality of `bmLogic` under variable renaming: `map f '' bmLogic α ⊆ bmLogic β`. -/
theorem image_map_bmLogic_subset (f : α → β) : map f '' bmLogic α ⊆ bmLogic β := by
  rintro _ ⟨φ, hφ, rfl⟩; exact hφ.map f

/-- Functoriality of `bLogic` under variable renaming: `map f '' bLogic α ⊆ bLogic β`. -/
theorem image_map_bLogic_subset (f : α → β) : map f '' bLogic α ⊆ bLogic β := by
  rintro _ ⟨φ, hφ, rfl⟩; exact hφ.map f

/-- `bmLogic α` is closed under plain uniform substitutions. -/
theorem isPlainSubstClosed_bmLogic : IsPlainSubstClosed (bmLogic α) :=
  isPlainSubstClosed_iff.mpr fun _ hφ σ ↦ hφ.subst σ

/-- `bLogic α` is closed under plain uniform substitutions. -/
theorem isPlainSubstClosed_bLogic : IsPlainSubstClosed (bLogic α) :=
  isPlainSubstClosed_iff.mpr fun _ hφ σ ↦ hφ.subst σ

/-- `bmLogic α` is closed under modus ponens. -/
theorem isClosedModusPonens_bmLogic : IsClosedModusPonens (bmLogic α) :=
  isClosedModusPonens_iff.mpr fun _ _ h₁ h₂ ↦ .r2 h₁ h₂

/-- `bmLogic α` is closed under adjunction. -/
theorem isClosedAdjunction_bmLogic : IsClosedAdjunction (bmLogic α) :=
  isClosedAdjunction_iff.mpr fun _ _ h₁ h₂ ↦ .r1 h₁ h₂

/-- `bLogic α` is closed under modus ponens. -/
theorem isClosedModusPonens_bLogic : IsClosedModusPonens (bLogic α) :=
  isClosedModusPonens_iff.mpr fun _ _ h₁ h₂ ↦ .r2 h₁ h₂

/-- `bLogic α` is closed under adjunction. -/
theorem isClosedAdjunction_bLogic : IsClosedAdjunction (bLogic α) :=
  isClosedAdjunction_iff.mpr fun _ _ h₁ h₂ ↦ .r1 h₁ h₂

/-- Inclusion of $\mathbf{B}(\alpha)$ in classical propositional logic $\mathbf{CL}(\alpha)$. -/
theorem bLogic_subset_classicalLogic : bLogic α ⊆ classicalLogic α :=
  fun _ h ↦ mem_classicalLogic_iff.mpr h.isClassicalTautology

/-- Inclusion of $\mathbf{BM}(\alpha)$ in classical propositional logic $\mathbf{CL}(\alpha)$. -/
theorem bmLogic_subset_classicalLogic : bmLogic α ⊆ classicalLogic α :=
  bmLogic_subset_bLogic.trans bLogic_subset_classicalLogic

end MinimalAndClosure

end RelevantFormula

/-! ### Logical Matrices, Order-Determined Algebraicity, and Matrix Soundness -/

/-- Algebraic logical matrix $\mathfrak{M} = (M, \sqcap, \sqcup, {\sim}, {\Rightarrow}, D)$ for the
constant-free propositional signature $\{\land, \lor, \neg, \to\}$ over `M : Type u`. -/
@[ext]
structure RelevantMatrix (M : Type u) : Type u where
  /-- Algebraic conjunction operation $\sqcap : M \to M \to M$. -/
  and : M → M → M
  /-- Algebraic disjunction operation $\sqcup : M \to M \to M$. -/
  or : M → M → M
  /-- Algebraic negation operation ${\sim} : M \to M$. -/
  neg : M → M
  /-- Algebraic implication operation ${\Rightarrow} : M \to M \to M$. -/
  imp : M → M → M
  /-- Subset $D \subseteq M$ of designated truth values. -/
  designated : Set M

namespace RelevantMatrix

section EvalAndValidity

variable {M : Type v} {α : Type u}

/-- Recursive evaluation $\llbracket \varphi \rrbracket_v^{\mathfrak{M}}$ of a
`RelevantFormula α` in a logical matrix `ℳ : RelevantMatrix M` under `v : α → M`. -/
def eval (ℳ : RelevantMatrix M) (v : α → M) : RelevantFormula α → M
  | .var a => v a
  | .and φ ψ => ℳ.and (ℳ.eval v φ) (ℳ.eval v ψ)
  | .or φ ψ => ℳ.or (ℳ.eval v φ) (ℳ.eval v ψ)
  | .neg φ => ℳ.neg (ℳ.eval v φ)
  | .imp φ ψ => ℳ.imp (ℳ.eval v φ) (ℳ.eval v ψ)

lemma eval_def (ℳ : RelevantMatrix M) (v : α → M) (φ : RelevantFormula α) :
    ℳ.eval v φ = match φ with
      | .var a => v a | .and ψ₁ ψ₂ => ℳ.and (ℳ.eval v ψ₁) (ℳ.eval v ψ₂)
      | .or ψ₁ ψ₂ => ℳ.or (ℳ.eval v ψ₁) (ℳ.eval v ψ₂) | .neg ψ => ℳ.neg (ℳ.eval v ψ)
      | .imp ψ₁ ψ₂ => ℳ.imp (ℳ.eval v ψ₁) (ℳ.eval v ψ₂) := by cases φ <;> rfl

@[simp, grind =] theorem eval_var (ℳ : RelevantMatrix M) (v : α → M) (a : α) :
    ℳ.eval v (.var a) = v a := rfl

@[simp, grind =] theorem eval_and (ℳ : RelevantMatrix M) (v : α → M) (φ ψ : RelevantFormula α) :
    ℳ.eval v (.and φ ψ) = ℳ.and (ℳ.eval v φ) (ℳ.eval v ψ) := rfl

@[simp, grind =] theorem eval_or (ℳ : RelevantMatrix M) (v : α → M) (φ ψ : RelevantFormula α) :
    ℳ.eval v (.or φ ψ) = ℳ.or (ℳ.eval v φ) (ℳ.eval v ψ) := rfl

@[simp, grind =] theorem eval_neg (ℳ : RelevantMatrix M) (v : α → M) (φ : RelevantFormula α) :
    ℳ.eval v (.neg φ) = ℳ.neg (ℳ.eval v φ) := rfl

@[simp, grind =] theorem eval_imp (ℳ : RelevantMatrix M) (v : α → M) (φ ψ : RelevantFormula α) :
    ℳ.eval v (.imp φ ψ) = ℳ.imp (ℳ.eval v φ) (ℳ.eval v ψ) := rfl

/-- Matrix evaluation depends only on the values assigned to variables in `φ.varSet`. -/
theorem eval_congr (ℳ : RelevantMatrix M) {v₁ v₂ : α → M} {φ : RelevantFormula α}
    (h : ∀ a ∈ φ.varSet, v₁ a = v₂ a) : ℳ.eval v₁ φ = ℳ.eval v₂ φ := by
  induction φ with
  | var a => exact h a (Set.mem_singleton a)
  | and _ _ ih₁ ih₂ =>
    exact congrArg₂ ℳ.and (ih₁ fun a ha ↦ h a (Or.inl ha)) (ih₂ fun a ha ↦ h a (Or.inr ha))
  | or _ _ ih₁ ih₂ =>
    exact congrArg₂ ℳ.or (ih₁ fun a ha ↦ h a (Or.inl ha)) (ih₂ fun a ha ↦ h a (Or.inr ha))
  | neg _ ih => exact congrArg ℳ.neg (ih h)
  | imp _ _ ih₁ ih₂ =>
    exact congrArg₂ ℳ.imp (ih₁ fun a ha ↦ h a (Or.inl ha)) (ih₂ fun a ha ↦ h a (Or.inr ha))

@[simp, grind =] theorem eval_map {β : Type*} (ℳ : RelevantMatrix M) (v : β → M) (f : α → β)
    (φ : RelevantFormula α) : ℳ.eval v (φ.map f) = ℳ.eval (v ∘ f) φ := by
  induction φ <;> simp [*]

/-- Matrix evaluation of a substituted formula evaluates `φ` under `fun a ↦ ℳ.eval v (σ a)`. -/
@[simp, grind =] theorem eval_subst {β : Type*} (ℳ : RelevantMatrix M) (v : β → M)
    (σ : α → RelevantFormula β) (φ : RelevantFormula α) :
    ℳ.eval v (φ.subst σ) = ℳ.eval (fun a ↦ ℳ.eval v (σ a)) φ := by
  induction φ <;> simp [*]

/-- Matrix validity $\mathfrak{M} \models \varphi$: every valuation `v : α → M` evaluates `φ`
into `ℳ.designated`. -/
def ValidOn (ℳ : RelevantMatrix M) (φ : RelevantFormula α) : Prop :=
  ∀ v : α → M, ℳ.eval v φ ∈ ℳ.designated

lemma validOn_def (ℳ : RelevantMatrix M) (φ : RelevantFormula α) :
    ℳ.ValidOn φ = ∀ v : α → M, ℳ.eval v φ ∈ ℳ.designated := rfl

@[simp, grind =] theorem validOn_iff {ℳ : RelevantMatrix M} {φ : RelevantFormula α} :
    ℳ.ValidOn φ ↔ ∀ v : α → M, ℳ.eval v φ ∈ ℳ.designated := Iff.rfl

/-- Matrix validity is preserved under plain uniform substitutions. -/
theorem ValidOn.subst {β : Type*} {ℳ : RelevantMatrix M} {φ : RelevantFormula α}
    (h : ℳ.ValidOn φ) (σ : α → RelevantFormula β) : ℳ.ValidOn (φ.subst σ) :=
  fun v ↦ by rw [eval_subst]; exact h fun a ↦ ℳ.eval v (σ a)

end EvalAndValidity

section MatrixClasses

variable {M : Type u}

/-- Predicate class characterizing when a `RelevantMatrix M` is a $\mathbf{BM}$-matrix: its
operations send every algebraic instance of (A1)–(A8) into `ℳ.designated` and preserve
`ℳ.designated` under the algebraic counterparts of rules (R1)–(R4). -/
class IsBMMatrix (ℳ : RelevantMatrix M) : Prop where
  /-- Matrix condition (A1): $(x \Rightarrow x) \in D$. -/
  a1 : ∀ x : M, ℳ.imp x x ∈ ℳ.designated
  /-- Left matrix condition (A2): $((x \sqcap y) \Rightarrow x) \in D$. -/
  a2Left : ∀ x y : M, ℳ.imp (ℳ.and x y) x ∈ ℳ.designated
  /-- Right matrix condition (A2): $((x \sqcap y) \Rightarrow y) \in D$. -/
  a2Right : ∀ x y : M, ℳ.imp (ℳ.and x y) y ∈ ℳ.designated
  /-- Left matrix condition (A3): $(x \Rightarrow (x \sqcup y)) \in D$. -/
  a3Left : ∀ x y : M, ℳ.imp x (ℳ.or x y) ∈ ℳ.designated
  /-- Right matrix condition (A3): $(y \Rightarrow (x \sqcup y)) \in D$. -/
  a3Right : ∀ x y : M, ℳ.imp y (ℳ.or x y) ∈ ℳ.designated
  /-- Matrix condition (A4): distributivity of $\sqcap$ over $\sqcup$ into $D$. -/
  a4 : ∀ x y z : M, ℳ.imp (ℳ.and x (ℳ.or y z)) (ℳ.or (ℳ.and x y) (ℳ.and x z)) ∈ ℳ.designated
  /-- Matrix condition (A5): consequent conjunction in $D$. -/
  a5 : ∀ x y z : M, ℳ.imp (ℳ.and (ℳ.imp x y) (ℳ.imp x z)) (ℳ.imp x (ℳ.and y z)) ∈ ℳ.designated
  /-- Matrix condition (A6): antecedent disjunction in $D$. -/
  a6 : ∀ x y z : M, ℳ.imp (ℳ.and (ℳ.imp x z) (ℳ.imp y z)) (ℳ.imp (ℳ.or x y) z) ∈ ℳ.designated
  /-- Matrix condition (A7): $({\sim}(x \sqcap y) \Rightarrow ({\sim}x \sqcup {\sim}y)) \in D$. -/
  a7 : ∀ x y : M, ℳ.imp (ℳ.neg (ℳ.and x y)) (ℳ.or (ℳ.neg x) (ℳ.neg y)) ∈ ℳ.designated
  /-- Matrix condition (A8): $(({\sim}x \sqcap {\sim}y) \Rightarrow {\sim}(x \sqcup y)) \in D$. -/
  a8 : ∀ x y : M, ℳ.imp (ℳ.and (ℳ.neg x) (ℳ.neg y)) (ℳ.neg (ℳ.or x y)) ∈ ℳ.designated
  /-- Matrix rule condition (R1): $x \in D \to y \in D \to x \sqcap y \in D$. -/
  r1 : ∀ ⦃x y : M⦄, x ∈ ℳ.designated → y ∈ ℳ.designated → ℳ.and x y ∈ ℳ.designated
  /-- Matrix rule condition (R2): $x \in D \to (x \Rightarrow y) \in D \to y \in D$. -/
  r2 : ∀ ⦃x y : M⦄, x ∈ ℳ.designated → ℳ.imp x y ∈ ℳ.designated → y ∈ ℳ.designated
  /-- Matrix rule condition (R3): contraposition preservation of $D$. -/
  r3 : ∀ ⦃x y : M⦄, ℳ.imp x y ∈ ℳ.designated → ℳ.imp (ℳ.neg y) (ℳ.neg x) ∈ ℳ.designated
  /-- Matrix rule condition (R4): affixing preservation of $D$. -/
  r4 : ∀ ⦃x y z w : M⦄, ℳ.imp x y ∈ ℳ.designated → ℳ.imp z w ∈ ℳ.designated →
    ℳ.imp (ℳ.imp y z) (ℳ.imp x w) ∈ ℳ.designated

/-- Predicate class characterizing when a `RelevantMatrix M` is a $\mathbf{B}$-matrix: a
$\mathbf{BM}$-matrix additionally validating double-negation elimination (A9) and rule antilogism
(R5). -/
class IsBMatrix (ℳ : RelevantMatrix M) : Prop extends ℳ.IsBMMatrix where
  /-- Matrix condition (A9): $({\sim}{\sim}x \Rightarrow x) \in D$. -/
  a9 : ∀ x : M, ℳ.imp (ℳ.neg (ℳ.neg x)) x ∈ ℳ.designated
  /-- Matrix rule condition (R5): antilogism preservation of $D$. -/
  r5 : ∀ ⦃x y : M⦄, ℳ.imp x (ℳ.neg y) ∈ ℳ.designated → ℳ.imp y (ℳ.neg x) ∈ ℳ.designated

/-- Minimal constructor for `RelevantMatrix.IsBMatrix`: any matrix satisfying the positive
conditions (A1)–(A6), (R1), (R2), (R4) together with (A9) and (R5) automatically satisfies (A7),
(A8), and (R3), hence is a $\mathbf{B}$-matrix. -/
theorem IsBMatrix.ofBMin {ℳ : RelevantMatrix M}
    (ha1 : ∀ x, ℳ.imp x x ∈ ℳ.designated)
    (ha2L : ∀ x y, ℳ.imp (ℳ.and x y) x ∈ ℳ.designated)
    (ha2R : ∀ x y, ℳ.imp (ℳ.and x y) y ∈ ℳ.designated)
    (ha3L : ∀ x y, ℳ.imp x (ℳ.or x y) ∈ ℳ.designated)
    (ha3R : ∀ x y, ℳ.imp y (ℳ.or x y) ∈ ℳ.designated)
    (ha4 : ∀ x y z, ℳ.imp (ℳ.and x (ℳ.or y z)) (ℳ.or (ℳ.and x y) (ℳ.and x z)) ∈ ℳ.designated)
    (ha5 : ∀ x y z, ℳ.imp (ℳ.and (ℳ.imp x y) (ℳ.imp x z)) (ℳ.imp x (ℳ.and y z)) ∈ ℳ.designated)
    (ha6 : ∀ x y z, ℳ.imp (ℳ.and (ℳ.imp x z) (ℳ.imp y z)) (ℳ.imp (ℳ.or x y) z) ∈ ℳ.designated)
    (ha9 : ∀ x, ℳ.imp (ℳ.neg (ℳ.neg x)) x ∈ ℳ.designated)
    (hr1 : ∀ ⦃x y⦄, x ∈ ℳ.designated → y ∈ ℳ.designated → ℳ.and x y ∈ ℳ.designated)
    (hr2 : ∀ ⦃x y⦄, x ∈ ℳ.designated → ℳ.imp x y ∈ ℳ.designated → y ∈ ℳ.designated)
    (hr4 : ∀ ⦃x y z w⦄, ℳ.imp x y ∈ ℳ.designated → ℳ.imp z w ∈ ℳ.designated →
      ℳ.imp (ℳ.imp y z) (ℳ.imp x w) ∈ ℳ.designated)
    (hr5 : ∀ ⦃x y⦄, ℳ.imp x (ℳ.neg y) ∈ ℳ.designated → ℳ.imp y (ℳ.neg x) ∈ ℳ.designated) :
    ℳ.IsBMatrix := by
  have hval : ∀ {φ : RelevantFormula Bool}, φ.BMinProvable → ℳ.ValidOn φ := by
    intro φ hφ v
    induction hφ with
    | a1 _ => exact ha1 _
    | a2Left _ _ => exact ha2L _ _
    | a2Right _ _ => exact ha2R _ _
    | a3Left _ _ => exact ha3L _ _
    | a3Right _ _ => exact ha3R _ _
    | a4 _ _ _ => exact ha4 _ _ _
    | a5 _ _ _ => exact ha5 _ _ _
    | a6 _ _ _ => exact ha6 _ _ _
    | a9 _ => exact ha9 _
    | r1 _ _ ih₁ ih₂ => exact hr1 ih₁ ih₂
    | r2 _ _ ih₁ ih₂ => exact hr2 ih₁ ih₂
    | r4 _ _ ih₁ ih₂ => exact hr4 ih₁ ih₂
    | r5 _ ih => exact hr5 ih
  exact
    { a1 := ha1, a2Left := ha2L, a2Right := ha2R, a3Left := ha3L, a3Right := ha3R,
      a4 := ha4, a5 := ha5, a6 := ha6, a9 := ha9, r1 := hr1, r2 := hr2, r4 := hr4, r5 := hr5,
      a7 := fun x y ↦ hval (RelevantFormula.BMinProvable.a7 (.var false) (.var true))
        (fun b ↦ cond b y x),
      a8 := fun x y ↦ hval (RelevantFormula.BMinProvable.a8 (.var false) (.var true))
        (fun b ↦ cond b y x),
      r3 := fun {_ y} hxy ↦ hr5 (hr2 (ha1 y) (hr4 hxy (hr5 (ha1 (ℳ.neg y))))) }

end MatrixClasses

end RelevantMatrix

namespace RelevantFormula

/-- Matrix soundness of $\mathbf{BM}$: every theorem of $\mathbf{BM}$ is valid in every
$\mathbf{BM}$-matrix. -/
theorem BMProvable.validOn_of_isBMMatrix {α : Type u} {M : Type v} {ℳ : RelevantMatrix M}
    (hℳ : ℳ.IsBMMatrix) {φ : RelevantFormula α} (hφ : φ.BMProvable) : ℳ.ValidOn φ := by
  intro v
  induction hφ with
  | a1 _ => exact hℳ.a1 _
  | a2Left _ _ => exact hℳ.a2Left _ _
  | a2Right _ _ => exact hℳ.a2Right _ _
  | a3Left _ _ => exact hℳ.a3Left _ _
  | a3Right _ _ => exact hℳ.a3Right _ _
  | a4 _ _ _ => exact hℳ.a4 _ _ _
  | a5 _ _ _ => exact hℳ.a5 _ _ _
  | a6 _ _ _ => exact hℳ.a6 _ _ _
  | a7 _ _ => exact hℳ.a7 _ _
  | a8 _ _ => exact hℳ.a8 _ _
  | r1 _ _ ih₁ ih₂ => exact hℳ.r1 ih₁ ih₂
  | r2 _ _ ih₁ ih₂ => exact hℳ.r2 ih₁ ih₂
  | r3 _ ih => exact hℳ.r3 ih
  | r4 _ _ ih₁ ih₂ => exact hℳ.r4 ih₁ ih₂

/-- Matrix soundness of $\mathbf{B}$: every theorem of $\mathbf{B}$ is valid in every
$\mathbf{B}$-matrix. -/
theorem BProvable.validOn_of_isBMatrix {α : Type u} {M : Type v} {ℳ : RelevantMatrix M}
    (hℳ : ℳ.IsBMatrix) {φ : RelevantFormula α} (hφ : φ.BProvable) : ℳ.ValidOn φ := by
  intro v
  induction hφ with
  | a1 _ => exact hℳ.a1 _
  | a2Left _ _ => exact hℳ.a2Left _ _
  | a2Right _ _ => exact hℳ.a2Right _ _
  | a3Left _ _ => exact hℳ.a3Left _ _
  | a3Right _ _ => exact hℳ.a3Right _ _
  | a4 _ _ _ => exact hℳ.a4 _ _ _
  | a5 _ _ _ => exact hℳ.a5 _ _ _
  | a6 _ _ _ => exact hℳ.a6 _ _ _
  | a7 _ _ => exact hℳ.a7 _ _
  | a8 _ _ => exact hℳ.a8 _ _
  | a9 _ => exact hℳ.a9 _
  | r1 _ _ ih₁ ih₂ => exact hℳ.r1 ih₁ ih₂
  | r2 _ _ ih₁ ih₂ => exact hℳ.r2 ih₁ ih₂
  | r3 _ ih => exact hℳ.r3 ih
  | r4 _ _ ih₁ ih₂ => exact hℳ.r4 ih₁ ih₂
  | r5 _ ih => exact hℳ.r5 ih

end RelevantFormula

/-! ### Order-Determined Matrices over Bounded Distributive Lattices -/

namespace RelevantMatrix

section OrderMatrix

variable {L : Type u} [DistribLattice L] [BoundedOrder L]

variable (L) in
/-- Order-determined logical matrix $\mathfrak{M}(L, {\sim}) =
(L, \sqcap, \sqcup, {\sim}, {\Rightarrow}, \{\top\})$ over a bounded distributive lattice `L`
equipped with `negOp : L → L`, sending $x \Rightarrow y$ to $\top$ if $x \le y$ and $\bot$
otherwise. -/
noncomputable def orderMatrix (negOp : L → L) : RelevantMatrix L := by
  classical
  exact { and := (· ⊓ ·), or := (· ⊔ ·), neg := negOp,
          imp := fun x y ↦ if x ≤ y then ⊤ else ⊥, designated := {⊤} }

lemma orderMatrix_def (negOp : L → L) :
    orderMatrix L negOp =
      let _ := Classical.propDecidable
      { and := (· ⊓ ·), or := (· ⊔ ·), neg := negOp,
        imp := fun x y ↦ if x ≤ y then ⊤ else ⊥, designated := {⊤} } := rfl

@[simp, grind =] theorem orderMatrix_and (negOp : L → L) (x y : L) :
    (orderMatrix L negOp).and x y = x ⊓ y := rfl

@[simp, grind =] theorem orderMatrix_or (negOp : L → L) (x y : L) :
    (orderMatrix L negOp).or x y = x ⊔ y := rfl

@[simp, grind =] theorem orderMatrix_neg (negOp : L → L) (x : L) :
    (orderMatrix L negOp).neg x = negOp x := rfl

@[simp, grind =] theorem orderMatrix_designated (negOp : L → L) :
    (orderMatrix L negOp).designated = {⊤} := rfl

theorem orderMatrix_imp_of_le (negOp : L → L) {x y : L} (h : x ≤ y) :
    (orderMatrix L negOp).imp x y = ⊤ := by classical simp [orderMatrix_def, h]

theorem orderMatrix_imp_of_not_le (negOp : L → L) {x y : L} (h : ¬ x ≤ y) :
    (orderMatrix L negOp).imp x y = ⊥ := by classical simp [orderMatrix_def, h]

/-- Over a nontrivial bounded distributive lattice `L`, `(orderMatrix L negOp).imp x y = ⊤` holds
if and only if `x ≤ y`. -/
@[simp, grind =] theorem orderMatrix_imp_eq_top_iff [Nontrivial L] (negOp : L → L) {x y : L} :
    (orderMatrix L negOp).imp x y = ⊤ ↔ x ≤ y := by classical simp [orderMatrix_def]

/-- Over a nontrivial bounded distributive lattice `L`, `(orderMatrix L negOp).imp x y` belongs to
the designated filter `{⊤}` if and only if `x ≤ y`. -/
theorem orderMatrix_imp_mem_designated_iff [Nontrivial L] (negOp : L → L) {x y : L} :
    (orderMatrix L negOp).imp x y ∈ (orderMatrix L negOp).designated ↔ x ≤ y := by simp

private lemma orderMatrix_a5 [Nontrivial L] (negOp : L → L) (x y z : L) :
    (orderMatrix L negOp).imp
      ((orderMatrix L negOp).and ((orderMatrix L negOp).imp x y) ((orderMatrix L negOp).imp x z))
      ((orderMatrix L negOp).imp x ((orderMatrix L negOp).and y z)) ∈
      (orderMatrix L negOp).designated := by
  rw [orderMatrix_imp_mem_designated_iff, orderMatrix_and, orderMatrix_and]
  by_cases hxy : x ≤ y
  · by_cases hxz : x ≤ z
    · rw [orderMatrix_imp_of_le negOp hxy, orderMatrix_imp_of_le negOp hxz,
        orderMatrix_imp_of_le negOp (le_inf hxy hxz), top_inf_eq]
    · rw [orderMatrix_imp_of_not_le negOp hxz, inf_bot_eq]; exact bot_le
  · rw [orderMatrix_imp_of_not_le negOp hxy, bot_inf_eq]; exact bot_le

private lemma orderMatrix_a6 [Nontrivial L] (negOp : L → L) (x y z : L) :
    (orderMatrix L negOp).imp
      ((orderMatrix L negOp).and ((orderMatrix L negOp).imp x z) ((orderMatrix L negOp).imp y z))
      ((orderMatrix L negOp).imp ((orderMatrix L negOp).or x y) z) ∈
      (orderMatrix L negOp).designated := by
  rw [orderMatrix_imp_mem_designated_iff, orderMatrix_and, orderMatrix_or]
  by_cases hxz : x ≤ z
  · by_cases hyz : y ≤ z
    · rw [orderMatrix_imp_of_le negOp hxz, orderMatrix_imp_of_le negOp hyz,
        orderMatrix_imp_of_le negOp (sup_le hxz hyz), top_inf_eq]
    · rw [orderMatrix_imp_of_not_le negOp hyz, inf_bot_eq]; exact bot_le
  · rw [orderMatrix_imp_of_not_le negOp hxz, bot_inf_eq]; exact bot_le

private lemma orderMatrix_r4 [Nontrivial L] (negOp : L → L) {x y z w : L}
    (hxy : (orderMatrix L negOp).imp x y ∈ (orderMatrix L negOp).designated)
    (hzw : (orderMatrix L negOp).imp z w ∈ (orderMatrix L negOp).designated) :
    (orderMatrix L negOp).imp ((orderMatrix L negOp).imp y z)
      ((orderMatrix L negOp).imp x w) ∈ (orderMatrix L negOp).designated := by
  rw [orderMatrix_imp_mem_designated_iff] at hxy hzw ⊢
  by_cases hyz : y ≤ z
  · rw [orderMatrix_imp_of_le negOp hyz, orderMatrix_imp_of_le negOp (hxy.trans (hyz.trans hzw))]
  · rw [orderMatrix_imp_of_not_le negOp hyz]; exact bot_le

/-- Over a nontrivial bounded distributive lattice `L`, `orderMatrix L negOp` is a
$\mathbf{BM}$-matrix if and only if `negOp` reverses binary meets and binary joins:
`negOp (x ⊓ y) = negOp x ⊔ negOp y` and `negOp (x ⊔ y) = negOp x ⊓ negOp y` for all `x, y : L`. -/
theorem isBMMatrix_orderMatrix_iff [Nontrivial L] {negOp : L → L} :
    (orderMatrix L negOp).IsBMMatrix ↔
      (∀ x y : L, negOp (x ⊓ y) = negOp x ⊔ negOp y) ∧
        (∀ x y : L, negOp (x ⊔ y) = negOp x ⊓ negOp y) := by
  constructor
  · intro h
    have hanti : Antitone negOp := fun x y hxy ↦ by
      simpa using h.r3 ((orderMatrix_imp_mem_designated_iff negOp).mpr hxy)
    refine ⟨fun x y ↦ le_antisymm ?_ (sup_le (hanti inf_le_left) (hanti inf_le_right)),
      fun x y ↦ le_antisymm (le_inf (hanti le_sup_left) (hanti le_sup_right)) ?_⟩
    · simpa using h.a7 x y
    · simpa using h.a8 x y
  · rintro ⟨hinf, hsup⟩
    have hanti : Antitone negOp := fun x y hxy ↦ by
      have h₁ : negOp x = negOp x ⊔ negOp y := by rw [← hinf, inf_eq_left.mpr hxy]
      exact sup_eq_left.mp h₁.symm
    exact
      { a1 := fun _ ↦ by simp, a2Left := fun _ _ ↦ by simp, a2Right := fun _ _ ↦ by simp,
        a3Left := fun _ _ ↦ by simp, a3Right := fun _ _ ↦ by simp,
        a4 := fun _ _ _ ↦ by simp [inf_sup_left], a5 := orderMatrix_a5 negOp,
        a6 := orderMatrix_a6 negOp, a7 := fun _ _ ↦ by simp [hinf],
        a8 := fun _ _ ↦ by simp [hsup], r1 := by intro _ _ hx hy; simp_all,
        r2 := by
          intro x y hx hxy
          rw [orderMatrix_designated, Set.mem_singleton_iff] at hx ⊢
          rw [orderMatrix_imp_mem_designated_iff, hx] at hxy; exact top_le_iff.mp hxy,
        r3 := by intro _ _ hxy; rw [orderMatrix_imp_mem_designated_iff] at hxy ⊢; exact hanti hxy,
        r4 := fun {_ _ _ _} hxy hzw ↦ orderMatrix_r4 negOp hxy hzw }

/-- Over a nontrivial bounded distributive lattice `L`, `orderMatrix L negOp` is a
$\mathbf{B}$-matrix if and only if `negOp` is an order-reversing involution (making
$(L, \sqcap, \sqcup, \mathrm{negOp}, \bot, \top)$ a bounded De Morgan algebra). -/
theorem isBMatrix_orderMatrix_iff [Nontrivial L] {negOp : L → L} :
    (orderMatrix L negOp).IsBMatrix ↔ Function.Involutive negOp ∧ Antitone negOp := by
  constructor
  · intro h
    have hanti : Antitone negOp := fun x y hxy ↦ by
      simpa using h.r3 ((orderMatrix_imp_mem_designated_iff negOp).mpr hxy)
    refine ⟨fun x ↦ le_antisymm (by simpa using h.a9 x) ?_, hanti⟩
    have hid : (orderMatrix L negOp).imp (negOp x) (negOp x) ∈
        (orderMatrix L negOp).designated := by simp
    simpa using h.r5 hid
  · rintro ⟨hinv, hanti⟩
    let instDM : InvolutionLattice.DeMorganAlgebra L :=
      { inv := negOp, inv_antitone := hanti, inv_inv := hinv }
    have hBM : (orderMatrix L negOp).IsBMMatrix :=
      isBMMatrix_orderMatrix_iff.mpr
        ⟨@InvolutionLattice.inv_inf L instDM.toInvolutionLattice,
          @InvolutionLattice.inv_sup L instDM.toInvolutionLattice⟩
    refine { toIsBMMatrix := hBM, a9 := fun x ↦ by simp [hinv x], r5 := fun {x y} hxy ↦ ?_ }
    rw [orderMatrix_imp_mem_designated_iff] at hxy ⊢
    simpa [hinv y] using hanti hxy

end OrderMatrix

/-- Canonical $\mathbf{B}$-matrix instance on `orderMatrix L InvolutionLattice.inv` for any
nontrivial `InvolutionLattice.DeMorganAlgebra L`. -/
instance instIsBMatrixOrderMatrixDeMorgan (L : Type u) [InvolutionLattice.DeMorganAlgebra L]
    [Nontrivial L] : (orderMatrix L InvolutionLattice.inv).IsBMatrix :=
  isBMatrix_orderMatrix_iff.mpr ⟨InvolutionLattice.inv_inv, InvolutionLattice.antitone_inv⟩

/-! ### Explicit Finite Separating Matrices -/

/-- Explicit $3$-element chain $\mathbf{BM}$-matrix $\mathfrak{M}_3$ on `Fin 3` ($0 < 1 < 2$)
with designated set $\{2\}$, order-determined implication, and non-involutive antitone negation
${\sim}_3(0) = 2$, ${\sim}_3(1) = 0$, ${\sim}_3(2) = 0$. -/
def threeElemChainMatrix : RelevantMatrix (Fin 3) where
  and := min
  or := max
  neg x := if x = 0 then 2 else 0
  imp x y := if x ≤ y then 2 else 0
  designated := {2}

lemma threeElemChainMatrix_def :
    threeElemChainMatrix =
      { and := min, or := max, neg := fun x ↦ if x = 0 then 2 else 0,
        imp := fun x y ↦ if x ≤ y then 2 else 0, designated := {2} } := rfl

@[simp, grind =] theorem threeElemChainMatrix_and (x y : Fin 3) :
    threeElemChainMatrix.and x y = min x y := rfl

@[simp, grind =] theorem threeElemChainMatrix_or (x y : Fin 3) :
    threeElemChainMatrix.or x y = max x y := rfl

@[simp, grind =] theorem threeElemChainMatrix_neg (x : Fin 3) :
    threeElemChainMatrix.neg x = if x = 0 then 2 else 0 := rfl

@[simp, grind =] theorem threeElemChainMatrix_imp (x y : Fin 3) :
    threeElemChainMatrix.imp x y = if x ≤ y then 2 else 0 := rfl

@[simp, grind =] theorem mem_threeElemChainMatrix_designated_iff {x : Fin 3} :
    x ∈ threeElemChainMatrix.designated ↔ x = 2 := Iff.rfl

/-- `threeElemChainMatrix` coincides with `orderMatrix (Fin 3) (fun x ↦ if x = 0 then 2 else 0)`. -/
theorem threeElemChainMatrix_eq_orderMatrix :
    threeElemChainMatrix = orderMatrix (Fin 3) (fun x ↦ if x = 0 then 2 else 0) := by
  refine RelevantMatrix.ext rfl rfl rfl (funext fun x ↦ funext fun y ↦ ?_) rfl
  by_cases h : x ≤ y <;> simp [h, orderMatrix_imp_of_le, orderMatrix_imp_of_not_le] <;> rfl

/-- `threeElemChainMatrix` is a $\mathbf{BM}$-matrix. -/
instance instIsBMMatrixThreeElemChainMatrix : threeElemChainMatrix.IsBMMatrix := by
  rw [threeElemChainMatrix_eq_orderMatrix, isBMMatrix_orderMatrix_iff]; decide

/-- `threeElemChainMatrix` is not a $\mathbf{B}$-matrix, because ${\sim}_3({\sim}_3(1)) = 2 \neq 1$
violates condition (A9). -/
theorem not_isBMatrix_threeElemChainMatrix : ¬ threeElemChainMatrix.IsBMatrix := by
  intro h; have h1 := h.a9 1; simp at h1

/-- `threeElemChainMatrix` refutes double-negation elimination $\neg\neg p \to p$ for every
variable `p : α` under the constant valuation assigning `1 : Fin 3`. -/
theorem not_validOn_threeElemChainMatrix_dne {α : Type u} (p : α) :
    ¬ threeElemChainMatrix.ValidOn ((RelevantFormula.var p).neg.neg.imp (.var p)) := by
  intro h; have hv := h fun _ ↦ (1 : Fin 3); simp at hv

/-- Explicit $4$-element De Morgan diamond $\mathbf{B}$-matrix $\mathfrak{M}_4$ on `Bool × Bool`
with coordinatewise lattice operations, designated set $\{(\mathrm{true}, \mathrm{true})\}$,
involution ${\sim}_4(a_1, a_2) = (\neg a_2, \neg a_1)$, and order-determined implication. -/
def fourElemDiamondMatrix : RelevantMatrix (Bool × Bool) where
  and x y := (x.1 && y.1, x.2 && y.2)
  or x y := (x.1 || y.1, x.2 || y.2)
  neg x := (!x.2, !x.1)
  imp x y := if x ≤ y then (true, true) else (false, false)
  designated := {(true, true)}

lemma fourElemDiamondMatrix_def :
    fourElemDiamondMatrix =
      { and := fun x y ↦ (x.1 && y.1, x.2 && y.2), or := fun x y ↦ (x.1 || y.1, x.2 || y.2),
        neg := fun x ↦ (!x.2, !x.1),
        imp := fun x y ↦ if x ≤ y then (true, true) else (false, false),
        designated := {(true, true)} } := rfl

@[simp, grind =] theorem fourElemDiamondMatrix_and (x y : Bool × Bool) :
    fourElemDiamondMatrix.and x y = (x.1 && y.1, x.2 && y.2) := rfl

@[simp, grind =] theorem fourElemDiamondMatrix_or (x y : Bool × Bool) :
    fourElemDiamondMatrix.or x y = (x.1 || y.1, x.2 || y.2) := rfl

@[simp, grind =] theorem fourElemDiamondMatrix_neg (x : Bool × Bool) :
    fourElemDiamondMatrix.neg x = (!x.2, !x.1) := rfl

@[simp, grind =] theorem fourElemDiamondMatrix_imp (x y : Bool × Bool) :
    fourElemDiamondMatrix.imp x y = if x ≤ y then (true, true) else (false, false) := rfl

@[simp, grind =] theorem mem_fourElemDiamondMatrix_designated_iff {x : Bool × Bool} :
    x ∈ fourElemDiamondMatrix.designated ↔ x = (true, true) := Iff.rfl

/-- `fourElemDiamondMatrix` coincides with `orderMatrix (Bool × Bool) (fun x ↦ (!x.2, !x.1))`. -/
theorem fourElemDiamondMatrix_eq_orderMatrix :
    fourElemDiamondMatrix = orderMatrix (Bool × Bool) (fun x ↦ (!x.2, !x.1)) := by
  refine RelevantMatrix.ext ?_ ?_ rfl ?_ rfl
  · funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl
  · funext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl
  · funext x y
    by_cases h : x ≤ y <;> simp [h, orderMatrix_imp_of_le, orderMatrix_imp_of_not_le] <;> rfl

/-- `fourElemDiamondMatrix` is a $\mathbf{B}$-matrix. -/
instance instIsBMatrixFourElemDiamondMatrix : fourElemDiamondMatrix.IsBMatrix := by
  rw [fourElemDiamondMatrix_eq_orderMatrix, isBMatrix_orderMatrix_iff]
  refine ⟨fun ⟨a₁, a₂⟩ ↦ by cases a₁ <;> cases a₂ <;> rfl, fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ ?_⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide

/-- Whenever `p ≠ q` and `q ≠ r`, `fourElemDiamondMatrix` refutes $(p \to q) \lor (q \to r)$. -/
theorem not_validOn_fourElemDiamondMatrix_imp_or_imp {α : Type u} {p q r : α} (hpq : p ≠ q)
    (hqr : q ≠ r) :
    ¬ fourElemDiamondMatrix.ValidOn
      (((RelevantFormula.var p).imp (.var q)).or ((RelevantFormula.var q).imp (.var r))) := by
  classical
  intro h
  have hv := h fun u ↦ if u = q then (false, true) else (true, false)
  have hnot1 : ¬ ((true, false) : Bool × Bool) ≤ (false, true) := by decide
  have hnot2 : ¬ ((false, true) : Bool × Bool) ≤ (true, false) := by decide
  simp [hpq, hqr.symm, hnot1, hnot2] at hv

/-- Explicit $5$-element chain $\mathbf{B}$-matrix $\mathfrak{M}_5$ on `Fin 5` ($0 < 1 < 2 < 3 < 4$)
with designated filter $\{2, 3, 4\}$, involutive negation ${\sim}_5(x) = 4 - x$, and graded
conditional separating nested-conditional paradoxes and axiomatic contraposition from
$\mathbf{B}$. -/
def fiveElemChainBMatrix : RelevantMatrix (Fin 5) where
  and := min
  or := max
  neg x := ⟨4 - x.1, by omega⟩
  imp x y := if x = 0 then 3 else if x ≤ y then 2 else 0
  designated := {x | 2 ≤ x}

lemma fiveElemChainBMatrix_def :
    fiveElemChainBMatrix =
      { and := min, or := max, neg := fun x ↦ ⟨4 - x.1, by omega⟩,
        imp := fun x y ↦ if x = 0 then 3 else if x ≤ y then 2 else 0,
        designated := {x | 2 ≤ x} } := rfl

@[simp, grind =] theorem fiveElemChainBMatrix_and (x y : Fin 5) :
    fiveElemChainBMatrix.and x y = min x y := rfl

@[simp, grind =] theorem fiveElemChainBMatrix_or (x y : Fin 5) :
    fiveElemChainBMatrix.or x y = max x y := rfl

@[simp, grind =] theorem fiveElemChainBMatrix_neg (x : Fin 5) :
    fiveElemChainBMatrix.neg x = ⟨4 - x.1, by omega⟩ := rfl

@[simp, grind =] theorem fiveElemChainBMatrix_imp (x y : Fin 5) :
    fiveElemChainBMatrix.imp x y = if x = 0 then 3 else if x ≤ y then 2 else 0 := rfl

@[simp, grind =] theorem mem_fiveElemChainBMatrix_designated_iff {x : Fin 5} :
    x ∈ fiveElemChainBMatrix.designated ↔ 2 ≤ x := Iff.rfl

private lemma fiveElemChainBMatrix_imp_mem_iff {x y : Fin 5} :
    fiveElemChainBMatrix.imp x y ∈ fiveElemChainBMatrix.designated ↔ x ≤ y := by
  rw [mem_fiveElemChainBMatrix_designated_iff, fiveElemChainBMatrix_imp]
  split_ifs with h0 hle <;> omega

private lemma fiveElemChainBMatrix_imp_anti_left {x₁ x₂ : Fin 5} (hx : x₁ ≤ x₂) (y : Fin 5) :
    fiveElemChainBMatrix.imp x₂ y ≤ fiveElemChainBMatrix.imp x₁ y := by
  simp only [fiveElemChainBMatrix_imp]; split_ifs <;> omega

private lemma fiveElemChainBMatrix_imp_mono_right (x : Fin 5) {y₁ y₂ : Fin 5} (hy : y₁ ≤ y₂) :
    fiveElemChainBMatrix.imp x y₁ ≤ fiveElemChainBMatrix.imp x y₂ := by
  simp only [fiveElemChainBMatrix_imp]; split_ifs <;> omega

/-- `fiveElemChainBMatrix` is a $\mathbf{B}$-matrix. -/
instance instIsBMatrixFiveElemChainBMatrix : fiveElemChainBMatrix.IsBMatrix := by
  refine IsBMatrix.ofBMin
    (fun x ↦ fiveElemChainBMatrix_imp_mem_iff.mpr le_rfl)
    (fun x y ↦ fiveElemChainBMatrix_imp_mem_iff.mpr (min_le_left x y))
    (fun x y ↦ fiveElemChainBMatrix_imp_mem_iff.mpr (min_le_right x y))
    (fun x y ↦ fiveElemChainBMatrix_imp_mem_iff.mpr (le_max_left x y))
    (fun x y ↦ fiveElemChainBMatrix_imp_mem_iff.mpr (le_max_right x y))
    (fun x y z ↦ fiveElemChainBMatrix_imp_mem_iff.mpr (min_max_distrib_left x y z).le)
    (fun x y z ↦ ?_) (fun x y z ↦ ?_)
    (fun x ↦ fiveElemChainBMatrix_imp_mem_iff.mpr (by simp [Fin.le_iff_val_le_val]; omega))
    (fun {x y} hx hy ↦ mem_fiveElemChainBMatrix_designated_iff.mpr
      (le_min (mem_fiveElemChainBMatrix_designated_iff.mp hx)
        (mem_fiveElemChainBMatrix_designated_iff.mp hy)))
    (fun {x y} hx hxy ↦ mem_fiveElemChainBMatrix_designated_iff.mpr
      ((mem_fiveElemChainBMatrix_designated_iff.mp hx).trans
        (fiveElemChainBMatrix_imp_mem_iff.mp hxy)))
    (fun {x y z w} hxy hzw ↦ fiveElemChainBMatrix_imp_mem_iff.mpr
      ((fiveElemChainBMatrix_imp_anti_left (fiveElemChainBMatrix_imp_mem_iff.mp hxy) z).trans
        (fiveElemChainBMatrix_imp_mono_right x (fiveElemChainBMatrix_imp_mem_iff.mp hzw))))
    (fun {x y} hxy ↦ fiveElemChainBMatrix_imp_mem_iff.mpr (by
      have hle := fiveElemChainBMatrix_imp_mem_iff.mp hxy
      simp only [fiveElemChainBMatrix_neg, Fin.le_iff_val_le_val] at hle ⊢; omega))
  · rw [fiveElemChainBMatrix_imp_mem_iff, fiveElemChainBMatrix_and, fiveElemChainBMatrix_and]
    rcases le_total y z with hyz | hzy
    · rw [min_eq_left hyz, min_eq_left (fiveElemChainBMatrix_imp_mono_right x hyz)]
    · rw [min_eq_right hzy, min_eq_right (fiveElemChainBMatrix_imp_mono_right x hzy)]
  · rw [fiveElemChainBMatrix_imp_mem_iff, fiveElemChainBMatrix_and, fiveElemChainBMatrix_or]
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy, min_eq_right (fiveElemChainBMatrix_imp_anti_left hxy z)]
    · rw [max_eq_left hyx, min_eq_left (fiveElemChainBMatrix_imp_anti_left hyx z)]

end RelevantMatrix

/-! ### Strict Separation $\mathbf{BM} \subsetneq \mathbf{B} \subsetneq \mathbf{CL}$ -/

namespace RelevantFormula

open RelevantMatrix

variable {α : Type u}

/-- Double-negation elimination $\neg\neg p \to p$ is not provable in $\mathbf{BM}$ for any
variable `p : α`. -/
theorem not_bmProvable_dne (p : α) : ¬ ((var p).neg.neg.imp (var p)).BMProvable :=
  fun h ↦ not_validOn_threeElemChainMatrix_dne p (h.validOn_of_isBMMatrix inferInstance)

/-- Over any nonempty variable carrier `α`, Fuhrmann's logic $\mathbf{BM}$ is strictly contained in
Routley and Meyer's logic $\mathbf{B}$: `bmLogic α ⊂ bLogic α`. -/
theorem bmLogic_ssubset_bLogic [Nonempty α] : bmLogic α ⊂ bLogic α := by
  let ⟨p⟩ := ‹Nonempty α›
  refine Set.ssubset_iff_subset_ne.mpr ⟨bmLogic_subset_bLogic, fun heq ↦ ?_⟩
  have hb : (var p).neg.neg.imp (var p) ∈ bLogic α := .a9 (var p)
  exact not_bmProvable_dne p (mem_bmLogic_iff.mp (heq ▸ hb))

/-- For all variables `p, q, r : α`, the prelinearity disjunction $(p \to q) \lor (q \to r)$ is a
classical tautology. -/
theorem isClassicalTautology_imp_or_imp (p q r : α) :
    (((var p).imp (var q)).or ((var q).imp (var r))).IsClassicalTautology := by
  rw [isClassicalTautology_iff]
  intro v; simp only [evalBool_or, evalBool_imp, evalBool_var]
  cases v p <;> cases v q <;> cases v r <;> rfl

/-- Whenever `p ≠ q` and `q ≠ r`, $(p \to q) \lor (q \to r)$ is not provable in $\mathbf{B}$. -/
theorem not_bProvable_imp_or_imp {p q r : α} (hpq : p ≠ q) (hqr : q ≠ r) :
    ¬ (((var p).imp (var q)).or ((var q).imp (var r))).BProvable :=
  fun h ↦ not_validOn_fourElemDiamondMatrix_imp_or_imp hpq hqr
    (h.validOn_of_isBMatrix inferInstance)

/-- Over any nontrivial variable carrier `α` ($|\alpha| \ge 2$), $\mathbf{B}$ is strictly contained
in classical propositional logic $\mathbf{CL}$: `bLogic α ⊂ classicalLogic α`. -/
theorem bLogic_ssubset_classicalLogic [Nontrivial α] : bLogic α ⊂ classicalLogic α := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne α
  refine Set.ssubset_iff_subset_ne.mpr ⟨bLogic_subset_classicalLogic, fun heq ↦ ?_⟩
  have hcl : ((var p).imp (var q)).or ((var q).imp (var p)) ∈ classicalLogic α :=
    isClassicalTautology_imp_or_imp p q p
  exact not_bProvable_imp_or_imp hpq hpq.symm (mem_bLogic_iff.mp (heq.symm ▸ hcl))

/-- For every variable `p : α`, the law of excluded middle $p \lor \neg p$ is a classical
tautology. -/
theorem isClassicalTautology_lem (p : α) : ((var p).or (var p).neg).IsClassicalTautology := by
  rw [isClassicalTautology_iff]
  intro v; simp only [evalBool_or, evalBool_neg, evalBool_var]; cases v p <;> rfl

/-- For every variable `p : α`, $p \lor \neg p$ is not provable in $\mathbf{B}$. -/
theorem not_bProvable_lem (p : α) : ¬ ((var p).or (var p).neg).BProvable := by
  intro h
  have hv := h.validOn_of_isBMatrix (ℳ := fourElemDiamondMatrix) inferInstance
    fun _ ↦ (true, false)
  simp at hv

/-- For every variable `p : α`, $p \lor \neg p$ belongs to `classicalLogic α \ bLogic α`. -/
theorem lem_mem_classicalLogic_diff_bLogic (p : α) :
    (var p).or (var p).neg ∈ classicalLogic α \ bLogic α :=
  ⟨isClassicalTautology_lem p, not_bProvable_lem p⟩

/-- Positive paradox $p \to (q \to p)$ is not provable in $\mathbf{B}$ for any `p, q : α`. -/
theorem not_bProvable_positive_paradox (p q : α) :
    ¬ ((var p).imp ((var q).imp (var p))).BProvable := by
  intro h
  have hv := h.validOn_of_isBMatrix (ℳ := fiveElemChainBMatrix) inferInstance fun _ ↦ (4 : Fin 5)
  simp at hv

/-- Ex falso quodlibet $(p \land \neg p) \to q$ is not provable in $\mathbf{B}$ when `p ≠ q`. -/
theorem not_bProvable_efq {p q : α} (hpq : p ≠ q) :
    ¬ (((var p).and (var p).neg).imp (var q)).BProvable := by
  classical
  intro h
  have hv := h.validOn_of_isBMatrix (ℳ := fourElemDiamondMatrix) inferInstance
    fun u ↦ if u = p then (true, false) else (false, false)
  have hnot : ¬ ((true, false) : Bool × Bool) ≤ (false, false) := by decide
  simp [hpq.symm, hnot] at hv

/-- Disjunctive syllogism $((p \lor q) \land \neg p) \to q$ is not provable in $\mathbf{B}$ when
`p ≠ q`. -/
theorem not_bProvable_disjunctive_syllogism {p q : α} (hpq : p ≠ q) :
    ¬ ((((var p).or (var q)).and (var p).neg).imp (var q)).BProvable := by
  classical
  intro h
  have hv := h.validOn_of_isBMatrix (ℳ := fourElemDiamondMatrix) inferInstance
    fun u ↦ if u = p then (true, false) else (false, false)
  have hnot : ¬ ((true, false) : Bool × Bool) ≤ (false, false) := by decide
  simp [hpq.symm, hnot] at hv

/-- Irrelevant verum implication $p \to (q \to q)$ is not provable in $\mathbf{B}$ for any
`p, q : α`. -/
theorem not_bProvable_verum_imp (p q : α) :
    ¬ ((var p).imp ((var q).imp (var q))).BProvable := by
  intro h
  have hv := h.validOn_of_isBMatrix (ℳ := fiveElemChainBMatrix) inferInstance fun _ ↦ (4 : Fin 5)
  simp at hv

/-- Negative paradox $\neg p \to (p \to q)$ is not provable in $\mathbf{B}$ for any `p, q : α`. -/
theorem not_bProvable_negative_paradox (p q : α) :
    ¬ ((var p).neg.imp ((var p).imp (var q))).BProvable := by
  intro h
  have hv := h.validOn_of_isBMatrix (ℳ := fiveElemChainBMatrix) inferInstance fun _ ↦ (0 : Fin 5)
  simp at hv

/-- Axiomatic contraposition $(p \to q) \to (\neg q \to \neg p)$ is not provable in $\mathbf{B}$
for any `p, q : α`. -/
theorem not_bProvable_contraposition_axiom (p q : α) :
    ¬ (((var p).imp (var q)).imp ((var q).neg.imp (var p).neg)).BProvable := by
  intro h
  have hv := h.validOn_of_isBMatrix (ℳ := fiveElemChainBMatrix) inferInstance fun _ ↦ (0 : Fin 5)
  simp at hv

end RelevantFormula

end RelevantLogic
