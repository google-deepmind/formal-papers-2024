module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Greati, Giuseppe Greco, Sérgio
   Marcelino, Alessandra Palmigiano, Umberto Rivieccio, "Generating proof systems for
   three-valued propositional logics", arXiv:2401.03274, https://arxiv.org/abs/2401.03274v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.MatrixLogic.Consequence
public import PaperLib.Logic.MatrixLogic.Calculi
public import Papers.arxiv_2401_03274.Prerequisites.Logic.MatrixLogic.Monadic
public import Papers.arxiv_2401_03274.Prerequisites.Logic.MatrixLogic.Labelled3

/-!
# Preliminaries, Truth Tables, and Canonical Three-Valued Logical Matrices

This module formalizes Section 2 (`Preliminaries.tex`) and the canonical signatures, truth tables,
and logical matrices of Section 3 (`CaseStudies.tex`, Table 1 and Figure 1) of Greati, Greco,
Marcelino, Palmigiano, and Rivieccio (`arXiv:2401.03274v1`), stated directly on the shared
`MatrixLogic` carriers from `PaperLib`:

1. **Consequence relations, matrices, and $\textsc{Set-Fmla}$ calculi** (`Preliminaries.tex`):
   bridges to Tarskian $\textsc{Set-Fmla}$ logics (`MatrixLogic.IsSetFmlaLogic`), Scott
   $\textsc{Set-Set}$ logics (`MatrixLogic.IsSetSetLogic`), induced $\textsc{Set-Fmla}$ companions,
   matrix models and characterizations (`ModelsSetSet`, `CharacterizesSetSet`, `ModelsSetFmla`,
   `CharacterizesSetFmla`), and sequence-based $\textsc{Set-Fmla}$ Hilbert provability
   (`setFmlaCalculus_induces_logic`).
2. **Three-valued truth tables and canonical matrices** (`CaseStudies.tex`, Table 1 & Figure 1):
   all 18 truth-table operations on `Fin 3` (`0` for falsity `f`, `1` for the intermediate value
   `u`, and `2` for truth `t`), designated sets `desOne = {2}` and `desTwo = {1, 2}`, algebraic
   signatures `logicLanguage`, and `LogicalMatrix` instances `logicMatrix` for all 13 three-valued
   logics in Table 1 (`Ł3`, `LP`, `LP^→`, `BK`, `PK`, `S`, `S3`, `J3`, `G3`, `K`, `P3`, `L7`, `L8`)
   together with the fragments analyzed in Section 5.

## Main declarations

- `Papers.arxiv_2401_03274.ModelsSetSet`, `Papers.arxiv_2401_03274.CharacterizesSetSet`,
  `Papers.arxiv_2401_03274.ModelsSetFmla`, `Papers.arxiv_2401_03274.CharacterizesSetFmla`,
  `Papers.arxiv_2401_03274.finiteMatrix_determines_logics`,
  `Papers.arxiv_2401_03274.setFmlaCalculus_induces_logic`.
- `Papers.arxiv_2401_03274.desOne`, `Papers.arxiv_2401_03274.desTwo`.
- `Papers.arxiv_2401_03274.lukConj`, `Papers.arxiv_2401_03274.lukDisj`,
  `Papers.arxiv_2401_03274.lukNeg`, `Papers.arxiv_2401_03274.lukImp`,
  `Papers.arxiv_2401_03274.kleeImp`, `Papers.arxiv_2401_03274.lpImp`,
  `Papers.arxiv_2401_03274.bkConj`, `Papers.arxiv_2401_03274.bkDisj`,
  `Papers.arxiv_2401_03274.bkImp`, `Papers.arxiv_2401_03274.setteImp`,
  `Papers.arxiv_2401_03274.setteNeg`, `Papers.arxiv_2401_03274.sobocImp`,
  `Papers.arxiv_2401_03274.j3Imp`, `Papers.arxiv_2401_03274.godelImp`,
  `Papers.arxiv_2401_03274.godelNeg`, `Papers.arxiv_2401_03274.postNeg`,
  `Papers.arxiv_2401_03274.bullet7`, `Papers.arxiv_2401_03274.bullet8`.
- `Papers.arxiv_2401_03274.ThreeValLogicTag`, `Papers.arxiv_2401_03274.logicLanguage`,
  `Papers.arxiv_2401_03274.logicMatrix`, `Papers.arxiv_2401_03274.mkUnaryTerm`,
  `Papers.arxiv_2401_03274.mkBinaryTerm`.

## Source correspondence

- `Preliminaries.tex` (`arXiv:2401.03274v1`):
  - `\label{def:SetFmla}` (lines 80–96): `MatrixLogic.IsSetFmlaLogic`.
  - `\label{def:SetSet}` (lines 98–115): `MatrixLogic.IsSetSetLogic`.
  - Lines 116–181: `setSetCompanion_isSetFmlaLogic`, `ModelsSetSet`, `CharacterizesSetSet`,
    `ModelsSetFmla`, `CharacterizesSetFmla`, `finiteMatrix_determines_logics`,
    `setFmlaCalculus_induces_logic`.
- `CaseStudies.tex` (`arXiv:2401.03274v1`):
  - `\label{tab:usecases}` (lines 21–67) and `\label{fig:truth-tables2}` (lines 86–326):
    `ThreeValLogicTag`, `logicLanguage`, `logicMatrix`, and the 18 truth-table operations.

## Formalization Notes

None in Section 2 or Table 1 / Figure 1.
-/

public section

universe u v w

namespace Papers.arxiv_2401_03274

open FirstOrder FirstOrder.Language MatrixLogic

/-! ### Section 2: Preliminaries (`Preliminaries.tex`) -/

section Preliminaries

variable {L : Language.{u, v}} {P : Type w}

/-- Every finitary $\textsc{Set-Set}$ logic induces a finitary $\textsc{Set-Fmla}$ logic via
$\Phi \vdash_{\rhd} \varphi \iff \Phi \rhd \{\varphi\}$ (`Preliminaries.tex`, lines 116–118). -/
theorem setSetCompanion_isSetFmlaLogic (R : SetSetRelation L P) [IsSetSetLogic R] :
    IsSetFmlaLogic (setSetCompanion R) :=
  IsSetSetLogic.companion_isSetFmlaLogic R

/-- A logical matrix `M` is a model of a $\textsc{Set-Set}$ relation `R` when
`R ≤ M.setSetRel P` (`Preliminaries.tex`, lines 145–147). -/
def ModelsSetSet {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) (R : SetSetRelation L P) : Prop :=
  ∀ ⦃Γ Δ : Set (L.Term P)⦄, R Γ Δ → M.setSetRel P Γ Δ

theorem modelsSetSet_def {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) (R : SetSetRelation L P) :
    ModelsSetSet M R = ∀ ⦃Γ Δ : Set (L.Term P)⦄, R Γ Δ → M.setSetRel P Γ Δ := by
  rfl

@[simp, grind =]
theorem modelsSetSet_iff {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) (R : SetSetRelation L P) :
    ModelsSetSet M R ↔ ∀ ⦃Γ Δ : Set (L.Term P)⦄, R Γ Δ → M.setSetRel P Γ Δ :=
  Iff.rfl

/-- A logical matrix `M` characterizes a $\textsc{Set-Set}$ relation `R` when
`R = M.setSetRel P` (`Preliminaries.tex`, lines 148–151). -/
def CharacterizesSetSet {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) (R : SetSetRelation L P) : Prop :=
  R = M.setSetRel P

theorem characterizesSetSet_def {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) (R : SetSetRelation L P) :
    CharacterizesSetSet M R = (R = M.setSetRel P) := by
  rfl

@[simp, grind =]
theorem characterizesSetSet_iff {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) (R : SetSetRelation L P) :
    CharacterizesSetSet M R ↔ R = M.setSetRel P :=
  Iff.rfl

/-- A logical matrix `M` is a model of a $\textsc{Set-Fmla}$ relation `R` when
`R ≤ M.setFmlaRel P` (`Preliminaries.tex`, lines 145–147). -/
def ModelsSetFmla {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) (R : SetFmlaRelation L P) : Prop :=
  ∀ ⦃Γ : Set (L.Term P)⦄ ⦃φ : L.Term P⦄, R Γ φ → M.setFmlaRel P Γ φ

theorem modelsSetFmla_def {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) (R : SetFmlaRelation L P) :
    ModelsSetFmla M R = ∀ ⦃Γ : Set (L.Term P)⦄ ⦃φ : L.Term P⦄, R Γ φ → M.setFmlaRel P Γ φ := by
  rfl

@[simp, grind =]
theorem modelsSetFmla_iff {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) (R : SetFmlaRelation L P) :
    ModelsSetFmla M R ↔ ∀ ⦃Γ : Set (L.Term P)⦄ ⦃φ : L.Term P⦄, R Γ φ → M.setFmlaRel P Γ φ :=
  Iff.rfl

/-- A logical matrix `M` characterizes a $\textsc{Set-Fmla}$ relation `R` when
`R = M.setFmlaRel P` (`Preliminaries.tex`, lines 148–151). -/
def CharacterizesSetFmla {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) (R : SetFmlaRelation L P) : Prop :=
  R = M.setFmlaRel P

theorem characterizesSetFmla_def {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) (R : SetFmlaRelation L P) :
    CharacterizesSetFmla M R = (R = M.setFmlaRel P) := by
  rfl

@[simp, grind =]
theorem characterizesSetFmla_iff {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) (R : SetFmlaRelation L P) :
    CharacterizesSetFmla M R ↔ R = M.setFmlaRel P :=
  Iff.rfl

/-- Every finite logical matrix determines a finitary $\textsc{Set-Set}$ logic and a finitary
$\textsc{Set-Fmla}$ logic (`Preliminaries.tex`, lines 135–145). -/
theorem finiteMatrix_determines_logics {A : Type*} [L.Structure A] [Nonempty A] [Finite A]
    (M : LogicalMatrix L A) (P : Type*) :
    IsSetSetLogic (M.setSetRel P) ∧ IsSetFmlaLogic (M.setFmlaRel P) ∧
      setSetCompanion (M.setSetRel P) = M.setFmlaRel P :=
  ⟨inferInstance, inferInstance, M.setSetCompanion_setSetRel⟩

/-- Every finitary $\textsc{Set-Fmla}$ Hilbert calculus `H` induces a finitary $\textsc{Set-Fmla}$
logic characterized by finite rule-step sequences (`Preliminaries.tex`, lines 168–181). -/
theorem setFmlaCalculus_induces_logic {H : SetFmlaCalculus L P} (hfin : H.IsFinitary) :
    IsSetFmlaLogic (SetFmlaProvable H) ∧
      ∀ (Γ : Set (L.Term P)) (φ : L.Term P),
        SetFmlaProvable H Γ φ ↔
          ∃ seq : List (SetFmlaStep L P), SetFmlaSeqValid H Γ seq ∧ ∃ s ∈ seq, s.formula = φ :=
  ⟨H.isSetFmlaLogic hfin, fun _ _ ↦ setFmlaProvable_iff_exists_seq hfin⟩

end Preliminaries

/-! ### Section 3: Truth Values, Designated Sets, and Figure 1 Truth Tables -/

/-- Singleton designated set `D = {t}` (`valOne = 2`) on `Fin 3`. -/
def desOne : Set (Fin 3) := {valOne}

theorem desOne_def : desOne = {valOne} := by rfl

@[simp, grind =]
theorem mem_desOne_iff {x : Fin 3} : x ∈ desOne ↔ x = valOne := Set.mem_singleton_iff

theorem notMem_desOne_iff {x : Fin 3} : x ∉ desOne ↔ x = valZero ∨ x = valHalf := by
  rw [mem_desOne_iff]
  fin_cases x <;> decide

/-- Two-element designated set `D = {u, t}` (`{valHalf, valOne} = {1, 2}`) on `Fin 3`. -/
def desTwo : Set (Fin 3) := {valHalf, valOne}

theorem desTwo_def : desTwo = {valHalf, valOne} := by rfl

@[simp, grind =]
theorem mem_desTwo_iff {x : Fin 3} : x ∈ desTwo ↔ x = valHalf ∨ x = valOne := by
  simp [desTwo, Set.mem_insert_iff, Set.mem_singleton_iff]

theorem notMem_desTwo_iff {x : Fin 3} : x ∉ desTwo ↔ x = valZero := by
  rw [mem_desTwo_iff]
  fin_cases x <;> decide

/-- Minimum conjunction `∧_min` on `Fin 3` (`Figure 1`). -/
@[expose] def lukConj (x y : Fin 3) : Fin 3 := min x y

@[simp, grind =] theorem lukConj_apply (x y : Fin 3) : lukConj x y = min x y := rfl

/-- Maximum disjunction `∨_max` on `Fin 3` (`Figure 1`). -/
@[expose] def lukDisj (x y : Fin 3) : Fin 3 := max x y

@[simp, grind =] theorem lukDisj_apply (x y : Fin 3) : lukDisj x y = max x y := rfl

/-- Łukasiewicz involution negation `¬_Ł3` (`0 ↦ 2, 1 ↦ 1, 2 ↦ 0`; `Figure 1`). -/
@[expose] def lukNeg : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 1
  | 2 => 0

@[simp] theorem lukNeg_zero : lukNeg 0 = 2 := rfl
@[simp] theorem lukNeg_one : lukNeg 1 = 1 := rfl
@[simp] theorem lukNeg_two : lukNeg 2 = 0 := rfl

@[simp]
theorem lukNeg_involutive (x : Fin 3) : lukNeg (lukNeg x) = x := by
  fin_cases x <;> rfl

/-- Łukasiewicz implication `→_Ł3` on `Fin 3` (`Figure 1`). -/
@[expose] def lukImp (x y : Fin 3) : Fin 3 :=
  match x, y with
  | 0, _ => 2
  | 1, 0 => 1
  | 1, _ => 2
  | 2, z => z

@[simp] theorem lukImp_zero (y : Fin 3) : lukImp 0 y = 2 := rfl
@[simp] theorem lukImp_one_zero : lukImp 1 0 = 1 := rfl
@[simp] theorem lukImp_one_one : lukImp 1 1 = 2 := rfl
@[simp] theorem lukImp_one_two : lukImp 1 2 = 2 := rfl
@[simp] theorem lukImp_two (y : Fin 3) : lukImp 2 y = y := by fin_cases y <;> rfl

/-- Strong Kleene implication `→_K` (`¬_Ł3 x ∨_max y`; `Figure 1`). -/
@[expose] def kleeImp (x y : Fin 3) : Fin 3 := max (lukNeg x) y

@[simp, grind =] theorem kleeImp_apply (x y : Fin 3) : kleeImp x y = max (lukNeg x) y := rfl

/-- Logic of Paradox implication `→_LP` (`Figure 1`). -/
@[expose] def lpImp (x y : Fin 3) : Fin 3 := if x = 0 then 2 else y

@[simp, grind =] theorem lpImp_apply (x y : Fin 3) : lpImp x y = if x = 0 then 2 else y := rfl

/-- Bochvar–Kleene infectious conjunction `∧_BK` (`Figure 1`). -/
@[expose] def bkConj (x y : Fin 3) : Fin 3 := if x = 1 ∨ y = 1 then 1 else min x y

@[simp, grind =]
theorem bkConj_apply (x y : Fin 3) : bkConj x y = if x = 1 ∨ y = 1 then 1 else min x y := rfl

/-- Bochvar–Kleene infectious disjunction `∨_BK` (`Figure 1`). -/
@[expose] def bkDisj (x y : Fin 3) : Fin 3 := if x = 1 ∨ y = 1 then 1 else max x y

@[simp, grind =]
theorem bkDisj_apply (x y : Fin 3) : bkDisj x y = if x = 1 ∨ y = 1 then 1 else max x y := rfl

/-- Bochvar–Kleene infectious implication `→_BK` (`Figure 1`). -/
@[expose] def bkImp (x y : Fin 3) : Fin 3 :=
  if x = 1 ∨ y = 1 then 1 else if x ≤ y then 2 else 0

@[simp, grind =]
theorem bkImp_apply (x y : Fin 3) :
    bkImp x y = if x = 1 ∨ y = 1 then 1 else if x ≤ y then 2 else 0 := rfl

/-- Sette implication `→_S` as tabulated in `Figure 1` (`CaseStudies.tex`, lines 220–224). -/
@[expose] def setteImp (x y : Fin 3) : Fin 3 :=
  if x = 2 then 2 else if y = 2 then 0 else 2

@[simp, grind =]
theorem setteImp_apply (x y : Fin 3) :
    setteImp x y = if x = 2 then 2 else if y = 2 then 0 else 2 := rfl

/-- Sette negation / Jaśkowski–D'Ottaviano possibility `¬_S = ◇` (`0 ↦ 0, 1 ↦ 2, 2 ↦ 2`). -/
@[expose] def setteNeg (x : Fin 3) : Fin 3 := if x = 0 then 0 else 2

@[simp, grind =] theorem setteNeg_apply (x : Fin 3) : setteNeg x = if x = 0 then 0 else 2 := rfl

/-- Sobociński implication `→_S3` (`Figure 1`). -/
@[expose] def sobocImp (x y : Fin 3) : Fin 3 :=
  match x, y with
  | 0, _ => 2
  | 1, z => z
  | 2, 2 => 2
  | 2, _ => 0

@[simp] theorem sobocImp_zero (y : Fin 3) : sobocImp 0 y = 2 := rfl
@[simp] theorem sobocImp_one (y : Fin 3) : sobocImp 1 y = y := by fin_cases y <;> rfl
@[simp] theorem sobocImp_two_zero : sobocImp 2 0 = 0 := rfl
@[simp] theorem sobocImp_two_one : sobocImp 2 1 = 0 := rfl
@[simp] theorem sobocImp_two_two : sobocImp 2 2 = 2 := rfl

/-- Da Costa–D'Ottaviano implication `→_J3` (`Figure 1`). -/
@[expose] def j3Imp (x y : Fin 3) : Fin 3 := if x = 0 then 2 else y

@[simp, grind =] theorem j3Imp_apply (x y : Fin 3) : j3Imp x y = if x = 0 then 2 else y := rfl

/-- Gödel Heyting implication `→_G3` (`Figure 1`). -/
@[expose] def godelImp (x y : Fin 3) : Fin 3 := if x ≤ y then 2 else y

@[simp, grind =]
theorem godelImp_apply (x y : Fin 3) : godelImp x y = if x ≤ y then 2 else y := rfl

/-- Gödel Heyting negation `¬_G3` (`0 ↦ 2, 1 ↦ 0, 2 ↦ 0`; `Figure 1`). -/
@[expose] def godelNeg (x : Fin 3) : Fin 3 := if x = 0 then 2 else 0

@[simp, grind =] theorem godelNeg_apply (x : Fin 3) : godelNeg x = if x = 0 then 2 else 0 := rfl

/-- Post cyclic negation `¬_P3` (`0 ↦ 2, 1 ↦ 0, 2 ↦ 1`; `Figure 1`). -/
@[expose] def postNeg : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 0
  | 2 => 1

@[simp] theorem postNeg_zero : postNeg 0 = 2 := rfl
@[simp] theorem postNeg_one : postNeg 1 = 0 := rfl
@[simp] theorem postNeg_two : postNeg 2 = 1 := rfl

/-- Pałasińska binary operation `•_7` for logic `L7` (`Figure 1`). -/
@[expose] def bullet7 (x y : Fin 3) : Fin 3 := if (x = 0 ∨ x = 2) ∧ y = 0 then 1 else 2

@[simp, grind =]
theorem bullet7_apply (x y : Fin 3) :
    bullet7 x y = if (x = 0 ∨ x = 2) ∧ y = 0 then 1 else 2 := rfl

/-- Pałasińska binary operation `•_8` for logic `L8` (`Figure 1`). -/
@[expose] def bullet8 (x y : Fin 3) : Fin 3 := if x = 2 ∧ y = 0 then 1 else 2

@[simp, grind =]
theorem bullet8_apply (x y : Fin 3) : bullet8 x y = if x = 2 ∧ y = 0 then 1 else 2 := rfl

/-! ### Canonical Signatures and Matrices for Table 1 Logics and Section 5 Fragments -/

/-- Unary connective symbols in $\{\neg, \Diamond\}$. -/
inductive UnarySym : Type
  /-- Negation symbol $\neg$. -/
  | neg : UnarySym
  /-- Modal possibility symbol $\Diamond$. -/
  | diam : UnarySym
  deriving DecidableEq

instance instFiniteUnarySym : Finite UnarySym := by
  refine Finite.of_injective (f := fun | .neg => (0 : Fin 2) | .diam => 1) ?_
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

/-- Binary connective symbols in $\{\land, \lor, \to, \bullet\}$. -/
inductive BinarySym : Type
  /-- Conjunction symbol $\land$. -/
  | conj : BinarySym
  /-- Disjunction symbol $\lor$. -/
  | disj : BinarySym
  /-- Implication symbol $\to$. -/
  | imp : BinarySym
  /-- Binary groupoid symbol $\bullet$ (`L7`, `L8`). -/
  | bullet : BinarySym
  deriving DecidableEq

instance instFiniteBinarySym : Finite BinarySym := by
  refine Finite.of_injective
    (f := fun | .conj => (0 : Fin 4) | .disj => 1 | .imp => 2 | .bullet => 3) ?_
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

/-- Identifiers for the 13 three-valued logics in Table 1 (`CaseStudies.tex`, lines 21–67) together
with the three non-monadic fragments studied in Section 5.2 (`MultipleConclusionCalculi.tex`,
lines 1436–1895) and the unary/duality fragments of Section 5.1. -/
inductive ThreeValLogicTag : Type
  /-- Łukasiewicz logic `Ł3` (`{¬, ∧, ∨, →}`, `D = {t}`). -/
  | lukasiewicz
  /-- Logic of Paradox `LP` (`{¬, ∧, ∨}`, `D = {u, t}`). -/
  | lp
  /-- Logic of Paradox with implication `LP^→` (`{¬, ∧, ∨, →}`, `D = {u, t}`). -/
  | lpImp
  /-- Bochvar–Kleene logic `BK` (`{¬, ∧, ∨, →}`, `D = {t}`). -/
  | bk
  /-- Paraconsistent Weak Kleene logic `PK` (`{¬, ∧, ∨, →}`, `D = {u, t}`). -/
  | pwk
  /-- Sette's logic `S` (`{¬, →}`, `D = {u, t}`). -/
  | sette
  /-- Sobociński's logic `S3` (`{¬, →}`, `D = {u, t}`). -/
  | sobocinski
  /-- Da Costa–D'Ottaviano logic `J3` (`{¬, ◇, ∧, ∨, →}`, `D = {u, t}`). -/
  | j3
  /-- Gödel three-valued logic `G3` (`{¬, ∧, ∨, →}`, `D = {t}`). -/
  | godel
  /-- Strong Kleene logic `K` (`{¬, ∧, ∨, →}`, `D = {t}`). -/
  | strongKleene
  /-- Post's three-valued logic `P3` (`{¬, ∧, ∨}`, `D = {t}`). -/
  | post
  /-- Pałasińska logic `L7` (`{•_7}`, `D = {t}`). -/
  | l7
  /-- Pałasińska logic `L8` (`{•_8}`, `D = {t}`). -/
  | l8
  /-- Non-monadic disjunctive fragment `BK^∨` (`{∨_BK}`, `D = {t}`). -/
  | bkDisjFrag
  /-- Non-monadic implicative fragment `Ł3^→` (`{→_Ł3}`, `D = {t}`). -/
  | lukImpFrag
  /-- Non-monadic implicative fragment `G3^→` (`{→_G3}`, `D = {t}`). -/
  | godelImpFrag
  /-- Unary Łukasiewicz negation fragment (`{¬_Ł3}`, `D = {t}`). -/
  | lukNegFrag
  /-- Unary Gödel negation fragment (`{¬_G3}`, `D = {t}`). -/
  | godelNegFrag
  /-- Strong Kleene `{¬, ∧, ∨}`-fragment (`D = {t}`, dual to `LP` via `{0}`). -/
  | skNegConjDisj
  /-- Strong Kleene `{→_K}`-fragment (`D = {t}`, Section 5.1 self-separator example). -/
  | kleeImpFrag
  /-- Gödel `{¬, ∧, ∨, →}` matrix with `D = {u, t}` (`MultipleConclusionCalculi.tex`, line 880). -/
  | godelDesTwo
  deriving DecidableEq

/-- Unary connective predicate selecting which unary symbols belong to `tag`'s signature. -/
@[expose] def hasUnarySym : ThreeValLogicTag → UnarySym → Bool
  | .lukasiewicz | .lp | .lpImp | .bk | .pwk | .sette | .sobocinski | .godel
  | .strongKleene | .post | .lukNegFrag | .godelNegFrag | .skNegConjDisj | .godelDesTwo =>
    fun s ↦ s == .neg
  | .j3 => fun _ ↦ true
  | .l7 | .l8 | .bkDisjFrag | .lukImpFrag | .godelImpFrag | .kleeImpFrag => fun _ ↦ false

/-- Binary connective predicate selecting which binary symbols belong to `tag`'s signature. -/
@[expose] def hasBinarySym : ThreeValLogicTag → BinarySym → Bool
  | .lukasiewicz | .lpImp | .bk | .pwk | .j3 | .godel | .strongKleene | .godelDesTwo =>
    fun s ↦ s != .bullet
  | .lp | .post | .skNegConjDisj => fun s ↦ s == .conj || s == .disj
  | .sette | .sobocinski => fun s ↦ s == .imp
  | .l7 | .l8 => fun s ↦ s == .bullet
  | .bkDisjFrag => fun s ↦ s == .disj
  | .lukImpFrag | .godelImpFrag | .kleeImpFrag => fun s ↦ s == .imp
  | .lukNegFrag | .godelNegFrag => fun _ ↦ false

/-- Canonical first-order algebraic signature `L_Σ` for each three-valued logic `tag`. -/
@[expose] def logicLanguage (tag : ThreeValLogicTag) : Language.{0, 0} where
  Functions
    | 1 => {s : UnarySym // hasUnarySym tag s = true}
    | 2 => {s : BinarySym // hasBinarySym tag s = true}
    | _ => Empty
  Relations _ := Empty

/-- Finite signature instance on `Σ n, (logicLanguage tag).Functions n`. -/
instance instFiniteLogicLanguageFunctions (tag : ThreeValLogicTag) :
    Finite (Σ n, (logicLanguage tag).Functions n) := by
  refine Finite.of_injective
    (f := fun x : Σ n, (logicLanguage tag).Functions n ↦
      match x with
      | ⟨1, ⟨.neg, _⟩⟩ => (0 : Fin 6)
      | ⟨1, ⟨.diam, _⟩⟩ => 1
      | ⟨2, ⟨.conj, _⟩⟩ => 2
      | ⟨2, ⟨.disj, _⟩⟩ => 3
      | ⟨2, ⟨.imp, _⟩⟩ => 4
      | ⟨2, ⟨.bullet, _⟩⟩ => 5
      | ⟨0, e⟩ => nomatch e
      | ⟨_ + 3, e⟩ => nomatch e) ?_
  rintro ⟨n₁, f₁⟩ ⟨n₂, f₂⟩ heq
  match n₁, f₁, n₂, f₂ with
  | 1, ⟨s₁, _⟩, 1, ⟨s₂, _⟩ => cases s₁ <;> cases s₂ <;> first | rfl | cases heq
  | 2, ⟨s₁, _⟩, 2, ⟨s₂, _⟩ => cases s₁ <;> cases s₂ <;> first | rfl | cases heq
  | 1, ⟨s₁, _⟩, 2, ⟨s₂, _⟩ => cases s₁ <;> cases s₂ <;> cases heq
  | 2, ⟨s₁, _⟩, 1, ⟨s₂, _⟩ => cases s₁ <;> cases s₂ <;> cases heq
  | 0, e, _, _ => nomatch e
  | _ + 3, e, _, _ => nomatch e
  | _, _, 0, e => nomatch e
  | _, _, _ + 3, e => nomatch e

/-- Interpretation of unary symbols on `Fin 3` for `tag`. -/
@[expose] def evalUnarySym (tag : ThreeValLogicTag) (s : UnarySym) : Fin 3 → Fin 3 :=
  match s with
  | .diam => setteNeg
  | .neg =>
    match tag with
    | .sette => setteNeg
    | .godel | .godelNegFrag | .godelDesTwo => godelNeg
    | .post => postNeg
    | _ => lukNeg

/-- Interpretation of binary symbols on `Fin 3` for `tag`. -/
@[expose] def evalBinarySym (tag : ThreeValLogicTag) (s : BinarySym) : Fin 3 → Fin 3 → Fin 3 :=
  match s with
  | .conj =>
    match tag with
    | .bk | .pwk => bkConj
    | _ => lukConj
  | .disj =>
    match tag with
    | .bk | .pwk | .bkDisjFrag => bkDisj
    | _ => lukDisj
  | .imp =>
    match tag with
    | .lukasiewicz | .lukImpFrag => lukImp
    | .lpImp => lpImp
    | .bk | .pwk => bkImp
    | .sette => setteImp
    | .sobocinski => sobocImp
    | .j3 => j3Imp
    | .godel | .godelImpFrag | .godelDesTwo => godelImp
    | _ => kleeImp
  | .bullet =>
    match tag with
    | .l7 => bullet7
    | _ => bullet8

/-- Canonical `Fin 3`-algebra structure for `logicLanguage tag`. -/
instance instLogicLanguageStructure (tag : ThreeValLogicTag) :
    (logicLanguage tag).Structure (Fin 3) where
  funMap {n} f args :=
    match n, f with
    | 1, s => evalUnarySym tag s.1 (args 0)
    | 2, s => evalBinarySym tag s.1 (args 0) (args 1)
    | 0, e => nomatch e
    | _ + 3, e => nomatch e
  RelMap {_} r _ := Empty.elim r

@[simp]
theorem funMap_unary {tag : ThreeValLogicTag} (f : (logicLanguage tag).Functions 1)
    (args : Fin 1 → Fin 3) :
    Language.Structure.funMap (L := logicLanguage tag) (M := Fin 3) f args =
      evalUnarySym tag f.1 (args 0) := rfl

@[simp]
theorem funMap_binary {tag : ThreeValLogicTag} (f : (logicLanguage tag).Functions 2)
    (args : Fin 2 → Fin 3) :
    Language.Structure.funMap (L := logicLanguage tag) (M := Fin 3) f args =
      evalBinarySym tag f.1 (args 0) (args 1) := rfl

theorem realize_func_unary {tag : ThreeValLogicTag} {α : Type*}
    (f : (logicLanguage tag).Functions 1) (ts : Fin 1 → (logicLanguage tag).Term α)
    (v : α → Fin 3) :
    (Term.func (L := logicLanguage tag) (l := 1) f ts).realize v =
      evalUnarySym tag f.1 ((ts 0).realize v) := rfl

theorem realize_func_binary {tag : ThreeValLogicTag} {α : Type*}
    (f : (logicLanguage tag).Functions 2) (ts : Fin 2 → (logicLanguage tag).Term α)
    (v : α → Fin 3) :
    (Term.func (L := logicLanguage tag) (l := 2) f ts).realize v =
      evalBinarySym tag f.1 ((ts 0).realize v) ((ts 1).realize v) := rfl

/-- Designated truth-value set $D \subseteq \mathrm{Fin}\,3$ for `tag` (`Table 1`). -/
def logicDesignated : ThreeValLogicTag → Set (Fin 3)
  | .lp | .lpImp | .pwk | .sette | .sobocinski | .j3 | .godelDesTwo => desTwo
  | _ => desOne

@[simp] theorem logicDesignated_lukasiewicz : logicDesignated .lukasiewicz = desOne := by rfl
@[simp] theorem logicDesignated_lp : logicDesignated .lp = desTwo := by rfl
@[simp] theorem logicDesignated_lpImp : logicDesignated .lpImp = desTwo := by rfl
@[simp] theorem logicDesignated_bk : logicDesignated .bk = desOne := by rfl
@[simp] theorem logicDesignated_pwk : logicDesignated .pwk = desTwo := by rfl
@[simp] theorem logicDesignated_sette : logicDesignated .sette = desTwo := by rfl
@[simp] theorem logicDesignated_sobocinski : logicDesignated .sobocinski = desTwo := by rfl
@[simp] theorem logicDesignated_j3 : logicDesignated .j3 = desTwo := by rfl
@[simp] theorem logicDesignated_godel : logicDesignated .godel = desOne := by rfl
@[simp] theorem logicDesignated_strongKleene : logicDesignated .strongKleene = desOne := by rfl
@[simp] theorem logicDesignated_post : logicDesignated .post = desOne := by rfl
@[simp] theorem logicDesignated_l7 : logicDesignated .l7 = desOne := by rfl
@[simp] theorem logicDesignated_l8 : logicDesignated .l8 = desOne := by rfl
@[simp] theorem logicDesignated_bkDisjFrag : logicDesignated .bkDisjFrag = desOne := by rfl
@[simp] theorem logicDesignated_lukImpFrag : logicDesignated .lukImpFrag = desOne := by rfl
@[simp] theorem logicDesignated_godelImpFrag : logicDesignated .godelImpFrag = desOne := by rfl
@[simp] theorem logicDesignated_lukNegFrag : logicDesignated .lukNegFrag = desOne := by rfl
@[simp] theorem logicDesignated_godelNegFrag : logicDesignated .godelNegFrag = desOne := by rfl
@[simp] theorem logicDesignated_skNegConjDisj : logicDesignated .skNegConjDisj = desOne := by rfl
@[simp] theorem logicDesignated_kleeImpFrag : logicDesignated .kleeImpFrag = desOne := by rfl
@[simp] theorem logicDesignated_godelDesTwo : logicDesignated .godelDesTwo = desTwo := by rfl

/-- Canonical three-valued logical matrix $\mathbb{M}_{\mathrm{tag}}$ on `Fin 3` (`Table 1`). -/
def logicMatrix (tag : ThreeValLogicTag) : LogicalMatrix (logicLanguage tag) (Fin 3) where
  designated := logicDesignated tag

theorem logicMatrix_def (tag : ThreeValLogicTag) :
    logicMatrix tag = ⟨logicDesignated tag⟩ := by rfl

@[simp, grind =]
theorem logicMatrix_designated (tag : ThreeValLogicTag) :
    (logicMatrix tag).designated = logicDesignated tag := by rfl

/-- Formula constructor for a unary connective `s` in `logicLanguage tag`. -/
@[expose] def mkUnaryTerm {tag : ThreeValLogicTag} {α : Type*} (s : UnarySym)
    (hs : hasUnarySym tag s = true := by decide) (t : (logicLanguage tag).Term α) :
    (logicLanguage tag).Term α :=
  Term.func (L := logicLanguage tag) (l := 1) ⟨s, hs⟩ ![t]

/-- Formula constructor for a binary connective `s` in `logicLanguage tag`. -/
@[expose] def mkBinaryTerm {tag : ThreeValLogicTag} {α : Type*} (s : BinarySym)
    (hs : hasBinarySym tag s = true := by decide)
    (t₁ t₂ : (logicLanguage tag).Term α) : (logicLanguage tag).Term α :=
  Term.func (L := logicLanguage tag) (l := 2) ⟨s, hs⟩ ![t₁, t₂]

@[simp, grind =]
theorem realize_mkUnaryTerm {tag : ThreeValLogicTag} {α : Type*} (s : UnarySym)
    (hs : hasUnarySym tag s = true) (t : (logicLanguage tag).Term α) (v : α → Fin 3) :
    (mkUnaryTerm s hs t).realize v = evalUnarySym tag s (t.realize v) := rfl

@[simp, grind =]
theorem realize_mkBinaryTerm {tag : ThreeValLogicTag} {α : Type*} (s : BinarySym)
    (hs : hasBinarySym tag s = true) (t₁ t₂ : (logicLanguage tag).Term α) (v : α → Fin 3) :
    (mkBinaryTerm s hs t₁ t₂).realize v =
      evalBinarySym tag s (t₁.realize v) (t₂.realize v) := rfl

@[simp, grind =]
theorem subst_mkUnaryTerm {tag : ThreeValLogicTag} {α β : Type*} (s : UnarySym)
    (hs : hasUnarySym tag s = true) (t : (logicLanguage tag).Term α)
    (σ : α → (logicLanguage tag).Term β) :
    (mkUnaryTerm s hs t).subst σ = mkUnaryTerm s hs (t.subst σ) := by
  dsimp only [mkUnaryTerm, Term.subst]
  congr 1; funext i; fin_cases i; rfl

@[simp, grind =]
theorem subst_mkBinaryTerm {tag : ThreeValLogicTag} {α β : Type*} (s : BinarySym)
    (hs : hasBinarySym tag s = true) (t₁ t₂ : (logicLanguage tag).Term α)
    (σ : α → (logicLanguage tag).Term β) :
    (mkBinaryTerm s hs t₁ t₂).subst σ = mkBinaryTerm s hs (t₁.subst σ) (t₂.subst σ) := by
  dsimp only [mkBinaryTerm, Term.subst]
  congr 1; funext i; fin_cases i <;> rfl

end Papers.arxiv_2401_03274
