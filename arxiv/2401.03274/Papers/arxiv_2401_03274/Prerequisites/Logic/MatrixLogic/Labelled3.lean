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

/-!
# Three-Labelled Sequent Calculi and Baaz–Fermüller–Zach Completeness

Three-labelled sequent calculi over arbitrary signatures `L : FirstOrder.Language` and variable
sets `P` (Baaz, Fermüller, and Zach, 1998; Avron, Ben-Naim, and Zamansky, 2013):

1. **Unary separator subformula stability**: `FirstOrder.Language.Term.isSubterm_applyUnary` and
   `FirstOrder.Language.Term.setSubtermClosure_sepSubtermClosure_eq`.
2. **Three-sequents, semantics, rules, and derivations**: `ThreeSequent`, `ThreeSequent.Satisfies`,
   `ThreeSequent.Valid`, `ThreeRuleSchema`, `ThreeRuleSchema.Valid`, `ThreeDeriv`, `ThreeProvable`,
   `ThreeProvableUnbounded`, substitution functoriality, soundness, and `threeCutThree`.
3. **Consequence encoding and trivial matrices**: `encodeSequent3`, `threeLabelledConseq`,
   `encodeSequent3_satisfies_iff`, `encodeSequent3_cut`, `threeLabelledConseq_empty_empty`, and
   `threeLabelledConseq_empty_univ`.
4. **Baaz–Fermüller–Zach calculus**: `baazLogicalRule`, `baazLogicalRule_valid_iff`,
   `baazCalculus`, `baazCalculus_cutFree_analytic_complete`, `baazCalculus_cut_admissible`, and
   `baazCalculus_axiomatizes`.

## Main declarations

- `FirstOrder.Language.Term.isSubterm_applyUnary`,
  `FirstOrder.Language.Term.setSubtermClosure_sepSubtermClosure_eq`.
- `MatrixLogic.valZero`, `MatrixLogic.valHalf`, `MatrixLogic.valOne`, `MatrixLogic.ThreeSequent`,
  `MatrixLogic.ThreeRuleSchema`, `MatrixLogic.ThreeDeriv`, `MatrixLogic.ThreeProvable`,
  `MatrixLogic.ThreeProvableUnbounded`, `MatrixLogic.threeCutThree`.
- `MatrixLogic.encodeSequent3`, `MatrixLogic.threeLabelledConseq`,
  `MatrixLogic.threeLabelledConseq_empty_empty`, `MatrixLogic.threeLabelledConseq_empty_univ`.
- `MatrixLogic.baazLogicalRule`, `MatrixLogic.baazLogicalRule_valid_iff`,
  `MatrixLogic.baazCalculus`, `MatrixLogic.baazCalculus_cutFree_analytic_complete`,
  `MatrixLogic.baazCalculus_cut_admissible`, `MatrixLogic.baazCalculus_axiomatizes`.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language

namespace FirstOrder.Language.Term

section UnarySubterms

variable {L : Language.{u, v}} {α : Type*}

/-- Every subformula of `θ.applyUnary ψ` is either a subformula of `ψ` or `η.applyUnary ψ` for a
subformula `η` of `θ`. -/
theorem isSubterm_applyUnary {θ : L.Term Unit} {ψ ξ : L.Term α}
    (h : ξ.IsSubterm (θ.applyUnary ψ)) :
    ξ.IsSubterm ψ ∨ ∃ η ∈ θ.subtermSet, ξ = η.applyUnary ψ := by
  induction θ with
  | var u => cases u; exact Or.inl (by simpa only [applyUnary_var] using h)
  | func f ts ih =>
    rw [applyUnary_func, isSubterm_func_iff] at h
    rcases h with rfl | ⟨i, hi⟩
    · exact Or.inr ⟨func f ts, self_mem_subtermSet _, rfl⟩
    · exact (ih i hi).elim Or.inl fun ⟨η, hη, hξ⟩ ↦
        Or.inr ⟨η, (isSubterm_func_iff _ _ _).mpr (Or.inr ⟨i, hη⟩), hξ⟩

/-- When every `θ ∈ Θ` has `θ.subtermSet ⊆ insert (var ()) Θ`, `sepSubtermClosure Θ Γ` is closed
under arbitrary subformulas. -/
theorem setSubtermClosure_sepSubtermClosure_eq {Θ : Set (L.Term Unit)} {Γ : Set (L.Term α)}
    (hΘ : ∀ θ ∈ Θ, θ.subtermSet ⊆ insert (var ()) Θ) :
    setSubtermClosure (sepSubtermClosure Θ Γ) = sepSubtermClosure Θ Γ := by
  refine Set.Subset.antisymm (fun ξ hξ ↦ ?_) (subset_setSubtermClosure _)
  rcases mem_setSubtermClosure_iff.mp hξ with ⟨χ, hχ, hsub⟩
  rcases mem_sepSubtermClosure_iff.mp hχ with hχsub | ⟨θ, hθ, ψ, hψ, rfl⟩
  · exact setSubtermClosure_subset_sepSubtermClosure Θ Γ
      (isSubterm_mem_setSubtermClosure hsub hχsub)
  · rcases isSubterm_applyUnary hsub with hξψ | ⟨η, hη, rfl⟩
    · exact setSubtermClosure_subset_sepSubtermClosure Θ Γ
        (isSubterm_mem_setSubtermClosure hξψ hψ)
    · rcases Set.mem_insert_iff.mp (hΘ θ hθ hη) with rfl | hηΘ
      · exact setSubtermClosure_subset_sepSubtermClosure Θ Γ
          (by simpa only [applyUnary_var] using hψ)
      · exact mem_sepSubtermClosure_iff.mpr (Or.inr ⟨η, hηΘ, ψ, hψ, rfl⟩)

/-- Specialization of `setSubtermClosure_sepSubtermClosure_eq` when `∀ θ ∈ Θ, θ.subtermSet ⊆ Θ`. -/
theorem setSubtermClosure_sepSubtermClosure_eq_of_subtermClosed
    {Θ : Set (L.Term Unit)} {Γ : Set (L.Term α)} (hΘ : ∀ θ ∈ Θ, θ.subtermSet ⊆ Θ) :
    setSubtermClosure (sepSubtermClosure Θ Γ) = sepSubtermClosure Θ Γ :=
  setSubtermClosure_sepSubtermClosure_eq fun θ hθ ↦ (hΘ θ hθ).trans (Set.subset_insert _ _)

end UnarySubterms

end FirstOrder.Language.Term

namespace MatrixLogic

/-! ### Three-Valued Labels and Three-Sequents -/

section ThreeSequents

/-- Falsity label $\mathbf{0}$ (`0 : Fin 3`). -/
def valZero : Fin 3 := 0

/-- Indeterminate truth-value label $\mathbf{\frac{1}{2}}$ (`1 : Fin 3`). -/
def valHalf : Fin 3 := 1

/-- Truth label $\mathbf{1}$ (`2 : Fin 3`). -/
def valOne : Fin 3 := 2

@[simp, grind =] theorem valZero_eq : valZero = (0 : Fin 3) := rfl

@[simp, grind =] theorem valHalf_eq : valHalf = (1 : Fin 3) := rfl

@[simp, grind =] theorem valOne_eq : valOne = (2 : Fin 3) := rfl

/-- A 3-sequent $X_0 \mid X_1 \mid X_2$ assigning a finite set of formulas `comp ν` to each label
`ν : Fin 3`. -/
@[ext]
structure ThreeSequent (L : Language.{u, v}) (P : Type w) where
  /-- Formula component indexed by truth-value label `ν : Fin 3`. -/
  comp : Fin 3 → Finset (L.Term P)

variable {L : Language.{u, v}} {P : Type w}

theorem ThreeSequent.ext_mem_iff {X Y : ThreeSequent L P} :
    X = Y ↔ ∀ (ν : Fin 3) (φ : L.Term P), φ ∈ X.comp ν ↔ φ ∈ Y.comp ν :=
  ⟨by rintro rfl _ _; rfl, fun h ↦ by ext ν φ; exact h ν φ⟩

/-- Componentwise inclusion partial order on `ThreeSequent L P`. -/
instance : PartialOrder (ThreeSequent L P) where
  le X Y := ∀ ν : Fin 3, X.comp ν ⊆ Y.comp ν
  le_refl _ _ := Finset.Subset.refl _
  le_trans _ _ _ hXY hYZ ν := (hXY ν).trans (hYZ ν)
  le_antisymm _ _ hXY hYX :=
    ThreeSequent.ext (funext fun ν ↦ Finset.Subset.antisymm (hXY ν) (hYX ν))

theorem ThreeSequent.le_iff {X Y : ThreeSequent L P} :
    X ≤ Y ↔ ∀ ν : Fin 3, X.comp ν ⊆ Y.comp ν := Iff.rfl

/-- Empty 3-sequent `⊥` having `∅` in all three components. -/
instance : OrderBot (ThreeSequent L P) where
  bot := ⟨fun _ ↦ ∅⟩
  bot_le _ _ := Finset.empty_subset _

/-- Empty-collection notation `∅` on `ThreeSequent L P`, coinciding with `⊥`. -/
instance : EmptyCollection (ThreeSequent L P) where emptyCollection := ⊥

@[simp, grind =] theorem ThreeSequent.empty_eq_bot : (∅ : ThreeSequent L P) = ⊥ := rfl

@[simp, grind =] theorem ThreeSequent.comp_bot (ν : Fin 3) :
    (⊥ : ThreeSequent L P).comp ν = ∅ := rfl

/-- Componentwise union semilattice structure on `ThreeSequent L P`. -/
noncomputable instance : SemilatticeSup (ThreeSequent L P) where
  sup X Y := by classical exact ⟨fun ν ↦ X.comp ν ∪ Y.comp ν⟩
  le_sup_left X Y ν _ hφ := by classical exact Finset.mem_union_left _ hφ
  le_sup_right X Y ν _ hφ := by classical exact Finset.mem_union_right _ hφ
  sup_le X Y _ hXZ hYZ ν _ hφ := by
    classical exact (Finset.mem_union.mp hφ).elim (fun h ↦ hXZ ν h) (fun h ↦ hYZ ν h)

@[simp, grind =] theorem ThreeSequent.mem_comp_sup_iff {X Y : ThreeSequent L P} {ν : Fin 3}
    {φ : L.Term P} : φ ∈ (X ⊔ Y).comp ν ↔ φ ∈ X.comp ν ∨ φ ∈ Y.comp ν := by
  classical exact Finset.mem_union

/-- Singleton 3-sequent `{ν : φ}` placing `{φ}` at component `ν` and `∅` elsewhere. -/
def ThreeSequent.singleton (ν : Fin 3) (φ : L.Term P) : ThreeSequent L P where
  comp μ := if μ = ν then {φ} else ∅

theorem ThreeSequent.singleton_def (ν : Fin 3) (φ : L.Term P) :
    ThreeSequent.singleton ν φ = ⟨fun μ ↦ if μ = ν then {φ} else ∅⟩ := rfl

@[simp, grind =] theorem ThreeSequent.mem_comp_singleton_iff {ν μ : Fin 3} {φ ψ : L.Term P} :
    ψ ∈ (ThreeSequent.singleton ν φ).comp μ ↔ μ = ν ∧ ψ = φ := by
  by_cases h : μ = ν <;> simp [singleton, h]

/-- Identity 3-sequent `φ ∣ φ ∣ φ` placing `{φ}` in all three components. -/
def ThreeSequent.idSeq (φ : L.Term P) : ThreeSequent L P where comp _ := {φ}

theorem ThreeSequent.idSeq_def (φ : L.Term P) : ThreeSequent.idSeq φ = ⟨fun _ ↦ {φ}⟩ := rfl

@[simp, grind =] theorem ThreeSequent.comp_idSeq (φ : L.Term P) (ν : Fin 3) :
    (ThreeSequent.idSeq φ).comp ν = {φ} := rfl

/-- Explicit triple constructor `Φ ∣ Ψ ∣ Γ` for a `ThreeSequent`. -/
def ThreeSequent.triple (Φ Ψ Γ : Finset (L.Term P)) : ThreeSequent L P where
  comp | 0 => Φ | 1 => Ψ | 2 => Γ

theorem ThreeSequent.triple_def (Φ Ψ Γ : Finset (L.Term P)) :
    ThreeSequent.triple Φ Ψ Γ = ⟨fun | 0 => Φ | 1 => Ψ | 2 => Γ⟩ := rfl

@[simp, grind =] theorem ThreeSequent.comp_triple_zero (Φ Ψ Γ : Finset (L.Term P)) :
    (ThreeSequent.triple Φ Ψ Γ).comp 0 = Φ := rfl

@[simp, grind =] theorem ThreeSequent.comp_triple_one (Φ Ψ Γ : Finset (L.Term P)) :
    (ThreeSequent.triple Φ Ψ Γ).comp 1 = Ψ := rfl

@[simp, grind =] theorem ThreeSequent.comp_triple_two (Φ Ψ Γ : Finset (L.Term P)) :
    (ThreeSequent.triple Φ Ψ Γ).comp 2 = Γ := rfl

@[simp] theorem ThreeSequent.triple_empty :
    ThreeSequent.triple (∅ : Finset (L.Term P)) ∅ ∅ = ⊥ := by ext ν φ; fin_cases ν <;> rfl

/-- Adjoining a labelled formula `ν : φ` to a 3-sequent `X`. -/
noncomputable def ThreeSequent.insert (X : ThreeSequent L P) (ν : Fin 3) (φ : L.Term P) :
    ThreeSequent L P := X ⊔ ThreeSequent.singleton ν φ

theorem ThreeSequent.insert_eq_sup_singleton (X : ThreeSequent L P) (ν : Fin 3) (φ : L.Term P) :
    X.insert ν φ = X ⊔ ThreeSequent.singleton ν φ := rfl

@[simp, grind =] theorem ThreeSequent.mem_comp_insert_iff {X : ThreeSequent L P} {ν μ : Fin 3}
    {φ ψ : L.Term P} : ψ ∈ (X.insert ν φ).comp μ ↔ (μ = ν ∧ ψ = φ) ∨ ψ ∈ X.comp μ := by
  rw [insert_eq_sup_singleton, mem_comp_sup_iff, mem_comp_singleton_iff, or_comm]

theorem ThreeSequent.le_insert (X : ThreeSequent L P) (ν : Fin 3) (φ : L.Term P) :
    X ≤ X.insert ν φ := le_sup_left

theorem ThreeSequent.insert_mono {X Y : ThreeSequent L P} (h : X ≤ Y) (ν : Fin 3) (φ : L.Term P) :
    X.insert ν φ ≤ Y.insert ν φ := sup_le_sup_right h _

theorem ThreeSequent.insert_of_mem {X : ThreeSequent L P} {ν : Fin 3} {φ : L.Term P}
    (h : φ ∈ X.comp ν) : X.insert ν φ = X := by
  ext μ ψ; simp only [mem_comp_insert_iff]
  exact ⟨fun hm ↦ hm.elim (fun ⟨hμ, hψ⟩ ↦ hμ ▸ hψ ▸ h) id, Or.inr⟩

theorem ThreeSequent.insert_comm (X : ThreeSequent L P) (ν₁ : Fin 3) (φ₁ : L.Term P)
    (ν₂ : Fin 3) (φ₂ : L.Term P) :
    (X.insert ν₁ φ₁).insert ν₂ φ₂ = (X.insert ν₂ φ₂).insert ν₁ φ₁ := by
  simp only [insert_eq_sup_singleton, sup_assoc]; rw [sup_comm (ThreeSequent.singleton ν₁ φ₁)]

theorem ThreeSequent.insert_insert_eq_sup (X : ThreeSequent L P) (ν₁ ν₂ : Fin 3) (φ : L.Term P) :
    (X.insert ν₁ φ).insert ν₂ φ = X.insert ν₁ φ ⊔ X.insert ν₂ φ := by
  ext μ ψ; simp only [mem_comp_insert_iff, mem_comp_sup_iff]; tauto

/-- Finite set of all formulas occurring across all three components of `X`. -/
noncomputable def ThreeSequent.allFormulas (X : ThreeSequent L P) : Finset (L.Term P) := by
  classical exact Finset.univ.biUnion X.comp

@[simp, grind =] theorem ThreeSequent.mem_allFormulas_iff {X : ThreeSequent L P} {φ : L.Term P} :
    φ ∈ X.allFormulas ↔ ∃ ν : Fin 3, φ ∈ X.comp ν := by classical simp [allFormulas]

@[simp] theorem ThreeSequent.allFormulas_bot : (⊥ : ThreeSequent L P).allFormulas = ∅ := by
  ext φ; simp

@[simp] theorem ThreeSequent.allFormulas_singleton (ν : Fin 3) (φ : L.Term P) :
    (ThreeSequent.singleton ν φ).allFormulas = {φ} := by ext ψ; simp

@[simp] theorem ThreeSequent.allFormulas_idSeq (φ : L.Term P) :
    (ThreeSequent.idSeq φ).allFormulas = {φ} := by ext ψ; simp

@[simp] theorem ThreeSequent.coe_allFormulas_sup (X Y : ThreeSequent L P) :
    ((X ⊔ Y).allFormulas : Set (L.Term P)) = ↑X.allFormulas ∪ ↑Y.allFormulas := by
  ext φ; simp [exists_or]

@[simp] theorem ThreeSequent.coe_allFormulas_insert (X : ThreeSequent L P) (ν : Fin 3)
    (φ : L.Term P) :
    ((X.insert ν φ).allFormulas : Set (L.Term P)) = Insert.insert φ ↑X.allFormulas := by
  rw [insert_eq_sup_singleton, coe_allFormulas_sup, allFormulas_singleton, Finset.coe_singleton,
    Set.union_singleton]

theorem ThreeSequent.allFormulas_mono {X Y : ThreeSequent L P} (h : X ≤ Y) :
    X.allFormulas ⊆ Y.allFormulas :=
  fun _ hφ ↦ let ⟨ν, hν⟩ := mem_allFormulas_iff.mp hφ; mem_allFormulas_iff.mpr ⟨ν, h ν hν⟩

/-- Componentwise substitution action on a 3-sequent along `σ : P → L.Term Q`. -/
noncomputable def ThreeSequent.mapSubst {Q : Type*} (X : ThreeSequent L P) (σ : P → L.Term Q) :
    ThreeSequent L Q := by classical exact ⟨fun ν ↦ (X.comp ν).image (fun φ ↦ φ.subst σ)⟩

@[simp, grind =] theorem ThreeSequent.mem_comp_mapSubst_iff {Q : Type*} {X : ThreeSequent L P}
    {σ : P → L.Term Q} {ν : Fin 3} {φ : L.Term Q} :
    φ ∈ (X.mapSubst σ).comp ν ↔ ∃ ψ ∈ X.comp ν, ψ.subst σ = φ := by classical exact Finset.mem_image

@[simp] theorem ThreeSequent.mapSubst_var (X : ThreeSequent L P) : X.mapSubst Term.var = X := by
  ext ν φ; simp

@[simp] theorem ThreeSequent.mapSubst_mapSubst {Q R : Type*} (X : ThreeSequent L P)
    (σ : P → L.Term Q) (τ : Q → L.Term R) :
    (X.mapSubst σ).mapSubst τ = X.mapSubst (fun p ↦ (σ p).subst τ) := by
  ext ν φ; simp only [mem_comp_mapSubst_iff]; constructor
  · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩; exact ⟨ψ, hψ, (Term.subst_subst ψ σ τ).symm⟩
  · rintro ⟨ψ, hψ, rfl⟩; exact ⟨ψ.subst σ, ⟨ψ, hψ, rfl⟩, Term.subst_subst ψ σ τ⟩

@[simp] theorem ThreeSequent.mapSubst_bot {Q : Type*} (σ : P → L.Term Q) :
    (⊥ : ThreeSequent L P).mapSubst σ = ⊥ := by ext ν φ; simp

@[simp] theorem ThreeSequent.mapSubst_singleton {Q : Type*} (ν : Fin 3) (φ : L.Term P)
    (σ : P → L.Term Q) :
    (ThreeSequent.singleton ν φ).mapSubst σ = ThreeSequent.singleton ν (φ.subst σ) := by
  ext μ ψ; simp only [mem_comp_mapSubst_iff, mem_comp_singleton_iff]; constructor
  · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨φ, ⟨rfl, rfl⟩, rfl⟩

@[simp] theorem ThreeSequent.mapSubst_idSeq {Q : Type*} (φ : L.Term P) (σ : P → L.Term Q) :
    (ThreeSequent.idSeq φ).mapSubst σ = ThreeSequent.idSeq (φ.subst σ) := by ext ν ψ; simp [eq_comm]

@[simp] theorem ThreeSequent.mapSubst_sup {Q : Type*} (X Y : ThreeSequent L P) (σ : P → L.Term Q) :
    (X ⊔ Y).mapSubst σ = X.mapSubst σ ⊔ Y.mapSubst σ := by
  ext ν φ; simp only [mem_comp_mapSubst_iff, mem_comp_sup_iff]; aesop

@[simp] theorem ThreeSequent.mapSubst_insert {Q : Type*} (X : ThreeSequent L P) (ν : Fin 3)
    (φ : L.Term P) (σ : P → L.Term Q) :
    (X.insert ν φ).mapSubst σ = (X.mapSubst σ).insert ν (φ.subst σ) := by
  simp only [insert_eq_sup_singleton, mapSubst_sup, mapSubst_singleton]

@[simp] theorem ThreeSequent.coe_allFormulas_mapSubst {Q : Type*} (X : ThreeSequent L P)
    (σ : P → L.Term Q) :
    ((X.mapSubst σ).allFormulas : Set (L.Term Q)) =
      (fun φ : L.Term P ↦ φ.subst σ) '' (X.allFormulas : Set (L.Term P)) := by
  ext φ; simp only [Finset.mem_coe, mem_allFormulas_iff, mem_comp_mapSubst_iff, Set.mem_image]
  constructor
  · rintro ⟨ν, ψ, hψ, rfl⟩; exact ⟨ψ, ⟨ν, hψ⟩, rfl⟩
  · rintro ⟨ψ, ⟨ν, hψ⟩, rfl⟩; exact ⟨ν, ψ, hψ, rfl⟩

end ThreeSequents

/-! ### Semantics of Three-Sequents and Schematic Three-Labelled Rules -/

section SemanticsAndRules

variable {L : Language.{u, v}} {P : Type w}

/-- A valuation `v : P → Fin 3` satisfies `X` when some `φ ∈ X.comp ν` evaluates to `ν`. -/
def ThreeSequent.Satisfies [L.Structure (Fin 3)] (X : ThreeSequent L P) (v : P → Fin 3) : Prop :=
  ∃ (ν : Fin 3) (φ : L.Term P), φ ∈ X.comp ν ∧ φ.realize v = ν

theorem ThreeSequent.satisfies_iff [L.Structure (Fin 3)] (X : ThreeSequent L P) (v : P → Fin 3) :
    X.Satisfies v ↔ ∃ (ν : Fin 3) (φ : L.Term P), φ ∈ X.comp ν ∧ φ.realize v = ν := Iff.rfl

/-- Validity of a 3-sequent `X` across all valuations `v : P → Fin 3`. -/
def ThreeSequent.Valid [L.Structure (Fin 3)] (X : ThreeSequent L P) : Prop :=
  ∀ v : P → Fin 3, X.Satisfies v

theorem ThreeSequent.valid_iff [L.Structure (Fin 3)] (X : ThreeSequent L P) :
    X.Valid ↔ ∀ v : P → Fin 3, X.Satisfies v := Iff.rfl

@[simp] theorem ThreeSequent.not_satisfies_bot [L.Structure (Fin 3)] (v : P → Fin 3) :
    ¬ (⊥ : ThreeSequent L P).Satisfies v := fun ⟨_, φ, hm, _⟩ ↦ Finset.notMem_empty φ hm

@[simp, grind =] theorem ThreeSequent.satisfies_singleton_iff [L.Structure (Fin 3)]
    (ν : Fin 3) (φ : L.Term P) (v : P → Fin 3) :
    (ThreeSequent.singleton ν φ).Satisfies v ↔ φ.realize v = ν := by
  simp only [satisfies_iff, mem_comp_singleton_iff]
  exact ⟨fun ⟨_, _, ⟨rfl, rfl⟩, h⟩ ↦ h, fun h ↦ ⟨ν, φ, ⟨rfl, rfl⟩, h⟩⟩

@[simp] theorem ThreeSequent.satisfies_idSeq [L.Structure (Fin 3)] (φ : L.Term P)
    (v : P → Fin 3) : (ThreeSequent.idSeq φ).Satisfies v :=
  ⟨φ.realize v, φ, Finset.mem_singleton_self φ, rfl⟩

theorem ThreeSequent.valid_idSeq [L.Structure (Fin 3)] (φ : L.Term P) :
    (ThreeSequent.idSeq φ).Valid := satisfies_idSeq φ

@[simp, grind =] theorem ThreeSequent.satisfies_sup_iff [L.Structure (Fin 3)]
    (X Y : ThreeSequent L P) (v : P → Fin 3) :
    (X ⊔ Y).Satisfies v ↔ X.Satisfies v ∨ Y.Satisfies v := by
  simp only [satisfies_iff, mem_comp_sup_iff]; aesop

@[simp, grind =] theorem ThreeSequent.satisfies_insert_iff [L.Structure (Fin 3)]
    (X : ThreeSequent L P) (ν : Fin 3) (φ : L.Term P) (v : P → Fin 3) :
    (X.insert ν φ).Satisfies v ↔ φ.realize v = ν ∨ X.Satisfies v := by
  rw [insert_eq_sup_singleton, satisfies_sup_iff, satisfies_singleton_iff, or_comm]

@[simp, grind =] theorem ThreeSequent.satisfies_mapSubst_iff {Q : Type*} [L.Structure (Fin 3)]
    (X : ThreeSequent L P) (σ : P → L.Term Q) (v : Q → Fin 3) :
    (X.mapSubst σ).Satisfies v ↔ X.Satisfies (fun p ↦ (σ p).realize v) := by
  simp only [satisfies_iff, mem_comp_mapSubst_iff]
  exact ⟨fun ⟨ν, _, ⟨ψ, hψ, rfl⟩, hv⟩ ↦ ⟨ν, ψ, hψ, by simpa only [Term.realize_subst] using hv⟩,
    fun ⟨ν, ψ, hψ, hv⟩ ↦ ⟨ν, ψ.subst σ, ⟨ψ, hψ, rfl⟩, by simpa only [Term.realize_subst] using hv⟩⟩

theorem ThreeSequent.Satisfies.mono [L.Structure (Fin 3)] {X Y : ThreeSequent L P} (h : X ≤ Y)
    {v : P → Fin 3} (hv : X.Satisfies v) : Y.Satisfies v :=
  let ⟨ν, φ, hφ, hval⟩ := hv; ⟨ν, φ, h ν hφ, hval⟩

theorem ThreeSequent.Valid.mono [L.Structure (Fin 3)] {X Y : ThreeSequent L P} (h : X ≤ Y)
    (hX : X.Valid) : Y.Valid := fun v ↦ (hX v).mono h

/-- Semantic soundness of two-premise cut at distinct labels `ν₁ ≠ ν₂`. -/
theorem ThreeSequent.Valid.cut [L.Structure (Fin 3)] {X : ThreeSequent L P} {ν₁ ν₂ : Fin 3}
    (hne : ν₁ ≠ ν₂) {φ : L.Term P}
    (h₁ : (X.insert ν₁ φ).Valid) (h₂ : (X.insert ν₂ φ).Valid) : X.Valid := fun v ↦
  ((satisfies_insert_iff X ν₁ φ v).mp (h₁ v)).elim
    (fun hv₁ ↦ ((satisfies_insert_iff X ν₂ φ v).mp (h₂ v)).elim
      (fun hv₂ ↦ False.elim (hne (hv₁.symm.trans hv₂))) id) id

/-- A schematic 3-labelled rule with finitely many premise 3-sequents and a conclusion 3-sequent. -/
@[ext]
structure ThreeRuleSchema (L : Language.{u, v}) (P : Type w) where
  /-- Finite set of active premise 3-sequents. -/
  premises : Finset (ThreeSequent L P)
  /-- Active conclusion 3-sequent. -/
  conclusion : ThreeSequent L P

/-- Semantic validity of a schematic 3-labelled rule `r` in an `L`-algebra on `Fin 3`. -/
def ThreeRuleSchema.Valid [L.Structure (Fin 3)] (r : ThreeRuleSchema L P) : Prop :=
  ∀ v : P → Fin 3, (∀ Y ∈ r.premises, Y.Satisfies v) → r.conclusion.Satisfies v

theorem ThreeRuleSchema.valid_iff [L.Structure (Fin 3)] (r : ThreeRuleSchema L P) :
    r.Valid ↔ ∀ v : P → Fin 3, (∀ Y ∈ r.premises, Y.Satisfies v) → r.conclusion.Satisfies v :=
  Iff.rfl

/-- Validity of `r` transfers to arbitrary context-extended substitution instances. -/
theorem ThreeRuleSchema.Valid.satisfies_context_mapSubst [L.Structure (Fin 3)]
    {r : ThreeRuleSchema L P} (hr : r.Valid) (ctx : ThreeSequent L P) (σ : P → L.Term P)
    {v : P → Fin 3} (hprem : ∀ Y ∈ r.premises, (ctx ⊔ Y.mapSubst σ).Satisfies v) :
    (ctx ⊔ r.conclusion.mapSubst σ).Satisfies v := by
  rw [ThreeSequent.satisfies_sup_iff]
  by_cases hctx : ctx.Satisfies v
  · exact Or.inl hctx
  · refine Or.inr ((ThreeSequent.satisfies_mapSubst_iff _ σ v).mpr (hr _ fun Y hY ↦ ?_))
    exact (ThreeSequent.satisfies_mapSubst_iff Y σ v).mp
      (((ThreeSequent.satisfies_sup_iff ctx (Y.mapSubst σ) v).mp (hprem Y hY)).resolve_left hctx)

end SemanticsAndRules

/-! ### Three-Labelled Derivations, Structural Operations, and Three-Way Cut -/

section Derivations

variable {L : Language.{u, v}} {P : Type w}

/-- Derivation trees in a 3-labelled sequent calculus generated by schematic rules `R`,
optional `Cut` (`allowCut : Bool`), and active formula bound `S : Set (L.Term P)`. -/
inductive ThreeDeriv (R : Set (ThreeRuleSchema L P)) (allowCut : Bool) (S : Set (L.Term P)) :
    ThreeSequent L P → Type (max u w) where
  /-- Identity axiom `Id_φ` deriving `φ ∣ φ ∣ φ` for `φ ∈ S`. -/
  | id {φ : L.Term P} : φ ∈ S → ThreeDeriv R allowCut S (ThreeSequent.idSeq φ)
  /-- Weakening `W_ν` adjoining `φ ∈ S` to component `ν`. -/
  | weaken {X : ThreeSequent L P} (ν : Fin 3) {φ : L.Term P} :
      φ ∈ S → ThreeDeriv R allowCut S X → ThreeDeriv R allowCut S (X.insert ν φ)
  /-- Two-premise cut `Cut_{ν₁, ν₂}` (`ν₁ ≠ ν₂`) when `allowCut = true` and `φ ∈ S`. -/
  | cut {X : ThreeSequent L P} (ν₁ ν₂ : Fin 3) (hneq : ν₁ ≠ ν₂) {φ : L.Term P} :
      allowCut = true → φ ∈ S →
      ThreeDeriv R allowCut S (X.insert ν₁ φ) →
      ThreeDeriv R allowCut S (X.insert ν₂ φ) →
      ThreeDeriv R allowCut S X
  /-- Context-extended schematic rule step along substitution `σ : P → L.Term P`. -/
  | rule {ctx : ThreeSequent L P} (r : ThreeRuleSchema L P) (σ : P → L.Term P) :
      r ∈ R →
      (↑(r.conclusion.mapSubst σ).allFormulas : Set (L.Term P)) ⊆ S →
      (∀ Y ∈ r.premises, (↑(Y.mapSubst σ).allFormulas : Set (L.Term P)) ⊆ S) →
      (∀ Y ∈ r.premises, ThreeDeriv R allowCut S (ctx ⊔ Y.mapSubst σ)) →
      ThreeDeriv R allowCut S (ctx ⊔ r.conclusion.mapSubst σ)

/-- Bounded provability of `X` in `R` with cut flag `allowCut` and formula bound `S`. -/
def ThreeProvable (R : Set (ThreeRuleSchema L P)) (allowCut : Bool) (S : Set (L.Term P))
    (X : ThreeSequent L P) : Prop := Nonempty (ThreeDeriv R allowCut S X)

@[simp, grind =] theorem threeProvable_iff (R : Set (ThreeRuleSchema L P)) (allowCut : Bool)
    (S : Set (L.Term P)) (X : ThreeSequent L P) :
    ThreeProvable R allowCut S X ↔ Nonempty (ThreeDeriv R allowCut S X) := Iff.rfl

/-- Unbounded provability of `X` in `R` (`S = Set.univ`). -/
def ThreeProvableUnbounded (R : Set (ThreeRuleSchema L P)) (allowCut : Bool)
    (X : ThreeSequent L P) : Prop := ThreeProvable R allowCut Set.univ X

@[simp, grind =] theorem threeProvableUnbounded_iff (R : Set (ThreeRuleSchema L P))
    (allowCut : Bool) (X : ThreeSequent L P) :
    ThreeProvableUnbounded R allowCut X ↔ ThreeProvable R allowCut Set.univ X := Iff.rfl

/-- Monotonicity of `ThreeDeriv` in the rule set `R`. -/
noncomputable def ThreeDeriv.monoRules {R₁ R₂ : Set (ThreeRuleSchema L P)} {allowCut : Bool}
    {S : Set (L.Term P)} (hR : R₁ ⊆ R₂) {X : ThreeSequent L P} :
    ThreeDeriv R₁ allowCut S X → ThreeDeriv R₂ allowCut S X
  | .id hφ => .id hφ
  | .weaken ν hφ d => .weaken ν hφ (d.monoRules hR)
  | .cut ν₁ ν₂ hne hc hφ d₁ d₂ => .cut ν₁ ν₂ hne hc hφ (d₁.monoRules hR) (d₂.monoRules hR)
  | .rule r σ hr hconc hprem ch =>
      .rule r σ (hR hr) hconc hprem fun Y hY ↦ (ch Y hY).monoRules hR

/-- Monotonicity of `ThreeDeriv` in the cut flag `allowCut`. -/
noncomputable def ThreeDeriv.monoCut {R : Set (ThreeRuleSchema L P)} {allowCut₁ allowCut₂ : Bool}
    {S : Set (L.Term P)} (hcut : allowCut₁ = true → allowCut₂ = true) {X : ThreeSequent L P} :
    ThreeDeriv R allowCut₁ S X → ThreeDeriv R allowCut₂ S X
  | .id hφ => .id hφ
  | .weaken ν hφ d => .weaken ν hφ (d.monoCut hcut)
  | .cut ν₁ ν₂ hne hc hφ d₁ d₂ => .cut ν₁ ν₂ hne (hcut hc) hφ (d₁.monoCut hcut) (d₂.monoCut hcut)
  | .rule r σ hr hconc hprem ch =>
      .rule r σ hr hconc hprem fun Y hY ↦ (ch Y hY).monoCut hcut

/-- Monotonicity of `ThreeDeriv` in the formula bound `S`. -/
noncomputable def ThreeDeriv.monoBound {R : Set (ThreeRuleSchema L P)} {allowCut : Bool}
    {S₁ S₂ : Set (L.Term P)} (hS : S₁ ⊆ S₂) {X : ThreeSequent L P} :
    ThreeDeriv R allowCut S₁ X → ThreeDeriv R allowCut S₂ X
  | .id hφ => .id (hS hφ)
  | .weaken ν hφ d => .weaken ν (hS hφ) (d.monoBound hS)
  | .cut ν₁ ν₂ hne hc hφ d₁ d₂ => .cut ν₁ ν₂ hne hc (hS hφ) (d₁.monoBound hS) (d₂.monoBound hS)
  | .rule r σ hr hconc hprem ch =>
      .rule r σ hr (hconc.trans hS) (fun Y hY ↦ (hprem Y hY).trans hS)
        fun Y hY ↦ (ch Y hY).monoBound hS

theorem ThreeProvable.monoRules {R₁ R₂ : Set (ThreeRuleSchema L P)} {allowCut : Bool}
    {S : Set (L.Term P)} {X : ThreeSequent L P} (hR : R₁ ⊆ R₂)
    (h : ThreeProvable R₁ allowCut S X) : ThreeProvable R₂ allowCut S X :=
  let ⟨d⟩ := h; ⟨d.monoRules hR⟩

theorem ThreeProvable.monoCut {R : Set (ThreeRuleSchema L P)} {allowCut₁ allowCut₂ : Bool}
    {S : Set (L.Term P)} {X : ThreeSequent L P} (hcut : allowCut₁ = true → allowCut₂ = true)
    (h : ThreeProvable R allowCut₁ S X) : ThreeProvable R allowCut₂ S X :=
  let ⟨d⟩ := h; ⟨d.monoCut hcut⟩

theorem ThreeProvable.ofCutFree {R : Set (ThreeRuleSchema L P)} {allowCut : Bool}
    {S : Set (L.Term P)} {X : ThreeSequent L P}
    (h : ThreeProvable R false S X) : ThreeProvable R allowCut S X :=
  h.monoCut fun hc ↦ Bool.noConfusion hc

theorem ThreeProvable.monoBound {R : Set (ThreeRuleSchema L P)} {allowCut : Bool}
    {S₁ S₂ : Set (L.Term P)} {X : ThreeSequent L P} (hS : S₁ ⊆ S₂)
    (h : ThreeProvable R allowCut S₁ X) : ThreeProvable R allowCut S₂ X :=
  let ⟨d⟩ := h; ⟨d.monoBound hS⟩

/-- Iterated weakening adjoining a list of labelled formulas `(ν, φ)` (all with `φ ∈ S`). -/
noncomputable def ThreeDeriv.weakenPairs {R : Set (ThreeRuleSchema L P)} {allowCut : Bool}
    {S : Set (L.Term P)} :
    (l : List (Fin 3 × L.Term P)) → (∀ p ∈ l, p.2 ∈ S) →
      ∀ {X : ThreeSequent L P}, ThreeDeriv R allowCut S X →
        ThreeDeriv R allowCut S (l.foldr (fun p Z ↦ Z.insert p.1 p.2) X)
  | [], _, _, d => d
  | p :: l, hl, _, d =>
      .weaken p.1 (hl p List.mem_cons_self)
        (weakenPairs l (fun q hq ↦ hl q (List.mem_cons_of_mem p hq)) d)

/-- Multi-formula weakening of `ThreeDeriv` when `X ≤ Y` and `↑Y.allFormulas ⊆ S`. -/
noncomputable def ThreeDeriv.weakenSequent {R : Set (ThreeRuleSchema L P)} {allowCut : Bool}
    {S : Set (L.Term P)} {X Y : ThreeSequent L P} (hle : X ≤ Y)
    (hYS : (↑Y.allFormulas : Set (L.Term P)) ⊆ S) (d : ThreeDeriv R allowCut S X) :
    ThreeDeriv R allowCut S Y := by
  classical
  let pairs := ((Finset.univ : Finset (Fin 3)) ×ˢ Y.allFormulas).filter fun p ↦ p.2 ∈ Y.comp p.1
  have hfold : ∀ (l : List (Fin 3 × L.Term P)) (μ : Fin 3) (ψ : L.Term P),
      ψ ∈ (l.foldr (fun p Z ↦ Z.insert p.1 p.2) X).comp μ ↔ (μ, ψ) ∈ l ∨ ψ ∈ X.comp μ := by
    intro l μ ψ; induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.foldr_cons, ThreeSequent.mem_comp_insert_iff, ih, List.mem_cons, Prod.ext_iff]
      tauto
  have hpS : ∀ p ∈ pairs.toList, p.2 ∈ S := fun p hp ↦
    hYS (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1).2
  have heq : pairs.toList.foldr (fun p Z ↦ Z.insert p.1 p.2) X = Y := by
    ext μ ψ
    simp only [hfold, Finset.mem_toList, pairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, ThreeSequent.mem_allFormulas_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun hX ↦ hle μ hX), fun hY ↦ Or.inl ⟨⟨μ, hY⟩, hY⟩⟩
  exact heq ▸ ThreeDeriv.weakenPairs pairs.toList hpS d

theorem ThreeProvable.weakenSequent {R : Set (ThreeRuleSchema L P)} {allowCut : Bool}
    {S : Set (L.Term P)} {X Y : ThreeSequent L P} (hle : X ≤ Y)
    (hYS : (↑Y.allFormulas : Set (L.Term P)) ⊆ S) (h : ThreeProvable R allowCut S X) :
    ThreeProvable R allowCut S Y := let ⟨d⟩ := h; ⟨d.weakenSequent hle hYS⟩

theorem ThreeProvableUnbounded.weakenSequent {R : Set (ThreeRuleSchema L P)} {allowCut : Bool}
    {X Y : ThreeSequent L P} (hle : X ≤ Y) (h : ThreeProvableUnbounded R allowCut X) :
    ThreeProvableUnbounded R allowCut Y := ThreeProvable.weakenSequent hle (Set.subset_univ _) h

/-- Substitution functoriality for `ThreeDeriv`. -/
noncomputable def ThreeDeriv.subst {R : Set (ThreeRuleSchema L P)} {allowCut : Bool}
    {S : Set (L.Term P)} (τ : P → L.Term P) {X : ThreeSequent L P} :
    ThreeDeriv R allowCut S X →
      ThreeDeriv R allowCut ((fun φ ↦ φ.subst τ) '' S) (X.mapSubst τ)
  | .id hφ => ThreeSequent.mapSubst_idSeq _ τ ▸ ThreeDeriv.id ⟨_, hφ, rfl⟩
  | .weaken ν hφ d =>
      ThreeSequent.mapSubst_insert _ ν _ τ ▸ ThreeDeriv.weaken ν ⟨_, hφ, rfl⟩ (d.subst τ)
  | .cut ν₁ ν₂ hne hc hφ d₁ d₂ =>
      ThreeDeriv.cut ν₁ ν₂ hne hc ⟨_, hφ, rfl⟩
        (ThreeSequent.mapSubst_insert _ ν₁ _ τ ▸ d₁.subst τ)
        (ThreeSequent.mapSubst_insert _ ν₂ _ τ ▸ d₂.subst τ)
  | .rule (ctx := ctx) r σ hr hconc hprem ch => by
      let σ' : P → L.Term P := fun p ↦ (σ p).subst τ
      have hconc' : (↑(r.conclusion.mapSubst σ').allFormulas : Set (L.Term P)) ⊆
          (fun φ ↦ φ.subst τ) '' S := by
        rw [← ThreeSequent.mapSubst_mapSubst, ThreeSequent.coe_allFormulas_mapSubst]
        exact Set.image_mono hconc
      have hprem' : ∀ Y ∈ r.premises,
          (↑(Y.mapSubst σ').allFormulas : Set (L.Term P)) ⊆ (fun φ ↦ φ.subst τ) '' S := by
        intro Y hY; rw [← ThreeSequent.mapSubst_mapSubst, ThreeSequent.coe_allFormulas_mapSubst]
        exact Set.image_mono (hprem Y hY)
      have d_rule : ThreeDeriv R allowCut ((fun φ ↦ φ.subst τ) '' S)
          (ctx.mapSubst τ ⊔ r.conclusion.mapSubst σ') :=
        ThreeDeriv.rule (ctx := ctx.mapSubst τ) r σ' hr hconc' hprem' fun Y hY ↦ by
          have hYeq : (ctx ⊔ Y.mapSubst σ).mapSubst τ = ctx.mapSubst τ ⊔ Y.mapSubst σ' := by
            rw [ThreeSequent.mapSubst_sup, ThreeSequent.mapSubst_mapSubst]
          exact hYeq ▸ (ch Y hY).subst τ
      have hceq : (ctx ⊔ r.conclusion.mapSubst σ).mapSubst τ =
          ctx.mapSubst τ ⊔ r.conclusion.mapSubst σ' := by
        rw [ThreeSequent.mapSubst_sup, ThreeSequent.mapSubst_mapSubst]
      exact hceq.symm ▸ d_rule

theorem ThreeProvable.subst {R : Set (ThreeRuleSchema L P)} {allowCut : Bool}
    {S : Set (L.Term P)} {X : ThreeSequent L P} (τ : P → L.Term P)
    (h : ThreeProvable R allowCut S X) :
    ThreeProvable R allowCut ((fun φ ↦ φ.subst τ) '' S) (X.mapSubst τ) :=
  let ⟨d⟩ := h; ⟨d.subst τ⟩

theorem ThreeProvableUnbounded.subst {R : Set (ThreeRuleSchema L P)} {allowCut : Bool}
    {X : ThreeSequent L P} (τ : P → L.Term P) (h : ThreeProvableUnbounded R allowCut X) :
    ThreeProvableUnbounded R allowCut (X.mapSubst τ) :=
  (ThreeProvable.subst τ h).monoBound (Set.subset_univ _)

/-- Three-way cut combinator on `ThreeDeriv` via `Cut_{1,2}`, `Cut_{0,2}`, and `Cut_{0,1}`. -/
noncomputable def ThreeDeriv.cutThree {R : Set (ThreeRuleSchema L P)} {S : Set (L.Term P)}
    {X : ThreeSequent L P} {φ : L.Term P} (hφ : φ ∈ S)
    (d01 : ThreeDeriv R true S (X.insert 0 φ ⊔ X.insert 1 φ))
    (d02 : ThreeDeriv R true S (X.insert 0 φ ⊔ X.insert 2 φ))
    (d12 : ThreeDeriv R true S (X.insert 1 φ ⊔ X.insert 2 φ)) :
    ThreeDeriv R true S X := by
  have d0 : ThreeDeriv R true S (X.insert 0 φ) :=
    ThreeDeriv.cut 1 2 (by decide) rfl hφ
      ((ThreeSequent.insert_insert_eq_sup X 0 1 φ).symm ▸ d01)
      ((ThreeSequent.insert_insert_eq_sup X 0 2 φ).symm ▸ d02)
  have heq10 : (X.insert 1 φ).insert 0 φ = X.insert 0 φ ⊔ X.insert 1 φ := by
    rw [ThreeSequent.insert_comm, ThreeSequent.insert_insert_eq_sup]
  have d1 : ThreeDeriv R true S (X.insert 1 φ) :=
    ThreeDeriv.cut 0 2 (by decide) rfl hφ (heq10.symm ▸ d01)
      ((ThreeSequent.insert_insert_eq_sup X 1 2 φ).symm ▸ d12)
  exact ThreeDeriv.cut 0 1 (by decide) rfl hφ d0 d1

/-- Three-way cut lemma on `ThreeProvable`: derives `X` from `X.insert 0 φ ⊔ X.insert 1 φ`,
`X.insert 0 φ ⊔ X.insert 2 φ`, and `X.insert 1 φ ⊔ X.insert 2 φ` with `φ ∈ S`. -/
theorem threeCutThree {R : Set (ThreeRuleSchema L P)} {S : Set (L.Term P)}
    {X : ThreeSequent L P} {φ : L.Term P} (hφ : φ ∈ S)
    (h01 : ThreeProvable R true S (X.insert 0 φ ⊔ X.insert 1 φ))
    (h02 : ThreeProvable R true S (X.insert 0 φ ⊔ X.insert 2 φ))
    (h12 : ThreeProvable R true S (X.insert 1 φ ⊔ X.insert 2 φ)) :
    ThreeProvable R true S X :=
  let ⟨d01⟩ := h01; let ⟨d02⟩ := h02; let ⟨d12⟩ := h12; ⟨ThreeDeriv.cutThree hφ d01 d02 d12⟩

/-- Soundness of `ThreeDeriv` with respect to any `L`-algebra on `Fin 3` validating `R`. -/
theorem ThreeDeriv.sound [L.Structure (Fin 3)] {R : Set (ThreeRuleSchema L P)}
    (hsound : ∀ r ∈ R, r.Valid) {allowCut : Bool} {S : Set (L.Term P)} {X : ThreeSequent L P}
    (d : ThreeDeriv R allowCut S X) : X.Valid := by
  induction d with
  | id _ => exact ThreeSequent.valid_idSeq _
  | weaken ν _ _ ih => exact ih.mono (ThreeSequent.le_insert _ ν _)
  | cut ν₁ ν₂ hne _ _ _ _ ih₁ ih₂ => exact ThreeSequent.Valid.cut hne ih₁ ih₂
  | rule r σ hr _ _ _ ih =>
    exact fun v ↦ (hsound r hr).satisfies_context_mapSubst _ σ fun Y hY ↦ ih Y hY v

theorem ThreeProvable.sound [L.Structure (Fin 3)] {R : Set (ThreeRuleSchema L P)}
    (hsound : ∀ r ∈ R, r.Valid) {allowCut : Bool} {S : Set (L.Term P)} {X : ThreeSequent L P}
    (h : ThreeProvable R allowCut S X) : X.Valid := let ⟨d⟩ := h; d.sound hsound

end Derivations

/-! ### Encoding of Set-Set Consequence Relations and Trivial Matrix Adequacy -/

section ConsequenceEncoding

variable {L : Language.{u, v}} {P : Type w}

/-- Encoding of a finite $\textsc{Set-Set}$ consecution `(Γ, Δ)` relative to designated set `D`. -/
noncomputable def encodeSequent3 (D : Set (Fin 3)) (Γ Δ : Finset (L.Term P)) :
    ThreeSequent L P := by classical exact ⟨fun ν ↦ if ν ∈ D then Δ else Γ⟩

theorem comp_encodeSequent3_of_mem {D : Set (Fin 3)} {Γ Δ : Finset (L.Term P)} {ν : Fin 3}
    (h : ν ∈ D) : (encodeSequent3 D Γ Δ).comp ν = Δ := by classical simp [encodeSequent3, h]

theorem comp_encodeSequent3_of_notMem {D : Set (Fin 3)} {Γ Δ : Finset (L.Term P)} {ν : Fin 3}
    (h : ν ∉ D) : (encodeSequent3 D Γ Δ).comp ν = Γ := by classical simp [encodeSequent3, h]

@[simp, grind =] theorem mem_comp_encodeSequent3_iff {D : Set (Fin 3)} {Γ Δ : Finset (L.Term P)}
    {ν : Fin 3} {φ : L.Term P} :
    φ ∈ (encodeSequent3 D Γ Δ).comp ν ↔ (ν ∈ D ∧ φ ∈ Δ) ∨ (ν ∉ D ∧ φ ∈ Γ) := by
  by_cases h : ν ∈ D
  · rw [comp_encodeSequent3_of_mem h]; simp [h]
  · rw [comp_encodeSequent3_of_notMem h]; simp [h]

@[simp] theorem encodeSequent3_empty_empty (D : Set (Fin 3)) :
    encodeSequent3 D (∅ : Finset (L.Term P)) ∅ = ⊥ := by ext ν φ; simp

@[simp] theorem encodeSequent3_singleton_self (D : Set (Fin 3)) (φ : L.Term P) :
    encodeSequent3 D {φ} {φ} = ThreeSequent.idSeq φ := by
  ext ν ψ; by_cases h : ν ∈ D <;> simp [h]

@[simp] theorem encodeSequent3_singleton_two (Γ Δ : Finset (L.Term P)) :
    encodeSequent3 {(2 : Fin 3)} Γ Δ = ThreeSequent.triple Γ Γ Δ := by
  ext ν φ; fin_cases ν <;> simp

@[simp] theorem encodeSequent3_pair_one_two (Γ Δ : Finset (L.Term P)) :
    encodeSequent3 {(1 : Fin 3), 2} Γ Δ = ThreeSequent.triple Γ Δ Δ := by
  ext ν φ; fin_cases ν <;> simp

theorem encodeSequent3_mono {D : Set (Fin 3)} {Γ₁ Γ₂ Δ₁ Δ₂ : Finset (L.Term P)}
    (hΓ : Γ₁ ⊆ Γ₂) (hΔ : Δ₁ ⊆ Δ₂) : encodeSequent3 D Γ₁ Δ₁ ≤ encodeSequent3 D Γ₂ Δ₂ :=
  fun _ _ hφ ↦ (mem_comp_encodeSequent3_iff.mp hφ).elim
    (fun ⟨hD, hm⟩ ↦ mem_comp_encodeSequent3_iff.mpr (Or.inl ⟨hD, hΔ hm⟩))
    (fun ⟨hnD, hm⟩ ↦ mem_comp_encodeSequent3_iff.mpr (Or.inr ⟨hnD, hΓ hm⟩))

theorem coe_allFormulas_encodeSequent3_subset (D : Set (Fin 3)) (Γ Δ : Finset (L.Term P)) :
    ((encodeSequent3 D Γ Δ).allFormulas : Set (L.Term P)) ⊆ ↑Γ ∪ ↑Δ := fun _ hφ ↦
  let ⟨_, hν⟩ := ThreeSequent.mem_allFormulas_iff.mp (Finset.mem_coe.mp hφ)
  (mem_comp_encodeSequent3_iff.mp hν).elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2)

/-- Valuation satisfaction of `encodeSequent3 D Γ Δ` coincides with absence of a matrix
countermodel for `(Γ, Δ)` relative to `D`. -/
@[simp, grind =] theorem encodeSequent3_satisfies_iff [L.Structure (Fin 3)] (D : Set (Fin 3))
    (Γ Δ : Finset (L.Term P)) (v : P → Fin 3) :
    (encodeSequent3 D Γ Δ).Satisfies v ↔
      ((∀ γ ∈ Γ, γ.realize v ∈ D) → ∃ δ ∈ Δ, δ.realize v ∈ D) := by
  rw [ThreeSequent.satisfies_iff]; constructor
  · rintro ⟨ν, φ, hmem, hval⟩ hvΓ
    exact (mem_comp_encodeSequent3_iff.mp hmem).elim (fun ⟨hD, hφΔ⟩ ↦ ⟨φ, hφΔ, hval ▸ hD⟩)
      fun ⟨hnD, hφΓ⟩ ↦ False.elim (hnD (hval ▸ hvΓ φ hφΓ))
  · intro h; by_cases hvΓ : ∀ γ ∈ Γ, γ.realize v ∈ D
    · obtain ⟨δ, hδΔ, hδD⟩ := h hvΓ
      exact ⟨δ.realize v, δ, mem_comp_encodeSequent3_iff.mpr (Or.inl ⟨hδD, hδΔ⟩), rfl⟩
    · push Not at hvΓ; obtain ⟨γ, hγΓ, hγnD⟩ := hvΓ
      exact ⟨γ.realize v, γ, mem_comp_encodeSequent3_iff.mpr (Or.inr ⟨hγnD, hγΓ⟩), rfl⟩

/-- Validity of `encodeSequent3 M.designated Γ Δ` is equivalent to `M.setSetRel P ↑Γ ↑Δ`. -/
@[simp, grind =] theorem encodeSequent3_valid_iff_setSetRel [L.Structure (Fin 3)]
    (M : LogicalMatrix L (Fin 3)) (Γ Δ : Finset (L.Term P)) :
    (encodeSequent3 M.designated Γ Δ).Valid ↔ M.setSetRel P ↑Γ ↑Δ := by
  simp only [ThreeSequent.valid_iff, encodeSequent3_satisfies_iff, LogicalMatrix.setSetRel_iff,
    Finset.mem_coe]

/-- Single-formula bounded Cut across `encodeSequent3 D`. -/
theorem encodeSequent3_cut {R : Set (ThreeRuleSchema L P)} {S : Set (L.Term P)}
    (D : Set (Fin 3)) {X : ThreeSequent L P} {φ : L.Term P}
    (hφ : φ ∈ S) (hXS : (↑X.allFormulas : Set (L.Term P)) ⊆ S)
    (hL : ThreeProvable R true S (X ⊔ encodeSequent3 D {φ} ∅))
    (hR : ThreeProvable R true S (X ⊔ encodeSequent3 D ∅ {φ})) :
    ThreeProvable R true S X := by
  have hpair : ∀ (ν₁ ν₂ ν₃ : Fin 3), (∀ μ : Fin 3, μ = ν₁ ∨ μ = ν₂ ∨ μ = ν₃) →
      ThreeProvable R true S (X.insert ν₁ φ ⊔ X.insert ν₂ φ) := by
    intro ν₁ ν₂ ν₃ hcover
    have hYS : (↑(X.insert ν₁ φ ⊔ X.insert ν₂ φ).allFormulas : Set (L.Term P)) ⊆ S := by
      simp only [ThreeSequent.coe_allFormulas_sup, ThreeSequent.coe_allFormulas_insert]
      exact Set.union_subset (Set.insert_subset hφ hXS) (Set.insert_subset hφ hXS)
    by_cases hν₃ : ν₃ ∈ D
    · refine hL.weakenSequent (fun μ ψ hψ ↦ ?_) hYS
      simp only [ThreeSequent.mem_comp_sup_iff, ThreeSequent.mem_comp_insert_iff,
        mem_comp_encodeSequent3_iff, Finset.mem_singleton, Finset.notMem_empty, and_false,
        false_or] at hψ ⊢
      exact hψ.elim (Or.inl ∘ Or.inr) fun ⟨hnD, h⟩ ↦ (hcover μ).elim
        (fun h1 ↦ Or.inl (Or.inl ⟨h1, h⟩))
        fun h23 ↦ h23.elim (fun h2 ↦ Or.inr (Or.inl ⟨h2, h⟩)) fun h3 ↦ False.elim (hnD (h3 ▸ hν₃))
    · refine hR.weakenSequent (fun μ ψ hψ ↦ ?_) hYS
      simp only [ThreeSequent.mem_comp_sup_iff, ThreeSequent.mem_comp_insert_iff,
        mem_comp_encodeSequent3_iff, Finset.mem_singleton, Finset.notMem_empty, and_false,
        or_false] at hψ ⊢
      exact hψ.elim (Or.inl ∘ Or.inr) fun ⟨hD, h⟩ ↦ (hcover μ).elim
        (fun h1 ↦ Or.inl (Or.inl ⟨h1, h⟩))
        fun h23 ↦ h23.elim (fun h2 ↦ Or.inr (Or.inl ⟨h2, h⟩)) fun h3 ↦ False.elim (hν₃ (h3 ▸ hD))
  exact threeCutThree hφ
    (hpair 0 1 2 fun μ ↦ by fin_cases μ <;> decide)
    (hpair 0 2 1 fun μ ↦ by fin_cases μ <;> decide)
    (hpair 1 2 0 fun μ ↦ by fin_cases μ <;> decide)

/-- Multi-formula bounded Cut across `encodeSequent3 D` eliminating a finite succedent `C`. -/
theorem encodeSequent3_cut_finset {R : Set (ThreeRuleSchema L P)} {S : Set (L.Term P)}
    (D : Set (Fin 3)) {X : ThreeSequent L P} (C : Finset (L.Term P))
    (hXS : (↑X.allFormulas : Set (L.Term P)) ⊆ S) (hCS : (↑C : Set (L.Term P)) ⊆ S)
    (hR : ThreeProvable R true S (X ⊔ encodeSequent3 D ∅ C))
    (hL : ∀ δ ∈ C, ThreeProvable R true S (X ⊔ encodeSequent3 D {δ} ∅)) :
    ThreeProvable R true S X := by
  classical
  induction C using Finset.induction_on generalizing X with
  | empty => simpa using hR
  | @insert a s _ ih =>
    have haS : a ∈ S := hCS (Finset.mem_insert_self a s)
    have hsS : (↑s : Set (L.Term P)) ⊆ S :=
      (Finset.coe_subset.mpr (Finset.subset_insert a s)).trans hCS
    have hX'S : (↑(X ⊔ encodeSequent3 D ∅ s).allFormulas : Set (L.Term P)) ⊆ S := by
      rw [ThreeSequent.coe_allFormulas_sup]
      refine Set.union_subset hXS ((coe_allFormulas_encodeSequent3_subset D ∅ s).trans ?_)
      simpa only [Finset.coe_empty, Set.empty_union] using hsS
    have heqR : (X ⊔ encodeSequent3 D ∅ s) ⊔ encodeSequent3 D ∅ {a} =
        X ⊔ encodeSequent3 D ∅ (Insert.insert a s) := by ext ν φ; simp; tauto
    have hLa : ThreeProvable R true S ((X ⊔ encodeSequent3 D ∅ s) ⊔ encodeSequent3 D {a} ∅) := by
      refine (hL a (Finset.mem_insert_self a s)).weakenSequent (sup_le_sup_right le_sup_left _) ?_
      rw [ThreeSequent.coe_allFormulas_sup]
      refine Set.union_subset hX'S ((coe_allFormulas_encodeSequent3_subset D {a} ∅).trans ?_)
      simpa only [Finset.coe_singleton, Finset.coe_empty, Set.union_empty,
        Set.singleton_subset_iff] using haS
    exact ih hXS hsS (encodeSequent3_cut D haS hX'S hLa (heqR.symm ▸ hR))
      fun δ hδ ↦ hL δ (Finset.mem_insert_of_mem hδ)

/-- The $\textsc{Set-Set}$ consequence relation $\rhd_R^D$ induced by `R` and designated set `D`. -/
def threeLabelledConseq (R : Set (ThreeRuleSchema L P)) (D : Set (Fin 3)) : SetSetRelation L P :=
  fun Γ Δ ↦ ∃ Γ₀ Δ₀ : Finset (L.Term P),
    ↑Γ₀ ⊆ Γ ∧ ↑Δ₀ ⊆ Δ ∧ ThreeProvableUnbounded R true (encodeSequent3 D Γ₀ Δ₀)

theorem threeLabelledConseq_def (R : Set (ThreeRuleSchema L P)) (D : Set (Fin 3))
    (Γ Δ : Set (L.Term P)) :
    threeLabelledConseq R D Γ Δ ↔ ∃ Γ₀ Δ₀ : Finset (L.Term P),
      ↑Γ₀ ⊆ Γ ∧ ↑Δ₀ ⊆ Δ ∧ ThreeProvableUnbounded R true (encodeSequent3 D Γ₀ Δ₀) := Iff.rfl

@[simp, grind =] theorem threeLabelledConseq_finset_iff (R : Set (ThreeRuleSchema L P))
    (D : Set (Fin 3)) (Γ Δ : Finset (L.Term P)) :
    threeLabelledConseq R D ↑Γ ↑Δ ↔ ThreeProvableUnbounded R true (encodeSequent3 D Γ Δ) :=
  ⟨fun ⟨_, _, hΓ₀, hΔ₀, hd⟩ ↦ hd.weakenSequent
    (encodeSequent3_mono (Finset.coe_subset.mp hΓ₀) (Finset.coe_subset.mp hΔ₀)),
   fun hd ↦ ⟨Γ, Δ, Set.Subset.rfl, Set.Subset.rfl, hd⟩⟩

theorem threeLabelledConseq_mono_rules {R₁ R₂ : Set (ThreeRuleSchema L P)} (hR : R₁ ⊆ R₂)
    (D : Set (Fin 3)) {Γ Δ : Set (L.Term P)} (h : threeLabelledConseq R₁ D Γ Δ) :
    threeLabelledConseq R₂ D Γ Δ :=
  let ⟨Γ₀, Δ₀, hΓ₀, hΔ₀, hd⟩ := h; ⟨Γ₀, Δ₀, hΓ₀, hΔ₀, hd.monoRules hR⟩

/-- Soundness of `threeLabelledConseq R M.designated` for `M` whenever every rule in `R` is valid.
-/
theorem threeLabelledConseq_sound [L.Structure (Fin 3)] {R : Set (ThreeRuleSchema L P)}
    (hsound : ∀ r ∈ R, r.Valid) (M : LogicalMatrix L (Fin 3)) {Γ Δ : Set (L.Term P)}
    (h : threeLabelledConseq R M.designated Γ Δ) : M.setSetRel P Γ Δ := by
  rcases h with ⟨Γ₀, Δ₀, hΓ₀, hΔ₀, hd⟩
  exact M.setSetRel_dilution ((encodeSequent3_valid_iff_setSetRel M Γ₀ Δ₀).mp (hd.sound hsound))
    hΓ₀ hΔ₀

/-- Cut-free analytic derivability in `R = ∅` of `encodeSequent3 ∅ Γ₀ Δ₀` when `Γ₀.Nonempty`. -/
theorem encodeSequent3_empty_provable_of_nonempty {Γ₀ Δ₀ : Finset (L.Term P)}
    (hne : Γ₀.Nonempty) :
    ThreeProvable (∅ : Set (ThreeRuleSchema L P)) false (↑Γ₀ ∪ ↑Δ₀)
      (encodeSequent3 ∅ Γ₀ Δ₀) := by
  rcases hne with ⟨φ, hφ⟩
  refine ThreeProvable.weakenSequent (fun ν ψ hψ ↦ ?_)
    (coe_allFormulas_encodeSequent3_subset ∅ Γ₀ Δ₀)
    ⟨ThreeDeriv.id (Or.inl (Finset.mem_coe.mpr hφ))⟩
  rw [ThreeSequent.comp_idSeq, Finset.mem_singleton] at hψ
  exact hψ ▸ mem_comp_encodeSequent3_iff.mpr (Or.inr ⟨Set.notMem_empty ν, hφ⟩)

/-- Cut-free analytic derivability in `R = ∅` of `encodeSequent3 Set.univ Γ₀ Δ₀` when
`Δ₀.Nonempty`. -/
theorem encodeSequent3_univ_provable_of_nonempty {Γ₀ Δ₀ : Finset (L.Term P)}
    (hne : Δ₀.Nonempty) :
    ThreeProvable (∅ : Set (ThreeRuleSchema L P)) false (↑Γ₀ ∪ ↑Δ₀)
      (encodeSequent3 Set.univ Γ₀ Δ₀) := by
  rcases hne with ⟨ψ, hψ⟩
  refine ThreeProvable.weakenSequent (fun ν χ hχ ↦ ?_)
    (coe_allFormulas_encodeSequent3_subset Set.univ Γ₀ Δ₀)
    ⟨ThreeDeriv.id (Or.inr (Finset.mem_coe.mpr hψ))⟩
  rw [ThreeSequent.comp_idSeq, Finset.mem_singleton] at hχ
  exact hχ ▸ mem_comp_encodeSequent3_iff.mpr (Or.inl ⟨Set.mem_univ ν, hψ⟩)

/-- The trivial 3-labelled calculus (`R = ∅`) axiomatizes `⟨∅⟩ : LogicalMatrix L (Fin 3)`. -/
theorem threeLabelledConseq_empty_empty [L.Structure (Fin 3)] :
    threeLabelledConseq (L := L) (P := P) ∅ ∅ = (⟨∅⟩ : LogicalMatrix L (Fin 3)).setSetRel P := by
  ext Γ Δ
  refine ⟨threeLabelledConseq_sound (fun _ h ↦ False.elim h) ⟨∅⟩, fun hM ↦ ?_⟩
  rw [LogicalMatrix.setSetRel_iff] at hM
  have hΓne : Γ.Nonempty := by
    by_contra hΓe; rw [Set.not_nonempty_iff_eq_empty] at hΓe; subst hΓe
    obtain ⟨_, _, hmem⟩ := hM (fun _ ↦ 0) fun _ h ↦ False.elim h; exact hmem
  rcases hΓne with ⟨φ, hφ⟩
  exact ⟨{φ}, ∅, by simpa using hφ, by simp, ((encodeSequent3_empty_provable_of_nonempty
    (Finset.singleton_nonempty φ)).ofCutFree).monoBound (Set.subset_univ _)⟩

/-- The trivial 3-labelled calculus (`R = ∅`) axiomatizes `⟨Set.univ⟩ : LogicalMatrix L (Fin 3)`. -/
theorem threeLabelledConseq_empty_univ [L.Structure (Fin 3)] :
    threeLabelledConseq (L := L) (P := P) ∅ Set.univ =
      (⟨Set.univ⟩ : LogicalMatrix L (Fin 3)).setSetRel P := by
  ext Γ Δ
  refine ⟨threeLabelledConseq_sound (fun _ h ↦ False.elim h) ⟨Set.univ⟩, fun hM ↦ ?_⟩
  rw [LogicalMatrix.setSetRel_iff] at hM
  obtain ⟨ψ, hψΔ, _⟩ := hM (fun _ ↦ 0) fun _ _ ↦ Set.mem_univ _
  exact ⟨∅, {ψ}, by simp, by simpa using hψΔ, ((encodeSequent3_univ_provable_of_nonempty
    (Finset.singleton_nonempty ψ)).ofCutFree).monoBound (Set.subset_univ _)⟩

end ConsequenceEncoding

/-! ### Baaz–Fermüller–Zach Calculus, Analytic Completeness, and Cut Admissibility -/

section BaazCalculus

variable {L : Language.{u, v}} {P : Type w}

/-- Injectivity of the singleton premise map `i ↦ {νs i : vars i}` used in `baazLogicalRule`. -/
theorem baazPremise_injective (vars : ℕ ↪ P) {k : ℕ} (νs : Fin k → Fin 3) :
    Function.Injective
      (fun i : Fin k ↦ ThreeSequent.singleton (L := L) (νs i) (Term.var (vars i.1))) := by
  intro i j heq; dsimp only at heq
  have hmem : (Term.var (vars i.1) : L.Term P) ∈
      (ThreeSequent.singleton (νs i) (Term.var (vars i.1))).comp (νs i) :=
    ThreeSequent.mem_comp_singleton_iff.mpr ⟨rfl, rfl⟩
  rw [heq, ThreeSequent.mem_comp_singleton_iff] at hmem
  injection hmem.2 with hvar; exact Fin.ext (vars.injective hvar)

/-- Elementary 3-labelled logical rule introducing `y : c(x₀, …, x_{k-1})` from singleton premises
`νs i : x_i` over distinct schema variables `vars : ℕ ↪ P`. -/
def baazLogicalRule (vars : ℕ ↪ P) {k : ℕ} (c : L.Functions k) (νs : Fin k → Fin 3)
    (y : Fin 3) : ThreeRuleSchema L P where
  premises := Finset.univ.map
    ⟨fun i : Fin k ↦ ThreeSequent.singleton (νs i) (Term.var (vars i.1)),
      baazPremise_injective vars νs⟩
  conclusion := ThreeSequent.singleton y (Term.func c fun i : Fin k ↦ Term.var (vars i.1))

@[simp, grind =] theorem conclusion_baazLogicalRule (vars : ℕ ↪ P) {k : ℕ} (c : L.Functions k)
    (νs : Fin k → Fin 3) (y : Fin 3) :
    (baazLogicalRule vars c νs y).conclusion =
      ThreeSequent.singleton y (Term.func c fun i : Fin k ↦ Term.var (vars i.1)) := rfl

@[simp, grind =] theorem mem_premises_baazLogicalRule_iff {vars : ℕ ↪ P} {k : ℕ} {c : L.Functions k}
    {νs : Fin k → Fin 3} {y : Fin 3} {Y : ThreeSequent L P} :
    Y ∈ (baazLogicalRule vars c νs y).premises ↔
      ∃ i : Fin k, Y = ThreeSequent.singleton (νs i) (Term.var (vars i.1)) := by
  simp only [baazLogicalRule, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and, eq_comm]

/-- Truth-table characterization of `baazLogicalRule`: the rule holds in an `L`-algebra on `Fin 3`
if and only if `Structure.funMap c νs = y`. -/
theorem baazLogicalRule_valid_iff [L.Structure (Fin 3)] (vars : ℕ ↪ P) {k : ℕ}
    (c : L.Functions k) (νs : Fin k → Fin 3) (y : Fin 3) :
    (baazLogicalRule vars c νs y).Valid ↔ Structure.funMap c νs = y := by
  classical
  rw [ThreeRuleSchema.valid_iff]; constructor
  · intro hv
    let v : P → Fin 3 := fun p ↦
      if h : ∃ i : Fin k, vars i.1 = p then νs (Classical.choose h) else 0
    have hv_var : ∀ i : Fin k, v (vars i.1) = νs i := by
      intro i; dsimp only [v]; split_ifs with hex
      · exact congrArg νs (Fin.ext (vars.injective (Classical.choose_spec hex)))
      · exact False.elim (hex ⟨i, rfl⟩)
    have hconc := hv v fun Y hY ↦ by
      rcases mem_premises_baazLogicalRule_iff.mp hY with ⟨i, rfl⟩
      simp only [ThreeSequent.satisfies_singleton_iff, Term.realize_var, hv_var i]
    simpa only [conclusion_baazLogicalRule, ThreeSequent.satisfies_singleton_iff,
      Term.realize_func, Term.realize_var, hv_var] using hconc
  · intro hfun v hprem
    have hv_var : ∀ i : Fin k, v (vars i.1) = νs i := fun i ↦ by
      simpa only [ThreeSequent.satisfies_singleton_iff, Term.realize_var] using
        hprem _ (mem_premises_baazLogicalRule_iff.mpr ⟨i, rfl⟩)
    simp only [conclusion_baazLogicalRule, ThreeSequent.satisfies_singleton_iff,
      Term.realize_func, Term.realize_var, hv_var, hfun]

/-- The canonical Baaz–Fermüller–Zach 3-labelled logical rule set associated to an `L`-algebra on
`Fin 3` over an infinite variable carrier `P`. -/
def baazCalculus (L : Language.{u, v}) (P : Type w) [Infinite P] [L.Structure (Fin 3)] :
    Set (ThreeRuleSchema L P) :=
  {r | ∃ (kc : Σ k : ℕ, L.Functions k) (νs : Fin kc.1 → Fin 3),
    r = baazLogicalRule (Infinite.natEmbedding P) kc.2 νs (Structure.funMap kc.2 νs)}

@[simp, grind =] theorem mem_baazCalculus_iff [Infinite P] [L.Structure (Fin 3)]
    {r : ThreeRuleSchema L P} : r ∈ baazCalculus L P ↔
      ∃ (kc : Σ k : ℕ, L.Functions k) (νs : Fin kc.1 → Fin 3),
        r = baazLogicalRule (Infinite.natEmbedding P) kc.2 νs (Structure.funMap kc.2 νs) := Iff.rfl

theorem baazLogicalRule_mem_baazCalculus [Infinite P] [L.Structure (Fin 3)] {k : ℕ}
    (c : L.Functions k) (νs : Fin k → Fin 3) :
    baazLogicalRule (Infinite.natEmbedding P) c νs (Structure.funMap c νs) ∈ baazCalculus L P :=
  ⟨⟨k, c⟩, νs, rfl⟩

/-- When `L` has finitely many function symbols across all arities, `baazCalculus L P` is finite. -/
theorem baazCalculus_finite [Infinite P] [L.Structure (Fin 3)]
    [Finite (Σ k : ℕ, L.Functions k)] : (baazCalculus L P).Finite := by
  refine (Set.finite_iUnion fun kc : Σ k : ℕ, L.Functions k ↦
    Set.finite_range fun νs : Fin kc.1 → Fin 3 ↦
      baazLogicalRule (Infinite.natEmbedding P) kc.2 νs (Structure.funMap kc.2 νs)).subset ?_
  rintro r ⟨kc, νs, rfl⟩; exact Set.mem_iUnion.mpr ⟨kc, νs, rfl⟩

/-- Every rule schema in `baazCalculus L P` is valid in `Fin 3`. -/
theorem baazCalculus_valid [Infinite P] [L.Structure (Fin 3)] :
    ∀ r ∈ baazCalculus L P, r.Valid := by
  rintro r ⟨kc, νs, rfl⟩
  exact (baazLogicalRule_valid_iff (Infinite.natEmbedding P) kc.2 νs _).mpr rfl

/-- Baaz–Fermüller–Zach cut-free subformula-analytic completeness: every valid 3-sequent `X` admits
a cut-free derivation in `baazCalculus L P` using only subformulas of `X`. -/
theorem baazCalculus_cutFree_analytic_complete [Infinite P] [L.Structure (Fin 3)]
    {X : ThreeSequent L P} (hvalid : X.Valid) :
    ThreeProvable (baazCalculus L P) false (Term.setSubtermClosure ↑X.allFormulas) X := by
  classical
  let G := baazCalculus L P
  let S : Set (L.Term P) := Term.setSubtermClosure ↑X.allFormulas
  have hSfin : S.Finite := Term.finite_setSubtermClosure X.allFormulas.finite_toSet
  let Sfin : Finset (L.Term P) := hSfin.toFinset
  have hXS : (↑X.allFormulas : Set (L.Term P)) ⊆ S := Term.subset_setSubtermClosure _
  by_contra hnot
  let U : Finset (Fin 3 × L.Term P) := Finset.univ ×ˢ Sfin
  let lset : ThreeSequent L P → Finset (Fin 3 × L.Term P) :=
    fun Y ↦ U.filter fun p ↦ p.2 ∈ Y.comp p.1
  have hex : ∃ n : ℕ, ∃ Y : ThreeSequent L P,
      X ≤ Y ∧ (↑Y.allFormulas : Set (L.Term P)) ⊆ S ∧ ¬ ThreeProvable G false S Y ∧
        U.card - (lset Y).card = n :=
    ⟨U.card - (lset X).card, X, le_rfl, hXS, hnot, rfl⟩
  let nMin := Nat.find hex
  obtain ⟨M, hXM, hMS, hMnot, hMdef⟩ := Nat.find_spec hex
  have hMmax : ∀ (ν : Fin 3) {φ : L.Term P},
      φ ∈ S → φ ∉ M.comp ν → ThreeProvable G false S (M.insert ν φ) := by
    intro ν φ hφS hφnM; by_contra hnot'
    have hYS : (↑(M.insert ν φ).allFormulas : Set (L.Term P)) ⊆ S := by
      rw [ThreeSequent.coe_allFormulas_insert]; exact Set.insert_subset hφS hMS
    have hssub : lset M ⊂ lset (M.insert ν φ) := by
      rw [Finset.ssubset_iff_subset_ne]; refine ⟨fun p hp ↦ ?_, fun heq ↦ ?_⟩
      · rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, M.le_insert ν φ p.1 hp.2⟩
      · have hmem : (ν, φ) ∈ lset (M.insert ν φ) := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ ν, hSfin.mem_toFinset.mpr hφS⟩,
            ThreeSequent.mem_comp_insert_iff.mpr (Or.inl ⟨rfl, rfl⟩)⟩
        rw [← heq, Finset.mem_filter] at hmem; exact hφnM hmem.2
    have hcard_lt : (lset M).card < (lset (M.insert ν φ)).card := Finset.card_lt_card hssub
    have hcard_ub : (lset (M.insert ν φ)).card ≤ U.card :=
      Finset.card_le_card (Finset.filter_subset _ U)
    exact Nat.find_min hex (by omega)
      ⟨M.insert ν φ, hXM.trans (M.le_insert ν φ), hYS, hnot', rfl⟩
  have homit : ∀ φ ∈ S, ∃ ν : Fin 3, φ ∉ M.comp ν := by
    intro φ hφS; by_contra hall; push Not at hall
    exact hMnot (ThreeProvable.weakenSequent (X := ThreeSequent.idSeq φ)
      (fun ν ψ hψ ↦ (Finset.mem_singleton.mp hψ) ▸ hall ν) hMS ⟨ThreeDeriv.id hφS⟩)
  let v : P → Fin 3 := fun p ↦
    if hp : (Term.var p : L.Term P) ∈ S then Classical.choose (homit _ hp) else 0
  have hrefute : ∀ φ : L.Term P, φ ∈ S → φ ∉ M.comp (φ.realize v) := by
    intro φ; induction φ with
    | var p =>
      intro hpS; rw [Term.realize_var]; dsimp only [v]; split_ifs
      exact Classical.choose_spec (homit _ hpS)
    | @func k c ts ih =>
      intro hfuncS hmemM
      have htsS : ∀ i : Fin k, ts i ∈ S := fun i ↦
        Term.isSubterm_mem_setSubtermClosure
          ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨i, Term.isSubterm_refl _⟩)) hfuncS
      let νs : Fin k → Fin 3 := fun i ↦ (ts i).realize v
      let y : Fin 3 := Structure.funMap c νs
      have hy_eq : (Term.func c ts).realize v = y := rfl
      rw [hy_eq] at hmemM
      let vars := Infinite.natEmbedding P
      let r := baazLogicalRule vars c νs y
      let σ : P → L.Term P := fun p ↦
        if h : ∃ i : Fin k, vars i.1 = p then ts (Classical.choose h) else Term.var p
      have hσ : ∀ i : Fin k, σ (vars i.1) = ts i := by
        intro i; dsimp only [σ]; split_ifs with hex_i
        · exact congrArg ts (Fin.ext (vars.injective (Classical.choose_spec hex_i)))
        · exact False.elim (hex_i ⟨i, rfl⟩)
      have hconc_eq : r.conclusion.mapSubst σ = ThreeSequent.singleton y (Term.func c ts) := by
        simp only [r, conclusion_baazLogicalRule, ThreeSequent.mapSubst_singleton, Term.subst, hσ]
      have hconcS : (↑(r.conclusion.mapSubst σ).allFormulas : Set (L.Term P)) ⊆ S := by
        rw [hconc_eq, ThreeSequent.allFormulas_singleton, Finset.coe_singleton]
        exact Set.singleton_subset_iff.mpr hfuncS
      have hpremS : ∀ Y ∈ r.premises, (↑(Y.mapSubst σ).allFormulas : Set (L.Term P)) ⊆ S := by
        intro Y hY; rcases mem_premises_baazLogicalRule_iff.mp hY with ⟨i, rfl⟩
        rw [ThreeSequent.mapSubst_singleton, Term.subst, hσ i, ThreeSequent.allFormulas_singleton,
          Finset.coe_singleton]
        exact Set.singleton_subset_iff.mpr (htsS i)
      have hch : ∀ Y ∈ r.premises, ThreeDeriv G false S (M ⊔ Y.mapSubst σ) := by
        intro Y hY; refine Classical.choice ?_
        rcases mem_premises_baazLogicalRule_iff.mp hY with ⟨i, rfl⟩
        rw [ThreeSequent.mapSubst_singleton, Term.subst, hσ i,
          ← ThreeSequent.insert_eq_sup_singleton]
        exact hMmax (νs i) (htsS i) (ih i (htsS i))
      have d_step := ThreeDeriv.rule r σ (baazLogicalRule_mem_baazCalculus c νs) hconcS hpremS hch
      have hMeq : M ⊔ r.conclusion.mapSubst σ = M := by
        rw [hconc_eq, ← ThreeSequent.insert_eq_sup_singleton, ThreeSequent.insert_of_mem hmemM]
      exact hMnot ⟨hMeq ▸ d_step⟩
  rcases hvalid v with ⟨ν, φ, hφX, hφval⟩
  exact hrefute φ (hXS (ThreeSequent.mem_allFormulas_iff.mpr ⟨ν, hφX⟩)) (hφval ▸ hXM ν hφX)

/-- Exact equivalence between unbounded provability in `baazCalculus L P` and semantic validity. -/
theorem baazCalculus_provable_iff_valid [Infinite P] [L.Structure (Fin 3)]
    (allowCut : Bool) (X : ThreeSequent L P) :
    ThreeProvableUnbounded (baazCalculus L P) allowCut X ↔ X.Valid :=
  ⟨fun h ↦ h.sound baazCalculus_valid,
   fun h ↦ ((baazCalculus_cutFree_analytic_complete h).ofCutFree).monoBound (Set.subset_univ _)⟩

/-- Cut admissibility and subformula analyticity for `baazCalculus L P`. -/
theorem baazCalculus_cut_admissible [Infinite P] [L.Structure (Fin 3)] (X : ThreeSequent L P) :
    ThreeProvableUnbounded (baazCalculus L P) true X ↔
      ThreeProvable (baazCalculus L P) false (Term.setSubtermClosure ↑X.allFormulas) X :=
  ⟨fun h ↦ baazCalculus_cutFree_analytic_complete (h.sound baazCalculus_valid),
   fun h ↦ (h.ofCutFree).monoBound (Set.subset_univ _)⟩

/-- The Baaz–Fermüller–Zach calculus `baazCalculus L P` axiomatizes every 3-valued logical matrix
`M : LogicalMatrix L (Fin 3)`. -/
theorem baazCalculus_axiomatizes [Infinite P] [L.Structure (Fin 3)]
    (M : LogicalMatrix L (Fin 3)) :
    threeLabelledConseq (baazCalculus L P) M.designated = M.setSetRel P := by
  ext Γ Δ
  refine ⟨threeLabelledConseq_sound baazCalculus_valid M, fun hM ↦ ?_⟩
  obtain ⟨Γ₀, Δ₀, hΓ₀, hΔ₀, hfin⟩ := M.setSetRel_finitary hM
  exact ⟨Γ₀, Δ₀, hΓ₀, hΔ₀, (baazCalculus_provable_iff_valid true _).mpr
    ((encodeSequent3_valid_iff_setSetRel M _ _).mpr hfin)⟩

end BaazCalculus


end MatrixLogic
