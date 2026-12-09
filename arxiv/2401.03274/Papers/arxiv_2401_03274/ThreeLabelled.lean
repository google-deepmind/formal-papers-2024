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

public import Papers.arxiv_2401_03274.Defs
public import Papers.arxiv_2401_03274.Prerequisites.Logic.MatrixLogic.LabelledStreamlining

/-!
# Three-Labelled Sequent Calculi, Generating Subprocedure, and Streamlining

This module formalizes Section 4 (`3LabelledCalculi.tex`) and
the three-labelled trivial-matrix remark
(`MultipleConclusionCalculi.tex`, lines 680–685) of Greati,
Greco, Marcelino, Palmigiano, and Rivieccio (`arXiv:2401.03274v1`) under standard Lean axioms:

1. **Consequence relations and trivial matrices**: `encodeSequent3_desOne`,
   `encodeSequent3_desTwo`, `threeLabelledConseq_desOne_iff`, `threeLabelledConseq_desTwo_iff`,
   `threeLabelledConseq_isSetSetLogic`, `emptyThreeLabelled_axiomatizes_empty`, and
   `emptyThreeLabelled_axiomatizes_univ`.
2. **Truth-table rule characterization, generating subprocedure, and streamlining**:
   `threeLabelledLogicalRule_valid_iff`, `threeLabelledGenerating_axiomatizes`,
   `logicThreeLabelledCalculus`, `logicThreeLabelledCalculus_axiomatizes`,
   `threeLabelledStreamlining_proposition`, and `threeStreamlines_trans`.
3. **Rule constructor and streamlining combinators**: `mkThreeRule`, `conclusion_mkThreeRule`,
   `mem_premises_mkThreeRule_iff`, `streamlines_biUnion`, `stepP1_foldr`, `stepP2_cons`,
   and `stepP3_cons`.
-/

public section

universe u v w

namespace Papers.arxiv_2401_03274

open FirstOrder FirstOrder.Language MatrixLogic

/-! ### Consequence Relations of Three-Labelled Calculi and Trivial Matrices -/

section ConsequenceAndTrivial

variable {L : Language.{u, v}} {P : Type w}

/-- Encoding `(Γ₀, Δ₀)` for the single-designated set `desOne = {t}` yields `Γ₀ | Γ₀ | Δ₀`. -/
@[simp, grind =]
theorem encodeSequent3_desOne (Γ₀ Δ₀ : Finset (L.Term P)) :
    encodeSequent3 desOne Γ₀ Δ₀ = ThreeSequent.triple Γ₀ Γ₀ Δ₀ := by
  rw [desOne_def, valOne_eq, encodeSequent3_singleton_two]

/-- Encoding `(Γ₀, Δ₀)` for the two-designated set `desTwo = {u, t}` yields `Γ₀ | Δ₀ | Δ₀`. -/
@[simp, grind =]
theorem encodeSequent3_desTwo (Γ₀ Δ₀ : Finset (L.Term P)) :
    encodeSequent3 desTwo Γ₀ Δ₀ = ThreeSequent.triple Γ₀ Δ₀ Δ₀ := by
  rw [desTwo_def, valHalf_eq, valOne_eq, encodeSequent3_pair_one_two]

/-- Specialization of `threeLabelledConseq` to `desOne = {t}`. -/
theorem threeLabelledConseq_desOne_iff (G : Set (ThreeRuleSchema L P)) (Γ Δ : Set (L.Term P)) :
    threeLabelledConseq G desOne Γ Δ ↔ ∃ Γ₀ Δ₀ : Finset (L.Term P),
      ↑Γ₀ ⊆ Γ ∧ ↑Δ₀ ⊆ Δ ∧ ThreeProvableUnbounded G true (ThreeSequent.triple Γ₀ Γ₀ Δ₀) := by
  simp only [threeLabelledConseq_def, encodeSequent3_desOne]

/-- Specialization of `threeLabelledConseq` to `desTwo = {u, t}`. -/
theorem threeLabelledConseq_desTwo_iff (G : Set (ThreeRuleSchema L P)) (Γ Δ : Set (L.Term P)) :
    threeLabelledConseq G desTwo Γ Δ ↔ ∃ Γ₀ Δ₀ : Finset (L.Term P),
      ↑Γ₀ ⊆ Γ ∧ ↑Δ₀ ⊆ Δ ∧ ThreeProvableUnbounded G true (ThreeSequent.triple Γ₀ Δ₀ Δ₀) := by
  simp only [threeLabelledConseq_def, encodeSequent3_desTwo]

/-- Every 3-labelled rule set `G` and designated set `D ⊆ Fin 3` induce a finitary
$\textsc{Set-Set}$ consequence relation `threeLabelledConseq G D`. -/
theorem threeLabelledConseq_isSetSetLogic (G : Set (ThreeRuleSchema L P)) (D : Set (Fin 3)) :
    IsSetSetLogic (threeLabelledConseq G D) := by
  classical
  let H : SetSetCalculus L P := ⟨{r | ∃ Γ₀ Δ₀ : Finset (L.Term P),
    r = ⟨↑Γ₀, ↑Δ₀⟩ ∧ ThreeProvableUnbounded G true (encodeSequent3 D Γ₀ Δ₀)}⟩
  suffices threeLabelledConseq G D = SetSetProvable H from
    this ▸ H.isSetSetLogic (by rintro r ⟨Γ₀, Δ₀, rfl, _⟩; exact ⟨Γ₀.finite_toSet, Δ₀.finite_toSet⟩)
  ext Γ Δ; constructor
  · rintro ⟨Γ₀, Δ₀, hΓ₀, hΔ₀, hd⟩
    exact (SetSetProvable.rule_base (R := H) (r := ⟨↑Γ₀, ↑Δ₀⟩) ⟨Γ₀, Δ₀, rfl, hd⟩).dilution hΓ₀ hΔ₀
  · rintro ⟨d⟩; induction d with
    | overlap h =>
      rcases h with ⟨φ, hΓ, hΔ⟩
      exact ⟨{φ}, {φ}, by simpa using hΓ, by simpa using hΔ,
        encodeSequent3_singleton_self D φ ▸ ⟨.id (Set.mem_univ φ)⟩⟩
    | @step Γ' Δ' _ σ hr hpre _ _ ih =>
      rcases hr with ⟨Γ₀, Δ₀, rfl, hd⟩; let C := Δ₀.image (·.subst σ)
      have hC (c) (hc : c ∈ C) : threeLabelledConseq G D (insert c Γ') Δ' := by
        rcases Finset.mem_image.mp hc with ⟨δ, hδ, rfl⟩; exact ih δ hδ
      choose fΓ fΔ hfΓ hfΔ hfd using fun c : C ↦ hC c.1 c.2
      refine ⟨Γ₀.image (·.subst σ) ∪ Finset.univ.biUnion fun c ↦ (fΓ c).erase c.1,
        Finset.univ.biUnion fΔ, fun ψ hψ ↦ ?_, fun ψ hψ ↦ ?_,
        encodeSequent3_cut_finset D C (Set.subset_univ _) (Set.subset_univ _) ?_ fun c hc ↦ ?_⟩
      · simp only [Finset.coe_union, Finset.coe_image, Finset.coe_biUnion, Finset.coe_univ,
          Set.mem_union, Set.mem_image, Set.mem_iUnion, Set.mem_univ, exists_true_left] at hψ
        exact hψ.elim (fun ⟨γ, hγ, e⟩ ↦ e ▸ hpre γ hγ) fun ⟨c, hm⟩ ↦
          (Set.mem_insert_iff.mp (hfΓ c (Finset.mem_erase.mp hm).2)).resolve_left
            (Finset.mem_erase.mp hm).1
      · simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_iUnion, Set.mem_univ,
          exists_true_left] at hψ
        rcases hψ with ⟨c, hm⟩; exact hfΔ c hm
      · refine (hd.subst σ).weakenSequent fun ν ψ hψ ↦ ?_
        simp only [ThreeSequent.mem_comp_mapSubst_iff, mem_comp_encodeSequent3_iff,
          ThreeSequent.mem_comp_sup_iff, Finset.notMem_empty, and_false, or_false] at hψ ⊢
        rcases hψ with ⟨ξ, ⟨hD, hξ⟩ | ⟨hnD, hξ⟩, rfl⟩
        · exact Or.inr ⟨hD, Finset.mem_image_of_mem _ hξ⟩
        · exact Or.inl (Or.inr ⟨hnD, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hξ)⟩)
      · refine (hfd ⟨c, hc⟩).weakenSequent fun ν ψ hψ ↦ ?_
        simp only [mem_comp_encodeSequent3_iff, ThreeSequent.mem_comp_sup_iff,
          Finset.mem_singleton, Finset.notMem_empty, and_false, false_or] at hψ ⊢
        rcases hψ with ⟨hD, hψ⟩ | ⟨hnD, hψ⟩
        · exact Or.inl (Or.inl ⟨hD, Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_univ _, hψ⟩⟩)
        · exact if heq : ψ = c then Or.inr ⟨hnD, heq⟩ else Or.inl (Or.inr ⟨hnD,
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨⟨c, hc⟩, Finset.mem_univ _, Finset.mem_erase.mpr ⟨heq, hψ⟩⟩)⟩)

/-- The empty 3-labelled calculus axiomatizes every 3-valued matrix with `M.designated = ∅`. -/
theorem emptyThreeLabelled_axiomatizes_empty [L.Structure (Fin 3)]
    (M : LogicalMatrix L (Fin 3)) (hD : M.designated = ∅) :
    threeLabelledConseq (∅ : Set (ThreeRuleSchema L P)) M.designated = M.setSetRel P := by
  cases M; subst hD; exact threeLabelledConseq_empty_empty

/-- The empty 3-labelled calculus axiomatizes every 3-valued matrix with
`M.designated = Set.univ`. -/
theorem emptyThreeLabelled_axiomatizes_univ [L.Structure (Fin 3)]
    (M : LogicalMatrix L (Fin 3)) (hD : M.designated = Set.univ) :
    threeLabelledConseq (∅ : Set (ThreeRuleSchema L P)) M.designated = M.setSetRel P := by
  cases M; subst hD; exact threeLabelledConseq_empty_univ

end ConsequenceAndTrivial

/-! ### Truth-Table Rule Lemma, Generating Subprocedure, and Streamlining Preservation -/

section GeneratingAndStreamlining

variable {L : Language.{u, v}} {P : Type w}

/-- An elementary 3-labelled logical rule holds in `(Fin 3)` iff `Structure.funMap c νs = y`. -/
theorem threeLabelledLogicalRule_valid_iff [L.Structure (Fin 3)] (vars : ℕ ↪ P) {k : ℕ}
    (c : L.Functions k) (νs : Fin k → Fin 3) (y : Fin 3) :
    (baazLogicalRule vars c νs y).Valid ↔ Structure.funMap c νs = y :=
  baazLogicalRule_valid_iff vars c νs y

/-- The generated 3-labelled calculus `baazCalculus L P` is finite, valid, axiomatizes `M`, and
is cut-free and subformula-analytic. -/
theorem threeLabelledGenerating_axiomatizes [Infinite P] [L.Structure (Fin 3)]
    [Finite (Σ k : ℕ, L.Functions k)] (M : LogicalMatrix L (Fin 3)) :
    (baazCalculus L P).Finite ∧ (∀ r ∈ baazCalculus L P, r.Valid) ∧
      threeLabelledConseq (baazCalculus L P) M.designated = M.setSetRel P ∧
      ∀ X : ThreeSequent L P, ThreeProvableUnbounded (baazCalculus L P) true X ↔
        ThreeProvable (baazCalculus L P) false (Term.setSubtermClosure ↑X.allFormulas) X :=
  ⟨baazCalculus_finite, baazCalculus_valid, baazCalculus_axiomatizes M,
    baazCalculus_cut_admissible⟩

/-- Canonical generated 3-labelled rule set `ℓ.L` for each `tag : ThreeValLogicTag`. -/
@[expose]
def logicThreeLabelledCalculus (tag : ThreeValLogicTag) (P : Type*) [Infinite P] :
    Set (ThreeRuleSchema (logicLanguage tag) P) := baazCalculus (logicLanguage tag) P

theorem logicThreeLabelledCalculus_def (tag : ThreeValLogicTag) (P : Type*) [Infinite P] :
    logicThreeLabelledCalculus tag P = baazCalculus (logicLanguage tag) P := rfl

/-- For every `tag : ThreeValLogicTag`, `logicThreeLabelledCalculus tag P` is finite, valid,
axiomatizes `logicMatrix tag`, and is cut-free and subformula-analytic. -/
theorem logicThreeLabelledCalculus_axiomatizes (tag : ThreeValLogicTag) (P : Type*) [Infinite P] :
    (logicThreeLabelledCalculus tag P).Finite ∧
      (∀ r ∈ logicThreeLabelledCalculus tag P, r.Valid) ∧
      threeLabelledConseq (logicThreeLabelledCalculus tag P) (logicMatrix tag).designated =
        (logicMatrix tag).setSetRel P ∧
      ∀ X : ThreeSequent (logicLanguage tag) P,
        ThreeProvableUnbounded (logicThreeLabelledCalculus tag P) true X ↔
          ThreeProvable (logicThreeLabelledCalculus tag P) false
            (Term.setSubtermClosure ↑X.allFormulas) X :=
  threeLabelledGenerating_axiomatizes (logicMatrix tag)

/-- Preservation of mutual rule-derivability, matrix axiomatization, and cut admissibility under
the 3-labelled streamlining subprocedure (noting that item 2 requires only rule validity `hval`,
while backward rule derivability and cut-elimination preservation additionally require completeness
`hcomp` of `G`). -/
theorem threeLabelledStreamlining_proposition [L.Structure (Fin 3)]
    {G G' : Set (ThreeRuleSchema L P)} (hs : ThreeStreamlines G G') (hval : ∀ r ∈ G, r.Valid) :
    (∀ r ∈ G, r.Derivable G' false) ∧
      (∀ M : LogicalMatrix L (Fin 3), threeLabelledConseq G M.designated = M.setSetRel P →
        threeLabelledConseq G' M.designated = M.setSetRel P) ∧
      ((∀ X : ThreeSequent L P, X.Valid → ThreeProvableUnbounded G true X) →
        (∀ r ∈ G', r.Derivable G true) ∧
        ((∀ X : ThreeSequent L P,
            ThreeProvableUnbounded G true X → ThreeProvableUnbounded G false X) →
          ∀ X : ThreeSequent L P,
            ThreeProvableUnbounded G' true X ↔ ThreeProvableUnbounded G' false X)) :=
  ⟨hs.derivable_cutFree,
    fun M hax ↦ hs.axiomatizes_of_axiomatizes hval M hax,
    fun hcomp ↦ ⟨(hs.mutual_derivable_of_complete hval hcomp).2.1,
      fun hcf ↦ hs.cut_admissible hval hcomp hcf⟩⟩

/-- Transitivity of multi-step 3-labelled streamlining `ThreeStreamlines`. -/
theorem threeStreamlines_trans [L.Structure (Fin 3)] {G₁ G₂ G₃ : Set (ThreeRuleSchema L P)}
    (h₁₂ : ThreeStreamlines G₁ G₂) (h₂₃ : ThreeStreamlines G₂ G₃) : ThreeStreamlines G₁ G₃ := by
  induction h₁₂ with
  | refl _ => exact h₂₃
  | stepP1 hp _ ih => exact .stepP1 hp (ih h₂₃)
  | stepP2 hp _ ih => exact .stepP2 hp (ih h₂₃)
  | stepP3 hp _ ih => exact .stepP3 hp (ih h₂₃)

end GeneratingAndStreamlining

/-! ### Explicit Rule Constructor and Streamlining Combinators -/

/-- Constructs a schematic 3-labelled rule from an explicit list of premise 3-sequents. -/
@[expose]
noncomputable def mkThreeRule {L : Language.{u, v}} {P : Type w}
    (prems : List (ThreeSequent L P)) (conc : ThreeSequent L P) : ThreeRuleSchema L P where
  premises := by classical exact prems.toFinset
  conclusion := conc

@[simp, grind =]
theorem conclusion_mkThreeRule {L : Language.{u, v}} {P : Type w}
    (prems : List (ThreeSequent L P)) (conc : ThreeSequent L P) :
    (mkThreeRule prems conc).conclusion = conc := rfl

@[simp, grind =]
theorem mem_premises_mkThreeRule_iff {L : Language.{u, v}} {P : Type w}
    {prems : List (ThreeSequent L P)} {conc Y : ThreeSequent L P} :
    Y ∈ (mkThreeRule prems conc).premises ↔ Y ∈ prems := by
  classical change Y ∈ prems.toFinset ↔ Y ∈ prems; exact List.mem_toFinset

section GenericStreamliningHelpers

variable {L : Language.{u, v}} {P : Type w}

private theorem insert_empty_eq_singleton {α : Type*} (x : α) : insert x (∅ : Set α) = {x} := by
  ext; simp

/-- Equality characterization for singleton 3-sequents. -/
@[simp] theorem singleton_eq_singleton_iff {ν₁ ν₂ : Fin 3} {φ₁ φ₂ : L.Term P} :
    ThreeSequent.singleton ν₁ φ₁ = ThreeSequent.singleton ν₂ φ₂ ↔ ν₁ = ν₂ ∧ φ₁ = φ₂ :=
  ⟨fun h ↦ by simpa using (ThreeSequent.ext_mem_iff.mp h ν₁ φ₁).mp (by simp),
   fun ⟨hν, hφ⟩ ↦ hν ▸ hφ ▸ rfl⟩

/-- Refutes `X = Y` when component `ν` contains `φ` in `X` but not in `Y`. -/
theorem false_of_seq_eq {X Y : ThreeSequent L P} (heq : X = Y) (ν : Fin 3) (φ : L.Term P)
    (hX : φ ∈ X.comp ν) (hY : φ ∉ Y.comp ν) : False := hY (heq ▸ hX)

/-- Validity criterion for a `mkThreeRule` schema with singleton conclusion. -/
theorem mkThreeRule_valid [L.Structure (Fin 3)] {prems : List (ThreeSequent L P)}
    {ν : Fin 3} {φ : L.Term P}
    (h : ∀ v : P → Fin 3, (∀ Y ∈ prems, Y.Satisfies v) → φ.realize v = ν) :
    (mkThreeRule prems (ThreeSequent.singleton ν φ)).Valid := fun v hp ↦ by
  rw [conclusion_mkThreeRule, ThreeSequent.satisfies_singleton_iff]
  exact h v fun Y hY ↦ hp Y (mem_premises_mkThreeRule_iff.mpr hY)

private theorem streamlines_union_frame [L.Structure (Fin 3)] {Pred : ThreeSequent L P → Prop}
    {A₀ B₀ F : Set (ThreeRuleSchema L P)} (hs : ThreeStreamlines A₀ B₀)
    (hA : ∀ r ∈ A₀, Pred r.conclusion) (hF : ∀ s ∈ F, ¬ Pred s.conclusion) :
    (∀ r ∈ B₀, Pred r.conclusion) ∧ ThreeStreamlines (A₀ ∪ F) (B₀ ∪ F) := by
  have hd (A S : Set (ThreeRuleSchema L P)) (hS : ∀ t ∈ S, t ∉ F) :
      (A \ S) ∪ F = (A ∪ F) \ S := by ext s; simp only [Set.mem_sdiff, Set.mem_union]; grind
  induction hs with
  | refl A => exact ⟨hA, .refl (A ∪ F)⟩
  | @stepP1 A _ _ hp₁ _ ih =>
    rcases hp₁ with ⟨r, hrA, rfl, hder⟩; obtain ⟨hB, hs_ih⟩ := ih fun s hs ↦ hA s hs.1
    have hdiff := hd A {r} fun _ ht hm ↦ hF r (Set.mem_singleton_iff.mp ht ▸ hm) (hA r hrA)
    exact ⟨hB, .stepP1 ⟨r, Or.inl hrA, hdiff, hdiff ▸ hder.monoRules Set.subset_union_left⟩ hs_ih⟩
  | @stepP2 A _ _ hp₂ _ ih =>
    rcases hp₂ with ⟨r, r', hrA, hconc, hssub, hval, rfl⟩
    obtain ⟨hB, hs_ih⟩ := ih fun s hs ↦
      (Set.mem_insert_iff.mp hs).elim (· ▸ hconc.symm ▸ hA r hrA) fun h ↦ hA s h.1
    have hdiff := hd A {r} fun _ ht hm ↦ hF r (Set.mem_singleton_iff.mp ht ▸ hm) (hA r hrA)
    exact ⟨hB, .stepP2 ⟨r, r', Or.inl hrA, hconc, hssub, hval, by rw [Set.insert_union, hdiff]⟩
      hs_ih⟩
  | @stepP3 A _ _ hp₃ _ ih =>
    rcases hp₃ with ⟨r₁, r₂, hr₁A, hr₂A, hconc, rfl⟩ | ⟨r₁, r₂, hr₁₂A, hconc, rfl⟩
    · obtain ⟨hB, hs_ih⟩ := ih fun s hs ↦
        (Set.mem_insert_iff.mp hs).elim (· ▸ by simpa using hA r₁ hr₁A) fun h ↦ hA s h.1
      have hdiff := hd A {r₁, r₂} fun _ ht hm ↦ ht.elim (fun e ↦ hF r₁ (e ▸ hm) (hA r₁ hr₁A))
        fun e ↦ hF r₂ (Set.mem_singleton_iff.mp e ▸ hm) (hA r₂ hr₂A)
      exact ⟨hB, .stepP3 (Or.inl ⟨r₁, r₂, Or.inl hr₁A, Or.inl hr₂A, hconc,
        by rw [Set.insert_union, hdiff]⟩) hs_ih⟩
    · have hr₁P : Pred r₁.conclusion := by simpa using hA _ hr₁₂A
      obtain ⟨hB, hs_ih⟩ := ih fun s hs ↦ (Set.mem_insert_iff.mp hs).elim (· ▸ hr₁P) fun hs' ↦
        (Set.mem_insert_iff.mp hs').elim (· ▸ hconc ▸ hr₁P) fun h ↦ hA s h.1
      have hdiff := hd A {r₁.mergePremises r₂} fun _ ht hm ↦
        hF _ (Set.mem_singleton_iff.mp ht ▸ hm) (hA _ hr₁₂A)
      exact ⟨hB, .stepP3 (Or.inr ⟨r₁, r₂, Or.inl hr₁₂A, hconc,
        by rw [Set.insert_union, Set.insert_union, hdiff]⟩) hs_ih⟩

/-- Componentwise `ThreeStreamlines` across a finite disjoint-conclusion indexed union. -/
theorem streamlines_biUnion [L.Structure (Fin 3)] {ι : Type*} (s : Finset ι)
    (A B : ι → Set (ThreeRuleSchema L P)) (C : ι → ThreeSequent L P) (hC : Function.Injective C)
    (hA : ∀ i ∈ s, ThreeStreamlines (A i) (B i) ∧ ∀ r ∈ A i, r.conclusion = C i) :
    ThreeStreamlines (⋃ i ∈ s, A i) (⋃ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]; exact .refl ∅
  | @insert a t hat ih =>
    simp only [Finset.set_biUnion_insert]
    have ha := hA a (Finset.mem_insert_self a t)
    have ht := ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    have hdisj {r} (hr : r ∈ A a) {r'} (hr' : r' ∈ ⋃ i ∈ t, A i) :
        r.conclusion ≠ r'.conclusion := by
      rcases Set.mem_iUnion₂.mp hr' with ⟨b, hb, hrb⟩
      rw [ha.2 r hr, (hA b (Finset.mem_insert_of_mem hb)).2 r' hrb]
      exact hC.ne fun e ↦ hat (e ▸ hb)
    obtain ⟨hB₁, hs₁⟩ := streamlines_union_frame (Pred := fun X ↦ ∃ r ∈ A a, r.conclusion = X)
      ha.1 (fun r hr ↦ ⟨r, hr, rfl⟩) fun _ hr' ⟨_, hr, e⟩ ↦ hdisj hr hr' e
    obtain ⟨_, hs₂⟩ := streamlines_union_frame (Pred := fun X ↦ ∀ r ∈ A a, r.conclusion ≠ X) ht
      (fun _ hr' _ hr e ↦ hdisj hr hr' e) fun _ hr hall ↦
        let ⟨r₀, hr₀, e₀⟩ := hB₁ _ hr; hall r₀ hr₀ e₀
    rw [Set.union_comm _ (B a), Set.union_comm _ (B a)] at hs₂
    exact threeStreamlines_trans hs₁ hs₂

/-- Eliminates a list of subsumed rules sharing `s.conclusion` via repeated `(P1)` steps. -/
theorem stepP1_foldr [L.Structure (Fin 3)] (s : ThreeRuleSchema L P)
    (l : List (ThreeRuleSchema L P))
    (hl : ∀ r ∈ l, r.conclusion = s.conclusion ∧ ∀ W ∈ s.premises, ∃ Y ∈ r.premises, Y ≤ W) :
    ThreeStreamlines (insert s (l.foldr insert (∅ : Set (ThreeRuleSchema L P)))) {s} := by
  induction l with
  | nil => rw [List.foldr_nil, insert_empty_eq_singleton]; exact .refl {s}
  | cons r tl ih =>
    let G := tl.foldr insert (∅ : Set (ThreeRuleSchema L P))
    have hr := hl r List.mem_cons_self
    have hder : r.Derivable (insert s G) false := fun G' hGG' _ _ ctx σ hprem ↦ by
      rw [hr.1]; refine (ThreeRuleSchema.derivable_of_mem (hGG' (Set.mem_insert s G))).applyRule
        ctx σ fun W hW ↦ ?_
      obtain ⟨Y, hY, hYW⟩ := hr.2 W hW
      refine (hprem Y hY).weakenSequent (sup_le_sup_left (fun ν _ hφ ↦ ?_) ctx)
      rcases ThreeSequent.mem_comp_mapSubst_iff.mp hφ with ⟨ψ, hψ, rfl⟩
      exact ThreeSequent.mem_comp_mapSubst_iff.mpr ⟨ψ, hYW ν hψ, rfl⟩
    have ih' := ih fun t ht ↦ hl t (List.mem_cons_of_mem r ht)
    dsimp only [List.foldr_cons]; rw [Set.insert_comm]
    by_cases hmem : r ∈ insert s G
    · rwa [Set.insert_eq_of_mem hmem]
    · have hdiff : insert r (insert s G) \ {r} = insert s G := by
        ext t; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; grind
      exact .stepP1 ⟨r, Set.mem_insert _ _, hdiff.symm, hdiff.symm ▸ hder⟩ ih'

/-- Single `(P2)` premise-strengthening step at the head of an `insert` rule set. -/
theorem stepP2_cons [L.Structure (Fin 3)] {r r' : ThreeRuleSchema L P}
    {G G' : Set (ThreeRuleSchema L P)} (hrnG : r ∉ G) (hconc : r'.conclusion = r.conclusion)
    (hssub : r'.premises ⊂ r.premises) (hval : r'.Valid)
    (hs : ThreeStreamlines (insert r' G) G') : ThreeStreamlines (insert r G) G' :=
  have hdiff : insert r' (insert r G \ {r}) = insert r' G := by
    ext s; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]; grind
  .stepP2 ⟨r, r', Set.mem_insert r G, hconc, hssub, hval, hdiff.symm⟩ hs

/-- Single `(P3)` premise-merging step on the first two rules of an `insert` rule set. -/
theorem stepP3_cons [L.Structure (Fin 3)] {r₁ r₂ : ThreeRuleSchema L P}
    {G G' : Set (ThreeRuleSchema L P)} (hr₁nG : r₁ ∉ G) (hr₂nG : r₂ ∉ G)
    (hconc : r₁.conclusion = r₂.conclusion)
    (hs : ThreeStreamlines (insert (r₁.mergePremises r₂) G) G') :
    ThreeStreamlines (insert r₁ (insert r₂ G)) G' :=
  have hset : insert (r₁.mergePremises r₂) (insert r₁ (insert r₂ G) \ {r₁, r₂}) =
      insert (r₁.mergePremises r₂) G := by
    ext s; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]; grind
  .stepP3 (Or.inl ⟨r₁, r₂, Set.mem_insert _ _,
    Set.mem_insert_of_mem _ (Set.mem_insert _ _), hconc, hset.symm⟩) hs

end GenericStreamliningHelpers

end Papers.arxiv_2401_03274
