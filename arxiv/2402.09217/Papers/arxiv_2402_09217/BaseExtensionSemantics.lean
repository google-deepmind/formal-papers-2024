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

public import PaperLib.Logic.Substructural.BunchedLogic.BaseExtension
public import PaperLib.Logic.Substructural.BunchedLogic.Bunch
public import PaperLib.Logic.Substructural.BunchedLogic.Completeness
public import PaperLib.Logic.Intuitionistic.BaseExtension
public import Papers.arxiv_2402_09217.Prerequisites.Logic.LinearLogic.BaseExtension

import Mathlib.Data.Finset.Basic
import Mathlib.Order.Heyting.Basic

/-!
# Proof-Theoretic Semantics: Base-Extension Semantics

Formalization of Section 2 of Alexander V. Gheorghiu, Tao Gu, and David J. Pym,
*Inferentialist Resource Semantics* (`arXiv:2402.09217v6`,
`mfps.tex`), proved entirely from standard Lean axioms:

1. **Intuitionistic Propositional Logic (`ipl_provable_iff_baseEntails`,
   `ipl_infinite_context_counterexample`, `ipl_sandqvist_or_not_meta_or`,
   `ipl_naive_or_incomplete`, `ipl_or_iff_second_order_atom`)**: Sandqvist's completeness over
   finite contexts, infinite-context counterexample over `ℕ`, elimination-style vs meta-level
   disjunction (with Piecha et al.'s incompleteness witness and Prawitz's second-order atomic
   characterization), and base-extension context consequence.
2. **Intuitionistic Multiplicative-Additive Linear Logic (`ll_empty_baseDerives_iff`,
   `imall_deriv_iff_baseEntails`, `imall_printed_tensor_counterexample`,
   `imall_printed_zero_counterexample`)**: substructural atomic derivability in Bierman–Negri
   bases, soundness and completeness for IMALL, and counterexamples to the two printed clauses in
   Figure 2 for `⊗` and `0`.
3. **The Logic of Bunched Implications & Fragment Embeddings (`IsSubBunch`,
   `bi_subbunch_occurrence_sensitive`, `bi_contextual_bunch_single_hole_equiv`,
   `bi_deriv_iff_baseEntails`, `bi_mul_context_vs_mand_formula`, `ipl_provable_iff_biDeriv`,
   `imllDeriv_to_imallDeriv`, `imllDeriv_to_biDeriv`)**: occurrence-sensitive sub-bunches,
   single-hole contextual bunches, coherent equivalence, bunch-extension reflexivity, atomic cut
   correspondences, soundness and completeness of BI base-extension semantics, strict separation
   between `(,)` context splitting and `(*)` formula support, conservative embedding of IPL into
   BI, and sound embeddings of IMLL into both IMALL and BI.

## Main declarations

- `Papers.arxiv_2402_09217.ipl_provable_iff_baseEntails`,
  `Papers.arxiv_2402_09217.allAtomsCtx`,
  `Papers.arxiv_2402_09217.ipl_infinite_context_counterexample`,
  `Papers.arxiv_2402_09217.sandqvistDisjBase`,
  `Papers.arxiv_2402_09217.ipl_sandqvist_or_not_meta_or`,
  `Papers.arxiv_2402_09217.NaiveOrSupports`, `Papers.arxiv_2402_09217.NaiveOrEntails`,
  `Papers.arxiv_2402_09217.ipl_naive_or_incomplete`,
  `Papers.arxiv_2402_09217.ipl_or_iff_second_order_atom`,
  `Papers.arxiv_2402_09217.ipl_entailsIn_iff_base_extension`
- `Papers.arxiv_2402_09217.ll_empty_baseDerives_iff`,
  `Papers.arxiv_2402_09217.ll_substructural_contrast`,
  `Papers.arxiv_2402_09217.imall_deriv_iff_baseEntails`,
  `Papers.arxiv_2402_09217.PrintedIMALLTensorClause`,
  `Papers.arxiv_2402_09217.imall_printed_tensor_counterexample`,
  `Papers.arxiv_2402_09217.PrintedIMALLZeroClause`,
  `Papers.arxiv_2402_09217.imall_printed_zero_counterexample`
- `Papers.arxiv_2402_09217.IsSubBunch`,
  `Papers.arxiv_2402_09217.bi_subbunch_occurrence_sensitive`,
  `Papers.arxiv_2402_09217.bi_contextual_bunch_single_hole_equiv`,
  `Papers.arxiv_2402_09217.bi_coherent_equivalence_setoid`,
  `Papers.arxiv_2402_09217.bi_bunchExt_refl`,
  `Papers.arxiv_2402_09217.bi_deriv_iff_baseEntails`,
  `Papers.arxiv_2402_09217.bi_mul_context_vs_mand_formula`,
  `Papers.arxiv_2402_09217.iplToBI`, `Papers.arxiv_2402_09217.listToAddBunch`,
  `Papers.arxiv_2402_09217.ipl_provable_iff_biDeriv`,
  `Papers.arxiv_2402_09217.ipl_baseEntails_iff_bi_baseEntails`,
  `Papers.arxiv_2402_09217.IMLLFormula`, `Papers.arxiv_2402_09217.IMLLDeriv`,
  `Papers.arxiv_2402_09217.imllToIMALL`, `Papers.arxiv_2402_09217.imllToBI`,
  `Papers.arxiv_2402_09217.listToMulBunch`,
  `Papers.arxiv_2402_09217.imllDeriv_to_imallDeriv`,
  `Papers.arxiv_2402_09217.imllDeriv_to_biDeriv`

## Source correspondence

- `mfps.tex`: Section 2 (`\label{sec:b-es}`, lines 171–190),
  Section 2.1 (`\label{sec:b-es:ipl}`, lines 191–298), Section 2.2 (`\label{sec:b-es:ll}`, lines
  300–400), and Section 2.3
  (`\label{sec:b-es:bi}`, lines 448–652).

## Formalization Notes

1. **Infinite vs finite contexts in Sandqvist's IPL completeness (`mfps.tex`, lines 193,
   262–264)**: Over `ℕ`, `allAtomsCtx` semantically entails `⊥` yet `allAtomsCtx ⊬ ⊥` in IPL
   (`ipl_infinite_context_counterexample`); completeness holds for finite contexts.
2. **Consequent base in Figure 2 `(⊗)` clause (`mfps.tex`, line 358)**: Printing `B` rather than
   the extension `X ⊇ B` in `⊩_B^{S , U} p` fails on `{var 0} + {var 1} ⊢ var 0 ⊗ var 1` at
   `B = ∅`, `S = {0} + {1}` (`imall_printed_tensor_counterexample`).
3. **Omitted surrounding resource multiset in Figure 2 `(0)` clause (`mfps.tex`, line 364)**:
   Omitting surrounding resources `U` in `S ⊢_B p` fails soundness on `{0, var 0} ⊢ var 1`
   (`imall_printed_zero_counterexample`).
-/

public section

universe u

namespace Papers.arxiv_2402_09217

open IntFormula LinearLogic PaperLib.BunchedLogic

/-! ### Base-Extension Semantics for Intuitionistic Propositional Logic -/

/-- Sandqvist's soundness and completeness equivalence for Intuitionistic Propositional Logic over
an infinite atom carrier and finite contexts `Γ : Finset (IntFormula α)`. -/
theorem ipl_provable_iff_baseEntails {α : Type u} [Infinite α]
    (Γ : Finset (IntFormula α)) (φ : IntFormula α) :
    IntProvable (↑Γ : Set (IntFormula α)) φ ↔
      IntFormula.BaseEntails (↑Γ : Set (IntFormula α)) φ :=
  IntFormula.intProvable_iff_baseEntails

/-- Empty-context specialization of Sandqvist's equivalence over an infinite atom carrier. -/
theorem ipl_provable_empty_iff_baseEntails {α : Type u} [Infinite α] (φ : IntFormula α) :
    IntProvable (∅ : Set (IntFormula α)) φ ↔
      IntFormula.BaseEntails (∅ : Set (IntFormula α)) φ := by
  simpa using ipl_provable_iff_baseEntails (∅ : Finset (IntFormula α)) φ

/-- Concrete non-vacuity witness on `ℕ` for IPL provability and base-extension consequence. -/
theorem ipl_nonvacuity_nat :
    IntProvable (∅ : Set (IntFormula ℕ)) ((IntFormula.var 0).imp (.var 0)) ∧
      ¬ IntProvable (∅ : Set (IntFormula ℕ)) .bot ∧
      IntFormula.BaseEntails (∅ : Set (IntFormula ℕ)) ((IntFormula.var 0).imp (.var 0)) ∧
      ¬ IntFormula.BaseEntails (∅ : Set (IntFormula ℕ)) .bot :=
  ⟨IntProvable.imp_refl (.var 0), IntProvable.not_intProvable_empty_bot,
   (ipl_provable_empty_iff_baseEntails _).mp (IntProvable.imp_refl (.var 0)),
   mt (ipl_provable_empty_iff_baseEntails _).mpr IntProvable.not_intProvable_empty_bot⟩

/-- Infinite context consisting of all atomic formulas `var n` over `ℕ`. -/
def allAtomsCtx : Set (IntFormula ℕ) := Set.range IntFormula.var
/-- Unfolding equation for `allAtomsCtx`. -/
theorem allAtomsCtx_def : allAtomsCtx = Set.range IntFormula.var := by rfl
/-- Membership characterization for `allAtomsCtx`. -/
@[simp] theorem mem_allAtomsCtx_iff (φ : IntFormula ℕ) :
    φ ∈ allAtomsCtx ↔ ∃ n : ℕ, IntFormula.var n = φ := Iff.rfl

/-- Over the denumerable atom set `ℕ`, the infinite context `allAtomsCtx` of all atomic formulas
semantically entails `⊥` in Sandqvist's base-extension semantics, yet `⊥` is not
intuitionistically provable from `allAtomsCtx`. -/
theorem ipl_infinite_context_counterexample :
    IntFormula.BaseEntails allAtomsCtx .bot ∧ ¬ IntProvable allAtomsCtx .bot := by
  refine ⟨?_, fun hprov ↦ ?_⟩
  · rw [IntFormula.baseEntails_iff]; intro B; rw [IntFormula.baseEntailsIn_iff]; intro C _ hC
    rw [IntFormula.baseSupports_bot]; intro n
    exact (IntFormula.baseSupports_var C n).mp
      (IntFormula.baseSupportsCtx_iff.mp hC (.var n) (mem_allAtomsCtx_iff _ |>.mpr ⟨n, rfl⟩))
  · have hv : IntFormula.ModelsTheory (fun _ : ℕ ↦ (⊤ : Bool)) allAtomsCtx := by
      rw [IntFormula.modelsTheory_iff]; rintro _ ⟨n, rfl⟩; simp [IntFormula.eval_var]
    have hbot := hprov.eval_eq_top hv; simp [IntFormula.eval_bot] at hbot

/-- Atomic base witnessing that Sandqvist's disjunction clause supports `p ∨ q` without supporting
`p` or `q`: every atom `s` is inferred whenever `s` is derivable from `{p}` and from `{q}`. -/
def sandqvistDisjBase {α : Type u} (p q : α) : IntFormula.AtomicBase α :=
  { r | ∃ s : α, r = IntFormula.AtomicRule.rule s [({p}, s), ({q}, s)] }
/-- Unfolding equation for `sandqvistDisjBase`. -/
theorem sandqvistDisjBase_def {α : Type u} (p q : α) :
    sandqvistDisjBase p q =
      { r | ∃ s : α, r = IntFormula.AtomicRule.rule s [({p}, s), ({q}, s)] } := by rfl
/-- Membership characterization for `sandqvistDisjBase`. -/
@[simp] theorem mem_sandqvistDisjBase_iff {α : Type u} {p q : α} {r : IntFormula.AtomicRule α} :
    r ∈ sandqvistDisjBase p q ↔
      ∃ s : α, r = IntFormula.AtomicRule.rule s [({p}, s), ({q}, s)] := Iff.rfl

private theorem sandqvistDisjBase_derives_inv {α : Type u} {p q : α} (hpq : p ≠ q)
    {P : Set α} {s : α} (h : IntFormula.BaseDerives (sandqvistDisjBase p q) P s) :
    s ∈ P ∨ (p ∈ P ∧ q ∈ P) := by
  induction h with
  | ref hs => exact Or.inl hs
  | axiomApp hb =>
    obtain ⟨_, ht⟩ := mem_sandqvistDisjBase_iff.mp hb
    exact absurd (IntFormula.AtomicRule.axiom_eq_rule_iff.mp ht).2 (by simp)
  | @ruleApp P₀ s₀ _ hb _ ih =>
    obtain ⟨_, ht⟩ := mem_sandqvistDisjBase_iff.mp hb
    rcases IntFormula.AtomicRule.rule_inj.mp ht with ⟨rfl, rfl⟩
    by_cases hsP : s₀ ∈ P₀
    · exact Or.inl hsP
    · have h₁ : s₀ = p ∨ q ∈ P₀ := by
        rcases ih ({p}, s₀) (by simp) with (hs | hs) | ⟨_, hq | hq⟩
        · exact absurd hs hsP
        · exact Or.inl (Set.mem_singleton_iff.mp hs)
        · exact Or.inr hq
        · exact absurd (Set.mem_singleton_iff.mp hq).symm hpq
      have h₂ : s₀ = q ∨ p ∈ P₀ := by
        rcases ih ({q}, s₀) (by simp) with (hs | hs) | ⟨hp | hp, _⟩
        · exact absurd hs hsP
        · exact Or.inl (Set.mem_singleton_iff.mp hs)
        · exact Or.inr hp
        · exact absurd (Set.mem_singleton_iff.mp hp) hpq
      rcases h₁ with rfl | hqP <;> rcases h₂ with hsq | hpP
      · exact absurd hsq hpq
      · exact absurd hpP hsP
      · exact absurd (hsq ▸ hqP) hsP
      · exact Or.inr ⟨hpP, hqP⟩

/-- Sandqvist's elimination-style disjunction clause supports `var p ∨ var q` in
`sandqvistDisjBase p q` even though neither `var p` nor `var q` is supported when `p ≠ q`. -/
theorem ipl_sandqvist_or_not_meta_or {α : Type u} {p q : α} (hpq : p ≠ q) :
    IntFormula.BaseSupports (sandqvistDisjBase p q) ((IntFormula.var p).or (.var q)) ∧
      ¬ IntFormula.BaseSupports (sandqvistDisjBase p q) (.var p) ∧
      ¬ IntFormula.BaseSupports (sandqvistDisjBase p q) (.var q) := by
  refine ⟨?_, fun hp ↦ ?_, fun hq ↦ ?_⟩
  · rw [IntFormula.baseSupports_or]; intro C hBC s hp hq
    have hp' : IntFormula.BaseDerives C (∅ ∪ {p}) s := by
      have h1 := hp (insert (.axiom p) C) (Set.subset_insert _ _) (.axiomApp (Set.mem_insert _ _))
      rw [IntFormula.baseSupports_var, IntFormula.BaseDerives.insert_axiom_iff] at h1
      simpa using h1
    have hq' : IntFormula.BaseDerives C (∅ ∪ {q}) s := by
      have h2 := hq (insert (.axiom q) C) (Set.subset_insert _ _) (.axiomApp (Set.mem_insert _ _))
      rw [IntFormula.baseSupports_var, IntFormula.BaseDerives.insert_axiom_iff] at h2
      simpa using h2
    refine .ruleApp (hBC (mem_sandqvistDisjBase_iff.mpr ⟨s, rfl⟩)) fun pr hpr ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl
    · exact hp'
    · exact hq'
  · rcases sandqvistDisjBase_derives_inv hpq hp with h | ⟨h, _⟩ <;> exact h
  · rcases sandqvistDisjBase_derives_inv hpq hq with h | ⟨_, h⟩ <;> exact h

/-- Variant support relation replacing Sandqvist's elimination-style disjunction clause with the
naive meta-level disjunction `NaiveOrSupports B φ ∨ NaiveOrSupports B ψ`. -/
def NaiveOrSupports {α : Type u} (B : IntFormula.AtomicBase α) : IntFormula α → Prop
  | .var p => IntFormula.BaseDerives B ∅ p
  | .bot => ∀ p : α, IntFormula.BaseDerives B ∅ p
  | .and φ ψ => NaiveOrSupports B φ ∧ NaiveOrSupports B ψ
  | .or φ ψ => NaiveOrSupports B φ ∨ NaiveOrSupports B ψ
  | .imp φ ψ => ∀ C : IntFormula.AtomicBase α, B ⊆ C → NaiveOrSupports C φ → NaiveOrSupports C ψ

@[simp] theorem naiveOrSupports_var {α : Type u} (B : IntFormula.AtomicBase α) (p : α) :
    NaiveOrSupports B (.var p) ↔ IntFormula.BaseDerives B ∅ p := Iff.rfl
@[simp] theorem naiveOrSupports_bot {α : Type u} (B : IntFormula.AtomicBase α) :
    NaiveOrSupports B .bot ↔ ∀ p : α, IntFormula.BaseDerives B ∅ p := Iff.rfl
@[simp] theorem naiveOrSupports_and {α : Type u} (B : IntFormula.AtomicBase α)
    (φ ψ : IntFormula α) :
    NaiveOrSupports B (φ.and ψ) ↔ NaiveOrSupports B φ ∧ NaiveOrSupports B ψ := Iff.rfl
@[simp] theorem naiveOrSupports_or {α : Type u} (B : IntFormula.AtomicBase α)
    (φ ψ : IntFormula α) :
    NaiveOrSupports B (φ.or ψ) ↔ NaiveOrSupports B φ ∨ NaiveOrSupports B ψ := Iff.rfl
@[simp] theorem naiveOrSupports_imp {α : Type u} (B : IntFormula.AtomicBase α)
    (φ ψ : IntFormula α) :
    NaiveOrSupports B (φ.imp ψ) ↔
      ∀ C : IntFormula.AtomicBase α, B ⊆ C → NaiveOrSupports C φ → NaiveOrSupports C ψ := Iff.rfl

/-- Entailment across all atomic bases under the naive meta-level disjunction clause. -/
def NaiveOrEntails {α : Type u} (Γ : Set (IntFormula α)) (φ : IntFormula α) : Prop :=
  ∀ B : IntFormula.AtomicBase α, (∀ γ ∈ Γ, NaiveOrSupports B γ) → NaiveOrSupports B φ
/-- Unfolding equation for `NaiveOrEntails`. -/
theorem naiveOrEntails_def {α : Type u} (Γ : Set (IntFormula α)) (φ : IntFormula α) :
    NaiveOrEntails Γ φ =
      ∀ B : IntFormula.AtomicBase α, (∀ γ ∈ Γ, NaiveOrSupports B γ) → NaiveOrSupports B φ := by
  rfl
/-- Characterization of `NaiveOrEntails`. -/
@[simp] theorem naiveOrEntails_iff {α : Type u} {Γ : Set (IntFormula α)} {φ : IntFormula α} :
    NaiveOrEntails Γ φ ↔
      ∀ B : IntFormula.AtomicBase α, (∀ γ ∈ Γ, NaiveOrSupports B γ) → NaiveOrSupports B φ :=
  Iff.rfl

private def piechaWitnessFormula : IntFormula ℕ :=
  ((IntFormula.var 0).imp ((IntFormula.var 1).or (.var 2))).imp
    (((IntFormula.var 0).imp (.var 1)).or ((IntFormula.var 0).imp (.var 2)))

private def piechaBaseB : IntFormula.AtomicBase ℕ :=
  { r | ∃ s : ℕ, r = IntFormula.AtomicRule.rule s [(∅, 0), ({1}, s), ({2}, s)] }

private def piechaBaseC : IntFormula.AtomicBase ℕ :=
  piechaBaseB ∪
    { IntFormula.AtomicRule.rule 3 [({0}, 1)], IntFormula.AtomicRule.rule 3 [({0}, 2)] }

private theorem piechaBaseC_subset_pair {a : ℕ} (ha : a = 1 ∨ a = 2) {P : Set ℕ} {s : ℕ}
    (h : IntFormula.BaseDerives piechaBaseC P s) : P ⊆ {0, a} → s = 0 ∨ s = a ∨ s = 3 := by
  induction h with
  | ref hs =>
    intro hP; rcases hP hs with rfl | hm
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Set.mem_singleton_iff.mp hm))
  | axiomApp hb =>
    intro _; rcases hb with ⟨_, ht⟩ | hb | hb <;>
      exact absurd (IntFormula.AtomicRule.axiom_eq_rule_iff.mp ‹_›).2 (by simp)
  | @ruleApp P₀ s₀ _ hb _ ih =>
    intro hP; rcases hb with ⟨_, ht⟩ | hb | hb
    · rcases IntFormula.AtomicRule.rule_inj.mp ht with ⟨rfl, rfl⟩
      refine ih ({a}, s₀) (by rcases ha with rfl | rfl <;> simp)
        (Set.union_subset hP fun x hx ↦ ?_)
      rw [Set.mem_singleton_iff.mp hx]; simp
    · rcases IntFormula.AtomicRule.rule_inj.mp hb with ⟨rfl, _⟩; exact Or.inr (Or.inr rfl)
    · rcases IntFormula.AtomicRule.rule_inj.mp hb with ⟨rfl, _⟩; exact Or.inr (Or.inr rfl)

private theorem piechaBaseC_not_empty {P : Set ℕ} {s : ℕ}
    (h : IntFormula.BaseDerives piechaBaseC P s) : P = ∅ → False := by
  induction h with
  | ref hs => rintro rfl; exact hs
  | axiomApp hb =>
    intro _; rcases hb with ⟨_, ht⟩ | hb | hb <;>
      exact absurd (IntFormula.AtomicRule.axiom_eq_rule_iff.mp ‹_›).2 (by simp)
  | @ruleApp _ _ _ hb hpre ih =>
    rintro rfl; rcases hb with ⟨_, ht⟩ | hb | hb
    · rcases IntFormula.AtomicRule.rule_inj.mp ht with ⟨rfl, rfl⟩
      exact ih (∅, 0) (by simp) (Set.empty_union ∅)
    · rcases IntFormula.AtomicRule.rule_inj.mp hb with ⟨rfl, rfl⟩
      have h01 := hpre ({0}, 1) (by simp); rw [Set.empty_union] at h01
      have hm := piechaBaseC_subset_pair (Or.inr rfl) h01
        (fun x hx ↦ by simp [Set.mem_singleton_iff.mp hx]); omega
    · rcases IntFormula.AtomicRule.rule_inj.mp hb with ⟨rfl, rfl⟩
      have h02 := hpre ({0}, 2) (by simp); rw [Set.empty_union] at h02
      have hm := piechaBaseC_subset_pair (Or.inl rfl) h02
        (fun x hx ↦ by simp [Set.mem_singleton_iff.mp hx]); omega

/-- Piecha et al. incompleteness witness for the naive meta-level disjunction clause: there exists
an intuitionistic formula over `ℕ` that is valid across all atomic bases under `NaiveOrSupports`
yet is not intuitionistically provable. -/
theorem ipl_naive_or_incomplete :
    ∃ φ : IntFormula ℕ, NaiveOrEntails ∅ φ ∧ ¬ IntProvable ∅ φ := by
  refine ⟨piechaWitnessFormula, ?_, fun hprov ↦ ?_⟩
  · rw [naiveOrEntails_iff]; intro B _ C _ hC
    rcases hC (insert (.axiom 0) C) (Set.subset_insert _ _) (.axiomApp (Set.mem_insert _ _))
      with h1 | h2 <;>
      rw [naiveOrSupports_var, IntFormula.BaseDerives.insert_axiom_iff] at *
    · exact Or.inl fun E hCE hE0 ↦ IntFormula.BaseDerives.cut hE0 (h1.mono_base hCE)
    · exact Or.inr fun E hCE hE0 ↦ IntFormula.BaseDerives.cut hE0 (h2.mono_base hCE)
  · have hB := IntFormula.baseEntails_empty_iff.mp hprov.baseEntails piechaBaseB
    have hAnt : IntFormula.BaseSupports piechaBaseB
        ((IntFormula.var 0).imp ((IntFormula.var 1).or (.var 2))) := by
      intro C hBC hC0 D hCD s h1 h2
      have hd1 : IntFormula.BaseDerives D (∅ ∪ {1}) s := by
        have h := h1 (insert (.axiom 1) D) (Set.subset_insert _ _)
          (.axiomApp (Set.mem_insert _ _))
        rw [IntFormula.BaseDerives.insert_axiom_iff] at h; simpa using h
      have hd2 : IntFormula.BaseDerives D (∅ ∪ {2}) s := by
        have h := h2 (insert (.axiom 2) D) (Set.subset_insert _ _)
          (.axiomApp (Set.mem_insert _ _))
        rw [IntFormula.BaseDerives.insert_axiom_iff] at h; simpa using h
      refine .ruleApp (hCD (hBC ⟨s, rfl⟩)) fun pr hpr ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl
      · simpa using hC0.mono_base hCD
      · exact hd1
      · exact hd2
    have h3 : IntFormula.BaseDerives piechaBaseC ∅ 3 := by
      refine hB piechaBaseB Set.Subset.rfl hAnt piechaBaseC Set.subset_union_left 3
        (fun D hCD hD1 ↦ ?_) (fun D hCD hD2 ↦ ?_)
      · have h := hD1 (insert (.axiom 0) D) (Set.subset_insert _ _)
          (.axiomApp (Set.mem_insert _ _))
        rw [IntFormula.baseSupports_var, IntFormula.BaseDerives.insert_axiom_iff] at h
        refine .ruleApp (hCD (Or.inr (Set.mem_insert _ _))) fun pr hpr ↦ ?_
        rw [List.mem_singleton.mp hpr]; simpa using h
      · have h := hD2 (insert (.axiom 0) D) (Set.subset_insert _ _)
          (.axiomApp (Set.mem_insert _ _))
        rw [IntFormula.baseSupports_var, IntFormula.BaseDerives.insert_axiom_iff] at h
        refine .ruleApp (hCD (Or.inr (Set.mem_insert_of_mem _ rfl))) fun pr hpr ↦ ?_
        rw [List.mem_singleton.mp hpr]; simpa using h
    exact piechaBaseC_not_empty h3 rfl

/-- Prawitz's second-order characterization of Sandqvist's disjunction clause over atomic
propositions: `B` supports `φ ∨ ψ` if and only if for every atom `p`, `B` supports
`(φ → p) → ((ψ → p) → p)`. -/
theorem ipl_or_iff_second_order_atom {α : Type u} (B : IntFormula.AtomicBase α)
    (φ ψ : IntFormula α) :
    IntFormula.BaseSupports B (φ.or ψ) ↔
      ∀ p : α, IntFormula.BaseSupports B ((φ.imp (.var p)).imp ((ψ.imp (.var p)).imp (.var p))) :=
  ⟨fun h p _ hBC₁ hφ C₂ hC₁₂ hψ ↦ h C₂ (hBC₁.trans hC₁₂) p (hφ.mono_base hC₁₂) hψ,
   fun h C hBC p hφ hψ ↦ h p C hBC hφ C Set.Subset.rfl hψ⟩

/-- Base-extension characterization of non-empty context entailment in IPL, together with the
semantic deduction equivalence for context extension. -/
theorem ipl_entailsIn_iff_base_extension {α : Type u} (B : IntFormula.AtomicBase α)
    (Γ : Set (IntFormula α)) (φ ψ : IntFormula α) :
    (IntFormula.BaseEntailsIn B Γ φ ↔
      ∀ X : IntFormula.AtomicBase α, B ⊆ X →
        IntFormula.BaseSupportsCtx X Γ → IntFormula.BaseSupports X φ) ∧
    (IntFormula.BaseEntailsIn B (insert φ Γ) ψ ↔ IntFormula.BaseEntailsIn B Γ (φ.imp ψ)) :=
  ⟨IntFormula.baseEntailsIn_iff, IntFormula.baseEntailsIn_insert_iff⟩

/-! ### Base-Extension Semantics for IMALL -/

/-- In the empty linear atomic base `∅`, atomic derivability `S ⊢_∅ p` holds if and only if the
resource multiset `S` is the singleton `{p}`. -/
theorem ll_empty_baseDerives_iff {α : Type u} (S : Multiset α) (p : α) :
    LinearBaseDerives (∅ : LinearAtomicBase α) S p ↔ S = {p} := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .ref p⟩
  cases h with
  | ref => rfl
  | axiomApp hm | ruleApp hm => exact False.elim hm

/-- Substructural contrast between IPL and IMALL atomic derivability in the empty base: IPL admits
atomic weakening `{p, q} ⊢_∅ p`, whereas linear atomic derivability rejects both extra resources
`{p} + {q} ⊬_∅ p` and empty resources `0 ⊬_∅ p`. -/
theorem ll_substructural_contrast {α : Type u} (p q : α) :
    IntFormula.BaseDerives (∅ : IntFormula.AtomicBase α) {p, q} p ∧
      ¬ LinearBaseDerives (∅ : LinearAtomicBase α) ({p} + {q}) p ∧
      ¬ LinearBaseDerives (∅ : LinearAtomicBase α) 0 p := by
  refine ⟨.ref (Set.mem_insert p {q}), fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · have hc := congrArg Multiset.card ((ll_empty_baseDerives_iff _ p).mp h); simp at hc

/-- Gheorghiu–Gu–Pym / Buzoku soundness and completeness equivalence for IMALL over an infinite
atom carrier. -/
theorem imall_deriv_iff_baseEntails {α : Type u} [Infinite α]
    (Γ : Multiset (IMALLFormula α)) (φ : IMALLFormula α) :
    IMALLDeriv Γ φ ↔ IMALLFormula.BaseEntails Γ φ :=
  IMALLFormula.imallDeriv_iff_baseEntails Γ φ

/-- Support characterization for `φ ⊗ ψ` in IMALL expressed via `IMALLFormula.BaseEntailsIn`,
placing the extended base `X` in the consequent `S + U ⊢_X p`. -/
theorem imall_baseSupports_tensor_iff {α : Type u} (B : LinearAtomicBase α) (S : Multiset α)
    (φ ψ : IMALLFormula α) :
    IMALLFormula.BaseSupports B S (.tensor φ ψ) ↔
      ∀ X : LinearAtomicBase α, B ⊆ X → ∀ U : Multiset α, ∀ p : α,
        IMALLFormula.BaseEntailsIn X U ({φ} + {ψ}) (.var p) → LinearBaseDerives X (S + U) p := by
  rw [IMALLFormula.baseSupports_tensor]
  refine forall_congr' fun X ↦ imp_congr_right fun _ ↦
    forall_congr' fun U ↦ forall_congr' fun p ↦ imp_congr_left ?_
  refine forall_congr' fun D ↦ imp_congr_right fun _ ↦ forall_congr' fun V ↦ ?_
  rw [IMALLFormula.baseSupportsCtx_add]
  simp only [IMALLFormula.baseSupportsCtx_singleton, IMALLFormula.baseSupports_var]

/-- Unextended-consequent variant of the IMALL `(⊗)` support clause, writing the initial base `B`
rather than the extension `X` in the consequent `S + U ⊢_B p`. -/
def PrintedIMALLTensorClause {α : Type u} (B : LinearAtomicBase α) (S : Multiset α)
    (φ ψ : IMALLFormula α) : Prop :=
  ∀ X : LinearAtomicBase α, B ⊆ X → ∀ U : Multiset α, ∀ p : α,
    IMALLFormula.BaseEntailsIn X U ({φ} + {ψ}) (.var p) → LinearBaseDerives B (S + U) p
/-- Unfolding equation for `PrintedIMALLTensorClause`. -/
theorem printedIMALLTensorClause_def {α : Type u} (B : LinearAtomicBase α) (S : Multiset α)
    (φ ψ : IMALLFormula α) :
    PrintedIMALLTensorClause B S φ ψ =
      ∀ X : LinearAtomicBase α, B ⊆ X → ∀ U : Multiset α, ∀ p : α,
        IMALLFormula.BaseEntailsIn X U ({φ} + {ψ}) (.var p) → LinearBaseDerives B (S + U) p := by
  rfl
/-- Characterization of `PrintedIMALLTensorClause`. -/
@[simp] theorem printedIMALLTensorClause_iff {α : Type u} {B : LinearAtomicBase α}
    {S : Multiset α} {φ ψ : IMALLFormula α} :
    PrintedIMALLTensorClause B S φ ψ ↔
      ∀ X : LinearAtomicBase α, B ⊆ X → ∀ U : Multiset α, ∀ p : α,
        IMALLFormula.BaseEntailsIn X U ({φ} + {ψ}) (.var p) → LinearBaseDerives B (S + U) p :=
  Iff.rfl

/-- Counterexample refuting `PrintedIMALLTensorClause`: `{var 0} + {var 1} ⊢ var 0 ⊗ var 1` is
derivable in IMALL and `{var 0} + {var 1}` is supported in `∅` by `{0} + {1}` (which also supports
`var 0 ⊗ var 1`), yet `PrintedIMALLTensorClause ∅ ({0} + {1}) (.var 0) (.var 1)` is false. -/
theorem imall_printed_tensor_counterexample :
    IMALLDeriv ({.var 0} + {.var 1} : Multiset (IMALLFormula ℕ)) (.tensor (.var 0) (.var 1)) ∧
      IMALLFormula.BaseSupportsCtx ∅ ({0} + {1}) ({.var 0} + {.var 1}) ∧
      IMALLFormula.BaseSupports ∅ ({0} + {1}) (.tensor (.var 0) (.var 1)) ∧
      ¬ PrintedIMALLTensorClause ∅ ({0} + {1}) (.var 0) (.var 1) := by
  have hder :
      IMALLDeriv ({.var 0} + {.var 1} : Multiset (IMALLFormula ℕ)) (.tensor (.var 0) (.var 1)) :=
    .tensorIntro (.id (.var 0)) (.id (.var 1))
  have hctx : IMALLFormula.BaseSupportsCtx (∅ : LinearAtomicBase ℕ) ({0} + {1})
      ({.var 0} + {.var 1}) :=
    (IMALLFormula.baseSupportsCtx_add _ _ _ _).mpr ⟨{0}, {1}, rfl,
      (IMALLFormula.baseSupportsCtx_singleton _ _ _).mpr (.ref 0),
      (IMALLFormula.baseSupportsCtx_singleton _ _ _).mpr (.ref 1)⟩
  refine ⟨hder, hctx, by simpa using hder.baseEntails ∅ ∅ Set.Subset.rfl ({0} + {1}) hctx,
    fun hprint ↦ ?_⟩
  let r : LinearAtomicRule ℕ := LinearAtomicRule.rule 2 [[(0, 0)], [(0, 1)]]
  have hent : IMALLFormula.BaseEntailsIn {r} 0 ({.var 0} + {.var 1}) (.var 2) := by
    intro D hD V hV
    obtain ⟨V₁, V₂, rfl, hV₁, hV₂⟩ := (IMALLFormula.baseSupportsCtx_add _ _ _ _).mp hV
    rw [IMALLFormula.baseSupportsCtx_singleton, IMALLFormula.baseSupports_var] at hV₁ hV₂
    rw [IMALLFormula.baseSupports_var, zero_add]
    have hr := LinearBaseDerives.ruleAppList (B := D) (p := 2)
      [(V₁, [(0, 0)]), (V₂, [(0, 1)])] (hD rfl) fun g hg pr hpr ↦ ?_
    · simpa using hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> (rw [List.mem_singleton.mp hpr]; simpa using ‹_›)
  have hbad := hprint {r} (Set.empty_subset _) 0 2 hent
  rw [add_zero, ll_empty_baseDerives_iff] at hbad
  have hcard := congrArg Multiset.card hbad; simp at hcard

/-- Unquantified variant of the IMALL `(0)` support clause, omitting surrounding resource
multisets `U`. -/
def PrintedIMALLZeroClause {α : Type u} (B : LinearAtomicBase α) (S : Multiset α) : Prop :=
  ∀ p : α, LinearBaseDerives B S p
/-- Unfolding equation for `PrintedIMALLZeroClause`. -/
theorem printedIMALLZeroClause_def {α : Type u} (B : LinearAtomicBase α) (S : Multiset α) :
    PrintedIMALLZeroClause B S = ∀ p : α, LinearBaseDerives B S p := by rfl
/-- Characterization of `PrintedIMALLZeroClause`. -/
@[simp] theorem printedIMALLZeroClause_iff {α : Type u} {B : LinearAtomicBase α}
    {S : Multiset α} :
    PrintedIMALLZeroClause B S ↔ ∀ p : α, LinearBaseDerives B S p := Iff.rfl

/-- Characterization of `0` support in IMALL quantifying over surrounding resources `U`. -/
theorem imall_baseSupports_zero_iff {α : Type u} (B : LinearAtomicBase α) (S : Multiset α) :
    IMALLFormula.BaseSupports B S .zero ↔
      ∀ U : Multiset α, PrintedIMALLZeroClause B (S + U) :=
  IMALLFormula.baseSupports_zero_iff_forall_add B S

/-- Counterexample refuting `PrintedIMALLZeroClause`: `{0, var 0} ⊢ var 1` is derivable in IMALL,
yet there exists a linear atomic base `B` on `ℕ` in which `0` satisfies
`PrintedIMALLZeroClause B 0` and `{0}` derives `0` while `{0}` fails to derive `1`. -/
theorem imall_printed_zero_counterexample :
    IMALLDeriv (.zero ::ₘ .var 0 ::ₘ 0) (.var (1 : ℕ)) ∧
      ∃ B : LinearAtomicBase ℕ,
        PrintedIMALLZeroClause B 0 ∧ LinearBaseDerives B {0} 0 ∧ ¬ LinearBaseDerives B {0} 1 :=
  IMALLFormula.not_sound_atomicZero_clause

/-! ### Base-Extension Semantics for the Logic of Bunched Implications -/

/-- A bunch `Δ` is a sub-bunch of `Γ` when `Γ` arises by plugging `Δ` into the hole of a
contextual bunch `C : BunchContext α`. -/
def IsSubBunch {α : Type u} (Δ Γ : Bunch α) : Prop := ∃ C : BunchContext α, C.fill Δ = Γ
/-- Unfolding equation for `IsSubBunch`. -/
theorem isSubBunch_def {α : Type u} (Δ Γ : Bunch α) :
    IsSubBunch Δ Γ = ∃ C : BunchContext α, C.fill Δ = Γ := by rfl
/-- Characterization of `IsSubBunch`. -/
@[simp] theorem isSubBunch_iff {α : Type u} {Δ Γ : Bunch α} :
    IsSubBunch Δ Γ ↔ ∃ C : BunchContext α, C.fill Δ = Γ := Iff.rfl
/-- Reflexivity of the sub-bunch relation via `BunchContext.hole`. -/
@[refl] theorem IsSubBunch.refl {α : Type u} (Γ : Bunch α) : IsSubBunch Γ Γ := ⟨.hole, rfl⟩
/-- Transitivity of the sub-bunch relation via `BunchContext.comp`. -/
theorem IsSubBunch.trans {α : Type u} {Θ Δ Γ : Bunch α}
    (h₁ : IsSubBunch Θ Δ) (h₂ : IsSubBunch Δ Γ) : IsSubBunch Θ Γ := by
  obtain ⟨C₁, rfl⟩ := h₁; obtain ⟨C₂, rfl⟩ := h₂
  exact ⟨C₂.comp C₁, BunchContext.fill_comp C₂ C₁ Θ⟩

/-- Occurrence sensitivity of sub-bunches: in the multiplicative bunch `Δ , Δ`, the left-hole
context `(·) , Δ` and right-hole context `Δ , (·)` both witness `Δ` as a sub-bunch of `Δ , Δ`,
yet substituting any `Δ' ≠ Δ` produces distinct bunches `Δ' , Δ ≠ Δ , Δ'`. -/
theorem bi_subbunch_occurrence_sensitive {α : Type u} {Δ Δ' : Bunch α} (hne : Δ ≠ Δ') :
    let C₁ : BunchContext α := .mulLeft .hole Δ
    let C₂ : BunchContext α := .mulRight Δ .hole
    C₁.fill Δ = .mul Δ Δ ∧ C₂.fill Δ = .mul Δ Δ ∧ C₁ ≠ C₂ ∧ C₁.fill Δ' ≠ C₂.fill Δ' := by
  refine ⟨rfl, rfl, nofun, fun heq ↦ ?_⟩
  simp only [BunchContext.fill_mulLeft, BunchContext.fill_mulRight, BunchContext.fill_hole,
    Bunch.mul.injEq] at heq
  exact hne heq.1.symm

/-- Canonical bijection between contextual bunches `BunchContext α` and bunches over `Option α`
containing a single hole `none`. -/
def bi_contextual_bunch_single_hole_equiv (α : Type u) :
    BunchContext α ≃ { b : Bunch (Option α) // b.holeCount = 1 } :=
  bunchContextEquivSingleHole

/-- Plugging `Θ` into `C : BunchContext α` agrees with substituting `Θ` into the single-hole bunch
`bi_contextual_bunch_single_hole_equiv α C`. -/
theorem bi_contextual_bunch_subst_eq_fill {α : Type u} (C : BunchContext α) (Θ : Bunch α) :
    (bi_contextual_bunch_single_hole_equiv α C).1.substHole Θ = C.fill Θ :=
  substHole_bunchContextEquivSingleHole C Θ

/-- Coherent equivalence `BunchEquiv` forms a `Setoid` on `Bunch α`. -/
def bi_coherent_equivalence_setoid (α : Type u) : Setoid (Bunch α) := BunchEquiv.instSetoid α

/-- Contextual congruence of coherent equivalence `Γ ≡ Γ'` under `C.fill`. -/
theorem bi_coherent_equivalence_congr {α : Type u} (C : BunchContext α) {Δ Δ' : Bunch α}
    (h : Δ ≡ Δ') : C.fill Δ ≡ C.fill Δ' :=
  BunchEquiv.fill_congr h

/-- Derivability of bunch-extension reflexivity `Γ ⪰ Γ` from additive weakening and coherent
equivalence. -/
theorem bi_bunchExt_refl {α : Type u} (Γ : Bunch α) : Γ ⪰ Γ := BunchExt.refl Γ

/-- Correspondence between sequent-calculus atomic cut in BI bases and natural-deduction
composition: additive cut contracts `P ; P` to `P`, while multiplicative cut combines `P , T`. -/
theorem bi_atomic_cut_correspondence {α : Type u} {B : BunchAtomicBase α}
    {P T : Bunch α} {q p : α} :
    (BunchBaseDerives B P q → BunchBaseDerives B (.add P (.leaf q)) p →
      BunchBaseDerives B P p) ∧
    (BunchBaseDerives B T q → BunchBaseDerives B (.mul P (.leaf q)) p →
      BunchBaseDerives B (.mul P T) p) :=
  ⟨fun hq hp ↦ .cont .hole P (.cut (.addRight P .hole) P hq hp),
   fun hq hp ↦ .cut (.mulRight P .hole) T hq hp⟩

/-- Gu, Gheorghiu, and Pym soundness and completeness equivalence for BI over an infinite atom
carrier. -/
theorem bi_deriv_iff_baseEntails {α : Type u} [Infinite α]
    (Γ : Bunch (BIFormula α)) (φ : BIFormula α) :
    BIDeriv Γ φ ↔ Γ.BaseEntails φ :=
  PaperLib.BunchedLogic.biDeriv_iff_baseEntails Γ φ

/-- Concrete non-vacuity witness on `ℕ` for BI sequent derivability and base-extension
consequence. -/
theorem bi_nonvacuity_nat :
    BIDeriv (.addUnit : Bunch (BIFormula ℕ)) (.imp (.var 0) (.var 0)) ∧
      ¬ BIDeriv (.addUnit : Bunch (BIFormula ℕ)) .bot ∧
      Bunch.BaseEntails (.addUnit : Bunch (BIFormula ℕ)) (.imp (.var 0) (.var 0)) ∧
      ¬ Bunch.BaseEntails (.addUnit : Bunch (BIFormula ℕ)) .bot := by
  have hid : BIDeriv (.addUnit : Bunch (BIFormula ℕ)) (.imp (.var 0) (.var 0)) :=
    .impR _ _ (.of_equiv (BunchEquiv.add_unit_left _).symm (.id (.var 0)))
  exact ⟨hid, not_biDeriv_addUnit_bot_univ, (bi_deriv_iff_baseEntails _ _).mp hid,
    mt (bi_deriv_iff_baseEntails _ _).mpr not_biDeriv_addUnit_bot_univ⟩

/-- Resource-combination characterization of the `(Inf)` clause in BI base-extension semantics. -/
theorem bi_inf_resource_combination {α : Type u} (B : BunchAtomicBase α) (R : BunchContext α)
    (Γ : Bunch (BIFormula α)) (ψ : BIFormula α) :
    Γ.BaseEntailsIn B R ψ ↔
      ∀ X : BunchAtomicBase α, B ⊆ X → ∀ U : Bunch α,
        Γ.BaseSupports X U → ψ.BaseSupports X (R.fill U) := Iff.rfl

private def bunchCost {α : Type u} (c : α → ℕ) : Bunch α → ℕ
  | .leaf a => c a
  | .addUnit | .mulUnit => 0
  | .add A B => max (bunchCost c A) (bunchCost c B)
  | .mul A B => bunchCost c A + bunchCost c B

private theorem bunchCost_fill_mono {α : Type u} (c : α → ℕ) (C : BunchContext α)
    {A B : Bunch α} (h : bunchCost c A ≤ bunchCost c B) :
    bunchCost c (C.fill A) ≤ bunchCost c (C.fill B) := by
  induction C with
  | hole => exact h
  | addLeft _ _ ih => exact max_le_max_right _ ih
  | addRight _ _ ih => exact max_le_max_left _ ih
  | mulLeft _ _ ih => exact Nat.add_le_add_right ih _
  | mulRight _ _ ih => exact Nat.add_le_add_left ih _

private theorem bunchCost_equiv {α : Type u} (c : α → ℕ) {A B : Bunch α} (h : A ≡ B) :
    bunchCost c A = bunchCost c B := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_comm _ _ => exact Nat.max_comm _ _
  | add_assoc _ _ _ => exact Nat.max_assoc _ _ _
  | add_unit_left _ => exact Nat.zero_max _
  | mul_comm _ _ => exact Nat.add_comm _ _
  | mul_assoc _ _ _ => exact Nat.add_assoc _ _ _
  | mul_unit_left _ => exact Nat.zero_add _
  | add_congr _ _ ih₁ ih₂ | mul_congr _ _ ih₁ ih₂ => simp [bunchCost, ih₁, ih₂]

private theorem bunchCost_bunchExt {α : Type u} (c : α → ℕ) {A B : Bunch α} (h : A ⪰ B) :
    bunchCost c B ≤ bunchCost c A := by
  induction h with
  | weakening C _ _ h₁ h₂ =>
    rw [bunchCost_equiv c h₁, bunchCost_equiv c h₂]
    exact bunchCost_fill_mono c C (le_max_left _ _)
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

private theorem bunchCost_mono_fn {α : Type u} {c₁ c₂ : α → ℕ} (hle : ∀ a, c₁ a ≤ c₂ a)
    (P : Bunch α) : bunchCost c₁ P ≤ bunchCost c₂ P := by
  induction P with
  | leaf a => exact hle a
  | addUnit | mulUnit => exact le_rfl
  | add _ _ ih₁ ih₂ => exact max_le_max ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact Nat.add_le_add ih₁ ih₂

private def biMandElimBase : BunchAtomicBase ℕ :=
  { r | ∃ (U : BunchContext ℕ) (x : ℕ),
      r = BunchAtomicRule.rule (U.fill (.leaf 2)) x [(U.fill (.mul (.leaf 0) (.leaf 1)), x)] }

private theorem biMandElimBase_cost_bound {c : ℕ → ℕ} (hc : c 0 + c 1 ≤ c 2) {P : Bunch ℕ}
    {p : ℕ} (h : BunchBaseDerives biMandElimBase P p) : c p ≤ bunchCost c P := by
  induction h with
  | taut => exact le_rfl
  | initial hb =>
    obtain ⟨_, _, hx⟩ := hb; exact absurd (congrArg BunchAtomicRule.premises hx) nofun
  | rule hb _ ih =>
    obtain ⟨U, x, hx⟩ := hb
    have h1 := congrArg BunchAtomicRule.ant hx
    have h2 := congrArg BunchAtomicRule.concl hx
    have h3 := congrArg BunchAtomicRule.premises hx
    dsimp only [BunchAtomicRule.rule_ant, BunchAtomicRule.rule_concl,
      BunchAtomicRule.rule_premises] at h1 h2 h3
    subst h1 h2 h3
    exact (ih _ (List.mem_singleton.mpr rfl)).trans (bunchCost_fill_mono c U hc)
  | weak C _ _ _ ih => exact ih.trans (bunchCost_fill_mono c C (le_max_left _ _))
  | cont C _ _ ih => exact ih.trans (bunchCost_fill_mono c C (by simp [bunchCost]))
  | exch C _ heq ih => rwa [← bunchCost_equiv c (BunchEquiv.fill_congr heq)]
  | cut C _ _ _ ih₁ ih₂ => exact ih₂.trans (bunchCost_fill_mono c C ih₁)

/-- Contrast between the introduction-style context clause `(,)` and the elimination-style formula
clause `(*)` in BI: supporting `φ , ψ` always implies supporting `φ * ψ`, whereas on `ℕ` there
exists a base and atomic resource `.leaf 2` supporting `var 0 * var 1` without decomposing into
sub-resources supporting `var 0 , var 1`. -/
theorem bi_mul_context_vs_mand_formula :
    (∀ {α : Type u} (B : BunchAtomicBase α) (S : Bunch α) (φ ψ : BIFormula α),
      (Bunch.mul (.leaf φ) (.leaf ψ)).BaseSupports B S →
        (BIFormula.mand φ ψ).BaseSupports B S) ∧
    ∃ B : BunchAtomicBase ℕ,
      (BIFormula.mand (.var 0) (.var 1)).BaseSupports B (.leaf 2) ∧
      ¬ (Bunch.mul (.leaf (.var 0)) (.leaf (.var 1))).BaseSupports B (.leaf 2) := by
  refine ⟨fun B S φ ψ h X hBX U p hpre ↦ ?_, biMandElimBase, ?_, ?_⟩
  · obtain ⟨Q₁, Q₂, hext, hφ, hψ⟩ := h
    exact BunchBaseDerives.of_bunchExt (BunchExt.context_mono hext)
      (hpre X Set.Subset.rfl (.mul Q₁ Q₂)
        ⟨Q₁, Q₂, BunchExt.refl _, hφ.mono_base hBX, hψ.mono_base hBX⟩)
  · rw [BIFormula.baseSupports_mand]; intro X hBX U p hpre
    refine .rule (hBX ⟨U, p, rfl⟩) fun pr hpr ↦ ?_
    rw [List.mem_singleton.mp hpr]
    exact hpre X Set.Subset.rfl (.mul (.leaf 0) (.leaf 1))
      ⟨.leaf 0, .leaf 1, BunchExt.refl _, .taut 0, .taut 1⟩
  · rintro ⟨Q₁, Q₂, hext, hQ₁, hQ₂⟩
    rw [Bunch.baseSupports_leaf, BIFormula.baseSupports_var] at hQ₁ hQ₂
    let cA : ℕ → ℕ := fun a ↦ if a = 0 ∨ a = 2 then 1 else 0
    let cB : ℕ → ℕ := fun a ↦ if a = 1 ∨ a = 2 then 1 else 0
    let cM : ℕ → ℕ := fun _ ↦ 1
    have hA : 1 ≤ bunchCost cM Q₁ :=
      (biMandElimBase_cost_bound (c := cA) (by decide) hQ₁).trans
        (bunchCost_mono_fn (fun a ↦ by dsimp only [cA, cM]; split_ifs <;> omega) Q₁)
    have hB : 1 ≤ bunchCost cM Q₂ :=
      (biMandElimBase_cost_bound (c := cB) (by decide) hQ₂).trans
        (bunchCost_mono_fn (fun a ↦ by dsimp only [cB, cM]; split_ifs <;> omega) Q₂)
    have hExt := bunchCost_bunchExt cM hext
    have hm : bunchCost cM (.leaf 2) = 1 := rfl
    have hm2 : bunchCost cM (.mul Q₁ Q₂) = bunchCost cM Q₁ + bunchCost cM Q₂ := rfl
    rw [hm, hm2] at hExt; omega

/-! ### Embeddings of IPL and IMLL into BI -/

/-- Syntactic embedding of intuitionistic formulas `IntFormula α` into the additive fragment of
`BIFormula α`. -/
def iplToBI {α : Type u} : IntFormula α → BIFormula α
  | .var p => .var p
  | .bot => .bot
  | .and φ ψ => .and (iplToBI φ) (iplToBI ψ)
  | .or φ ψ => .or (iplToBI φ) (iplToBI ψ)
  | .imp φ ψ => .imp (iplToBI φ) (iplToBI ψ)

@[simp] theorem iplToBI_var {α : Type u} (p : α) : iplToBI (IntFormula.var p) = .var p := by rfl
@[simp] theorem iplToBI_bot {α : Type u} :
    iplToBI (IntFormula.bot : IntFormula α) = .bot := by rfl
@[simp] theorem iplToBI_and {α : Type u} (φ ψ : IntFormula α) :
    iplToBI (φ.and ψ) = .and (iplToBI φ) (iplToBI ψ) := by rfl
@[simp] theorem iplToBI_or {α : Type u} (φ ψ : IntFormula α) :
    iplToBI (φ.or ψ) = .or (iplToBI φ) (iplToBI ψ) := by rfl
@[simp] theorem iplToBI_imp {α : Type u} (φ ψ : IntFormula α) :
    iplToBI (φ.imp ψ) = .imp (iplToBI φ) (iplToBI ψ) := by rfl

/-- Translation of a finite list of intuitionistic formulas into an additive bunch in BI. -/
def listToAddBunch {α : Type u} : List (IntFormula α) → Bunch (BIFormula α)
  | [] => .addUnit
  | φ :: Γ => .add (.leaf (iplToBI φ)) (listToAddBunch Γ)

@[simp] theorem listToAddBunch_nil {α : Type u} :
    listToAddBunch ([] : List (IntFormula α)) = .addUnit := by rfl
@[simp] theorem listToAddBunch_cons {α : Type u} (φ : IntFormula α) (Γ : List (IntFormula α)) :
    listToAddBunch (φ :: Γ) = .add (.leaf (iplToBI φ)) (listToAddBunch Γ) := by rfl

private theorem biDeriv_proj1 {α : Type u} (Γ : Bunch (BIFormula α)) (A : BIFormula α) :
    BIDeriv (Γ.add (.leaf A)) A := .of_bunchExt (BunchExt.add_right Γ (.leaf A)) (.id A)

private theorem biDeriv_proj2 {α : Type u} (Γ : Bunch (BIFormula α)) (A B : BIFormula α) :
    BIDeriv ((Γ.add (.leaf A)).add (.leaf B)) A :=
  .of_bunchExt ((BunchExt.add_left _ _).trans (BunchExt.add_right Γ (.leaf A))) (.id A)

private theorem biDeriv_proj3 {α : Type u} (Γ : Bunch (BIFormula α)) (A B C : BIFormula α) :
    BIDeriv (((Γ.add (.leaf A)).add (.leaf B)).add (.leaf C)) A :=
  .of_bunchExt ((BunchExt.add_left _ _).trans
    ((BunchExt.add_left _ _).trans (BunchExt.add_right Γ (.leaf A)))) (.id A)

private theorem biDeriv_mp {α : Type u} {Γ : Bunch (BIFormula α)} {φ ψ : BIFormula α}
    (h₁ : BIDeriv Γ (.imp φ ψ)) (h₂ : BIDeriv Γ φ) : BIDeriv Γ ψ :=
  .cont .hole Γ (.cut (.addRight Γ .hole) Γ h₁ (.impL .hole φ ψ h₂ (.id ψ)))

private theorem mem_listToAddBunch_biDeriv {α : Type u} {Γ : List (IntFormula α)}
    {φ : IntFormula α} (h : φ ∈ Γ) : BIDeriv (listToAddBunch Γ) (iplToBI φ) := by
  induction Γ with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons γ Γ ih =>
    rcases List.mem_cons.mp h with rfl | hmem
    · exact .of_bunchExt (BunchExt.add_left _ _) (.id (iplToBI φ))
    · exact .of_bunchExt (BunchExt.add_right _ _) (ih hmem)

private theorem evalHeyting_iplToBI {α : Type u} {H : Type*} [HeytingAlgebra H] (v : α → H)
    (φ : IntFormula α) : (iplToBI φ).evalHeyting v = φ.eval v := by
  induction φ <;>
    simp [IntFormula.eval_var, IntFormula.eval_bot, IntFormula.eval_and, IntFormula.eval_or,
      IntFormula.eval_imp, *]

private theorem evalHeyting_listToAddBunch_eq_top {α : Type u} {H : Type*} [HeytingAlgebra H]
    {v : α → H} {Γ : List (IntFormula α)} (hv : IntFormula.ModelsTheory v {γ | γ ∈ Γ}) :
    (listToAddBunch Γ).evalHeyting v = ⊤ := by
  induction Γ with
  | nil => simp
  | cons γ Γ ih =>
    rw [listToAddBunch_cons, Bunch.evalHeyting_add, Bunch.evalHeyting_leaf, evalHeyting_iplToBI]
    have hγ : γ.eval v = ⊤ := IntFormula.modelsTheory_iff.mp hv γ List.mem_cons_self
    have hΓ : (listToAddBunch Γ).evalHeyting v = ⊤ :=
      ih (IntFormula.modelsTheory_iff.mpr fun δ hδ ↦
        IntFormula.modelsTheory_iff.mp hv δ (List.mem_cons_of_mem γ hδ))
    simp [hγ, hΓ]

/-- Conservative embedding of IPL provability into `LBI` sequent derivability for finite contexts
`Γ : List (IntFormula α)`. -/
theorem ipl_provable_iff_biDeriv {α : Type u} (Γ : List (IntFormula α)) (φ : IntFormula α) :
    IntProvable {γ | γ ∈ Γ} φ ↔ BIDeriv (listToAddBunch Γ) (iplToBI φ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | hyp hmem => exact mem_listToAddBunch_biDeriv hmem
    | mp _ _ ih₁ ih₂ => exact biDeriv_mp ih₁ ih₂
    | axI1 _ _ => exact .impR _ _ (.impR _ _ (biDeriv_proj2 _ _ _))
    | axI2 _ _ _ =>
      exact .impR _ _ (.impR _ _ (.impR _ _
        (biDeriv_mp (biDeriv_mp (biDeriv_proj3 _ _ _ _) (biDeriv_proj1 _ _))
          (biDeriv_mp (biDeriv_proj2 _ _ _) (biDeriv_proj1 _ _)))))
    | axC1 θ _ =>
      exact .impR _ _ (.of_bunchExt (BunchExt.add_right _ _)
        (.andL .hole _ _ (.of_bunchExt (BunchExt.add_left _ _) (.id (iplToBI θ)))))
    | axC2 _ ψ =>
      exact .impR _ _ (.of_bunchExt (BunchExt.add_right _ _)
        (.andL .hole _ _ (.of_bunchExt (BunchExt.add_right _ _) (.id (iplToBI ψ)))))
    | axC3 _ _ =>
      exact .impR _ _ (.impR _ _
        (.cont .hole _ (.andR (biDeriv_proj2 _ _ _) (biDeriv_proj1 _ _))))
    | axD1 _ _ => exact .impR _ _ (.orR₁ _ _ (biDeriv_proj1 _ _))
    | axD2 _ _ => exact .impR _ _ (.orR₂ _ _ (biDeriv_proj1 _ _))
    | axD3 _ _ _ =>
      exact .impR _ _ (.impR _ _ (.impR _ _ (.orL (.addRight _ .hole) _ _
        (biDeriv_mp (biDeriv_proj3 _ _ _ _) (biDeriv_proj1 _ _))
        (biDeriv_mp (biDeriv_proj2 _ _ _) (biDeriv_proj1 _ _)))))
    | axEFQ θ => exact .impR _ _ (.botL (.addRight _ .hole) (iplToBI θ))
  · rw [IntProvable.iff_forall_eval_eq_top]; intro H _ v hv
    have hle := h.evalHeyting_le v
    rw [evalHeyting_listToAddBunch_eq_top hv, evalHeyting_iplToBI] at hle
    exact top_unique hle

/-- Empty-context conservative embedding of IPL into BI. -/
theorem ipl_provable_empty_iff_biDeriv {α : Type u} (φ : IntFormula α) :
    IntProvable (∅ : Set (IntFormula α)) φ ↔ BIDeriv .addUnit (iplToBI φ) := by
  simpa using ipl_provable_iff_biDeriv ([] : List (IntFormula α)) φ

/-- Conservative semantic embedding of IPL base-extension consequence into BI base-extension
consequence over an infinite atom carrier. -/
theorem ipl_baseEntails_iff_bi_baseEntails {α : Type u} [Infinite α]
    (Γ : List (IntFormula α)) (φ : IntFormula α) :
    IntFormula.BaseEntails {γ | γ ∈ Γ} φ ↔ (listToAddBunch Γ).BaseEntails (iplToBI φ) := by
  classical
  have hset : ({γ | γ ∈ Γ} : Set (IntFormula α)) = ↑Γ.toFinset := by ext γ; simp
  rw [hset, ← ipl_provable_iff_baseEntails, ← hset, ipl_provable_iff_biDeriv,
    bi_deriv_iff_baseEntails]

/-- Formulas of Intuitionistic Multiplicative Linear Logic (`IMLL`), generated from atoms by
linear implication `⊸`, multiplicative conjunction `⊗`, and multiplicative unit `1`. -/
inductive IMLLFormula (α : Type u) : Type u where
  /-- Propositional atom `p`. -/
  | var (p : α) : IMLLFormula α
  /-- Linear implication `φ ⊸ ψ`. -/
  | lolli (φ ψ : IMLLFormula α) : IMLLFormula α
  /-- Multiplicative tensor `φ ⊗ ψ`. -/
  | tensor (φ ψ : IMLLFormula α) : IMLLFormula α
  /-- Multiplicative unit `1`. -/
  | one : IMLLFormula α
  deriving DecidableEq

/-- Natural-deduction derivability `IMLLDeriv Γ φ` for the multiplicative fragment IMLL over
multiset contexts `Γ : Multiset (IMLLFormula α)`. -/
inductive IMLLDeriv {α : Type u} : Multiset (IMLLFormula α) → IMLLFormula α → Prop where
  /-- Identity rule `{φ} ⊢ φ`. -/
  | id (φ : IMLLFormula α) : IMLLDeriv {φ} φ
  /-- Linear implication introduction `φ ::ₘ Γ ⊢ ψ ⇒ Γ ⊢ φ ⊸ ψ`. -/
  | lolliIntro {Γ : Multiset (IMLLFormula α)} {φ ψ : IMLLFormula α} :
      IMLLDeriv (φ ::ₘ Γ) ψ → IMLLDeriv Γ (.lolli φ ψ)
  /-- Linear implication elimination `Γ ⊢ φ ⊸ ψ` and `Δ ⊢ φ ⇒ Γ + Δ ⊢ ψ`. -/
  | lolliElim {Γ Δ : Multiset (IMLLFormula α)} {φ ψ : IMLLFormula α} :
      IMLLDeriv Γ (.lolli φ ψ) → IMLLDeriv Δ φ → IMLLDeriv (Γ + Δ) ψ
  /-- Tensor introduction `Γ ⊢ φ` and `Δ ⊢ ψ ⇒ Γ + Δ ⊢ φ ⊗ ψ`. -/
  | tensorIntro {Γ Δ : Multiset (IMLLFormula α)} {φ ψ : IMLLFormula α} :
      IMLLDeriv Γ φ → IMLLDeriv Δ ψ → IMLLDeriv (Γ + Δ) (.tensor φ ψ)
  /-- Tensor elimination `Γ ⊢ φ ⊗ ψ` and `φ ::ₘ ψ ::ₘ Δ ⊢ χ ⇒ Γ + Δ ⊢ χ`. -/
  | tensorElim {Γ Δ : Multiset (IMLLFormula α)} {φ ψ χ : IMLLFormula α} :
      IMLLDeriv Γ (.tensor φ ψ) → IMLLDeriv (φ ::ₘ ψ ::ₘ Δ) χ → IMLLDeriv (Γ + Δ) χ
  /-- Multiplicative unit introduction `0 ⊢ 1`. -/
  | oneIntro : IMLLDeriv 0 .one
  /-- Multiplicative unit elimination `Γ ⊢ 1` and `Δ ⊢ φ ⇒ Γ + Δ ⊢ φ`. -/
  | oneElim {Γ Δ : Multiset (IMLLFormula α)} {φ : IMLLFormula α} :
      IMLLDeriv Γ .one → IMLLDeriv Δ φ → IMLLDeriv (Γ + Δ) φ

/-- Canonical inclusion of `IMLLFormula α` into `IMALLFormula α`. -/
def imllToIMALL {α : Type u} : IMLLFormula α → IMALLFormula α
  | .var p => .var p
  | .lolli φ ψ => .lolli (imllToIMALL φ) (imllToIMALL ψ)
  | .tensor φ ψ => .tensor (imllToIMALL φ) (imllToIMALL ψ)
  | .one => .one

@[simp] theorem imllToIMALL_var {α : Type u} (p : α) :
    imllToIMALL (IMLLFormula.var p) = .var p := by rfl
@[simp] theorem imllToIMALL_lolli {α : Type u} (φ ψ : IMLLFormula α) :
    imllToIMALL (φ.lolli ψ) = .lolli (imllToIMALL φ) (imllToIMALL ψ) := by rfl
@[simp] theorem imllToIMALL_tensor {α : Type u} (φ ψ : IMLLFormula α) :
    imllToIMALL (φ.tensor ψ) = .tensor (imllToIMALL φ) (imllToIMALL ψ) := by rfl
@[simp] theorem imllToIMALL_one {α : Type u} :
    imllToIMALL (IMLLFormula.one : IMLLFormula α) = .one := by rfl

/-- Syntactic embedding of `IMLLFormula α` into the multiplicative fragment of `BIFormula α`. -/
def imllToBI {α : Type u} : IMLLFormula α → BIFormula α
  | .var p => .var p
  | .lolli φ ψ => .wand (imllToBI φ) (imllToBI ψ)
  | .tensor φ ψ => .mand (imllToBI φ) (imllToBI ψ)
  | .one => .mtop

@[simp] theorem imllToBI_var {α : Type u} (p : α) :
    imllToBI (IMLLFormula.var p) = .var p := by rfl
@[simp] theorem imllToBI_lolli {α : Type u} (φ ψ : IMLLFormula α) :
    imllToBI (φ.lolli ψ) = .wand (imllToBI φ) (imllToBI ψ) := by rfl
@[simp] theorem imllToBI_tensor {α : Type u} (φ ψ : IMLLFormula α) :
    imllToBI (φ.tensor ψ) = .mand (imllToBI φ) (imllToBI ψ) := by rfl
@[simp] theorem imllToBI_one {α : Type u} :
    imllToBI (IMLLFormula.one : IMLLFormula α) = .mtop := by rfl

/-- Translation of a finite list of `IMLL` formulas into a multiplicative bunch in BI. -/
def listToMulBunch {α : Type u} : List (IMLLFormula α) → Bunch (BIFormula α)
  | [] => .mulUnit
  | φ :: Γ => .mul (.leaf (imllToBI φ)) (listToMulBunch Γ)

@[simp] theorem listToMulBunch_nil {α : Type u} :
    listToMulBunch ([] : List (IMLLFormula α)) = .mulUnit := by rfl
@[simp] theorem listToMulBunch_cons {α : Type u} (φ : IMLLFormula α) (Γ : List (IMLLFormula α)) :
    listToMulBunch (φ :: Γ) = .mul (.leaf (imllToBI φ)) (listToMulBunch Γ) := by rfl

/-- Soundness of the inclusion of `IMLL` derivations into `IMALL` derivations and `IMALL`
base-extension consequence. -/
theorem imllDeriv_to_imallDeriv {α : Type u} {Γ : Multiset (IMLLFormula α)} {φ : IMLLFormula α}
    (h : IMLLDeriv Γ φ) :
    IMALLDeriv (Γ.map imllToIMALL) (imllToIMALL φ) ∧
      IMALLFormula.BaseEntails (Γ.map imllToIMALL) (imllToIMALL φ) := by
  suffices hd : IMALLDeriv (Γ.map imllToIMALL) (imllToIMALL φ) from ⟨hd, hd.baseEntails⟩
  induction h with
  | id θ => simpa using IMALLDeriv.id (imllToIMALL θ)
  | lolliIntro _ ih => exact .lolliIntro (by simpa using ih)
  | lolliElim _ _ ih₁ ih₂ => rw [Multiset.map_add]; exact .lolliElim ih₁ ih₂
  | tensorIntro _ _ ih₁ ih₂ => rw [Multiset.map_add]; exact .tensorIntro ih₁ ih₂
  | tensorElim _ _ ih₁ ih₂ => rw [Multiset.map_add]; exact .tensorElim ih₁ (by simpa using ih₂)
  | oneIntro => exact .oneIntro
  | oneElim _ _ ih₁ ih₂ => rw [Multiset.map_add]; exact .oneElim ih₁ ih₂

private theorem listToMulBunch_append {α : Type u} (L₁ L₂ : List (IMLLFormula α)) :
    listToMulBunch (L₁ ++ L₂) ≡ .mul (listToMulBunch L₁) (listToMulBunch L₂) := by
  induction L₁ with
  | nil => exact (BunchEquiv.mul_unit_left (listToMulBunch L₂)).symm
  | cons φ L₁ ih =>
    exact (BunchEquiv.mul_congr_right (.leaf (imllToBI φ)) ih).trans
      (BunchEquiv.mul_assoc (.leaf (imllToBI φ)) (listToMulBunch L₁) (listToMulBunch L₂)).symm

private theorem listToMulBunch_perm {α : Type u} {L₁ L₂ : List (IMLLFormula α)}
    (h : List.Perm L₁ L₂) : listToMulBunch L₁ ≡ listToMulBunch L₂ := by
  induction h with
  | nil => exact .refl _
  | cons φ _ ih => exact BunchEquiv.mul_congr_right (.leaf (imllToBI φ)) ih
  | swap _ _ _ =>
    exact (BunchEquiv.mul_assoc _ _ _).symm.trans
      ((BunchEquiv.mul_congr_left _ (BunchEquiv.mul_comm _ _)).trans (BunchEquiv.mul_assoc _ _ _))
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Soundness of the multiplicative embedding of `IMLL` into `LBI` sequent derivability and BI
base-extension semantic consequence. -/
theorem imllDeriv_to_biDeriv {α : Type u} {Γ : List (IMLLFormula α)} {φ : IMLLFormula α}
    (h : IMLLDeriv (↑Γ : Multiset (IMLLFormula α)) φ) :
    BIDeriv (listToMulBunch Γ) (imllToBI φ) ∧
      (listToMulBunch Γ).BaseEntails (imllToBI φ) := by
  suffices hd : ∀ {Δ : Multiset (IMLLFormula α)} {ψ : IMLLFormula α},
      IMLLDeriv Δ ψ → ∀ L : List (IMLLFormula α), (↑L : Multiset (IMLLFormula α)) = Δ →
        BIDeriv (listToMulBunch L) (imllToBI ψ) by
    have hbi := hd h Γ rfl; exact ⟨hbi, hbi.baseEntails⟩
  intro Δ ψ hder; induction hder with
  | id θ =>
    intro L hL
    exact .of_equiv (listToMulBunch_perm (Multiset.coe_eq_coe.mp hL.symm))
      (.of_equiv (BunchEquiv.mul_unit_right (.leaf (imllToBI θ))).symm (.id (imllToBI θ)))
  | lolliIntro _ ih =>
    intro L hL
    have hcons := ih (_ :: L) (by simpa using congrArg (Multiset.cons _) hL)
    exact .wandR _ _ (.of_equiv (BunchEquiv.mul_comm _ _) hcons)
  | @lolliElim Δ₁ Δ₂ θ χ _ _ ih₁ ih₂ =>
    intro L hL
    obtain ⟨L₁, rfl⟩ := Quotient.exists_rep Δ₁; obtain ⟨L₂, rfl⟩ := Quotient.exists_rep Δ₂
    have hp := List.perm_append_comm.trans (Multiset.coe_eq_coe.mp hL.symm)
    exact .of_equiv ((listToMulBunch_append L₂ L₁).symm.trans (listToMulBunch_perm hp))
      (.cut (.mulRight (listToMulBunch L₂) .hole) (listToMulBunch L₁) (ih₁ L₁ rfl)
        (.wandL .hole (imllToBI θ) (imllToBI χ) (ih₂ L₂ rfl) (.id (imllToBI χ))))
  | @tensorIntro Δ₁ Δ₂ _ _ _ _ ih₁ ih₂ =>
    intro L hL
    obtain ⟨L₁, rfl⟩ := Quotient.exists_rep Δ₁; obtain ⟨L₂, rfl⟩ := Quotient.exists_rep Δ₂
    have hp := Multiset.coe_eq_coe.mp hL.symm
    exact .of_equiv ((listToMulBunch_append L₁ L₂).symm.trans (listToMulBunch_perm hp))
      (.mandR (ih₁ L₁ rfl) (ih₂ L₂ rfl))
  | @tensorElim Δ₁ Δ₂ θ ψ χ _ _ ih₁ ih₂ =>
    intro L hL
    obtain ⟨L₁, rfl⟩ := Quotient.exists_rep Δ₁; obtain ⟨L₂, rfl⟩ := Quotient.exists_rep Δ₂
    have hp := Multiset.coe_eq_coe.mp hL.symm
    have hmand := BIDeriv.mandL (.mulLeft .hole (listToMulBunch L₂)) (imllToBI θ) (imllToBI ψ)
      (.of_equiv (BunchEquiv.mul_assoc _ _ _).symm (ih₂ (θ :: ψ :: L₂) rfl))
    exact .of_equiv ((listToMulBunch_append L₁ L₂).symm.trans (listToMulBunch_perm hp))
      (.cut (.mulLeft .hole (listToMulBunch L₂)) (listToMulBunch L₁) (ih₁ L₁ rfl) hmand)
  | oneIntro =>
    intro L hL
    exact .of_equiv (listToMulBunch_perm (Multiset.coe_eq_coe.mp hL.symm)) .mtopR
  | @oneElim Δ₁ Δ₂ θ _ _ ih₁ ih₂ =>
    intro L hL
    obtain ⟨L₁, rfl⟩ := Quotient.exists_rep Δ₁; obtain ⟨L₂, rfl⟩ := Quotient.exists_rep Δ₂
    have hp := Multiset.coe_eq_coe.mp hL.symm
    have hmtop := BIDeriv.mtopL (.mulLeft .hole (listToMulBunch L₂))
      (.of_equiv (BunchEquiv.mul_unit_left _).symm (ih₂ L₂ rfl))
    exact .of_equiv ((listToMulBunch_append L₁ L₂).symm.trans (listToMulBunch_perm hp))
      (.cut (.mulLeft .hole (listToMulBunch L₂)) (listToMulBunch L₁) (ih₁ L₁ rfl) hmtop)

end Papers.arxiv_2402_09217
