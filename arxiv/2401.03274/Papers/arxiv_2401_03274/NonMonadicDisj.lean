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
public import Papers.arxiv_2401_03274.MultipleConclusion
public import Papers.arxiv_2401_03274.Prerequisites.Logic.MatrixLogic.FilterDuality
import Mathlib.Order.Zorn

/-!
# Non-Monadic Three-Valued Matrices and the Disjunctive Bochvar–Kleene Fragment

This module formalizes the non-monadicity observations of Section 5.2, reusable bounded-partition
machinery for multi-variable $\Theta$-analytic completeness, and the $\{p_1 \lor p_2\}$-analytic
multiple-conclusion ($\textsc{Set-Set}$) axiomatization of the disjunctive fragment
$\mathbb{M}_{\mathbf{BK}}^{\lor}$ of Bochvar–Kleene's logic in Section 5.2.1
(`MultipleConclusionCalculi.tex`, lines 1416–1645, 1651–1654, 1817–1822) of Greati, Greco,
Marcelino, Palmigiano, and Rivieccio (`arXiv:2401.03274v1`), under standard Lean axioms:

1. **Non-monadicity**: none of $\mathbb{M}_{\mathbf{BK}}^{\lor}$ (`bkDisjFrag_not_monadic`),
   $\mathbb{M}_{\mathbf{\L_3}}^{\to}$ (`lukImpFrag_not_monadic`), or
   $\mathbb{M}_{\mathbf{G3}}^{\to}$ (`godelImpFrag_not_monadic`) is monadic, since no unary term
   separates `0` and `1` relative to `desOne = {2}`.
2. **Bounded partition and rule firing**: Zorn extension of any unprovable bounded consecution
   $\Phi \not\rhd_{\mathsf{R}}^{S} \Psi$ ($\Phi, \Psi \subseteq S$) for finitary $\mathsf{R}$ to a
   partition $(T, S \setminus T)$ of $S$ (`exists_bounded_partition_of_not_provableIn`), with
   rule-conclusion selection (`mem_or_notMem_of_rule`, `exists_mem_of_provableIn`).
3. **Disjunctive Bochvar–Kleene calculus $\mathsf{R}^{\lor}_{\mathbf{BK}}$**: the 8-rule calculus
   `bkDisjFragCalculus`, finiteness, finitariness, soundness
   (`bkDisjFragCalculus_soundForMatrix`), derivability of $r^{\lor,9}_{\mathbf{BK}}$ and
   $r^{\lor,10}_{\mathbf{BK}}$ (`bkDisjFragCalculus_derivable_r9_r10`), and completeness with
   $\{p_1 \lor p_2\}$-analyticity (`bkDisjFragCalculus_complete_and_analytic`).

## Main declarations

- `Papers.arxiv_2401_03274.bkDisjFrag_not_monadic`,
  `Papers.arxiv_2401_03274.lukImpFrag_not_monadic`,
  `Papers.arxiv_2401_03274.godelImpFrag_not_monadic`.
- `Papers.arxiv_2401_03274.exists_bounded_partition_of_not_provableIn`,
  `Papers.arxiv_2401_03274.mem_or_notMem_of_rule`,
  `Papers.arxiv_2401_03274.exists_mem_of_provableIn`.
- `Papers.arxiv_2401_03274.bkDisjFragT`, `Papers.arxiv_2401_03274.bkDisjBinSchema`,
  `Papers.arxiv_2401_03274.bkDisjFragCalculus`,
  `Papers.arxiv_2401_03274.bkDisjFragCalculus_finite_and_finitary`,
  `Papers.arxiv_2401_03274.bkDisjFragCalculus_soundForMatrix`,
  `Papers.arxiv_2401_03274.bkDisjFragCalculus_derivable_r9_r10`,
  `Papers.arxiv_2401_03274.bkDisjFragCalculus_provableIn_of_setSetRel`,
  `Papers.arxiv_2401_03274.bkDisjFragCalculus_complete_and_analytic`.

## Source correspondence

- `MultipleConclusionCalculi.tex` (`arXiv:2401.03274v1`):
  - `\label{sec:nonmonadic}` (lines 1416–1445, 1651–1654, 1817–1822): `bkDisjFrag_not_monadic`,
    `lukImpFrag_not_monadic`, `godelImpFrag_not_monadic`.
  - Lines 1460–1496: `bkDisjFragCalculus`, `bkDisjFragCalculus_soundForMatrix`,
    `bkDisjFragCalculus_derivable_r9_r10`.
  - Lines 1498–1644: `exists_bounded_partition_of_not_provableIn`, `mem_or_notMem_of_rule`,
    `bkDisjFragCalculus_provableIn_of_setSetRel`, `bkDisjFragCalculus_complete_and_analytic`.

## Formalization Notes

None in lines 1416–1645.
-/

public section

universe u v w

namespace Papers.arxiv_2401_03274

open FirstOrder FirstOrder.Language MatrixLogic

/-! ### Non-Monadicity of the Three Section 5.2 Fragment Matrices -/

section NonMonadicity

/-- Disjunction formula constructor `t₁ ∨ t₂` in `logicLanguage .bkDisjFrag`. -/
@[expose] def bkDisjFragT {α : Type*}
    (t₁ t₂ : (logicLanguage .bkDisjFrag).Term α) : (logicLanguage .bkDisjFrag).Term α :=
  mkBinaryTerm (tag := .bkDisjFrag) .disj (by decide) t₁ t₂

/-- Realization of `bkDisjFragT t₁ t₂` evaluates via `bkDisj`. -/
@[simp, grind =]
theorem realize_bkDisjFragT {α : Type*} (t₁ t₂ : (logicLanguage .bkDisjFrag).Term α)
    (v : α → Fin 3) :
    (bkDisjFragT t₁ t₂).realize v = bkDisj (t₁.realize v) (t₂.realize v) := rfl

/-- Substitution distributes through `bkDisjFragT`. -/
@[simp, grind =]
theorem subst_bkDisjFragT {α β : Type*} (t₁ t₂ : (logicLanguage .bkDisjFrag).Term α)
    (σ : α → (logicLanguage .bkDisjFrag).Term β) :
    (bkDisjFragT t₁ t₂).subst σ = bkDisjFragT (t₁.subst σ) (t₂.subst σ) :=
  subst_mkBinaryTerm .disj (by decide) t₁ t₂ σ

@[elab_as_elim]
private theorem bkDisjFragTerm_ind {α : Type*}
    {motive : (logicLanguage .bkDisjFrag).Term α → Prop}
    (hvar : ∀ x, motive (Term.var x))
    (hdisj : ∀ φ ψ, motive φ → motive ψ → motive (bkDisjFragT φ ψ))
    (χ : (logicLanguage .bkDisjFrag).Term α) : motive χ := by
  induction χ with
  | var x => exact hvar x
  | @func n f ts ih =>
    match n, f with
    | 0, e => nomatch e
    | 1, ⟨s, hs⟩ => cases s <;> cases hs
    | 2, ⟨s, hs⟩ =>
      cases s with
      | disj =>
        have heq : Term.func (L := logicLanguage .bkDisjFrag) (l := 2) ⟨.disj, hs⟩ ts =
            bkDisjFragT (ts 0) (ts 1) :=
          congrArg (Term.func (L := logicLanguage .bkDisjFrag) (l := 2) ⟨.disj, hs⟩)
            (funext fun i ↦ by fin_cases i <;> rfl)
        exact heq ▸ hdisj (ts 0) (ts 1) (ih 0) (ih 1)
      | conj | imp | bullet => cases hs
    | _ + 3, e => nomatch e

private theorem bkDisjFrag_realize_zero_one
    (θ : (logicLanguage .bkDisjFrag).Term Unit) :
    θ.realize (fun _ ↦ (0 : Fin 3)) = 0 ∧ θ.realize (fun _ ↦ (1 : Fin 3)) = 1 := by
  induction θ using bkDisjFragTerm_ind with
  | hvar _ => exact ⟨rfl, rfl⟩
  | hdisj _ _ ihφ ihψ =>
    rw [realize_bkDisjFragT, realize_bkDisjFragT, ihφ.1, ihψ.1, ihφ.2, ihψ.2]; decide

/-- The three-valued disjunctive Bochvar–Kleene matrix $\mathbb{M}_{\mathbf{BK}}^{\lor}$ is not
monadic: `{0}` and `{1}` are closed under `bkDisj`, so no unary schema separates `0` and `1`
with respect to `desOne = {2}`. -/
theorem bkDisjFrag_not_monadic : ¬ (logicMatrix .bkDisjFrag).IsMonadic := by
  rw [LogicalMatrix.isMonadic_iff]
  intro hmon
  obtain ⟨θ, hsep⟩ := hmon (show (0 : Fin 3) ≠ 1 by decide)
  obtain ⟨h0, h1⟩ := bkDisjFrag_realize_zero_one θ
  simp only [LogicalMatrix.isSeparator_iff_not_iff, logicMatrix_designated,
    logicDesignated_bkDisjFrag, h0, h1, mem_desOne_iff, valOne_eq] at hsep
  exact hsep (by decide)

private theorem impFrag_not_monadic {tag : ThreeValLogicTag}
    (hD : logicDesignated tag = desOne) (huni : ∀ s, hasUnarySym tag s = false)
    (hbin : ∀ s, hasBinarySym tag s = true → s = .imp)
    (htab : ∀ p q : Fin 3 × Fin 3, (p = (0, 1) ∨ p = (2, 2)) → (q = (0, 1) ∨ q = (2, 2)) →
      (evalBinarySym tag .imp p.1 q.1, evalBinarySym tag .imp p.2 q.2) = (0, 1) ∨
        (evalBinarySym tag .imp p.1 q.1, evalBinarySym tag .imp p.2 q.2) = (2, 2)) :
    ¬ (logicMatrix tag).IsMonadic := by
  rw [LogicalMatrix.isMonadic_iff]
  intro hmon
  obtain ⟨θ, hsep⟩ := hmon (show (0 : Fin 3) ≠ 1 by decide)
  have h01 : ∀ t : (logicLanguage tag).Term Unit,
      (t.realize (fun _ ↦ (0 : Fin 3)), t.realize (fun _ ↦ (1 : Fin 3))) = (0, 1) ∨
        (t.realize (fun _ ↦ (0 : Fin 3)), t.realize (fun _ ↦ (1 : Fin 3))) = (2, 2) := fun t ↦ by
    induction t with
    | var _ => exact Or.inl rfl
    | @func n f ts ih =>
      match n, f with
      | 0, e => nomatch e
      | 1, ⟨s, hs⟩ => rw [huni s] at hs; cases hs
      | 2, f =>
        rw [realize_func_binary, realize_func_binary]
        rcases f with ⟨s, hs⟩
        exact hbin s hs ▸ htab _ _ (ih 0) (ih 1)
      | _ + 3, e => nomatch e
  rcases h01 θ with h | h <;>
    · obtain ⟨h0, h1⟩ := Prod.mk.inj h
      simp only [LogicalMatrix.isSeparator_iff_not_iff, logicMatrix_designated, hD, h0, h1,
        mem_desOne_iff, valOne_eq] at hsep
      exact hsep (by decide)

/-- The three-valued implicative Łukasiewicz matrix $\mathbb{M}_{\mathbf{\L_3}}^{\to}$ is not
monadic: every unary term evaluates `(0, 1)` to either `(0, 1)` or `(2, 2)`, so no unary schema
separates `0` and `1` with respect to `desOne = {2}`. -/
theorem lukImpFrag_not_monadic : ¬ (logicMatrix .lukImpFrag).IsMonadic :=
  impFrag_not_monadic logicDesignated_lukImpFrag (fun s ↦ by cases s <;> rfl)
    (fun s hs ↦ by cases s <;> first | rfl | cases hs)
    (by rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;>
          fin_cases b₂ <;> decide)

/-- The three-valued implicative Gödel matrix $\mathbb{M}_{\mathbf{G3}}^{\to}$ is not monadic:
every unary term evaluates `(0, 1)` to either `(0, 1)` or `(2, 2)`, so no unary schema separates
`0` and `1` with respect to `desOne = {2}`. -/
theorem godelImpFrag_not_monadic : ¬ (logicMatrix .godelImpFrag).IsMonadic :=
  impFrag_not_monadic logicDesignated_godelImpFrag (fun s ↦ by cases s <;> rfl)
    (fun s hs ↦ by cases s <;> first | rfl | cases hs)
    (by rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;>
          fin_cases b₂ <;> decide)

end NonMonadicity

/-! ### Bounded Cut-Partition and Rule-Firing Infrastructure -/

section BoundedPartition

variable {L : Language.{u, v}} {P : Type w}

/-- Bounded Lindenbaum–Shoesmith–Smiley partition lemma: if a finitary $\textsc{Set-Set}$ calculus
`R` does not derive `(Φ, Ψ)` inside `S` with `Φ ⊆ S` and `Ψ ⊆ S`, then `(Φ, Ψ)` extends to a
partition `(T, S \ T)` of `S` (`T ⊆ S`, `Φ ⊆ T`, `Ψ ⊆ S \ T`) with
`¬ SetSetProvableIn R S T (S \ T)`. -/
theorem exists_bounded_partition_of_not_provableIn {R : SetSetCalculus L P} (hfin : R.IsFinitary)
    {S Φ Ψ : Set (L.Term P)} (hΦ : Φ ⊆ S) (hΨ : Ψ ⊆ S) (hnot : ¬ SetSetProvableIn R S Φ Ψ) :
    ∃ T ⊆ S, Φ ⊆ T ∧ Ψ ⊆ S \ T ∧ ¬ SetSetProvableIn R S T (S \ T) := by
  classical
  let Pairs := {p : Set (L.Term P) × Set (L.Term P) //
    Φ ⊆ p.1 ∧ p.1 ⊆ S ∧ Ψ ⊆ p.2 ∧ p.2 ⊆ S ∧ ¬ SetSetProvableIn R S p.1 p.2}
  let rel : Pairs → Pairs → Prop := fun p q ↦ p.1.1 ⊆ q.1.1 ∧ p.1.2 ⊆ q.1.2
  have hrel_trans : ∀ {a b c : Pairs}, rel a b → rel b c → rel a c :=
    fun hab hbc ↦ ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
  have hchain : ∀ c : Set Pairs, IsChain rel c → ∃ ub : Pairs, ∀ p ∈ c, rel p ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · let T : Set (L.Term P) := ⋃ p ∈ c, p.1.1
      let F : Set (L.Term P) := ⋃ p ∈ c, p.1.2
      obtain ⟨p₀, hp₀⟩ := hne
      have hΦT : Φ ⊆ T := p₀.2.1.trans (Set.subset_biUnion_of_mem (u := fun p ↦ p.1.1) hp₀)
      have hTS : T ⊆ S := Set.iUnion₂_subset fun p _ ↦ p.2.2.1
      have hΨF : Ψ ⊆ F := p₀.2.2.2.1.trans (Set.subset_biUnion_of_mem (u := fun p ↦ p.1.2) hp₀)
      have hFS : F ⊆ S := Set.iUnion₂_subset fun p _ ↦ p.2.2.2.2.1
      have hTF : ¬ SetSetProvableIn R S T F := fun hprov ↦ by
        obtain ⟨d⟩ := (setSetProvableIn_iff R S T F).mp hprov
        obtain ⟨T₀, F₀, hT₀, hF₀, ⟨d₀⟩⟩ := d.finitary hfin
        have hex_fin : ∀ (s : Finset (L.Term P)) (f : Pairs → Set (L.Term P)),
            (∀ p q, rel p q → f p ⊆ f q) → ↑s ⊆ ⋃ p ∈ c, f p → ∃ q ∈ c, ↑s ⊆ f q := by
          intro s f hmono hs
          induction s using Finset.induction_on with
          | empty => exact ⟨p₀, hp₀, by simp⟩
          | @insert a s' _ ih =>
            rw [Finset.coe_insert, Set.insert_subset_iff] at hs
            obtain ⟨q₁, hq₁c, hq₁sub⟩ := ih hs.2
            obtain ⟨q₂, hq₂c, haq₂⟩ := Set.mem_iUnion₂.mp hs.1
            rcases hc.total hq₁c hq₂c with h12 | h21
            · exact ⟨q₂, hq₂c, Finset.coe_insert a s' ▸
                Set.insert_subset haq₂ (hq₁sub.trans (hmono q₁ q₂ h12))⟩
            · exact ⟨q₁, hq₁c, Finset.coe_insert a s' ▸
                Set.insert_subset (hmono q₂ q₁ h21 haq₂) hq₁sub⟩
        obtain ⟨q₁, hq₁c, hq₁sub⟩ := hex_fin T₀ (fun p ↦ p.1.1) (fun _ _ hpq ↦ hpq.1) hT₀
        obtain ⟨q₂, hq₂c, hq₂sub⟩ := hex_fin F₀ (fun p ↦ p.1.2) (fun _ _ hpq ↦ hpq.2) hF₀
        rcases hc.total hq₁c hq₂c with h12 | h21
        · exact q₂.2.2.2.2.2 ((setSetProvableIn_iff R S _ _).mpr
            ⟨d₀.weaken Set.Subset.rfl (hq₁sub.trans h12.1) hq₂sub⟩)
        · exact q₁.2.2.2.2.2 ((setSetProvableIn_iff R S _ _).mpr
            ⟨d₀.weaken Set.Subset.rfl hq₁sub (hq₂sub.trans h21.2)⟩)
      exact ⟨⟨(T, F), hΦT, hTS, hΨF, hFS, hTF⟩, fun p hp ↦
        ⟨Set.subset_biUnion_of_mem (u := fun q ↦ q.1.1) hp,
         Set.subset_biUnion_of_mem (u := fun q ↦ q.1.2) hp⟩⟩
    · exact ⟨⟨(Φ, Ψ), Set.Subset.rfl, hΦ, Set.Subset.rfl, hΨ, hnot⟩,
        fun p hp ↦ False.elim (hne ⟨p, hp⟩)⟩
  obtain ⟨⟨⟨T, F⟩, hΦT, hTS, hΨF, hFS, hnotTF⟩, hmax⟩ :=
    exists_maximal_of_chains_bounded (r := rel) hchain hrel_trans
  have hcomplete : ∀ χ ∈ S, χ ∈ T ∨ χ ∈ F := fun χ hχS ↦ by
    by_cases hT : SetSetProvableIn R S (insert χ T) F
    · by_cases hF : SetSetProvableIn R S T (insert χ F)
      · exact False.elim (hnotTF (SetSetProvableIn.cut hT hF))
      · exact Or.inr ((hmax ⟨(T, insert χ F), hΦT, hTS, hΨF.trans (Set.subset_insert χ F),
          Set.insert_subset hχS hFS, hF⟩ ⟨Set.Subset.rfl, Set.subset_insert χ F⟩).2
          (Set.mem_insert χ F))
    · exact Or.inl ((hmax ⟨(insert χ T, F), hΦT.trans (Set.subset_insert χ T),
        Set.insert_subset hχS hTS, hΨF, hFS, hT⟩ ⟨Set.subset_insert χ T, Set.Subset.rfl⟩).1
        (Set.mem_insert χ T))
  have hFeq : F = S \ T := by
    ext χ
    refine ⟨fun hχF ↦ ⟨hFS hχF, fun hχT ↦ hnotTF (SetSetProvableIn.overlap ⟨χ, hχT, hχF⟩)⟩,
      fun ⟨hχS, hχnT⟩ ↦ (hcomplete χ hχS).resolve_left hχnT⟩
  rw [hFeq] at hΨF hnotTF
  exact ⟨T, hTS, hΦT, hΨF, hnotTF⟩

/-- Rule-firing lemma against an unprovable partition `(T, S \ T)`: if every substituted premise
of `r ∈ R.schemas` lies in `T` and every substituted conclusion lies in `S`, then at least one
substituted conclusion belongs to `T`. -/
theorem mem_or_notMem_of_rule {R : SetSetCalculus L P} {S T : Set (L.Term P)}
    (hnot : ¬ SetSetProvableIn R S T (S \ T)) {r : SetSetRule L P} (hr : r ∈ R.schemas)
    (σ : P → L.Term P) (hpre : (r.subst σ).premises ⊆ T) (hconc : (r.subst σ).conclusions ⊆ S) :
    ∃ δ ∈ r.conclusions, δ.subst σ ∈ T := by
  by_contra hall; push Not at hall
  exact hnot (setSetProvableIn_step hr σ (fun γ hγ ↦ hpre ⟨γ, hγ, rfl⟩)
    (fun δ hδ ↦ hconc ⟨δ, hδ, rfl⟩) fun δ hδ ↦
      SetSetProvableIn.overlap ⟨δ.subst σ, Set.mem_insert _ _, hconc ⟨δ, hδ, rfl⟩, hall δ hδ⟩)

/-- Derived-consecution selection against an unprovable partition `(T, S \ T)`: if
`SetSetProvableIn R S Γ Δ` holds with `Γ ⊆ T` and `Δ ⊆ S`, then `Δ` meets `T`. -/
theorem exists_mem_of_provableIn {R : SetSetCalculus L P} {S T Γ Δ : Set (L.Term P)}
    (hnot : ¬ SetSetProvableIn R S T (S \ T)) (hd : SetSetProvableIn R S Γ Δ)
    (hΓ : Γ ⊆ T) (hΔ : Δ ⊆ S) : ∃ δ ∈ Δ, δ ∈ T := by
  by_contra hall; push Not at hall
  exact hnot (hd.weaken Set.Subset.rfl hΓ fun δ hδ ↦ ⟨hΔ hδ, hall δ hδ⟩)

end BoundedPartition

/-! ### Section 5.2.1: Disjunctive Fragment of Bochvar–Kleene's Logic -/

section BKDisjFragment

private theorem mem_subtermClosure_of_bkDisjFragT {α : Type*}
    {Ω : Set ((logicLanguage .bkDisjFrag).Term α)} {φ ψ : (logicLanguage .bkDisjFrag).Term α}
    (h : bkDisjFragT φ ψ ∈ Term.setSubtermClosure Ω) :
    φ ∈ Term.setSubtermClosure Ω ∧ ψ ∈ Term.setSubtermClosure Ω :=
  ⟨Term.isSubterm_mem_setSubtermClosure
    ((Term.isSubterm_func_iff (L := logicLanguage .bkDisjFrag) _ _ _).mpr
      (Or.inr ⟨0, Term.isSubterm_refl φ⟩)) h,
   Term.isSubterm_mem_setSubtermClosure
    ((Term.isSubterm_func_iff (L := logicLanguage .bkDisjFrag) _ _ _).mpr
      (Or.inr ⟨1, Term.isSubterm_refl ψ⟩)) h⟩

/-- Binary separator schema `x₀ ∨ x₁` in `logicLanguage .bkDisjFrag`. -/
@[expose] def bkDisjBinSchema : (logicLanguage .bkDisjFrag).Term (Fin 2) :=
  bkDisjFragT (Term.var 0) (Term.var 1)

/-- Instantiating `bkDisjBinSchema` at `(φ, ψ)` yields `bkDisjFragT φ ψ`. -/
@[simp, grind =]
theorem applyBin_bkDisjBinSchema {α : Type*}
    (φ ψ : (logicLanguage .bkDisjFrag).Term α) :
    bkDisjBinSchema.applyBin φ ψ = bkDisjFragT φ ψ := by
  simp only [bkDisjBinSchema, Term.applyBin_def, subst_bkDisjFragT, Term.subst,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Rule schema $\{p_1 \lor p_2\} \rhd \{p_1, p_2\}$ ($r^{\lor,1}_{\mathbf{BK}}$). -/
@[expose] def bkDisjRule1 {P : Type*} (p₁ p₂ : P) : SetSetRule (logicLanguage .bkDisjFrag) P :=
  ⟨{bkDisjFragT (Term.var p₁) (Term.var p₂)}, {Term.var p₁, Term.var p₂}⟩

/-- Rule schema $\{p_1, p_2\} \rhd \{p_1 \lor p_2\}$ ($r^{\lor,2}_{\mathbf{BK}}$). -/
@[expose] def bkDisjRule2 {P : Type*} (p₁ p₂ : P) : SetSetRule (logicLanguage .bkDisjFrag) P :=
  ⟨{Term.var p₁, Term.var p₂}, {bkDisjFragT (Term.var p₁) (Term.var p₂)}⟩

/-- Rule schema $\{p_1 \lor q_1, p_2\} \rhd \{p_1 \lor p_2\}$ ($r^{\lor,3}_{\mathbf{BK}}$). -/
@[expose] def bkDisjRule3 {P : Type*} (p₁ p₂ q₁ : P) : SetSetRule (logicLanguage .bkDisjFrag) P :=
  ⟨{bkDisjFragT (Term.var p₁) (Term.var q₁), Term.var p₂},
   {bkDisjFragT (Term.var p₁) (Term.var p₂)}⟩

/-- Rule schema $\{p_2 \lor q_1, p_1\} \rhd \{p_1 \lor p_2\}$ ($r^{\lor,4}_{\mathbf{BK}}$). -/
@[expose] def bkDisjRule4 {P : Type*} (p₁ p₂ q₁ : P) : SetSetRule (logicLanguage .bkDisjFrag) P :=
  ⟨{bkDisjFragT (Term.var p₂) (Term.var q₁), Term.var p₁},
   {bkDisjFragT (Term.var p₁) (Term.var p₂)}⟩

/-- Rule schema $\{p_1 \lor p_2, q_1\} \rhd \{p_2 \lor q_1\}$ ($r^{\lor,5}_{\mathbf{BK}}$). -/
@[expose] def bkDisjRule5 {P : Type*} (p₁ p₂ q₁ : P) : SetSetRule (logicLanguage .bkDisjFrag) P :=
  ⟨{bkDisjFragT (Term.var p₁) (Term.var p₂), Term.var q₁},
   {bkDisjFragT (Term.var p₂) (Term.var q₁)}⟩

/-- Rule schema $\{p_1 \lor q_1, p_2 \lor q_1\} \rhd \{(p_1 \lor p_2) \lor q_1, p_1\}$
($r^{\lor,6}_{\mathbf{BK}}$). -/
@[expose] def bkDisjRule6 {P : Type*} (p₁ p₂ q₁ : P) : SetSetRule (logicLanguage .bkDisjFrag) P :=
  ⟨{bkDisjFragT (Term.var p₁) (Term.var q₁), bkDisjFragT (Term.var p₂) (Term.var q₁)},
   {bkDisjFragT (bkDisjFragT (Term.var p₁) (Term.var p₂)) (Term.var q₁), Term.var p₁}⟩

/-- Rule schema $\{(p_1 \lor p_2) \lor q_1, q_1\} \rhd \{p_1 \lor q_1\}$
($r^{\lor,7}_{\mathbf{BK}}$). -/
@[expose] def bkDisjRule7 {P : Type*} (p₁ p₂ q₁ : P) : SetSetRule (logicLanguage .bkDisjFrag) P :=
  ⟨{bkDisjFragT (bkDisjFragT (Term.var p₁) (Term.var p₂)) (Term.var q₁), Term.var q₁},
   {bkDisjFragT (Term.var p₁) (Term.var q₁)}⟩

/-- Rule schema $\{(p_1 \lor p_2) \lor q_1, q_1\} \rhd \{p_2 \lor q_1\}$
($r^{\lor,8}_{\mathbf{BK}}$). -/
@[expose] def bkDisjRule8 {P : Type*} (p₁ p₂ q₁ : P) : SetSetRule (logicLanguage .bkDisjFrag) P :=
  ⟨{bkDisjFragT (bkDisjFragT (Term.var p₁) (Term.var p₂)) (Term.var q₁), Term.var q₁},
   {bkDisjFragT (Term.var p₂) (Term.var q₁)}⟩

/-- Multiple-conclusion calculus $\mathsf{R}^{\lor}_{\mathbf{BK}}$ for the disjunctive fragment of
Bochvar–Kleene's logic, consisting of the eight rule schemas $r^{\lor,1}_{\mathbf{BK}}$ through
$r^{\lor,8}_{\mathbf{BK}}$. -/
@[expose] def bkDisjFragCalculus {P : Type*} (p₁ p₂ q₁ : P) :
    SetSetCalculus (logicLanguage .bkDisjFrag) P where
  schemas :=
    {bkDisjRule1 p₁ p₂, bkDisjRule2 p₁ p₂, bkDisjRule3 p₁ p₂ q₁, bkDisjRule4 p₁ p₂ q₁,
     bkDisjRule5 p₁ p₂ q₁, bkDisjRule6 p₁ p₂ q₁, bkDisjRule7 p₁ p₂ q₁, bkDisjRule8 p₁ p₂ q₁}

/-- The calculus $\mathsf{R}^{\lor}_{\mathbf{BK}}$ has finitely many rule schemas and every schema
is finitary. -/
theorem bkDisjFragCalculus_finite_and_finitary {P : Type*} (p₁ p₂ q₁ : P) :
    (bkDisjFragCalculus p₁ p₂ q₁).schemas.Finite ∧
      (bkDisjFragCalculus p₁ p₂ q₁).IsFinitary := by
  refine ⟨(((((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert
    _).insert _).insert _, ?_⟩
  rw [SetSetCalculus.isFinitary_iff]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨Set.finite_singleton _, (Set.finite_singleton _).insert _⟩
  all_goals first
    | exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
    | exact ⟨(Set.finite_singleton _).insert _, (Set.finite_singleton _).insert _⟩

/-- Soundness of $\mathsf{R}^{\lor}_{\mathbf{BK}}$ for the three-valued disjunctive Bochvar–Kleene
matrix $\mathbb{M}_{\mathbf{BK}}^{\lor}$. -/
theorem bkDisjFragCalculus_soundForMatrix {P : Type*} (p₁ p₂ q₁ : P) :
    (bkDisjFragCalculus p₁ p₂ q₁).SoundForMatrix (logicMatrix .bkDisjFrag) := by
  rw [SetSetCalculus.soundForMatrix_iff]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    · rw [LogicalMatrix.setSetRel_iff, logicMatrix_designated, logicDesignated_bkDisjFrag]
      intro v hv
      simp only [bkDisjRule1, bkDisjRule2, bkDisjRule3, bkDisjRule4, bkDisjRule5, bkDisjRule6,
        bkDisjRule7, bkDisjRule8, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq, exists_eq_or_imp, exists_eq_left, Term.realize_var, realize_bkDisjFragT,
        mem_desOne_iff, valOne_eq] at hv ⊢
      generalize v p₁ = x, v p₂ = y, v q₁ = z at hv ⊢
      fin_cases x <;> fin_cases y <;> fin_cases z <;> revert hv <;> decide

private noncomputable def subst3 {P : Type*} (p₁ p₂ q₁ : P)
    (φ₁ φ₂ ψ₁ : (logicLanguage .bkDisjFrag).Term P) : P → (logicLanguage .bkDisjFrag).Term P :=
  have := Classical.propDecidable
  fun x ↦ if x = p₁ then φ₁ else if x = p₂ then φ₂ else if x = q₁ then ψ₁ else Term.var x

private theorem subst3_var_p1 {P : Type*} {p₁ p₂ q₁ : P}
    (φ₁ φ₂ ψ₁ : (logicLanguage .bkDisjFrag).Term P) :
    (Term.var p₁).subst (subst3 p₁ p₂ q₁ φ₁ φ₂ ψ₁) = φ₁ := by
  simp only [Term.subst, subst3, ↓reduceIte]

private theorem subst3_var_p2 {P : Type*} {p₁ p₂ q₁ : P} (hp₁₂ : p₁ ≠ p₂)
    (φ₁ φ₂ ψ₁ : (logicLanguage .bkDisjFrag).Term P) :
    (Term.var p₂).subst (subst3 p₁ p₂ q₁ φ₁ φ₂ ψ₁) = φ₂ := by
  simp only [Term.subst, subst3, hp₁₂.symm, ↓reduceIte]

private theorem subst3_var_q1 {P : Type*} {p₁ p₂ q₁ : P} (hp₁q : p₁ ≠ q₁) (hp₂q : p₂ ≠ q₁)
    (φ₁ φ₂ ψ₁ : (logicLanguage .bkDisjFrag).Term P) :
    (Term.var q₁).subst (subst3 p₁ p₂ q₁ φ₁ φ₂ ψ₁) = ψ₁ := by
  simp only [Term.subst, subst3, hp₁q.symm, hp₂q.symm, ↓reduceIte]

private theorem provableIn_of_rule_2_1 {L : Language.{u, v}} {P : Type*} {R : SetSetCalculus L P}
    {S Γ Δ : Set (L.Term P)} {a₁ a₂ b a₁' a₂' b' : L.Term P}
    (hr : ⟨{a₁, a₂}, {b}⟩ ∈ R.schemas) (σ : P → L.Term P)
    (heq : a₁.subst σ = a₁' ∧ a₂.subst σ = a₂' ∧ b.subst σ = b')
    (ha₁ : a₁' ∈ Γ) (ha₂ : a₂' ∈ Γ) (hbS : b' ∈ S) (hbΔ : b' ∈ Δ) :
    SetSetProvableIn R S Γ Δ := by
  refine setSetProvableIn_step hr σ
    (by rintro _ (rfl | rfl); · rw [heq.1]; exact ha₁
        · rw [heq.2.1]; exact ha₂)
    (by rintro _ rfl; rw [heq.2.2]; exact hbS) fun _ hδ ↦ ?_
  rcases hδ with rfl
  exact SetSetProvableIn.overlap ⟨b', by rw [heq.2.2]; exact Set.mem_insert _ _, hbΔ⟩

/-- Bounded derivability of $r^{\lor,10}_{\mathbf{BK}}$ in $\mathsf{R}^{\lor}_{\mathbf{BK}}$. -/
theorem bkDisjFragCalculus_provableIn_r10 {P : Type*} {p₁ p₂ q₁ : P}
    (hp₁₂ : p₁ ≠ p₂) (hp₁q : p₁ ≠ q₁) (hp₂q : p₂ ≠ q₁)
    {S : Set ((logicLanguage .bkDisjFrag).Term P)} {φ₁ φ₂ : (logicLanguage .bkDisjFrag).Term P}
    (hφ₁ : φ₁ ∈ S) (hφ₂ : φ₂ ∈ S) (hφ₂₁ : bkDisjFragT φ₂ φ₁ ∈ S) :
    SetSetProvableIn (bkDisjFragCalculus p₁ p₂ q₁) S
      {bkDisjFragT φ₁ φ₂} {bkDisjFragT φ₂ φ₁} := by
  refine setSetProvableIn_step (r := bkDisjRule1 p₁ p₂) (Or.inl rfl) (subst3 p₁ p₂ q₁ φ₁ φ₂ φ₁)
    (by rintro _ rfl; simp only [subst_bkDisjFragT, subst3_var_p1, subst3_var_p2 hp₁₂,
          Set.mem_singleton_iff])
    (by rintro _ (rfl | rfl); exacts [by simpa only [subst3_var_p1],
          by simpa only [subst3_var_p2 hp₁₂] ]) ?_
  rintro _ (rfl | rfl)
  · rw [subst3_var_p1]
    exact provableIn_of_rule_2_1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (subst3 p₁ p₂ q₁ φ₁ φ₂ φ₁)
      (by simp only [subst_bkDisjFragT, subst3_var_p1, subst3_var_p2 hp₁₂,
            subst3_var_q1 hp₁q hp₂q, and_self])
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (Set.mem_insert _ _) hφ₂₁ (by simp)
  · rw [subst3_var_p2 hp₁₂]
    exact provableIn_of_rule_2_1 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (subst3 p₁ p₂ q₁ φ₂ φ₁ φ₂)
      (by simp only [subst_bkDisjFragT, subst3_var_p1, subst3_var_p2 hp₁₂,
            subst3_var_q1 hp₁q hp₂q, and_self])
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (Set.mem_insert _ _) hφ₂₁ (by simp)

/-- Bounded derivability of $r^{\lor,9}_{\mathbf{BK}}$ in $\mathsf{R}^{\lor}_{\mathbf{BK}}$. -/
theorem bkDisjFragCalculus_provableIn_r9 {P : Type*} {p₁ p₂ q₁ : P}
    (hp₁₂ : p₁ ≠ p₂) (hp₁q : p₁ ≠ q₁) (hp₂q : p₂ ≠ q₁)
    {S : Set ((logicLanguage .bkDisjFrag).Term P)} {φ₁ φ₂ ψ₁ : (logicLanguage .bkDisjFrag).Term P}
    (hφ₁ : φ₁ ∈ S) (hφ₂ : φ₂ ∈ S) (hφ₂₁ : bkDisjFragT φ₂ φ₁ ∈ S) (hφ₁ψ : bkDisjFragT φ₁ ψ₁ ∈ S) :
    SetSetProvableIn (bkDisjFragCalculus p₁ p₂ q₁) S
      {bkDisjFragT φ₁ φ₂, ψ₁} {bkDisjFragT φ₁ ψ₁} := by
  refine SetSetProvableIn.cut (χ := bkDisjFragT φ₂ φ₁) ?_
    ((bkDisjFragCalculus_provableIn_r10 hp₁₂ hp₁q hp₂q hφ₁ hφ₂ hφ₂₁).weaken Set.Subset.rfl
      (by simp) (by simp))
  exact provableIn_of_rule_2_1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    (subst3 p₁ p₂ q₁ φ₂ φ₁ ψ₁)
    (by simp only [subst_bkDisjFragT, subst3_var_p1, subst3_var_p2 hp₁₂,
          subst3_var_q1 hp₁q hp₂q, and_self])
    (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Or.inr (Set.mem_singleton _))) hφ₁ψ (by simp)

/-- Both $r^{\lor,9}_{\mathbf{BK}}$ and $r^{\lor,10}_{\mathbf{BK}}$ are derivable in
$\mathsf{R}^{\lor}_{\mathbf{BK}}$. -/
theorem bkDisjFragCalculus_derivable_r9_r10 {P : Type*} {p₁ p₂ q₁ : P}
    (hp₁₂ : p₁ ≠ p₂) (hp₁q : p₁ ≠ q₁) (hp₂q : p₂ ≠ q₁)
    (φ₁ φ₂ ψ₁ : (logicLanguage .bkDisjFrag).Term P) :
    SetSetProvable (bkDisjFragCalculus p₁ p₂ q₁) {bkDisjFragT φ₁ φ₂, ψ₁} {bkDisjFragT φ₁ ψ₁} ∧
      SetSetProvable (bkDisjFragCalculus p₁ p₂ q₁) {bkDisjFragT φ₁ φ₂} {bkDisjFragT φ₂ φ₁} := by
  rw [setSetProvable_iff, setSetProvable_iff, ← setSetProvableIn_iff, ← setSetProvableIn_iff]
  exact ⟨bkDisjFragCalculus_provableIn_r9 hp₁₂ hp₁q hp₂q trivial trivial trivial trivial,
    bkDisjFragCalculus_provableIn_r10 hp₁₂ hp₁q hp₂q trivial trivial trivial⟩

private theorem fire_rule_1_2 {L : Language.{u, v}} {P : Type*} {R : SetSetCalculus L P}
    {S T : Set (L.Term P)} (hnot : ¬ SetSetProvableIn R S T (S \ T))
    {a b₁ b₂ a' b₁' b₂' : L.Term P} (hr : ⟨{a}, {b₁, b₂}⟩ ∈ R.schemas) (σ : P → L.Term P)
    (heq : a.subst σ = a' ∧ b₁.subst σ = b₁' ∧ b₂.subst σ = b₂')
    (ha : a' ∈ T) (hb₁ : b₁' ∈ S) (hb₂ : b₂' ∈ S) : b₁' ∈ T ∨ b₂' ∈ T := by
  obtain ⟨_, rfl | rfl, hT⟩ := mem_or_notMem_of_rule hnot hr σ
    (by rintro _ ⟨_, rfl, rfl⟩; dsimp only; rw [heq.1]; exact ha)
    (by rintro _ ⟨_, rfl | rfl, rfl⟩ <;> dsimp only; · rw [heq.2.1]; exact hb₁
        · rw [heq.2.2]; exact hb₂)
  exacts [Or.inl (heq.2.1 ▸ hT), Or.inr (heq.2.2 ▸ hT)]

private theorem fire_rule_2_1 {L : Language.{u, v}} {P : Type*} {R : SetSetCalculus L P}
    {S T : Set (L.Term P)} (hnot : ¬ SetSetProvableIn R S T (S \ T))
    {a₁ a₂ b a₁' a₂' b' : L.Term P} (hr : ⟨{a₁, a₂}, {b}⟩ ∈ R.schemas) (σ : P → L.Term P)
    (heq : a₁.subst σ = a₁' ∧ a₂.subst σ = a₂' ∧ b.subst σ = b')
    (ha₁ : a₁' ∈ T) (ha₂ : a₂' ∈ T) (hb : b' ∈ S) : b' ∈ T := by
  obtain ⟨_, rfl, hT⟩ := mem_or_notMem_of_rule hnot hr σ
    (by rintro _ ⟨_, rfl | rfl, rfl⟩ <;> dsimp only; · rw [heq.1]; exact ha₁
        · rw [heq.2.1]; exact ha₂)
    (by rintro _ ⟨_, rfl, rfl⟩; dsimp only; rw [heq.2.2]; exact hb)
  rwa [heq.2.2] at hT

private theorem fire_rule_2_2 {L : Language.{u, v}} {P : Type*} {R : SetSetCalculus L P}
    {S T : Set (L.Term P)} (hnot : ¬ SetSetProvableIn R S T (S \ T))
    {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : L.Term P} (hr : ⟨{a₁, a₂}, {b₁, b₂}⟩ ∈ R.schemas)
    (σ : P → L.Term P) (heq : a₁.subst σ = a₁' ∧ a₂.subst σ = a₂' ∧ b₁.subst σ = b₁' ∧
      b₂.subst σ = b₂') (ha₁ : a₁' ∈ T) (ha₂ : a₂' ∈ T) (hb₁ : b₁' ∈ S) (hb₂ : b₂' ∈ S) :
    b₁' ∈ T ∨ b₂' ∈ T := by
  obtain ⟨_, rfl | rfl, hT⟩ := mem_or_notMem_of_rule hnot hr σ
    (by rintro _ ⟨_, rfl | rfl, rfl⟩ <;> dsimp only; · rw [heq.1]; exact ha₁
        · rw [heq.2.1]; exact ha₂)
    (by rintro _ ⟨_, rfl | rfl, rfl⟩ <;> dsimp only; · rw [heq.2.2.1]; exact hb₁
        · rw [heq.2.2.2]; exact hb₂)
  exacts [Or.inl (heq.2.2.1 ▸ hT), Or.inr (heq.2.2.2 ▸ hT)]

/-- Bounded $\{p_1 \lor p_2\}$-analytic completeness of $\mathsf{R}^{\lor}_{\mathbf{BK}}$ for
$\mathbb{M}_{\mathbf{BK}}^{\lor}$: every semantic consecution
$\Phi \rhd_{\mathbb{M}_{\mathbf{BK}}^{\lor}} \Psi$ admits a derivation bounded inside
`Term.binSepSubtermClosure bkDisjBinSchema (Φ ∪ Ψ)`. -/
theorem bkDisjFragCalculus_provableIn_of_setSetRel {P : Type*} {p₁ p₂ q₁ : P}
    (hp₁₂ : p₁ ≠ p₂) (hp₁q : p₁ ≠ q₁) (hp₂q : p₂ ≠ q₁)
    {Φ Ψ : Set ((logicLanguage .bkDisjFrag).Term P)}
    (hM : (logicMatrix .bkDisjFrag).setSetRel P Φ Ψ) :
    SetSetProvableIn (bkDisjFragCalculus p₁ p₂ q₁)
      (Term.binSepSubtermClosure bkDisjBinSchema (Φ ∪ Ψ)) Φ Ψ := by
  classical
  let Sub := Term.setSubtermClosure (Φ ∪ Ψ)
  let S := Term.binSepSubtermClosure bkDisjBinSchema (Φ ∪ Ψ)
  have hSubS : Sub ⊆ S :=
    Term.setSubtermClosure_subset_binSepSubtermClosure bkDisjBinSchema (Φ ∪ Ψ)
  have hbinS : ∀ {φ ψ}, φ ∈ Sub → ψ ∈ Sub → bkDisjFragT φ ψ ∈ S := fun hφ hψ ↦
    Or.inr ⟨_, hφ, _, hψ, (applyBin_bkDisjBinSchema _ _).symm⟩
  have hΦSub : Φ ⊆ Sub := Set.subset_union_left.trans (Term.subset_setSubtermClosure (Φ ∪ Ψ))
  have hΨSub : Ψ ⊆ Sub := Set.subset_union_right.trans (Term.subset_setSubtermClosure (Φ ∪ Ψ))
  by_contra hnot
  obtain ⟨T, _, hΦT, hΨF, hnotTF⟩ := exists_bounded_partition_of_not_provableIn
    (bkDisjFragCalculus_finite_and_finitary p₁ p₂ q₁).2 (hΦSub.trans hSubS)
    (hΨSub.trans hSubS) hnot
  have hsub1 := @subst3_var_p1 P p₁ p₂ q₁
  have hsub2 := @subst3_var_p2 P p₁ p₂ q₁ hp₁₂
  have hsubq := @subst3_var_q1 P p₁ p₂ q₁ hp₁q hp₂q
  have hr1 : ∀ {φ ψ}, bkDisjFragT φ ψ ∈ T → φ ∈ S → ψ ∈ S → φ ∈ T ∨ ψ ∈ T :=
    fun {φ ψ} hT hφS hψS ↦ fire_rule_1_2 hnotTF (Or.inl rfl) (subst3 p₁ p₂ q₁ φ ψ φ)
      (by simp only [subst_bkDisjFragT, hsub1, hsub2, and_self]) hT hφS hψS
  have hr2 : ∀ {φ ψ}, φ ∈ T → ψ ∈ T → bkDisjFragT φ ψ ∈ S → bkDisjFragT φ ψ ∈ T :=
    fun {φ ψ} hφT hψT hS ↦ fire_rule_2_1 hnotTF (Or.inr (Or.inl rfl)) (subst3 p₁ p₂ q₁ φ ψ φ)
      (by simp only [subst_bkDisjFragT, hsub1, hsub2, and_self]) hφT hψT hS
  suffices hex : ∃ valFmla : (logicLanguage .bkDisjFrag).Term P → Fin 3,
      (∀ χ, valFmla χ = 2 ↔ χ ∈ T) ∧
      ∀ χ ∈ Sub, χ.realize (fun x ↦ valFmla (Term.var x)) = valFmla χ by
    obtain ⟨valFmla, hdes, hreal⟩ := hex
    rw [LogicalMatrix.setSetRel_iff, logicMatrix_designated, logicDesignated_bkDisjFrag] at hM
    obtain ⟨δ, hδΨ, hδD⟩ := hM (fun x ↦ valFmla (Term.var x)) fun γ hγ ↦ by
      rw [hreal γ (hΦSub hγ), mem_desOne_iff, valOne_eq]; exact (hdes γ).mpr (hΦT hγ)
    rw [hreal δ (hΨSub hδΨ), mem_desOne_iff, valOne_eq, hdes δ] at hδD
    exact (hΨF hδΨ).2 hδD
  by_cases ha : ∀ φ ∈ T ∩ Sub, ∀ ψ ∈ (S \ T) ∩ Sub, bkDisjFragT φ ψ ∈ T
  · let val₁ : (logicLanguage .bkDisjFrag).Term P → Fin 3 := fun χ ↦ if χ ∈ T then 2 else 0
    refine ⟨val₁, fun χ ↦ by dsimp only [val₁]; split_ifs with h <;> simp [h], ?_⟩
    intro χ
    induction χ using bkDisjFragTerm_ind with
    | hvar _ => intro _; rfl
    | hdisj φ ψ ihφ ihψ =>
      intro hχ
      obtain ⟨hφ, hψ⟩ := mem_subtermClosure_of_bkDisjFragT hχ
      rw [realize_bkDisjFragT, ihφ hφ, ihψ hψ]
      by_cases hφT : φ ∈ T <;> by_cases hψT : ψ ∈ T
      · simp only [val₁, hφT, hψT, hr2 hφT hψT (hbinS hφ hψ), ↓reduceIte]; decide
      · simp only [val₁, hφT, hψT, ha φ ⟨hφT, hφ⟩ ψ ⟨⟨hSubS hψ, hψT⟩, hψ⟩, ↓reduceIte]; decide
      · obtain ⟨_, rfl, hT⟩ := exists_mem_of_provableIn hnotTF
          (bkDisjFragCalculus_provableIn_r10 hp₁₂ hp₁q hp₂q (hSubS hψ) (hSubS hφ) (hbinS hφ hψ))
          (Set.singleton_subset_iff.mpr (ha ψ ⟨hψT, hψ⟩ φ ⟨⟨hSubS hφ, hφT⟩, hφ⟩))
          (Set.singleton_subset_iff.mpr (hbinS hφ hψ))
        simp only [val₁, hφT, hψT, hT, ↓reduceIte]; decide
      · have hnT : bkDisjFragT φ ψ ∉ T := fun hT ↦ (hr1 hT (hSubS hφ) (hSubS hψ)).elim hφT hψT
        simp only [val₁, hφT, hψT, hnT, ↓reduceIte]; decide
  · push Not at ha
    obtain ⟨ψt, ⟨hψtT, hψtSub⟩, _, _, _⟩ := ha
    let val₂ : (logicLanguage .bkDisjFrag).Term P → Fin 3 :=
      fun χ ↦ if χ ∈ T then 2 else if bkDisjFragT χ ψt ∈ T then 0 else 1
    refine ⟨val₂, fun χ ↦ by dsimp only [val₂]; split_ifs with h₁ _ <;> simp [h₁], ?_⟩
    intro χ
    induction χ using bkDisjFragTerm_ind with
    | hvar _ => intro _; rfl
    | hdisj φ ψ ihφ ihψ =>
      intro hχ
      obtain ⟨hφ, hψ⟩ := mem_subtermClosure_of_bkDisjFragT hχ
      let σ := subst3 p₁ p₂ q₁ φ ψ ψt
      have fire21 : ∀ {a₁ a₂ b a₁' a₂' b'},
          ⟨{a₁, a₂}, {b}⟩ ∈ (bkDisjFragCalculus p₁ p₂ q₁).schemas →
          (a₁.subst σ = a₁' ∧ a₂.subst σ = a₂' ∧ b.subst σ = b') →
          a₁' ∈ T → a₂' ∈ T → b' ∈ S → b' ∈ T := fun hr heq ↦ fire_rule_2_1 hnotTF hr σ heq
      rw [realize_bkDisjFragT, ihφ hφ, ihψ hψ]
      by_cases hφu : φ ∉ T ∧ bkDisjFragT φ ψt ∉ T
      · have hnT : bkDisjFragT φ ψ ∉ T := fun hT ↦ by
          obtain ⟨_, rfl, h⟩ := exists_mem_of_provableIn hnotTF
            (bkDisjFragCalculus_provableIn_r9 hp₁₂ hp₁q hp₂q (hSubS hφ) (hSubS hψ)
              (hbinS hψ hφ) (hbinS hφ hψtSub))
            (by rintro _ (rfl | rfl); exacts [hT, hψtT])
            (Set.singleton_subset_iff.mpr (hbinS hφ hψtSub))
          exact hφu.2 h
        have hnTt : bkDisjFragT (bkDisjFragT φ ψ) ψt ∉ T := fun hTt ↦ hφu.2 (fire21
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
          (by simp only [σ, subst_bkDisjFragT, hsub1, hsub2, hsubq, and_self])
          hTt hψtT (hbinS hφ hψtSub))
        have hvφ : val₂ φ = 1 := by simp only [val₂, hφu.1, hφu.2, ↓reduceIte]
        have hvχ : val₂ (bkDisjFragT φ ψ) = 1 := by simp only [val₂, hnT, hnTt, ↓reduceIte]
        rw [hvφ, hvχ]; generalize val₂ ψ = y; fin_cases y <;> decide
      · by_cases hψu : ψ ∉ T ∧ bkDisjFragT ψ ψt ∉ T
        · have hnT : bkDisjFragT φ ψ ∉ T := fun hT ↦ hψu.2 (fire21
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            (by simp only [σ, subst_bkDisjFragT, hsub1, hsub2, hsubq, and_self])
            hT hψtT (hbinS hψ hψtSub))
          have hnTt : bkDisjFragT (bkDisjFragT φ ψ) ψt ∉ T := fun hTt ↦ hψu.2 (fire21
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
            (by simp only [σ, subst_bkDisjFragT, hsub1, hsub2, hsubq, and_self])
            hTt hψtT (hbinS hψ hψtSub))
          have hvψ : val₂ ψ = 1 := by simp only [val₂, hψu.1, hψu.2, ↓reduceIte]
          have hvχ : val₂ (bkDisjFragT φ ψ) = 1 := by simp only [val₂, hnT, hnTt, ↓reduceIte]
          rw [hvψ, hvχ]; generalize val₂ φ = x; fin_cases x <;> decide
        · by_cases hφT : φ ∈ T <;> by_cases hψT : ψ ∈ T
          · simp only [val₂, hφT, hψT, hr2 hφT hψT (hbinS hφ hψ), ↓reduceIte]; decide
          · have hψt' : bkDisjFragT ψ ψt ∈ T := by tauto
            have hT := fire21 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              (by simp only [σ, subst_bkDisjFragT, hsub1, hsub2, hsubq, and_self])
              hψt' hφT (hbinS hφ hψ)
            simp only [val₂, hφT, hψT, hψt', hT, ↓reduceIte]; decide
          · have hφt' : bkDisjFragT φ ψt ∈ T := by tauto
            have hT := fire21 (Or.inr (Or.inr (Or.inl rfl)))
              (by simp only [σ, subst_bkDisjFragT, hsub1, hsub2, hsubq, and_self])
              hφt' hψT (hbinS hφ hψ)
            simp only [val₂, hφT, hψT, hφt', hT, ↓reduceIte]; decide
          · have hφt' : bkDisjFragT φ ψt ∈ T := by tauto
            have hψt' : bkDisjFragT ψ ψt ∈ T := by tauto
            have hnT : bkDisjFragT φ ψ ∉ T := fun hT ↦ (hr1 hT (hSubS hφ) (hSubS hψ)).elim hφT hψT
            have hTt : bkDisjFragT (bkDisjFragT φ ψ) ψt ∈ T := (fire_rule_2_2 hnotTF
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) σ
              (by simp only [σ, subst_bkDisjFragT, hsub1, hsub2, hsubq, and_self])
              hφt' hψt' (hbinS hχ hψtSub) (hSubS hφ)).resolve_right hφT
            simp only [val₂, hφT, hψT, hφt', hψt', hnT, hTt, ↓reduceIte]; decide

/-- Completeness (adequacy) and $\{p_1 \lor p_2\}$-analyticity of
$\mathsf{R}^{\lor}_{\mathbf{BK}}$ for the three-valued disjunctive Bochvar–Kleene matrix
$\mathbb{M}_{\mathbf{BK}}^{\lor}$. -/
theorem bkDisjFragCalculus_complete_and_analytic {P : Type*} {p₁ p₂ q₁ : P}
    (hp₁₂ : p₁ ≠ p₂) (hp₁q : p₁ ≠ q₁) (hp₂q : p₂ ≠ q₁) :
    (bkDisjFragCalculus p₁ p₂ q₁).AdequateForMatrix (logicMatrix .bkDisjFrag) ∧
      (bkDisjFragCalculus p₁ p₂ q₁).IsGenThetaAnalytic
        {bkDisjFragT (Term.var p₁) (Term.var p₂)} ∧
      ∀ Φ Ψ : Set ((logicLanguage .bkDisjFrag).Term P),
        (logicMatrix .bkDisjFrag).setSetRel P Φ Ψ →
        SetSetProvableIn (bkDisjFragCalculus p₁ p₂ q₁)
          (Term.binSepSubtermClosure bkDisjBinSchema (Φ ∪ Ψ)) Φ Ψ := by
  have hsound := bkDisjFragCalculus_soundForMatrix p₁ p₂ q₁
  refine ⟨?_, ?_, fun Φ Ψ hM ↦ bkDisjFragCalculus_provableIn_of_setSetRel hp₁₂ hp₁q hp₂q hM⟩
  · rw [SetSetCalculus.adequateForMatrix_iff_sound_and_complete]
    refine ⟨hsound, fun Φ Ψ hM ↦ ?_⟩
    rw [setSetProvable_iff, ← setSetProvableIn_iff]
    exact (bkDisjFragCalculus_provableIn_of_setSetRel hp₁₂ hp₁q hp₂q hM).weaken
      (Set.subset_univ _) Set.Subset.rfl Set.Subset.rfl
  · rw [SetSetCalculus.isGenThetaAnalytic_iff]
    intro Φ Ψ hprov
    have hbd := bkDisjFragCalculus_provableIn_of_setSetRel hp₁₂ hp₁q hp₂q
      (SetSetCalculus.sound hsound hprov)
    have hsub :=
      Term.binSepSubtermClosure_subset_genSepSubtermClosure bkDisjBinSchema hp₁₂ (Φ ∪ Ψ)
    rw [applyBin_bkDisjBinSchema] at hsub
    exact hbd.weaken hsub Set.Subset.rfl Set.Subset.rfl

end BKDisjFragment

end Papers.arxiv_2401_03274
