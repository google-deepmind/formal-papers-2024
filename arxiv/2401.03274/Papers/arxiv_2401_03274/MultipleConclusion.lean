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
public import Papers.arxiv_2401_03274.Prerequisites.Logic.MatrixLogic.FilterDuality

/-!
# Multiple-Conclusion ($\textsc{Set-Set}$) Calculi, Rooted-Tree Derivations, and Filter Duality

This module formalizes the general proof-theoretic framework of multiple-conclusion
($\textsc{Set-Set}$) Hilbert-style calculi in Section 5 (`MultipleConclusionCalculi.tex`,
lines 33–53, 218–370, 609–715) of Greati, Greco, Marcelino, Palmigiano, and Rivieccio
(`arXiv:2401.03274v1`), under standard Lean axioms:

1. **Subrules, dilutions, and empty-succedent non-derivability** (lines 33–53, 161–168, 1065):
   `IsSubrule`, `IsDilution`, `IsSubrule.setSetProvable`, and
   `not_setSetProvable_empty_of_conclusions_nonempty`.
2. **Rooted-tree $\mathsf{R}$-derivations with discontinuation $\star$** (Figure 2, lines 218–370):
   the inductive tree carrier `RDerivTree` with unexpanded leaves, $\star$-discontinued nodes, and
   nonempty rule expansions, node-formula sets `RDerivTree.fmlas`, $\Psi$-closure
   `RDerivTree.IsClosedFor`, $\mathsf{R}$-proofs `IsRProof`, exact equivalences to
   `SetSetProvable` and `SetSetProvableIn`, and the Shoesmith–Smiley smallest-logic proposition
   (`rProof_induces_smallest_setSetLogic`, lines 357–370).
3. **$\Theta$-analyticity, trivial matrices, and filter-complementation duality** (lines 609–715):
   equivalence of $\varnothing$- and $\{p\}$-analyticity with standard analyticity
   (`isThetaAnalytic_empty_iff`, `isThetaAnalytic_singleton_var_iff`), axiomatizations of trivial
   matrices (`trivialEmptyCalculus`, `trivialUnivCalculus`), and upside-down calculus duality under
   matrix filter complementation (`filterComplementation_upsideDown_duality`).

Concrete three-valued calculi and proof trees from lines 55–209 and 372–420 live in
`Papers.arxiv_2401_03274.MultipleConclusionExamples`.

## Main declarations

- `Papers.arxiv_2401_03274.IsSubrule`, `Papers.arxiv_2401_03274.IsDilution`,
  `Papers.arxiv_2401_03274.not_setSetProvable_empty_of_conclusions_nonempty`.
- `Papers.arxiv_2401_03274.RDerivTree`, `Papers.arxiv_2401_03274.RDerivTree.fmlas`,
  `Papers.arxiv_2401_03274.RDerivTree.IsClosedFor`, `Papers.arxiv_2401_03274.IsRProof`,
  `Papers.arxiv_2401_03274.exists_rProof_iff_setSetProvable`,
  `Papers.arxiv_2401_03274.exists_rProof_fmlas_subset_iff_setSetProvableIn`,
  `Papers.arxiv_2401_03274.rProof_induces_smallest_setSetLogic`.
- `Papers.arxiv_2401_03274.isThetaAnalytic_empty_iff`,
  `Papers.arxiv_2401_03274.isThetaAnalytic_singleton_var_iff`,
  `Papers.arxiv_2401_03274.trivialEmptyCalculus`,
  `Papers.arxiv_2401_03274.trivialUnivCalculus`,
  `Papers.arxiv_2401_03274.trivialEmptyCalculus_adequate`,
  `Papers.arxiv_2401_03274.trivialUnivCalculus_adequate`,
  `Papers.arxiv_2401_03274.filterComplementation_upsideDown_duality`.

## Source correspondence

- `MultipleConclusionCalculi.tex` (`arXiv:2401.03274v1`):
  - `\label{def:mcInferenceRule}` (lines 33–53, 1065): `IsSubrule`, `IsDilution`.
  - `\label{fig:derivationscheme}` and Proposition (lines 218–370): `RDerivTree`,
    `RDerivTree.IsClosedFor`, `IsRProof`, `rProof_induces_smallest_setSetLogic`.
  - `\label{def:axiomatizes}`, and lines 609–715:
    `isThetaAnalytic_empty_iff`, `isThetaAnalytic_singleton_var_iff`,
    `trivialEmptyCalculus_adequate`, `trivialUnivCalculus_adequate`,
    `filterComplementation_upsideDown_duality`.

## Formalization Notes

None in lines 33–715.
-/

public section

universe u v w

namespace Papers.arxiv_2401_03274

open FirstOrder FirstOrder.Language MatrixLogic

/-! ### Subrules, Dilutions, and Empty-Succedent Guard (`MultipleConclusionCalculi.tex` L33–53) -/

section SubrulesAndDilutions

variable {L : Language.{u, v}} {P : Type w}

/-- A $\textsc{Set-Set}$ rule `r'` is a subrule (subschema) of `r` when both its antecedent and
succedent are subsets of those of `r` (`MultipleConclusionCalculi.tex`, lines 40–44). -/
@[expose] def IsSubrule (r' r : SetSetRule L P) : Prop :=
  r'.premises ⊆ r.premises ∧ r'.conclusions ⊆ r.conclusions

/-- Definitional equality for `IsSubrule`. -/
theorem isSubrule_def (r' r : SetSetRule L P) :
    IsSubrule r' r = (r'.premises ⊆ r.premises ∧ r'.conclusions ⊆ r.conclusions) := rfl

/-- Logical characterization of `IsSubrule`. -/
@[simp, grind =]
theorem isSubrule_iff (r' r : SetSetRule L P) :
    IsSubrule r' r ↔ r'.premises ⊆ r.premises ∧ r'.conclusions ⊆ r.conclusions := Iff.rfl

/-- A $\textsc{Set-Set}$ rule `r'` is a dilution of `r` when `r` is a subrule of `r'`
(`MultipleConclusionCalculi.tex`, line 1065). -/
@[expose] def IsDilution (r' r : SetSetRule L P) : Prop :=
  IsSubrule r r'

/-- Definitional equality for `IsDilution`. -/
theorem isDilution_def (r' r : SetSetRule L P) :
    IsDilution r' r = IsSubrule r r' := rfl

/-- Logical characterization of `IsDilution`. -/
@[simp, grind =]
theorem isDilution_iff (r' r : SetSetRule L P) :
    IsDilution r' r ↔ r.premises ⊆ r'.premises ∧ r.conclusions ⊆ r'.conclusions := Iff.rfl

/-- Any rule diluted from a schema `r' ∈ R.schemas` is derivable in `R` by property `(D)`. -/
theorem IsSubrule.setSetProvable {R : SetSetCalculus L P} {r' r : SetSetRule L P}
    (hsub : IsSubrule r' r) (hr' : r' ∈ R.schemas) :
    SetSetProvable R r.premises r.conclusions :=
  SetSetProvable.dilution (SetSetProvable.rule_base hr') hsub.1 hsub.2

/-- If every rule schema of a $\textsc{Set-Set}$ calculus `R` has a nonempty succedent, then no
statement with empty succedent is derivable in `R`. -/
theorem not_setSetProvable_empty_of_conclusions_nonempty {R : SetSetCalculus L P}
    (hne : ∀ r ∈ R.schemas, r.conclusions.Nonempty) (Γ : Set (L.Term P)) :
    ¬ SetSetProvable R Γ ∅ := by
  rw [setSetProvable_iff]
  rintro ⟨d⟩
  have haux : ∀ {Γ' Δ' : Set (L.Term P)}, SetSetDerivIn R Set.univ Γ' Δ' → Δ' = ∅ → False := by
    intro Γ' Δ' d'
    induction d' with
    | overlap h =>
      intro hΔ'
      rw [hΔ', Set.inter_empty] at h
      exact Set.not_nonempty_empty h
    | @step _ _ r _ hr _ _ _ ih =>
      intro hΔ'
      obtain ⟨δ, hδ⟩ := hne r hr
      exact ih δ hδ hΔ'
  exact haux d rfl

/-- `Prop`-valued rule-application step for `SetSetProvableIn R S Γ Δ`. -/
theorem setSetProvableIn_step {R : SetSetCalculus L P} {S Γ Δ : Set (L.Term P)}
    {r : SetSetRule L P} (hr : r ∈ R.schemas) (σ : P → L.Term P)
    (hpre : ∀ γ ∈ r.premises, γ.subst σ ∈ Γ)
    (hS : ∀ δ ∈ r.conclusions, δ.subst σ ∈ S)
    (hchild : ∀ δ ∈ r.conclusions, SetSetProvableIn R S (insert (δ.subst σ) Γ) Δ) :
    SetSetProvableIn R S Γ Δ := by
  rw [setSetProvableIn_iff]
  exact ⟨SetSetDerivIn.step r σ hr hpre hS
    fun δ hδ ↦ Classical.choice ((setSetProvableIn_iff R S _ Δ).mp (hchild δ hδ))⟩

/-- `Prop`-valued rule-application step for `SetSetProvable R Γ Δ`. -/
theorem setSetProvable_step {R : SetSetCalculus L P} {Γ Δ : Set (L.Term P)}
    {r : SetSetRule L P} (hr : r ∈ R.schemas) (σ : P → L.Term P)
    (hpre : ∀ γ ∈ r.premises, γ.subst σ ∈ Γ)
    (hchild : ∀ δ ∈ r.conclusions, SetSetProvable R (insert (δ.subst σ) Γ) Δ) :
    SetSetProvable R Γ Δ := by
  rw [setSetProvable_iff]
  exact ⟨SetSetDerivIn.step r σ hr hpre (fun _ _ ↦ trivial)
    fun δ hδ ↦ Classical.choice ((setSetProvable_iff R _ Δ).mp (hchild δ hδ))⟩

end SubrulesAndDilutions

/-! ### Rooted-Tree $\mathsf{R}$-Derivations with Discontinuation $\star$ (L218–370) -/

section RDerivationsAndProofs

variable {L : Language.{u, v}} {P : Type w}

/-- Rooted directed $\mathsf{R}$-derivation trees matching Figure 2
(`MultipleConclusionCalculi.tex`, lines 218–312):
- `leaf Φ`: an unexpanded leaf node labelled with `Φ`;
- `discontinue Φ r hr σ hprem hemp`: a node labelled `Φ` expanded by a rule instance `r.subst σ`
  with empty succedent into a single child labelled with the discontinuation symbol $\star$;
- `expand Φ r hr σ hprem hne children`: a node labelled `Φ` expanded by a rule instance
  `r.subst σ` with nonempty succedent into one child labelled `insert ψ Φ` for each
  `ψ ∈ (r.subst σ).conclusions`. -/
inductive RDerivTree (R : SetSetCalculus L P) : Set (L.Term P) → Type (max u w) where
  /-- Unexpanded leaf node labelled with `Φ`. -/
  | leaf (Φ : Set (L.Term P)) : RDerivTree R Φ
  /-- Node labelled `Φ` discontinued into $\star$ by an empty-succedent rule instance `r.subst σ`.
  -/
  | discontinue (Φ : Set (L.Term P)) (r : SetSetRule L P) (hr : r ∈ R.schemas)
      (σ : P → L.Term P) (hprem : (r.subst σ).premises ⊆ Φ)
      (hemp : (r.subst σ).conclusions = ∅) : RDerivTree R Φ
  /-- Node labelled `Φ` expanded into child subtrees for each `ψ ∈ (r.subst σ).conclusions`. -/
  | expand (Φ : Set (L.Term P)) (r : SetSetRule L P) (hr : r ∈ R.schemas)
      (σ : P → L.Term P) (hprem : (r.subst σ).premises ⊆ Φ)
      (hne : (r.subst σ).conclusions.Nonempty)
      (children : ∀ ψ ∈ (r.subst σ).conclusions, RDerivTree R (insert ψ Φ)) :
      RDerivTree R Φ

/-- Set $\mathsf{fmlas}(\mathsf{t})$ of all formulas occurring in the node labels of an
$\mathsf{R}$-derivation tree `t` (`MultipleConclusionCalculi.tex`, lines 613–615, 1066–1068). -/
@[expose] def RDerivTree.fmlas {R : SetSetCalculus L P} :
    ∀ {Φ : Set (L.Term P)}, RDerivTree R Φ → Set (L.Term P)
  | Φ, .leaf _ => Φ
  | Φ, .discontinue _ _ _ _ _ _ => Φ
  | Φ, .expand _ r _ σ _ _ children =>
      Φ ∪ ⋃ ψ, ⋃ (hψ : ψ ∈ (r.subst σ).conclusions), (children ψ hψ).fmlas

/-- Formulas of an unexpanded leaf tree `RDerivTree.leaf Φ`. -/
@[simp, grind =]
theorem RDerivTree.fmlas_leaf {R : SetSetCalculus L P} (Φ : Set (L.Term P)) :
    (RDerivTree.leaf (R := R) Φ).fmlas = Φ := rfl

/-- Formulas of a $\star$-discontinued tree `RDerivTree.discontinue`. -/
@[simp, grind =]
theorem RDerivTree.fmlas_discontinue {R : SetSetCalculus L P} (Φ : Set (L.Term P))
    (r : SetSetRule L P) (hr : r ∈ R.schemas) (σ : P → L.Term P)
    (hprem : (r.subst σ).premises ⊆ Φ) (hemp : (r.subst σ).conclusions = ∅) :
    (RDerivTree.discontinue Φ r hr σ hprem hemp).fmlas = Φ := rfl

/-- Formulas of an expanded tree `RDerivTree.expand`. -/
@[simp, grind =]
theorem RDerivTree.fmlas_expand {R : SetSetCalculus L P} (Φ : Set (L.Term P))
    (r : SetSetRule L P) (hr : r ∈ R.schemas) (σ : P → L.Term P)
    (hprem : (r.subst σ).premises ⊆ Φ) (hne : (r.subst σ).conclusions.Nonempty)
    (children : ∀ ψ ∈ (r.subst σ).conclusions, RDerivTree R (insert ψ Φ)) :
    (RDerivTree.expand Φ r hr σ hprem hne children).fmlas =
      Φ ∪ ⋃ ψ, ⋃ (hψ : ψ ∈ (r.subst σ).conclusions), (children ψ hψ).fmlas := rfl

/-- Every formula in the root label `Φ` belongs to `t.fmlas`. -/
theorem RDerivTree.root_subset_fmlas {R : SetSetCalculus L P} {Φ : Set (L.Term P)}
    (t : RDerivTree R Φ) : Φ ⊆ t.fmlas := by
  cases t with
  | leaf => exact Set.Subset.rfl
  | discontinue => exact Set.Subset.rfl
  | expand => exact Set.subset_union_left

/-- Predicate asserting that every leaf of an $\mathsf{R}$-derivation `t` is $\Psi$-closed, i.e.,
either labelled with $\star$ or sharing a formula with `Ψ`
(`MultipleConclusionCalculi.tex`, lines 326–335). -/
@[expose] def RDerivTree.IsClosedFor {R : SetSetCalculus L P} (Ψ : Set (L.Term P)) :
    ∀ {Φ : Set (L.Term P)}, RDerivTree R Φ → Prop
  | Φ, .leaf _ => (Φ ∩ Ψ).Nonempty
  | _, .discontinue _ _ _ _ _ _ => True
  | _, .expand _ r _ σ _ _ children =>
      ∀ ψ (hψ : ψ ∈ (r.subst σ).conclusions), (children ψ hψ).IsClosedFor Ψ

/-- $\Psi$-closure of `RDerivTree.leaf Φ`. -/
@[simp, grind =]
theorem RDerivTree.isClosedFor_leaf {R : SetSetCalculus L P} (Φ Ψ : Set (L.Term P)) :
    (RDerivTree.leaf (R := R) Φ).IsClosedFor Ψ ↔ (Φ ∩ Ψ).Nonempty := Iff.rfl

/-- Every $\star$-discontinued leaf is $\Psi$-closed. -/
@[simp, grind =]
theorem RDerivTree.isClosedFor_discontinue {R : SetSetCalculus L P} (Φ Ψ : Set (L.Term P))
    (r : SetSetRule L P) (hr : r ∈ R.schemas) (σ : P → L.Term P)
    (hprem : (r.subst σ).premises ⊆ Φ) (hemp : (r.subst σ).conclusions = ∅) :
    (RDerivTree.discontinue Φ r hr σ hprem hemp).IsClosedFor Ψ ↔ True := Iff.rfl

/-- $\Psi$-closure of `RDerivTree.expand`. -/
@[simp, grind =]
theorem RDerivTree.isClosedFor_expand {R : SetSetCalculus L P} (Φ Ψ : Set (L.Term P))
    (r : SetSetRule L P) (hr : r ∈ R.schemas) (σ : P → L.Term P)
    (hprem : (r.subst σ).premises ⊆ Φ) (hne : (r.subst σ).conclusions.Nonempty)
    (children : ∀ ψ ∈ (r.subst σ).conclusions, RDerivTree R (insert ψ Φ)) :
    (RDerivTree.expand Φ r hr σ hprem hne children).IsClosedFor Ψ ↔
      ∀ ψ (hψ : ψ ∈ (r.subst σ).conclusions), (children ψ hψ).IsClosedFor Ψ := Iff.rfl

/-- Existence of an $\mathsf{R}$-proof of $(\Phi, \Psi)$: a $\Psi$-closed $\mathsf{R}$-derivation
whose root is labelled with a subset of `Φ` (`MultipleConclusionCalculi.tex`, lines 337–343). -/
@[expose] def IsRProof (R : SetSetCalculus L P) (Φ Ψ : Set (L.Term P)) : Prop :=
  ∃ Φ₀ ⊆ Φ, ∃ t : RDerivTree R Φ₀, t.IsClosedFor Ψ

/-- Definitional equality for `IsRProof`. -/
theorem isRProof_def (R : SetSetCalculus L P) (Φ Ψ : Set (L.Term P)) :
    IsRProof R Φ Ψ = (∃ Φ₀ ⊆ Φ, ∃ t : RDerivTree R Φ₀, t.IsClosedFor Ψ) := rfl

/-- Logical characterization of `IsRProof`. -/
@[simp, grind =]
theorem isRProof_iff (R : SetSetCalculus L P) (Φ Ψ : Set (L.Term P)) :
    IsRProof R Φ Ψ ↔ ∃ Φ₀ ⊆ Φ, ∃ t : RDerivTree R Φ₀, t.IsClosedFor Ψ := Iff.rfl

private theorem rDerivTree_to_setSetProvableIn {R : SetSetCalculus L P}
    {S Φ₀ Ψ : Set (L.Term P)} (t : RDerivTree R Φ₀) (hcl : t.IsClosedFor Ψ)
    (hfmlas : t.fmlas ⊆ S) : SetSetProvableIn R S Φ₀ Ψ := by
  induction t with
  | leaf Δ =>
    exact SetSetProvableIn.overlap hcl
  | discontinue Δ r hr σ hprem hemp =>
    rw [setSetProvableIn_iff]
    refine ⟨SetSetDerivIn.discont r σ hr (fun γ hγ ↦ hprem ⟨γ, hγ, rfl⟩) ?_⟩
    rw [SetSetRule.subst_conclusions, Set.image_eq_empty] at hemp
    exact hemp
  | expand Δ r hr σ hprem hne children ih =>
    rw [RDerivTree.fmlas_expand] at hfmlas
    rw [RDerivTree.isClosedFor_expand] at hcl
    rw [setSetProvableIn_iff]
    refine ⟨SetSetDerivIn.step r σ hr (fun γ hγ ↦ hprem ⟨γ, hγ, rfl⟩) (fun δ hδ ↦ ?_)
      fun δ hδ ↦ Classical.choice ?_⟩
    · have hψ : δ.subst σ ∈ (r.subst σ).conclusions := ⟨δ, hδ, rfl⟩
      have hroot : δ.subst σ ∈ (children (δ.subst σ) hψ).fmlas :=
        (children (δ.subst σ) hψ).root_subset_fmlas (Set.mem_insert _ _)
      exact hfmlas (Or.inr (Set.mem_iUnion₂.mpr ⟨δ.subst σ, hψ, hroot⟩))
    · rw [← setSetProvableIn_iff]
      have hψ : δ.subst σ ∈ (r.subst σ).conclusions := ⟨δ, hδ, rfl⟩
      refine ih (δ.subst σ) hψ (hcl _ hψ) (fun χ hχ ↦ hfmlas ?_)
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨δ.subst σ, hψ, hχ⟩)

private theorem setSetDerivIn_to_rDerivTree {R : SetSetCalculus L P} {S : Set (L.Term P)} :
    ∀ {Φ Ψ : Set (L.Term P)}, SetSetDerivIn R S Φ Ψ → Φ ⊆ S →
      ∃ t : RDerivTree R Φ, t.IsClosedFor Ψ ∧ t.fmlas ⊆ S := by
  classical
  intro Φ Ψ d
  induction d with
  | @overlap Γ Δ h =>
    intro hΓS
    exact ⟨RDerivTree.leaf Γ, h, hΓS⟩
  | @step Γ Δ r σ hr hpre hS _ ih =>
    intro hΓS
    have hprem : (r.subst σ).premises ⊆ Γ := by
      rintro _ ⟨γ, hγ, rfl⟩; exact hpre γ hγ
    by_cases hemp : (r.subst σ).conclusions = ∅
    · exact ⟨RDerivTree.discontinue Γ r hr σ hprem hemp, trivial, hΓS⟩
    · have hne : (r.subst σ).conclusions.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
      have hchild : ∀ ψ ∈ (r.subst σ).conclusions,
          ∃ t : RDerivTree R (insert ψ Γ), t.IsClosedFor Δ ∧ t.fmlas ⊆ S := by
        rintro _ ⟨δ, hδ, rfl⟩
        exact ih δ hδ (Set.insert_subset (hS δ hδ) hΓS)
      choose f hfcl hffmlas using hchild
      refine ⟨RDerivTree.expand Γ r hr σ hprem hne f, fun ψ hψ ↦ hfcl ψ hψ, ?_⟩
      rw [RDerivTree.fmlas_expand]
      refine Set.union_subset hΓS ?_
      exact Set.iUnion₂_subset fun ψ hψ ↦ hffmlas ψ hψ

/-- Exact equivalence between bounded `SetSetProvableIn R S Φ Ψ` and existence of a $\Psi$-closed
`RDerivTree` rooted at a subset of `Φ` with all node formulas inside `S` (whenever `Φ ⊆ S`). -/
theorem exists_rProof_fmlas_subset_iff_setSetProvableIn {R : SetSetCalculus L P}
    {S Φ Ψ : Set (L.Term P)} (hΦ : Φ ⊆ S) :
    (∃ Φ₀ ⊆ Φ, ∃ t : RDerivTree R Φ₀, t.IsClosedFor Ψ ∧ t.fmlas ⊆ S) ↔
      SetSetProvableIn R S Φ Ψ := by
  constructor
  · rintro ⟨Φ₀, hΦ₀, t, hcl, hfmlas⟩
    exact (rDerivTree_to_setSetProvableIn t hcl hfmlas).weaken Set.Subset.rfl hΦ₀ Set.Subset.rfl
  · intro hd
    rw [setSetProvableIn_iff] at hd
    obtain ⟨d⟩ := hd
    obtain ⟨t, hcl, hfmlas⟩ := setSetDerivIn_to_rDerivTree d hΦ
    exact ⟨Φ, Set.Subset.rfl, t, hcl, hfmlas⟩

/-- Exact equivalence between `IsRProof R Φ Ψ` and `SetSetProvable R Φ Ψ`. -/
theorem exists_rProof_iff_setSetProvable {R : SetSetCalculus L P} {Φ Ψ : Set (L.Term P)} :
    IsRProof R Φ Ψ ↔ SetSetProvable R Φ Ψ := by
  rw [setSetProvable_iff, ← setSetProvableIn_iff,
    ← exists_rProof_fmlas_subset_iff_setSetProvableIn (Set.subset_univ Φ)]
  simp only [Set.subset_univ, and_true, isRProof_iff]

/-- Proposition (`MultipleConclusionCalculi.tex`, lines 357–370; Shoesmith and Smiley 1978,
Theorem 1): every finitary $\textsc{Set-Set}$ calculus `R` induces a finitary $\textsc{Set-Set}$
logic via `IsRProof R`, coinciding with the smallest $\textsc{Set-Set}$ logic containing `R`. -/
theorem rProof_induces_smallest_setSetLogic {R : SetSetCalculus L P} (hfin : R.IsFinitary) :
    IsSetSetLogic (IsRProof R) ∧
      (∀ Φ Ψ, IsRProof R Φ Ψ ↔ SetSetProvable R Φ Ψ) ∧
      (∀ r ∈ R.schemas, IsRProof R r.premises r.conclusions) ∧
      ∀ (Q : SetSetRelation L P) [IsSetSetLogic Q],
        (∀ r ∈ R.schemas, Q r.premises r.conclusions) →
        ∀ Φ Ψ, IsRProof R Φ Ψ → Q Φ Ψ := by
  have heq : IsRProof R = SetSetProvable R := by
    ext Φ Ψ; exact exists_rProof_iff_setSetProvable
  obtain ⟨hlogic, hrules, hmin⟩ := R.smallest_isSetSetLogic hfin
  rw [heq]
  exact ⟨hlogic, fun _ _ ↦ Iff.rfl, hrules, hmin⟩

end RDerivationsAndProofs

/-! ### Analyticity, Trivial Matrices, and Filter Complementation (L609–715) -/

section AnalyticityTrivialAndDuality

variable {L : Language.{u, v}} {P : Type w}

/-- $\varnothing$-subformula closure coincides with standard subformula closure
`Term.setSubtermClosure`. -/
theorem sepSubtermClosure_empty_eq (Ω : Set (L.Term P)) :
    Term.sepSubtermClosure (∅ : Set (L.Term Unit)) Ω = Term.setSubtermClosure Ω := by
  ext χ
  simp only [Term.mem_sepSubtermClosure_iff, Set.mem_empty_iff_false, false_and, exists_false,
    or_false]

/-- $\varnothing$-analyticity coincides with standard analyticity `R.IsAnalytic`
(`MultipleConclusionCalculi.tex`, lines 626–630). -/
theorem isThetaAnalytic_empty_iff (R : SetSetCalculus L P) :
    R.IsThetaAnalytic ∅ ↔ R.IsAnalytic :=
  R.isAnalytic_iff.symm

/-- $\{p\}$-analyticity (`Θ = {Term.var ()}`) coincides with standard analyticity `R.IsAnalytic`
(`MultipleConclusionCalculi.tex`, lines 626–630). -/
theorem isThetaAnalytic_singleton_var_iff (R : SetSetCalculus L P) :
    R.IsThetaAnalytic {Term.var ()} ↔ R.IsAnalytic := by
  rw [SetSetCalculus.isAnalytic_iff, SetSetCalculus.isThetaAnalytic_iff,
    SetSetCalculus.isThetaAnalytic_iff]
  have heq : ∀ Ω : Set (L.Term P),
      Term.sepSubtermClosure ({Term.var ()} : Set (L.Term Unit)) Ω =
        Term.sepSubtermClosure ∅ Ω := by
    intro Ω
    have hs : ({Term.var ()} : Set (L.Term Unit)) = insert (Term.var ()) ∅ := by ext; simp
    rw [hs, Term.sepSubtermClosure_insert_var]
  simp only [heq]

/-- Single-rule $\textsc{Set-Set}$ calculus $\langle \{(\{p\}, \varnothing)\} \rangle$ for matrices
with empty designated set (`MultipleConclusionCalculi.tex`,
lines 672–680). -/
def trivialEmptyCalculus (L : Language.{u, v}) (p : P) : SetSetCalculus L P where
  schemas := {⟨{Term.var p}, ∅⟩}

/-- Single-rule $\textsc{Set-Set}$ calculus $\langle \{(\varnothing, \{p\})\} \rangle$ for matrices
with universal designated set (`MultipleConclusionCalculi.tex`,
lines 672–680). -/
def trivialUnivCalculus (L : Language.{u, v}) (p : P) : SetSetCalculus L P where
  schemas := {⟨∅, {Term.var p}⟩}

/-- Turning `trivialEmptyCalculus L p` upside down yields `trivialUnivCalculus L p`. -/
@[simp]
theorem trivialEmptyCalculus_flip (L : Language.{u, v}) (p : P) :
    (trivialEmptyCalculus L p).flip = trivialUnivCalculus L p := by
  ext r
  simp only [trivialEmptyCalculus, trivialUnivCalculus, SetSetCalculus.flip_schemas,
    Set.image_singleton, SetSetRule.flip_def]

/-- `trivialEmptyCalculus L p` is a finite, finitary, analytic axiomatization of every logical
matrix `M` with `M.designated = ∅` (`MultipleConclusionCalculi.tex`,
lines 674–679). -/
theorem trivialEmptyCalculus_adequate {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) (hD : M.designated = ∅) (p : P) :
    (trivialEmptyCalculus L p).schemas.Finite ∧
      (trivialEmptyCalculus L p).IsFinitary ∧
      (trivialEmptyCalculus L p).AdequateForMatrix M ∧
      (trivialEmptyCalculus L p).IsAnalytic := by
  have hfinS : (trivialEmptyCalculus L p).schemas.Finite := Set.finite_singleton _
  have hfinR : (trivialEmptyCalculus L p).IsFinitary := by
    intro r hr
    rw [show (trivialEmptyCalculus L p).schemas = {⟨{Term.var p}, ∅⟩} from rfl,
      Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨Set.finite_singleton _, Set.finite_empty⟩
  have hsound : (trivialEmptyCalculus L p).SoundForMatrix M := by
    intro r hr
    rw [show (trivialEmptyCalculus L p).schemas = {⟨{Term.var p}, ∅⟩} from rfl,
      Set.mem_singleton_iff] at hr
    subst hr
    rw [LogicalMatrix.setSetRel_iff, hD]
    intro v hv
    exact False.elim (Set.notMem_empty _ (hv (Term.var p) (Set.mem_singleton _)))
  have hcomp : ∀ Γ Δ : Set (L.Term P), M.setSetRel P Γ Δ →
      SetSetProvableIn (trivialEmptyCalculus L p) (Term.sepSubtermClosure ∅ (Γ ∪ Δ)) Γ Δ := by
    intro Γ Δ hM
    rw [LogicalMatrix.setSetRel_iff, hD] at hM
    by_cases hΓ : Γ.Nonempty
    · obtain ⟨γ₀, hγ₀⟩ := hΓ
      rw [setSetProvableIn_iff]
      refine ⟨SetSetDerivIn.discont ⟨{Term.var p}, ∅⟩ (fun _ ↦ γ₀) (Set.mem_singleton _) ?_ rfl⟩
      intro γ hγ
      rw [Set.mem_singleton_iff] at hγ; subst hγ
      exact hγ₀
    · rw [Set.not_nonempty_iff_eq_empty] at hΓ; subst hΓ
      obtain ⟨δ, _, hfalse⟩ := hM (fun _ ↦ Classical.arbitrary A)
        fun _ h ↦ False.elim (Set.notMem_empty _ h)
      exact False.elim (Set.notMem_empty _ hfalse)
  refine ⟨hfinS, hfinR, ?_, ?_⟩
  · rw [SetSetCalculus.adequateForMatrix_iff_sound_and_complete]
    refine ⟨hsound, fun Γ Δ hM ↦ ?_⟩
    exact (hcomp Γ Δ hM).weaken (Set.subset_univ _) Set.Subset.rfl Set.Subset.rfl
  · rw [SetSetCalculus.isAnalytic_iff, SetSetCalculus.isThetaAnalytic_iff]
    intro Γ Δ hprov
    exact hcomp Γ Δ (SetSetCalculus.sound hsound hprov)

/-- `trivialUnivCalculus L p` is a finite, finitary, analytic axiomatization of every logical
matrix `M` with `M.designated = Set.univ` (`MultipleConclusionCalculi.tex`, lines 674–680). -/
theorem trivialUnivCalculus_adequate {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) (hD : M.designated = Set.univ) (p : P) :
    (trivialUnivCalculus L p).schemas.Finite ∧
      (trivialUnivCalculus L p).IsFinitary ∧
      (trivialUnivCalculus L p).AdequateForMatrix M ∧
      (trivialUnivCalculus L p).IsAnalytic := by
  have hcomplD : M.compl.designated = ∅ := by
    rw [LogicalMatrix.compl_designated, hD, Set.compl_univ]
  obtain ⟨hfinS, hfinR, hadq, hana⟩ := trivialEmptyCalculus_adequate M.compl hcomplD p
  rw [← trivialEmptyCalculus_flip]
  refine ⟨(SetSetCalculus.finite_flip_schemas_iff _).mpr hfinS,
    (SetSetCalculus.flip_isFinitary_iff _).mpr hfinR, ?_, ?_⟩
  · have hadq' := (SetSetCalculus.flip_adequateForMatrix_compl hfinR M.compl).mpr hadq
    rwa [M.compl_compl] at hadq'
  · rw [SetSetCalculus.isAnalytic_iff] at hana ⊢
    exact (SetSetCalculus.flip_isThetaAnalytic_iff hfinR ∅).mpr hana

/-- Filter-complementation and upside-down rule duality (`MultipleConclusionCalculi.tex`,
lines 691–715): complementing the designated truth-value set of `M` reverses semantic consequence
and corresponds syntactically to turning every rule schema of a finitary calculus `R` upside down
via `R.flip`, preserving adequacy and $\Theta$-analyticity. -/
theorem filterComplementation_upsideDown_duality {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) {R : SetSetCalculus L P} (hfin : R.IsFinitary) :
    (∀ Φ Ψ : Set (L.Term P), M.setSetRel P Φ Ψ ↔ M.compl.setSetRel P Ψ Φ) ∧
      (∀ Φ Ψ : Set (L.Term P), SetSetProvable R.flip Φ Ψ ↔ SetSetProvable R Ψ Φ) ∧
      (R.flip.AdequateForMatrix M.compl ↔ R.AdequateForMatrix M) ∧
      (∀ Θ : Set (L.Term Unit), R.flip.IsThetaAnalytic Θ ↔ R.IsThetaAnalytic Θ) :=
  ⟨fun _ _ ↦ M.compl_setSetRel_iff.symm,
   fun _ _ ↦ SetSetProvable.flip_iff hfin,
   SetSetCalculus.flip_adequateForMatrix_compl hfin M,
   SetSetCalculus.flip_isThetaAnalytic_iff hfin⟩

end AnalyticityTrivialAndDuality

end Papers.arxiv_2401_03274
