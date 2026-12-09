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

public import Papers.arxiv_2401_03274.Prerequisites.Logic.MatrixLogic.Labelled3

/-!
# Streamlining Transformations on Three-Labelled Sequent Calculi

Streamlining transformations `(P1)`–`(P3)` on 3-labelled sequent calculi over arbitrary signatures
`L : FirstOrder.Language` and variable sets `P` (Baaz, Fermüller, and Zach, 1998; Avron, Ben-Naim,
and Zamansky, 2013):

1. **Schematic rule derivability and premise merging**: `ThreeRuleSchema.Derivable`,
   `threeProvableUnbounded_mono_of_derivable`, `ThreeRuleSchema.mergePremises`,
   `ThreeRuleSchema.mergePremises_valid_iff`, and `ThreeRuleSchema.mergePremises_mutual_cutFree`.
2. **Streamlining steps `(P1)`–`(P3)` and preservation theorems**: `ThreeStreamlineP1`,
   `ThreeStreamlineP2`, `ThreeStreamlineP3`, `ThreeStreamlines`,
   `ThreeStreamlines.mutual_derivable_of_complete`, `ThreeStreamlines.axiomatizes_of_axiomatizes`,
   and `ThreeStreamlines.cut_admissible`.

## Main declarations

- `MatrixLogic.ThreeRuleSchema.Derivable`, `MatrixLogic.threeProvableUnbounded_mono_of_derivable`,
  `MatrixLogic.ThreeRuleSchema.mergePremises`,
  `MatrixLogic.ThreeRuleSchema.mergePremises_valid_iff`,
  `MatrixLogic.ThreeRuleSchema.mergePremises_mutual_cutFree`.
- `MatrixLogic.ThreeStreamlineP1`, `MatrixLogic.ThreeStreamlineP2`,
  `MatrixLogic.ThreeStreamlineP3`, `MatrixLogic.ThreeStreamlines`,
  `MatrixLogic.ThreeStreamlines.mutual_derivable_of_complete`,
  `MatrixLogic.ThreeStreamlines.axiomatizes_of_axiomatizes`,
  `MatrixLogic.ThreeStreamlines.cut_admissible`.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language

namespace MatrixLogic

/-! ### Streamlining Procedure `(P1)`–`(P3)` and Preservation Theorems -/

section Streamlining

variable {L : Language.{u, v}} {P : Type w}

/-- Derivability of a schematic 3-labelled rule `r` in `G` under cut flag `allowCut`. -/
def ThreeRuleSchema.Derivable (G : Set (ThreeRuleSchema L P)) (allowCut : Bool)
    (r : ThreeRuleSchema L P) : Prop :=
  ∀ (G' : Set (ThreeRuleSchema L P)), G ⊆ G' →
  ∀ (allowCut' : Bool), (allowCut = true → allowCut' = true) →
  ∀ (ctx : ThreeSequent L P) (σ : P → L.Term P),
    (∀ Y ∈ r.premises, ThreeProvableUnbounded G' allowCut' (ctx ⊔ Y.mapSubst σ)) →
    ThreeProvableUnbounded G' allowCut' (ctx ⊔ r.conclusion.mapSubst σ)

theorem ThreeRuleSchema.derivable_iff (G : Set (ThreeRuleSchema L P)) (allowCut : Bool)
    (r : ThreeRuleSchema L P) :
    r.Derivable G allowCut ↔
      ∀ (G' : Set (ThreeRuleSchema L P)), G ⊆ G' →
      ∀ (allowCut' : Bool), (allowCut = true → allowCut' = true) →
      ∀ (ctx : ThreeSequent L P) (σ : P → L.Term P),
        (∀ Y ∈ r.premises, ThreeProvableUnbounded G' allowCut' (ctx ⊔ Y.mapSubst σ)) →
        ThreeProvableUnbounded G' allowCut' (ctx ⊔ r.conclusion.mapSubst σ) := Iff.rfl

theorem ThreeRuleSchema.Derivable.applyRule {G : Set (ThreeRuleSchema L P)} {allowCut : Bool}
    {r : ThreeRuleSchema L P} (hr : r.Derivable G allowCut)
    (ctx : ThreeSequent L P) (σ : P → L.Term P)
    (hprem : ∀ Y ∈ r.premises, ThreeProvableUnbounded G allowCut (ctx ⊔ Y.mapSubst σ)) :
    ThreeProvableUnbounded G allowCut (ctx ⊔ r.conclusion.mapSubst σ) :=
  hr G Set.Subset.rfl allowCut id ctx σ hprem

/-- Every rule belonging to `G` is derivable in `G`. -/
theorem ThreeRuleSchema.derivable_of_mem {G : Set (ThreeRuleSchema L P)} {allowCut : Bool}
    {r : ThreeRuleSchema L P} (hr : r ∈ G) : r.Derivable G allowCut :=
  fun _ hGG' _ _ _ σ hprem ↦ ⟨ThreeDeriv.rule r σ (hGG' hr) (Set.subset_univ _)
    (fun _ _ ↦ Set.subset_univ _) fun Y hY ↦ Classical.choice (hprem Y hY)⟩

theorem ThreeRuleSchema.Derivable.monoRules {G₁ G₂ : Set (ThreeRuleSchema L P)} {allowCut : Bool}
    {r : ThreeRuleSchema L P} (hG : G₁ ⊆ G₂) (hr : r.Derivable G₁ allowCut) :
    r.Derivable G₂ allowCut := fun G' hG₂G' ↦ hr G' (hG.trans hG₂G')

theorem ThreeRuleSchema.Derivable.monoCut {G : Set (ThreeRuleSchema L P)}
    {allowCut₁ allowCut₂ : Bool} {r : ThreeRuleSchema L P}
    (hc : allowCut₁ = true → allowCut₂ = true) (hr : r.Derivable G allowCut₁) :
    r.Derivable G allowCut₂ := fun G' hGG' allowCut' hc' ↦ hr G' hGG' allowCut' (hc' ∘ hc)

theorem ThreeRuleSchema.Derivable.ofCutFree {G : Set (ThreeRuleSchema L P)} {allowCut : Bool}
    {r : ThreeRuleSchema L P} (hr : r.Derivable G false) : r.Derivable G allowCut :=
  hr.monoCut fun hc ↦ Bool.noConfusion hc

/-- If every rule of `G₁` is derivable in `G₂`, every sequent provable in `G₁` is provable in `G₂`.
-/
theorem threeProvableUnbounded_mono_of_derivable {G₁ G₂ : Set (ThreeRuleSchema L P)}
    {allowCut : Bool} (hder : ∀ r ∈ G₁, r.Derivable G₂ allowCut)
    {X : ThreeSequent L P} (h : ThreeProvableUnbounded G₁ allowCut X) :
    ThreeProvableUnbounded G₂ allowCut X := by
  rcases h with ⟨d⟩
  induction d with
  | id hφ => exact ⟨ThreeDeriv.id hφ⟩
  | weaken ν hφ _ ih => rcases ih with ⟨d'⟩; exact ⟨ThreeDeriv.weaken ν hφ d'⟩
  | cut ν₁ ν₂ hne hc hφ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩; exact ⟨ThreeDeriv.cut ν₁ ν₂ hne hc hφ d₁' d₂'⟩
  | rule r σ hr _ _ _ ih => exact (hder r hr).applyRule _ σ ih

/-- Transitivity of schematic rule derivability across calculi. -/
theorem ThreeRuleSchema.Derivable.trans {G₁ G₂ : Set (ThreeRuleSchema L P)} {allowCut : Bool}
    {r : ThreeRuleSchema L P} (hr : r.Derivable G₁ allowCut)
    (hG : ∀ s ∈ G₁, s.Derivable G₂ allowCut) : r.Derivable G₂ allowCut := by
  intro G' hG₂G' allowCut' hcut ctx σ hprem
  refine threeProvableUnbounded_mono_of_derivable (fun s hs ↦ ?_)
    (hr (G₁ ∪ G') Set.subset_union_left allowCut' hcut ctx σ
      fun Y hY ↦ (hprem Y hY).monoRules Set.subset_union_right)
  exact hs.elim (fun hs₁ ↦ ((hG s hs₁).monoRules hG₂G').monoCut hcut)
    ThreeRuleSchema.derivable_of_mem

/-- Pairwise premise-union rule merging two rules `r₁, r₂` sharing `r₁.conclusion`. -/
noncomputable def ThreeRuleSchema.mergePremises (r₁ r₂ : ThreeRuleSchema L P) :
    ThreeRuleSchema L P where
  premises := by classical exact (r₁.premises ×ˢ r₂.premises).image fun p ↦ p.1 ⊔ p.2
  conclusion := r₁.conclusion

@[simp, grind =] theorem ThreeRuleSchema.conclusion_mergePremises (r₁ r₂ : ThreeRuleSchema L P) :
    (r₁.mergePremises r₂).conclusion = r₁.conclusion := rfl

@[simp, grind =] theorem ThreeRuleSchema.mem_premises_mergePremises_iff
    {r₁ r₂ : ThreeRuleSchema L P} {W : ThreeSequent L P} :
    W ∈ (r₁.mergePremises r₂).premises ↔
      ∃ Y ∈ r₁.premises, ∃ Z ∈ r₂.premises, Y ⊔ Z = W := by
  classical
  change W ∈ (r₁.premises ×ˢ r₂.premises).image (fun p ↦ p.1 ⊔ p.2) ↔ _
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]; tauto

/-- When `r₁.conclusion = r₂.conclusion`, `r₁.mergePremises r₂` is valid iff `r₁` and `r₂` are. -/
theorem ThreeRuleSchema.mergePremises_valid_iff [L.Structure (Fin 3)]
    {r₁ r₂ : ThreeRuleSchema L P} (hconc : r₁.conclusion = r₂.conclusion) :
    (r₁.mergePremises r₂).Valid ↔ r₁.Valid ∧ r₂.Valid := by
  simp only [valid_iff, conclusion_mergePremises, mem_premises_mergePremises_iff]; constructor
  · intro hm; refine ⟨fun v h₁ ↦ hm v ?_, fun v h₂ ↦ hconc ▸ hm v ?_⟩
    · rintro _ ⟨Y, hY, Z, _, rfl⟩
      exact (ThreeSequent.satisfies_sup_iff Y Z v).mpr (Or.inl (h₁ Y hY))
    · rintro _ ⟨Y, _, Z, hZ, rfl⟩
      exact (ThreeSequent.satisfies_sup_iff Y Z v).mpr (Or.inr (h₂ Z hZ))
  · rintro ⟨hv₁, hv₂⟩ v hYZ
    by_cases h₁ : ∀ Y ∈ r₁.premises, Y.Satisfies v
    · exact hv₁ v h₁
    · push Not at h₁; rcases h₁ with ⟨Y₀, hY₀, hnY₀⟩
      exact hconc ▸ hv₂ v fun Z hZ ↦ ((ThreeSequent.satisfies_sup_iff Y₀ Z v).mp
        (hYZ (Y₀ ⊔ Z) ⟨Y₀, hY₀, Z, hZ, rfl⟩)).resolve_left hnY₀

/-- Mutual cut-free derivability between `{r₁, r₂}` and `{r₁.mergePremises r₂}`. -/
theorem ThreeRuleSchema.mergePremises_mutual_cutFree {r₁ r₂ : ThreeRuleSchema L P}
    (hconc : r₁.conclusion = r₂.conclusion) :
    r₁.Derivable {r₁.mergePremises r₂} false ∧ r₂.Derivable {r₁.mergePremises r₂} false ∧
      (r₁.mergePremises r₂).Derivable {r₁, r₂} false := by
  refine ⟨?_, ?_, ?_⟩
  · intro G' hGG' allowCut' _ ctx σ hprem
    apply (ThreeRuleSchema.derivable_of_mem (hGG' (Set.mem_singleton _))).applyRule ctx σ
    intro W hW; rcases ThreeRuleSchema.mem_premises_mergePremises_iff.mp hW with ⟨Y, hY, Z, _, rfl⟩
    rw [ThreeSequent.mapSubst_sup, ← sup_assoc]; exact (hprem Y hY).weakenSequent le_sup_left
  · intro G' hGG' allowCut' _ ctx σ hprem
    rw [← hconc, ← ThreeRuleSchema.conclusion_mergePremises r₁ r₂]
    apply (ThreeRuleSchema.derivable_of_mem (hGG' (Set.mem_singleton _))).applyRule ctx σ
    intro W hW; rcases ThreeRuleSchema.mem_premises_mergePremises_iff.mp hW with ⟨Y, _, Z, hZ, rfl⟩
    rw [ThreeSequent.mapSubst_sup]
    exact (hprem Z hZ).weakenSequent (sup_le le_sup_left (le_sup_right.trans le_sup_right))
  · intro G' hGG' allowCut' _ ctx σ hprem
    have hr₁ : r₁ ∈ G' := hGG' (Set.mem_insert r₁ {r₂})
    have hr₂ : r₂ ∈ G' := hGG' (Set.mem_insert_of_mem r₁ (Set.mem_singleton r₂))
    have hstep₁ : ∀ Y ∈ r₁.premises,
        ThreeProvableUnbounded G' allowCut' ((ctx ⊔ r₁.conclusion.mapSubst σ) ⊔ Y.mapSubst σ) := by
      intro Y hY
      have hd := (ThreeRuleSchema.derivable_of_mem hr₂).applyRule (ctx ⊔ Y.mapSubst σ) σ
        fun Z hZ ↦ by
          have heq : (ctx ⊔ Y.mapSubst σ) ⊔ Z.mapSubst σ = ctx ⊔ (Y ⊔ Z).mapSubst σ := by
            rw [ThreeSequent.mapSubst_sup, sup_assoc]
          exact heq ▸ hprem (Y ⊔ Z) (ThreeRuleSchema.mem_premises_mergePremises_iff.mpr
            ⟨Y, hY, Z, hZ, rfl⟩)
      have hcomm : (ctx ⊔ Y.mapSubst σ) ⊔ r₂.conclusion.mapSubst σ =
          (ctx ⊔ r₁.conclusion.mapSubst σ) ⊔ Y.mapSubst σ := by
        rw [← hconc, sup_assoc, sup_comm (Y.mapSubst σ), ← sup_assoc]
      exact hcomm ▸ hd
    have hd₂ := (ThreeRuleSchema.derivable_of_mem hr₁).applyRule
      (ctx ⊔ r₁.conclusion.mapSubst σ) σ hstep₁
    have hidem : (ctx ⊔ r₁.conclusion.mapSubst σ) ⊔ r₁.conclusion.mapSubst σ =
        ctx ⊔ (r₁.mergePremises r₂).conclusion.mapSubst σ := by
      rw [ThreeRuleSchema.conclusion_mergePremises, sup_assoc, sup_idem]
    exact hidem ▸ hd₂

/-- Streamlining step **(P1)**: deleting a rule `r ∈ G` cut-free derivable from `G \ {r}`. -/
def ThreeStreamlineP1 (G G' : Set (ThreeRuleSchema L P)) : Prop :=
  ∃ r ∈ G, G' = G \ {r} ∧ r.Derivable (G \ {r}) false

/-- Streamlining step **(P2)**: replacing `r ∈ G` by a sound `r'` with `r'.premises ⊂ r.premises`.
-/
def ThreeStreamlineP2 [L.Structure (Fin 3)] (G G' : Set (ThreeRuleSchema L P)) : Prop :=
  ∃ (r r' : ThreeRuleSchema L P),
    r ∈ G ∧ r'.conclusion = r.conclusion ∧ r'.premises ⊂ r.premises ∧ r'.Valid ∧
      G' = Insert.insert r' (G \ {r})

/-- Streamlining step **(P3)**: merging `r₁, r₂` into `r₁.mergePremises r₂`, or vice-versa. -/
def ThreeStreamlineP3 (G G' : Set (ThreeRuleSchema L P)) : Prop :=
  (∃ (r₁ r₂ : ThreeRuleSchema L P),
    r₁ ∈ G ∧ r₂ ∈ G ∧ r₁.conclusion = r₂.conclusion ∧
      G' = Insert.insert (r₁.mergePremises r₂) (G \ {r₁, r₂})) ∨
  (∃ (r₁ r₂ : ThreeRuleSchema L P),
    r₁.mergePremises r₂ ∈ G ∧ r₁.conclusion = r₂.conclusion ∧
      G' = Insert.insert r₁ (Insert.insert r₂ (G \ {r₁.mergePremises r₂})))

/-- Reflexive-transitive closure of the streamlining steps `(P1)`, `(P2)`, and `(P3)`. -/
inductive ThreeStreamlines [L.Structure (Fin 3)] :
    Set (ThreeRuleSchema L P) → Set (ThreeRuleSchema L P) → Prop where
  /-- Zero streamlining steps. -/
  | refl (G : Set (ThreeRuleSchema L P)) : ThreeStreamlines G G
  /-- One `(P1)` deletion step followed by streamlining. -/
  | stepP1 {G₁ G₂ G₃ : Set (ThreeRuleSchema L P)} :
      ThreeStreamlineP1 G₁ G₂ → ThreeStreamlines G₂ G₃ → ThreeStreamlines G₁ G₃
  /-- One `(P2)` premise-shrinking step followed by streamlining. -/
  | stepP2 {G₁ G₂ G₃ : Set (ThreeRuleSchema L P)} :
      ThreeStreamlineP2 G₁ G₂ → ThreeStreamlines G₂ G₃ → ThreeStreamlines G₁ G₃
  /-- One `(P3)` merge-or-split step followed by streamlining. -/
  | stepP3 {G₁ G₂ G₃ : Set (ThreeRuleSchema L P)} :
      ThreeStreamlineP3 G₁ G₂ → ThreeStreamlines G₂ G₃ → ThreeStreamlines G₁ G₃

private def avoidSeq (ν : Fin 3) (φ : L.Term P) : ThreeSequent L P where
  comp μ := if μ ≠ ν then {φ} else ∅

private theorem satisfies_avoidSeq_iff [L.Structure (Fin 3)] (ν : Fin 3) (φ : L.Term P)
    (v : P → Fin 3) : (avoidSeq ν φ).Satisfies v ↔ φ.realize v ≠ ν := by
  rw [ThreeSequent.satisfies_iff]; constructor
  · rintro ⟨μ, ψ, hmem, hval⟩
    by_cases hμ : μ = ν
    · simp [avoidSeq, hμ] at hmem
    · simp only [avoidSeq, ne_eq, hμ, not_false_eq_true, ↓reduceIte, Finset.mem_singleton] at hmem
      exact hmem ▸ hval ▸ hμ
  · exact fun hne ↦ ⟨φ.realize v, φ, by simp [avoidSeq, hne], rfl⟩

private theorem avoidSeq_sup_eq (X : ThreeSequent L P) (φ : L.Term P) :
    (X ⊔ avoidSeq 0 φ = X.insert 1 φ ⊔ X.insert 2 φ) ∧
    (X ⊔ avoidSeq 1 φ = X.insert 0 φ ⊔ X.insert 2 φ) ∧
    (X ⊔ avoidSeq 2 φ = X.insert 0 φ ⊔ X.insert 1 φ) := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext μ ψ; fin_cases μ <;> simp [avoidSeq] <;> tauto)

/-- In any calculus `G` complete for valid 3-sequents (with Cut), every semantically valid rule
schema `r` is derivable in `G` with Cut (via iterated `threeCutThree`). -/
theorem ThreeRuleSchema.Valid.derivable_of_complete [L.Structure (Fin 3)]
    {G : Set (ThreeRuleSchema L P)}
    (hcomp : ∀ X : ThreeSequent L P, X.Valid → ThreeProvableUnbounded G true X)
    {r : ThreeRuleSchema L P} (hr : r.Valid) : r.Derivable G true := by
  classical
  intro G' hGG' allowCut' hcut ctx σ hprem
  have hctrue : allowCut' = true := hcut rfl; subst hctrue
  let F : Finset (L.Term P) := r.premises.biUnion fun Y ↦ (Y.mapSubst σ).allFormulas
  let guardOf : Finset (L.Term P) → (L.Term P → Fin 3) → ThreeSequent L P :=
    fun A α ↦ A.sup fun φ ↦ avoidSeq (α φ) φ
  have hguard_elim : ∀ (A : Finset (L.Term P)) (Z : ThreeSequent L P),
      (∀ α : L.Term P → Fin 3, ThreeProvableUnbounded G' true (Z ⊔ guardOf A α)) →
      ThreeProvableUnbounded G' true Z := by
    intro A; induction A using Finset.induction_on with
    | empty =>
      intro Z hZ; have heq : guardOf ∅ (fun _ ↦ 0) = ⊥ := rfl
      simpa only [heq, sup_bot_eq] using hZ fun _ ↦ 0
    | @insert φ A' hφA' ih =>
      intro Z hZ
      have hν : ∀ ν : Fin 3, ThreeProvableUnbounded G' true (Z ⊔ avoidSeq ν φ) := fun ν ↦
        ih (Z ⊔ avoidSeq ν φ) fun α ↦ by
          let α' : L.Term P → Fin 3 := Function.update α φ ν
          have hsup_eq : guardOf (Insert.insert φ A') α' = avoidSeq ν φ ⊔ guardOf A' α := by
            simp only [guardOf, Finset.sup_insert, α', Function.update_self]; congr 1
            refine Finset.sup_congr rfl fun ψ hψ ↦ ?_
            have hne : ψ ≠ φ := fun heq ↦ hφA' (heq ▸ hψ)
            simp only [Function.update_of_ne hne]
          have hd := hZ α'; rwa [hsup_eq, ← sup_assoc] at hd
      have hav := avoidSeq_sup_eq Z φ
      exact threeCutThree (Set.mem_univ φ) (hav.2.2 ▸ hν 2) (hav.2.1 ▸ hν 1) (hav.1 ▸ hν 0)
  refine hguard_elim F (ctx ⊔ r.conclusion.mapSubst σ) fun α ↦ ?_
  by_cases hall : ∀ Y ∈ r.premises, ∃ (ν : Fin 3) (φ : L.Term P),
      φ ∈ (Y.mapSubst σ).comp ν ∧ α φ = ν
  · have hval : (r.conclusion.mapSubst σ ⊔ guardOf F α).Valid := by
      intro v; rw [ThreeSequent.satisfies_sup_iff]
      by_cases hag : ∀ φ ∈ F, φ.realize v = α φ
      · left; rw [ThreeSequent.satisfies_mapSubst_iff]
        refine hr (fun p ↦ (σ p).realize v) fun Y hY ↦ ?_
        rw [← ThreeSequent.satisfies_mapSubst_iff]
        obtain ⟨ν, φ, hφY, hαφ⟩ := hall Y hY
        have hφF : φ ∈ F := Finset.mem_biUnion.mpr
          ⟨Y, hY, ThreeSequent.mem_allFormulas_iff.mpr ⟨ν, hφY⟩⟩
        exact ⟨ν, φ, hφY, (hag φ hφF).trans hαφ⟩
      · right; push Not at hag; obtain ⟨φ, hφF, hne⟩ := hag
        exact ((satisfies_avoidSeq_iff (α φ) φ v).mpr hne).mono
          (Finset.le_sup (f := fun ψ ↦ avoidSeq (α ψ) ψ) hφF)
    exact ThreeProvableUnbounded.weakenSequent
      (sup_le (le_sup_right.trans le_sup_left) le_sup_right) ((hcomp _ hval).monoRules hGG')
  · push Not at hall; obtain ⟨Y, hY, hnY⟩ := hall
    refine ThreeProvableUnbounded.weakenSequent
      (sup_le (le_sup_left.trans le_sup_left) (le_trans ?_ le_sup_right)) (hprem Y hY)
    intro ν φ hφY
    have hφF : φ ∈ F := Finset.mem_biUnion.mpr
      ⟨Y, hY, ThreeSequent.mem_allFormulas_iff.mpr ⟨ν, hφY⟩⟩
    have hne : ν ≠ α φ := fun heq ↦ hnY ν φ hφY heq.symm
    have hmem_av : φ ∈ (avoidSeq (α φ) φ).comp ν := by simp [avoidSeq, hne]
    exact (Finset.le_sup (f := fun ψ ↦ avoidSeq (α ψ) ψ) hφF) ν hmem_av

/-- Every rule of `G` is cut-free derivable in any calculus `G'` obtained via `ThreeStreamlines`. -/
theorem ThreeStreamlines.derivable_cutFree [L.Structure (Fin 3)]
    {G G' : Set (ThreeRuleSchema L P)} (hs : ThreeStreamlines G G') :
    ∀ r ∈ G, r.Derivable G' false := by
  induction hs with
  | refl G => exact fun _ hr ↦ ThreeRuleSchema.derivable_of_mem hr
  | stepP1 hp₁ _ ih =>
    rcases hp₁ with ⟨r₀, _, rfl, hder₀⟩
    intro s hs₁; by_cases heq : s = r₀
    · subst heq; exact hder₀.trans ih
    · exact ih s ⟨hs₁, heq⟩
  | stepP2 hp₂ _ ih =>
    rcases hp₂ with ⟨r₀, r₀', _, hconc, hssub, _, rfl⟩
    refine fun s hs₁ ↦ ThreeRuleSchema.Derivable.trans ?_ ih
    by_cases heq : s = r₀
    · subst heq; intro G'' hGG'' allowCut' _ ctx σ hprem; rw [← hconc]
      exact (ThreeRuleSchema.derivable_of_mem (hGG'' (Set.mem_insert _ _))).applyRule ctx σ
        fun Y hY ↦ hprem Y ((Finset.ssubset_iff_subset_ne.mp hssub).1 hY)
    · exact ThreeRuleSchema.derivable_of_mem (Set.mem_insert_of_mem _ ⟨hs₁, heq⟩)
  | stepP3 hp₃ _ ih =>
    refine fun s hs₁ ↦ ThreeRuleSchema.Derivable.trans ?_ ih
    rcases hp₃ with ⟨r₁, r₂, _, _, hconc, rfl⟩ | ⟨r₁, r₂, _, hconc, rfl⟩
    · have hm := ThreeRuleSchema.mergePremises_mutual_cutFree hconc
      by_cases h1 : s = r₁
      · subst h1; exact hm.1.monoRules (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      · by_cases h2 : s = r₂
        · subst h2; exact hm.2.1.monoRules (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
        · exact ThreeRuleSchema.derivable_of_mem (Set.mem_insert_of_mem _ ⟨hs₁, by simp [h1, h2]⟩)
    · have hm := ThreeRuleSchema.mergePremises_mutual_cutFree hconc
      by_cases h12 : s = r₁.mergePremises r₂
      · subst h12; refine hm.2.2.monoRules fun t ht ↦ ?_
        exact ht.elim (fun h ↦ h ▸ Set.mem_insert _ _)
          (fun h ↦ Set.mem_singleton_iff.mp h ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact ThreeRuleSchema.derivable_of_mem
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hs₁, h12⟩))

/-- Unconditional forward transfer of provability along `ThreeStreamlines`. -/
theorem ThreeStreamlines.provable_imp [L.Structure (Fin 3)]
    {G G' : Set (ThreeRuleSchema L P)} (hs : ThreeStreamlines G G') (allowCut : Bool)
    {X : ThreeSequent L P} (h : ThreeProvableUnbounded G allowCut X) :
    ThreeProvableUnbounded G' allowCut X :=
  threeProvableUnbounded_mono_of_derivable (fun r hr ↦ (hs.derivable_cutFree r hr).ofCutFree) h

/-- Streamlining preserves semantic validity of rules. -/
theorem ThreeStreamlines.valid [L.Structure (Fin 3)]
    {G G' : Set (ThreeRuleSchema L P)} (hs : ThreeStreamlines G G')
    (hval : ∀ r ∈ G, r.Valid) : ∀ r ∈ G', r.Valid := by
  induction hs with
  | refl _ => exact hval
  | stepP1 hp₁ _ ih => rcases hp₁ with ⟨_, _, rfl, _⟩; exact ih fun s hs₁ ↦ hval s hs₁.1
  | stepP2 hp₂ _ ih =>
    rcases hp₂ with ⟨_, _, _, _, _, hr₀', rfl⟩
    exact ih fun s hs₂ ↦ (Set.mem_insert_iff.mp hs₂).elim (fun h ↦ h ▸ hr₀') (fun h ↦ hval s h.1)
  | stepP3 hp₃ _ ih =>
    rcases hp₃ with ⟨r₁, r₂, hr₁, hr₂, hconc, rfl⟩ | ⟨r₁, r₂, hr₁₂, hconc, rfl⟩
    · exact ih fun s hs₂ ↦ (Set.mem_insert_iff.mp hs₂).elim
        (fun h ↦ h ▸ (ThreeRuleSchema.mergePremises_valid_iff hconc).mpr ⟨hval r₁ hr₁, hval r₂ hr₂⟩)
        (fun h ↦ hval s h.1)
    · have hboth := (ThreeRuleSchema.mergePremises_valid_iff hconc).mp (hval _ hr₁₂)
      exact ih fun s hs₂ ↦ (Set.mem_insert_iff.mp hs₂).elim (fun h ↦ h ▸ hboth.1)
        fun hs₂' ↦ (Set.mem_insert_iff.mp hs₂').elim (fun h ↦ h ▸ hboth.2) (fun h ↦ hval s h.1)

/-- Mutual rule derivability and sequent equivalence between `G` and `G'` when `G` is sound and
complete for `Fin 3`. -/
theorem ThreeStreamlines.mutual_derivable_of_complete [L.Structure (Fin 3)]
    {G G' : Set (ThreeRuleSchema L P)} (hs : ThreeStreamlines G G')
    (hval : ∀ r ∈ G, r.Valid)
    (hcomp : ∀ X : ThreeSequent L P, X.Valid → ThreeProvableUnbounded G true X) :
    (∀ r ∈ G, r.Derivable G' false) ∧ (∀ r' ∈ G', r'.Derivable G true) ∧
      (∀ X : ThreeSequent L P,
        ThreeProvableUnbounded G' true X ↔ ThreeProvableUnbounded G true X) := by
  have hback : ∀ r' ∈ G', r'.Derivable G true :=
    fun r' hr' ↦ ((hs.valid hval) r' hr').derivable_of_complete hcomp
  exact ⟨hs.derivable_cutFree, hback,
    fun _ ↦ ⟨threeProvableUnbounded_mono_of_derivable hback, hs.provable_imp true⟩⟩

/-- Streamlining preserves soundness and completeness (adequacy) for any 3-valued matrix `M`. -/
theorem ThreeStreamlines.axiomatizes_of_axiomatizes [L.Structure (Fin 3)]
    {G G' : Set (ThreeRuleSchema L P)} (hs : ThreeStreamlines G G')
    (hval : ∀ r ∈ G, r.Valid) (M : LogicalMatrix L (Fin 3))
    (hax : threeLabelledConseq G M.designated = M.setSetRel P) :
    threeLabelledConseq G' M.designated = M.setSetRel P := by
  ext Γ Δ; refine ⟨threeLabelledConseq_sound (hs.valid hval) M, fun hM ↦ ?_⟩
  rw [← hax] at hM; rcases hM with ⟨Γ₀, Δ₀, hΓ₀, hΔ₀, hd⟩
  exact ⟨Γ₀, Δ₀, hΓ₀, hΔ₀, hs.provable_imp true hd⟩

/-- Streamlining preserves cut elimination: if `G` is sound, complete for valid 3-sequents, and
admits cut elimination, then `G'` also admits cut elimination. -/
theorem ThreeStreamlines.cut_admissible [L.Structure (Fin 3)]
    {G G' : Set (ThreeRuleSchema L P)} (hs : ThreeStreamlines G G')
    (hval : ∀ r ∈ G, r.Valid)
    (hcomp : ∀ X : ThreeSequent L P, X.Valid → ThreeProvableUnbounded G true X)
    (hcf : ∀ X : ThreeSequent L P,
      ThreeProvableUnbounded G true X → ThreeProvableUnbounded G false X) :
    ∀ X : ThreeSequent L P,
      ThreeProvableUnbounded G' true X ↔ ThreeProvableUnbounded G' false X :=
  fun X ↦ ⟨fun hd' ↦ hs.provable_imp false (hcf X (hcomp X (hd'.sound (hs.valid hval)))),
    ThreeProvable.ofCutFree⟩

end Streamlining

end MatrixLogic
