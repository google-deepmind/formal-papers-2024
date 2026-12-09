module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Schlögl, Roman Kuznets, Giorgio
   Cignarale, "Consistent Update Synthesis via Privatized Beliefs", arXiv:2406.10010 (v1),
   https://arxiv.org/abs/2406.10010v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10010.Prerequisites.Logic.NeighborhoodModal.ActionModel
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Union

/-!
# Definitions for Consistent Update Synthesis via Privatized Beliefs (`arXiv:2406.10010v1`)

Core definitions and structural API for Schlögl–Kuznets–Cignarale, *Consistent Update Synthesis
via Privatized Beliefs* (`arXiv:2406.10010v1`): target agents, K45 frames, pointed updates
$\mathcal{M} \odot \mathcal{U}$, DBI goal formulas and DBI normal form, consistent DBI update
synthesis $(\mathcal{U}_\varphi, 0)$, $\top$-shape and independence, idempotence, modal
syntactic trees, root paths, non-self-repeating root walks, path-accessible clusters,
walk accessibility, and (weak) privatization.

## Main declarations

- `Papers.arxiv_2406_10010.targetAgents`: set of target agents $\mathsf{ta}(\varphi)$
  (`def:target`).
- `Papers.arxiv_2406_10010.IsK45Frame`: transitive and euclidean frame predicate
  (`\mathcal{K}45`).
- `Papers.arxiv_2406_10010.PointedUpdateWorld`, `pointedUpdateFrame`, `pointedUpdateRel`,
  `pointedUpdateVal`, `pointedUpdatePoint`: pointed update $(\mathcal{M} \odot \mathcal{U},
  (w, \alpha))$ (`def:pointed_update`).
- `Papers.arxiv_2406_10010.IsPropositional`, `IsDBIGoalFormula`, `IsDBINormal`: syntactic
  predicates for propositional formulas, DBI goal formulas, and DBI normal form
  (`def:goal_formula`).
- `Papers.arxiv_2406_10010.DBIView`, `SynthPos`, `SynthEvent`, `synthActionRel`,
  `synthActionPre`, `synthActionFrame`: synthesized pointed action model
  $(\mathcal{U}_\varphi, 0)$ (`def:synth_am1`).
- `Papers.arxiv_2406_10010.ModalSeqPred`, `RelWalk`, `RelWalkAll`, `HasTopShape`,
  `IsIndependent`: $\top$-shape w.r.t. an event and independence from $\varphi$ (`def:independent`).
- `Papers.arxiv_2406_10010.IsIdempotentAction`: idempotence of a pointed action model
  (`def:am_idempotent`).
- `Papers.arxiv_2406_10010.ModalTreeNode`, `ModalTreeEdge`, `rootPaths`,
  `rootWalks`, `rootWalksNsr`, `agSeq`, `cluster`, `IsPrivatized`, `IsWeaklyPrivatized`,
  `walkAcc`: modal syntactic trees, root paths/walks, clusters, privatization, and walk
  accessibility (`def:Synthtree`–`def:wacc`).

## Source correspondence

- `main.tex`: `targetAgents`.
- `main.tex`:
  `MultiModal.KripkeFrame`, `MultiModal.Formula.KripkeSatisfies`, `MultiModal.KripkeIso`,
  `MultiModal.ActionBisimilarBetween`, `MultiModal.ActionGroupBisimilarBetween`.
- `main.tex`:
  `MultiModal.ProdUpdateWorld`, `PointedUpdateWorld`, `pointedUpdateFrame`, `pointedUpdateRel`,
  `pointedUpdateVal`, `pointedUpdatePoint`.
- `main.tex`: `IsPropositional`,
  `IsDBIGoalFormula`, `IsDBINormal`.
- `main.tex`: `DBIView`, `SynthPos`,
  `SynthEvent`, `synthActionRel`, `synthActionPre`, `synthActionFrame`.
- `main.tex`: `IsIdempotentAction`.
- `main.tex` (`\label{def:Synthtree}`–`\label{def:wacc}`):
  `ModalTreeNode`, `ModalTreeEdge`, `rootPaths`, `rootWalks`, `rootWalksNsr`, `agSeq`,
  `cluster`, `IsPrivatized`, `IsWeaklyPrivatized`, `walkAcc`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2406_10010

open MultiModal

section TargetAgentsAndK45

universe u v w e

variable {I : Type u} {P : Type v} {W : Type w} {E : Type e}

/-- Target agents $\mathsf{ta}(\varphi)$ of a multimodal formula (`def:target`). -/
def targetAgents : Formula I P → Set I
  | .bot => ∅
  | .var _ => ∅
  | .neg φ => targetAgents φ
  | .and φ ψ => targetAgents φ ∪ targetAgents ψ
  | .box i _ => {i}

/-- Structural expansion of `targetAgents`. -/
lemma targetAgents_def (φ : Formula I P) :
    targetAgents φ = match φ with
      | .bot => ∅
      | .var _ => ∅
      | .neg ψ => targetAgents ψ
      | .and ψ χ => targetAgents ψ ∪ targetAgents χ
      | .box i _ => {i} := by
  cases φ <;> rfl

@[simp, grind =] theorem targetAgents_bot :
    targetAgents (.bot : Formula I P) = ∅ := rfl
@[simp, grind =] theorem targetAgents_var (p : P) :
    targetAgents (.var p : Formula I P) = ∅ := rfl
@[simp, grind =] theorem targetAgents_neg (φ : Formula I P) :
    targetAgents φ.neg = targetAgents φ := rfl
@[simp, grind =] theorem targetAgents_and (φ ψ : Formula I P) :
    targetAgents (φ.and ψ) = targetAgents φ ∪ targetAgents ψ := rfl
@[simp, grind =] theorem targetAgents_box (i : I) (φ : Formula I P) :
    targetAgents (Formula.box i φ) = {i} := rfl
@[simp, grind =] theorem targetAgents_top :
    targetAgents (.top : Formula I P) = ∅ := rfl
@[simp, grind =] theorem targetAgents_or (φ ψ : Formula I P) :
    targetAgents (φ.or ψ) = targetAgents φ ∪ targetAgents ψ := rfl
@[simp, grind =] theorem targetAgents_imp (φ ψ : Formula I P) :
    targetAgents (φ.imp ψ) = targetAgents φ ∪ targetAgents ψ := rfl

/-- A Kripke frame $(W, R)$ belongs to $\mathcal{K}45$ when every $R_i$ is transitive and
euclidean. -/
def IsK45Frame (R : I → SetRel W W) : Prop :=
  ∀ i : I,
    (∀ u v z : W, (u, v) ∈ R i → (v, z) ∈ R i → (u, z) ∈ R i) ∧
    (∀ u v z : W, (u, v) ∈ R i → (u, z) ∈ R i → (v, z) ∈ R i)

/-- Definitional expansion of `IsK45Frame`. -/
lemma isK45Frame_def (R : I → SetRel W W) :
    IsK45Frame R =
      (∀ i : I,
        (∀ u v z : W, (u, v) ∈ R i → (v, z) ∈ R i → (u, z) ∈ R i) ∧
        (∀ u v z : W, (u, v) ∈ R i → (u, z) ∈ R i → (v, z) ∈ R i)) := rfl

@[simp, grind =] theorem isK45Frame_iff {R : I → SetRel W W} :
    IsK45Frame R ↔
      ∀ i : I,
        (∀ u v z : W, (u, v) ∈ R i → (v, z) ∈ R i → (u, z) ∈ R i) ∧
        (∀ u v z : W, (u, v) ∈ R i → (u, z) ∈ R i → (v, z) ∈ R i) := Iff.rfl

end TargetAgentsAndK45

section PointedUpdate

universe u v w e

variable {I : Type u} {P : Type v} {W : Type w} {E : Type e}

/-- One-step reachability in the product-update domain `ProdUpdateWorld R V pre`. -/
inductive PointedUpdateReachable (R : I → SetRel W W) (V : P → Set W)
    (Q : I → SetRel E E) (pre : E → Formula I P) (w : W) (α : E)
    (hw : (pre α).KripkeSatisfies R V w) : ProdUpdateWorld R V pre → Prop
  | root : PointedUpdateReachable R V Q pre w α hw ⟨(w, α), hw⟩
  | step {x y : ProdUpdateWorld R V pre} (i : I) :
      PointedUpdateReachable R V Q pre w α hw x →
      (x.1.1, y.1.1) ∈ R i →
      (x.1.2, y.1.2) ∈ Q i →
      PointedUpdateReachable R V Q pre w α hw y

/-- Domain $S^{\mathcal{U}}$ of the pointed update $\mathcal{M} \odot \mathcal{U}$: the
smallest subset of $T^{\mathcal{U}}$ containing $(w, \alpha)$ and closed under joint $(R_i, Q_i)$
steps (`def:pointed_update`). -/
def PointedUpdateWorld (R : I → SetRel W W) (V : P → Set W)
    (Q : I → SetRel E E) (pre : E → Formula I P) (w : W) (α : E)
    (hw : (pre α).KripkeSatisfies R V w) : Type (max w e) :=
  { x : ProdUpdateWorld R V pre // PointedUpdateReachable R V Q pre w α hw x }

/-- Accessibility relation $R^{\mathcal{U}}_i$ on `PointedUpdateWorld`. -/
def pointedUpdateRel (R : I → SetRel W W) (V : P → Set W)
    (Q : I → SetRel E E) (pre : E → Formula I P) (w : W) (α : E)
    (hw : (pre α).KripkeSatisfies R V w) (i : I) :
    SetRel (PointedUpdateWorld R V Q pre w α hw) (PointedUpdateWorld R V Q pre w α hw) :=
  { q | (q.1.1.1.1, q.2.1.1.1) ∈ R i ∧ (q.1.1.1.2, q.2.1.1.2) ∈ Q i }

/-- Atomic valuation $V^{\mathcal{U}}(p)$ on `PointedUpdateWorld`. -/
def pointedUpdateVal (R : I → SetRel W W) (V : P → Set W)
    (Q : I → SetRel E E) (pre : E → Formula I P) (w : W) (α : E)
    (hw : (pre α).KripkeSatisfies R V w) (p : P) :
    Set (PointedUpdateWorld R V Q pre w α hw) :=
  { x | x.1.1.1 ∈ V p }

/-- Distinguished world $(w, \alpha)$ in `PointedUpdateWorld`. -/
def pointedUpdatePoint {R : I → SetRel W W} {V : P → Set W}
    {Q : I → SetRel E E} {pre : E → Formula I P}
    (w : W) (α : E) (hw : (pre α).KripkeSatisfies R V w) :
    PointedUpdateWorld R V Q pre w α hw :=
  ⟨⟨(w, α), hw⟩, PointedUpdateReachable.root⟩

/-- Bundled Kripke frame for $\mathcal{M} \odot \mathcal{U}$. -/
def pointedUpdateFrame (R : I → SetRel W W) (V : P → Set W)
    (Q : I → SetRel E E) (pre : E → Formula I P) (w : W) (α : E)
    (hw : (pre α).KripkeSatisfies R V w) :
    KripkeFrame.{u, max w e} I where
  World := PointedUpdateWorld R V Q pre w α hw
  nonempty := ⟨pointedUpdatePoint w α hw⟩
  rel := pointedUpdateRel R V Q pre w α hw

@[simp, grind =] theorem mem_pointedUpdateRel_iff {R : I → SetRel W W} {V : P → Set W}
    {Q : I → SetRel E E} {pre : E → Formula I P} {w : W} {α : E}
    {hw : (pre α).KripkeSatisfies R V w} {i : I}
    {x y : PointedUpdateWorld R V Q pre w α hw} :
    (x, y) ∈ pointedUpdateRel R V Q pre w α hw i ↔
      (x.1.1.1, y.1.1.1) ∈ R i ∧ (x.1.1.2, y.1.1.2) ∈ Q i :=
  Iff.rfl

@[simp, grind =] theorem mem_pointedUpdateVal_iff {R : I → SetRel W W} {V : P → Set W}
    {Q : I → SetRel E E} {pre : E → Formula I P} {w : W} {α : E}
    {hw : (pre α).KripkeSatisfies R V w} {p : P}
    {x : PointedUpdateWorld R V Q pre w α hw} :
    x ∈ pointedUpdateVal R V Q pre w α hw p ↔ x.1.1.1 ∈ V p :=
  Iff.rfl

@[simp, grind =] theorem pointedUpdatePoint_fst {R : I → SetRel W W} {V : P → Set W}
    {Q : I → SetRel E E} {pre : E → Formula I P} {w : W} {α : E}
    {hw : (pre α).KripkeSatisfies R V w} :
    (pointedUpdatePoint (Q := Q) w α hw).1.1.1 = w :=
  rfl

@[simp, grind =] theorem pointedUpdatePoint_snd {R : I → SetRel W W} {V : P → Set W}
    {Q : I → SetRel E E} {pre : E → Formula I P} {w : W} {α : E}
    {hw : (pre α).KripkeSatisfies R V w} :
    (pointedUpdatePoint (Q := Q) w α hw).1.1.2 = α :=
  rfl

/-- Minimality characterization of `PointedUpdateReachable`: any subset $S' \subseteq
T^{\mathcal{U}}$ containing $(w, \alpha)$ and closed under $(R_i, Q_i)$-steps contains every
reachable pair (`def:pointed_update`). -/
theorem pointedUpdateReachable_minimal {R : I → SetRel W W} {V : P → Set W}
    {Q : I → SetRel E E} {pre : E → Formula I P} {w : W} {α : E}
    {hw : (pre α).KripkeSatisfies R V w}
    (S' : Set (ProdUpdateWorld R V pre))
    (h0 : ⟨(w, α), hw⟩ ∈ S')
    (hstep : ∀ i x y, x ∈ S' → (x.1.1, y.1.1) ∈ R i → (x.1.2, y.1.2) ∈ Q i → y ∈ S')
    {z : ProdUpdateWorld R V pre} (hz : PointedUpdateReachable R V Q pre w α hw z) :
    z ∈ S' := by
  induction hz with
  | root => exact h0
  | step i _ hr hq ih => exact hstep i _ _ ih hr hq

end PointedUpdate

section DBIFormulas

universe u v

variable {I : Type u} {P : Type v}

/-- Purely propositional multimodal formula (box-free). -/
inductive IsPropositional : Formula I P → Prop
  | bot : IsPropositional .bot
  | var (p : P) : IsPropositional (.var p)
  | neg {ξ : Formula I P} : IsPropositional ξ → IsPropositional ξ.neg
  | and {ξ₁ ξ₂ : Formula I P} : IsPropositional ξ₁ → IsPropositional ξ₂ →
      IsPropositional (ξ₁.and ξ₂)

@[simp] theorem isPropositional_bot : IsPropositional (.bot : Formula I P) :=
  IsPropositional.bot
@[simp] theorem isPropositional_var (p : P) : IsPropositional (.var p : Formula I P) :=
  IsPropositional.var p
@[simp] theorem isPropositional_neg_iff {ξ : Formula I P} :
    IsPropositional ξ.neg ↔ IsPropositional ξ :=
  ⟨fun h ↦ by cases h; assumption, IsPropositional.neg⟩
@[simp] theorem isPropositional_and_iff {ξ₁ ξ₂ : Formula I P} :
    IsPropositional (ξ₁.and ξ₂) ↔ IsPropositional ξ₁ ∧ IsPropositional ξ₂ :=
  ⟨fun h ↦ by cases h; exact ⟨‹_›, ‹_›⟩, fun ⟨h₁, h₂⟩ ↦ IsPropositional.and h₁ h₂⟩
@[simp] theorem not_isPropositional_box (i : I) (φ : Formula I P) :
    ¬ IsPropositional (Formula.box i φ) := by
  intro h; cases h
@[simp] theorem isPropositional_top : IsPropositional (.top : Formula I P) :=
  IsPropositional.neg IsPropositional.bot

/-- Target agents of any propositional formula are empty. -/
@[simp] theorem targetAgents_eq_empty_of_isPropositional {ξ : Formula I P}
    (h : IsPropositional ξ) : targetAgents ξ = ∅ := by
  induction h with
  | bot | var _ => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- DBI goal formulas (`def:goal_formula`):
$\varphi \coloncolonequals B_i \xi \mid B_i(\xi \land \varphi) \mid (\varphi \land \varphi) \mid
B_i \varphi$. -/
inductive IsDBIGoalFormula : Formula I P → Prop
  | box_prop (i : I) {ξ : Formula I P} :
      IsPropositional ξ → IsDBIGoalFormula (.box i ξ)
  | box_prop_and (i : I) {ξ φ : Formula I P} :
      IsPropositional ξ → IsDBIGoalFormula φ → IsDBIGoalFormula (.box i (.and ξ φ))
  | and {φ ψ : Formula I P} :
      IsDBIGoalFormula φ → IsDBIGoalFormula ψ → IsDBIGoalFormula (.and φ ψ)
  | box (i : I) {φ : Formula I P} :
      IsDBIGoalFormula φ → IsDBIGoalFormula (.box i φ)

/-- DBI normal form (`def:goal_formula`): `IsDBIGoalFormula` with disjoint target-agent
constraints ($i \notin \mathsf{ta}(\varphi)$ under $B_i$ and
$\mathsf{ta}(\varphi) \cap \mathsf{ta}(\psi) = \varnothing$ for $\varphi \land \psi$). -/
inductive IsDBINormal : Formula I P → Prop
  | box_prop (i : I) {ξ : Formula I P} :
      IsPropositional ξ → IsDBINormal (.box i ξ)
  | box_prop_and (i : I) {ξ φ : Formula I P} :
      IsPropositional ξ → IsDBINormal φ → i ∉ targetAgents φ →
      IsDBINormal (.box i (.and ξ φ))
  | and {φ ψ : Formula I P} :
      IsDBINormal φ → IsDBINormal ψ → Disjoint (targetAgents φ) (targetAgents ψ) →
      IsDBINormal (.and φ ψ)
  | box (i : I) {φ : Formula I P} :
      IsDBINormal φ → i ∉ targetAgents φ → IsDBINormal (.box i φ)

/-- Every DBI normal formula is a DBI goal formula. -/
theorem IsDBINormal.isDBIGoalFormula {φ : Formula I P} (h : IsDBINormal φ) :
    IsDBIGoalFormula φ := by
  induction h with
  | box_prop i hξ => exact IsDBIGoalFormula.box_prop i hξ
  | box_prop_and i hξ _ _ ih => exact IsDBIGoalFormula.box_prop_and i hξ ih
  | and _ _ _ ih₁ ih₂ => exact IsDBIGoalFormula.and ih₁ ih₂
  | box i _ _ ih => exact IsDBIGoalFormula.box i ih

/-- Every DBI goal formula has nonempty target-agent set. -/
theorem IsDBIGoalFormula.targetAgents_nonempty {φ : Formula I P}
    (h : IsDBIGoalFormula φ) : (targetAgents φ).Nonempty := by
  induction h with
  | box_prop i _ | box_prop_and i _ _ _ | box i _ _ => exact ⟨i, Set.mem_singleton i⟩
  | and _ _ ih₁ _ => exact ih₁.mono Set.subset_union_left

/-- A DBI goal formula cannot be purely propositional. -/
theorem IsDBIGoalFormula.not_isPropositional {φ : Formula I P}
    (h : IsDBIGoalFormula φ) : ¬ IsPropositional φ := by
  intro hp
  have hne := h.targetAgents_nonempty
  rw [targetAgents_eq_empty_of_isPropositional hp] at hne
  exact Set.not_nonempty_empty hne

/-- Inversion for `IsDBINormal (.box i χ)`: separates the three possible box bodies. -/
theorem isDBINormal_box_cases {i : I} {χ : Formula I P} (h : IsDBINormal (.box i χ)) :
    IsPropositional χ ∨
      (∃ ξ φ, χ = .and ξ φ ∧ IsPropositional ξ ∧ IsDBINormal φ ∧ i ∉ targetAgents φ) ∨
      (IsDBINormal χ ∧ i ∉ targetAgents χ) := by
  cases h with
  | box_prop _ hξ => exact Or.inl hξ
  | box_prop_and _ hξ hφ hi => exact Or.inr (Or.inl ⟨_, _, rfl, hξ, hφ, hi⟩)
  | box _ hφ hi => exact Or.inr (Or.inr ⟨hφ, hi⟩)

/-- Inversion for `IsDBINormal (.and φ ψ)`. -/
theorem isDBINormal_and_iff {φ ψ : Formula I P} :
    IsDBINormal (.and φ ψ) ↔
      IsDBINormal φ ∧ IsDBINormal ψ ∧ Disjoint (targetAgents φ) (targetAgents ψ) :=
  ⟨fun h ↦ by cases h with | and h₁ h₂ hd => exact ⟨h₁, h₂, hd⟩,
   fun ⟨h₁, h₂, hd⟩ ↦ IsDBINormal.and h₁ h₂ hd⟩

end DBIFormulas

section SynthesizedActionModel

universe u v

variable {I : Type u} {P : Type v}

/-- Structural decomposition of a DBI formula matching the four recursive clauses of
`def:synth_am1`. -/
inductive DBIView (I : Type u) (P : Type v) : Formula I P → Type (max u v)
  | boxProp {i : I} {ξ : Formula I P} : IsPropositional ξ → DBIView I P (.box i ξ)
  | boxSub {i : I} {ψ : Formula I P} : DBIView I P ψ → DBIView I P (.box i ψ)
  | boxAnd {i : I} {ξ ψ : Formula I P} :
      IsPropositional ξ → DBIView I P ψ → DBIView I P (.box i (.and ξ ψ))
  | and {ψ θ : Formula I P} :
      DBIView I P ψ → DBIView I P θ → DBIView I P (.and ψ θ)

/-- Any `DBIView` witness implies `IsDBIGoalFormula`. -/
theorem DBIView.isDBIGoalFormula {φ : Formula I P} (v : DBIView I P φ) :
    IsDBIGoalFormula φ := by
  induction v with
  | boxProp hξ => exact IsDBIGoalFormula.box_prop _ hξ
  | boxSub _ ih => exact IsDBIGoalFormula.box _ ih
  | boxAnd hξ _ ih => exact IsDBIGoalFormula.box_prop_and _ hξ ih
  | and _ _ ih₁ ih₂ => exact IsDBIGoalFormula.and ih₁ ih₂

/-- Canonical `DBIView` witness extracted from a `DBI normal` derivation (`def:synth_am1`).
Constructed by structural recursion on the formula $\varphi$. -/
noncomputable def DBIView.ofDBINormal {φ : Formula I P} (h : IsDBINormal φ) :
    DBIView I P φ :=
  match φ with
  | .box i χ =>
    by
      classical
      exact if hξ : IsPropositional χ then
        DBIView.boxProp hξ
      else
        match χ with
        | .and ξ ψ =>
          if hξ' : IsPropositional ξ then
            have hψ : IsDBINormal ψ := by
              rcases isDBINormal_box_cases h with hp | ⟨_, _, heq, _, hφ, _⟩ | ⟨hχ, _⟩
              · exact False.elim (hξ hp)
              · injection heq with h1 h2; subst h1 h2; exact hφ
              · exact (isDBINormal_and_iff.mp hχ).2.1
            DBIView.boxAnd hξ' (DBIView.ofDBINormal hψ)
          else
            have hχn : IsDBINormal (.and ξ ψ) := by
              rcases isDBINormal_box_cases h with hp | ⟨_, _, heq, hξ0, _, _⟩ | ⟨hχ, _⟩
              · exact False.elim (hξ hp)
              · injection heq with h1 _; subst h1; exact False.elim (hξ' hξ0)
              · exact hχ
            DBIView.boxSub (DBIView.ofDBINormal hχn)
        | .bot => False.elim (hξ isPropositional_bot)
        | .var p => False.elim (hξ (isPropositional_var p))
        | .neg ξ =>
          have hχn : IsDBINormal (.neg ξ) := by
            rcases isDBINormal_box_cases h with hp | ⟨_, _, heq, _, _, _⟩ | ⟨hχ, _⟩
            · exact False.elim (hξ hp)
            · cases heq
            · exact hχ
          DBIView.boxSub (DBIView.ofDBINormal hχn)
        | .box j ψ =>
          have hχn : IsDBINormal (.box j ψ) := by
            rcases isDBINormal_box_cases h with hp | ⟨_, _, heq, _, _, _⟩ | ⟨hχ, _⟩
            · exact False.elim (hξ hp)
            · cases heq
            · exact hχ
          DBIView.boxSub (DBIView.ofDBINormal hχn)
  | .and ψ θ =>
    have h₁ : IsDBINormal ψ := (isDBINormal_and_iff.mp h).1
    have h₂ : IsDBINormal θ := (isDBINormal_and_iff.mp h).2.1
    DBIView.and (DBIView.ofDBINormal h₁) (DBIView.ofDBINormal h₂)
  | .bot => False.elim (by cases h)
  | .var _ => False.elim (by cases h)
  | .neg _ => False.elim (by cases h)

/-- A formula has at most one `DBIView`. -/
theorem DBIView.subsingleton {φ : Formula I P} (v₁ v₂ : DBIView I P φ) : v₁ = v₂ := by
  induction v₁ with
  | boxProp hξ =>
    cases v₂ with
    | boxProp _ => rfl
    | boxSub v₂ => exact False.elim (v₂.isDBIGoalFormula.not_isPropositional hξ)
    | boxAnd _ v₂ =>
      cases hξ with
      | and h₁ h₂ => exact False.elim (v₂.isDBIGoalFormula.not_isPropositional h₂)
  | boxSub v₁ ih =>
    cases v₂ with
    | boxProp hξ => exact False.elim (v₁.isDBIGoalFormula.not_isPropositional hξ)
    | boxSub v₂ => congr 1; exact ih v₂
    | boxAnd hξ v₂ =>
      cases v₁ with
      | and v₁l v₁r => exact False.elim (v₁l.isDBIGoalFormula.not_isPropositional hξ)
  | boxAnd hξ v₁ ih =>
    cases v₂ with
    | boxProp hξ₂ =>
      cases hξ₂ with
      | and _ h₂ => exact False.elim (v₁.isDBIGoalFormula.not_isPropositional h₂)
    | boxSub v₂ =>
      cases v₂ with
      | and v₂l _ => exact False.elim (v₂l.isDBIGoalFormula.not_isPropositional hξ)
    | boxAnd _ v₂ => congr 1; exact ih v₂
  | and v₁l v₁r ihl ihr =>
    cases v₂ with
    | and v₂l v₂r =>
      congr 1
      · exact ihl v₂l
      · exact ihr v₂r

/-- Interior event positions $D^\varphi$ indexed by a `DBIView` (`def:synth_am1`),
equivalently indexed by positive naturals $\{1, \dots, |D^\varphi|\} \subseteq \mathbb{N}$. -/
inductive SynthPos : {φ : Formula I P} → DBIView I P φ → Type (max u v)
  | boxPropTop (i : I) {ξ : Formula I P} (hξ : IsPropositional ξ) :
      SynthPos (DBIView.boxProp (i := i) hξ)
  | boxSubTop {i : I} {ψ : Formula I P} (v : DBIView I P ψ) :
      SynthPos (DBIView.boxSub (i := i) v)
  | boxSubChild {i : I} {ψ : Formula I P} (v : DBIView I P ψ) :
      SynthPos v → SynthPos (DBIView.boxSub (i := i) v)
  | boxAndTop {i : I} {ξ ψ : Formula I P} (hξ : IsPropositional ξ) (v : DBIView I P ψ) :
      SynthPos (DBIView.boxAnd (i := i) hξ v)
  | boxAndChild {i : I} {ξ ψ : Formula I P} (hξ : IsPropositional ξ) (v : DBIView I P ψ) :
      SynthPos v → SynthPos (DBIView.boxAnd (i := i) hξ v)
  | andLeft {ψ θ : Formula I P} (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ) :
      SynthPos v₁ → SynthPos (DBIView.and v₁ v₂)
  | andRight {ψ θ : Formula I P} (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ) :
      SynthPos v₂ → SynthPos (DBIView.and v₁ v₂)

/-- Full event set $E^\varphi = \{0, -1\} \sqcup D^\varphi$ (`def:synth_am1`). -/
inductive SynthEvent {φ : Formula I P} (v : DBIView I P φ) : Type (max u v)
  | root : SynthEvent v
  | sink : SynthEvent v
  | node (pos : SynthPos v) : SynthEvent v

/-- Nonempty instance on `SynthPos v` ($\varnothing \neq D^\varphi$). -/
instance instNonemptySynthPos {φ : Formula I P} (v : DBIView I P φ) :
    Nonempty (SynthPos v) := by
  induction v with
  | @boxProp i _ hξ => exact ⟨.boxPropTop i hξ⟩
  | boxSub v _ => exact ⟨.boxSubTop v⟩
  | boxAnd hξ v _ => exact ⟨.boxAndTop hξ v⟩
  | and v₁ v₂ ih₁ _ => obtain ⟨p⟩ := ih₁; exact ⟨.andLeft v₁ v₂ p⟩

/-- Nonempty instance on `SynthEvent v`. -/
instance instNonemptySynthEvent {φ : Formula I P} (v : DBIView I P φ) :
    Nonempty (SynthEvent v) := ⟨.root⟩

/-- Precondition formula stored at an interior event position `p : SynthPos v`. -/
def synthPosPre : {φ : Formula I P} → {v : DBIView I P φ} → SynthPos v → Formula I P
  | _, _, @SynthPos.boxPropTop _ _ _ ξ _ => ξ
  | _, _, .boxSubTop _ => .top
  | _, _, .boxSubChild _ p => synthPosPre p
  | _, _, @SynthPos.boxAndTop _ _ _ ξ _ _ _ => ξ
  | _, _, .boxAndChild _ _ p => synthPosPre p
  | _, _, .andLeft _ _ p => synthPosPre p
  | _, _, .andRight _ _ p => synthPosPre p

/-- Precondition map $\mathrm{pre}^\varphi : E^\varphi \to \mathcal{L}(I, P)$ (`def:synth_am1`). -/
def synthActionPre {φ : Formula I P} {v : DBIView I P φ} : SynthEvent v → Formula I P
  | .root => .top
  | .sink => .top
  | .node p => synthPosPre p

/-- Accessibility relation $Q^\varphi_j$ on `SynthEvent v` (`def:synth_am1`). -/
def synthActionRel :
    {φ : Formula I P} → (v : DBIView I P φ) → I → SetRel (SynthEvent v) (SynthEvent v)
  | .box i _, .boxProp hξ, j =>
      { q |
        (j = i ∧ q = (.root, .node (.boxPropTop i hξ))) ∨
        (j = i ∧ q = (.node (.boxPropTop i hξ), .node (.boxPropTop i hξ))) ∨
        (j ≠ i ∧ q = (.root, .sink)) ∨
        (j ≠ i ∧ q = (.node (.boxPropTop i hξ), .sink)) ∨
        q = (.sink, .sink) }
  | .box i _, .boxSub v, j =>
      { q |
        (j = i ∧ (q = (.root, .node (.boxSubTop v)) ∨
                  q = (.node (.boxSubTop v), .node (.boxSubTop v)))) ∨
        (j ≠ i ∧ q = (.root, .sink)) ∨
        (j ≠ i ∧ ∃ k : SynthPos v,
          (.root, .node k) ∈ synthActionRel v j ∧
            q = (.node (.boxSubTop v), .node (.boxSubChild v k))) ∨
        (j ≠ i ∧ (.root, .sink) ∈ synthActionRel v j ∧
          q = (.node (.boxSubTop v), .sink)) ∨
        (∃ p₁ p₂ : SynthPos v, (.node p₁, .node p₂) ∈ synthActionRel v j ∧
          q = (.node (.boxSubChild v p₁), .node (.boxSubChild v p₂))) ∨
        (∃ p : SynthPos v, (.node p, .sink) ∈ synthActionRel v j ∧
          q = (.node (.boxSubChild v p), .sink)) ∨
        q = (.sink, .sink) }
  | .box i _, .boxAnd hξ v, j =>
      { q |
        (j = i ∧ (q = (.root, .node (.boxAndTop hξ v)) ∨
                  q = (.node (.boxAndTop hξ v), .node (.boxAndTop hξ v)))) ∨
        (j ≠ i ∧ q = (.root, .sink)) ∨
        (j ≠ i ∧ ∃ k : SynthPos v,
          (.root, .node k) ∈ synthActionRel v j ∧
            q = (.node (.boxAndTop hξ v), .node (.boxAndChild hξ v k))) ∨
        (j ≠ i ∧ (.root, .sink) ∈ synthActionRel v j ∧
          q = (.node (.boxAndTop hξ v), .sink)) ∨
        (∃ p₁ p₂ : SynthPos v, (.node p₁, .node p₂) ∈ synthActionRel v j ∧
          q = (.node (.boxAndChild hξ v p₁), .node (.boxAndChild hξ v p₂))) ∨
        (∃ p : SynthPos v, (.node p, .sink) ∈ synthActionRel v j ∧
          q = (.node (.boxAndChild hξ v p), .sink)) ∨
        q = (.sink, .sink) }
  | _, .and v₁ v₂, j =>
      { q |
        (∃ k : SynthPos v₁, (.root, .node k) ∈ synthActionRel v₁ j ∧
          q = (.root, .node (.andLeft v₁ v₂ k))) ∨
        (∃ k : SynthPos v₂, (.root, .node k) ∈ synthActionRel v₂ j ∧
          q = (.root, .node (.andRight v₁ v₂ k))) ∨
        ((∀ k : SynthPos v₁, (.root, .node k) ∉ synthActionRel v₁ j) ∧
         (∀ k : SynthPos v₂, (.root, .node k) ∉ synthActionRel v₂ j) ∧
         q = (.root, .sink)) ∨
        (∃ p₁ p₂ : SynthPos v₁, (.node p₁, .node p₂) ∈ synthActionRel v₁ j ∧
          q = (.node (.andLeft v₁ v₂ p₁), .node (.andLeft v₁ v₂ p₂))) ∨
        (∃ p : SynthPos v₁, (.node p, .sink) ∈ synthActionRel v₁ j ∧
          q = (.node (.andLeft v₁ v₂ p), .sink)) ∨
        (∃ p₁ p₂ : SynthPos v₂, (.node p₁, .node p₂) ∈ synthActionRel v₂ j ∧
          q = (.node (.andRight v₁ v₂ p₁), .node (.andRight v₁ v₂ p₂))) ∨
        (∃ p : SynthPos v₂, (.node p, .sink) ∈ synthActionRel v₂ j ∧
          q = (.node (.andRight v₁ v₂ p), .sink)) ∨
        q = (.sink, .sink) }

/-- Bundled Kripke frame for $\mathcal{U}_\varphi$. -/
def synthActionFrame {φ : Formula I P} (v : DBIView I P φ) :
    KripkeFrame.{u, max u v} I where
  World := SynthEvent v
  nonempty := inferInstance
  rel := synthActionRel v

@[simp] theorem synthActionPre_root {φ : Formula I P} (v : DBIView I P φ) :
    synthActionPre (.root : SynthEvent v) = .top := rfl
@[simp] theorem synthActionPre_sink {φ : Formula I P} (v : DBIView I P φ) :
    synthActionPre (.sink : SynthEvent v) = .top := rfl
@[simp] theorem synthActionPre_boxPropTop {i : I} {ξ : Formula I P}
    (hξ : IsPropositional ξ) :
    synthActionPre (.node (.boxPropTop i hξ)) = ξ := rfl
@[simp] theorem synthActionPre_boxSubTop {i : I} {ψ : Formula I P}
    (v : DBIView I P ψ) :
    synthActionPre (.node (.boxSubTop (i := i) v)) = .top := rfl
@[simp] theorem synthActionPre_boxSubChild {i : I} {ψ : Formula I P}
    (v : DBIView I P ψ) (p : SynthPos v) :
    synthActionPre (.node (.boxSubChild (i := i) v p)) = synthActionPre (.node p) := rfl
@[simp] theorem synthActionPre_boxAndTop {i : I} {ξ ψ : Formula I P}
    (hξ : IsPropositional ξ) (v : DBIView I P ψ) :
    synthActionPre (.node (.boxAndTop (i := i) hξ v)) = ξ := rfl
@[simp] theorem synthActionPre_boxAndChild {i : I} {ξ ψ : Formula I P}
    (hξ : IsPropositional ξ) (v : DBIView I P ψ) (p : SynthPos v) :
    synthActionPre (.node (.boxAndChild (i := i) hξ v p)) = synthActionPre (.node p) := rfl
@[simp] theorem synthActionPre_andLeft {ψ θ : Formula I P}
    (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ) (p : SynthPos v₁) :
    synthActionPre (.node (.andLeft v₁ v₂ p)) = synthActionPre (.node p) := rfl
@[simp] theorem synthActionPre_andRight {ψ θ : Formula I P}
    (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ) (p : SynthPos v₂) :
    synthActionPre (.node (.andRight v₁ v₂ p)) = synthActionPre (.node p) := rfl

/-- Every precondition in `synthActionPre` is purely propositional. -/
theorem isPropositional_synthActionPre {φ : Formula I P} (v : DBIView I P φ)
    (e : SynthEvent v) : IsPropositional (synthActionPre e) := by
  cases e with
  | root | sink => exact isPropositional_top
  | node p =>
    induction p with
    | boxPropTop _ hξ => exact hξ
    | boxSubTop _ => exact isPropositional_top
    | boxSubChild _ _ ih => exact ih
    | boxAndTop hξ _ => exact hξ
    | boxAndChild _ _ _ ih => exact ih
    | andLeft _ _ _ ih => exact ih
    | andRight _ _ _ ih => exact ih

/-- No event has an incoming edge into `SynthEvent.root` (`0`) in `synthActionRel`
(`def:synth_am1`). -/
theorem not_mem_synthActionRel_root {φ : Formula I P} (v : DBIView I P φ)
    (e : SynthEvent v) (j : I) : (e, .root) ∉ synthActionRel v j := by
  induction v with
  | boxProp hξ =>
    rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h) <;> cases h
  | boxSub v ih =>
    rintro (⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h) <;>
      cases h
  | boxAnd hξ v ih =>
    rintro (⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h) <;>
      cases h
  | and v₁ v₂ ih₁ ih₂ =>
    rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, h⟩ | h) <;> cases h

/-- `SynthEvent.sink` (`-1`) has only reflexive loops `(sink, sink)` in `synthActionRel`
(`def:synth_am1`). -/
@[simp] theorem mem_synthActionRel_sink_left_iff {φ : Formula I P} (v : DBIView I P φ)
    (e : SynthEvent v) (j : I) : (.sink, e) ∈ synthActionRel v j ↔ e = .sink := by
  constructor
  · induction v with
    | boxProp hξ =>
      rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h) <;> cases h; rfl
    | boxSub v ih =>
      rintro (⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h) <;>
        cases h; rfl
    | boxAnd hξ v ih =>
      rintro (⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h) <;>
        cases h; rfl
    | and v₁ v₂ ih₁ ih₂ =>
      rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, _, h⟩ | h) <;> cases h; rfl
  · rintro rfl
    cases v with
    | boxProp _ => right; right; right; right; rfl
    | boxSub _ => right; right; right; right; right; right; rfl
    | boxAnd _ _ => right; right; right; right; right; right; rfl
    | and _ _ => right; right; right; right; right; right; right; rfl

end SynthesizedActionModel

section IndependenceAndIdempotence

universe u v w e

variable {I : Type u} {P : Type v} {E : Type e}

/-- All paths of modal operators `B_{i_1} ... B_{i_k}` leading to subformulas inside `θ`,
starting from the empty prefix `[]` (`def:independent`). -/
inductive ModalSeqPred : Formula I P → List I → Prop
  | empty (θ : Formula I P) : ModalSeqPred θ []
  | box_step {i : I} {θ : Formula I P} {s : List I} :
      ModalSeqPred θ s → ModalSeqPred (.box i θ) (i :: s)
  | neg {θ : Formula I P} {s : List I} :
      ModalSeqPred θ s → ModalSeqPred θ.neg s
  | and_left {θ₁ θ₂ : Formula I P} {s : List I} :
      ModalSeqPred θ₁ s → ModalSeqPred (.and θ₁ θ₂) s
  | and_right {θ₁ θ₂ : Formula I P} {s : List I} :
      ModalSeqPred θ₂ s → ModalSeqPred (.and θ₁ θ₂) s

/-- Existence of a walk $\alpha_0 Q_{i_1} \alpha_1 \dots Q_{i_k} \alpha_k$ in a relation family
`Q` with endpoint `α_k` (`def:independent`). -/
inductive RelWalk (Q : I → SetRel E E) : E → List I → E → Prop
  | nil (α : E) : RelWalk Q α [] α
  | cons {α β γ : E} {i : I} {s : List I} :
      (α, β) ∈ Q i → RelWalk Q β s γ → RelWalk Q α (i :: s) γ

/-- Every event visited along a `RelWalk` starting at `α` satisfies `Pred` (`def:independent`). -/
inductive RelWalkAll (Q : I → SetRel E E) (Pred : E → Prop) : E → List I → Prop
  | nil {α : E} : Pred α → RelWalkAll Q Pred α []
  | cons {α β : E} {i : I} {s : List I} :
      Pred α → (α, β) ∈ Q i → RelWalkAll Q Pred β s → RelWalkAll Q Pred α (i :: s)

/-- $\theta$ is in $\top$-shape with respect to event $\alpha_0 \in E^\varphi$: for every
modality sequence $B_{i_1}\dots B_{i_k}$ occurring in $\theta$ (including $\varepsilon$), all
events along the corresponding $Q^\varphi$-walk from $\alpha_0$ have precondition $\top$
(`def:independent`). -/
def HasTopShape {φ : Formula I P} (v : DBIView I P φ) (α₀ : SynthEvent v)
    (θ : Formula I P) : Prop :=
  ∀ s : List I, ModalSeqPred θ s →
    RelWalkAll (synthActionRel v) (fun α ↦ synthActionPre α = .top) α₀ s

/-- Formula $\theta$ is *independent* of $\varphi$ iff $\theta$ is in $\top$-shape w.r.t.
`SynthEvent.root` (`0`) (`def:independent`). -/
def IsIndependent {φ : Formula I P} (v : DBIView I P φ) (θ : Formula I P) : Prop :=
  HasTopShape v .root θ

/-- A pointed action structure `(Q, pre, α)` is *idempotent* (`def:am_idempotent`) if for
every pointed Kripke model `(R, V, w)`, both `(M ⊙ U, (w, α))` and
`((M ⊙ U) ⊙ U, ((w, α), α))` are defined and pointedly isomorphic via `KripkeIso`. -/
def IsIdempotentAction (Q : I → SetRel E E) (pre : E → Formula I P) (α : E) : Prop :=
  ∀ (W : Type w) (R : I → SetRel W W) (V : P → Set W) (w : W),
    ∃ (hw : (pre α).KripkeSatisfies R V w)
      (hw₂ : (pre α).KripkeSatisfies
        (pointedUpdateRel R V Q pre w α hw)
        (pointedUpdateVal R V Q pre w α hw)
        (pointedUpdatePoint w α hw)),
      ∃ e : KripkeIso
        (pointedUpdateRel R V Q pre w α hw)
        (pointedUpdateVal R V Q pre w α hw)
        (pointedUpdateRel
          (pointedUpdateRel R V Q pre w α hw)
          (pointedUpdateVal R V Q pre w α hw)
          Q pre (pointedUpdatePoint w α hw) α hw₂)
        (pointedUpdateVal
          (pointedUpdateRel R V Q pre w α hw)
          (pointedUpdateVal R V Q pre w α hw)
          Q pre (pointedUpdatePoint w α hw) α hw₂),
        e.toEquiv (pointedUpdatePoint w α hw) =
          pointedUpdatePoint (pointedUpdatePoint w α hw) α hw₂

end IndependenceAndIdempotence

section PrivatizationAndTrees

universe u v w

variable {I : Type u} {P : Type v} {W : Type w}

/-- Non-self-repeating agent sequences $\mathcal{A}^*_{\mathrm{nsr}}$: lists of agents with no
two adjacent entries equal (`def:agseq`). -/
def IsNsrSeq : List I → Prop
  | [] => True
  | [_] => True
  | i :: j :: s => i ≠ j ∧ IsNsrSeq (j :: s)

@[simp] theorem isNsrSeq_nil : IsNsrSeq ([] : List I) := trivial
@[simp] theorem isNsrSeq_singleton (i : I) : IsNsrSeq [i] := trivial
@[simp] theorem isNsrSeq_cons_cons (i j : I) (s : List I) :
    IsNsrSeq (i :: j :: s) ↔ i ≠ j ∧ IsNsrSeq (j :: s) := Iff.rfl

/-- Nodes of the modal syntactic tree $\mathcal{T}_\varphi$ of a DBI goal formula $\varphi$
(`def:Synthtree`): `root` is the unlabeled root, and non-root nodes carry `SynthPos v`. -/
inductive ModalTreeNode {φ : Formula I P} (v : DBIView I P φ) : Type (max u v)
  | root : ModalTreeNode v
  | node (p : SynthPos v) : ModalTreeNode v

/-- Label $i \in I$ of each non-root node in $\mathcal{T}_\varphi$. -/
def modalTreeLabel : {φ : Formula I P} → {v : DBIView I P φ} → SynthPos v → I
  | _, _, @SynthPos.boxPropTop _ _ i _ _ => i
  | _, _, @SynthPos.boxSubTop _ _ i _ _ => i
  | _, _, .boxSubChild _ p => modalTreeLabel p
  | _, _, @SynthPos.boxAndTop _ _ i _ _ _ _ => i
  | _, _, .boxAndChild _ _ p => modalTreeLabel p
  | _, _, .andLeft _ _ p => modalTreeLabel p
  | _, _, .andRight _ _ p => modalTreeLabel p

/-- Directed edge relation of the modal syntactic tree $\mathcal{T}_\varphi$ (`def:Synthtree`). -/
inductive ModalTreeEdge :
    {φ : Formula I P} → {v : DBIView I P φ} →
    ModalTreeNode v → ModalTreeNode v → I → Prop
  | boxProp (i : I) {ξ : Formula I P} (hξ : IsPropositional ξ) :
      ModalTreeEdge .root (.node (.boxPropTop i hξ)) i
  | boxSub_root {i : I} {ψ : Formula I P} (v : DBIView I P ψ) :
      ModalTreeEdge .root (.node (.boxSubTop (i := i) v)) i
  | boxSub_top_child {i : I} {ψ : Formula I P} (v : DBIView I P ψ)
      {k : SynthPos v} {j : I} :
      ModalTreeEdge .root (.node k) j →
      ModalTreeEdge (.node (.boxSubTop (i := i) v)) (.node (.boxSubChild v k)) j
  | boxSub_step {i : I} {ψ : Formula I P} (v : DBIView I P ψ)
      {p₁ p₂ : SynthPos v} {j : I} :
      ModalTreeEdge (.node p₁) (.node p₂) j →
      ModalTreeEdge (.node (.boxSubChild (i := i) v p₁)) (.node (.boxSubChild v p₂)) j
  | boxAnd_root {i : I} {ξ ψ : Formula I P} (hξ : IsPropositional ξ) (v : DBIView I P ψ) :
      ModalTreeEdge .root (.node (.boxAndTop (i := i) hξ v)) i
  | boxAnd_top_child {i : I} {ξ ψ : Formula I P} (hξ : IsPropositional ξ)
      (v : DBIView I P ψ) {k : SynthPos v} {j : I} :
      ModalTreeEdge .root (.node k) j →
      ModalTreeEdge (.node (.boxAndTop (i := i) hξ v)) (.node (.boxAndChild hξ v k)) j
  | boxAnd_step {i : I} {ξ ψ : Formula I P} (hξ : IsPropositional ξ)
      (v : DBIView I P ψ) {p₁ p₂ : SynthPos v} {j : I} :
      ModalTreeEdge (.node p₁) (.node p₂) j →
      ModalTreeEdge (.node (.boxAndChild (i := i) hξ v p₁))
        (.node (.boxAndChild hξ v p₂)) j
  | and_left_root {ψ θ : Formula I P} (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ)
      {k : SynthPos v₁} {j : I} :
      ModalTreeEdge .root (.node k) j →
      ModalTreeEdge .root (.node (.andLeft v₁ v₂ k)) j
  | and_left_step {ψ θ : Formula I P} (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ)
      {p₁ p₂ : SynthPos v₁} {j : I} :
      ModalTreeEdge (.node p₁) (.node p₂) j →
      ModalTreeEdge (.node (.andLeft v₁ v₂ p₁)) (.node (.andLeft v₁ v₂ p₂)) j
  | and_right_root {ψ θ : Formula I P} (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ)
      {k : SynthPos v₂} {j : I} :
      ModalTreeEdge .root (.node k) j →
      ModalTreeEdge .root (.node (.andRight v₁ v₂ k)) j
  | and_right_step {ψ θ : Formula I P} (v₁ : DBIView I P ψ) (v₂ : DBIView I P θ)
      {p₁ p₂ : SynthPos v₂} {j : I} :
      ModalTreeEdge (.node p₁) (.node p₂) j →
      ModalTreeEdge (.node (.andRight v₁ v₂ p₁)) (.node (.andRight v₁ v₂ p₂)) j

/-- Labeled edge `(src, dst, agent)` in a tree path or frame walk (`def:rootp`, `def:rootw_nsr`). -/
structure TreeEdge (α : Type*) (I : Type u) where
  /-- Source node. -/
  src : α
  /-- Target node. -/
  dst : α
  /-- Edge label (agent). -/
  agent : I

/-- Valid root paths in $\mathcal{T}_\varphi$ starting from a given node (`def:rootp`). -/
inductive IsTreePath {φ : Formula I P} (v : DBIView I P φ) :
    ModalTreeNode v → List (TreeEdge (ModalTreeNode v) I) → Prop
  | nil (u : ModalTreeNode v) : IsTreePath v u []
  | cons {u₁ u₂ : ModalTreeNode v} {i : I} {tl : List (TreeEdge (ModalTreeNode v) I)} :
      ModalTreeEdge u₁ u₂ i →
      IsTreePath v u₂ tl →
      IsTreePath v u₁ (⟨u₁, u₂, i⟩ :: tl)

/-- Set `RootP(φ)` of root paths in $\mathcal{T}_\varphi$ starting at `ModalTreeNode.root`
(`def:rootp`). -/
def rootPaths {φ : Formula I P} (v : DBIView I P φ) :
    Set (List (TreeEdge (ModalTreeNode v) I)) :=
  { σ | IsTreePath v .root σ }

/-- Valid walks in a Kripke frame `(W, R)` starting at `u` (`def:rootw_nsr`). -/
inductive IsFrameWalk (R : I → SetRel W W) : W → List (TreeEdge W I) → Prop
  | nil (u : W) : IsFrameWalk R u []
  | cons {u₁ u₂ : W} {i : I} {tl : List (TreeEdge W I)} :
      (u₁, u₂) ∈ R i →
      IsFrameWalk R u₂ tl →
      IsFrameWalk R u₁ (⟨u₁, u₂, i⟩ :: tl)

/-- Agent sequence $\mathit{AgSeq}(\sigma)$ of a path/walk $\sigma$ (`def:agseq`). -/
def agSeq {α : Type*} (σ : List (TreeEdge α I)) : List I :=
  σ.map TreeEdge.agent

@[simp] theorem agSeq_nil {α : Type*} :
    agSeq ([] : List (TreeEdge α I)) = [] := rfl
@[simp] theorem agSeq_cons {α : Type*} (e : TreeEdge α I) (σ : List (TreeEdge α I)) :
    agSeq (e :: σ) = e.agent :: agSeq σ := rfl

/-- Set `RootW(R, w)` of all walks starting from `w` (`def:rootw_nsr`). -/
def rootWalks (R : I → SetRel W W) (w : W) : Set (List (TreeEdge W I)) :=
  { σ | IsFrameWalk R w σ }

/-- Set `RootW_nsr(R, w)` of agent-non-self-repeating walks starting from `w` (`def:rootw_nsr`). -/
def rootWalksNsr (R : I → SetRel W W) (w : W) : Set (List (TreeEdge W I)) :=
  { σ | IsFrameWalk R w σ ∧ IsNsrSeq (agSeq σ) }

/-- Target endpoint of a walk starting from `w`. -/
def walkEnd {α : Type*} (w : α) : List (TreeEdge α I) → α
  | [] => w
  | e :: [] => e.dst
  | _ :: e :: tl => walkEnd w (e :: tl)

@[simp] theorem walkEnd_nil {α : Type*} (w : α) :
    walkEnd w ([] : List (TreeEdge α I)) = w := rfl
@[simp] theorem walkEnd_singleton {α : Type*} (w : α) (e : TreeEdge α I) :
    walkEnd w [e] = e.dst := rfl
@[simp] theorem walkEnd_cons_cons {α : Type*} (w : α) (e₁ e₂ : TreeEdge α I)
    (tl : List (TreeEdge α I)) :
    walkEnd w (e₁ :: e₂ :: tl) = walkEnd w (e₂ :: tl) := rfl

theorem walkEnd_cons {α : Type*} (w₁ w₂ : α) (e : TreeEdge α I) (tl : List (TreeEdge α I))
    (htl : tl ≠ []) :
    walkEnd w₁ (e :: tl) = walkEnd w₂ tl := by
  induction tl generalizing w₁ w₂ e with
  | nil => exact absurd rfl htl
  | cons e' tl' ih =>
    cases tl' with
    | nil => rfl
    | cons e'' tl'' =>
      rw [walkEnd_cons_cons]
      exact ih w₁ w₂ e' (by simp)

/-- Cluster $C_{\mathcal{F}, w}^{i_1, \dots, i_l}$ of worlds reachable from $w$ along agent
sequence $(i_1, \dots, i_l)$ (`def:cluster`). -/
def cluster (R : I → SetRel W W) (w : W) : List I → Set W
  | [] => {w}
  | i :: s => { u : W | ∃ v : W, (w, v) ∈ R i ∧ u ∈ cluster R v s }

@[simp] theorem cluster_nil (R : I → SetRel W W) (w : W) :
    cluster R w [] = {w} := rfl
@[simp] theorem cluster_cons (R : I → SetRel W W) (w : W) (i : I) (s : List I) :
    cluster R w (i :: s) = { u : W | ∃ v : W, (w, v) ∈ R i ∧ u ∈ cluster R v s } := rfl

/-- A pointed Kripke frame `(R, w)` is *privatized* w.r.t. $\varphi$ (`def:privatized`) iff for
every root path $\sigma \in \mathrm{RootP}(\varphi)$, $C^{\mathit{AgSeq}(\sigma)}_{R, w}$ is
nonempty and disjoint from $C^{s}_{R, w}$ for all other non-self-repeating sequences
$s \in \mathcal{A}^*_{\mathrm{nsr}} \setminus \{\mathit{AgSeq}(\sigma)\}$. -/
def IsPrivatized (R : I → SetRel W W) (w : W) {φ : Formula I P}
    (v : DBIView I P φ) : Prop :=
  ∀ σ ∈ rootPaths v,
    (cluster R w (agSeq σ)).Nonempty ∧
      ∀ s : List I, IsNsrSeq s → s ≠ agSeq σ →
        Disjoint (cluster R w (agSeq σ)) (cluster R w s)

/-- A pointed Kripke frame `(R, w)` is *weakly privatized* w.r.t. $\varphi$
(`def:weakly_privatized`) iff for every root path $\sigma \in \mathrm{RootP}(\varphi)$ and
every $s \in \mathcal{A}^*_{\mathrm{nsr}} \setminus \{\mathit{AgSeq}(\sigma)\}$,
$C^{\mathit{AgSeq}(\sigma)}_{R, w} \cap C^{s}_{R, w} = \varnothing$. -/
def IsWeaklyPrivatized (R : I → SetRel W W) (w : W) {φ : Formula I P}
    (v : DBIView I P φ) : Prop :=
  ∀ σ ∈ rootPaths v, ∀ s : List I, IsNsrSeq s → s ≠ agSeq σ →
    Disjoint (cluster R w (agSeq σ)) (cluster R w s)

/-- Walk accessibility operator $\mathit{WAcc}_{\mathrm{nsr}}(u, R, w)$ (`def:wacc`): the set
of agent-alternating walks starting from $w$ and ending at $u$. -/
def walkAcc (u : W) (R : I → SetRel W W) (w : W) : Set (List (TreeEdge W I)) :=
  { σ ∈ rootWalksNsr R w | walkEnd w σ = u }

end PrivatizationAndTrees

end Papers.arxiv_2406_10010
