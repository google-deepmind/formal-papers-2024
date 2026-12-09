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

public import PaperLib.Logic.Modal.Bisimulation
public import Mathlib.Logic.Equiv.Defs

/-!
# Multimodal Kripke Isomorphisms, Action Structures, and Restricted Product Updates

This module formalizes multimodal Kripke model isomorphisms (`KripkeIso`), action-structure
bisimilarity and $G$-bisimilarity (`IsActionBisimulationBetween`, `ActionBisimilarBetween`,
`ActionGroupBisimilarBetween`), and the restricted modal product update
$\mathcal{M} \otimes \mathcal{U}$ (`ProdUpdateWorld`, `prodUpdateRel`, `prodUpdateVal`,
`prodUpdateFrame`, `prodUpdatePoint`) directly on unbundled relational carriers
$(R : I \to \mathrm{SetRel}\, W\, W, V : P \to \mathcal{P}(W))$ and
$(Q : I \to \mathrm{SetRel}\, E\, E, \mathrm{pre} : E \to \mathrm{Formula}\, I\, P)$ as well as
`MultiModal.KripkeFrame`. It proves bisimilarity invariance of Kripke model isomorphisms and
preservation of both bisimilarity and $G$-bisimilarity under product updates.

## Main declarations

- `MultiModal.KripkeIso`: Kripke model isomorphism between relational Kripke structures
  $(R_1, V_1)$ and $(R_2, V_2)$, with bisimulation graph and satisfaction invariance.
- `MultiModal.IsActionBisimulationBetween`, `MultiModal.ActionBisimilarBetween`,
  `MultiModal.ActionGroupBisimilarBetween`: bisimilarity and $G$-bisimilarity for relational
  action structures $(Q : I \to \mathrm{SetRel}\, E\, E,
  \mathrm{pre} : E \to \mathrm{Formula}\, I\, P)$.
- `MultiModal.ProdUpdateWorld`, `MultiModal.prodUpdateRel`, `MultiModal.prodUpdateVal`,
  `MultiModal.prodUpdateFrame`, `MultiModal.prodUpdatePoint`: restricted modal product update
  $\mathcal{M} \otimes \mathcal{U}$.
- `MultiModal.prodUpdate_bisimilarBetween`, `MultiModal.prodUpdate_groupBisimilarBetween`:
  preservation of bisimilarity and $G$-bisimilarity under product updates.
-/

@[expose] public section

universe u v w w₁ w₂ w₃ e e₁ e₂ e₃

namespace MultiModal

section KripkeIsos

/-- An isomorphism between multimodal relational Kripke structures `(R₁, V₁)` on `W₁` and
`(R₂, V₂)` on `W₂`: a bijection `W₁ ≃ W₂` preserving and reflecting accessibility relations
and atomic valuations. -/
structure KripkeIso {I : Type u} {P : Type v} {W₁ : Type w₁} {W₂ : Type w₂}
    (R₁ : I → SetRel W₁ W₁) (V₁ : P → Set W₁) (R₂ : I → SetRel W₂ W₂) (V₂ : P → Set W₂) where
  /-- Underlying bijection between world carriers. -/
  toEquiv : W₁ ≃ W₂
  /-- Preservation and reflection of accessibility relations. -/
  map_rel' : ∀ (i : I) (w v : W₁), (toEquiv w, toEquiv v) ∈ R₂ i ↔ (w, v) ∈ R₁ i
  /-- Preservation and reflection of atomic valuations. -/
  map_val' : ∀ (p : P) (w : W₁), toEquiv w ∈ V₂ p ↔ w ∈ V₁ p

namespace KripkeIso

variable {I : Type u} {P : Type v}
  {W : Type*} {W₁ : Type w₁} {W₂ : Type w₂} {W₃ : Type w₃}
  {R : I → SetRel W W} {V : P → Set W}
  {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
  {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂}
  {R₃ : I → SetRel W₃ W₃} {V₃ : P → Set W₃}

/-- Identity Kripke model isomorphism. -/
def refl (R : I → SetRel W W) (V : P → Set W) : KripkeIso R V R V where
  toEquiv := Equiv.refl W
  map_rel' := fun _ _ _ ↦ Iff.rfl
  map_val' := fun _ _ ↦ Iff.rfl

/-- Inverse of a Kripke model isomorphism. -/
def symm (e : KripkeIso R₁ V₁ R₂ V₂) : KripkeIso R₂ V₂ R₁ V₁ where
  toEquiv := e.toEquiv.symm
  map_rel' := fun i w v ↦ by
    simpa only [Equiv.apply_symm_apply] using (e.map_rel' i (e.toEquiv.symm w)
      (e.toEquiv.symm v)).symm
  map_val' := fun p w ↦ by
    simpa only [Equiv.apply_symm_apply] using (e.map_val' p (e.toEquiv.symm w)).symm

/-- Composition of Kripke model isomorphisms. -/
def trans (e₁₂ : KripkeIso R₁ V₁ R₂ V₂) (e₂₃ : KripkeIso R₂ V₂ R₃ V₃) :
    KripkeIso R₁ V₁ R₃ V₃ where
  toEquiv := e₁₂.toEquiv.trans e₂₃.toEquiv
  map_rel' := fun i w v ↦ (e₂₃.map_rel' i _ _).trans (e₁₂.map_rel' i w v)
  map_val' := fun p w ↦ (e₂₃.map_val' p _).trans (e₁₂.map_val' p w)

/-- The graph of a Kripke model isomorphism is a multimodal bisimulation. -/
theorem isBisimulationBetween_graph (e : KripkeIso R₁ V₁ R₂ V₂) :
    IsBisimulationBetween R₁ V₁ R₂ V₂ {q : W₁ × W₂ | q.2 = e.toEquiv q.1} := by
  rintro w₁ w₂ (rfl : w₂ = e.toEquiv w₁)
  refine ⟨fun p ↦ (e.map_val' p w₁).symm,
    fun i w₁' hw₁ ↦ ⟨e.toEquiv w₁', (e.map_rel' i w₁ w₁').mpr hw₁, rfl⟩,
    fun i w₂' hw₂ ↦ ⟨e.toEquiv.symm w₂', ?_, (Equiv.apply_symm_apply e.toEquiv w₂').symm⟩⟩
  rw [← e.map_rel' i w₁ (e.toEquiv.symm w₂'), Equiv.apply_symm_apply]
  exact hw₂

/-- Isomorphic Kripke structures are bisimilar at corresponding worlds. -/
theorem bisimilarBetween (e : KripkeIso R₁ V₁ R₂ V₂) (w : W₁) :
    BisimilarBetween R₁ V₁ w R₂ V₂ (e.toEquiv w) :=
  ⟨_, e.isBisimulationBetween_graph, rfl⟩

/-- Kripke model isomorphisms preserve and reflect satisfaction of all multimodal formulas. -/
theorem satisfies_iff (e : KripkeIso R₁ V₁ R₂ V₂) (w : W₁) (φ : Formula I P) :
    φ.KripkeSatisfies R₁ V₁ w ↔ φ.KripkeSatisfies R₂ V₂ (e.toEquiv w) :=
  (e.bisimilarBetween w).modalEquiv φ

end KripkeIso

end KripkeIsos

section ActionStructuresAndProductUpdate

variable {I : Type u} {P : Type v}
  {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}
  {E : Type e} {E₁ : Type e₁} {E₂ : Type e₂} {E₃ : Type e₃}

/-- A binary relation `B : SetRel E₁ E₂` is an *action-model bisimulation* between relational
action structures `(Q₁, pre₁)` and `(Q₂, pre₂)` if every pair $(\alpha_1, \alpha_2) \in B$
has identical preconditions $\mathrm{pre}_1(\alpha_1) = \mathrm{pre}_2(\alpha_2)$ and satisfies
forth and back for every modality $i \in I$. -/
def IsActionBisimulationBetween (Q₁ : I → SetRel E₁ E₁) (pre₁ : E₁ → Formula I P)
    (Q₂ : I → SetRel E₂ E₂) (pre₂ : E₂ → Formula I P) (B : SetRel E₁ E₂) : Prop :=
  ∀ (α₁ : E₁) (α₂ : E₂), (α₁, α₂) ∈ B →
    pre₁ α₁ = pre₂ α₂ ∧
      (∀ (i : I) (α₁' : E₁), (α₁, α₁') ∈ Q₁ i →
        ∃ α₂' : E₂, (α₂, α₂') ∈ Q₂ i ∧ (α₁', α₂') ∈ B) ∧
      (∀ (i : I) (α₂' : E₂), (α₂, α₂') ∈ Q₂ i →
        ∃ α₁' : E₁, (α₁, α₁') ∈ Q₁ i ∧ (α₁', α₂') ∈ B)

/-- Definitional expansion of `MultiModal.IsActionBisimulationBetween`. -/
lemma isActionBisimulationBetween_def (Q₁ : I → SetRel E₁ E₁) (pre₁ : E₁ → Formula I P)
    (Q₂ : I → SetRel E₂ E₂) (pre₂ : E₂ → Formula I P) (B : SetRel E₁ E₂) :
    IsActionBisimulationBetween Q₁ pre₁ Q₂ pre₂ B =
      (∀ (α₁ : E₁) (α₂ : E₂), (α₁, α₂) ∈ B →
        pre₁ α₁ = pre₂ α₂ ∧
          (∀ (i : I) (α₁' : E₁), (α₁, α₁') ∈ Q₁ i →
            ∃ α₂' : E₂, (α₂, α₂') ∈ Q₂ i ∧ (α₁', α₂') ∈ B) ∧
          (∀ (i : I) (α₂' : E₂), (α₂, α₂') ∈ Q₂ i →
            ∃ α₁' : E₁, (α₁, α₁') ∈ Q₁ i ∧ (α₁', α₂') ∈ B)) :=
  rfl

/-- Unfolding characterization of `MultiModal.IsActionBisimulationBetween`. -/
@[simp, grind =]
theorem isActionBisimulationBetween_iff {Q₁ : I → SetRel E₁ E₁} {pre₁ : E₁ → Formula I P}
    {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P} {B : SetRel E₁ E₂} :
    IsActionBisimulationBetween Q₁ pre₁ Q₂ pre₂ B ↔
      ∀ (α₁ : E₁) (α₂ : E₂), (α₁, α₂) ∈ B →
        pre₁ α₁ = pre₂ α₂ ∧
          (∀ (i : I) (α₁' : E₁), (α₁, α₁') ∈ Q₁ i →
            ∃ α₂' : E₂, (α₂, α₂') ∈ Q₂ i ∧ (α₁', α₂') ∈ B) ∧
          (∀ (i : I) (α₂' : E₂), (α₂, α₂') ∈ Q₂ i →
            ∃ α₁' : E₁, (α₁, α₁') ∈ Q₁ i ∧ (α₁', α₂') ∈ B) :=
  Iff.rfl

/-- Events related by an action-model bisimulation have identical preconditions. -/
lemma IsActionBisimulationBetween.pre_eq {Q₁ : I → SetRel E₁ E₁} {pre₁ : E₁ → Formula I P}
    {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P} {B : SetRel E₁ E₂}
    (hB : IsActionBisimulationBetween Q₁ pre₁ Q₂ pre₂ B) {α₁ : E₁} {α₂ : E₂}
    (h : (α₁, α₂) ∈ B) : pre₁ α₁ = pre₂ α₂ :=
  (hB α₁ α₂ h).1

/-- Forth (zig) condition for an action-model bisimulation. -/
lemma IsActionBisimulationBetween.zig {Q₁ : I → SetRel E₁ E₁} {pre₁ : E₁ → Formula I P}
    {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P} {B : SetRel E₁ E₂}
    (hB : IsActionBisimulationBetween Q₁ pre₁ Q₂ pre₂ B) {α₁ α₁' : E₁} {α₂ : E₂}
    (h : (α₁, α₂) ∈ B) (i : I) (hα₁ : (α₁, α₁') ∈ Q₁ i) :
    ∃ α₂' : E₂, (α₂, α₂') ∈ Q₂ i ∧ (α₁', α₂') ∈ B :=
  (hB α₁ α₂ h).2.1 i α₁' hα₁

/-- Back (zag) condition for an action-model bisimulation. -/
lemma IsActionBisimulationBetween.zag {Q₁ : I → SetRel E₁ E₁} {pre₁ : E₁ → Formula I P}
    {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P} {B : SetRel E₁ E₂}
    (hB : IsActionBisimulationBetween Q₁ pre₁ Q₂ pre₂ B) {α₁ : E₁} {α₂ α₂' : E₂}
    (h : (α₁, α₂) ∈ B) (i : I) (hα₂ : (α₂, α₂') ∈ Q₂ i) :
    ∃ α₁' : E₁, (α₁, α₁') ∈ Q₁ i ∧ (α₁', α₂') ∈ B :=
  (hB α₁ α₂ h).2.2 i α₂' hα₂

/-- The diagonal relation `SetRel.id` is an action-model bisimulation on `(Q, pre)`. -/
theorem isActionBisimulationBetween_id (Q : I → SetRel E E) (pre : E → Formula I P) :
    IsActionBisimulationBetween Q pre Q pre SetRel.id := by
  rintro α β (rfl : α = β)
  exact ⟨rfl, fun i α' h ↦ ⟨α', h, rfl⟩, fun i β' h ↦ ⟨β', h, rfl⟩⟩

/-- Relational inverse of an action-model bisimulation. -/
theorem IsActionBisimulationBetween.inv {Q₁ : I → SetRel E₁ E₁} {pre₁ : E₁ → Formula I P}
    {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P} {B : SetRel E₁ E₂}
    (hB : IsActionBisimulationBetween Q₁ pre₁ Q₂ pre₂ B) :
    IsActionBisimulationBetween Q₂ pre₂ Q₁ pre₁ B.inv := by
  intro α₂ α₁ h
  have h' : (α₁, α₂) ∈ B := h
  refine ⟨(hB.pre_eq h').symm, fun i α₂' hα₂ ↦ ?_, fun i α₁' hα₁ ↦ ?_⟩
  · obtain ⟨α₁', hα₁', hm⟩ := hB.zag h' i hα₂
    exact ⟨α₁', hα₁', hm⟩
  · obtain ⟨α₂', hα₂', hm⟩ := hB.zig h' i hα₁
    exact ⟨α₂', hα₂', hm⟩

/-- Relational composition of action-model bisimulations. -/
theorem IsActionBisimulationBetween.comp {Q₁ : I → SetRel E₁ E₁} {pre₁ : E₁ → Formula I P}
    {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P}
    {Q₃ : I → SetRel E₃ E₃} {pre₃ : E₃ → Formula I P}
    {B₁ : SetRel E₁ E₂} {B₂ : SetRel E₂ E₃}
    (h₁ : IsActionBisimulationBetween Q₁ pre₁ Q₂ pre₂ B₁)
    (h₂ : IsActionBisimulationBetween Q₂ pre₂ Q₃ pre₃ B₂) :
    IsActionBisimulationBetween Q₁ pre₁ Q₃ pre₃ (B₁.comp B₂) := by
  rintro α₁ α₃ ⟨α₂, h₁₂, h₂₃⟩
  refine ⟨(h₁.pre_eq h₁₂).trans (h₂.pre_eq h₂₃), fun i α₁' hα₁ ↦ ?_, fun i α₃' hα₃ ↦ ?_⟩
  · obtain ⟨α₂', hα₂', hm₁₂⟩ := h₁.zig h₁₂ i hα₁
    obtain ⟨α₃', hα₃', hm₂₃⟩ := h₂.zig h₂₃ i hα₂'
    exact ⟨α₃', hα₃', ⟨α₂', hm₁₂, hm₂₃⟩⟩
  · obtain ⟨α₂', hα₂', hm₂₃⟩ := h₂.zag h₂₃ i hα₃
    obtain ⟨α₁', hα₁', hm₁₂⟩ := h₁.zag h₁₂ i hα₂'
    exact ⟨α₁', hα₁', ⟨α₂', hm₁₂, hm₂₃⟩⟩

/-- Two pointed relational action structures `(Q₁, pre₁, α₁)` and `(Q₂, pre₂, α₂)` are
*bisimilar* if $(\alpha_1, \alpha_2) \in B$ for some action-model bisimulation $B$. -/
def ActionBisimilarBetween (Q₁ : I → SetRel E₁ E₁) (pre₁ : E₁ → Formula I P) (α₁ : E₁)
    (Q₂ : I → SetRel E₂ E₂) (pre₂ : E₂ → Formula I P) (α₂ : E₂) : Prop :=
  ∃ B : SetRel E₁ E₂, IsActionBisimulationBetween Q₁ pre₁ Q₂ pre₂ B ∧ (α₁, α₂) ∈ B

/-- Definitional expansion of `MultiModal.ActionBisimilarBetween`. -/
lemma actionBisimilarBetween_def (Q₁ : I → SetRel E₁ E₁) (pre₁ : E₁ → Formula I P) (α₁ : E₁)
    (Q₂ : I → SetRel E₂ E₂) (pre₂ : E₂ → Formula I P) (α₂ : E₂) :
    ActionBisimilarBetween Q₁ pre₁ α₁ Q₂ pre₂ α₂ =
      (∃ B : SetRel E₁ E₂, IsActionBisimulationBetween Q₁ pre₁ Q₂ pre₂ B ∧ (α₁, α₂) ∈ B) :=
  rfl

/-- Unfolding characterization of `MultiModal.ActionBisimilarBetween`. -/
@[simp, grind =]
theorem actionBisimilarBetween_iff {Q₁ : I → SetRel E₁ E₁} {pre₁ : E₁ → Formula I P} {α₁ : E₁}
    {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P} {α₂ : E₂} :
    ActionBisimilarBetween Q₁ pre₁ α₁ Q₂ pre₂ α₂ ↔
      ∃ B : SetRel E₁ E₂, IsActionBisimulationBetween Q₁ pre₁ Q₂ pre₂ B ∧ (α₁, α₂) ∈ B :=
  Iff.rfl

namespace ActionBisimilarBetween

/-- Reflexivity of `MultiModal.ActionBisimilarBetween`. -/
theorem refl (Q : I → SetRel E E) (pre : E → Formula I P) (α : E) :
    ActionBisimilarBetween Q pre α Q pre α :=
  ⟨SetRel.id, isActionBisimulationBetween_id Q pre, rfl⟩

/-- Symmetry of `MultiModal.ActionBisimilarBetween`. -/
theorem symm {Q₁ : I → SetRel E₁ E₁} {pre₁ : E₁ → Formula I P} {α₁ : E₁}
    {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P} {α₂ : E₂}
    (h : ActionBisimilarBetween Q₁ pre₁ α₁ Q₂ pre₂ α₂) :
    ActionBisimilarBetween Q₂ pre₂ α₂ Q₁ pre₁ α₁ := by
  obtain ⟨B, hB, hα⟩ := h
  exact ⟨B.inv, hB.inv, hα⟩

/-- Transitivity of `MultiModal.ActionBisimilarBetween`. -/
theorem trans {Q₁ : I → SetRel E₁ E₁} {pre₁ : E₁ → Formula I P} {α₁ : E₁}
    {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P} {α₂ : E₂}
    {Q₃ : I → SetRel E₃ E₃} {pre₃ : E₃ → Formula I P} {α₃ : E₃}
    (h₁₂ : ActionBisimilarBetween Q₁ pre₁ α₁ Q₂ pre₂ α₂)
    (h₂₃ : ActionBisimilarBetween Q₂ pre₂ α₂ Q₃ pre₃ α₃) :
    ActionBisimilarBetween Q₁ pre₁ α₁ Q₃ pre₃ α₃ := by
  rcases h₁₂ with ⟨B₁, h₁, hm₁⟩
  rcases h₂₃ with ⟨B₂, h₂, hm₂⟩
  exact ⟨B₁.comp B₂, h₁.comp h₂, ⟨α₂, hm₁, hm₂⟩⟩

/-- Bisimilar pointed action structures have identical preconditions at their points. -/
lemma pre_eq {Q₁ : I → SetRel E₁ E₁} {pre₁ : E₁ → Formula I P} {α₁ : E₁}
    {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P} {α₂ : E₂}
    (h : ActionBisimilarBetween Q₁ pre₁ α₁ Q₂ pre₂ α₂) : pre₁ α₁ = pre₂ α₂ := by
  obtain ⟨B, hB, hα⟩ := h
  exact hB.pre_eq hα

end ActionBisimilarBetween

/-- Two pointed action structures `(Q₁, pre₁, α₁)` and `(Q₂, pre₂, α₂)` are *$G$-bisimilar*
for $G \subseteq I$ if for every $i \in G$, every $i$-successor of $\alpha_1$ has a bisimilar
$i$-successor of $\alpha_2$ and conversely. -/
def ActionGroupBisimilarBetween (G : Set I) (Q₁ : I → SetRel E₁ E₁) (pre₁ : E₁ → Formula I P)
    (α₁ : E₁) (Q₂ : I → SetRel E₂ E₂) (pre₂ : E₂ → Formula I P) (α₂ : E₂) : Prop :=
  ∀ i ∈ G,
    (∀ β₁ : E₁, (α₁, β₁) ∈ Q₁ i →
      ∃ β₂ : E₂, (α₂, β₂) ∈ Q₂ i ∧ ActionBisimilarBetween Q₁ pre₁ β₁ Q₂ pre₂ β₂) ∧
    (∀ β₂ : E₂, (α₂, β₂) ∈ Q₂ i →
      ∃ β₁ : E₁, (α₁, β₁) ∈ Q₁ i ∧ ActionBisimilarBetween Q₁ pre₁ β₁ Q₂ pre₂ β₂)

/-- Definitional expansion of `MultiModal.ActionGroupBisimilarBetween`. -/
lemma actionGroupBisimilarBetween_def (G : Set I) (Q₁ : I → SetRel E₁ E₁)
    (pre₁ : E₁ → Formula I P) (α₁ : E₁) (Q₂ : I → SetRel E₂ E₂) (pre₂ : E₂ → Formula I P)
    (α₂ : E₂) :
    ActionGroupBisimilarBetween G Q₁ pre₁ α₁ Q₂ pre₂ α₂ =
      (∀ i ∈ G,
        (∀ β₁ : E₁, (α₁, β₁) ∈ Q₁ i →
          ∃ β₂ : E₂, (α₂, β₂) ∈ Q₂ i ∧ ActionBisimilarBetween Q₁ pre₁ β₁ Q₂ pre₂ β₂) ∧
        (∀ β₂ : E₂, (α₂, β₂) ∈ Q₂ i →
          ∃ β₁ : E₁, (α₁, β₁) ∈ Q₁ i ∧ ActionBisimilarBetween Q₁ pre₁ β₁ Q₂ pre₂ β₂)) :=
  rfl

/-- Unfolding characterization of `MultiModal.ActionGroupBisimilarBetween`. -/
@[simp, grind =]
theorem actionGroupBisimilarBetween_iff {G : Set I} {Q₁ : I → SetRel E₁ E₁}
    {pre₁ : E₁ → Formula I P} {α₁ : E₁} {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P}
    {α₂ : E₂} :
    ActionGroupBisimilarBetween G Q₁ pre₁ α₁ Q₂ pre₂ α₂ ↔
      ∀ i ∈ G,
        (∀ β₁ : E₁, (α₁, β₁) ∈ Q₁ i →
          ∃ β₂ : E₂, (α₂, β₂) ∈ Q₂ i ∧ ActionBisimilarBetween Q₁ pre₁ β₁ Q₂ pre₂ β₂) ∧
        (∀ β₂ : E₂, (α₂, β₂) ∈ Q₂ i →
          ∃ β₁ : E₁, (α₁, β₁) ∈ Q₁ i ∧ ActionBisimilarBetween Q₁ pre₁ β₁ Q₂ pre₂ β₂) :=
  Iff.rfl

namespace ActionGroupBisimilarBetween

/-- Reflexivity of `MultiModal.ActionGroupBisimilarBetween`. -/
theorem refl (G : Set I) (Q : I → SetRel E E) (pre : E → Formula I P) (α : E) :
    ActionGroupBisimilarBetween G Q pre α Q pre α :=
  fun _ _ ↦ ⟨fun β h ↦ ⟨β, h, ActionBisimilarBetween.refl Q pre β⟩,
    fun β h ↦ ⟨β, h, ActionBisimilarBetween.refl Q pre β⟩⟩

/-- Symmetry of `MultiModal.ActionGroupBisimilarBetween`. -/
theorem symm {G : Set I} {Q₁ : I → SetRel E₁ E₁} {pre₁ : E₁ → Formula I P} {α₁ : E₁}
    {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P} {α₂ : E₂}
    (h : ActionGroupBisimilarBetween G Q₁ pre₁ α₁ Q₂ pre₂ α₂) :
    ActionGroupBisimilarBetween G Q₂ pre₂ α₂ Q₁ pre₁ α₁ := by
  intro i hi
  refine ⟨fun β₂ hβ₂ ↦ ?_, fun β₁ hβ₁ ↦ ?_⟩
  · obtain ⟨β₁, hβ₁, hb⟩ := (h i hi).2 β₂ hβ₂
    exact ⟨β₁, hβ₁, hb.symm⟩
  · obtain ⟨β₂, hβ₂, hb⟩ := (h i hi).1 β₁ hβ₁
    exact ⟨β₂, hβ₂, hb.symm⟩

/-- Transitivity of `MultiModal.ActionGroupBisimilarBetween`. -/
theorem trans {G : Set I}
    {Q₁ : I → SetRel E₁ E₁} {pre₁ : E₁ → Formula I P} {α₁ : E₁}
    {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P} {α₂ : E₂}
    {Q₃ : I → SetRel E₃ E₃} {pre₃ : E₃ → Formula I P} {α₃ : E₃}
    (h₁₂ : ActionGroupBisimilarBetween G Q₁ pre₁ α₁ Q₂ pre₂ α₂)
    (h₂₃ : ActionGroupBisimilarBetween G Q₂ pre₂ α₂ Q₃ pre₃ α₃) :
    ActionGroupBisimilarBetween G Q₁ pre₁ α₁ Q₃ pre₃ α₃ := by
  intro i hi
  refine ⟨fun β₁ hβ₁ ↦ ?_, fun β₃ hβ₃ ↦ ?_⟩
  · obtain ⟨β₂, hβ₂, hb₁₂⟩ := (h₁₂ i hi).1 β₁ hβ₁
    obtain ⟨β₃, hβ₃, hb₂₃⟩ := (h₂₃ i hi).1 β₂ hβ₂
    exact ⟨β₃, hβ₃, hb₁₂.trans hb₂₃⟩
  · obtain ⟨β₂, hβ₂, hb₂₃⟩ := (h₂₃ i hi).2 β₃ hβ₃
    obtain ⟨β₁, hβ₁, hb₁₂⟩ := (h₁₂ i hi).2 β₂ hβ₂
    exact ⟨β₁, hβ₁, hb₁₂.trans hb₂₃⟩

/-- Full action-model bisimilarity implies $G$-bisimilarity for every group $G \subseteq I$. -/
theorem of_actionBisimilarBetween (G : Set I)
    {Q₁ : I → SetRel E₁ E₁} {pre₁ : E₁ → Formula I P} {α₁ : E₁}
    {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P} {α₂ : E₂}
    (h : ActionBisimilarBetween Q₁ pre₁ α₁ Q₂ pre₂ α₂) :
    ActionGroupBisimilarBetween G Q₁ pre₁ α₁ Q₂ pre₂ α₂ := by
  obtain ⟨B, hB, hα⟩ := h
  intro i _
  refine ⟨fun β₁ hβ₁ ↦ ?_, fun β₂ hβ₂ ↦ ?_⟩
  · obtain ⟨β₂, hβ₂, hm⟩ := hB.zig hα i hβ₁
    exact ⟨β₂, hβ₂, ⟨B, hB, hm⟩⟩
  · obtain ⟨β₁, hβ₁, hm⟩ := hB.zag hα i hβ₂
    exact ⟨β₁, hβ₁, ⟨B, hB, hm⟩⟩

/-- Composing full action-model bisimilarity on the left with $G$-bisimilarity. -/
theorem trans_left {G : Set I}
    {Q₁ : I → SetRel E₁ E₁} {pre₁ : E₁ → Formula I P} {α₁ : E₁}
    {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P} {α₂ : E₂}
    {Q₃ : I → SetRel E₃ E₃} {pre₃ : E₃ → Formula I P} {α₃ : E₃}
    (h₁₂ : ActionBisimilarBetween Q₁ pre₁ α₁ Q₂ pre₂ α₂)
    (h₂₃ : ActionGroupBisimilarBetween G Q₂ pre₂ α₂ Q₃ pre₃ α₃) :
    ActionGroupBisimilarBetween G Q₁ pre₁ α₁ Q₃ pre₃ α₃ :=
  (ActionGroupBisimilarBetween.of_actionBisimilarBetween G h₁₂).trans h₂₃

/-- Composing $G$-bisimilarity with full action-model bisimilarity on the right. -/
theorem trans_right {G : Set I}
    {Q₁ : I → SetRel E₁ E₁} {pre₁ : E₁ → Formula I P} {α₁ : E₁}
    {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P} {α₂ : E₂}
    {Q₃ : I → SetRel E₃ E₃} {pre₃ : E₃ → Formula I P} {α₃ : E₃}
    (h₁₂ : ActionGroupBisimilarBetween G Q₁ pre₁ α₁ Q₂ pre₂ α₂)
    (h₂₃ : ActionBisimilarBetween Q₂ pre₂ α₂ Q₃ pre₃ α₃) :
    ActionGroupBisimilarBetween G Q₁ pre₁ α₁ Q₃ pre₃ α₃ :=
  h₁₂.trans (ActionGroupBisimilarBetween.of_actionBisimilarBetween G h₂₃)

end ActionGroupBisimilarBetween

/-- Domain of the restricted modal product update $\mathcal{M} \otimes \mathcal{U}$: pairs
$(v, \beta) \in W \times E$ such that $(R, V), v \models \mathrm{pre}(\beta)$. -/
def ProdUpdateWorld (R : I → SetRel W W) (V : P → Set W) (pre : E → Formula I P) :
    Type (max w e) :=
  { x : W × E // (pre x.2).KripkeSatisfies R V x.1 }

/-- Accessibility relation $R'_i$ on the restricted modal product update
$\mathcal{M} \otimes \mathcal{U}$. -/
def prodUpdateRel (R : I → SetRel W W) (V : P → Set W)
    (Q : I → SetRel E E) (pre : E → Formula I P) (i : I) :
    SetRel (ProdUpdateWorld R V pre) (ProdUpdateWorld R V pre) :=
  { q : ProdUpdateWorld R V pre × ProdUpdateWorld R V pre |
      (q.1.1.1, q.2.1.1) ∈ R i ∧ (q.1.1.2, q.2.1.2) ∈ Q i }

/-- Atomic valuation $V'(p)$ on the restricted modal product update
$\mathcal{M} \otimes \mathcal{U}$. -/
def prodUpdateVal (R : I → SetRel W W) (V : P → Set W) (pre : E → Formula I P) (p : P) :
    Set (ProdUpdateWorld R V pre) :=
  { x : ProdUpdateWorld R V pre | x.1.1 ∈ V p }

/-- Bundled Kripke frame of the restricted modal product update $\mathcal{M} \otimes \mathcal{U}$,
witnessed nonempty at $(w, \alpha)$ when $(R, V), w \models \mathrm{pre}(\alpha)$. -/
def prodUpdateFrame (R : I → SetRel W W) (V : P → Set W) (Q : I → SetRel E E)
    (pre : E → Formula I P) (w : W) (α : E) (hw : (pre α).KripkeSatisfies R V w) :
    KripkeFrame.{u, max w e} I where
  World := ProdUpdateWorld R V pre
  nonempty := ⟨⟨(w, α), hw⟩⟩
  rel := prodUpdateRel R V Q pre

/-- Distinguished world $(w, \alpha)$ in the restricted modal product update
$\mathcal{M} \otimes \mathcal{U}$. -/
def prodUpdatePoint {R : I → SetRel W W} {V : P → Set W} {pre : E → Formula I P}
    (w : W) (α : E) (hw : (pre α).KripkeSatisfies R V w) :
    ProdUpdateWorld R V pre :=
  ⟨(w, α), hw⟩

@[simp, grind =]
theorem mem_prodUpdateRel_iff {R : I → SetRel W W} {V : P → Set W}
    {Q : I → SetRel E E} {pre : E → Formula I P} {i : I}
    {x y : ProdUpdateWorld R V pre} :
    (x, y) ∈ prodUpdateRel R V Q pre i ↔
      (x.1.1, y.1.1) ∈ R i ∧ (x.1.2, y.1.2) ∈ Q i :=
  Iff.rfl

@[simp, grind =]
theorem mem_prodUpdateVal_iff {R : I → SetRel W W} {V : P → Set W}
    {pre : E → Formula I P} {p : P} {x : ProdUpdateWorld R V pre} :
    x ∈ prodUpdateVal R V pre p ↔ x.1.1 ∈ V p :=
  Iff.rfl

/-- Atomic satisfaction in the product update coincides with atomic satisfaction in the base
model. -/
theorem prodUpdate_satisfies_var {R : I → SetRel W W} {V : P → Set W}
    {Q : I → SetRel E E} {pre : E → Formula I P}
    (x : ProdUpdateWorld R V pre) (p : P) :
    (Formula.var p).KripkeSatisfies (prodUpdateRel R V Q pre) (prodUpdateVal R V pre) x ↔
      (Formula.var p).KripkeSatisfies R V x.1.1 :=
  Iff.rfl

/-- Restricted modal product updates preserve bisimilarity: if $(M_1, w_1) \leftrightarroweq
(M_2, w_2)$ and $(U_1, \alpha_1) \leftrightarroweq (U_2, \alpha_2)$ with
$(M_1, w_1) \models \mathrm{pre}_1(\alpha_1)$, then $(M_2, w_2) \models \mathrm{pre}_2(\alpha_2)$
and the product updates at $(w_1, \alpha_1)$ and $(w_2, \alpha_2)$ are bisimilar. -/
theorem prodUpdate_bisimilarBetween
    {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂}
    {Q₁ : I → SetRel E₁ E₁} {pre₁ : E₁ → Formula I P}
    {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P}
    {w₁ : W₁} {w₂ : W₂} {α₁ : E₁} {α₂ : E₂}
    (hm : BisimilarBetween R₁ V₁ w₁ R₂ V₂ w₂)
    (hu : ActionBisimilarBetween Q₁ pre₁ α₁ Q₂ pre₂ α₂)
    (hw₁ : (pre₁ α₁).KripkeSatisfies R₁ V₁ w₁) :
    ∃ hw₂ : (pre₂ α₂).KripkeSatisfies R₂ V₂ w₂,
      BisimilarBetween
        (prodUpdateRel R₁ V₁ Q₁ pre₁) (prodUpdateVal R₁ V₁ pre₁) (prodUpdatePoint w₁ α₁ hw₁)
        (prodUpdateRel R₂ V₂ Q₂ pre₂) (prodUpdateVal R₂ V₂ pre₂) (prodUpdatePoint w₂ α₂ hw₂) := by
  obtain ⟨Bm, hBm, hwm⟩ := hm
  obtain ⟨Bu, hBu, hαu⟩ := hu
  have hw₂ : (pre₂ α₂).KripkeSatisfies R₂ V₂ w₂ := by
    rw [← hBu.pre_eq hαu]
    exact (hBm.satisfies_iff hwm (pre₁ α₁)).mp hw₁
  refine ⟨hw₂, { q : ProdUpdateWorld R₁ V₁ pre₁ × ProdUpdateWorld R₂ V₂ pre₂ |
      (q.1.1.1, q.2.1.1) ∈ Bm ∧ (q.1.1.2, q.2.1.2) ∈ Bu }, ?_, ⟨hwm, hαu⟩⟩
  rintro ⟨⟨v₁, β₁⟩, hv₁⟩ ⟨⟨v₂, β₂⟩, hv₂⟩ ⟨hvB, hβB⟩
  refine ⟨fun p ↦ hBm.val_iff hvB p, fun i ⟨⟨u₁, γ₁⟩, hu₁⟩ ⟨hvu₁, hβγ₁⟩ ↦ ?_,
    fun i ⟨⟨u₂, γ₂⟩, hu₂⟩ ⟨hvu₂, hβγ₂⟩ ↦ ?_⟩
  · obtain ⟨u₂, hvu₂, huB⟩ := hBm.zig hvB i hvu₁
    obtain ⟨γ₂, hβγ₂, hγB⟩ := hBu.zig hβB i hβγ₁
    have hu₂_pre : (pre₂ γ₂).KripkeSatisfies R₂ V₂ u₂ := by
      rw [← hBu.pre_eq hγB]
      exact (hBm.satisfies_iff huB (pre₁ γ₁)).mp hu₁
    exact ⟨⟨(u₂, γ₂), hu₂_pre⟩, ⟨hvu₂, hβγ₂⟩, ⟨huB, hγB⟩⟩
  · obtain ⟨u₁, hvu₁, huB⟩ := hBm.zag hvB i hvu₂
    obtain ⟨γ₁, hβγ₁, hγB⟩ := hBu.zag hβB i hβγ₂
    have hu₁_pre : (pre₁ γ₁).KripkeSatisfies R₁ V₁ u₁ := by
      rw [hBu.pre_eq hγB]
      exact (hBm.satisfies_iff huB (pre₂ γ₂)).mpr hu₂
    exact ⟨⟨(u₁, γ₁), hu₁_pre⟩, ⟨hvu₁, hβγ₁⟩, ⟨huB, hγB⟩⟩

/-- Restricted modal product updates preserve $G$-bisimilarity when both pointed updates are
defined: if $(M_1, w_1) \leftrightarroweq_G (M_2, w_2)$ and $(U_1, \alpha_1) \leftrightarroweq_G
(U_2, \alpha_2)$ with $(M_1, w_1) \models \mathrm{pre}_1(\alpha_1)$ and
$(M_2, w_2) \models \mathrm{pre}_2(\alpha_2)$, then the product updates at $(w_1, \alpha_1)$ and
$(w_2, \alpha_2)$ are $G$-bisimilar. -/
theorem prodUpdate_groupBisimilarBetween {G : Set I}
    {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂}
    {Q₁ : I → SetRel E₁ E₁} {pre₁ : E₁ → Formula I P}
    {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P}
    {w₁ : W₁} {w₂ : W₂} {α₁ : E₁} {α₂ : E₂}
    (hm : GroupBisimilarBetween G R₁ V₁ w₁ R₂ V₂ w₂)
    (hu : ActionGroupBisimilarBetween G Q₁ pre₁ α₁ Q₂ pre₂ α₂)
    (hw₁ : (pre₁ α₁).KripkeSatisfies R₁ V₁ w₁)
    (hw₂ : (pre₂ α₂).KripkeSatisfies R₂ V₂ w₂) :
    GroupBisimilarBetween G
      (prodUpdateRel R₁ V₁ Q₁ pre₁) (prodUpdateVal R₁ V₁ pre₁) (prodUpdatePoint w₁ α₁ hw₁)
      (prodUpdateRel R₂ V₂ Q₂ pre₂) (prodUpdateVal R₂ V₂ pre₂) (prodUpdatePoint w₂ α₂ hw₂) := by
  intro i hi
  refine ⟨fun ⟨⟨u₁, β₁⟩, hu₁⟩ ⟨hwu₁, hαβ₁⟩ ↦ ?_, fun ⟨⟨u₂, β₂⟩, hu₂⟩ ⟨hwu₂, hαβ₂⟩ ↦ ?_⟩
  · obtain ⟨u₂, hwu₂, hbm⟩ := hm.zig hi hwu₁
    obtain ⟨β₂, hαβ₂, hbu⟩ := (hu i hi).1 β₁ hαβ₁
    obtain ⟨hu₂', hprod⟩ := prodUpdate_bisimilarBetween hbm hbu hu₁
    exact ⟨⟨(u₂, β₂), hu₂'⟩, ⟨hwu₂, hαβ₂⟩, hprod⟩
  · obtain ⟨u₁, hwu₁, hbm⟩ := hm.zag hi hwu₂
    obtain ⟨β₁, hαβ₁, hbu⟩ := (hu i hi).2 β₂ hαβ₂
    obtain ⟨hu₁', hprod⟩ := prodUpdate_bisimilarBetween hbm.symm hbu.symm hu₂
    exact ⟨⟨(u₁, β₁), hu₁'⟩, ⟨hwu₁, hαβ₁⟩, hprod.symm⟩

end ActionStructuresAndProductUpdate

section NonVacuity

/-- Non-vacuity witness: a nontrivial Kripke model on $\mathbb{Z}$ updated with a two-event
private announcement action structure yields a nontrivial product update preserving bisimilarity
with an equivalent two-world model. -/
theorem exists_nontrivial_prodUpdate_bisimilarBetween :
    ∃ (R₁ : Unit → SetRel ℤ ℤ) (V₁ : ℕ → Set ℤ)
      (R₂ : Unit → SetRel Bool Bool) (V₂ : ℕ → Set Bool)
      (Q : Unit → SetRel Bool Bool) (pre : Bool → Formula Unit ℕ)
      (hw₁ : (pre true).KripkeSatisfies R₁ V₁ 0)
      (hw₂ : (pre true).KripkeSatisfies R₂ V₂ true),
      Nontrivial (ProdUpdateWorld R₁ V₁ pre) ∧
        BisimilarBetween
          (prodUpdateRel R₁ V₁ Q pre) (prodUpdateVal R₁ V₁ pre) (prodUpdatePoint 0 true hw₁)
          (prodUpdateRel R₂ V₂ Q pre) (prodUpdateVal R₂ V₂ pre)
          (prodUpdatePoint true true hw₂) := by
  let R₁ : Unit → SetRel ℤ ℤ := fun _ ↦ Set.univ
  let V₁ : ℕ → Set ℤ := fun _ ↦ {z : ℤ | z % 2 = 0}
  let R₂ : Unit → SetRel Bool Bool := fun _ ↦ Set.univ
  let V₂ : ℕ → Set Bool := fun _ ↦ {true}
  let Q : Unit → SetRel Bool Bool := fun _ ↦ Set.univ
  let pre : Bool → Formula Unit ℕ := fun b ↦ if b then .var 0 else .top
  let B : SetRel ℤ Bool := {q : ℤ × Bool | decide (q.1 % 2 = 0) = q.2}
  have hB : IsBisimulationBetween R₁ V₁ R₂ V₂ B := by
    rintro z b (hzb : decide (z % 2 = 0) = b)
    refine ⟨fun _ ↦ ?_, fun _ z' _ ↦ ⟨decide (z' % 2 = 0), trivial, rfl⟩,
      fun _ b' _ ↦ ⟨if b' then 0 else 1, trivial, ?_⟩⟩
    · simp only [V₁, V₂, Set.mem_ofPred_eq, Set.mem_singleton_iff, ← hzb, decide_eq_true_eq]
    · cases b'
      · change decide ((1 : ℤ) % 2 = 0) = false; decide
      · change decide ((0 : ℤ) % 2 = 0) = true; decide
  have hw₁ : (pre true).KripkeSatisfies R₁ V₁ (0 : ℤ) := by simp [pre, V₁]
  have hw₂' : (pre true).KripkeSatisfies R₁ V₁ (2 : ℤ) := by simp [pre, V₁]
  obtain ⟨hw₂, hbis⟩ := prodUpdate_bisimilarBetween
    (R₁ := R₁) (V₁ := V₁) (R₂ := R₂) (V₂ := V₂) (Q₁ := Q) (pre₁ := pre) (Q₂ := Q) (pre₂ := pre)
    ⟨B, hB, rfl⟩ (ActionBisimilarBetween.refl Q pre true) hw₁
  refine ⟨R₁, V₁, R₂, V₂, Q, pre, hw₁, hw₂, ⟨⟨⟨(0, true), hw₁⟩, ⟨(2, true), hw₂'⟩,
    fun h ↦ by cases h⟩⟩, hbis⟩

end NonVacuity

end MultiModal
