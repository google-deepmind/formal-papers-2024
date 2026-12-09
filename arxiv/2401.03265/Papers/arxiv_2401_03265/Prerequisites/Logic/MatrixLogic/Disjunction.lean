module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Greati, Sérgio Marcelino, Umberto
   Rivieccio, "Finite Hilbert systems for Weak Kleene logics", arXiv:2401.03265,
   https://arxiv.org/abs/2401.03265, DOI: https://doi.org/10.1007/s11225-023-10079-w. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.MatrixLogic.Calculi
public import Mathlib.Data.Finset.Dedup

/-!
# Shoesmith–Smiley Disjunction Lifting and Theorem 5.37

This module formalizes the Shoesmith–Smiley conversion of a finitary $\textsc{Set-Set}$ Hilbert
calculus $\mathsf{R}$ into a single-conclusion ($\textsc{Set-Fmla}$) Hilbert calculus
$\mathsf{R}^C$ whenever the companion logic $\vdash_{\mathsf{R}}$ satisfies the disjunction
property `(disj)` for a binary formula schema $C(\PropA, \PropB)$ (Shoesmith–Smiley 1978,
Theorem 5.37):

1. **Multi-disjunction operators**: `FirstOrder.Language.Term.disjList1` and
   `FirstOrder.Language.Term.disjFin`, together with substitution distributivity and variable
   support bounds.
2. **Disjunction structural schemas and derived lifting rules**: `disjStructuralSchemas C p₁ p₂ p₃`
   and syntactic proofs from `{idem, wkn, comm, assoc}` of right-append congruence laws
   `disj_revAssoc`, `disj_wknOrRight`, `disj_idemOrRight`, `disj_absorbCommRight`,
   `disj_commOrRight`, and `disj_assocOrRight`, yielding interderivability of `disjList1` across
   arbitrary reorderings and syntactic proof-by-cases (`disj_of_disjList1_all`,
   `disj_of_disjFin_all`).
3. **Shoesmith–Smiley Theorem 5.37**: `SetSetRule.disjLift`, `SetSetCalculus.disjLift`,
   preservation of finitariness and finite schemas, syntactic `(disj)` for `R.disjLift`
   (`SetSetCalculus.hasDisjProp_disjLift`), and the full axiomatization theorem
   `setFmlaProvable_disjLift_eq_companion` plus rule-derivation calculus equivalence helpers.

## Main declarations

- `FirstOrder.Language.Term.disjList1`, `FirstOrder.Language.Term.disjFin`,
  `FirstOrder.Language.Term.subst_eqOn`.
- `MatrixLogic.disjStructuralSchemas`, `MatrixLogic.disj_idem`, `MatrixLogic.disj_wkn`,
  `MatrixLogic.disj_comm`, `MatrixLogic.disj_assoc`, `MatrixLogic.disj_revAssoc`,
  `MatrixLogic.disj_wknOrRight`, `MatrixLogic.disj_idemOrRight`, `MatrixLogic.disj_commOrRight`,
  `MatrixLogic.disj_assocOrRight`, `MatrixLogic.disj_disjList1_equiv`.
- `MatrixLogic.SetSetRule.disjLift`, `MatrixLogic.SetSetCalculus.disjLift`,
  `MatrixLogic.SetSetCalculus.disjLift_isFinitary`,
  `MatrixLogic.SetSetCalculus.disjLift_finite_schemas`,
  `MatrixLogic.SetSetCalculus.hasDisjProp_disjLift`,
  `MatrixLogic.setFmlaProvable_disjLift_subset_of_hasDisjProp`,
  `MatrixLogic.setSetCompanion_subset_setFmlaProvable_disjLift`,
  `MatrixLogic.setFmlaProvable_disjLift_eq_companion`,
  `MatrixLogic.setFmlaProvable_mono_of_derivable`,
  `MatrixLogic.setFmlaProvable_eq_of_mutual_derivable`.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language

/-! ### Variable Substitution Coincidence and Finite Disjunctions -/

namespace FirstOrder.Language.Term

section MultiDisjunction

variable {L : Language.{u, v}} {α β : Type*}

/-- Substitution depends only on the values of `σ` on `t.vars`. -/
theorem subst_eqOn {t : L.Term α} {σ₁ σ₂ : α → L.Term β}
    (h : Set.EqOn σ₁ σ₂ t.vars) : t.subst σ₁ = t.subst σ₂ := by
  induction t with
  | var p => exact h (by simp only [vars_var, Set.mem_singleton_iff])
  | func f ts ih =>
    simp only [subst]
    refine congrArg (func f) (funext fun i ↦ ih i ?_)
    intro x hx
    exact h (by simp only [vars_func, Set.mem_iUnion]; exact ⟨i, hx⟩)

/-- Left-associated multi-disjunction over a nonempty list represented as head `a` and tail `l`
relative to a binary connective schema `C : L.Term (Fin 2)`. -/
def disjList1 (C : L.Term (Fin 2)) (a : L.Term α) (l : List (L.Term α)) : L.Term α :=
  l.foldl C.applyBin a

/-- Definitional expansion of `Term.disjList1`. -/
theorem disjList1_def (C : L.Term (Fin 2)) (a : L.Term α) (l : List (L.Term α)) :
    disjList1 C a l = l.foldl C.applyBin a := rfl

/-- Multi-disjunction of a singleton list `[a]` is `a`. -/
@[simp, grind =]
theorem disjList1_nil (C : L.Term (Fin 2)) (a : L.Term α) :
    disjList1 C a [] = a := rfl

/-- Cons step for `disjList1`. -/
@[simp, grind =]
theorem disjList1_cons (C : L.Term (Fin 2)) (a b : L.Term α) (l : List (L.Term α)) :
    disjList1 C a (b :: l) = disjList1 C (C.applyBin a b) l := rfl

/-- Substitution distributes through `disjList1`. -/
@[simp, grind =]
theorem subst_disjList1 (C : L.Term (Fin 2)) (a : L.Term α) (l : List (L.Term α))
    (σ : α → L.Term β) :
    (disjList1 C a l).subst σ = disjList1 C (a.subst σ) (l.map (·.subst σ)) := by
  induction l generalizing a with
  | nil => rfl
  | cons b tl ih =>
    simp only [disjList1_cons, List.map_cons, ih, subst_applyBin]

/-- Variables of `disjList1 C a l` are contained in `a.vars ∪ ⋃ x ∈ l, x.vars`. -/
theorem vars_disjList1_subset (C : L.Term (Fin 2)) (a : L.Term α) (l : List (L.Term α)) :
    (disjList1 C a l).vars ⊆ a.vars ∪ ⋃ x ∈ l, x.vars := by
  induction l generalizing a with
  | nil =>
    simp only [disjList1_nil, List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.union_empty, Set.Subset.rfl]
  | cons b tl ih =>
    refine (ih (C.applyBin a b)).trans ?_
    intro x hx
    simp only [Set.mem_union, List.mem_cons, Set.mem_iUnion, exists_prop] at hx ⊢
    rcases hx with hxab | ⟨y, hy, hxy⟩
    · rcases vars_applyBin_subset C a b hxab with hxa | hxb
      · exact Or.inl hxa
      · exact Or.inr ⟨b, Or.inl rfl, hxb⟩
    · exact Or.inr ⟨y, Or.inr hy, hxy⟩

/-- Helper for `disjFin` converting a proven-nonempty list of terms to a left-nested disjunction. -/
noncomputable def disjListNonempty (C : L.Term (Fin 2)) :
    (l : List (L.Term α)) → l ≠ [] → L.Term α
  | [], h => False.elim (h rfl)
  | hd :: tl, _ => disjList1 C hd tl

theorem disjListNonempty_eq_disjList1 (C : L.Term (Fin 2))
    {l : List (L.Term α)} (hl : l ≠ []) {hd : L.Term α} {tl : List (L.Term α)}
    (heq : l = hd :: tl) :
    disjListNonempty C l hl = disjList1 C hd tl := by
  subst heq
  rfl

/-- Finite disjunction $\bigvee s$ of a nonempty finite set `s : Set (L.Term α)` using the
canonical `hs.toFinset.toList` enumeration. -/
noncomputable def disjFin (C : L.Term (Fin 2)) (s : Set (L.Term α))
    (hs : s.Finite) (hne : s.Nonempty) : L.Term α :=
  disjListNonempty C hs.toFinset.toList fun hnil ↦ by
    obtain ⟨x, hx⟩ := hne
    have hmem : x ∈ hs.toFinset.toList :=
      Finset.mem_toList.mpr (hs.mem_toFinset.mpr hx)
    rw [hnil] at hmem
    exact List.not_mem_nil hmem

/-- Every member of `s` appears in the canonical head-tail decomposition of `disjFin C s hs hne`. -/
theorem exists_disjList1_of_disjFin (C : L.Term (Fin 2)) (s : Set (L.Term α))
    (hs : s.Finite) (hne : s.Nonempty) :
    ∃ hd : L.Term α, ∃ tl : List (L.Term α),
      (∀ φ : L.Term α, φ ∈ hd :: tl ↔ φ ∈ s) ∧
        disjFin C s hs hne = disjList1 C hd tl := by
  cases hxs : hs.toFinset.toList with
  | nil =>
    exfalso
    obtain ⟨x, hx⟩ := hne
    have hmem : x ∈ hs.toFinset.toList := Finset.mem_toList.mpr (hs.mem_toFinset.mpr hx)
    rw [hxs] at hmem
    exact List.not_mem_nil hmem
  | cons hd tl =>
    refine ⟨hd, tl, ?_, ?_⟩
    · intro φ
      rw [← hxs, Finset.mem_toList, hs.mem_toFinset]
    · unfold disjFin
      exact disjListNonempty_eq_disjList1 C _ hxs

/-- Variables of `disjFin C s hs hne` are contained in `⋃ φ ∈ s, φ.vars`. -/
theorem vars_disjFin_subset (C : L.Term (Fin 2)) (s : Set (L.Term α))
    (hs : s.Finite) (hne : s.Nonempty) :
    (disjFin C s hs hne).vars ⊆ ⋃ φ ∈ s, φ.vars := by
  obtain ⟨hd, tl, heqv, heq⟩ := exists_disjList1_of_disjFin C s hs hne
  rw [heq]
  refine (vars_disjList1_subset C hd tl).trans ?_
  intro x hx
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop] at hx ⊢
  rcases hx with hxhd | ⟨y, hy, hxy⟩
  · exact ⟨hd, (heqv hd).mp (List.mem_cons_self), hxhd⟩
  · exact ⟨y, (heqv y).mp (List.mem_cons_of_mem hd hy), hxy⟩

end MultiDisjunction

end FirstOrder.Language.Term

namespace MatrixLogic

/-! ### Mutual Rule Derivability Helpers for Set-Fmla Calculi -/

section MutualDerivability

variable {L : Language.{u, v}} {P : Type w}

/-- If every rule schema of `H₁` is derivable in `H₂`, then every consecution provable in `H₁` is
provable in `H₂`. -/
theorem setFmlaProvable_mono_of_derivable {H₁ H₂ : SetFmlaCalculus L P}
    (hder : ∀ r ∈ H₁.schemas, SetFmlaProvable H₂ r.premises r.conclusion)
    {Γ : Set (L.Term P)} {φ : L.Term P} (hd : SetFmlaProvable H₁ Γ φ) :
    SetFmlaProvable H₂ Γ φ := by
  rw [setFmlaProvable_iff] at hd
  induction hd with
  | hyp h => exact SetFmlaDeriv.refl H₂ h
  | @rule r σ hr _ ih =>
    have hr₂ : SetFmlaProvable H₂ ((fun ψ ↦ ψ.subst σ) '' r.premises) (r.conclusion.subst σ) :=
      SetFmlaDeriv.subst σ (hder r hr)
    refine SetFmlaDeriv.cut hr₂ ?_
    rintro χ ⟨γ, hγ, rfl⟩
    exact ih γ hγ

/-- If two $\textsc{Set-Fmla}$ calculi mutually derive each other's schemas, they induce the exact
same consequence relation. -/
theorem setFmlaProvable_eq_of_mutual_derivable {H₁ H₂ : SetFmlaCalculus L P}
    (h12 : ∀ r ∈ H₁.schemas, SetFmlaProvable H₂ r.premises r.conclusion)
    (h21 : ∀ r ∈ H₂.schemas, SetFmlaProvable H₁ r.premises r.conclusion) :
    SetFmlaProvable H₁ = SetFmlaProvable H₂ := by
  ext Γ φ
  exact ⟨setFmlaProvable_mono_of_derivable h12, setFmlaProvable_mono_of_derivable h21⟩

end MutualDerivability

/-! ### Shoesmith–Smiley Disjunction Structural Rules and Right-Congruence -/

section DisjunctionStructural

variable {L : Language.{u, v}} {P : Type w}

/-- Idempotence rule schema $(p_1 \lor p_1) / p_1$ for `C`. -/
def disjIdemRule (C : L.Term (Fin 2)) (p₁ : P) : SetFmlaRule L P where
  premises := {C.applyBin (Term.var p₁) (Term.var p₁)}
  conclusion := Term.var p₁

/-- Weakening rule schema $p_1 / (p_1 \lor p_2)$ for `C`. -/
def disjWknRule (C : L.Term (Fin 2)) (p₁ p₂ : P) : SetFmlaRule L P where
  premises := {Term.var p₁}
  conclusion := C.applyBin (Term.var p₁) (Term.var p₂)

/-- Commutativity rule schema $(p_1 \lor p_2) / (p_2 \lor p_1)$ for `C`. -/
def disjCommRule (C : L.Term (Fin 2)) (p₁ p₂ : P) : SetFmlaRule L P where
  premises := {C.applyBin (Term.var p₁) (Term.var p₂)}
  conclusion := C.applyBin (Term.var p₂) (Term.var p₁)

/-- Associativity rule schema $(p_1 \lor (p_2 \lor p_3)) / ((p_1 \lor p_2) \lor p_3)$ for `C`. -/
def disjAssocRule (C : L.Term (Fin 2)) (p₁ p₂ p₃ : P) : SetFmlaRule L P where
  premises := {C.applyBin (Term.var p₁) (C.applyBin (Term.var p₂) (Term.var p₃))}
  conclusion := C.applyBin (C.applyBin (Term.var p₁) (Term.var p₂)) (Term.var p₃)

/-- The four Shoesmith–Smiley disjunction structural schemas `{idem, wkn, comm, assoc}` for `C`
over distinct propositional variables `p₁ p₂ p₃ : P`. -/
def disjStructuralSchemas (C : L.Term (Fin 2)) (p₁ p₂ p₃ : P) : Set (SetFmlaRule L P) :=
  {disjIdemRule C p₁, disjWknRule C p₁ p₂, disjCommRule C p₁ p₂, disjAssocRule C p₁ p₂ p₃}

/-- Finiteness of `disjStructuralSchemas`. -/
theorem finite_disjStructuralSchemas (C : L.Term (Fin 2)) (p₁ p₂ p₃ : P) :
    (disjStructuralSchemas C p₁ p₂ p₃).Finite := by
  simp only [disjStructuralSchemas]
  exact ((Set.finite_singleton _).insert _).insert _ |>.insert _

/-- Every schema in `disjStructuralSchemas` has a single premise. -/
theorem disjStructuralSchemas_isFinitary (C : L.Term (Fin 2)) (p₁ p₂ p₃ : P) :
    ∀ r ∈ disjStructuralSchemas C p₁ p₂ p₃, r.IsFinitary := by
  rintro r (rfl | rfl | rfl | rfl) <;> exact Set.finite_singleton _

/-- Derived idempotence `Γ ⊢ C(A, A) → Γ ⊢ A`. -/
theorem disj_idem {H : SetFmlaCalculus L P} {C : L.Term (Fin 2)} {p₁ : P}
    (hr : disjIdemRule C p₁ ∈ H.schemas) {Γ : Set (L.Term P)} {A : L.Term P}
    (h : SetFmlaProvable H Γ (C.applyBin A A)) : SetFmlaProvable H Γ A := by
  let σ : P → L.Term P := fun _ ↦ A
  have hd : SetFmlaProvable H Γ ((disjIdemRule C p₁).conclusion.subst σ) := by
    refine SetFmlaDeriv.rule σ hr ?_
    rintro γ hγ
    rw [disjIdemRule] at hγ
    rcases Set.mem_singleton_iff.mp hγ with rfl
    rw [Term.subst_applyBin]
    exact (setFmlaProvable_iff H Γ (C.applyBin A A)).mp h
  rw [disjIdemRule] at hd
  exact hd

/-- Derived right weakening `Γ ⊢ A → Γ ⊢ C(A, B)`. -/
theorem disj_wkn {H : SetFmlaCalculus L P} {C : L.Term (Fin 2)} {p₁ p₂ : P}
    (h12 : p₁ ≠ p₂) (hr : disjWknRule C p₁ p₂ ∈ H.schemas)
    {Γ : Set (L.Term P)} {A : L.Term P} (B : L.Term P)
    (h : SetFmlaProvable H Γ A) : SetFmlaProvable H Γ (C.applyBin A B) := by
  classical
  let σ : P → L.Term P := fun p ↦ if p = p₁ then A else B
  have hσ1 : σ p₁ = A := by simp only [σ, ↓reduceIte]
  have hσ2 : σ p₂ = B := by simp only [σ, h12.symm, ↓reduceIte]
  have hd : SetFmlaProvable H Γ ((disjWknRule C p₁ p₂).conclusion.subst σ) := by
    refine SetFmlaDeriv.rule σ hr ?_
    rintro γ hγ
    rw [disjWknRule] at hγ
    rcases Set.mem_singleton_iff.mp hγ with rfl
    change SetFmlaProvable H Γ (σ p₁)
    rw [hσ1]
    exact h
  rw [disjWknRule, Term.subst_applyBin] at hd
  change SetFmlaProvable H Γ (C.applyBin (σ p₁) (σ p₂)) at hd
  rw [hσ1, hσ2] at hd
  exact hd

/-- Derived commutativity `Γ ⊢ C(A, B) → Γ ⊢ C(B, A)`. -/
theorem disj_comm {H : SetFmlaCalculus L P} {C : L.Term (Fin 2)} {p₁ p₂ : P}
    (h12 : p₁ ≠ p₂) (hr : disjCommRule C p₁ p₂ ∈ H.schemas)
    {Γ : Set (L.Term P)} {A B : L.Term P}
    (h : SetFmlaProvable H Γ (C.applyBin A B)) : SetFmlaProvable H Γ (C.applyBin B A) := by
  classical
  let σ : P → L.Term P := fun p ↦ if p = p₁ then A else B
  have hσ1 : σ p₁ = A := by simp only [σ, ↓reduceIte]
  have hσ2 : σ p₂ = B := by simp only [σ, h12.symm, ↓reduceIte]
  have hd : SetFmlaProvable H Γ ((disjCommRule C p₁ p₂).conclusion.subst σ) := by
    refine SetFmlaDeriv.rule σ hr ?_
    rintro γ hγ
    rw [disjCommRule] at hγ
    rcases Set.mem_singleton_iff.mp hγ with rfl
    rw [Term.subst_applyBin]
    change SetFmlaProvable H Γ (C.applyBin (σ p₁) (σ p₂))
    rw [hσ1, hσ2]
    exact h
  rw [disjCommRule, Term.subst_applyBin] at hd
  change SetFmlaProvable H Γ (C.applyBin (σ p₂) (σ p₁)) at hd
  rw [hσ1, hσ2] at hd
  exact hd

/-- Derived associativity `Γ ⊢ C(A, C(B, Z)) → Γ ⊢ C(C(A, B), Z)`. -/
theorem disj_assoc {H : SetFmlaCalculus L P} {C : L.Term (Fin 2)} {p₁ p₂ p₃ : P}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hr : disjAssocRule C p₁ p₂ p₃ ∈ H.schemas)
    {Γ : Set (L.Term P)} {A B Z : L.Term P}
    (h : SetFmlaProvable H Γ (C.applyBin A (C.applyBin B Z))) :
    SetFmlaProvable H Γ (C.applyBin (C.applyBin A B) Z) := by
  classical
  let σ : P → L.Term P := fun p ↦ if p = p₁ then A else if p = p₂ then B else Z
  have hσ1 : σ p₁ = A := by simp only [σ, ↓reduceIte]
  have hσ2 : σ p₂ = B := by simp only [σ, h12.symm, ↓reduceIte]
  have hσ3 : σ p₃ = Z := by simp only [σ, h13.symm, h23.symm, ↓reduceIte]
  have hd : SetFmlaProvable H Γ ((disjAssocRule C p₁ p₂ p₃).conclusion.subst σ) := by
    refine SetFmlaDeriv.rule σ hr ?_
    rintro γ hγ
    rw [disjAssocRule] at hγ
    rcases Set.mem_singleton_iff.mp hγ with rfl
    simp only [Term.subst_applyBin]
    change SetFmlaProvable H Γ (C.applyBin (σ p₁) (C.applyBin (σ p₂) (σ p₃)))
    rw [hσ1, hσ2, hσ3]
    exact h
  rw [disjAssocRule] at hd
  simp only [Term.subst_applyBin] at hd
  change SetFmlaProvable H Γ (C.applyBin (C.applyBin (σ p₁) (σ p₂)) (σ p₃)) at hd
  rw [hσ1, hσ2, hσ3] at hd
  exact hd

/-- Derived left weakening `Γ ⊢ B → Γ ⊢ C(A, B)`. -/
theorem disj_wknLeft {H : SetFmlaCalculus L P} {C : L.Term (Fin 2)} {p₁ p₂ p₃ : P}
    (h12 : p₁ ≠ p₂) (hsub : disjStructuralSchemas C p₁ p₂ p₃ ⊆ H.schemas)
    {Γ : Set (L.Term P)} (A : L.Term P) {B : L.Term P}
    (h : SetFmlaProvable H Γ B) : SetFmlaProvable H Γ (C.applyBin A B) :=
  disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl))))
    (disj_wkn h12 (hsub (Or.inr (Or.inl rfl))) A h)

/-- Derived reverse associativity `Γ ⊢ C(C(A, B), Z) → Γ ⊢ C(A, C(B, Z))`. -/
theorem disj_revAssoc {H : SetFmlaCalculus L P} {C : L.Term (Fin 2)} {p₁ p₂ p₃ : P}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hsub : disjStructuralSchemas C p₁ p₂ p₃ ⊆ H.schemas)
    {Γ : Set (L.Term P)} {A B Z : L.Term P}
    (h : SetFmlaProvable H Γ (C.applyBin (C.applyBin A B) Z)) :
    SetFmlaProvable H Γ (C.applyBin A (C.applyBin B Z)) := by
  have hcomm := fun {X Y : L.Term P} ↦
    disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl)))) (Γ := Γ) (A := X) (B := Y)
  have hassoc := fun {X Y W : L.Term P} ↦
    disj_assoc h12 h13 h23 (hsub (Or.inr (Or.inr (Or.inr rfl)))) (Γ := Γ) (A := X) (B := Y) (Z := W)
  exact hcomm (hassoc (hcomm (hassoc (hcomm h))))

/-- Derived right-appended weakening `Γ ⊢ C(A, Z) → Γ ⊢ C(C(A, B), Z)`. -/
theorem disj_wknOrRight {H : SetFmlaCalculus L P} {C : L.Term (Fin 2)} {p₁ p₂ p₃ : P}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hsub : disjStructuralSchemas C p₁ p₂ p₃ ⊆ H.schemas)
    {Γ : Set (L.Term P)} {A Z : L.Term P} (B : L.Term P)
    (h : SetFmlaProvable H Γ (C.applyBin A Z)) :
    SetFmlaProvable H Γ (C.applyBin (C.applyBin A B) Z) := by
  have hcomm := fun {X Y : L.Term P} ↦
    disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl)))) (Γ := Γ) (A := X) (B := Y)
  have hwkn := fun {X : L.Term P} (Y : L.Term P) ↦
    disj_wkn h12 (hsub (Or.inr (Or.inl rfl))) (Γ := Γ) (A := X) Y
  exact hcomm (disj_revAssoc h12 h13 h23 hsub (hwkn B (hcomm h)))

/-- Derived right-appended idempotence `Γ ⊢ C(C(A, A), Z) → Γ ⊢ C(A, Z)`. -/
theorem disj_idemOrRight {H : SetFmlaCalculus L P} {C : L.Term (Fin 2)} {p₁ p₂ p₃ : P}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hsub : disjStructuralSchemas C p₁ p₂ p₃ ⊆ H.schemas)
    {Γ : Set (L.Term P)} {A Z : L.Term P}
    (h : SetFmlaProvable H Γ (C.applyBin (C.applyBin A A) Z)) :
    SetFmlaProvable H Γ (C.applyBin A Z) :=
  disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl))))
    (disj_idem (hsub (Or.inl rfl))
      (disj_assoc h12 h13 h23 (hsub (Or.inr (Or.inr (Or.inr rfl))))
        (disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl))))
          (disj_wkn h12 (hsub (Or.inr (Or.inl rfl))) Z
            (disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl))))
              (disj_assoc h12 h13 h23 (hsub (Or.inr (Or.inr (Or.inr rfl))))
                (disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl)))) h)))))))

/-- Derived absorption lemma `Γ ⊢ C(C(C(B, A), Z), A) → Γ ⊢ C(C(B, A), Z)`. -/
theorem disj_absorbCommRight {H : SetFmlaCalculus L P} {C : L.Term (Fin 2)} {p₁ p₂ p₃ : P}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hsub : disjStructuralSchemas C p₁ p₂ p₃ ⊆ H.schemas)
    {Γ : Set (L.Term P)} {B A Z : L.Term P}
    (h : SetFmlaProvable H Γ (C.applyBin (C.applyBin (C.applyBin B A) Z) A)) :
    SetFmlaProvable H Γ (C.applyBin (C.applyBin B A) Z) :=
  disj_idem (hsub (Or.inl rfl))
    (disj_assoc h12 h13 h23 (hsub (Or.inr (Or.inr (Or.inr rfl))))
      (disj_assoc h12 h13 h23 (hsub (Or.inr (Or.inr (Or.inr rfl))))
        (disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl))))
          (disj_wkn h12 (hsub (Or.inr (Or.inl rfl))) B
            (disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl))))
              (disj_assoc h12 h13 h23 (hsub (Or.inr (Or.inr (Or.inr rfl))))
                (disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl))))
                  (disj_wkn h12 (hsub (Or.inr (Or.inl rfl))) Z h))))))))

/-- Derived right-appended commutativity `Γ ⊢ C(C(A, B), Z) → Γ ⊢ C(C(B, A), Z)`. -/
theorem disj_commOrRight {H : SetFmlaCalculus L P} {C : L.Term (Fin 2)} {p₁ p₂ p₃ : P}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hsub : disjStructuralSchemas C p₁ p₂ p₃ ⊆ H.schemas)
    {Γ : Set (L.Term P)} {A B Z : L.Term P}
    (h : SetFmlaProvable H Γ (C.applyBin (C.applyBin A B) Z)) :
    SetFmlaProvable H Γ (C.applyBin (C.applyBin B A) Z) :=
  disj_absorbCommRight h12 h13 h23 hsub
    (disj_assoc h12 h13 h23 (hsub (Or.inr (Or.inr (Or.inr rfl))))
      (disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl))))
        (disj_revAssoc h12 h13 h23 hsub
          (disj_wkn h12 (hsub (Or.inr (Or.inl rfl))) A
            (disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl))))
              (disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl))))
                (disj_assoc h12 h13 h23 (hsub (Or.inr (Or.inr (Or.inr rfl))))
                  (disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl)))) h))))))))

/-- Derived right-appended associativity
`Γ ⊢ C(C(A, C(B, D)), Z) → Γ ⊢ C(C(C(A, B), D), Z)`. -/
theorem disj_assocOrRight {H : SetFmlaCalculus L P} {C : L.Term (Fin 2)} {p₁ p₂ p₃ : P}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hsub : disjStructuralSchemas C p₁ p₂ p₃ ⊆ H.schemas)
    {Γ : Set (L.Term P)} {A B D Z : L.Term P}
    (h : SetFmlaProvable H Γ (C.applyBin (C.applyBin A (C.applyBin B D)) Z)) :
    SetFmlaProvable H Γ (C.applyBin (C.applyBin (C.applyBin A B) D) Z) := by
  have h1 : SetFmlaProvable H Γ
      (C.applyBin (C.applyBin (C.applyBin (C.applyBin A B) D) Z) A) :=
    disj_assoc h12 h13 h23 (hsub (Or.inr (Or.inr (Or.inr rfl))))
      (disj_assoc h12 h13 h23 (hsub (Or.inr (Or.inr (Or.inr rfl))))
        (disj_commOrRight h12 h13 h23 hsub
          (disj_wknOrRight h12 h13 h23 hsub A
            (disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl))))
              (disj_assoc h12 h13 h23 (hsub (Or.inr (Or.inr (Or.inr rfl))))
                (disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl))))
                  (disj_assoc h12 h13 h23 (hsub (Or.inr (Or.inr (Or.inr rfl))))
                    (disj_assoc h12 h13 h23 (hsub (Or.inr (Or.inr (Or.inr rfl))))
                      (disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl)))) h)))))))))
  exact disj_idem (hsub (Or.inl rfl))
    (disj_assoc h12 h13 h23 (hsub (Or.inr (Or.inr (Or.inr rfl))))
      (disj_wknOrRight h12 h13 h23 hsub D
        (disj_commOrRight h12 h13 h23 hsub
          (disj_assoc h12 h13 h23 (hsub (Or.inr (Or.inr (Or.inr rfl))))
            (disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl))))
              (disj_wkn h12 (hsub (Or.inr (Or.inl rfl))) B
                (disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl))))
                  (disj_assoc h12 h13 h23 (hsub (Or.inr (Or.inr (Or.inr rfl))))
                    (disj_comm h12 (hsub (Or.inr (Or.inr (Or.inl rfl))))
                      (disj_wkn h12 (hsub (Or.inr (Or.inl rfl))) Z h1))))))))))

/-- Introducing any member of `a :: l` into `Term.disjList1 C a l`. -/
theorem disj_wkn_disjList1 {H : SetFmlaCalculus L P} {C : L.Term (Fin 2)} {p₁ p₂ p₃ : P}
    (h12 : p₁ ≠ p₂) (hsub : disjStructuralSchemas C p₁ p₂ p₃ ⊆ H.schemas)
    {Γ : Set (L.Term P)} {a : L.Term P} {l : List (L.Term P)} {φ : L.Term P}
    (hmem : φ ∈ a :: l) (hφ : SetFmlaProvable H Γ φ) :
    SetFmlaProvable H Γ (Term.disjList1 C a l) := by
  induction l generalizing a φ with
  | nil =>
    rw [List.mem_singleton] at hmem
    subst hmem
    exact hφ
  | cons b tl ih =>
    rw [Term.disjList1_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ih (a := C.applyBin φ b) (φ := C.applyBin φ b) List.mem_cons_self
        (disj_wkn h12 (hsub (Or.inr (Or.inl rfl))) b hφ)
    · rcases List.mem_cons.mp hmem' with rfl | htl
      · exact ih (a := C.applyBin a φ) (φ := C.applyBin a φ) List.mem_cons_self
          (disj_wknLeft h12 hsub a hφ)
      · exact ih (List.mem_cons_of_mem _ htl) hφ

end DisjunctionStructural

/-! ### Disjunction Lifting of Set-Set Calculi and Shoesmith–Smiley Theorem 5.37 -/

section DisjunctionLifting

variable {L : Language.{u, v}} {P : Type w}

/-- Disjunction lifting `r^C` of a $\textsc{Set-Set}$ rule schema `r` relative to binary
connective `C` and fresh variable `p₀ : P` (Shoesmith–Smiley 1978, Theorem 5.37). -/
noncomputable def SetSetRule.disjLift (C : L.Term (Fin 2)) (p₀ : P) (r : SetSetRule L P) :
    SetFmlaRule L P := by
  classical
  exact if hsing : r.premises = ∅ ∧ ∃ δ, r.conclusions = {δ} then
    { premises := ∅, conclusion := Classical.choose hsing.2 }
  else if hfin : r.conclusions.Finite ∧ r.conclusions.Nonempty then
    { premises := (fun γ ↦ C.applyBin γ (Term.var p₀)) '' r.premises
      conclusion := C.applyBin (Term.disjFin C r.conclusions hfin.1 hfin.2) (Term.var p₀) }
  else
    { premises := (fun γ ↦ C.applyBin γ (Term.var p₀)) '' r.premises
      conclusion := Term.var p₀ }

/-- Characterization of `SetSetRule.disjLift` on empty-premise singleton-conclusion rules. -/
theorem SetSetRule.disjLift_of_empty_singleton (C : L.Term (Fin 2)) (p₀ : P)
    {r : SetSetRule L P} (hpre : r.premises = ∅) {δ : L.Term P} (hconc : r.conclusions = {δ}) :
    r.disjLift C p₀ = ⟨∅, δ⟩ := by
  classical
  have hsing : r.premises = ∅ ∧ ∃ χ, r.conclusions = {χ} := ⟨hpre, δ, hconc⟩
  have heq : Classical.choose hsing.2 = δ := by
    have hsp : r.conclusions = {Classical.choose hsing.2} := Classical.choose_spec hsing.2
    have hsp' : ({δ} : Set (L.Term P)) = {Classical.choose hsing.2} := hconc.symm.trans hsp
    exact (Set.singleton_eq_singleton_iff.mp hsp').symm
  dsimp only [SetSetRule.disjLift]
  split_ifs
  rw [heq]

/-- Characterization of `SetSetRule.disjLift` on discontinuation (`conclusions = ∅`) rules. -/
theorem SetSetRule.disjLift_of_empty_conclusions (C : L.Term (Fin 2)) (p₀ : P)
    {r : SetSetRule L P} (hconc : r.conclusions = ∅) :
    r.disjLift C p₀ = ⟨(fun γ ↦ C.applyBin γ (Term.var p₀)) '' r.premises, Term.var p₀⟩ := by
  classical
  dsimp only [SetSetRule.disjLift]
  split_ifs with h1 h2
  · rcases h1.2 with ⟨δ, hδ⟩
    rw [hconc] at hδ
    exact False.elim (Set.singleton_ne_empty δ hδ.symm)
  · obtain ⟨x, hx⟩ := h2.2
    rw [hconc] at hx
    exact False.elim (Set.notMem_empty x hx)
  · rfl

/-- Characterization of `SetSetRule.disjLift` on general nonempty finite-conclusion rules. -/
theorem SetSetRule.disjLift_of_nonempty (C : L.Term (Fin 2)) (p₀ : P)
    {r : SetSetRule L P} (hn : ¬ (r.premises = ∅ ∧ ∃ δ, r.conclusions = {δ}))
    (hfin : r.conclusions.Finite) (hne : r.conclusions.Nonempty) :
    r.disjLift C p₀ =
      ⟨(fun γ ↦ C.applyBin γ (Term.var p₀)) '' r.premises,
        C.applyBin (Term.disjFin C r.conclusions hfin hne) (Term.var p₀)⟩ := by
  classical
  dsimp only [SetSetRule.disjLift]
  split_ifs with h2
  · rfl
  · exact False.elim (h2 ⟨hfin, hne⟩)

/-- The Shoesmith–Smiley disjunction-lifted $\textsc{Set-Fmla}$ calculus
`R.disjLift C p₀ p₁ p₂ p₃` generated by the four disjunction structural rules on distinct
`p₁ p₂ p₃` together with `r.disjLift C p₀` for `r ∈ R.schemas`. -/
noncomputable def SetSetCalculus.disjLift (R : SetSetCalculus L P) (C : L.Term (Fin 2))
    (p₀ p₁ p₂ p₃ : P) : SetFmlaCalculus L P where
  schemas := disjStructuralSchemas C p₁ p₂ p₃ ∪ (SetSetRule.disjLift C p₀ '' R.schemas)

/-- Disjunction lifting preserves finitariness of rules. -/
theorem SetSetCalculus.disjLift_isFinitary {R : SetSetCalculus L P} (hfin : R.IsFinitary)
    (C : L.Term (Fin 2)) (p₀ p₁ p₂ p₃ : P) :
    (R.disjLift C p₀ p₁ p₂ p₃).IsFinitary := by
  classical
  rintro s (hs | ⟨r, hr, rfl⟩)
  · exact disjStructuralSchemas_isFinitary C p₁ p₂ p₃ s hs
  · rw [SetFmlaRule.isFinitary_iff]
    dsimp only [SetSetRule.disjLift]
    split_ifs
    · exact Set.finite_empty
    · exact (hfin r hr).1.image _
    · exact (hfin r hr).1.image _

/-- Disjunction lifting preserves finite schema sets. -/
theorem SetSetCalculus.disjLift_finite_schemas {R : SetSetCalculus L P} (hfin : R.schemas.Finite)
    (C : L.Term (Fin 2)) (p₀ p₁ p₂ p₃ : P) :
    (R.disjLift C p₀ p₁ p₂ p₃).schemas.Finite :=
  (finite_disjStructuralSchemas C p₁ p₂ p₃).union (hfin.image _)

/-- Right-append invariance for `SetFmlaProvable (R.disjLift C p₀ p₁ p₂ p₃)`:
if `Γ ⊢ φ` and `p₀` does not occur in any schema of `R`, then `(· ∨ Z) '' Γ ⊢ φ ∨ Z`. -/
theorem SetSetCalculus.disjLift_append_right {R : SetSetCalculus L P}
    (hfin : R.IsFinitary) {C : L.Term (Fin 2)} {p₀ p₁ p₂ p₃ : P}
    (hp₀ : ∀ r ∈ R.schemas, ∀ φ ∈ r.premises ∪ r.conclusions, p₀ ∉ φ.vars)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    {Γ : Set (L.Term P)} {φ : L.Term P} (Z : L.Term P)
    (hd : SetFmlaProvable (R.disjLift C p₀ p₁ p₂ p₃) Γ φ) :
    SetFmlaProvable (R.disjLift C p₀ p₁ p₂ p₃) ((fun ψ ↦ C.applyBin ψ Z) '' Γ)
      (C.applyBin φ Z) := by
  classical
  let H := R.disjLift C p₀ p₁ p₂ p₃
  have hsub : disjStructuralSchemas C p₁ p₂ p₃ ⊆ H.schemas := Set.subset_union_left
  rw [setFmlaProvable_iff] at hd
  induction hd with
  | hyp h => exact SetFmlaDeriv.refl H ⟨_, h, rfl⟩
  | @rule s σ hs _ ih =>
    rcases hs with hs_struct | ⟨r, hr, rfl⟩
    · rcases hs_struct with rfl | rfl | rfl | rfl
      · have hpre := ih (C.applyBin (Term.var p₁) (Term.var p₁)) (Set.mem_singleton _)
        rw [Term.subst_applyBin] at hpre
        exact disj_idemOrRight h12 h13 h23 hsub hpre
      · have hpre := ih (Term.var p₁) (Set.mem_singleton _)
        rw [disjWknRule, Term.subst_applyBin]
        exact disj_wknOrRight h12 h13 h23 hsub _ hpre
      · have hpre := ih (C.applyBin (Term.var p₁) (Term.var p₂)) (Set.mem_singleton _)
        rw [Term.subst_applyBin] at hpre
        rw [disjCommRule, Term.subst_applyBin]
        exact disj_commOrRight h12 h13 h23 hsub hpre
      · have hpre := ih
          (C.applyBin (Term.var p₁) (C.applyBin (Term.var p₂) (Term.var p₃)))
          (Set.mem_singleton _)
        rw [Term.subst_applyBin, Term.subst_applyBin] at hpre
        rw [disjAssocRule, Term.subst_applyBin, Term.subst_applyBin]
        exact disj_assocOrRight h12 h13 h23 hsub hpre
    · let σ' : P → L.Term P := fun p ↦ if p = p₀ then C.applyBin (σ p₀) Z else σ p
      have hσ'_p₀ : σ' p₀ = C.applyBin (σ p₀) Z := by simp only [σ', ↓reduceIte]
      have hσ'_eq : ∀ χ : L.Term P, p₀ ∉ χ.vars → χ.subst σ' = χ.subst σ := fun χ hχ ↦
        Term.subst_eqOn fun p hp ↦ by
          have hne : p ≠ p₀ := fun heq ↦ hχ (heq ▸ hp)
          simp only [σ', hne, ↓reduceIte]
      by_cases hsing : r.premises = ∅ ∧ ∃ δ, r.conclusions = {δ}
      · rcases hsing with ⟨hpre, δ, hconc⟩
        have hrule : SetFmlaProvable H ((fun ψ ↦ C.applyBin ψ Z) '' Γ)
            ((SetSetRule.disjLift C p₀ r).conclusion.subst σ) := by
          refine SetFmlaDeriv.rule σ (Or.inr ⟨r, hr, rfl⟩) ?_
          rw [SetSetRule.disjLift_of_empty_singleton C p₀ hpre hconc]
          intro γ hγ
          exact False.elim (Set.notMem_empty γ hγ)
        rw [SetSetRule.disjLift_of_empty_singleton C p₀ hpre hconc] at hrule ⊢
        exact disj_wkn h12 (hsub (Or.inr (Or.inl rfl))) Z hrule
      · by_cases hne : r.conclusions.Nonempty
        · have hrfin := (hfin r hr).2
          have hsub_disj : (Term.disjFin C r.conclusions hrfin hne).subst σ' =
              (Term.disjFin C r.conclusions hrfin hne).subst σ := by
            refine hσ'_eq _ fun hmem ↦ ?_
            have hvars := Term.vars_disjFin_subset C r.conclusions hrfin hne hmem
            simp only [Set.mem_iUnion, exists_prop] at hvars
            rcases hvars with ⟨δ, hδ, hp₀δ⟩
            exact hp₀ r hr δ (Or.inr hδ) hp₀δ
          have hconc' : SetFmlaProvable H ((fun ψ ↦ C.applyBin ψ Z) '' Γ)
              (C.applyBin ((Term.disjFin C r.conclusions hrfin hne).subst σ)
                (C.applyBin (σ p₀) Z)) := by
            have hrule : SetFmlaProvable H ((fun ψ ↦ C.applyBin ψ Z) '' Γ)
                ((SetSetRule.disjLift C p₀ r).conclusion.subst σ') := by
              refine SetFmlaDeriv.rule σ' (Or.inr ⟨r, hr, rfl⟩) ?_
              rw [SetSetRule.disjLift_of_nonempty C p₀ hsing hrfin hne]
              rintro _ ⟨γ, hγ, rfl⟩
              have hpreγ := ih (C.applyBin γ (Term.var p₀)) (by
                rw [SetSetRule.disjLift_of_nonempty C p₀ hsing hrfin hne]
                exact ⟨γ, hγ, rfl⟩)
              rw [Term.subst_applyBin] at hpreγ ⊢
              rw [hσ'_eq γ (hp₀ r hr γ (Or.inl hγ))]
              change SetFmlaProvable H _ (C.applyBin (γ.subst σ) (σ' p₀))
              rw [hσ'_p₀]
              exact disj_revAssoc h12 h13 h23 hsub hpreγ
            rw [SetSetRule.disjLift_of_nonempty C p₀ hsing hrfin hne, Term.subst_applyBin] at hrule
            change SetFmlaProvable H _
              (C.applyBin ((Term.disjFin C r.conclusions hrfin hne).subst σ') (σ' p₀)) at hrule
            rw [hsub_disj, hσ'_p₀] at hrule
            exact hrule
          rw [SetSetRule.disjLift_of_nonempty C p₀ hsing hrfin hne, Term.subst_applyBin]
          exact disj_assoc h12 h13 h23 (hsub (Or.inr (Or.inr (Or.inr rfl)))) hconc'
        · have hempty : r.conclusions = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
          have hrule : SetFmlaProvable H ((fun ψ ↦ C.applyBin ψ Z) '' Γ)
              ((SetSetRule.disjLift C p₀ r).conclusion.subst σ') := by
            refine SetFmlaDeriv.rule σ' (Or.inr ⟨r, hr, rfl⟩) ?_
            rw [SetSetRule.disjLift_of_empty_conclusions C p₀ hempty]
            rintro _ ⟨γ, hγ, rfl⟩
            have hpreγ := ih (C.applyBin γ (Term.var p₀)) (by
              rw [SetSetRule.disjLift_of_empty_conclusions C p₀ hempty]
              exact ⟨γ, hγ, rfl⟩)
            rw [Term.subst_applyBin] at hpreγ ⊢
            rw [hσ'_eq γ (hp₀ r hr γ (Or.inl hγ))]
            change SetFmlaProvable H _ (C.applyBin (γ.subst σ) (σ' p₀))
            rw [hσ'_p₀]
            exact disj_revAssoc h12 h13 h23 hsub hpreγ
          rw [SetSetRule.disjLift_of_empty_conclusions C p₀ hempty] at hrule ⊢
          change SetFmlaProvable H _ (σ' p₀) at hrule
          rw [hσ'_p₀] at hrule
          exact hrule

/-- Proof by single disjunction absorption: `Γ, A ⊢ Y → Γ, A ∨ Y ⊢ Y` inside `R.disjLift`. -/
theorem SetSetCalculus.disjLift_elim_self {R : SetSetCalculus L P}
    (hfin : R.IsFinitary) {C : L.Term (Fin 2)} {p₀ p₁ p₂ p₃ : P}
    (hp₀ : ∀ r ∈ R.schemas, ∀ φ ∈ r.premises ∪ r.conclusions, p₀ ∉ φ.vars)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    {Γ : Set (L.Term P)} {A Y : L.Term P}
    (h : SetFmlaProvable (R.disjLift C p₀ p₁ p₂ p₃) (insert A Γ) Y) :
    SetFmlaProvable (R.disjLift C p₀ p₁ p₂ p₃) (insert (C.applyBin A Y) Γ) Y := by
  let H := R.disjLift C p₀ p₁ p₂ p₃
  have hsub : disjStructuralSchemas C p₁ p₂ p₃ ⊆ H.schemas := Set.subset_union_left
  have happ := SetSetCalculus.disjLift_append_right hfin hp₀ h12 h13 h23 Y h
  have hcut : SetFmlaProvable H (insert (C.applyBin A Y) Γ) (C.applyBin Y Y) := by
    refine SetFmlaDeriv.cut happ ?_
    rintro ψ ⟨χ, hχ, rfl⟩
    rcases Set.mem_insert_iff.mp hχ with rfl | hχΓ
    · exact SetFmlaDeriv.refl H (Set.mem_insert _ _)
    · exact disj_wkn h12 (hsub (Or.inr (Or.inl rfl))) Y
        (SetFmlaDeriv.refl H (Set.mem_insert_of_mem _ hχΓ))
  exact disj_idem (hsub (Or.inl rfl)) hcut

/-- Syntactic disjunction property `(disj)` for `R.disjLift C p₀ p₁ p₂ p₃`. -/
theorem SetSetCalculus.hasDisjProp_disjLift {R : SetSetCalculus L P}
    (hfin : R.IsFinitary) {C : L.Term (Fin 2)} {p₀ p₁ p₂ p₃ : P}
    (hp₀ : ∀ r ∈ R.schemas, ∀ φ ∈ r.premises ∪ r.conclusions, p₀ ∉ φ.vars)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    HasDisjProp C (SetFmlaProvable (R.disjLift C p₀ p₁ p₂ p₃)) := by
  let H := R.disjLift C p₀ p₁ p₂ p₃
  have hsub : disjStructuralSchemas C p₁ p₂ p₃ ⊆ H.schemas := Set.subset_union_left
  intro Γ A B Z
  constructor
  · rintro ⟨hA, hB⟩
    have hABZ : SetFmlaProvable H (insert A Γ) (C.applyBin B Z) :=
      disj_wknLeft h12 hsub B hA
    have h1 : SetFmlaProvable H (insert (C.applyBin A (C.applyBin B Z)) Γ) (C.applyBin B Z) :=
      SetSetCalculus.disjLift_elim_self hfin hp₀ h12 h13 h23 hABZ
    have h2 : SetFmlaProvable H (insert (C.applyBin B Z) Γ) Z :=
      SetSetCalculus.disjLift_elim_self hfin hp₀ h12 h13 h23 hB
    have h3 : SetFmlaProvable H (insert (C.applyBin A (C.applyBin B Z)) Γ) Z := by
      refine SetFmlaDeriv.cut h2 ?_
      rintro ψ hψ
      rcases Set.mem_insert_iff.mp hψ with rfl | hψΓ
      · exact h1
      · exact SetFmlaDeriv.refl H (Set.mem_insert_of_mem _ hψΓ)
    refine SetFmlaDeriv.cut h3 ?_
    rintro ψ hψ
    rcases Set.mem_insert_iff.mp hψ with rfl | hψΓ
    · exact disj_revAssoc h12 h13 h23 hsub
        (disj_wkn h12 (hsub (Or.inr (Or.inl rfl))) Z
          (SetFmlaDeriv.refl H (Set.mem_insert _ _)))
    · exact SetFmlaDeriv.refl H (Set.mem_insert_of_mem _ hψΓ)
  · intro hAB
    constructor
    · refine SetFmlaDeriv.cut hAB ?_
      rintro ψ hψ
      rcases Set.mem_insert_iff.mp hψ with rfl | hψΓ
      · exact disj_wkn h12 (hsub (Or.inr (Or.inl rfl))) B
          (SetFmlaDeriv.refl H (Set.mem_insert _ _))
      · exact SetFmlaDeriv.refl H (Set.mem_insert_of_mem _ hψΓ)
    · refine SetFmlaDeriv.cut hAB ?_
      rintro ψ hψ
      rcases Set.mem_insert_iff.mp hψ with rfl | hψΓ
      · exact disj_wknLeft h12 hsub A (SetFmlaDeriv.refl H (Set.mem_insert _ _))
      · exact SetFmlaDeriv.refl H (Set.mem_insert_of_mem _ hψΓ)

/-- Eliminating a `Term.disjList1` assumption by case analysis over its components. -/
theorem disj_of_disjList1_all {H : SetFmlaCalculus L P} {C : L.Term (Fin 2)}
    (hdisj : HasDisjProp C (SetFmlaProvable H))
    {Γ : Set (L.Term P)} {a : L.Term P} {l : List (L.Term P)} {Z : L.Term P}
    (hlhs : SetFmlaProvable H Γ (Term.disjList1 C a l))
    (ha : SetFmlaProvable H (insert a Γ) Z)
    (hl : ∀ b ∈ l, SetFmlaProvable H (insert b Γ) Z) :
    SetFmlaProvable H Γ Z := by
  induction l generalizing a with
  | nil =>
    rw [Term.disjList1_nil] at hlhs
    exact SetFmlaDeriv.cut_one hlhs ha
  | cons b tl ih =>
    rw [Term.disjList1_cons] at hlhs
    have hb : SetFmlaProvable H (insert b Γ) Z := hl b List.mem_cons_self
    have hab : SetFmlaProvable H (insert (C.applyBin a b) Γ) Z :=
      (hdisj Γ a b Z).mp ⟨ha, hb⟩
    exact ih hlhs hab fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)

/-- Eliminating `Term.disjFin C s hs hne` by case analysis over `s`. -/
theorem disj_of_disjFin_all {H : SetFmlaCalculus L P} {C : L.Term (Fin 2)}
    (hdisj : HasDisjProp C (SetFmlaProvable H))
    {Γ s : Set (L.Term P)} (hs : s.Finite) (hne : s.Nonempty) {Z : L.Term P}
    (hlhs : SetFmlaProvable H Γ (Term.disjFin C s hs hne))
    (hall : ∀ δ ∈ s, SetFmlaProvable H (insert δ Γ) Z) :
    SetFmlaProvable H Γ Z := by
  obtain ⟨hd, tl, heqv, heq⟩ := Term.exists_disjList1_of_disjFin C s hs hne
  rw [heq] at hlhs
  refine disj_of_disjList1_all hdisj hlhs ?_ ?_
  · exact hall hd ((heqv hd).mp List.mem_cons_self)
  · intro b hb
    exact hall b ((heqv b).mp (List.mem_cons_of_mem _ hb))

/-- Interderivability of any two `Term.disjList1` representations of the same formula set. -/
theorem disj_disjList1_equiv {H : SetFmlaCalculus L P} {C : L.Term (Fin 2)} {p₁ p₂ p₃ : P}
    (h12 : p₁ ≠ p₂) (hsub : disjStructuralSchemas C p₁ p₂ p₃ ⊆ H.schemas)
    (hdisj : HasDisjProp C (SetFmlaProvable H))
    {a₁ a₂ : L.Term P} {l₁ l₂ : List (L.Term P)}
    (heqv : ∀ φ, φ ∈ a₁ :: l₁ ↔ φ ∈ a₂ :: l₂) :
    SetFmlaProvable H {Term.disjList1 C a₁ l₁} (Term.disjList1 C a₂ l₂) := by
  refine disj_of_disjList1_all hdisj (SetFmlaDeriv.refl H (Set.mem_singleton _)) ?_ ?_
  · refine SetFmlaDeriv.mono
      (disj_wkn_disjList1 h12 hsub ((heqv a₁).mp List.mem_cons_self)
        (SetFmlaDeriv.refl H (Set.mem_singleton _)))
      (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  · intro b hb
    refine SetFmlaDeriv.mono (disj_wkn_disjList1 h12 hsub
      ((heqv b).mp (List.mem_cons_of_mem _ hb)) (SetFmlaDeriv.refl H (Set.mem_singleton _)))
      (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

private theorem insert_empty_eq {α : Type*} (x : α) : insert x (∅ : Set α) = {x} := by
  ext y
  simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false, Set.mem_singleton_iff]

/-- Soundness half of Shoesmith–Smiley Theorem 5.37: if `R.IsFinitary`, `Rrel` is a
$\textsc{Set-Set}$ logic containing every rule schema of `R`, and `setSetCompanion Rrel` satisfies
`HasDisjProp C`, then `SetFmlaProvable (R.disjLift C p₀ p₁ p₂ p₃) ⊆ setSetCompanion Rrel`. -/
theorem setFmlaProvable_disjLift_subset_of_hasDisjProp {R : SetSetCalculus L P}
    (hfin : R.IsFinitary) {Rrel : SetSetRelation L P} [IsSetSetLogic Rrel]
    (hsound : ∀ r ∈ R.schemas, Rrel r.premises r.conclusions)
    {C : L.Term (Fin 2)} (hdisj : HasDisjProp C (setSetCompanion Rrel))
    (p₀ p₁ p₂ p₃ : P) {Γ : Set (L.Term P)} {φ : L.Term P}
    (hd : SetFmlaProvable (R.disjLift C p₀ p₁ p₂ p₃) Γ φ) :
    setSetCompanion Rrel Γ φ := by
  classical
  have hsf : IsSetFmlaLogic (setSetCompanion Rrel) := IsSetSetLogic.companion_isSetFmlaLogic Rrel
  rw [setFmlaProvable_iff] at hd
  induction hd with
  | hyp h => exact @IsSetFmlaLogic.refl L P (setSetCompanion Rrel) hsf _ _ h
  | @rule s σ hs _ ih =>
    have hwknL : ∀ X Y : L.Term P, setSetCompanion Rrel {X} (C.applyBin X Y) := fun X Y ↦ by
      have h := ((hdisj ∅ X Y (C.applyBin X Y)).mpr
        (@IsSetFmlaLogic.refl L P _ hsf _ _ (Set.mem_insert _ _))).1
      simpa only [insert_empty_eq] using h
    have hwknR : ∀ X Y : L.Term P, setSetCompanion Rrel {Y} (C.applyBin X Y) := fun X Y ↦ by
      have h := ((hdisj ∅ X Y (C.applyBin X Y)).mpr
        (@IsSetFmlaLogic.refl L P _ hsf _ _ (Set.mem_insert _ _))).2
      simpa only [insert_empty_eq] using h
    have hconcl : setSetCompanion Rrel s.premises s.conclusion := by
      rcases hs with hs_struct | ⟨r, hr, rfl⟩
      · rcases hs_struct with rfl | rfl | rfl | rfl
        · dsimp only [disjIdemRule]
          simpa only [insert_empty_eq] using (hdisj ∅ _ _ _).mp
            ⟨@IsSetFmlaLogic.refl L P _ hsf _ _ (Set.mem_insert _ _),
             @IsSetFmlaLogic.refl L P _ hsf _ _ (Set.mem_insert _ _)⟩
        · dsimp only [disjWknRule]
          exact hwknL _ _
        · dsimp only [disjCommRule]
          have hpair : setSetCompanion Rrel (insert (Term.var p₂) ∅)
              (C.applyBin (Term.var p₂) (Term.var p₁)) := by
            simpa only [insert_empty_eq] using hwknL (Term.var p₂) (Term.var p₁)
          have hpair2 : setSetCompanion Rrel (insert (Term.var p₁) ∅)
              (C.applyBin (Term.var p₂) (Term.var p₁)) := by
            simpa only [insert_empty_eq] using hwknR (Term.var p₂) (Term.var p₁)
          simpa only [insert_empty_eq] using (hdisj ∅ _ _ _).mp ⟨hpair2, hpair⟩
        · dsimp only [disjAssocRule]
          let goal := C.applyBin (C.applyBin (Term.var p₁) (Term.var p₂)) (Term.var p₃)
          have h1 : setSetCompanion Rrel {Term.var p₁} goal :=
            @IsSetFmlaLogic.trans L P _ hsf _ _ _
              (hwknL (C.applyBin (Term.var p₁) (Term.var p₂)) (Term.var p₃)) fun _ h ↦ by
                rcases Set.mem_singleton_iff.mp h with rfl
                exact hwknL (Term.var p₁) (Term.var p₂)
          have h2 : setSetCompanion Rrel {Term.var p₂} goal :=
            @IsSetFmlaLogic.trans L P _ hsf _ _ _
              (hwknL (C.applyBin (Term.var p₁) (Term.var p₂)) (Term.var p₃)) fun _ h ↦ by
                rcases Set.mem_singleton_iff.mp h with rfl
                exact hwknR (Term.var p₁) (Term.var p₂)
          have h3 : setSetCompanion Rrel {Term.var p₃} goal :=
            hwknR (C.applyBin (Term.var p₁) (Term.var p₂)) (Term.var p₃)
          have h23' : setSetCompanion Rrel {C.applyBin (Term.var p₂) (Term.var p₃)} goal := by
            have h2' : setSetCompanion Rrel (insert (Term.var p₂) ∅) goal := by
              simpa only [insert_empty_eq] using h2
            have h3' : setSetCompanion Rrel (insert (Term.var p₃) ∅) goal := by
              simpa only [insert_empty_eq] using h3
            simpa only [insert_empty_eq] using (hdisj ∅ _ _ _).mp ⟨h2', h3'⟩
          have h1' : setSetCompanion Rrel (insert (Term.var p₁) ∅) goal := by
            simpa only [insert_empty_eq] using h1
          have h23'' : setSetCompanion Rrel (insert (C.applyBin (Term.var p₂) (Term.var p₃)) ∅)
              goal := by
            simpa only [insert_empty_eq] using h23'
          simpa only [insert_empty_eq] using (hdisj ∅ _ _ _).mp ⟨h1', h23''⟩
      · have hwkn_disjList1 : ∀ (a : L.Term P) (l : List (L.Term P)) (φ : L.Term P),
            φ ∈ a :: l → setSetCompanion Rrel {φ} (Term.disjList1 C a l) := by
          intro a l φ hmem
          induction l generalizing a φ with
          | nil =>
            rw [List.mem_singleton] at hmem
            subst hmem
            exact @IsSetFmlaLogic.refl L P _ hsf _ _ (Set.mem_singleton _)
          | cons b tl ih' =>
            rw [Term.disjList1_cons]
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact @IsSetFmlaLogic.trans L P _ hsf _ _ _
                (ih' (C.applyBin φ b) (C.applyBin φ b) List.mem_cons_self) fun _ h ↦ by
                  rcases Set.mem_singleton_iff.mp h with rfl
                  exact hwknL φ b
            · rcases List.mem_cons.mp hmem' with rfl | htl
              · exact @IsSetFmlaLogic.trans L P _ hsf _ _ _
                  (ih' (C.applyBin a φ) (C.applyBin a φ) List.mem_cons_self) fun _ h ↦ by
                    rcases Set.mem_singleton_iff.mp h with rfl
                    exact hwknR a φ
              · exact ih' (C.applyBin a b) φ (List.mem_cons_of_mem _ htl)
        have h_lift_prem : ∀ (s₀ : Finset (L.Term P)) (T : L.Term P),
            Rrel ↑s₀ {T} → setSetCompanion Rrel {Term.var p₀} T →
            Rrel ((fun γ ↦ C.applyBin γ (Term.var p₀)) '' ↑s₀) {T} := by
          intro s₀ T hrT hzT
          have hgen : ∀ (s1 : Finset (L.Term P)) (Γ₀ : Set (L.Term P)),
              Rrel (↑s1 ∪ Γ₀) {T} →
              Rrel (((fun γ ↦ C.applyBin γ (Term.var p₀)) '' ↑s1) ∪ Γ₀) {T} := by
            intro s1
            induction s1 using Finset.induction_on with
            | empty =>
              intro Γ₀ hΓ₀
              simpa only [Finset.coe_empty, Set.image_empty, Set.empty_union] using hΓ₀
            | @insert a s1' ha_not ih1 =>
              intro Γ₀ hΓ₀
              have hA : Rrel (((fun γ ↦ C.applyBin γ (Term.var p₀)) '' ↑s1') ∪ insert a Γ₀)
                  {T} :=
                ih1 (insert a Γ₀) (IsSetSetLogic.dilution hΓ₀ (by
                  intro x hx
                  rw [Set.mem_union, Finset.coe_insert, Set.mem_insert_iff] at hx
                  rcases hx with (rfl | hxs') | hxΓ₀
                  · exact Set.mem_union_right _ (Set.mem_insert _ _)
                  · exact Set.mem_union_left _ hxs'
                  · exact Set.mem_union_right _ (Set.mem_insert_of_mem _ hxΓ₀)) Set.Subset.rfl)
              have hA' : setSetCompanion Rrel
                  (insert a (((fun γ ↦ C.applyBin γ (Term.var p₀)) '' ↑s1') ∪ Γ₀)) T :=
                IsSetSetLogic.dilution hA (by
                  intro x hx
                  rcases hx with hxi | hx'
                  · exact Set.mem_insert_of_mem _ (Set.mem_union_left _ hxi)
                  · rcases Set.mem_insert_iff.mp hx' with rfl | hxΓ₀
                    · exact Set.mem_insert _ _
                    · exact Set.mem_insert_of_mem _ (Set.mem_union_right _ hxΓ₀)) Set.Subset.rfl
              have hZ' : setSetCompanion Rrel
                  (insert (Term.var p₀)
                    (((fun γ ↦ C.applyBin γ (Term.var p₀)) '' ↑s1') ∪ Γ₀)) T :=
                IsSetSetLogic.dilution hzT (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
                  Set.Subset.rfl
              have hAZ := (hdisj _ _ _ _).mp ⟨hA', hZ'⟩
              exact IsSetSetLogic.dilution hAZ (by
                intro x hx
                rcases Set.mem_insert_iff.mp hx with rfl | hx'
                · exact Set.mem_union_left _ ⟨a, Finset.mem_insert_self _ _, rfl⟩
                · rcases hx' with ⟨γ, hγs', rfl⟩ | hxΓ₀
                  · exact Set.mem_union_left _ ⟨γ, Finset.mem_insert_of_mem hγs', rfl⟩
                  · exact Set.mem_union_right _ hxΓ₀) Set.Subset.rfl
          simpa only [Set.union_empty] using
            hgen s₀ ∅ (by simpa only [Set.union_empty] using hrT)
        by_cases hsing : r.premises = ∅ ∧ ∃ δ, r.conclusions = {δ}
        · rcases hsing with ⟨hpre, δ, hconc⟩
          rw [SetSetRule.disjLift_of_empty_singleton C p₀ hpre hconc]
          have hr' := hsound r hr
          rw [hpre, hconc] at hr'
          exact hr'
        · by_cases hne : r.conclusions.Nonempty
          · have hrfin := (hfin r hr).2
            rw [SetSetRule.disjLift_of_nonempty C p₀ hsing hrfin hne]
            let T := C.applyBin (Term.disjFin C r.conclusions hrfin hne) (Term.var p₀)
            have hrT : Rrel r.premises {T} := by
              refine IsSetSetLogic.cut_set (hsound r hr) fun δ hδ ↦ ?_
              obtain ⟨hd, tl, heqv, heq⟩ :=
                Term.exists_disjList1_of_disjFin C r.conclusions hrfin hne
              have h1 : setSetCompanion Rrel {δ} (Term.disjFin C r.conclusions hrfin hne) := by
                rw [heq]
                exact hwkn_disjList1 hd tl δ ((heqv δ).mpr hδ)
              have h2 : setSetCompanion Rrel {δ} T :=
                @IsSetFmlaLogic.trans L P _ hsf _ _ _
                  (hwknL (Term.disjFin C r.conclusions hrfin hne) (Term.var p₀)) fun _ h ↦ by
                    rcases Set.mem_singleton_iff.mp h with rfl
                    exact h1
              exact IsSetSetLogic.dilution h2
                (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) Set.Subset.rfl
            have hzT : setSetCompanion Rrel {Term.var p₀} T := hwknR _ _
            have hr0 := (hfin r hr).1
            rw [← hr0.coe_toFinset] at hrT ⊢
            exact h_lift_prem hr0.toFinset T hrT hzT
          · have hempty : r.conclusions = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
            rw [SetSetRule.disjLift_of_empty_conclusions C p₀ hempty]
            have hr' := hsound r hr
            rw [hempty] at hr'
            have hrT : Rrel r.premises {Term.var p₀} :=
              IsSetSetLogic.dilution hr' Set.Subset.rfl (Set.empty_subset _)
            have hr0 := (hfin r hr).1
            rw [← hr0.coe_toFinset] at hrT ⊢
            exact h_lift_prem hr0.toFinset (Term.var p₀) hrT
              (@IsSetFmlaLogic.refl L P _ hsf _ _ (Set.mem_singleton _))
    have hsubst := @IsSetFmlaLogic.subst_invariance L P _ hsf _ _ σ hconcl
    exact @IsSetFmlaLogic.trans L P _ hsf _ _ _ hsubst fun ψ hψ ↦ by
      rcases hψ with ⟨γ, hγ, rfl⟩
      exact ih γ hγ

/-- Completeness half of Shoesmith–Smiley Theorem 5.37: every consecution derivable in a
finitary calculus `R` is derivable in `R.disjLift C p₀ p₁ p₂ p₃` as a finite disjunction. -/
theorem SetSetDerivIn.to_disjLift {R : SetSetCalculus L P} (hfin : R.IsFinitary)
    {C : L.Term (Fin 2)} {p₀ p₁ p₂ p₃ : P}
    (hp₀ : ∀ r ∈ R.schemas, ∀ φ ∈ r.premises ∪ r.conclusions, p₀ ∉ φ.vars)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    {Γ Δ : Set (L.Term P)} (d : SetSetDerivIn R Set.univ Γ Δ)
    (Δ₀ : Finset (L.Term P)) (hΔ : Δ ⊆ ↑Δ₀) (hne : Δ₀.Nonempty) :
    SetFmlaProvable (R.disjLift C p₀ p₁ p₂ p₃) Γ
      (Term.disjFin C ↑Δ₀ Δ₀.finite_toSet (Finset.coe_nonempty.mpr hne)) := by
  classical
  let H := R.disjLift C p₀ p₁ p₂ p₃
  have hsub : disjStructuralSchemas C p₁ p₂ p₃ ⊆ H.schemas := Set.subset_union_left
  have hdisj : HasDisjProp C (SetFmlaProvable H) :=
    SetSetCalculus.hasDisjProp_disjLift hfin hp₀ h12 h13 h23
  let T : L.Term P := Term.disjFin C ↑Δ₀ Δ₀.finite_toSet (Finset.coe_nonempty.mpr hne)
  induction d with
  | @overlap Γ Δ h =>
    obtain ⟨φ, hφΓ, hφΔ⟩ := h
    obtain ⟨hd, tl, heqv, heq⟩ := Term.exists_disjList1_of_disjFin (α := P) C ↑Δ₀
      Δ₀.finite_toSet (Finset.coe_nonempty.mpr hne)
    change SetFmlaProvable H Γ T
    rw [show T = Term.disjList1 C hd tl from heq]
    exact disj_wkn_disjList1 h12 hsub ((heqv φ).mpr (hΔ hφΔ)) (SetFmlaDeriv.refl H hφΓ)
  | @step Γ Δ r σ hr hpre _ _ ih =>
    by_cases hsing : r.premises = ∅ ∧ ∃ δ, r.conclusions = {δ}
    · rcases hsing with ⟨hpre0, δ, hconc⟩
      have hrδ : SetFmlaProvable H Γ (δ.subst σ) := by
        have hrule : SetFmlaProvable H Γ ((SetSetRule.disjLift C p₀ r).conclusion.subst σ) := by
          refine SetFmlaDeriv.rule σ (Or.inr ⟨r, hr, rfl⟩) ?_
          rw [SetSetRule.disjLift_of_empty_singleton C p₀ hpre0 hconc]
          intro γ hγ
          exact False.elim (Set.notMem_empty γ hγ)
        rw [SetSetRule.disjLift_of_empty_singleton C p₀ hpre0 hconc] at hrule
        exact hrule
      have hchild : SetFmlaProvable H (insert (δ.subst σ) Γ) T :=
        ih δ (by rw [hconc]; exact Set.mem_singleton _) hΔ
      exact SetFmlaDeriv.cut_one hrδ hchild
    · let σ' : P → L.Term P := fun p ↦ if p = p₀ then T else σ p
      have hσ'_p₀ : σ' p₀ = T := by simp only [σ', ↓reduceIte]
      have hσ'_eq : ∀ χ : L.Term P, p₀ ∉ χ.vars → χ.subst σ' = χ.subst σ := fun χ hχ ↦
        Term.subst_eqOn fun p hp ↦ by
          have hne_p : p ≠ p₀ := fun heq ↦ hχ (heq ▸ hp)
          simp only [σ', hne_p, ↓reduceIte]
      by_cases hne_c : r.conclusions.Nonempty
      · have hcrfin := (hfin r hr).2
        have hstep : SetFmlaProvable H Γ
            (C.applyBin ((Term.disjFin C r.conclusions hcrfin hne_c).subst σ) T) := by
          have hsub_eq : (Term.disjFin C r.conclusions hcrfin hne_c).subst σ' =
              (Term.disjFin C r.conclusions hcrfin hne_c).subst σ := by
            refine hσ'_eq _ fun hmem ↦ ?_
            have hvars := Term.vars_disjFin_subset C r.conclusions hcrfin hne_c hmem
            simp only [Set.mem_iUnion, exists_prop] at hvars
            rcases hvars with ⟨δ, hδ, hp₀δ⟩
            exact hp₀ r hr δ (Or.inr hδ) hp₀δ
          have hrule : SetFmlaProvable H Γ
              ((SetSetRule.disjLift C p₀ r).conclusion.subst σ') := by
            refine SetFmlaDeriv.rule σ' (Or.inr ⟨r, hr, rfl⟩) ?_
            rw [SetSetRule.disjLift_of_nonempty C p₀ hsing hcrfin hne_c]
            rintro _ ⟨γ, hγ, rfl⟩
            rw [Term.subst_applyBin, hσ'_eq γ (hp₀ r hr γ (Or.inl hγ))]
            change SetFmlaProvable H Γ (C.applyBin (γ.subst σ) (σ' p₀))
            rw [hσ'_p₀]
            exact disj_wkn h12 (hsub (Or.inr (Or.inl rfl))) T
              (SetFmlaDeriv.refl H (hpre γ hγ))
          rw [SetSetRule.disjLift_of_nonempty C p₀ hsing hcrfin hne_c, Term.subst_applyBin] at hrule
          change SetFmlaProvable H Γ
            (C.applyBin ((Term.disjFin C r.conclusions hcrfin hne_c).subst σ') (σ' p₀)) at hrule
          rw [hsub_eq, hσ'_p₀] at hrule
          exact hrule
        obtain ⟨hd, tl, heqv, heq⟩ :=
          Term.exists_disjList1_of_disjFin C r.conclusions hcrfin hne_c
        rw [heq, Term.subst_disjList1] at hstep
        refine SetFmlaDeriv.cut_one hstep ?_
        refine disj_idem (hsub (Or.inl rfl)) ?_
        refine (hdisj Γ _ T (C.applyBin T T)).mp ⟨?_, ?_⟩
        · refine disj_wkn h12 (hsub (Or.inr (Or.inl rfl))) T ?_
          refine disj_of_disjList1_all hdisj
            (SetFmlaDeriv.refl H (Set.mem_insert _ _)) ?_ ?_
          · exact SetFmlaDeriv.mono (ih hd ((heqv hd).mp List.mem_cons_self) hΔ)
              (Set.insert_subset_insert (Set.subset_insert _ _))
          · intro b hb
            rw [List.mem_map] at hb
            rcases hb with ⟨δ, hδtl, rfl⟩
            exact SetFmlaDeriv.mono (ih δ ((heqv δ).mp (List.mem_cons_of_mem _ hδtl)) hΔ)
              (Set.insert_subset_insert (Set.subset_insert _ _))
        · exact disj_wkn h12 (hsub (Or.inr (Or.inl rfl))) T
            (SetFmlaDeriv.refl H (Set.mem_insert _ _))
      · have hempty : r.conclusions = ∅ := Set.not_nonempty_iff_eq_empty.mp hne_c
        have hrule : SetFmlaProvable H Γ ((SetSetRule.disjLift C p₀ r).conclusion.subst σ') := by
          refine SetFmlaDeriv.rule σ' (Or.inr ⟨r, hr, rfl⟩) ?_
          rw [SetSetRule.disjLift_of_empty_conclusions C p₀ hempty]
          rintro _ ⟨γ, hγ, rfl⟩
          rw [Term.subst_applyBin, hσ'_eq γ (hp₀ r hr γ (Or.inl hγ))]
          change SetFmlaProvable H Γ (C.applyBin (γ.subst σ) (σ' p₀))
          rw [hσ'_p₀]
          exact disj_wkn h12 (hsub (Or.inr (Or.inl rfl))) T (SetFmlaDeriv.refl H (hpre γ hγ))
        rw [SetSetRule.disjLift_of_empty_conclusions C p₀ hempty] at hrule
        change SetFmlaProvable H Γ (σ' p₀) at hrule
        rw [hσ'_p₀] at hrule
        exact hrule

/-- Completeness half of Shoesmith–Smiley Theorem 5.37:
`setSetCompanion (SetSetProvable R) ⊆ SetFmlaProvable (R.disjLift C p₀ p₁ p₂ p₃)`. -/
theorem setSetCompanion_subset_setFmlaProvable_disjLift {R : SetSetCalculus L P}
    (hfin : R.IsFinitary) {C : L.Term (Fin 2)} {p₀ p₁ p₂ p₃ : P}
    (hp₀ : ∀ r ∈ R.schemas, ∀ φ ∈ r.premises ∪ r.conclusions, p₀ ∉ φ.vars)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    {Γ : Set (L.Term P)} {φ : L.Term P}
    (hd : setSetCompanion (SetSetProvable R) Γ φ) :
    SetFmlaProvable (R.disjLift C p₀ p₁ p₂ p₃) Γ φ := by
  classical
  rw [setSetCompanion_iff, setSetProvable_iff] at hd
  obtain ⟨d⟩ := hd
  have hdisjFin : SetFmlaProvable (R.disjLift C p₀ p₁ p₂ p₃) Γ
      (Term.disjFin C ↑({φ} : Finset (L.Term P))
        ({φ} : Finset (L.Term P)).finite_toSet
        (Finset.coe_nonempty.mpr (Finset.singleton_nonempty φ))) :=
    d.to_disjLift hfin hp₀ h12 h13 h23 {φ} (by simp only [Finset.coe_singleton, Set.Subset.rfl])
      (Finset.singleton_nonempty φ)
  obtain ⟨hd', tl', heqv, heq⟩ :=
    Term.exists_disjList1_of_disjFin (α := P) C ↑({φ} : Finset (L.Term P))
      ({φ} : Finset (L.Term P)).finite_toSet
      (Finset.coe_nonempty.mpr (Finset.singleton_nonempty φ))
  have hhd_mem : hd' ∈ (↑({φ} : Finset (L.Term P)) : Set (L.Term P)) :=
    (heqv hd').mp List.mem_cons_self
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hhd_mem
  rw [heq] at hdisjFin
  have hdisj := SetSetCalculus.hasDisjProp_disjLift hfin hp₀ h12 h13 h23 (R := R) (C := C)
  refine disj_of_disjList1_all hdisj hdisjFin ?_ ?_
  · have hmem : hd' = φ := hhd_mem
    subst hmem
    exact SetFmlaDeriv.refl _ (Set.mem_insert _ _)
  · intro b hb
    have hb_mem : b ∈ (↑({φ} : Finset (L.Term P)) : Set (L.Term P)) :=
      (heqv b).mp (List.mem_cons_of_mem _ hb)
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hb_mem
    subst hb_mem
    exact SetFmlaDeriv.refl _ (Set.mem_insert _ _)

/-- **Shoesmith–Smiley Disjunction Lifting Theorem (1978, Theorem 5.37)**:
if `R` is a finitary $\textsc{Set-Set}$ calculus axiomatizing `Rrel`, variable `p₀` is fresh in `R`,
`p₁ p₂ p₃` are distinct, and `setSetCompanion Rrel` satisfies `(disj)` for `C`, then
`R.disjLift C p₀ p₁ p₂ p₃` axiomatizes `setSetCompanion Rrel`. -/
theorem setFmlaProvable_disjLift_eq_companion {R : SetSetCalculus L P}
    (hfin : R.IsFinitary) {Rrel : SetSetRelation L P} (hRel : SetSetProvable R = Rrel)
    {C : L.Term (Fin 2)} {p₀ p₁ p₂ p₃ : P}
    (hp₀ : ∀ r ∈ R.schemas, ∀ φ ∈ r.premises ∪ r.conclusions, p₀ ∉ φ.vars)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hdisj : HasDisjProp C (setSetCompanion Rrel)) :
    SetFmlaProvable (R.disjLift C p₀ p₁ p₂ p₃) = setSetCompanion Rrel := by
  have hlog : IsSetSetLogic Rrel := by
    rw [← hRel]
    exact R.isSetSetLogic hfin
  ext Γ φ
  constructor
  · exact @setFmlaProvable_disjLift_subset_of_hasDisjProp L P R hfin Rrel hlog
      (fun r hr ↦ by rw [← hRel]; exact SetSetProvable.rule_base hr) C hdisj p₀ p₁ p₂ p₃ Γ φ
  · intro h
    rw [← hRel] at h
    exact setSetCompanion_subset_setFmlaProvable_disjLift hfin hp₀ h12 h13 h23 h

end DisjunctionLifting

/-! ### Concrete Disjunction-Lifting Witness and Sharpness Counterexample -/

section Examples

/-- Binary connective symbol type for `binConnLanguage`. -/
inductive BinConnOp : Type
  | op : BinConnOp
  deriving DecidableEq

/-- Signature with a single binary connective symbol and no other function symbols. -/
def binConnLanguage : Language.{0, 0} where
  Functions
    | 2 => BinConnOp
    | _ => Empty
  Relations _ := Empty

/-- Canonical binary connective schema `c(x₀, x₁)` in `binConnLanguage`. -/
def binConnSchema : binConnLanguage.Term (Fin 2) :=
  Term.func (L := binConnLanguage) (l := 2) (BinConnOp.op : binConnLanguage.Functions 2)
    ![Term.var 0, Term.var 1]

theorem binConnSchema_applyBin {α : Type*} (a b : binConnLanguage.Term α) :
    binConnSchema.applyBin a b =
      Term.func (L := binConnLanguage) (l := 2) (BinConnOp.op : binConnLanguage.Functions 2)
        ![a, b] := by
  rw [Term.applyBin_def, binConnSchema]
  dsimp only [Term.subst]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Evaluation law for `binConnSchema` in any `binConnLanguage`-structure. -/
theorem binConnSchema_realize {A : Type*} [binConnLanguage.Structure A] (x : Fin 2 → A) :
    binConnSchema.realize x =
      @Structure.funMap binConnLanguage A _ 2 (BinConnOp.op : binConnLanguage.Functions 2)
        ![x 0, x 1] := by
  dsimp only [binConnSchema, Term.realize]
  refine congrArg
    (@Structure.funMap binConnLanguage A _ 2 (BinConnOp.op : binConnLanguage.Functions 2))
    (funext fun i ↦ ?_)
  fin_cases i <;> rfl

/-- Evaluation law for `binConnSchema.applyBin` in any `binConnLanguage`-structure. -/
theorem binConnSchema_realize_applyBin {A : Type*} [binConnLanguage.Structure A]
    {α : Type*} (a b : binConnLanguage.Term α) (v : α → A) :
    (binConnSchema.applyBin a b).realize v =
      @Structure.funMap binConnLanguage A _ 2 (BinConnOp.op : binConnLanguage.Functions 2)
        ![a.realize v, b.realize v] := by
  rw [Term.realize_applyBin, binConnSchema_realize]
  refine congrArg
    (@Structure.funMap binConnLanguage A _ 2 (BinConnOp.op : binConnLanguage.Functions 2))
    (funext fun i ↦ ?_)
  fin_cases i <;> rfl

/-- Boolean algebra interpreting the single binary symbol of `binConnLanguage` as disjunction `||`.
-/
instance : binConnLanguage.Structure Bool where
  funMap := fun {n} f x ↦ match n, f with
    | 2, BinConnOp.op => x 0 || x 1
    | 0, f => Empty.elim f
    | 1, f => Empty.elim f
    | _ + 3, f => Empty.elim f
  RelMap := fun {_} r _ ↦ Empty.elim r

theorem binConnSchema_realize_bool {α : Type*} (a b : binConnLanguage.Term α) (v : α → Bool) :
    (binConnSchema.applyBin a b).realize v = (a.realize v || b.realize v) := by
  rw [binConnSchema_realize_applyBin]
  rfl

/-- Boolean disjunction logical matrix `{true}` for `binConnLanguage`. -/
def boolOrMatrix : LogicalMatrix binConnLanguage Bool where
  designated := {true}

/-- Nontrivial $\textsc{Set-Set}$ split rule `(x₁ ∨ x₂) / {x₁, x₂}` over `Fin 4`. -/
def boolOrSplitRule : SetSetRule binConnLanguage (Fin 4) where
  premises := {binConnSchema.applyBin (Term.var 1) (Term.var 2)}
  conclusions := {Term.var 1, Term.var 2}

/-- Calculus generated by `boolOrSplitRule`. -/
def boolOrSplitCalculus : SetSetCalculus binConnLanguage (Fin 4) where
  schemas := {boolOrSplitRule}

/-- Positive witness: `boolOrMatrix` satisfies `HasDisjProp binConnSchema`, `boolOrSplitCalculus`
is sound for `boolOrMatrix`, and every formula provable in `boolOrSplitCalculus.disjLift` is valid
in `setSetCompanion (boolOrMatrix.setSetRel (Fin 4))` (under standard Lean axioms). -/
theorem boolOrSplitCalculus_disjLift_sound_witness :
    HasDisjProp binConnSchema (setSetCompanion (boolOrMatrix.setSetRel (Fin 4))) ∧
      (∀ Γ φ, SetFmlaProvable (boolOrSplitCalculus.disjLift binConnSchema 0 1 2 3) Γ φ →
        setSetCompanion (boolOrMatrix.setSetRel (Fin 4)) Γ φ) := by
  have hdisj : HasDisjProp binConnSchema (setSetCompanion (boolOrMatrix.setSetRel (Fin 4))) := by
    intro Γ φ ψ γ
    simp only [setSetCompanion_iff, LogicalMatrix.setSetRel_iff, Set.mem_singleton_iff,
      exists_eq_left, Set.mem_insert_iff, forall_eq_or_imp, binConnSchema_realize_bool,
      boolOrMatrix, Bool.or_eq_true]
    constructor
    · rintro ⟨hL, hR⟩ v ⟨hφ | hψ, hΓ⟩
      · exact hL v ⟨hφ, hΓ⟩
      · exact hR v ⟨hψ, hΓ⟩
    · intro h
      constructor
      · intro v ⟨hφ, hΓ⟩
        exact h v ⟨Or.inl hφ, hΓ⟩
      · intro v ⟨hψ, hΓ⟩
        exact h v ⟨Or.inr hψ, hΓ⟩
  refine ⟨hdisj, fun Γ φ hd ↦ ?_⟩
  have hfin : boolOrSplitCalculus.IsFinitary := by
    rintro r hr
    rw [boolOrSplitCalculus, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨Set.finite_singleton _, (Set.finite_singleton _).insert _⟩
  have hsound : ∀ r ∈ boolOrSplitCalculus.schemas,
      boolOrMatrix.setSetRel (Fin 4) r.premises r.conclusions := by
    rintro r hr
    rw [boolOrSplitCalculus, Set.mem_singleton_iff] at hr
    subst hr
    rw [LogicalMatrix.setSetRel_iff]
    intro v hv
    have hpre := hv (binConnSchema.applyBin (Term.var 1) (Term.var 2)) (Set.mem_singleton _)
    simp only [binConnSchema_realize_bool, Term.realize_var, boolOrMatrix,
      Set.mem_singleton_iff, Bool.or_eq_true] at hpre
    rcases hpre with h1 | h2
    · exact ⟨Term.var 1, Set.mem_insert _ _, h1⟩
    · exact ⟨Term.var 2, Set.mem_insert_of_mem _ (Set.mem_singleton _), h2⟩
  exact setFmlaProvable_disjLift_subset_of_hasDisjProp hfin hsound hdisj 0 1 2 3 hd

/-- Two-element algebra interpreting the binary symbol of `binConnLanguage` as conjunction `min`.
-/
instance : binConnLanguage.Structure (Fin 2) where
  funMap := fun {n} f x ↦ match n, f with
    | 2, BinConnOp.op => min (x 0) (x 1)
    | 0, f => Empty.elim f
    | 1, f => Empty.elim f
    | _ + 3, f => Empty.elim f
  RelMap := fun {_} r _ ↦ Empty.elim r

theorem binConnSchema_realize_fin2 {α : Type*} (a b : binConnLanguage.Term α) (v : α → Fin 2) :
    (binConnSchema.applyBin a b).realize v = min (a.realize v) (b.realize v) := by
  rw [binConnSchema_realize_applyBin]
  rfl

/-- Two-valued conjunction logical matrix `{1}` for `binConnLanguage`. -/
def fin2AndMatrix : LogicalMatrix binConnLanguage (Fin 2) where
  designated := {1}

/-- Nontrivial $\textsc{Set-Set}$ conjunction-elimination rule `(x₁ ∧ x₂) / x₁` over `Fin 4`. -/
def fin2AndElimRule : SetSetRule binConnLanguage (Fin 4) where
  premises := {binConnSchema.applyBin (Term.var 1) (Term.var 2)}
  conclusions := {Term.var 1}

/-- Calculus generated by `fin2AndElimRule`. -/
def fin2AndElimCalculus : SetSetCalculus binConnLanguage (Fin 4) where
  schemas := {fin2AndElimRule}

/-- Hypothesis-sharpness counterexample for Shoesmith–Smiley Theorem 5.37: `fin2AndElimCalculus` is
finitary and sound for `fin2AndMatrix`, yet `fin2AndMatrix` fails `HasDisjProp binConnSchema` and
`fin2AndElimCalculus.disjLift` proves `x₁ ⊢ x₁ ∧ x₂` which is unsound in `fin2AndMatrix`. -/
theorem fin2AndMatrix_no_disjLift_soundness :
    fin2AndElimCalculus.IsFinitary ∧
      fin2AndElimCalculus.SoundForMatrix fin2AndMatrix ∧
      ¬ HasDisjProp binConnSchema (setSetCompanion (fin2AndMatrix.setSetRel (Fin 4))) ∧
      (SetFmlaProvable (fin2AndElimCalculus.disjLift binConnSchema 0 1 2 3)
          {Term.var 1} (binConnSchema.applyBin (Term.var 1) (Term.var 2)) ∧
        ¬ setSetCompanion (fin2AndMatrix.setSetRel (Fin 4))
          {Term.var 1} (binConnSchema.applyBin (Term.var 1) (Term.var 2))) := by
  have hfin : fin2AndElimCalculus.IsFinitary := by
    rintro r hr
    rw [fin2AndElimCalculus, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  have hsound : fin2AndElimCalculus.SoundForMatrix fin2AndMatrix := by
    rintro r hr
    rw [fin2AndElimCalculus, Set.mem_singleton_iff] at hr
    subst hr
    rw [LogicalMatrix.setSetRel_iff]
    intro v hv
    have hpre := hv (binConnSchema.applyBin (Term.var 1) (Term.var 2)) (Set.mem_singleton _)
    simp only [binConnSchema_realize_fin2, Term.realize_var, fin2AndMatrix,
      Set.mem_singleton_iff] at hpre
    refine ⟨Term.var 1, Set.mem_singleton _, ?_⟩
    exact (by decide : ∀ x y : Fin 2, min x y = 1 → x = 1) (v 1) (v 2) hpre
  have hnot_disj :
      ¬ HasDisjProp binConnSchema (setSetCompanion (fin2AndMatrix.setSetRel (Fin 4))) := by
    intro hdisj
    have hder : setSetCompanion (fin2AndMatrix.setSetRel (Fin 4))
        {Term.var 1} (binConnSchema.applyBin (Term.var 1) (Term.var 2)) := by
      have hsub := ((hdisj ∅ (Term.var 1) (Term.var 2)
        (binConnSchema.applyBin (Term.var 1) (Term.var 2))).mpr
        (by
          rw [setSetCompanion_iff, LogicalMatrix.setSetRel_iff]
          intro v hv
          refine ⟨_, Set.mem_singleton _, hv _ (Set.mem_insert _ _)⟩)).1
      simpa only [insert_empty_eq] using hsub
    rw [setSetCompanion_iff, LogicalMatrix.setSetRel_iff] at hder
    have hbad := hder (fun i ↦ if i = 1 then 1 else 0) fun ξ hξ ↦ by
      rw [Set.mem_singleton_iff.mp hξ, Term.realize_var]
      rfl
    obtain ⟨δ, hδ, hδD⟩ := hbad
    rw [Set.mem_singleton_iff.mp hδ] at hδD
    simp only [binConnSchema_realize_fin2, Term.realize_var, fin2AndMatrix,
      Set.mem_singleton_iff] at hδD
    exact absurd hδD (by decide)
  have hprov : SetFmlaProvable (fin2AndElimCalculus.disjLift binConnSchema 0 1 2 3)
      {Term.var 1} (binConnSchema.applyBin (Term.var 1) (Term.var 2)) :=
    disj_wkn (by decide : (1 : Fin 4) ≠ 2) (Set.mem_union_left _ (Or.inr (Or.inl rfl)))
      (Term.var 2) (SetFmlaDeriv.refl _ (Set.mem_singleton _))
  have hunsound : ¬ setSetCompanion (fin2AndMatrix.setSetRel (Fin 4))
      {Term.var 1} (binConnSchema.applyBin (Term.var 1) (Term.var 2)) := by
    intro hsem
    rw [setSetCompanion_iff, LogicalMatrix.setSetRel_iff] at hsem
    have hbad := hsem (fun i ↦ if i = 1 then 1 else 0) fun ξ hξ ↦ by
      rw [Set.mem_singleton_iff.mp hξ, Term.realize_var]
      rfl
    obtain ⟨δ, hδ, hδD⟩ := hbad
    rw [Set.mem_singleton_iff.mp hδ] at hδD
    simp only [binConnSchema_realize_fin2, Term.realize_var, fin2AndMatrix,
      Set.mem_singleton_iff] at hδD
    exact absurd hδD (by decide)
  exact ⟨hfin, hsound, hnot_disj, hprov, hunsound⟩

end Examples

end MatrixLogic
