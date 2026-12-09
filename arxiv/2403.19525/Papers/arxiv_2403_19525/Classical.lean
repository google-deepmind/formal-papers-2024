module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Mojtahedi, Konstantinos
   Papafilippou, "Projectivity meets Uniform Post-Interpolant: Classical and Intuitionistic
   Logic", arXiv:2403.19525, https://arxiv.org/abs/2403.19525. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19525.Prerequisites.Logic.Intuitionistic.UniformInterpolation
public import Papers.arxiv_2403_19525.Defs

import PaperLib.Logic.Intuitionistic.Intermediate
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TFAE

/-!
# Relative Projectivity and Unitary Unification for Classical Propositional Logic

Formalization of relative parametric projectivity for classical propositional logic (CPC) and its
parametric extensions (`cpcExt E`): semantic positivity and negativity of atomic propositions,
syntactic characterization of positivity via substitution of `⊤`, the positivity-inducing
substitution `positSubst`, equivalence of classical unifiability, Ghilardi projectivity, and
triviality of the classical uniform post-interpolant, universal `par`-projectivity of all formulas
in classical logic, and unitary unification type for all `par`-extensions of classical logic.

## Main declarations

- `IsPositiveInVar`, `isPositiveInVar_def`,
  `IsNegativeInVar`, `isNegativeInVar_def`, `isPositiveInVar_of_not_mem_varSet`:
  semantic positivity and negativity of atoms in Boolean valuations.
- `substTop`, `substTop_def`, `substTop_apply_self`, `substTop_apply_ne`,
  `isPositiveInVar_iff_classicIntProvable_imp_substTop`:
  characterization of positivity of a variable `x` in `A` as `∅ ⊢_CPC A → A[x := ⊤]`.
- `positSubst`, `positSubst_def`, `positSubst_apply_self`, `positSubst_apply_ne`,
  `isAIdentity_positSubst`, `isPositiveInVar_positSubst`,
  `isPositiveInVar_positSubst_of_isPositiveInVar`:
  the `A`-identity substitution `θ^A_x` making `x` positive in `θ^A_x(A)` while preserving all
  previously positive variables.
- `projUnifierOfUnifierCpc`, `projUnifierOfUnifierCpc_def`, `projUnifierOfUnifierCpc_apply`,
  `isProjectiveEFier_projUnifierOfUnifierCpc`,
  `tfae_classic_unifiable_projective_uniformPostInterpolant`:
  equivalence of classical unifiability, classical projectivity, and triviality of the classical
  uniform post-interpolant over `parAtomSet`.
- `isClassicUniformPostInterpolant_imp_top`, `isClassicUniformPostInterpolant_imp_top_canonical`:
  for any classical uniform post-interpolant `B` of `A` over `parAtomSet`, the classical uniform
  post-interpolant of `B → A` over `parAtomSet` is `⊤`.
- `isProjective_classicUniformPostInterpolant_imp`,
  `isProjective_classicUniformPostInterpolant_imp_canonical`,
  `isEProjective_classicUniformPostInterpolant_cpc`, `isParProjective_cpc_all`:
  every formula `A` is `par`-projective in classical logic, and `B → A` is classically projective
  whenever `B` is the classical uniform post-interpolant of `A` over `parAtomSet`.
- `hasUnitaryUnification_cpcExt`, `hasUnitaryUnification_cpc`:
  every `par`-extension `cpcExt E` (`E ∈ ℒ(par)`) of classical logic, and in particular classical
  propositional logic itself, has unitary unification type.

## Source correspondence

- `aiml.tex` (`arXiv:2403.19525v2`, Section 3 `aiml.tex:1885–2024`):
  - Positivity and negativity definitions: `IsPositiveInVar`, `IsNegativeInVar`.
  - Lemma 3 (`aiml.tex:1894–1907`): `isPositiveInVar_iff_classicIntProvable_imp_substTop`.
  - Substitution `θ^A_x`: `positSubst`, `isAIdentity_positSubst`.
  - Lemma 4 (`aiml.tex:1915–1953`): `isPositiveInVar_positSubst`,
    `isPositiveInVar_positSubst_of_isPositiveInVar`.
  - Lemma 5 (`aiml.tex:1959–1987`): `projUnifierOfUnifierCpc`,
    `isProjectiveEFier_projUnifierOfUnifierCpc`,
    `tfae_classic_unifiable_projective_uniformPostInterpolant`.
  - Lemma 6 (`aiml.tex:1989–1998`): `isClassicUniformPostInterpolant_imp_top`,
    `isClassicUniformPostInterpolant_imp_top_canonical`.
  - Theorem 3 (`aiml.tex:1999–2007`): `isProjective_classicUniformPostInterpolant_imp`,
    `isProjective_classicUniformPostInterpolant_imp_canonical`,
    `isEProjective_classicUniformPostInterpolant_cpc`, `isParProjective_cpc_all`.
  - Corollary 1 (`aiml.tex:2010–2024`): `hasUnitaryUnification_cpcExt`, `hasUnitaryUnification_cpc`.
-/

public section

universe u

namespace Papers.arxiv_2403_19525

open IntFormula

/-! ### Semantic Positivity and Negativity in Classical Valuations -/

section Positivity
variable {Var Par : Type u}

/-- An atom `a : Var ⊕ Par` is *positive* in `A` if for all Boolean valuations `I, J` with
`I a ≤ J a` (where `false < true`) and `I b = J b` for all `b ≠ a`, we have
`A.eval I ≤ A.eval J`. -/
@[expose] def IsPositiveInVar (A : IntFormula (Var ⊕ Par)) (a : Var ⊕ Par) : Prop :=
  ∀ I J : Var ⊕ Par → Bool, I a ≤ J a → (∀ b, b ≠ a → I b = J b) → A.eval I ≤ A.eval J

/-- Definitional unfolding of `IsPositiveInVar`. -/
lemma isPositiveInVar_def (A : IntFormula (Var ⊕ Par)) (a : Var ⊕ Par) :
    IsPositiveInVar A a =
      ∀ I J : Var ⊕ Par → Bool, I a ≤ J a → (∀ b, b ≠ a → I b = J b) → A.eval I ≤ A.eval J := rfl

/-- An atom `a : Var ⊕ Par` is *negative* in `A` if for all Boolean valuations `I, J` with
`I a ≤ J a` (where `false < true`) and `I b = J b` for all `b ≠ a`, we have
`A.eval J ≤ A.eval I`. -/
@[expose] def IsNegativeInVar (A : IntFormula (Var ⊕ Par)) (a : Var ⊕ Par) : Prop :=
  ∀ I J : Var ⊕ Par → Bool, I a ≤ J a → (∀ b, b ≠ a → I b = J b) → A.eval J ≤ A.eval I

/-- Definitional unfolding of `IsNegativeInVar`. -/
lemma isNegativeInVar_def (A : IntFormula (Var ⊕ Par)) (a : Var ⊕ Par) :
    IsNegativeInVar A a =
      ∀ I J : Var ⊕ Par → Bool, I a ≤ J a → (∀ b, b ≠ a → I b = J b) → A.eval J ≤ A.eval I := rfl

/-- Pointwise characterization of `IsPositiveInVar` by flipping `a` from `false` to `true`. -/
theorem isPositiveInVar_iff_false_le_true {A : IntFormula (Var ⊕ Par)} {a : Var ⊕ Par} :
    IsPositiveInVar A a ↔
      ∀ I J : Var ⊕ Par → Bool,
        I a = false → J a = true → (∀ b, b ≠ a → I b = J b) → A.eval I ≤ A.eval J := by
  refine ⟨fun h I J hIa hJa hne ↦ h I J (by simp [hIa, hJa]) hne, fun h I J hle hne ↦ ?_⟩
  cases hIa : I a <;> cases hJa : J a
  · have heq : I = J := funext fun b ↦ by
      by_cases hba : b = a
      · rw [hba, hIa, hJa]
      · exact hne b hba
    rw [heq]
  · exact h I J hIa hJa hne
  · rw [hIa, hJa] at hle
    exact (Bool.false_ne_true (Bool.eq_true_of_true_le hle)).elim
  · have heq : I = J := funext fun b ↦ by
      by_cases hba : b = a
      · rw [hba, hIa, hJa]
      · exact hne b hba
    rw [heq]

/-- Pointwise characterization of `IsNegativeInVar` by flipping `a` from `false` to `true`. -/
theorem isNegativeInVar_iff_true_le_false {A : IntFormula (Var ⊕ Par)} {a : Var ⊕ Par} :
    IsNegativeInVar A a ↔
      ∀ I J : Var ⊕ Par → Bool,
        I a = false → J a = true → (∀ b, b ≠ a → I b = J b) → A.eval J ≤ A.eval I := by
  refine ⟨fun h I J hIa hJa hne ↦ h I J (by simp [hIa, hJa]) hne, fun h I J hle hne ↦ ?_⟩
  cases hIa : I a <;> cases hJa : J a
  · have heq : I = J := funext fun b ↦ by
      by_cases hba : b = a
      · rw [hba, hIa, hJa]
      · exact hne b hba
    rw [heq]
  · exact h I J hIa hJa hne
  · rw [hIa, hJa] at hle
    exact (Bool.false_ne_true (Bool.eq_true_of_true_le hle)).elim
  · have heq : I = J := funext fun b ↦ by
      by_cases hba : b = a
      · rw [hba, hIa, hJa]
      · exact hne b hba
    rw [heq]

/-- Any atom not occurring in `A` is vacuously positive in `A`. -/
theorem isPositiveInVar_of_not_mem_varSet {A : IntFormula (Var ⊕ Par)} {a : Var ⊕ Par}
    (ha : a ∉ A.varSet) : IsPositiveInVar A a := by
  intro I J _ hne
  have heval : A.eval I = A.eval J :=
    IntFormula.eval_congr fun b hb ↦ hne b fun hba ↦ ha (hba ▸ hb)
  rw [heval]

/-- Any atom not occurring in `A` is vacuously negative in `A`. -/
theorem isNegativeInVar_of_not_mem_varSet {A : IntFormula (Var ⊕ Par)} {a : Var ⊕ Par}
    (ha : a ∉ A.varSet) : IsNegativeInVar A a := by
  intro I J _ hne
  have heval : A.eval I = A.eval J :=
    IntFormula.eval_congr fun b hb ↦ hne b fun hba ↦ ha (hba ▸ hb)
  rw [heval]

/-- Negation reverses positivity and negativity of an atom. -/
@[simp, grind =] theorem isNegativeInVar_iff_isPositiveInVar_neg {A : IntFormula (Var ⊕ Par)}
    {a : Var ⊕ Par} : IsNegativeInVar A a ↔ IsPositiveInVar A.neg a := by
  simp only [isNegativeInVar_def, isPositiveInVar_def, IntFormula.eval_neg,
    compl_le_compl_iff_le]

/-- Substitution replacing a single variable `x : Var` by `⊤` while fixing all other variables. -/
@[expose] noncomputable def substTop (x : Var) : Var → IntFormula (Var ⊕ Par) := by
  classical
  exact fun y ↦ if y = x then .top else varAtom y

/-- Definitional unfolding of `substTop`. -/
lemma substTop_def (x : Var) :
    substTop (Par := Par) x = fun y ↦ @ite _ (y = x) (Classical.propDecidable _) .top (varAtom y) :=
  rfl

/-- Pointwise evaluation of `substTop x` at `x`. -/
@[simp, grind =] lemma substTop_apply_self (x : Var) :
    (substTop x x : IntFormula (Var ⊕ Par)) = .top := by
  classical
  simp [substTop]

/-- Pointwise evaluation of `substTop x` at `y ≠ x`. -/
@[simp, grind =] lemma substTop_apply_ne {x y : Var} (hy : y ≠ x) :
    (substTop x y : IntFormula (Var ⊕ Par)) = varAtom y := by
  classical
  simp [substTop, hy]

/-- Boolean evaluation of `substApply (substTop x) A` equals evaluating `A` with `Sum.inl x` set
to `true`. -/
theorem eval_substApply_substTop (A : IntFormula (Var ⊕ Par)) (x : Var)
    (I : Var ⊕ Par → Bool) :
    (substApply (substTop x) A).eval I =
      A.eval (fun a ↦ @ite _ (a = .inl x) (Classical.propDecidable _) true (I a)) := by
  classical
  rw [substApply_def, IntFormula.eval_bind]
  refine IntFormula.eval_congr fun a _ ↦ ?_
  cases a with
  | inl y =>
    by_cases hyx : y = x
    · subst hyx
      simp [substLift_inl, substTop_apply_self]
    · simp [substLift_inl, varAtom_def, hyx]
  | inr p =>
    simp [substLift_inr, parAtom_def]

/-- Characterization of positivity of a variable `x` in `A`: `x` is positive in `A` if and only if
`∅ ⊢_CPC A → A[x := ⊤]`. -/
theorem isPositiveInVar_iff_classicIntProvable_imp_substTop
    (A : IntFormula (Var ⊕ Par)) (x : Var) :
    IsPositiveInVar A (.inl x) ↔
      ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
        (A.imp (substApply (substTop x) A)) := by
  rw [← heytingValid_bool_iff_classicIntProvable, heytingValid_iff]
  refine ⟨fun hpos I ↦ ?_, fun hval ↦ isPositiveInVar_iff_false_le_true.mpr fun I J _ hJx hne ↦ ?_⟩
  · rw [IntFormula.eval_imp, eval_substApply_substTop, himp_eq_top_iff]
    let J : Var ⊕ Par → Bool :=
      fun a ↦ @ite _ (a = .inl x) (Classical.propDecidable _) true (I a)
    have hle : I (.inl x) ≤ J (.inl x) := by simp [J]
    have hne : ∀ b, b ≠ .inl x → I b = J b := fun b hb ↦ by simp [J, hb]
    exact hpos I J hle hne
  · have hI := hval I
    rw [IntFormula.eval_imp, eval_substApply_substTop, himp_eq_top_iff] at hI
    have hJeq : (fun a ↦ @ite _ (a = .inl x) (Classical.propDecidable _) true (I a)) = J := by
      funext b
      by_cases hbx : b = .inl x
      · rw [hbx, hJx]; simp
      · simp [hbx, hne b hbx]
    rwa [hJeq] at hI

end Positivity

/-! ### The Positivity-Inducing Substitution `θ^A_x` -/

section PositSubst
variable {Var Par : Type u}

/-- The substitution `θ^A_x` sending `x` to `A ∧ x` and fixing all other variables `y ≠ x`. -/
@[expose] noncomputable def positSubst (A : IntFormula (Var ⊕ Par)) (x : Var) :
    Var → IntFormula (Var ⊕ Par) := by
  classical
  exact fun y ↦ if y = x then A.and (varAtom x) else varAtom y

/-- Definitional unfolding of `positSubst`. -/
lemma positSubst_def (A : IntFormula (Var ⊕ Par)) (x : Var) :
    positSubst A x =
      fun y ↦ @ite _ (y = x) (Classical.propDecidable _) (A.and (varAtom x)) (varAtom y) :=
  rfl

/-- Pointwise evaluation of `positSubst A x` at `x`. -/
@[simp, grind =] lemma positSubst_apply_self (A : IntFormula (Var ⊕ Par)) (x : Var) :
    positSubst A x x = A.and (varAtom x) := by
  classical
  simp [positSubst]

/-- Pointwise evaluation of `positSubst A x` at `y ≠ x`. -/
@[simp, grind =] lemma positSubst_apply_ne (A : IntFormula (Var ⊕ Par)) {x y : Var} (hy : y ≠ x) :
    positSubst A x y = varAtom y := by
  classical
  simp [positSubst, hy]

/-- Every substitution `positSubst A x` is an `A`-identity over any background theory `T`. -/
theorem isAIdentity_positSubst (T : Set (IntFormula (Var ⊕ Par)))
    (A : IntFormula (Var ⊕ Par)) (x : Var) :
    IsAIdentity T A (positSubst A x) := by
  refine isAIdentity_iff_vars.mpr fun y ↦ ?_
  by_cases hyx : y = x
  · subst hyx
    rw [positSubst_apply_self]
    refine biimp_of_imp_of_imp (.axC2 A (varAtom y)) ?_
    exact IntProvable.imp_and_iff.mpr
      ⟨.mp (.axI1 A (varAtom y)) (.hyp (Set.mem_insert A T)), .imp_refl (varAtom y)⟩
  · rw [positSubst_apply_ne A hyx]
    exact biimp_refl (varAtom y)

/-- Variable set of `substApply (positSubst A x) A` is contained in `A.varSet`. -/
theorem varSet_substApply_positSubst_subset (A : IntFormula (Var ⊕ Par)) (x : Var) :
    (substApply (positSubst A x) A).varSet ⊆ A.varSet := by
  have haux : ∀ B : IntFormula (Var ⊕ Par),
      B.varSet ⊆ A.varSet → (substApply (positSubst A x) B).varSet ⊆ A.varSet := by
    intro B hB
    induction B with
    | var a =>
      have ha : a ∈ A.varSet := hB (Set.mem_singleton a)
      cases a with
      | inl y =>
        change (positSubst A x y).varSet ⊆ A.varSet
        by_cases hyx : y = x
        · subst hyx
          rw [positSubst_apply_self, IntFormula.varSet_and]
          exact Set.union_subset Set.Subset.rfl (Set.singleton_subset_iff.mpr ha)
        · rw [positSubst_apply_ne A hyx]
          exact Set.singleton_subset_iff.mpr ha
      | inr p =>
        change (parAtom p : IntFormula (Var ⊕ Par)).varSet ⊆ A.varSet
        exact Set.singleton_subset_iff.mpr ha
    | bot => exact Set.empty_subset _
    | and B₁ B₂ ih₁ ih₂ | or B₁ B₂ ih₁ ih₂ | imp B₁ B₂ ih₁ ih₂ =>
      exact Set.union_subset
        (ih₁ (Set.subset_union_left.trans hB))
        (ih₂ (Set.subset_union_right.trans hB))
  exact haux A Set.Subset.rfl

private lemma eval_substApply_positSubst_eq_eval_of_eval_eq_true
    (A : IntFormula (Var ⊕ Par)) (x : Var) (v : Var ⊕ Par → Bool) (hA : A.eval v = true) :
    (substApply (positSubst A x) A).eval v = A.eval v := by
  rw [substApply_def, IntFormula.eval_bind]
  refine IntFormula.eval_congr fun a _ ↦ ?_
  cases a with
  | inl y =>
    by_cases hyx : y = x
    · subst hyx
      simp [substLift_inl, positSubst_apply_self, varAtom_def, hA]
    · simp [substLift_inl, positSubst_apply_ne A hyx, varAtom_def]
  | inr p =>
    simp [substLift_inr, parAtom_def]

/-- The variable `x` is positive in `substApply (positSubst A x) A`. -/
theorem isPositiveInVar_positSubst (A : IntFormula (Var ⊕ Par)) (x : Var) :
    IsPositiveInVar (substApply (positSubst A x) A) (.inl x) := by
  refine isPositiveInVar_iff_false_le_true.mpr fun I J hIx hJx hne ↦ ?_
  cases hIA : A.eval I <;> cases hJA : A.eval J
  · have hsame : (substApply (positSubst A x) A).eval I =
        (substApply (positSubst A x) A).eval J := by
      rw [substApply_def, IntFormula.eval_bind, IntFormula.eval_bind]
      refine IntFormula.eval_congr fun a _ ↦ ?_
      cases a with
      | inl y =>
        by_cases hyx : y = x
        · subst hyx
          simp [substLift_inl, positSubst_apply_self, hIA, hJA]
        · simp [substLift_inl, positSubst_apply_ne A hyx, varAtom_def, hne (.inl y) (by simpa)]
      | inr p =>
        simp [substLift_inr, parAtom_def, hne (.inr p) (by simp)]
    rw [hsame]
  · have hJ : (substApply (positSubst A x) A).eval J = true := by
      rw [eval_substApply_positSubst_eq_eval_of_eval_eq_true A x J hJA, hJA]
    simp [hJ]
  · have hsame : (substApply (positSubst A x) A).eval I =
        (substApply (positSubst A x) A).eval J := by
      rw [substApply_def, IntFormula.eval_bind, IntFormula.eval_bind]
      refine IntFormula.eval_congr fun a _ ↦ ?_
      cases a with
      | inl y =>
        by_cases hyx : y = x
        · subst hyx
          simp [substLift_inl, positSubst_apply_self, varAtom_def, hIA, hJA, hIx]
        · simp [substLift_inl, positSubst_apply_ne A hyx, varAtom_def, hne (.inl y) (by simpa)]
      | inr p =>
        simp [substLift_inr, parAtom_def, hne (.inr p) (by simp)]
    rw [hsame]
  · have hJ : (substApply (positSubst A x) A).eval J = true := by
      rw [eval_substApply_positSubst_eq_eval_of_eval_eq_true A x J hJA, hJA]
    simp [hJ]

/-- Positivity of any atom `a` in `A` is preserved in `substApply (positSubst A x) A`. -/
theorem isPositiveInVar_positSubst_of_isPositiveInVar {A : IntFormula (Var ⊕ Par)} {x : Var}
    {a : Var ⊕ Par} (ha : IsPositiveInVar A a) :
    IsPositiveInVar (substApply (positSubst A x) A) a := by
  by_cases hax : a = .inl x
  · subst hax
    exact isPositiveInVar_positSubst A x
  · refine isPositiveInVar_iff_false_le_true.mpr fun I J hIa hJa hne ↦ ?_
    cases hIA : A.eval I <;> cases hJA : A.eval J
    · let I' : Var ⊕ Par → Bool := fun b ↦ (substLift (positSubst A x) b).eval I
      let J' : Var ⊕ Par → Bool := fun b ↦ (substLift (positSubst A x) b).eval J
      have hI' : (substApply (positSubst A x) A).eval I = A.eval I' := by
        rw [substApply_def, IntFormula.eval_bind]
      have hJ' : (substApply (positSubst A x) A).eval J = A.eval J' := by
        rw [substApply_def, IntFormula.eval_bind]
      rw [hI', hJ']
      refine ha I' J' ?_ ?_
      · cases a with
        | inl y =>
          have hyx : y ≠ x := fun h ↦ hax (by rw [h])
          simp [I', J', substLift_inl, positSubst_apply_ne A hyx, varAtom_def, hIa, hJa]
        | inr p =>
          simp [I', J', substLift_inr, parAtom_def, hIa, hJa]
      · intro b hba
        cases b with
        | inl y =>
          by_cases hyx : y = x
          · subst hyx
            simp [I', J', substLift_inl, positSubst_apply_self, hIA, hJA]
          · simp [I', J', substLift_inl, positSubst_apply_ne A hyx, varAtom_def, hne (.inl y) hba]
        | inr p =>
          simp [I', J', substLift_inr, parAtom_def, hne (.inr p) hba]
    · have hJ : (substApply (positSubst A x) A).eval J = true := by
        rw [eval_substApply_positSubst_eq_eval_of_eval_eq_true A x J hJA, hJA]
      simp [hJ]
    · have hle : A.eval I ≤ A.eval J := ha I J (by simp [hIa, hJa]) hne
      rw [hIA, hJA] at hle
      exact (Bool.false_ne_true (Bool.eq_true_of_true_le hle)).elim
    · have hJ : (substApply (positSubst A x) A).eval J = true := by
        rw [eval_substApply_positSubst_eq_eval_of_eval_eq_true A x J hJA, hJA]
      simp [hJ]

end PositSubst

/-! ### Classical Unifiability, Projectivity, and Uniform Post-Interpolants -/

section ClassicalCharacterizations
variable {Var Par : Type u}

/-- Given a formula `A` and a substitution `τ`, define `ε_τ(x) := (A ∧ x) ∨ (¬A ∧ τ(x))`. -/
@[expose] def projUnifierOfUnifierCpc (A : IntFormula (Var ⊕ Par))
    (τ : Var → IntFormula (Var ⊕ Par)) : Var → IntFormula (Var ⊕ Par) :=
  fun x ↦ (A.and (varAtom x)).or (A.neg.and (τ x))

/-- Definitional unfolding of `projUnifierOfUnifierCpc`. -/
lemma projUnifierOfUnifierCpc_def (A : IntFormula (Var ⊕ Par))
    (τ : Var → IntFormula (Var ⊕ Par)) :
    projUnifierOfUnifierCpc A τ = fun x ↦ (A.and (varAtom x)).or (A.neg.and (τ x)) := rfl

/-- Pointwise evaluation of `projUnifierOfUnifierCpc`. -/
@[simp, grind =] lemma projUnifierOfUnifierCpc_apply (A : IntFormula (Var ⊕ Par))
    (τ : Var → IntFormula (Var ⊕ Par)) (x : Var) :
    projUnifierOfUnifierCpc A τ x = (A.and (varAtom x)).or (A.neg.and (τ x)) := rfl

/-- Whenever `τ` classically unifies `A`, `projUnifierOfUnifierCpc A τ` is a classical projective
unifier of `A`. -/
theorem isProjectiveEFier_projUnifierOfUnifierCpc {A : IntFormula (Var ⊕ Par)}
    {τ : Var → IntFormula (Var ⊕ Par)}
    (hτ : IsUnifier (ClassicIntProvable.dneSet (Var ⊕ Par)) A τ) :
    IsProjectiveEFier (ClassicIntProvable.dneSet (Var ⊕ Par)) .top A
      (projUnifierOfUnifierCpc A τ) := by
  have hτ_val : ∀ v : Var ⊕ Par → Bool, (substApply τ A).eval v = true := by
    have hcp : ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (substApply τ A) :=
      intProvable_dneSet_iff.mp hτ
    exact (heytingValid_bool_iff_classicIntProvable _).mpr hcp
  refine ⟨isAIdentity_iff_vars.mpr fun x ↦ ?_, isUnifier_iff_isEFier_top.mp ?_⟩
  · rw [IntProvable.insert_iff, intProvable_dneSet_iff,
      ← heytingValid_bool_iff_classicIntProvable, heytingValid_iff]
    intro v
    rw [IntFormula.eval_imp, himp_eq_top_iff]
    cases hA : A.eval v
    · simp
    · simp [projUnifierOfUnifierCpc_apply, IntFormula.eval_biimp, hA]
  · rw [isUnifier_def, intProvable_dneSet_iff,
      ← heytingValid_bool_iff_classicIntProvable, heytingValid_iff]
    intro v
    rw [substApply_def, IntFormula.eval_bind]
    cases hA : A.eval v
    · have hcongr : A.eval (fun a ↦ (substLift (projUnifierOfUnifierCpc A τ) a).eval v) =
          A.eval (fun a ↦ (substLift τ a).eval v) := by
        refine IntFormula.eval_congr fun a _ ↦ ?_
        cases a with
        | inl y => simp [substLift_inl, projUnifierOfUnifierCpc_apply, hA]
        | inr p => simp [substLift_inr, parAtom_def]
      rw [hcongr]
      simpa [substApply_def, IntFormula.eval_bind] using hτ_val v
    · have hcongr : A.eval (fun a ↦ (substLift (projUnifierOfUnifierCpc A τ) a).eval v) =
          A.eval v := by
        refine IntFormula.eval_congr fun a _ ↦ ?_
        cases a with
        | inl y => simp [substLift_inl, projUnifierOfUnifierCpc_apply, varAtom_def, hA]
        | inr p => simp [substLift_inr, parAtom_def]
      rw [hcongr, hA]
      rfl

private lemma isClassicUniformPostInterpolant_of_isEProjective_cpc
    {A E : IntFormula (Var ⊕ Par)} (hE : IsParametric E)
    (hproj : IsEProjective (ClassicIntProvable.dneSet (Var ⊕ Par)) E A) :
    A.IsClassicUniformPostInterpolant (parAtomSet Var Par) E := by
  rcases hproj with ⟨θ, hid, hef⟩
  refine ⟨hE, intProvable_dneSet_iff.mp (IsProjectiveEFier.imp_target ⟨hid, hef⟩),
    fun C hC hAC ↦ ?_⟩
  have hAC' : IntProvable (ClassicIntProvable.dneSet (Var ⊕ Par)) (A.imp C) :=
    intProvable_dneSet_iff.mpr hAC
  have hθAC : IntProvable (ClassicIntProvable.dneSet (Var ⊕ Par))
      ((substApply θ A).imp C) := by
    simpa only [substApply_imp, substApply_of_isParametric θ hC] using
      isParamSubstClosed_dneSet θ hAC'
  exact intProvable_dneSet_iff.mp (hef.and_elim_right.imp_trans hθAC)

private lemma exists_isUnifier_cpc_of_isClassicUniformPostInterpolant_top
    {A : IntFormula (Var ⊕ Par)}
    (huap : A.IsClassicUniformPostInterpolant (parAtomSet Var Par) .top) :
    ∃ θ, IsUnifier (ClassicIntProvable.dneSet (Var ⊕ Par)) A θ := by
  classical
  have hind : ∀ (n : ℕ) (B : IntFormula (Var ⊕ Par)),
      (B.varList.toFinset.filter fun a ↦
        match a with
        | .inl x => ¬ IsPositiveInVar B (.inl x)
        | .inr _ => False).card ≤ n →
      B.IsClassicUniformPostInterpolant (parAtomSet Var Par) .top →
      ∃ θ, IsUnifier (ClassicIntProvable.dneSet (Var ⊕ Par)) B θ := by
    intro n
    induction n with
    | zero =>
      intro B hcard hB
      have hpos : ∀ x : Var, IsPositiveInVar B (.inl x) := by
        intro x
        by_cases hx : (Sum.inl x : Var ⊕ Par) ∈ B.varSet
        · by_contra hnp
          have hmem : (Sum.inl x : Var ⊕ Par) ∈ B.varList.toFinset.filter (fun a ↦
              match a with
              | .inl y => ¬ IsPositiveInVar B (.inl y)
              | .inr _ => False) := by
            simp [List.mem_toFinset, IntFormula.mem_varList_iff, hx, hnp]
          have hpos_card : 0 < (B.varList.toFinset.filter (fun a ↦
              match a with
              | .inl y => ¬ IsPositiveInVar B (.inl y)
              | .inr _ => False)).card := Finset.card_pos.mpr ⟨.inl x, hmem⟩
          omega
        · exact isPositiveInVar_of_not_mem_varSet hx
      let τ : Var → IntFormula (Var ⊕ Par) := fun _ ↦ .top
      have hτ_par : (substApply τ B).varSet ⊆ parAtomSet Var Par := by
        have haux : ∀ C : IntFormula (Var ⊕ Par),
            (substApply τ C).varSet ⊆ parAtomSet Var Par := by
          intro C
          induction C with
          | var a =>
            cases a with
            | inl _ => simp [τ, substApply_def]
            | inr p => exact isParametric_parAtom p
          | bot => exact Set.empty_subset _
          | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
            exact Set.union_subset ih₁ ih₂
        exact haux B
      have hB_imp_τ : ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
          (B.imp (substApply τ B)) := by
        rw [← heytingValid_bool_iff_classicIntProvable, heytingValid_iff]
        intro v
        rw [IntFormula.eval_imp, himp_eq_top_iff, substApply_def, IntFormula.eval_bind]
        have hstep : ∀ (l : List (Var ⊕ Par)) (I : Var ⊕ Par → Bool),
            B.eval I ≤ B.eval (fun a ↦
              match a with
              | .inl x => if .inl x ∈ l then true else I (.inl x)
              | .inr p => I (.inr p)) := by
          intro l
          induction l with
          | nil =>
            intro I
            have heq : (fun a ↦ match a with
                | .inl x => if (Sum.inl x : Var ⊕ Par) ∈ ([] : List (Var ⊕ Par)) then true
                    else I (.inl x)
                | .inr p => I (.inr p)) = I := by
              funext a; cases a <;> rfl
            rw [heq]
          | cons a l ihl =>
            intro I
            let I₁ : Var ⊕ Par → Bool := fun b ↦
              match b with
              | .inl x => if .inl x ∈ l then true else I (.inl x)
              | .inr p => I (.inr p)
            let I₂ : Var ⊕ Par → Bool := fun b ↦
              match b with
              | .inl x => if .inl x ∈ a :: l then true else I (.inl x)
              | .inr p => I (.inr p)
            have h1 : B.eval I ≤ B.eval I₁ := ihl I
            refine h1.trans ?_
            cases a with
            | inl x =>
              refine hpos x I₁ I₂ ?_ ?_
              · simp [I₁, I₂]
              · intro b hbx
                cases b with
                | inl y =>
                  have hyx : y ≠ x := fun h ↦ hbx (by rw [h])
                  simp [I₁, I₂, hyx]
                | inr p => rfl
            | inr p =>
              have heq : I₁ = I₂ := by
                funext b
                cases b with
                | inl y => simp [I₁, I₂]
                | inr q => rfl
              rw [heq]
        have hle := hstep B.varList v
        have hcongr : B.eval (fun a ↦ match a with
              | .inl x => if .inl x ∈ B.varList then true else v (.inl x)
              | .inr p => v (.inr p)) =
            B.eval (fun a ↦ (substLift τ a).eval v) := by
          refine IntFormula.eval_congr fun a ha ↦ ?_
          cases a with
          | inl x =>
            have hxmem : (Sum.inl x : Var ⊕ Par) ∈ B.varList := IntFormula.mem_varList_iff.mpr ha
            simp [hxmem, substLift_inl, τ]
          | inr p =>
            simp [substLift_inr, parAtom_def]
        rwa [hcongr] at hle
      have htop_imp : ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
          (IntFormula.top.imp (substApply τ B)) :=
        hB.2.2 (substApply τ B) hτ_par hB_imp_τ
      exact ⟨τ, intProvable_dneSet_iff.mpr (.mp htop_imp IntProvable.top)⟩
    | succ k ih =>
      intro B hcard hB
      let S : Finset (Var ⊕ Par) := B.varList.toFinset.filter fun a ↦
        match a with
        | .inl x => ¬ IsPositiveInVar B (.inl x)
        | .inr _ => False
      have hScard : S.card ≤ k + 1 := hcard
      by_cases hS : S.Nonempty
      · rcases hS with ⟨a, haS⟩
        have haS' := Finset.mem_filter.mp haS
        cases a with
        | inr p => exact haS'.2.elim
        | inl x =>
          let B' : IntFormula (Var ⊕ Par) := substApply (positSubst B x) B
          let S' : Finset (Var ⊕ Par) := B'.varList.toFinset.filter fun a ↦
            match a with
            | .inl y => ¬ IsPositiveInVar B' (.inl y)
            | .inr _ => False
          have hsub : S' ⊆ S.erase (.inl x) := by
            intro a ha
            have ha' := Finset.mem_filter.mp ha
            cases a with
            | inr p => exact ha'.2.elim
            | inl y =>
              have hyx : y ≠ x := by
                intro h
                subst h
                exact ha'.2 (isPositiveInVar_positSubst B y)
              have hy_var : (Sum.inl y : Var ⊕ Par) ∈ B.varSet :=
                varSet_substApply_positSubst_subset B x
                  (IntFormula.mem_varList_iff.mp (List.mem_toFinset.mp ha'.1))
              have hy_np : ¬ IsPositiveInVar B (.inl y) := fun hpy ↦
                ha'.2 (isPositiveInVar_positSubst_of_isPositiveInVar hpy)
              refine Finset.mem_erase.mpr ⟨by simpa, Finset.mem_filter.mpr ?_⟩
              exact ⟨List.mem_toFinset.mpr (IntFormula.mem_varList_iff.mpr hy_var), hy_np⟩
          have hcard' : S'.card ≤ k := by
            have h1 : S'.card ≤ (S.erase (.inl x)).card := Finset.card_le_card hsub
            have h2 : (S.erase (.inl x)).card = S.card - 1 := Finset.card_erase_of_mem haS
            have hpos_S : 1 ≤ S.card := Finset.one_le_card.mpr ⟨.inl x, haS⟩
            omega
          have hBB' : ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (B.imp B') :=
            intProvable_dneSet_iff.mp
              ((isAIdentity_positSubst (ClassicIntProvable.dneSet (Var ⊕ Par)) B x).imp_apply_self)
          have hB'_uap : B'.IsClassicUniformPostInterpolant (parAtomSet Var Par) .top :=
            ⟨isParametric_top, .mp (.axI1 _ _) IntProvable.top,
              fun C hC hB'C ↦ hB.2.2 C hC (IntProvable.imp_trans hBB' hB'C)⟩
          obtain ⟨γ, hγ⟩ := ih B' hcard' hB'_uap
          refine ⟨substComp γ (positSubst B x), ?_⟩
          rw [isUnifier_def, substApply_substComp]
          exact hγ
      · have hS0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS)
        exact ih B (show S.card ≤ k by omega) hB
  exact hind _ A le_rfl huap

/-- **Classical Unifiability–Projectivity–Interpolant Equivalence**: for every formula `A` in the
two-sorted parametric language over classical propositional logic, the following are equivalent:
1. `A` is classically unifiable;
2. `A` is classically projective (Ghilardi projective);
3. `⊤` is a classical uniform post-interpolant of `A` over `parAtomSet`. -/
theorem tfae_classic_unifiable_projective_uniformPostInterpolant
    (A : IntFormula (Var ⊕ Par)) :
    List.TFAE
      [∃ θ, IsUnifier (ClassicIntProvable.dneSet (Var ⊕ Par)) A θ,
       IsProjective (ClassicIntProvable.dneSet (Var ⊕ Par)) A,
       A.IsClassicUniformPostInterpolant (parAtomSet Var Par) .top] := by
  tfae_have 1 → 2 := fun ⟨τ, hτ⟩ ↦
    ⟨projUnifierOfUnifierCpc A τ, isProjectiveEFier_projUnifierOfUnifierCpc hτ⟩
  tfae_have 2 → 3 := fun hproj ↦
    isClassicUniformPostInterpolant_of_isEProjective_cpc isParametric_top hproj
  tfae_have 3 → 1 := exists_isUnifier_cpc_of_isClassicUniformPostInterpolant_top
  tfae_finish

/-- If `B` is a classical uniform post-interpolant of `A` over `parAtomSet`, then `⊤` is a
classical uniform post-interpolant of `B → A` over `parAtomSet`. -/
theorem isClassicUniformPostInterpolant_imp_top {A B : IntFormula (Var ⊕ Par)}
    (hB : A.IsClassicUniformPostInterpolant (parAtomSet Var Par) B) :
    (B.imp A).IsClassicUniformPostInterpolant (parAtomSet Var Par) .top := by
  refine ⟨isParametric_top, .mp (.axI1 _ _) IntProvable.top, fun E hE hBAE ↦ ?_⟩
  have hAE : ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp E) :=
    IntProvable.imp_trans (.axI1 A B) hBAE
  have hBE : ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (B.imp E) :=
    hB.2.2 E hE hAE
  have hnegB_imp_BA : ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
      (B.neg.imp (B.imp A)) := by
    rw [← heytingValid_bool_iff_classicIntProvable, heytingValid_iff]
    intro v
    rw [IntFormula.eval_imp, IntFormula.eval_imp, IntFormula.eval_neg, himp_eq_top_iff]
    cases B.eval v <;> simp
  have hnegBE : ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (B.neg.imp E) :=
    IntProvable.imp_trans hnegB_imp_BA hBAE
  have hE_prov : ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par))) E :=
    .mp (.mp (.mp (.axD3 B B.neg E) hBE) hnegBE) (ClassicIntProvable.em B)
  exact .mp (.axI1 E .top) hE_prov

/-- Canonical instance of `isClassicUniformPostInterpolant_imp_top` for
`A.classicUniformPostInterpolant (parAtomSet Var Par)`. -/
theorem isClassicUniformPostInterpolant_imp_top_canonical (A : IntFormula (Var ⊕ Par)) :
    ((A.classicUniformPostInterpolant (parAtomSet Var Par)).imp A).IsClassicUniformPostInterpolant
      (parAtomSet Var Par) .top :=
  isClassicUniformPostInterpolant_imp_top
    (A.classicUniformPostInterpolant_spec (parAtomSet Var Par))

end ClassicalCharacterizations

/-! ### Universal `par`-Projectivity in Classical Logic -/

section UniversalProjectivity
variable {Var Par : Type u}

/-- Whenever `B` is a classical uniform post-interpolant of `A` over `parAtomSet`, the implication
`B → A` is classically projective. -/
theorem isProjective_classicUniformPostInterpolant_imp {A B : IntFormula (Var ⊕ Par)}
    (hB : A.IsClassicUniformPostInterpolant (parAtomSet Var Par) B) :
    IsProjective (ClassicIntProvable.dneSet (Var ⊕ Par)) (B.imp A) :=
  ((tfae_classic_unifiable_projective_uniformPostInterpolant (B.imp A)).out 3 2).mp
    (isClassicUniformPostInterpolant_imp_top hB)

/-- For every formula `A`, `(A.classicUniformPostInterpolant (parAtomSet Var Par)) → A` is
classically projective. -/
theorem isProjective_classicUniformPostInterpolant_imp_canonical
    (A : IntFormula (Var ⊕ Par)) :
    IsProjective (ClassicIntProvable.dneSet (Var ⊕ Par))
      ((A.classicUniformPostInterpolant (parAtomSet Var Par)).imp A) :=
  isProjective_classicUniformPostInterpolant_imp
    (A.classicUniformPostInterpolant_spec (parAtomSet Var Par))

/-- Whenever `B` is a classical uniform post-interpolant of `A` over `parAtomSet`, `A` is
`B`-projective in classical propositional logic. -/
theorem isEProjective_classicUniformPostInterpolant_cpc {A B : IntFormula (Var ⊕ Par)}
    (hB : A.IsClassicUniformPostInterpolant (parAtomSet Var Par) B) :
    IsEProjective (ClassicIntProvable.dneSet (Var ⊕ Par)) B A := by
  obtain ⟨θ, hid, hunif⟩ := isProjective_iff.mp (isProjective_classicUniformPostInterpolant_imp hB)
  have hAB : IntProvable (ClassicIntProvable.dneSet (Var ⊕ Par)) (A.imp B) :=
    intProvable_dneSet_iff.mpr hB.2.1
  have hθAB : IntProvable (ClassicIntProvable.dneSet (Var ⊕ Par)) ((substApply θ A).imp B) := by
    simpa only [substApply_imp, substApply_of_isParametric θ hB.1] using
      isParamSubstClosed_dneSet θ hAB
  have hBθA : IntProvable (ClassicIntProvable.dneSet (Var ⊕ Par)) (B.imp (substApply θ A)) := by
    simpa only [isUnifier_def, substApply_imp, substApply_of_isParametric θ hB.1] using hunif
  refine ⟨θ, isAIdentity_iff_vars.mpr fun x ↦ ?_, biimp_of_imp_of_imp hθAB hBθA⟩
  rw [IntProvable.insert_iff]
  have h1 : IntProvable (ClassicIntProvable.dneSet (Var ⊕ Par))
      ((B.imp A).imp ((θ x).biimp (varAtom x))) :=
    IntProvable.insert_iff.mp (hid (.inl x))
  exact (IntProvable.axI1 A B).imp_trans h1

/-- **Universal `par`-Projectivity in Classical Logic**: every formula `A` in
`IntFormula (Var ⊕ Par)` is `par`-projective in classical propositional logic. -/
theorem isParProjective_cpc_all (A : IntFormula (Var ⊕ Par)) :
    IsParProjective (ClassicIntProvable.dneSet (Var ⊕ Par)) A := by
  have hspec := A.classicUniformPostInterpolant_spec (parAtomSet Var Par)
  exact isParProjective_iff.mpr
    ⟨A.classicUniformPostInterpolant (parAtomSet Var Par), hspec.1,
      isEProjective_classicUniformPostInterpolant_cpc hspec⟩

end UniversalProjectivity

/-! ### Unitary Unification Type of Classical `par`-Extensions -/

section UnitaryUnification
variable {Var Par : Type u}

/-- **Unitary Unification for Classical `par`-Extensions**: for every parametric formula
`E ∈ ℒ(par)`, the classical `par`-extension `cpcExt E` has unitary unification type. -/
theorem hasUnitaryUnification_cpcExt {E : IntFormula (Var ⊕ Par)} (hE : IsParametric E) :
    HasUnitaryUnification (cpcExt E) := by
  intro A ⟨γ, hγ⟩
  have hγ_imp : IsUnifier (ClassicIntProvable.dneSet (Var ⊕ Par)) (E.imp A) γ := by
    rw [isUnifier_def, substApply_imp, substApply_of_isParametric γ hE, intProvable_dneSet_iff]
    exact intProvable_cpcExt_iff.mp hγ
  have hproj : IsProjective (ClassicIntProvable.dneSet (Var ⊕ Par)) (E.imp A) :=
    ⟨projUnifierOfUnifierCpc (E.imp A) γ, isProjectiveEFier_projUnifierOfUnifierCpc hγ_imp⟩
  obtain ⟨θ, hid, hunif⟩ := isProjective_iff.mp hproj
  have hθ_unif : IsUnifier (cpcExt E) A θ := by
    rw [isUnifier_def, intProvable_cpcExt_iff]
    have hθ' : ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
        (substApply θ (E.imp A)) := intProvable_dneSet_iff.mp hunif
    simpa only [substApply_imp, substApply_of_isParametric θ hE] using hθ'
  have hθ_id : IsAIdentity (cpcExt E) A θ := by
    refine isAIdentity_iff_vars.mpr fun x ↦ ?_
    rw [IntProvable.insert_iff, intProvable_cpcExt_iff]
    have h1 : ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
        ((E.imp A).imp ((θ x).biimp (varAtom x))) :=
      intProvable_dneSet_iff.mp (IntProvable.insert_iff.mp (hid (.inl x)))
    have h2 : ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
        (E.imp (A.imp (E.imp A))) :=
      .mp (.axI1 _ _) (.axI1 A E)
    rw [← ClassicIntProvable.insert_iff, ← ClassicIntProvable.insert_iff]
    exact .mp (h1.mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
      (.mp (.mp (h2.mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
        (.hyp (Set.mem_insert _ _)))
  exact ⟨θ, IsProjectiveEFier.isCompleteUnifierSet_singleton (isParamSubstClosed_cpcExt hE)
    ⟨hθ_id, isUnifier_iff_isEFier_top.mp hθ_unif⟩⟩

/-- Classical propositional logic itself has unitary unification type. -/
theorem hasUnitaryUnification_cpc :
    HasUnitaryUnification (ClassicIntProvable.dneSet (Var ⊕ Par)) := by
  intro A ⟨γ, hγ⟩
  exact ⟨projUnifierOfUnifierCpc A γ,
    (isProjectiveEFier_projUnifierOfUnifierCpc hγ).isCompleteUnifierSet_singleton
      isParamSubstClosed_dneSet⟩

end UnitaryUnification

end Papers.arxiv_2403_19525
