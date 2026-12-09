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

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

/-!
# Kripke Semantics of Relative Projectivity for Intuitionistic Propositional Logic

Semantic characterization of parametric relative projectivity in intuitionistic propositional logic
(IPC) via extendability of finite rooted Kripke posets, following Ghilardi's substitution
construction: failure of `par`-projectivity for excluded middle `x ∨ ¬x` via the intuitionistic
disjunction property, `B`-extendability and `Γ`-extendability on finite rooted Kripke posets
(with universe-transfer invariance), Ghilardi's step and iterated substitutions `ghilardiStepSubst`
and `ghilardiSubst` over the reverse-inclusion-ordered powerset of variables, Ghilardi's
`par`-variant validity lemma, the equivalence of `E`-projectivity and `E`-extendability for all
parametric formulas `E ∈ ℒ(par)` (and consequently `Γ`-projectivity and `Γ`-extendability), and
the reduction of `par`-projectivity of `A` to standard Ghilardi projectivity of
`A.intUniformPostInterpolant (parAtomSet Var Par) → A`.

## Main declarations

- `isIntUniformPostInterpolant_em_top`,
  `isUnifier_em_ipc_iff`, `not_exists_mgu_em_ipc`, `not_isProjective_ipc_em`,
  `not_isParProjective_ipc_em`: failure of `par`-projectivity for `x ∨ ¬x` in IPC.
- `valid_iff_of_isEquivOn`, `exists_kripkeIso_type0`, `kripkeSubst_isVariantOn_parAtomSet`,
  `kripkeSubst_isVariantOn_of_isAIdentity`: Kripke equivalence, universe shrinking, and pullback
  variant preservation.
- `IsBExtendable`, `IsBExtendable.exists_variant_valid`, `isBExtendable_iff_forall_univ`,
  `IsBExtendable.of_biimp_target`, `IsGammaExtendable`: Kripke-model `B`-extendability and
  `Γ`-extendability.
- `ghilardiStepSubst`, `isAIdentity_ghilardiStepSubst`, `varFinset`, `ghilardiSubsetList`,
  `ghilardiSubsetList_index_le_of_subset`, `ghilardiListSubst`, `ghilardiSubst`,
  `isAIdentity_ghilardiSubst`: Ghilardi's substitutions and reverse-inclusion subset ordering.
- `valid_ghilardiSubst_of_isVariantOn_kripkeSubst`, `valid_ghilardiSubst_of_isVariantOn`,
  `valid_ghilardiSubst_of_isVariantOn_of_weaklyValid`: Ghilardi's `par`-variant validity lemma.
- `isProjectiveEFier_ghilardiSubst_of_isBExtendable`, `isEProjective_ipc_iff_isBExtendable`,
  `isGammaProjective_ipc_iff_isGammaExtendable`, `isParProjective_ipc_iff_exists_isBExtendable`,
  `isProjective_ipc_iff_isBExtendable_top`: equivalence of `E`-projectivity and `E`-extendability.
- `isParProjective_ipc_iff_isProjective_imp_of_isIntUniformPostInterpolant`,
  `isParProjective_ipc_iff_isProjective_biimp_of_isIntUniformPostInterpolant`,
  `isParProjective_ipc_iff_isProjective_postInterpolant`: equivalence between `par`-projectivity
  of `A` and standard projectivity of `uap(A, par) → A` (and `A ↔ uap(A, par)`).

## Source correspondence

- `aiml.tex` (`arXiv:2403.19525v2`, Section 4):
  - Non-example `x ∨ ¬x`: `isIntUniformPostInterpolant_em_top`, `isUnifier_em_ipc_iff`,
    `not_exists_mgu_em_ipc`, `not_isProjective_ipc_em`, `not_isParProjective_ipc_em`.
  - Definition 1 (`aiml.tex:2064–2083`): `IsBExtendable`, `IsGammaExtendable`.
  - Ghilardi substitutions `θ_A^X` and `θ_A`: `ghilardiStepSubst`, `ghilardiSubsetList`,
    `ghilardiSubst`.
  - Lemma 7 (`aiml.tex:2156–2188`): `valid_ghilardiSubst_of_isVariantOn_kripkeSubst`,
    `valid_ghilardiSubst_of_isVariantOn_of_weaklyValid`.
  - Theorem 4 (`aiml.tex:2098–2137`): `isEProjective_ipc_iff_isBExtendable`,
    `isGammaProjective_ipc_iff_isGammaExtendable`.
  - Corollary 2 (`aiml.tex:2139–2151`): `isParProjective_ipc_iff_isProjective_postInterpolant`,
    `isParProjective_ipc_iff_isProjective_imp_of_isIntUniformPostInterpolant`.
-/

public section

universe u v w

namespace Papers.arxiv_2403_19525

open IntFormula

/-! ### Non-Example: Failure of `par`-Projectivity for `x ∨ ¬x` in IPC -/

section NonExampleEM
variable {Var Par : Type u}

private theorem not_intProvable_empty_bot :
    ¬ IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) .bot := by
  intro h
  let K₀ : RootedKripkePoset.{u, 0} (Var ⊕ Par) :=
    { World := PUnit
      root := PUnit.unit
      root_le' := fun _ ↦ le_rfl
      val := fun _ ↦ ⊤ }
  exact IntProvable.valid_of_empty h K₀ PUnit.unit

/-- `⊤` is an intuitionistic uniform post-interpolant of `x ∨ ¬x` over `parAtomSet Var Par`. -/
theorem isIntUniformPostInterpolant_em_top (x : Var) :
    ((varAtom x : IntFormula (Var ⊕ Par)).or (varAtom x).neg).IsIntUniformPostInterpolant
      (parAtomSet Var Par) .top := by
  refine ⟨isParametric_top, .mp (.axI1 _ _) .top, fun χ hχ hAχ ↦ ?_⟩
  let θ₁ : Var → IntFormula (Var ⊕ Par) := fun _ ↦ .top
  have hsub : IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
      ((substApply θ₁ ((varAtom x).or (varAtom x).neg)).imp (substApply θ₁ χ)) :=
    isParamSubstClosed_empty θ₁ hAχ
  rw [substApply_of_isParametric θ₁ hχ] at hsub
  have hθ₁A : IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
      (substApply θ₁ ((varAtom x).or (varAtom x).neg)) :=
    .mp (.axD1 _ _) .top
  exact .mp (.axI1 _ _) (.mp hsub hθ₁A)

/-- Characterization of intuitionistic unifiers of `x ∨ ¬x` via the disjunction property:
`θ` unifies `x ∨ ¬x` iff `∅ ⊢_IPC θ x` or `∅ ⊢_IPC ¬(θ x)`. -/
theorem isUnifier_em_ipc_iff {x : Var} {θ : Var → IntFormula (Var ⊕ Par)} :
    IsUnifier (∅ : Set (IntFormula (Var ⊕ Par))) ((varAtom x).or (varAtom x).neg) θ ↔
      IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (θ x) ∨
        IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (θ x).neg := by
  rw [isUnifier_def, substApply_or, substApply_neg, substApply_varAtom, IntProvable.empty_or_iff]

/-- In intuitionistic propositional logic, `x ∨ ¬x` does not admit a most general unifier
(a singleton complete set of unifiers). -/
theorem not_exists_mgu_em_ipc (x : Var) :
    ¬ ∃ θ : Var → IntFormula (Var ⊕ Par),
      IsCompleteUnifierSet (∅ : Set (IntFormula (Var ⊕ Par)))
        ((varAtom x).or (varAtom x).neg) {θ} := by
  rintro ⟨θ, hunif, hcomp⟩
  have hθ : IsUnifier (∅ : Set (IntFormula (Var ⊕ Par))) ((varAtom x).or (varAtom x).neg) θ :=
    hunif θ (Set.mem_singleton θ)
  rcases isUnifier_em_ipc_iff.mp hθ with hpos | hneg
  · let θ₂ : Var → IntFormula (Var ⊕ Par) := fun _ ↦ .bot
    have hθ₂ : IsUnifier (∅ : Set (IntFormula (Var ⊕ Par)))
        ((varAtom x).or (varAtom x).neg) θ₂ :=
      isUnifier_em_ipc_iff.mpr (Or.inr (.imp_refl .bot))
    obtain ⟨θ', hθ'mem, σ, hσ⟩ := hcomp θ₂ hθ₂
    have hθ'eq : θ' = θ := Set.mem_singleton_iff.mp hθ'mem
    subst hθ'eq
    have hbot : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) .bot :=
      mp_of_biimp_right (hσ x) (isParamSubstClosed_empty σ hpos)
    exact not_intProvable_empty_bot hbot
  · let θ₁ : Var → IntFormula (Var ⊕ Par) := fun _ ↦ .top
    have hθ₁ : IsUnifier (∅ : Set (IntFormula (Var ⊕ Par)))
        ((varAtom x).or (varAtom x).neg) θ₁ :=
      isUnifier_em_ipc_iff.mpr (Or.inl .top)
    obtain ⟨θ', hθ'mem, σ, hσ⟩ := hcomp θ₁ hθ₁
    have hθ'eq : θ' = θ := Set.mem_singleton_iff.mp hθ'mem
    subst hθ'eq
    have hσθ : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (substApply σ (θ' x)) :=
      mp_of_biimp_left (hσ x) .top
    have hσneg : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (substApply σ (θ' x)).neg :=
      isParamSubstClosed_empty σ hneg
    exact not_intProvable_empty_bot (.mp hσneg hσθ)

/-- In intuitionistic propositional logic, `x ∨ ¬x` is not projective (`⊤`-projective). -/
theorem not_isProjective_ipc_em (x : Var) :
    ¬ IsProjective (∅ : Set (IntFormula (Var ⊕ Par))) ((varAtom x).or (varAtom x).neg) := by
  rintro ⟨θ, hθ⟩
  exact not_exists_mgu_em_ipc x ⟨θ, hθ.isCompleteUnifierSet_singleton isParamSubstClosed_empty⟩

/-- In intuitionistic propositional logic, `x ∨ ¬x` is not `par`-projective. -/
theorem not_isParProjective_ipc_em (x : Var) :
    ¬ IsParProjective (∅ : Set (IntFormula (Var ⊕ Par))) ((varAtom x).or (varAtom x).neg) := by
  intro hpar
  rcases isParProjective_iff.mp hpar with ⟨E, hE, θ, hid, hef⟩
  have hAE : IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
      (((varAtom x).or (varAtom x).neg).imp E) :=
    IsProjectiveEFier.imp_target ⟨hid, hef⟩
  have htopE : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) ((IntFormula.top).imp E) :=
    (isIntUniformPostInterpolant_em_top x).2.2 E hE hAE
  have hEtop : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.biimp .top) :=
    biimp_top_iff.mpr (.mp htopE .top)
  exact not_isProjective_ipc_em x ⟨θ, hid, biimp_trans hef hEtop⟩

end NonExampleEM

/-! ### Kripke-Model Extendability -/

section KripkeExtendability
variable {P : Type u}

/-- Two `S`-equivalent finite rooted Kripke posets validate the exact same formulas whose atoms lie
in `S`. -/
theorem valid_iff_of_isEquivOn {S : Set P} {K₁ : RootedKripkePoset.{u, v} P}
    {K₂ : RootedKripkePoset.{u, w} P} (h : K₁.IsEquivOn S K₂) {φ : IntFormula P}
    (hφ : φ.varSet ⊆ S) : K₁.Valid φ ↔ K₂.Valid φ := by
  rcases h with ⟨e, he⟩
  have hforce : ∀ {ψ : IntFormula P}, ψ.varSet ⊆ S →
      ∀ u : K₁.World, K₁.Forces u ψ ↔ K₂.Forces (e u) ψ := by
    intro ψ hψ
    induction ψ with
    | var a =>
      intro u
      exact he u a (hψ (Set.mem_singleton a))
    | bot => intro _; exact Iff.rfl
    | and _ _ ih₁ ih₂ =>
      intro u
      exact and_congr (ih₁ (Set.subset_union_left.trans hψ) u)
        (ih₂ (Set.subset_union_right.trans hψ) u)
    | or _ _ ih₁ ih₂ =>
      intro u
      exact or_congr (ih₁ (Set.subset_union_left.trans hψ) u)
        (ih₂ (Set.subset_union_right.trans hψ) u)
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro u
      rw [RootedKripkePoset.forces_imp, RootedKripkePoset.forces_imp]
      have h₁ : ψ₁.varSet ⊆ S := Set.subset_union_left.trans hψ
      have h₂ : ψ₂.varSet ⊆ S := Set.subset_union_right.trans hψ
      refine ⟨fun h₁₂ v' huv' hv'₁ ↦ ?_, fun h₁₂ v huv hv₁ ↦ ?_⟩
      · have hle : u ≤ e.symm v' := by
          have := e.symm.monotone huv'
          rwa [e.symm_apply_apply] at this
        have hv'₁' : K₂.Forces (e (e.symm v')) ψ₁ := by
          simpa only [e.apply_symm_apply] using hv'₁
        have hv₁ : K₁.Forces (e.symm v') ψ₁ := (ih₁ h₁ (e.symm v')).mpr hv'₁'
        have hv₂ : K₂.Forces (e (e.symm v')) ψ₂ := (ih₂ h₂ (e.symm v')).mp (h₁₂ hle hv₁)
        simpa only [e.apply_symm_apply] using hv₂
      · exact (ih₂ h₂ v).mpr (h₁₂ (e.monotone huv) ((ih₁ h₁ v).mp hv₁))
  rw [RootedKripkePoset.valid_iff_forces_root, RootedKripkePoset.valid_iff_forces_root,
    ← RootedKripkePoset.orderIso_map_root e]
  exact hforce hφ K₁.root

private def ShrunkWorld (n : ℕ) : Type 0 := Fin n

/-- Every finite rooted Kripke poset in an arbitrary world universe `Type v` is Kripke-isomorphic
to one whose world carrier lives in `Type 0`. -/
theorem exists_kripkeIso_type0 (K : RootedKripkePoset.{u, v} P) :
    ∃ K₀ : RootedKripkePoset.{u, 0} P, K.KripkeIso K₀ := by
  classical
  have instFin : Fintype K.World := Fintype.ofFinite K.World
  let eW : K.World ≃ ShrunkWorld (Fintype.card K.World) := Fintype.equivFin K.World
  let po : PartialOrder (ShrunkWorld (Fintype.card K.World)) :=
    PartialOrder.lift eW.symm eW.symm.injective
  let finW : Finite (ShrunkWorld (Fintype.card K.World)) := Finite.of_equiv K.World eW
  let K₀ : RootedKripkePoset.{u, 0} P :=
    { World := ShrunkWorld (Fintype.card K.World)
      partialOrder := po
      finite := finW
      root := eW K.root
      root_le' := fun w ↦ by
        change eW.symm (eW K.root) ≤ eW.symm w
        rw [Equiv.symm_apply_apply]
        exact K.root_le (eW.symm w)
      val := fun p ↦
        { carrier := {w | eW.symm w ∈ K.val p}
          upper' := fun _ _ hab ha ↦ (K.val p).upper hab ha } }
  let eIso : K.World ≃o K₀.World :=
    { toEquiv := eW
      map_rel_iff' := fun {a b} ↦ by
        change eW.symm (eW a) ≤ eW.symm (eW b) ↔ a ≤ b
        simp only [Equiv.symm_apply_apply] }
  refine ⟨K₀, RootedKripkePoset.kripkeIso_iff.mpr ⟨eIso, fun w p ↦ ?_⟩⟩
  change w ∈ K.val p ↔ eW.symm (eW w) ∈ K.val p
  simp only [Equiv.symm_apply_apply]

end KripkeExtendability

section KripkeExtendabilityParam
variable {Var Par : Type u}

private lemma generated_kripkeIso_of_isVariantOn
    {K₁ : RootedKripkePoset.{u, v} (Var ⊕ Par)} {K₂ : RootedKripkePoset.{u, w} (Var ⊕ Par)}
    (e : K₁.World ≃o K₂.World)
    (hne : ∀ w : K₁.World, w ≠ K₁.root → ∀ a : Var ⊕ Par, w ∈ K₁.val a ↔ e w ∈ K₂.val a)
    {w : K₁.World} (hw : w ≠ K₁.root) :
    (K₁.generated w).KripkeIso (K₂.generated (e w)) := by
  let toFun : (K₁.generated w).World → (K₂.generated (e w)).World :=
    fun u ↦ ⟨e u.1, e.monotone u.2⟩
  let invFun : (K₂.generated (e w)).World → (K₁.generated w).World :=
    fun v ↦ ⟨e.symm v.1, by
      have hle := e.symm.monotone v.2
      rwa [e.symm_apply_apply] at hle⟩
  let eSub : (K₁.generated w).World ≃o (K₂.generated (e w)).World :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.1)
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff }
  refine RootedKripkePoset.kripkeIso_iff.mpr ⟨eSub, fun u a ↦ ?_⟩
  exact hne u.1 (K₁.ne_root_of_le u.2 hw) a

private lemma forces_iff_of_isVariantOn_ne
    {K₁ : RootedKripkePoset.{u, v} (Var ⊕ Par)} {K₂ : RootedKripkePoset.{u, w} (Var ⊕ Par)}
    (e : K₁.World ≃o K₂.World)
    (hne : ∀ w : K₁.World, w ≠ K₁.root → ∀ a : Var ⊕ Par, w ∈ K₁.val a ↔ e w ∈ K₂.val a)
    {w : K₁.World} (hw : w ≠ K₁.root) (φ : IntFormula (Var ⊕ Par)) :
    K₁.Forces w φ ↔ K₂.Forces (e w) φ := by
  rw [← K₁.valid_generated_iff w φ, ← K₂.valid_generated_iff (e w) φ]
  exact (generated_kripkeIso_of_isVariantOn e hne hw).valid_iff φ

/-- Every parametric substitution pullback `kripkeSubst θ` preserves the `par`-variant relation
`IsVariantOn (parAtomSet Var Par)`. -/
theorem kripkeSubst_isVariantOn_parAtomSet (θ : Var → IntFormula (Var ⊕ Par))
    {K₁ : RootedKripkePoset.{u, v} (Var ⊕ Par)} {K₂ : RootedKripkePoset.{u, w} (Var ⊕ Par)}
    (h : K₁.IsVariantOn (parAtomSet Var Par) K₂) :
    (kripkeSubst θ K₁).IsVariantOn (parAtomSet Var Par) (kripkeSubst θ K₂) := by
  rcases h with ⟨e, hne, hroot⟩
  refine ⟨e, fun w hw a ↦ ?_, fun a ha ↦ ?_⟩
  · exact forces_iff_of_isVariantOn_ne e hne hw (substLift θ a)
  · rcases ha with ⟨p, rfl⟩
    exact hroot (.inr p) (inr_mem_parAtomSet p)

/-- If `θ` is an `A`-identity in IPC and `K` weakly validates `A`, then `kripkeSubst θ K` is a
`par`-variant of `K`. -/
theorem kripkeSubst_isVariantOn_of_isAIdentity {A : IntFormula (Var ⊕ Par)}
    {θ : Var → IntFormula (Var ⊕ Par)}
    (hid : IsAIdentity (∅ : Set (IntFormula (Var ⊕ Par))) A θ)
    {K : RootedKripkePoset.{u, v} (Var ⊕ Par)} (hw : K.WeaklyValid A) :
    (kripkeSubst θ K).IsVariantOn (parAtomSet Var Par) K := by
  refine ⟨OrderIso.refl K.World, fun w hne a ↦ ?_, fun a ha ↦ ?_⟩
  · have hbi : IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
        (A.imp ((substLift θ a).biimp (.var a))) :=
      IntProvable.insert_iff.mp (hid a)
    have hKbi : K.Forces w ((substLift θ a).biimp (.var a)) :=
      IntProvable.valid_of_empty hbi K w le_rfl (hw w hne)
    exact (RootedKripkePoset.forces_biimp K w _ _).mp hKbi le_rfl
  · rcases ha with ⟨p, rfl⟩
    exact Iff.rfl

/-- `B`-extendability of a formula `A` (`aiml.tex`, Definition 1, `aiml.tex:2075–2079`):
`∅ ⊢_IPC A → B`, and every finite rooted Kripke poset `K` weakly validating `A` and validating `B`
admits a `par`-variant `K'` validating `A`. -/
@[expose] def IsBExtendable (B A : IntFormula (Var ⊕ Par)) : Prop :=
  IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp B) ∧
    ∀ K : RootedKripkePoset.{u, 0} (Var ⊕ Par), K.WeaklyValid A → K.Valid B →
      ∃ K' : RootedKripkePoset.{u, 0} (Var ⊕ Par),
        K'.IsVariantOn (parAtomSet Var Par) K ∧ K'.Valid A

/-- Definitional unfolding of `IsBExtendable`. -/
lemma isBExtendable_def (B A : IntFormula (Var ⊕ Par)) :
    IsBExtendable B A =
      (IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp B) ∧
        ∀ K : RootedKripkePoset.{u, 0} (Var ⊕ Par), K.WeaklyValid A → K.Valid B →
          ∃ K' : RootedKripkePoset.{u, 0} (Var ⊕ Par),
            K'.IsVariantOn (parAtomSet Var Par) K ∧ K'.Valid A) := rfl

private lemma isVariantOn_of_kripkeIso {X : Set (Var ⊕ Par)}
    {K₁ : RootedKripkePoset.{u, v} (Var ⊕ Par)} {K₂ : RootedKripkePoset.{u, w} (Var ⊕ Par)}
    (h : K₁.KripkeIso K₂) : K₁.IsVariantOn X K₂ := by
  rcases RootedKripkePoset.kripkeIso_iff.mp h with ⟨e, he⟩
  refine ⟨e, fun w _ a ↦ he w a, fun a _ ↦ ?_⟩
  rw [← RootedKripkePoset.orderIso_map_root e]
  exact he K₁.root a

/-- Universe-polymorphic transfer of `IsBExtendable`: the `par`-variant extension property holds
for finite rooted Kripke posets in any world universe `Type v`. -/
theorem IsBExtendable.exists_variant_valid {B A : IntFormula (Var ⊕ Par)}
    (h : IsBExtendable B A) (K : RootedKripkePoset.{u, v} (Var ⊕ Par))
    (hw : K.WeaklyValid A) (hB : K.Valid B) :
    ∃ K' : RootedKripkePoset.{u, v} (Var ⊕ Par),
      K'.IsVariantOn (parAtomSet Var Par) K ∧ K'.Valid A := by
  obtain ⟨K₀, hiso⟩ := exists_kripkeIso_type0 K
  obtain ⟨K₀', hvar0, hK₀'A⟩ := h.2 K₀ ((hiso.weaklyValid_iff A).mp hw) ((hiso.valid_iff B).mp hB)
  have hvar : K.IsVariantOn (parAtomSet Var Par) K₀' :=
    (isVariantOn_of_kripkeIso hiso).trans hvar0.symm
  obtain ⟨S, hS, hX, hiso'⟩ := hvar.exists_withRootVal_iso
  exact ⟨K.withRootVal S hS, (K.withRootVal_isVariantOn S hS hX).symm,
    (hiso'.valid_iff A).mpr hK₀'A⟩

/-- `IsBExtendable` is invariant across world universes `Type v`. -/
theorem isBExtendable_iff_forall_univ {B A : IntFormula (Var ⊕ Par)} :
    IsBExtendable B A ↔
      IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp B) ∧
        ∀ K : RootedKripkePoset.{u, v} (Var ⊕ Par), K.WeaklyValid A → K.Valid B →
          ∃ K' : RootedKripkePoset.{u, v} (Var ⊕ Par),
            K'.IsVariantOn (parAtomSet Var Par) K ∧ K'.Valid A := by
  refine ⟨fun h ↦ ⟨h.1, fun K hw hB ↦ h.exists_variant_valid K hw hB⟩, fun ⟨himp, hall⟩ ↦ ?_⟩
  refine ⟨himp, fun K₀ hw₀ hB₀ ↦ ?_⟩
  let K : RootedKripkePoset.{u, v} (Var ⊕ Par) :=
    { World := ULift.{v} K₀.World
      partialOrder := PartialOrder.lift ULift.down ULift.down_injective
      finite := Finite.of_equiv K₀.World Equiv.ulift.symm
      root := ULift.up K₀.root
      root_le' := fun w ↦ K₀.root_le w.down
      val := fun a ↦
        { carrier := {w | w.down ∈ K₀.val a}
          upper' := fun _ _ hab ha ↦ (K₀.val a).upper hab ha } }
  let e : K₀.World ≃o K.World :=
    { toEquiv := Equiv.ulift.symm
      map_rel_iff' := Iff.rfl }
  have hiso : K₀.KripkeIso K := RootedKripkePoset.kripkeIso_iff.mpr ⟨e, fun _ _ ↦ Iff.rfl⟩
  obtain ⟨K', hvar', hK'A⟩ := hall K ((hiso.weaklyValid_iff A).mp hw₀) ((hiso.valid_iff B).mp hB₀)
  have hvar0 : K₀.IsVariantOn (parAtomSet Var Par) K' :=
    (isVariantOn_of_kripkeIso hiso).trans hvar'.symm
  obtain ⟨S, hS, hX, hiso'⟩ := hvar0.exists_withRootVal_iso
  exact ⟨K₀.withRootVal S hS, (K₀.withRootVal_isVariantOn S hS hX).symm,
    (hiso'.valid_iff A).mpr hK'A⟩

/-- `IsBExtendable` is invariant under intuitionistic provable bi-implication of the target `B`. -/
theorem IsBExtendable.of_biimp_target {B₁ B₂ A : IntFormula (Var ⊕ Par)}
    (hB : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (B₁.biimp B₂)) :
    IsBExtendable B₁ A ↔ IsBExtendable B₂ A := by
  have fwd : ∀ {C₁ C₂ : IntFormula (Var ⊕ Par)},
      IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (C₁.biimp C₂) →
      IsBExtendable C₁ A → IsBExtendable C₂ A := by
    intro C₁ C₂ hC ⟨himp, hext⟩
    refine ⟨himp.imp_trans hC.and_elim_left, fun K hw hC₂ ↦ ?_⟩
    have hC₁ : K.Valid C₁ :=
      (K.valid_iff_forces_root C₁).mpr
        (IntProvable.valid_of_empty hC.and_elim_right K K.root le_rfl (hC₂ K.root))
    exact hext K hw hC₁
  exact ⟨fwd hB, fwd (biimp_symm hB)⟩

/-- `Γ`-extendability of `A`: `A` is `B`-extendable for some parametric formula `B ∈ Γ^par`. -/
@[expose]
def IsGammaExtendable (Γ : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par)) : Prop :=
  ∃ B ∈ parSubset Γ, IsBExtendable B A

/-- Definitional unfolding of `IsGammaExtendable`. -/
lemma isGammaExtendable_def (Γ : Set (IntFormula (Var ⊕ Par))) (A : IntFormula (Var ⊕ Par)) :
    IsGammaExtendable Γ A = ∃ B ∈ parSubset Γ, IsBExtendable B A := rfl

end KripkeExtendabilityParam

/-! ### Ghilardi's Substitutions and `par`-Variant Validity Lemma -/

section GhilardiSubstitutions
variable {Var Par : Type u}

/-- Ghilardi's single-step substitution `θ_A^X`: sends `x ∈ X` to `A → x` and `x ∉ X` to
`A ∧ x`. -/
@[expose] noncomputable def ghilardiStepSubst (X : Set Var) (A : IntFormula (Var ⊕ Par)) :
    Var → IntFormula (Var ⊕ Par) :=
  fun x ↦ @ite (IntFormula (Var ⊕ Par)) (x ∈ X) (Classical.propDecidable _)
    (A.imp (varAtom x)) (A.and (varAtom x))

/-- Definitional unfolding of `ghilardiStepSubst`. -/
lemma ghilardiStepSubst_def (X : Set Var) (A : IntFormula (Var ⊕ Par)) :
    ghilardiStepSubst X A =
      fun x ↦ @ite (IntFormula (Var ⊕ Par)) (x ∈ X) (Classical.propDecidable _)
        (A.imp (varAtom x)) (A.and (varAtom x)) := rfl

/-- Evaluation of `ghilardiStepSubst X A` on a variable `x ∈ X`. -/
@[simp, grind =] theorem ghilardiStepSubst_apply_mem {X : Set Var} {A : IntFormula (Var ⊕ Par)}
    {x : Var} (hx : x ∈ X) : ghilardiStepSubst X A x = A.imp (varAtom x) := by
  classical
  simp only [ghilardiStepSubst, hx, ↓reduceIte]

/-- Evaluation of `ghilardiStepSubst X A` on a variable `x ∉ X`. -/
@[simp, grind =] theorem ghilardiStepSubst_apply_notMem {X : Set Var} {A : IntFormula (Var ⊕ Par)}
    {x : Var} (hx : x ∉ X) : ghilardiStepSubst X A x = A.and (varAtom x) := by
  classical
  simp only [ghilardiStepSubst, hx, ↓reduceIte]

/-- Every Ghilardi single-step substitution `ghilardiStepSubst X A` is an `A`-identity in IPC. -/
theorem isAIdentity_ghilardiStepSubst (X : Set Var) (A : IntFormula (Var ⊕ Par)) :
    IsAIdentity (∅ : Set (IntFormula (Var ⊕ Par))) A (ghilardiStepSubst X A) := by
  classical
  refine isAIdentity_iff_vars.mpr fun x ↦ ?_
  by_cases hx : x ∈ X
  · rw [ghilardiStepSubst_apply_mem hx]
    refine biimp_of_imp_of_imp ?_ (.axI1 (varAtom x) A)
    rw [← IntProvable.insert_iff]
    exact .mp (.hyp (Set.mem_insert _ _))
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert A ∅)))
  · rw [ghilardiStepSubst_apply_notMem hx]
    refine biimp_of_imp_of_imp (.axC2 A (varAtom x)) ?_
    rw [← IntProvable.insert_iff]
    exact .and_intro (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert A ∅)))
      (.hyp (Set.mem_insert _ _))

/-- If `K` does not validate `A` and `x ∉ X`, then `K.root` does not force
`ghilardiStepSubst X A x`. -/
theorem not_forces_root_ghilardiStepSubst_of_notMem {X : Set Var} {A : IntFormula (Var ⊕ Par)}
    {K : RootedKripkePoset.{u, v} (Var ⊕ Par)} (hnA : ¬ K.Valid A) {x : Var} (hx : x ∉ X) :
    ¬ K.Forces K.root (ghilardiStepSubst X A x) := by
  rw [ghilardiStepSubst_apply_notMem hx, RootedKripkePoset.forces_and]
  intro h
  exact hnA ((K.valid_iff_forces_root A).mpr h.1)

/-- If `K` does not validate `A` and `x ∈ X`, then `K.root` forces `ghilardiStepSubst X A x`
iff every non-root world forcing `A` also forces `x`. -/
theorem forces_root_ghilardiStepSubst_iff_of_mem {X : Set Var} {A : IntFormula (Var ⊕ Par)}
    {K : RootedKripkePoset.{u, v} (Var ⊕ Par)} (hnA : ¬ K.Valid A) {x : Var} (hx : x ∈ X) :
    K.Forces K.root (ghilardiStepSubst X A x) ↔
      ∀ w : K.World, w ≠ K.root → K.Forces w A → w ∈ K.val (.inl x) := by
  rw [ghilardiStepSubst_apply_mem hx, RootedKripkePoset.forces_imp]
  refine ⟨fun h w _ hwA ↦ h (K.root_le w) hwA, fun h w _ hwA ↦ ?_⟩
  by_cases hw : w = K.root
  · subst hw
    exact (hnA ((K.valid_iff_forces_root A).mpr hwA)).elim
  · exact h w hw hwA

/-- If `K` does not validate `A` and every `x ∈ X` holds at every non-root world of `K`, then
`K.root` forces `ghilardiStepSubst X A x` iff `x ∈ X` (equivalently,
`(kripkeSubst (ghilardiStepSubst X A) K).root` forces `varAtom x` iff `x ∈ X`). -/
theorem forces_root_ghilardiStepSubst_iff_of_forall_ne_root {X : Set Var}
    {A : IntFormula (Var ⊕ Par)} {K : RootedKripkePoset.{u, v} (Var ⊕ Par)}
    (hnA : ¬ K.Valid A) (hX : ∀ x ∈ X, ∀ w : K.World, w ≠ K.root → w ∈ K.val (.inl x)) (x : Var) :
    K.Forces K.root (ghilardiStepSubst X A x) ↔ x ∈ X := by
  classical
  by_cases hx : x ∈ X
  · simp only [hx, iff_true]
    exact (forces_root_ghilardiStepSubst_iff_of_mem hnA hx).mpr fun w hw _ ↦ hX x hx w hw
  · simp only [hx, iff_false]
    exact not_forces_root_ghilardiStepSubst_of_notMem hnA hx

/-- Finite set of variable atoms `x : Var` occurring in a formula `A : IntFormula (Var ⊕ Par)`. -/
@[expose] noncomputable def varFinset (A : IntFormula (Var ⊕ Par)) : Finset Var := by
  classical
  exact (A.varList.filterMap (Sum.elim some (fun _ ↦ none))).toFinset

/-- Definitional unfolding of `varFinset`. -/
lemma varFinset_def (A : IntFormula (Var ⊕ Par)) :
    varFinset A =
      @List.toFinset Var (Classical.decEq Var)
        (A.varList.filterMap (Sum.elim some (fun _ ↦ none))) := rfl

/-- Membership in `varFinset A` coincides with `.inl x ∈ A.varSet`. -/
@[simp, grind =] theorem mem_varFinset_iff {A : IntFormula (Var ⊕ Par)} {x : Var} :
    x ∈ varFinset A ↔ Sum.inl x ∈ A.varSet := by
  classical
  simp only [varFinset, List.mem_toFinset, List.mem_filterMap, IntFormula.mem_varList_iff]
  refine ⟨?_, fun hx ↦ ⟨.inl x, hx, rfl⟩⟩
  rintro ⟨a, ha, hax⟩
  cases a with
  | inl y =>
    simp only [Sum.elim_inl, Option.some.injEq] at hax
    exact hax ▸ ha
  | inr p =>
    simp only [Sum.elim_inr, reduceCtorEq] at hax

/-- Reverse-inclusion-ordered enumeration of the powerset of `varFinset A`, obtained by sorting
`(varFinset A).powerset.toList` in non-increasing order of cardinality. -/
@[expose] noncomputable def ghilardiSubsetList (A : IntFormula (Var ⊕ Par)) : List (Finset Var) :=
  ((varFinset A).powerset.toList).mergeSort (fun s t ↦ decide (t.card ≤ s.card))

/-- Definitional unfolding of `ghilardiSubsetList`. -/
lemma ghilardiSubsetList_def (A : IntFormula (Var ⊕ Par)) :
    ghilardiSubsetList A =
      ((varFinset A).powerset.toList).mergeSort (fun s t ↦ decide (t.card ≤ s.card)) := rfl

/-- `ghilardiSubsetList A` has no duplicate subsets. -/
theorem nodup_ghilardiSubsetList (A : IntFormula (Var ⊕ Par)) :
    (ghilardiSubsetList A).Nodup := by
  rw [ghilardiSubsetList_def]
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

/-- A finite variable set `Y` belongs to `ghilardiSubsetList A` iff `Y ⊆ varFinset A`. -/
@[simp, grind =] theorem mem_ghilardiSubsetList_iff {A : IntFormula (Var ⊕ Par)}
    {Y : Finset Var} : Y ∈ ghilardiSubsetList A ↔ Y ⊆ varFinset A := by
  rw [ghilardiSubsetList_def, (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList,
    Finset.mem_powerset]

/-- Reverse-inclusion ordering of `ghilardiSubsetList A`: if `l[i] ⊆ l[j]` then `j ≤ i`. -/
theorem ghilardiSubsetList_index_le_of_subset (A : IntFormula (Var ⊕ Par))
    {i j : ℕ} (hi : i < (ghilardiSubsetList A).length)
    (hj : j < (ghilardiSubsetList A).length)
    (hsub : (ghilardiSubsetList A)[i] ⊆ (ghilardiSubsetList A)[j]) : j ≤ i := by
  have hpair : (ghilardiSubsetList A).Pairwise (fun s t ↦ decide (t.card ≤ s.card) = true) := by
    rw [ghilardiSubsetList_def]
    exact List.pairwise_mergeSort (le := fun s t : Finset Var ↦ decide (t.card ≤ s.card))
      (fun a b c hab hbc ↦ decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab)))
      (fun a b ↦ Bool.or_eq_true_iff.mpr <| by
        rcases le_total b.card a.card with h | h
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true h))
      _
  by_contra hlt
  have hij : i < j := Nat.lt_of_not_ge hlt
  have hcard : (ghilardiSubsetList A)[j].card ≤ (ghilardiSubsetList A)[i].card :=
    of_decide_eq_true ((List.pairwise_iff_getElem.mp hpair) i j hi hj hij)
  have heq : (ghilardiSubsetList A)[i] = (ghilardiSubsetList A)[j] :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hinj : i = j := by
    have hnd := (List.nodup_iff_injective_getElem.mp (nodup_ghilardiSubsetList A))
    exact congrArg Fin.val (@hnd ⟨i, hi⟩ ⟨j, hj⟩ heq)
  exact Nat.ne_of_lt hij hinj

/-- Iterated composition `θ_A^{X_0} ∘ θ_A^{X_1} ∘ ⋯ ∘ θ_A^{X_k}` along a list of finite
variable sets. -/
@[expose] noncomputable def ghilardiListSubst (A : IntFormula (Var ⊕ Par)) :
    List (Finset Var) → (Var → IntFormula (Var ⊕ Par))
  | [] => substId
  | X :: l => substComp (ghilardiStepSubst (X : Set Var) A) (ghilardiListSubst A l)

/-- Definitional unfolding of `ghilardiListSubst` on `[]`. -/
@[simp, grind =] lemma ghilardiListSubst_nil (A : IntFormula (Var ⊕ Par)) :
    ghilardiListSubst A [] = substId := rfl

/-- Definitional unfolding of `ghilardiListSubst` on `X :: l`. -/
@[simp, grind =] lemma ghilardiListSubst_cons (A : IntFormula (Var ⊕ Par)) (X : Finset Var)
    (l : List (Finset Var)) :
    ghilardiListSubst A (X :: l) =
      substComp (ghilardiStepSubst (X : Set Var) A) (ghilardiListSubst A l) := rfl

/-- `ghilardiListSubst` maps list concatenation to substitution composition. -/
theorem ghilardiListSubst_append (A : IntFormula (Var ⊕ Par))
    (l₁ l₂ : List (Finset Var)) :
    ghilardiListSubst A (l₁ ++ l₂) =
      substComp (ghilardiListSubst A l₁) (ghilardiListSubst A l₂) := by
  induction l₁ with
  | nil => simp
  | cons X l₁ ih =>
    simp only [List.cons_append, ghilardiListSubst_cons, ih, substComp_assoc]

/-- Every `ghilardiListSubst A l` is an `A`-identity in IPC. -/
theorem isAIdentity_ghilardiListSubst (A : IntFormula (Var ⊕ Par)) (l : List (Finset Var)) :
    IsAIdentity (∅ : Set (IntFormula (Var ⊕ Par))) A (ghilardiListSubst A l) := by
  induction l with
  | nil => exact IsAIdentity.id ∅ A
  | cons X l ih =>
    exact (isAIdentity_ghilardiStepSubst (X : Set Var) A).comp isParamSubstClosed_empty ih

/-- Ghilardi's canonical projective substitution `θ_A` obtained by composing `ghilardiStepSubst`
over `ghilardiSubsetList A`. -/
@[expose]
noncomputable def ghilardiSubst (A : IntFormula (Var ⊕ Par)) : Var → IntFormula (Var ⊕ Par) :=
  ghilardiListSubst A (ghilardiSubsetList A)

/-- Definitional unfolding of `ghilardiSubst`. -/
lemma ghilardiSubst_def (A : IntFormula (Var ⊕ Par)) :
    ghilardiSubst A = ghilardiListSubst A (ghilardiSubsetList A) := rfl

/-- Ghilardi's substitution `ghilardiSubst A` is an `A`-identity in IPC. -/
theorem isAIdentity_ghilardiSubst (A : IntFormula (Var ⊕ Par)) :
    IsAIdentity (∅ : Set (IntFormula (Var ⊕ Par))) A (ghilardiSubst A) :=
  isAIdentity_ghilardiListSubst A (ghilardiSubsetList A)

private lemma kripkeSubst_take_step_forces_iff (A : IntFormula (Var ⊕ Par))
    (l : List (Finset Var)) (K : RootedKripkePoset.{u, v} (Var ⊕ Par))
    {s : ℕ} (hs : s < l.length) (w : K.World) (φ : IntFormula (Var ⊕ Par)) :
    (kripkeSubst (ghilardiListSubst A (l.take (s + 1))) K).Forces w φ ↔
      (kripkeSubst (ghilardiStepSubst (l[s] : Set Var) A)
        (kripkeSubst (ghilardiListSubst A (l.take s)) K)).Forces w φ := by
  have htake : l.take (s + 1) = l.take s ++ [l[s]] := List.take_succ_eq_append_getElem hs
  have hcomp : ghilardiListSubst A (l.take (s + 1)) =
      substComp (ghilardiListSubst A (l.take s)) (ghilardiStepSubst (l[s] : Set Var) A) := by
    rw [htake, ghilardiListSubst_append, ghilardiListSubst_cons, ghilardiListSubst_nil,
      substComp_id_right]
  rw [forces_kripkeSubst_iff, hcomp, substApply_substComp]
  exact (forces_kripkeSubst_iff (ghilardiListSubst A (l.take s)) K w
    (substApply (ghilardiStepSubst (l[s] : Set Var) A) φ)).symm.trans
    (forces_kripkeSubst_iff (ghilardiStepSubst (l[s] : Set Var) A)
      (kripkeSubst (ghilardiListSubst A (l.take s)) K) w φ).symm

private lemma kripkeSubst_take_persist (A : IntFormula (Var ⊕ Par)) (l : List (Finset Var))
    (K : RootedKripkePoset.{u, v} (Var ⊕ Par)) {w : K.World} {s t : ℕ}
    (hst : s ≤ t) (ht : t ≤ l.length)
    (hA : (kripkeSubst (ghilardiListSubst A (l.take s)) K).Forces w A) :
    (kripkeSubst (ghilardiListSubst A (l.take t)) K).Forces w A ∧
      ∀ u : K.World, w ≤ u → ∀ a : Var ⊕ Par,
        u ∈ (kripkeSubst (ghilardiListSubst A (l.take t)) K).val a ↔
          u ∈ (kripkeSubst (ghilardiListSubst A (l.take s)) K).val a := by
  induction t with
  | zero =>
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero hst
    subst hs0
    exact ⟨hA, fun _ _ _ ↦ Iff.rfl⟩
  | succ t ih =>
    by_cases hst' : s = t + 1
    · subst hst'
      exact ⟨hA, fun _ _ _ ↦ Iff.rfl⟩
    · have hle : s ≤ t := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hst hst')
      have htlt : t < l.length := Nat.lt_of_succ_le ht
      obtain ⟨hAt, hvalt⟩ := ih hle (Nat.le_of_lt htlt)
      have hval_step : ∀ u : K.World, w ≤ u → ∀ a : Var ⊕ Par,
          u ∈ (kripkeSubst (ghilardiListSubst A (l.take (t + 1))) K).val a ↔
            u ∈ (kripkeSubst (ghilardiListSubst A (l.take t)) K).val a := by
        intro u hwu a
        have huA : (kripkeSubst (ghilardiListSubst A (l.take t)) K).Forces u A := hAt.mono hwu
        have hbi : IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
            (A.imp ((substLift (ghilardiStepSubst (l[t] : Set Var) A) a).biimp (.var a))) :=
          IntProvable.insert_iff.mp (isAIdentity_ghilardiStepSubst (l[t] : Set Var) A a)
        have hMbi : (kripkeSubst (ghilardiListSubst A (l.take t)) K).Forces u
            ((substLift (ghilardiStepSubst (l[t] : Set Var) A) a).biimp (.var a)) :=
          IntProvable.valid_of_empty hbi (kripkeSubst (ghilardiListSubst A (l.take t)) K) u
            le_rfl huA
        have hiff := (RootedKripkePoset.forces_biimp
          (kripkeSubst (ghilardiListSubst A (l.take t)) K) u _ _).mp hMbi le_rfl
        have hstep1 := kripkeSubst_take_step_forces_iff A l K htlt u (.var a)
        have hstep2 := forces_kripkeSubst_iff (ghilardiStepSubst (l[t] : Set Var) A)
          (kripkeSubst (ghilardiListSubst A (l.take t)) K) u (.var a)
        exact hstep1.trans (hstep2.trans hiff)
      have hAt1 : (kripkeSubst (ghilardiListSubst A (l.take (t + 1))) K).Forces w A := by
        have hstep1 := kripkeSubst_take_step_forces_iff A l K htlt w A
        have hstep2 := forces_kripkeSubst_iff (ghilardiStepSubst (l[t] : Set Var) A)
          (kripkeSubst (ghilardiListSubst A (l.take t)) K) w A
        have himp : IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
            (A.imp (substApply (ghilardiStepSubst (l[t] : Set Var) A) A)) :=
          (isAIdentity_ghilardiStepSubst (l[t] : Set Var) A).imp_apply_self
        exact hstep1.mpr (hstep2.mpr
          (IntProvable.valid_of_empty himp (kripkeSubst (ghilardiListSubst A (l.take t)) K) w
            le_rfl hAt))
      exact ⟨hAt1, fun u hwu a ↦ (hval_step u hwu a).trans (hvalt u hwu a)⟩

private lemma ghilardi_nonroot_eq_of_isVariantOn {A : IntFormula (Var ⊕ Par)}
    {K : RootedKripkePoset.{u, v} (Var ⊕ Par)} {M' : RootedKripkePoset.{u, w} (Var ⊕ Par)}
    (e : (kripkeSubst (ghilardiSubst A) K).World ≃o M'.World)
    (hne : ∀ w : (kripkeSubst (ghilardiSubst A) K).World,
      w ≠ (kripkeSubst (ghilardiSubst A) K).root →
        ∀ a : Var ⊕ Par, w ∈ (kripkeSubst (ghilardiSubst A) K).val a ↔ e w ∈ M'.val a)
    {r : ℕ} (hr : r < (ghilardiSubsetList A).length)
    (hlr : ∀ x : Var, x ∈ (ghilardiSubsetList A)[r] ↔
      x ∈ varFinset A ∧ M'.root ∈ M'.val (.inl x))
    (hweak : K.WeaklyValid (substApply (ghilardiSubst A) A))
    {w : K.World} (hw : w ≠ K.root) :
    (kripkeSubst (ghilardiListSubst A ((ghilardiSubsetList A).take (r + 1))) K).Forces w A ∧
      ∀ a : Var ⊕ Par,
        w ∈ (kripkeSubst (ghilardiListSubst A ((ghilardiSubsetList A).take (r + 1))) K).val a ↔
          w ∈ (kripkeSubst (ghilardiSubst A) K).val a := by
  classical
  let l := ghilardiSubsetList A
  have htake_len : ghilardiListSubst A (l.take l.length) = ghilardiSubst A := by
    rw [List.take_length, ghilardiSubst_def]
  have hlen_forces : ∀ (u : K.World) (φ : IntFormula (Var ⊕ Par)),
      (kripkeSubst (ghilardiListSubst A (l.take l.length)) K).Forces u φ ↔
        K.Forces u (substApply (ghilardiSubst A) φ) := fun u φ ↦ by
    rw [forces_kripkeSubst_iff, htake_len]
  have hlen_val : ∀ (u : K.World) (a : Var ⊕ Par),
      u ∈ (kripkeSubst (ghilardiListSubst A (l.take l.length)) K).val a ↔
        u ∈ (kripkeSubst (ghilardiSubst A) K).val a := fun u a ↦
    (hlen_forces u (.var a)).trans
      (forces_kripkeSubst_iff (ghilardiSubst A) K u (.var a)).symm
  have hwA_len : (kripkeSubst (ghilardiListSubst A (l.take l.length)) K).Forces w A :=
    (hlen_forces w A).mpr (hweak w hw)
  let P_t : ℕ → Prop :=
    fun t ↦ t ≤ l.length ∧ (kripkeSubst (ghilardiListSubst A (l.take t)) K).Forces w A
  have hPex : ∃ t, P_t t := ⟨l.length, le_rfl, hwA_len⟩
  have ht_spec : Nat.find hPex ≤ l.length ∧
      (kripkeSubst (ghilardiListSubst A (l.take (Nat.find hPex))) K).Forces w A :=
    Nat.find_spec hPex
  have ht_le : Nat.find hPex ≤ r + 1 := by
    cases ht0 : Nat.find hPex with
    | zero => exact Nat.zero_le _
    | succ s =>
      have hsucc_le : s + 1 ≤ l.length := by rw [← ht0]; exact ht_spec.1
      have hslt : s < l.length := Nat.lt_of_succ_le hsucc_le
      have hns : ¬ (kripkeSubst (ghilardiListSubst A (l.take s)) K).Forces w A := fun hsA ↦
        Nat.find_min hPex (by rw [ht0]; exact Nat.lt_succ_self s) ⟨Nat.le_of_lt hslt, hsA⟩
      have hs1A : (kripkeSubst (ghilardiListSubst A (l.take (s + 1))) K).Forces w A := by
        rw [← ht0]; exact ht_spec.2
      have hsub : l[r] ⊆ l[s] := by
        intro x hx
        have hM'x : M'.root ∈ M'.val (.inl x) := (hlr x).mp hx |>.2
        have hewx : e w ∈ M'.val (.inl x) := (M'.val (.inl x)).upper (M'.root_le (e w)) hM'x
        have hlenx : w ∈ (kripkeSubst (ghilardiListSubst A (l.take l.length)) K).val (.inl x) :=
          (hlen_val w (.inl x)).mpr ((hne w hw (.inl x)).mpr hewx)
        have hs1x : w ∈ (kripkeSubst (ghilardiListSubst A (l.take (s + 1))) K).val (.inl x) :=
          ((kripkeSubst_take_persist A l K (Nat.succ_le_of_lt hslt) le_rfl hs1A).2
            w le_rfl (.inl x)).mp hlenx
        have hstepx : (kripkeSubst (ghilardiListSubst A (l.take s)) K).Forces w
            (ghilardiStepSubst (l[s] : Set Var) A x) :=
          (forces_kripkeSubst_iff (ghilardiStepSubst (l[s] : Set Var) A)
            (kripkeSubst (ghilardiListSubst A (l.take s)) K) w (.var (.inl x))).mp
            ((kripkeSubst_take_step_forces_iff A l K hslt w (.var (.inl x))).mp hs1x)
        by_contra hxns
        have hmem' : x ∉ (l[s] : Set Var) := hxns
        rw [ghilardiStepSubst_apply_notMem hmem'] at hstepx
        exact hns hstepx.1
      exact Nat.succ_le_succ (ghilardiSubsetList_index_le_of_subset A hr hslt hsub)
  have hpers1 := kripkeSubst_take_persist A l K ht_le (Nat.succ_le_of_lt hr) ht_spec.2
  have hpers2 := kripkeSubst_take_persist A l K (Nat.succ_le_of_lt hr) le_rfl hpers1.1
  exact ⟨hpers1.1, fun a ↦ (hpers2.2 w le_rfl a).symm.trans (hlen_val w a)⟩

/-- **Strengthened Ghilardi `par`-Variant Validity Lemma**: if `K` weakly validates
`ghilardiSubst A` applied to `A` and the pullback `kripkeSubst (ghilardiSubst A) K` admits a
`par`-variant `M'` validating `A`, then `K` validates `substApply (ghilardiSubst A) A`. -/
theorem valid_ghilardiSubst_of_isVariantOn_kripkeSubst {A : IntFormula (Var ⊕ Par)}
    {K : RootedKripkePoset.{u, v} (Var ⊕ Par)} {M' : RootedKripkePoset.{u, w} (Var ⊕ Par)}
    (hweak : K.WeaklyValid (substApply (ghilardiSubst A) A))
    (hvar : M'.IsVariantOn (parAtomSet Var Par) (kripkeSubst (ghilardiSubst A) K))
    (hM' : M'.Valid A) :
    K.Valid (substApply (ghilardiSubst A) A) := by
  classical
  let l := ghilardiSubsetList A
  have htake_len : ghilardiListSubst A (l.take l.length) = ghilardiSubst A := by
    rw [List.take_length, ghilardiSubst_def]
  have hvarM : (kripkeSubst (ghilardiSubst A) K).IsVariantOn (parAtomSet Var Par) M' := hvar.symm
  rcases hvarM with ⟨e, hne, hroot⟩
  let Y : Finset Var := (varFinset A).filter fun x ↦ M'.root ∈ M'.val (.inl x)
  have hYmem : Y ∈ l := mem_ghilardiSubsetList_iff.mpr (Finset.filter_subset _ _)
  obtain ⟨r, hr, hlr⟩ := List.mem_iff_getElem.mp hYmem
  have hlen_forces : ∀ (w : K.World) (φ : IntFormula (Var ⊕ Par)),
      (kripkeSubst (ghilardiListSubst A (l.take l.length)) K).Forces w φ ↔
        K.Forces w (substApply (ghilardiSubst A) φ) := fun w φ ↦ by
    rw [forces_kripkeSubst_iff, htake_len]
  have hlen_val : ∀ (w : K.World) (a : Var ⊕ Par),
      w ∈ (kripkeSubst (ghilardiListSubst A (l.take l.length)) K).val a ↔
        w ∈ (kripkeSubst (ghilardiSubst A) K).val a := fun w a ↦
    (hlen_forces w (.var a)).trans
      (forces_kripkeSubst_iff (ghilardiSubst A) K w (.var a)).symm
  by_cases hMr : (kripkeSubst (ghilardiListSubst A (l.take r)) K).Valid A
  · have hMrA : (kripkeSubst (ghilardiListSubst A (l.take r)) K).Forces K.root A :=
      ((kripkeSubst (ghilardiListSubst A (l.take r)) K).valid_iff_forces_root A).mp hMr
    have hlenA : (kripkeSubst (ghilardiListSubst A (l.take l.length)) K).Forces K.root A :=
      (kripkeSubst_take_persist A l K (Nat.le_of_lt hr) le_rfl hMrA).1
    exact (K.valid_iff_forces_root _).mpr ((hlen_forces K.root A).mp hlenA)
  · have heqA : (kripkeSubst (ghilardiListSubst A (l.take (r + 1))) K).IsEquivOn A.varSet M' := by
      refine ⟨e, fun w a ha ↦ ?_⟩
      by_cases hw : w = K.root
      · subst hw
        have heroot : e K.root = M'.root :=
          RootedKripkePoset.orderIso_map_root (K₁ := kripkeSubst (ghilardiSubst A) K) e
        have heq_root : e K.root ∈ M'.val a ↔ M'.root ∈ M'.val a := by rw [heroot]
        refine Iff.trans ?_ heq_root.symm
        cases a with
        | inr p => exact hroot (.inr p) (inr_mem_parAtomSet p)
        | inl x =>
          have hxvar : x ∈ varFinset A := mem_varFinset_iff.mpr ha
          have hxY : x ∈ l[r] ↔ M'.root ∈ M'.val (.inl x) := by
            rw [hlr, Finset.mem_filter]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨hxvar, h⟩⟩
          have hrootx :
              K.root ∈ (kripkeSubst (ghilardiListSubst A (l.take (r + 1))) K).val (.inl x) ↔
                (kripkeSubst (ghilardiListSubst A (l.take r)) K).Forces K.root
                  (ghilardiStepSubst (l[r] : Set Var) A x) :=
            (kripkeSubst_take_step_forces_iff A l K hr K.root (.var (.inl x))).trans
              (forces_kripkeSubst_iff (ghilardiStepSubst (l[r] : Set Var) A)
                (kripkeSubst (ghilardiListSubst A (l.take r)) K) K.root (.var (.inl x)))
          refine hrootx.trans (Iff.trans ?_ hxY)
          by_cases hxr : x ∈ l[r]
          · simp only [hxr, iff_true]
            refine (forces_root_ghilardiStepSubst_iff_of_mem hMr hxr).mpr fun u hu huA ↦ ?_
            have hu_len : u ∈ (kripkeSubst (ghilardiListSubst A (l.take r)) K).val (.inl x) ↔
                u ∈ (kripkeSubst (ghilardiSubst A) K).val (.inl x) :=
              ((kripkeSubst_take_persist A l K (Nat.le_of_lt hr) le_rfl huA).2
                u le_rfl (.inl x)).symm.trans (hlen_val u (.inl x))
            exact (hu_len.trans (hne u hu (.inl x))).mpr
              ((M'.val (.inl x)).upper (M'.root_le (e u)) (hxY.mp hxr))
          · simp only [hxr, iff_false]
            exact not_forces_root_ghilardiStepSubst_of_notMem hMr hxr
      · exact ((ghilardi_nonroot_eq_of_isVariantOn e hne hr
          (fun x ↦ hlr ▸ Finset.mem_filter) hweak hw).2 a).trans (hne w hw a)
    have hMr1A : (kripkeSubst (ghilardiListSubst A (l.take (r + 1))) K).Forces K.root A :=
      ((kripkeSubst (ghilardiListSubst A (l.take (r + 1))) K).valid_iff_forces_root A).mp
        ((valid_iff_of_isEquivOn heqA Set.Subset.rfl).mpr hM')
    have hlenA : (kripkeSubst (ghilardiListSubst A (l.take l.length)) K).Forces K.root A :=
      (kripkeSubst_take_persist A l K (Nat.succ_le_of_lt hr) le_rfl hMr1A).1
    exact (K.valid_iff_forces_root _).mpr ((hlen_forces K.root A).mp hlenA)

/-- Ghilardi's `par`-variant validity lemma without the redundant weak-validity hypothesis:
if a `par`-variant `K'` of `K` validates `substApply (ghilardiSubst A) A`, then so does `K`. -/
theorem valid_ghilardiSubst_of_isVariantOn {A : IntFormula (Var ⊕ Par)}
    {K : RootedKripkePoset.{u, v} (Var ⊕ Par)} {K' : RootedKripkePoset.{u, w} (Var ⊕ Par)}
    (hvar : K'.IsVariantOn (parAtomSet Var Par) K)
    (hK' : K'.Valid (substApply (ghilardiSubst A) A)) :
    K.Valid (substApply (ghilardiSubst A) A) :=
  valid_ghilardiSubst_of_isVariantOn_kripkeSubst
    ((hvar.weaklyValid_iff _).mp hK'.weaklyValid)
    (kripkeSubst_isVariantOn_parAtomSet (ghilardiSubst A) hvar)
    ((valid_kripkeSubst_iff (ghilardiSubst A) K' A).mpr hK')

/-- **Ghilardi's Lemma** (Lemma 7, `aiml.tex:2156–2188`): if `K'` is a `par`-variant of `K`, `K'`
validates `substApply (ghilardiSubst A) A`, and `K` weakly validates
`substApply (ghilardiSubst A) A`, then `K` validates `substApply (ghilardiSubst A) A`. -/
theorem valid_ghilardiSubst_of_isVariantOn_of_weaklyValid {A : IntFormula (Var ⊕ Par)}
    {K : RootedKripkePoset.{u, v} (Var ⊕ Par)} {K' : RootedKripkePoset.{u, w} (Var ⊕ Par)}
    (hvar : K'.IsVariantOn (parAtomSet Var Par) K)
    (hK' : K'.Valid (substApply (ghilardiSubst A) A))
    (hweak : K.WeaklyValid (substApply (ghilardiSubst A) A)) :
    K.Valid (substApply (ghilardiSubst A) A) :=
  valid_ghilardiSubst_of_isVariantOn_kripkeSubst hweak
    (kripkeSubst_isVariantOn_parAtomSet (ghilardiSubst A) hvar)
    ((valid_kripkeSubst_iff (ghilardiSubst A) K' A).mpr hK')

end GhilardiSubstitutions

/-! ### Equivalence of Relative Projectivity and Kripke Extendability in IPC -/

section ProjectivityExtendabilityEquiv
variable {Var Par : Type u}

/-- Right-to-left direction of Theorem 4 (`aiml.tex:2098–2137`): every `E`-projective formula in
IPC is `E`-extendable. -/
theorem isBExtendable_of_isEProjective_ipc {E A : IntFormula (Var ⊕ Par)}
    (h : IsEProjective (∅ : Set (IntFormula (Var ⊕ Par))) E A) : IsBExtendable E A := by
  rcases h with ⟨θ, hid, hef⟩
  refine ⟨IsProjectiveEFier.imp_target ⟨hid, hef⟩, fun K hw hKE ↦ ?_⟩
  refine ⟨kripkeSubst θ K, kripkeSubst_isVariantOn_of_isAIdentity hid hw, ?_⟩
  rw [valid_kripkeSubst_iff]
  exact (K.valid_iff_forces_root _).mpr
    (IntProvable.valid_of_empty hef.and_elim_right K K.root le_rfl (hKE K.root))

/-- Explicit projective `E`-fier construction: if `E` is parametric and `A` is `E`-extendable,
then Ghilardi's substitution `ghilardiSubst A` is a projective `E`-fier of `A` in IPC. -/
theorem isProjectiveEFier_ghilardiSubst_of_isBExtendable {E A : IntFormula (Var ⊕ Par)}
    (hE : IsParametric E) (hext : IsBExtendable E A) :
    IsProjectiveEFier (∅ : Set (IntFormula (Var ⊕ Par))) E A (ghilardiSubst A) := by
  refine ⟨isAIdentity_ghilardiSubst A, ?_⟩
  rw [isEFier_def, IntProvable.biimp_iff_forall_rootedKripkePoset_valid]
  have hθAE : IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
      ((substApply (ghilardiSubst A) A).imp E) := by
    have hsub := isParamSubstClosed_empty (ghilardiSubst A) hext.1
    rwa [substApply_imp, substApply_of_isParametric (ghilardiSubst A) hE] at hsub
  have hmain : ∀ (n : ℕ) (K : RootedKripkePoset.{u, 0} (Var ⊕ Par)), Nat.card K.World = n →
      (K.Valid (substApply (ghilardiSubst A) A) ↔ K.Valid E) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K hcard
      refine ⟨fun hKθ ↦ (K.valid_iff_forces_root E).mpr
        (IntProvable.valid_of_empty hθAE K K.root le_rfl (hKθ K.root)), fun hKE ↦ ?_⟩
      have hweak : K.WeaklyValid (substApply (ghilardiSubst A) A) := by
        intro w hw
        have hlt : Nat.card (K.generated w).World < n :=
          hcard ▸ K.card_generated_lt_of_ne_root hw
        have hgenE : (K.generated w).Valid E :=
          (K.valid_generated_iff w E).mpr (hKE w)
        exact (K.valid_generated_iff w _).mp ((ih _ hlt (K.generated w) rfl).mpr hgenE)
      have hMweak : (kripkeSubst (ghilardiSubst A) K).WeaklyValid A :=
        (weaklyValid_kripkeSubst_iff (ghilardiSubst A) K A).mpr hweak
      have hME : (kripkeSubst (ghilardiSubst A) K).Valid E := by
        rw [valid_kripkeSubst_iff, substApply_of_isParametric (ghilardiSubst A) hE]
        exact hKE
      obtain ⟨M', hvar, hM'A⟩ := hext.2 (kripkeSubst (ghilardiSubst A) K) hMweak hME
      exact valid_ghilardiSubst_of_isVariantOn_kripkeSubst hweak hvar hM'A
  exact fun K ↦ hmain (Nat.card K.World) K rfl

/-- Left-to-right direction of Theorem 4 (`aiml.tex:2098–2137`): every `E`-extendable formula with
parametric `E` is `E`-projective in IPC. -/
theorem isEProjective_ipc_of_isBExtendable {E A : IntFormula (Var ⊕ Par)}
    (hE : IsParametric E) (hext : IsBExtendable E A) :
    IsEProjective (∅ : Set (IntFormula (Var ⊕ Par))) E A :=
  ⟨ghilardiSubst A, isProjectiveEFier_ghilardiSubst_of_isBExtendable hE hext⟩

/-- **Semantic Characterization of `E`-Projectivity in IPC** (Theorem 4, `aiml.tex:2098–2137`):
for every parametric formula `E ∈ ℒ(par)`, `A` is `E`-projective in IPC if and only if `A` is
`E`-extendable. -/
theorem isEProjective_ipc_iff_isBExtendable {E A : IntFormula (Var ⊕ Par)} (hE : IsParametric E) :
    IsEProjective (∅ : Set (IntFormula (Var ⊕ Par))) E A ↔ IsBExtendable E A :=
  ⟨isBExtendable_of_isEProjective_ipc, isEProjective_ipc_of_isBExtendable hE⟩

/-- **Semantic Characterization of `Γ`-Projectivity in IPC**: for every formula set `Γ`, `A` is
`Γ`-projective in IPC if and only if `A` is `Γ`-extendable. -/
theorem isGammaProjective_ipc_iff_isGammaExtendable (Γ : Set (IntFormula (Var ⊕ Par)))
    (A : IntFormula (Var ⊕ Par)) :
    IsGammaProjective (∅ : Set (IntFormula (Var ⊕ Par))) Γ A ↔ IsGammaExtendable Γ A :=
  exists_congr fun _ ↦ and_congr_right fun hE ↦ isEProjective_ipc_iff_isBExtendable hE.2

/-- Semantic characterization of `par`-projectivity in IPC: `A` is `par`-projective iff `A` is
`E`-extendable for some parametric formula `E ∈ ℒ(par)`. -/
theorem isParProjective_ipc_iff_exists_isBExtendable (A : IntFormula (Var ⊕ Par)) :
    IsParProjective (∅ : Set (IntFormula (Var ⊕ Par))) A ↔
      ∃ E : IntFormula (Var ⊕ Par), IsParametric E ∧ IsBExtendable E A := by
  simp only [isParProjective_def, isGammaProjective_ipc_iff_isGammaExtendable,
    isGammaExtendable_def, mem_parSubset_iff, Set.mem_univ, true_and]

/-- Ghilardi's theorem in the parametric setting: standard projectivity (`⊤`-projectivity) in IPC
coincides with `⊤`-extendability. -/
theorem isProjective_ipc_iff_isBExtendable_top (A : IntFormula (Var ⊕ Par)) :
    IsProjective (∅ : Set (IntFormula (Var ⊕ Par))) A ↔ IsBExtendable .top A :=
  isEProjective_ipc_iff_isBExtendable isParametric_top

/-- Reduction of `par`-projectivity in IPC to standard projectivity of `B → A` for any
intuitionistic uniform post-interpolant `B` of `A` over `parAtomSet Var Par`. -/
theorem isParProjective_ipc_iff_isProjective_imp_of_isIntUniformPostInterpolant
    {A B : IntFormula (Var ⊕ Par)}
    (hB : A.IsIntUniformPostInterpolant (parAtomSet Var Par) B) :
    IsParProjective (∅ : Set (IntFormula (Var ⊕ Par))) A ↔
      IsProjective (∅ : Set (IntFormula (Var ⊕ Par))) (B.imp A) := by
  have hBpar : IsParametric B := hB.1
  refine ⟨fun hpar ↦ ?_, fun hproj ↦ ?_⟩
  · rcases isParProjective_iff.mp hpar with ⟨E, hE, θ, hid, hef⟩
    have hAE : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp E) :=
      IsProjectiveEFier.imp_target ⟨hid, hef⟩
    have hBE : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (B.imp E) := hB.2.2 E hE hAE
    have hθAB : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) ((substApply θ A).imp B) := by
      have hsub := isParamSubstClosed_empty θ hB.2.1
      rwa [substApply_imp, substApply_of_isParametric θ hBpar] at hsub
    have hEB : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.imp B) :=
      hef.and_elim_right.imp_trans hθAB
    have hBproj : IsEProjective (∅ : Set (IntFormula (Var ⊕ Par))) B A :=
      (IsEProjective.of_biimp_target (biimp_of_imp_of_imp hEB hBE)).mp ⟨θ, hid, hef⟩
    have hBext : IsBExtendable B A := (isEProjective_ipc_iff_isBExtendable hBpar).mp hBproj
    rw [isProjective_ipc_iff_isBExtendable_top]
    refine ⟨.mp (.axI1 _ _) .top, fun K hw _ ↦ ?_⟩
    by_cases hKB : K.Valid B
    · have hwA : K.WeaklyValid A := fun w hne ↦ hw w hne le_rfl (hKB w)
      obtain ⟨K', hvar, hK'A⟩ := hBext.2 K hwA hKB
      exact ⟨K', hvar, (K'.valid_iff_forces_root _).mpr fun w _ _ ↦ hK'A w⟩
    · refine ⟨K, RootedKripkePoset.IsVariantOn.refl (parAtomSet Var Par) K, ?_⟩
      refine (K.valid_iff_forces_root _).mpr fun w _ hwB ↦ ?_
      by_cases hwr : w = K.root
      · subst hwr
        exact (hKB ((K.valid_iff_forces_root B).mpr hwB)).elim
      · exact hw w hwr le_rfl hwB
  · rcases isProjective_iff.mp hproj with ⟨θ, hid, hunif⟩
    refine isParProjective_iff.mpr ⟨B, hBpar, θ, ?_, ?_⟩
    · refine isAIdentity_iff_vars.mpr fun x ↦ ?_
      have h1 : IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
          ((B.imp A).imp ((θ x).biimp (varAtom x))) :=
        IntProvable.insert_iff.mp (hid (.inl x))
      exact IntProvable.insert_iff.mpr ((IntProvable.axI1 A B).imp_trans h1)
    · have h1 : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) ((substApply θ A).imp B) := by
        have hsub := isParamSubstClosed_empty θ hB.2.1
        rwa [substApply_imp, substApply_of_isParametric θ hBpar] at hsub
      have h2 : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (B.imp (substApply θ A)) := by
        have h := hunif
        rw [isUnifier_def, substApply_imp, substApply_of_isParametric θ hBpar] at h
        exact h
      exact biimp_of_imp_of_imp h1 h2

/-- Reduction of `par`-projectivity in IPC to standard projectivity of `A ↔ B` for any
intuitionistic uniform post-interpolant `B` of `A` over `parAtomSet Var Par`. -/
theorem isParProjective_ipc_iff_isProjective_biimp_of_isIntUniformPostInterpolant
    {A B : IntFormula (Var ⊕ Par)}
    (hB : A.IsIntUniformPostInterpolant (parAtomSet Var Par) B) :
    IsParProjective (∅ : Set (IntFormula (Var ⊕ Par))) A ↔
      IsProjective (∅ : Set (IntFormula (Var ⊕ Par))) (A.biimp B) := by
  have hbi : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) ((B.imp A).biimp (A.biimp B)) :=
    biimp_of_imp_of_imp
      (IntProvable.imp_and_iff.mpr ⟨.mp (.axI1 _ _) hB.2.1, .imp_refl _⟩)
      (.axC2 _ _)
  exact (isParProjective_ipc_iff_isProjective_imp_of_isIntUniformPostInterpolant hB).trans
    (IsEProjective.of_biimp isParamSubstClosed_empty hbi)

/-- **Reduction of `par`-Projectivity to Projectivity in IPC** (Corollary 2, `aiml.tex:2139–2151`):
`A` is `par`-projective in IPC if and only if
`A.intUniformPostInterpolant (parAtomSet Var Par) → A` is projective in IPC. -/
theorem isParProjective_ipc_iff_isProjective_postInterpolant (A : IntFormula (Var ⊕ Par)) :
    IsParProjective (∅ : Set (IntFormula (Var ⊕ Par))) A ↔
      IsProjective (∅ : Set (IntFormula (Var ⊕ Par)))
        ((A.intUniformPostInterpolant (parAtomSet Var Par)).imp A) :=
  isParProjective_ipc_iff_isProjective_imp_of_isIntUniformPostInterpolant
    (A.intUniformPostInterpolant_spec (parAtomSet Var Par))

/-- Concrete negative witness for `IsBExtendable`: `x ∨ ¬x` is not `⊤`-extendable. -/
theorem not_isBExtendable_top_em (x : Var) :
    ¬ IsBExtendable .top ((varAtom x : IntFormula (Var ⊕ Par)).or (varAtom x).neg) :=
  fun h ↦ not_isProjective_ipc_em x ((isProjective_ipc_iff_isBExtendable_top _).mpr h)

/-- Concrete positive witness for `IsBExtendable`: `parAtom p ∧ varAtom x` is
`parAtom p`-extendable. -/
theorem isBExtendable_parAtom_and_varAtom (p : Par) (x : Var) :
    IsBExtendable (parAtom p) ((parAtom p).and (varAtom x)) :=
  (isEProjective_ipc_iff_isBExtendable (isParametric_parAtom p)).mp
    (isEProjective_parAtom_and_varAtom ∅ p x)

end ProjectivityExtendabilityEquiv
end Papers.arxiv_2403_19525
