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

public import Papers.arxiv_2403_19525.Defs
public import Papers.arxiv_2403_19525.Prerequisites.Logic.Intuitionistic.UniformInterpolation

/-!
# Parametric Uniform Post-Interpolants, Upward Approximations, and Relative Projectivity

Formalization of the uniform post-interpolant and upward approximation results for parametric
relative projectivity in intuitionistic and classical propositional logic:

- The general background-theory predicate `IsParPostInterpolant` for uniform post-interpolants
  with respect to the parameter sublanguage `ℒ(par)`, with uniqueness up to provable equivalence,
  bi-implication congruence, preservation under parametric extensions, and exact equivalence with
  `IntFormula.IsIntUniformPostInterpolant` (in IPC) and `IntFormula.IsClassicUniformPostInterpolant`
  (in CPC).
- Canonical upward approximations `upwardApproxPar` (for IPC) and `upwardApproxParCPC` (for CPC),
  instantiated directly from `IntFormula.intUniformPostInterpolant` (Pitts's theorem) and
  `IntFormula.classicUniformPostInterpolant`.
- Identification of the projection of a `par`-projective formula with its uniform post-interpolant
  (`isParPostInterpolant_of_isEProjective`, `biimp_upwardApproxPar_of_isEProjective`,
  `biimp_upwardApproxParCPC_of_isEProjective`).
- Reduction from Ghilardi projectivity of `A ↔ B` (and equivalently `B → A`) to `B`-projectivity
  and `par`-projectivity of `A` (`isProjectiveEFier_of_isProjectiveEFier_biimp`,
  `isParProjective_of_isProjective_biimp_postInterpolant`, and IPC/CPC corollaries).
- Most general `B`-fier property for projective unifiers of `A ↔ B`
  (`moreGeneral_of_isProjective_biimp_postInterpolant_of_isEFier`,
  `isEFier_and_forall_moreGeneral_of_isProjectiveEFier_biimp`, and IPC/CPC corollaries).

## Main declarations

- `IsParPostInterpolant`, `isParPostInterpolant_def`,
  `isParPostInterpolant_iff`, `IsParPostInterpolant.isParametric`, `IsParPostInterpolant.imp`,
  `IsParPostInterpolant.least`, `IsParPostInterpolant.biimp`, `IsParPostInterpolant.imp_of_imp`,
  `IsParPostInterpolant.of_biimp`, `IsParPostInterpolant.congr_biimp`,
  `IsParPostInterpolant.of_biimp_target`, `IsParPostInterpolant.congr_biimp_target`,
  `IsParPostInterpolant.of_isParametric`, `IsParPostInterpolant.biimp_equiv_imp`,
  `IsParPostInterpolant.imp_biimp_self`, `IsParPostInterpolant.insert_of_isParametric`,
  `isParPostInterpolant_empty_iff`, `isParPostInterpolant_dneSet_iff`.
- `upwardApproxPar`, `upwardApproxPar_def`, `upwardApproxPar_spec`,
  `upwardApproxPar_isParametric`, `upwardApproxPar_imp`, `upwardApproxPar_strongest`,
  `upwardApproxPar_unique`, `upwardApproxPar_of_isParametric`, `upwardApproxPar_imp_of_imp`,
  `upwardApproxPar_biimp_of_biimp`, `upwardApproxPar_idemp`, `upwardApproxPar_ipcExt_spec`.
- `upwardApproxParCPC`, `upwardApproxParCPC_def`, `upwardApproxParCPC_spec`,
  `upwardApproxParCPC_isParametric`, `upwardApproxParCPC_imp`, `upwardApproxParCPC_strongest`,
  `upwardApproxParCPC_unique`, `upwardApproxParCPC_of_isParametric`,
  `upwardApproxParCPC_imp_of_imp`, `upwardApproxParCPC_biimp_of_biimp`,
  `upwardApproxParCPC_idemp`, `upwardApproxParCPC_cpcExt_spec`,
  `upwardApproxParCPC_imp_upwardApproxPar`.
- `isParPostInterpolant_of_isEProjective`, `biimp_of_isEProjective_of_isParPostInterpolant`,
  `isEProjective_of_isParProjective_of_isParPostInterpolant`,
  `isParProjective_iff_isEProjective_of_isParPostInterpolant`,
  `biimp_upwardApproxPar_of_isEProjective`, `biimp_upwardApproxParCPC_of_isEProjective`,
  `isParProjective_ipc_iff_isEProjective_upwardApproxPar`,
  `isParProjective_cpc_iff_isEProjective_upwardApproxParCPC`.
- `isUnifier_biimp_iff_isEFier`, `isUnifier_imp_iff_isEFier_of_isParPostInterpolant`,
  `isProjectiveEFier_biimp_iff_isProjectiveEFier_imp`, `isProjective_biimp_iff_isProjective_imp`,
  `isProjectiveEFier_of_isProjectiveEFier_biimp`,
  `isProjectiveGammaFier_univ_of_isProjectiveEFier_biimp`,
  `isEProjective_of_isProjective_biimp_postInterpolant`,
  `isParProjective_of_isProjective_biimp_postInterpolant`,
  `isEProjective_of_isProjective_imp_postInterpolant`,
  `isParProjective_of_isProjective_imp_postInterpolant`, and concrete IPC/CPC corollaries.
- `moreGeneral_of_isProjective_biimp_postInterpolant_of_isEFier`,
  `isEFier_and_forall_moreGeneral_of_isProjectiveEFier_biimp`,
  `moreGeneral_of_isProjective_biimp_upwardApproxPar_of_isEFier`,
  `isEFier_and_forall_moreGeneral_of_isProjectiveEFier_biimp_ipc`,
  `moreGeneral_of_isProjective_biimp_upwardApproxParCPC_of_isEFier`,
  `isEFier_and_forall_moreGeneral_of_isProjectiveEFier_biimp_cpc`.

## Source correspondence

- `aiml.tex` (`arXiv:2403.19525v2`):
  - Section 2 (`aiml.tex:1829–1836`, Uniform post-interpolant and upward approximations):
    `IsParPostInterpolant`, `upwardApproxPar`, `upwardApproxParCPC`.
  - Theorem 1 (`aiml.tex:1837–1849`): `isParPostInterpolant_of_isEProjective`,
    `biimp_of_isEProjective_of_isParPostInterpolant`,
    `biimp_upwardApproxPar_of_isEProjective`, `biimp_upwardApproxParCPC_of_isEProjective`.
  - Lemma 2 (`aiml.tex:1857–1870`): `isProjectiveEFier_of_isProjectiveEFier_biimp`,
    `isProjectiveGammaFier_univ_of_isProjectiveEFier_biimp`,
    `isEProjective_of_isProjective_biimp_postInterpolant`,
    `isParProjective_of_isProjective_biimp_postInterpolant`,
    `isParProjective_ipc_of_isProjective_biimp_upwardApproxPar`,
    `isParProjective_cpc_of_isProjective_biimp_upwardApproxParCPC`.
  - Theorem 2 (`aiml.tex:1872–1884`):
    `moreGeneral_of_isProjective_biimp_postInterpolant_of_isEFier`,
    `isEFier_and_forall_moreGeneral_of_isProjectiveEFier_biimp`,
    `moreGeneral_of_isProjective_biimp_upwardApproxPar_of_isEFier`,
    `isEFier_and_forall_moreGeneral_of_isProjectiveEFier_biimp_ipc`,
    `moreGeneral_of_isProjective_biimp_upwardApproxParCPC_of_isEFier`,
    `isEFier_and_forall_moreGeneral_of_isProjectiveEFier_biimp_cpc`.
-/

public section

universe u

namespace Papers.arxiv_2403_19525

open IntFormula

/-! ### Parametric Uniform Post-Interpolant Predicate -/

section ParametricUniformPostInterpolant
variable {Var Par : Type u}

private lemma intProvable_imp_swap {P : Type u} {Γ : Set (IntFormula P)}
    {φ ψ χ : IntFormula P} (h : IntProvable Γ (φ.imp (ψ.imp χ))) :
    IntProvable Γ (ψ.imp (φ.imp χ)) := by
  rw [← IntProvable.insert_iff, ← IntProvable.insert_iff] at h ⊢
  rwa [Set.insert_comm]

/-- `B` is a uniform post-interpolant of `A` with respect to the parameter language `ℒ(par)`
relative to a background theory `T` if: (1) `B` is parametric, (2) `T ⊢ A → B`, and (3) every
parametric consequence `C ∈ ℒ(par)` of `A` over `T` is already implied by `B` over `T`. -/
@[expose] def IsParPostInterpolant (T : Set (IntFormula (Var ⊕ Par)))
    (A B : IntFormula (Var ⊕ Par)) : Prop :=
  IsParametric B ∧ IntProvable T (A.imp B) ∧
    ∀ C : IntFormula (Var ⊕ Par), IsParametric C →
      IntProvable T (A.imp C) → IntProvable T (B.imp C)

/-- Definitional unfolding of `IsParPostInterpolant`. -/
lemma isParPostInterpolant_def (T : Set (IntFormula (Var ⊕ Par)))
    (A B : IntFormula (Var ⊕ Par)) :
    IsParPostInterpolant T A B =
      (IsParametric B ∧ IntProvable T (A.imp B) ∧
        ∀ C : IntFormula (Var ⊕ Par), IsParametric C →
          IntProvable T (A.imp C) → IntProvable T (B.imp C)) := rfl

/-- Characterization of `IsParPostInterpolant`. -/
@[grind =] lemma isParPostInterpolant_iff {T : Set (IntFormula (Var ⊕ Par))}
    {A B : IntFormula (Var ⊕ Par)} :
    IsParPostInterpolant T A B ↔
      IsParametric B ∧ IntProvable T (A.imp B) ∧
        ∀ C : IntFormula (Var ⊕ Par), IsParametric C →
          IntProvable T (A.imp C) → IntProvable T (B.imp C) := Iff.rfl

/-- A uniform post-interpolant `B` of `A` relative to `T` belongs to `ℒ(par)`. -/
theorem IsParPostInterpolant.isParametric {T : Set (IntFormula (Var ⊕ Par))}
    {A B : IntFormula (Var ⊕ Par)} (h : IsParPostInterpolant T A B) : IsParametric B :=
  h.1

/-- A uniform post-interpolant `B` of `A` relative to `T` satisfies `T ⊢ A → B`. -/
theorem IsParPostInterpolant.imp {T : Set (IntFormula (Var ⊕ Par))}
    {A B : IntFormula (Var ⊕ Par)} (h : IsParPostInterpolant T A B) :
    IntProvable T (A.imp B) :=
  h.2.1

/-- Universal (strongest parametric consequence) property of a uniform post-interpolant `B` of `A`
relative to `T`: for every `C ∈ ℒ(par)` with `T ⊢ A → C`, we have `T ⊢ B → C`. -/
theorem IsParPostInterpolant.least {T : Set (IntFormula (Var ⊕ Par))}
    {A B C : IntFormula (Var ⊕ Par)} (h : IsParPostInterpolant T A B)
    (hC : IsParametric C) (hAC : IntProvable T (A.imp C)) :
    IntProvable T (B.imp C) :=
  h.2.2 C hC hAC

/-- Uniqueness of parametric uniform post-interpolants modulo provable equivalence over `T`. -/
theorem IsParPostInterpolant.biimp {T : Set (IntFormula (Var ⊕ Par))}
    {A B₁ B₂ : IntFormula (Var ⊕ Par)}
    (h₁ : IsParPostInterpolant T A B₁) (h₂ : IsParPostInterpolant T A B₂) :
    IntProvable T (B₁.biimp B₂) :=
  biimp_of_imp_of_imp (h₁.least h₂.isParametric h₂.imp) (h₂.least h₁.isParametric h₁.imp)

/-- Monotonicity of parametric uniform post-interpolants along provable implication
`T ⊢ A₁ → A₂`. -/
theorem IsParPostInterpolant.imp_of_imp {T : Set (IntFormula (Var ⊕ Par))}
    {A₁ A₂ B₁ B₂ : IntFormula (Var ⊕ Par)}
    (h₁ : IsParPostInterpolant T A₁ B₁) (h₂ : IsParPostInterpolant T A₂ B₂)
    (hA : IntProvable T (A₁.imp A₂)) : IntProvable T (B₁.imp B₂) :=
  h₁.least h₂.isParametric (hA.imp_trans h₂.imp)

/-- Parametric uniform post-interpolants are preserved under provable equivalence of the source
formula `A`. -/
theorem IsParPostInterpolant.of_biimp {T : Set (IntFormula (Var ⊕ Par))}
    {A₁ A₂ B : IntFormula (Var ⊕ Par)} (hA : IntProvable T (A₁.biimp A₂))
    (h : IsParPostInterpolant T A₁ B) : IsParPostInterpolant T A₂ B :=
  ⟨h.isParametric, hA.and_elim_right.imp_trans h.imp,
    fun _ hC hA₂C ↦ h.least hC (hA.and_elim_left.imp_trans hA₂C)⟩

/-- Congruence of `IsParPostInterpolant` under provable bi-implication of the source formula. -/
theorem IsParPostInterpolant.congr_biimp {T : Set (IntFormula (Var ⊕ Par))}
    {A₁ A₂ B : IntFormula (Var ⊕ Par)} (hA : IntProvable T (A₁.biimp A₂)) :
    IsParPostInterpolant T A₁ B ↔ IsParPostInterpolant T A₂ B :=
  ⟨of_biimp hA, of_biimp (biimp_symm hA)⟩

/-- Parametric uniform post-interpolants are preserved under provable equivalence of the target
formula within `ℒ(par)`. -/
theorem IsParPostInterpolant.of_biimp_target {T : Set (IntFormula (Var ⊕ Par))}
    {A B₁ B₂ : IntFormula (Var ⊕ Par)} (hB₂ : IsParametric B₂)
    (hB : IntProvable T (B₁.biimp B₂)) (h : IsParPostInterpolant T A B₁) :
    IsParPostInterpolant T A B₂ :=
  ⟨hB₂, h.imp.imp_trans hB.and_elim_left,
    fun _ hC hAC ↦ hB.and_elim_right.imp_trans (h.least hC hAC)⟩

/-- Congruence of `IsParPostInterpolant` under provable bi-implication of parametric targets. -/
theorem IsParPostInterpolant.congr_biimp_target {T : Set (IntFormula (Var ⊕ Par))}
    {A B₁ B₂ : IntFormula (Var ⊕ Par)} (hB₁ : IsParametric B₁) (hB₂ : IsParametric B₂)
    (hB : IntProvable T (B₁.biimp B₂)) :
    IsParPostInterpolant T A B₁ ↔ IsParPostInterpolant T A B₂ :=
  ⟨of_biimp_target hB₂ hB, of_biimp_target hB₁ (biimp_symm hB)⟩

/-- Every parametric formula `A ∈ ℒ(par)` is its own uniform post-interpolant relative to `T`. -/
theorem IsParPostInterpolant.of_isParametric {T : Set (IntFormula (Var ⊕ Par))}
    {A : IntFormula (Var ⊕ Par)} (hA : IsParametric A) : IsParPostInterpolant T A A :=
  ⟨hA, .imp_refl A, fun _ _ h ↦ h⟩

/-- Whenever `B` is a uniform post-interpolant of `A` relative to `T`, `T ⊢ (A ↔ B) ↔ (B → A)`. -/
theorem IsParPostInterpolant.biimp_equiv_imp {T : Set (IntFormula (Var ⊕ Par))}
    {A B : IntFormula (Var ⊕ Par)} (h : IsParPostInterpolant T A B) :
    IntProvable T ((A.biimp B).biimp (B.imp A)) :=
  biimp_of_imp_of_imp (.axC2 _ _)
    (IntProvable.imp_and_iff.mpr ⟨.mp (.axI1 _ _) h.imp, .imp_refl _⟩)

/-- Whenever `B` is a uniform post-interpolant of `A` relative to `T`, `T ⊢ A → (A ↔ B)`. -/
theorem IsParPostInterpolant.imp_biimp_self {T : Set (IntFormula (Var ⊕ Par))}
    {A B : IntFormula (Var ⊕ Par)} (h : IsParPostInterpolant T A B) :
    IntProvable T (A.imp (A.biimp B)) :=
  IntProvable.imp_and_iff.mpr ⟨.mp (.axI1 _ _) h.imp, .axI1 A B⟩

/-- Adjoining a parametric axiom `E ∈ ℒ(par)` to `T` preserves uniform post-interpolants. -/
theorem IsParPostInterpolant.insert_of_isParametric {T : Set (IntFormula (Var ⊕ Par))}
    {A B E : IntFormula (Var ⊕ Par)} (h : IsParPostInterpolant T A B) (hE : IsParametric E) :
    IsParPostInterpolant (insert E T) A B := by
  refine ⟨h.isParametric, h.imp.mono (Set.subset_insert E T), fun C hC hAC ↦ ?_⟩
  rw [IntProvable.insert_iff] at hAC ⊢
  exact intProvable_imp_swap
    (h.least (isParametric_imp.mpr ⟨hE, hC⟩) (intProvable_imp_swap hAC))

/-- Over pure IPC (`∅`), `IsParPostInterpolant ∅ A B` coincides with
`IntFormula.IsIntUniformPostInterpolant (parAtomSet Var Par) A B`. -/
theorem isParPostInterpolant_empty_iff {A B : IntFormula (Var ⊕ Par)} :
    IsParPostInterpolant (∅ : Set (IntFormula (Var ⊕ Par))) A B ↔
      A.IsIntUniformPostInterpolant (parAtomSet Var Par) B := by
  simp only [isParPostInterpolant_iff, IntFormula.isIntUniformPostInterpolant_iff,
    isParametric_def]

/-- Over CPC (`ClassicIntProvable.dneSet`), `IsParPostInterpolant (dneSet _) A B` coincides with
`IntFormula.IsClassicUniformPostInterpolant (parAtomSet Var Par) A B`. -/
theorem isParPostInterpolant_dneSet_iff {A B : IntFormula (Var ⊕ Par)} :
    IsParPostInterpolant (ClassicIntProvable.dneSet (Var ⊕ Par)) A B ↔
      A.IsClassicUniformPostInterpolant (parAtomSet Var Par) B := by
  simp only [isParPostInterpolant_iff, IntFormula.isClassicUniformPostInterpolant_iff,
    isParametric_def, intProvable_dneSet_iff]

end ParametricUniformPostInterpolant

/-! ### Canonical Upward Approximations in IPC and CPC -/

section UpwardApproximations
variable {Var Par : Type u}

/-- Canonical intuitionistic upward approximation `⌈A⌉_par` of `A` over `ℒ(par)`, given by
Pitts's uniform post-interpolant `IntFormula.intUniformPostInterpolant (parAtomSet Var Par) A`. -/
@[expose] noncomputable def upwardApproxPar (A : IntFormula (Var ⊕ Par)) : IntFormula (Var ⊕ Par) :=
  A.intUniformPostInterpolant (parAtomSet Var Par)

/-- Definitional unfolding of `upwardApproxPar`. -/
lemma upwardApproxPar_def (A : IntFormula (Var ⊕ Par)) :
    upwardApproxPar A = A.intUniformPostInterpolant (parAtomSet Var Par) := rfl

/-- `upwardApproxPar A` satisfies `IntFormula.IsIntUniformPostInterpolant` over
`parAtomSet Var Par`. -/
theorem upwardApproxPar_isIntUniformPostInterpolant (A : IntFormula (Var ⊕ Par)) :
    A.IsIntUniformPostInterpolant (parAtomSet Var Par) (upwardApproxPar A) :=
  A.intUniformPostInterpolant_spec (parAtomSet Var Par)

/-- `upwardApproxPar A` is a uniform post-interpolant of `A` in IPC (`∅`). -/
theorem upwardApproxPar_spec (A : IntFormula (Var ⊕ Par)) :
    IsParPostInterpolant (∅ : Set (IntFormula (Var ⊕ Par))) A (upwardApproxPar A) :=
  isParPostInterpolant_empty_iff.mpr (upwardApproxPar_isIntUniformPostInterpolant A)

/-- `upwardApproxPar A` belongs to the parametric language `ℒ(par)`. -/
theorem upwardApproxPar_isParametric (A : IntFormula (Var ⊕ Par)) :
    IsParametric (upwardApproxPar A) :=
  (upwardApproxPar_spec A).isParametric

/-- In IPC, `∅ ⊢_IPC A → ⌈A⌉_par`. -/
theorem upwardApproxPar_imp (A : IntFormula (Var ⊕ Par)) :
    IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp (upwardApproxPar A)) :=
  (upwardApproxPar_spec A).imp

/-- Strongest parametric consequence property of `upwardApproxPar A` in IPC: for every `C ∈ ℒ(par)`
with `∅ ⊢_IPC A → C`, we have `∅ ⊢_IPC ⌈A⌉_par → C`. -/
theorem upwardApproxPar_strongest {A C : IntFormula (Var ⊕ Par)} (hC : IsParametric C)
    (hAC : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp C)) :
    IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) ((upwardApproxPar A).imp C) :=
  (upwardApproxPar_spec A).least hC hAC

/-- Uniqueness of `upwardApproxPar A` in IPC: every IPC uniform post-interpolant `B` of `A` is
provably equivalent to `upwardApproxPar A`. -/
theorem upwardApproxPar_unique {A B : IntFormula (Var ⊕ Par)}
    (hB : IsParPostInterpolant (∅ : Set (IntFormula (Var ⊕ Par))) A B) :
    IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) ((upwardApproxPar A).biimp B) :=
  (upwardApproxPar_spec A).biimp hB

/-- Every parametric formula `A ∈ ℒ(par)` is provably equivalent to `upwardApproxPar A` over any
theory `T`. -/
theorem upwardApproxPar_of_isParametric {T : Set (IntFormula (Var ⊕ Par))}
    {A : IntFormula (Var ⊕ Par)} (hA : IsParametric A) :
    IntProvable T (A.biimp (upwardApproxPar A)) :=
  ((IsParPostInterpolant.of_isParametric hA).biimp (upwardApproxPar_spec A)).mono
    (Set.empty_subset T)

/-- Monotonicity of `upwardApproxPar`: `∅ ⊢_IPC A₁ → A₂` implies
`∅ ⊢_IPC ⌈A₁⌉_par → ⌈A₂⌉_par`. -/
theorem upwardApproxPar_imp_of_imp {A₁ A₂ : IntFormula (Var ⊕ Par)}
    (h : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A₁.imp A₂)) :
    IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
      ((upwardApproxPar A₁).imp (upwardApproxPar A₂)) :=
  (upwardApproxPar_spec A₁).imp_of_imp (upwardApproxPar_spec A₂) h

/-- Congruence of `upwardApproxPar` under intuitionistic provable bi-implication. -/
theorem upwardApproxPar_biimp_of_biimp {A₁ A₂ : IntFormula (Var ⊕ Par)}
    (h : IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A₁.biimp A₂)) :
    IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
      ((upwardApproxPar A₁).biimp (upwardApproxPar A₂)) :=
  biimp_of_imp_of_imp (upwardApproxPar_imp_of_imp h.and_elim_left)
    (upwardApproxPar_imp_of_imp h.and_elim_right)

/-- Idempotence of `upwardApproxPar` modulo provable equivalence over any theory `T`. -/
theorem upwardApproxPar_idemp {T : Set (IntFormula (Var ⊕ Par))} (A : IntFormula (Var ⊕ Par)) :
    IntProvable T ((upwardApproxPar A).biimp (upwardApproxPar (upwardApproxPar A))) :=
  upwardApproxPar_of_isParametric (upwardApproxPar_isParametric A)

/-- `upwardApproxPar A` remains a uniform post-interpolant of `A` in every intuitionistic
`par`-extension `ipcExt E` (`E ∈ ℒ(par)`). -/
theorem upwardApproxPar_ipcExt_spec {E : IntFormula (Var ⊕ Par)} (hE : IsParametric E)
    (A : IntFormula (Var ⊕ Par)) :
    IsParPostInterpolant (ipcExt E) A (upwardApproxPar A) := by
  have hsing : ipcExt E = insert E (∅ : Set (IntFormula (Var ⊕ Par))) := by
    ext x; simp [ipcExt_def]
  rw [hsing]
  exact (upwardApproxPar_spec A).insert_of_isParametric hE

/-- Canonical classical upward approximation `⌈A⌉_par^CPC` of `A` over `ℒ(par)`, given by
`IntFormula.classicUniformPostInterpolant (parAtomSet Var Par) A`. -/
@[expose]
noncomputable def upwardApproxParCPC (A : IntFormula (Var ⊕ Par)) : IntFormula (Var ⊕ Par) :=
  A.classicUniformPostInterpolant (parAtomSet Var Par)

/-- Definitional unfolding of `upwardApproxParCPC`. -/
lemma upwardApproxParCPC_def (A : IntFormula (Var ⊕ Par)) :
    upwardApproxParCPC A = A.classicUniformPostInterpolant (parAtomSet Var Par) := rfl

/-- `upwardApproxParCPC A` satisfies `IntFormula.IsClassicUniformPostInterpolant` over
`parAtomSet Var Par`. -/
theorem upwardApproxParCPC_isClassicUniformPostInterpolant (A : IntFormula (Var ⊕ Par)) :
    A.IsClassicUniformPostInterpolant (parAtomSet Var Par) (upwardApproxParCPC A) :=
  A.classicUniformPostInterpolant_spec (parAtomSet Var Par)

/-- `upwardApproxParCPC A` is a uniform post-interpolant of `A` in CPC
(`ClassicIntProvable.dneSet`). -/
theorem upwardApproxParCPC_spec (A : IntFormula (Var ⊕ Par)) :
    IsParPostInterpolant (ClassicIntProvable.dneSet (Var ⊕ Par)) A (upwardApproxParCPC A) :=
  isParPostInterpolant_dneSet_iff.mpr (upwardApproxParCPC_isClassicUniformPostInterpolant A)

/-- `upwardApproxParCPC A` belongs to the parametric language `ℒ(par)`. -/
theorem upwardApproxParCPC_isParametric (A : IntFormula (Var ⊕ Par)) :
    IsParametric (upwardApproxParCPC A) :=
  (upwardApproxParCPC_spec A).isParametric

/-- In CPC, `∅ ⊢_CPC A → ⌈A⌉_par^CPC`. -/
theorem upwardApproxParCPC_imp (A : IntFormula (Var ⊕ Par)) :
    ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp (upwardApproxParCPC A)) :=
  intProvable_dneSet_iff.mp (upwardApproxParCPC_spec A).imp

/-- Strongest parametric consequence property of `upwardApproxParCPC A` in CPC: for every
`C ∈ ℒ(par)` with `∅ ⊢_CPC A → C`, we have `∅ ⊢_CPC ⌈A⌉_par^CPC → C`. -/
theorem upwardApproxParCPC_strongest {A C : IntFormula (Var ⊕ Par)} (hC : IsParametric C)
    (hAC : ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A.imp C)) :
    ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par))) ((upwardApproxParCPC A).imp C) :=
  intProvable_dneSet_iff.mp ((upwardApproxParCPC_spec A).least hC (intProvable_dneSet_iff.mpr hAC))

/-- Uniqueness of `upwardApproxParCPC A` in CPC: every CPC uniform post-interpolant `B` of `A` is
classically provably equivalent to `upwardApproxParCPC A`. -/
theorem upwardApproxParCPC_unique {A B : IntFormula (Var ⊕ Par)}
    (hB : IsParPostInterpolant (ClassicIntProvable.dneSet (Var ⊕ Par)) A B) :
    ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par))) ((upwardApproxParCPC A).biimp B) :=
  intProvable_dneSet_iff.mp ((upwardApproxParCPC_spec A).biimp hB)

/-- Every parametric formula `A ∈ ℒ(par)` is classically provably equivalent to
`upwardApproxParCPC A` over any theory `T`. -/
theorem upwardApproxParCPC_of_isParametric {T : Set (IntFormula (Var ⊕ Par))}
    {A : IntFormula (Var ⊕ Par)} (hA : IsParametric A) :
    ClassicIntProvable T (A.biimp (upwardApproxParCPC A)) :=
  classicIntProvable_iff.mpr
    (((IsParPostInterpolant.of_isParametric hA).biimp (upwardApproxParCPC_spec A)).mono
      Set.subset_union_right)

/-- Monotonicity of `upwardApproxParCPC`: `∅ ⊢_CPC A₁ → A₂` implies
`∅ ⊢_CPC ⌈A₁⌉_par^CPC → ⌈A₂⌉_par^CPC`. -/
theorem upwardApproxParCPC_imp_of_imp {A₁ A₂ : IntFormula (Var ⊕ Par)}
    (h : ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A₁.imp A₂)) :
    ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
      ((upwardApproxParCPC A₁).imp (upwardApproxParCPC A₂)) :=
  intProvable_dneSet_iff.mp
    ((upwardApproxParCPC_spec A₁).imp_of_imp (upwardApproxParCPC_spec A₂)
      (intProvable_dneSet_iff.mpr h))

/-- Congruence of `upwardApproxParCPC` under classical provable bi-implication. -/
theorem upwardApproxParCPC_biimp_of_biimp {A₁ A₂ : IntFormula (Var ⊕ Par)}
    (h : ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (A₁.biimp A₂)) :
    ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
      ((upwardApproxParCPC A₁).biimp (upwardApproxParCPC A₂)) := by
  have h' : IntProvable (ClassicIntProvable.dneSet (Var ⊕ Par)) (A₁.biimp A₂) :=
    intProvable_dneSet_iff.mpr h
  exact intProvable_dneSet_iff.mp (biimp_of_imp_of_imp
    ((upwardApproxParCPC_spec A₁).imp_of_imp (upwardApproxParCPC_spec A₂) h'.and_elim_left)
    ((upwardApproxParCPC_spec A₂).imp_of_imp (upwardApproxParCPC_spec A₁) h'.and_elim_right))

/-- Idempotence of `upwardApproxParCPC` modulo classical provable equivalence over any theory
`T`. -/
theorem upwardApproxParCPC_idemp {T : Set (IntFormula (Var ⊕ Par))} (A : IntFormula (Var ⊕ Par)) :
    ClassicIntProvable T
      ((upwardApproxParCPC A).biimp (upwardApproxParCPC (upwardApproxParCPC A))) :=
  upwardApproxParCPC_of_isParametric (upwardApproxParCPC_isParametric A)

/-- `upwardApproxParCPC A` remains a uniform post-interpolant of `A` in every classical
`par`-extension `cpcExt E` (`E ∈ ℒ(par)`). -/
theorem upwardApproxParCPC_cpcExt_spec {E : IntFormula (Var ⊕ Par)} (hE : IsParametric E)
    (A : IntFormula (Var ⊕ Par)) :
    IsParPostInterpolant (cpcExt E) A (upwardApproxParCPC A) := by
  rw [cpcExt_def]
  exact (upwardApproxParCPC_spec A).insert_of_isParametric hE

/-- The classical upward approximation classically implies the intuitionistic upward
approximation: `∅ ⊢_CPC ⌈A⌉_par^CPC → ⌈A⌉_par`. -/
theorem upwardApproxParCPC_imp_upwardApproxPar (A : IntFormula (Var ⊕ Par)) :
    ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
      ((upwardApproxParCPC A).imp (upwardApproxPar A)) :=
  upwardApproxParCPC_strongest (upwardApproxPar_isParametric A) (upwardApproxPar_imp A).toClassic

end UpwardApproximations

/-! ### Projection Equals Uniform Post-Interpolant -/

section ProjectionEqualsInterpolant
variable {Var Par : Type u}

/-- **Projection Equals Uniform Post-Interpolant** (general substitution-closed theory `T`): if
`E ∈ ℒ(par)` and `A` is `E`-projective relative to `T`, then `E` is a uniform post-interpolant of
`A` relative to `T`. -/
theorem isParPostInterpolant_of_isEProjective {T : Set (IntFormula (Var ⊕ Par))}
    (hT : IsParamSubstClosed T) {E A : IntFormula (Var ⊕ Par)}
    (hE : IsParametric E) (hproj : IsEProjective T E A) :
    IsParPostInterpolant T A E := by
  refine ⟨hE, hproj.imp_target, fun C hC hAC ↦ ?_⟩
  rcases hproj with ⟨θ, _, hEF⟩
  have hθ : IntProvable T ((substApply θ A).imp C) := by
    simpa only [substApply_imp, substApply_of_isParametric θ hC] using hT θ hAC
  exact hEF.and_elim_right.imp_trans hθ

/-- For any substitution-closed theory `T`, if `E ∈ ℒ(par)` is a projection of `A` (`IsEProjective
T E A`) and `B` is a uniform post-interpolant of `A` relative to `T`, then `T ⊢ E ↔ B`. -/
theorem biimp_of_isEProjective_of_isParPostInterpolant {T : Set (IntFormula (Var ⊕ Par))}
    (hT : IsParamSubstClosed T) {E A B : IntFormula (Var ⊕ Par)}
    (hE : IsParametric E) (hproj : IsEProjective T E A) (hB : IsParPostInterpolant T A B) :
    IntProvable T (E.biimp B) :=
  (isParPostInterpolant_of_isEProjective hT hE hproj).biimp hB

/-- For any substitution-closed theory `T`, if `A` is `par`-projective and `B` is a uniform
post-interpolant of `A` relative to `T`, then `A` is `B`-projective relative to `T`. -/
theorem isEProjective_of_isParProjective_of_isParPostInterpolant
    {T : Set (IntFormula (Var ⊕ Par))} (hT : IsParamSubstClosed T)
    {A B : IntFormula (Var ⊕ Par)} (hpar : IsParProjective T A)
    (hB : IsParPostInterpolant T A B) : IsEProjective T B A := by
  rcases isParProjective_iff.mp hpar with ⟨E, hE, hproj⟩
  exact (IsEProjective.of_biimp_target
    (biimp_of_isEProjective_of_isParPostInterpolant hT hE hproj hB)).mp hproj

/-- For any substitution-closed theory `T` and uniform post-interpolant `B` of `A` relative to `T`,
`A` is `par`-projective iff `A` is `B`-projective. -/
theorem isParProjective_iff_isEProjective_of_isParPostInterpolant
    {T : Set (IntFormula (Var ⊕ Par))} (hT : IsParamSubstClosed T)
    {A B : IntFormula (Var ⊕ Par)} (hB : IsParPostInterpolant T A B) :
    IsParProjective T A ↔ IsEProjective T B A :=
  ⟨fun hpar ↦ isEProjective_of_isParProjective_of_isParPostInterpolant hT hpar hB,
    fun hproj ↦ isParProjective_iff.mpr ⟨B, hB.isParametric, hproj⟩⟩

/-- **Projection Equals Uniform Post-Interpolant in IPC**: if `E ∈ ℒ(par)` and `A` is
`E`-projective in intuitionistic propositional logic, then `∅ ⊢_IPC E ↔ ⌈A⌉_par`. -/
theorem biimp_upwardApproxPar_of_isEProjective {E A : IntFormula (Var ⊕ Par)}
    (hE : IsParametric E) (hproj : IsEProjective (∅ : Set (IntFormula (Var ⊕ Par))) E A) :
    IntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.biimp (upwardApproxPar A)) :=
  biimp_of_isEProjective_of_isParPostInterpolant isParamSubstClosed_empty hE hproj
    (upwardApproxPar_spec A)

/-- **Projection Equals Uniform Post-Interpolant in CPC**: if `E ∈ ℒ(par)` and `A` is
`E`-projective in classical propositional logic, then `∅ ⊢_CPC E ↔ ⌈A⌉_par^CPC`. -/
theorem biimp_upwardApproxParCPC_of_isEProjective {E A : IntFormula (Var ⊕ Par)}
    (hE : IsParametric E)
    (hproj : IsEProjective (ClassicIntProvable.dneSet (Var ⊕ Par)) E A) :
    ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par))) (E.biimp (upwardApproxParCPC A)) :=
  intProvable_dneSet_iff.mp
    (biimp_of_isEProjective_of_isParPostInterpolant isParamSubstClosed_dneSet hE hproj
      (upwardApproxParCPC_spec A))

/-- In IPC, `A` is `par`-projective iff `A` is `⌈A⌉_par`-projective. -/
theorem isParProjective_ipc_iff_isEProjective_upwardApproxPar (A : IntFormula (Var ⊕ Par)) :
    IsParProjective (∅ : Set (IntFormula (Var ⊕ Par))) A ↔
      IsEProjective (∅ : Set (IntFormula (Var ⊕ Par))) (upwardApproxPar A) A :=
  isParProjective_iff_isEProjective_of_isParPostInterpolant isParamSubstClosed_empty
    (upwardApproxPar_spec A)

/-- In CPC, `A` is `par`-projective iff `A` is `⌈A⌉_par^CPC`-projective. -/
theorem isParProjective_cpc_iff_isEProjective_upwardApproxParCPC (A : IntFormula (Var ⊕ Par)) :
    IsParProjective (ClassicIntProvable.dneSet (Var ⊕ Par)) A ↔
      IsEProjective (ClassicIntProvable.dneSet (Var ⊕ Par)) (upwardApproxParCPC A) A :=
  isParProjective_iff_isEProjective_of_isParPostInterpolant isParamSubstClosed_dneSet
    (upwardApproxParCPC_spec A)

end ProjectionEqualsInterpolant

/-! ### From Projectivity of `A ↔ B` to Parametric Projectivity of `A` -/

section ProjectivityOfBiimp
variable {Var Par : Type u}

/-- For any parametric formula `B ∈ ℒ(par)`, a substitution `θ` unifies `A ↔ B` relative to `T`
iff `θ` is a `B`-fier of `A` relative to `T`. -/
theorem isUnifier_biimp_iff_isEFier {T : Set (IntFormula (Var ⊕ Par))}
    {A B : IntFormula (Var ⊕ Par)} (hB : IsParametric B)
    {θ : Var → IntFormula (Var ⊕ Par)} :
    IsUnifier T (A.biimp B) θ ↔ IsEFier T B A θ := by
  rw [isUnifier_def, isEFier_def, substApply_biimp, substApply_of_isParametric θ hB]

/-- For any substitution-closed theory `T` and uniform post-interpolant `B` of `A` relative to `T`,
a substitution `θ` unifies `B → A` iff `θ` is a `B`-fier of `A`. -/
theorem isUnifier_imp_iff_isEFier_of_isParPostInterpolant {T : Set (IntFormula (Var ⊕ Par))}
    (hT : IsParamSubstClosed T) {A B : IntFormula (Var ⊕ Par)}
    (hB : IsParPostInterpolant T A B) {θ : Var → IntFormula (Var ⊕ Par)} :
    IsUnifier T (B.imp A) θ ↔ IsEFier T B A θ := by
  rw [isUnifier_def, isEFier_def, substApply_imp, substApply_of_isParametric θ hB.isParametric,
    biimp_iff_imp_and_imp]
  have hθAB : IntProvable T ((substApply θ A).imp B) := by
    simpa only [substApply_imp, substApply_of_isParametric θ hB.isParametric] using hT θ hB.imp
  exact ⟨fun h ↦ ⟨hθAB, h⟩, fun h ↦ h.2⟩

/-- For any substitution-closed theory `T` and uniform post-interpolant `B` of `A` relative to `T`,
`θ` is a projective unifier of `A ↔ B` iff `θ` is a projective unifier of `B → A`. -/
theorem isProjectiveEFier_biimp_iff_isProjectiveEFier_imp {T : Set (IntFormula (Var ⊕ Par))}
    (hT : IsParamSubstClosed T) {A B : IntFormula (Var ⊕ Par)}
    (hB : IsParPostInterpolant T A B) {θ : Var → IntFormula (Var ⊕ Par)} :
    IsProjectiveEFier T .top (A.biimp B) θ ↔ IsProjectiveEFier T .top (B.imp A) θ := by
  rw [isProjectiveEFier_def, isProjectiveEFier_def, ← isUnifier_iff_isEFier_top,
    ← isUnifier_iff_isEFier_top, isUnifier_biimp_iff_isEFier hB.isParametric,
    isUnifier_imp_iff_isEFier_of_isParPostInterpolant hT hB]
  exact and_congr_left fun _ ↦ forall_congr' fun _ ↦
    intProvable_insert_iff_of_biimp hB.biimp_equiv_imp

/-- For any substitution-closed theory `T` and uniform post-interpolant `B` of `A` relative to `T`,
`A ↔ B` is projective iff `B → A` is projective. -/
theorem isProjective_biimp_iff_isProjective_imp {T : Set (IntFormula (Var ⊕ Par))}
    (hT : IsParamSubstClosed T) {A B : IntFormula (Var ⊕ Par)}
    (hB : IsParPostInterpolant T A B) :
    IsProjective T (A.biimp B) ↔ IsProjective T (B.imp A) :=
  IsEProjective.of_biimp hT hB.biimp_equiv_imp

/-- Every projective unifier of `A ↔ B` is a projective `B`-fier of `A` whenever `B` is a uniform
post-interpolant of `A` relative to `T`. -/
theorem isProjectiveEFier_of_isProjectiveEFier_biimp {T : Set (IntFormula (Var ⊕ Par))}
    {A B : IntFormula (Var ⊕ Par)} (hB : IsParPostInterpolant T A B)
    {θ : Var → IntFormula (Var ⊕ Par)} (hθ : IsProjectiveEFier T .top (A.biimp B) θ) :
    IsProjectiveEFier T B A θ := by
  refine ⟨fun a ↦ ?_, (isUnifier_biimp_iff_isEFier hB.isParametric).mp
    (isUnifier_iff_isEFier_top.mpr hθ.2)⟩
  have h1 : IntProvable T ((A.biimp B).imp ((substLift θ a).biimp (.var a))) :=
    IntProvable.insert_iff.mp (hθ.1 a)
  exact IntProvable.insert_iff.mpr (hB.imp_biimp_self.imp_trans h1)

/-- Every projective unifier of `A ↔ B` is a projective parametrifier of `A` whenever `B` is a
uniform post-interpolant of `A` relative to `T`. -/
theorem isProjectiveGammaFier_univ_of_isProjectiveEFier_biimp
    {T : Set (IntFormula (Var ⊕ Par))} {A B : IntFormula (Var ⊕ Par)}
    (hB : IsParPostInterpolant T A B) {θ : Var → IntFormula (Var ⊕ Par)}
    (hθ : IsProjectiveEFier T .top (A.biimp B) θ) :
    IsProjectiveGammaFier T Set.univ A θ :=
  let h := isProjectiveEFier_of_isProjectiveEFier_biimp hB hθ
  ⟨h.1, B, ⟨Set.mem_univ B, hB.isParametric⟩, h.2⟩

/-- If `B` is a uniform post-interpolant of `A` relative to `T` and `A ↔ B` is projective, then `A`
is `B`-projective relative to `T`. -/
theorem isEProjective_of_isProjective_biimp_postInterpolant
    {T : Set (IntFormula (Var ⊕ Par))} {A B : IntFormula (Var ⊕ Par)}
    (hB : IsParPostInterpolant T A B) (hproj : IsProjective T (A.biimp B)) :
    IsEProjective T B A :=
  let ⟨θ, hθ⟩ := hproj
  ⟨θ, isProjectiveEFier_of_isProjectiveEFier_biimp hB hθ⟩

/-- If `B` is a uniform post-interpolant of `A` relative to `T` and `A ↔ B` is projective, then `A`
is `par`-projective relative to `T`. -/
theorem isParProjective_of_isProjective_biimp_postInterpolant
    {T : Set (IntFormula (Var ⊕ Par))} {A B : IntFormula (Var ⊕ Par)}
    (hB : IsParPostInterpolant T A B) (hproj : IsProjective T (A.biimp B)) :
    IsParProjective T A :=
  isParProjective_iff.mpr
    ⟨B, hB.isParametric, isEProjective_of_isProjective_biimp_postInterpolant hB hproj⟩

/-- For any substitution-closed theory `T` and uniform post-interpolant `B` of `A` relative to `T`,
projectivity of `B → A` implies `B`-projectivity of `A`. -/
theorem isEProjective_of_isProjective_imp_postInterpolant {T : Set (IntFormula (Var ⊕ Par))}
    (hT : IsParamSubstClosed T) {A B : IntFormula (Var ⊕ Par)}
    (hB : IsParPostInterpolant T A B) (hproj : IsProjective T (B.imp A)) :
    IsEProjective T B A :=
  isEProjective_of_isProjective_biimp_postInterpolant hB
    ((isProjective_biimp_iff_isProjective_imp hT hB).mpr hproj)

/-- For any substitution-closed theory `T` and uniform post-interpolant `B` of `A` relative to `T`,
projectivity of `B → A` implies `par`-projectivity of `A`. -/
theorem isParProjective_of_isProjective_imp_postInterpolant {T : Set (IntFormula (Var ⊕ Par))}
    (hT : IsParamSubstClosed T) {A B : IntFormula (Var ⊕ Par)}
    (hB : IsParPostInterpolant T A B) (hproj : IsProjective T (B.imp A)) :
    IsParProjective T A :=
  isParProjective_of_isProjective_biimp_postInterpolant hB
    ((isProjective_biimp_iff_isProjective_imp hT hB).mpr hproj)

/-- In IPC, every projective unifier of `A ↔ ⌈A⌉_par` is a projective `⌈A⌉_par`-fier of `A`. -/
theorem isProjectiveEFier_upwardApproxPar_of_isProjectiveEFier_biimp
    {A : IntFormula (Var ⊕ Par)} {θ : Var → IntFormula (Var ⊕ Par)}
    (hθ : IsProjectiveEFier (∅ : Set (IntFormula (Var ⊕ Par))) .top
      (A.biimp (upwardApproxPar A)) θ) :
    IsProjectiveEFier (∅ : Set (IntFormula (Var ⊕ Par))) (upwardApproxPar A) A θ :=
  isProjectiveEFier_of_isProjectiveEFier_biimp (upwardApproxPar_spec A) hθ

/-- In IPC, projectivity of `A ↔ ⌈A⌉_par` implies `⌈A⌉_par`-projectivity of `A`. -/
theorem isEProjective_upwardApproxPar_of_isProjective_biimp {A : IntFormula (Var ⊕ Par)}
    (hproj : IsProjective (∅ : Set (IntFormula (Var ⊕ Par))) (A.biimp (upwardApproxPar A))) :
    IsEProjective (∅ : Set (IntFormula (Var ⊕ Par))) (upwardApproxPar A) A :=
  isEProjective_of_isProjective_biimp_postInterpolant (upwardApproxPar_spec A) hproj

/-- In IPC, projectivity of `A ↔ ⌈A⌉_par` implies `par`-projectivity of `A`. -/
theorem isParProjective_ipc_of_isProjective_biimp_upwardApproxPar {A : IntFormula (Var ⊕ Par)}
    (hproj : IsProjective (∅ : Set (IntFormula (Var ⊕ Par))) (A.biimp (upwardApproxPar A))) :
    IsParProjective (∅ : Set (IntFormula (Var ⊕ Par))) A :=
  isParProjective_of_isProjective_biimp_postInterpolant (upwardApproxPar_spec A) hproj

/-- In IPC, `A ↔ ⌈A⌉_par` is projective iff `⌈A⌉_par → A` is projective. -/
theorem isProjective_biimp_upwardApproxPar_iff_imp (A : IntFormula (Var ⊕ Par)) :
    IsProjective (∅ : Set (IntFormula (Var ⊕ Par))) (A.biimp (upwardApproxPar A)) ↔
      IsProjective (∅ : Set (IntFormula (Var ⊕ Par))) ((upwardApproxPar A).imp A) :=
  isProjective_biimp_iff_isProjective_imp isParamSubstClosed_empty (upwardApproxPar_spec A)

/-- In IPC, projectivity of `⌈A⌉_par → A` implies `par`-projectivity of `A`. -/
theorem isParProjective_ipc_of_isProjective_imp_upwardApproxPar {A : IntFormula (Var ⊕ Par)}
    (hproj : IsProjective (∅ : Set (IntFormula (Var ⊕ Par))) ((upwardApproxPar A).imp A)) :
    IsParProjective (∅ : Set (IntFormula (Var ⊕ Par))) A :=
  isParProjective_of_isProjective_imp_postInterpolant isParamSubstClosed_empty
    (upwardApproxPar_spec A) hproj

/-- In CPC, every projective unifier of `A ↔ ⌈A⌉_par^CPC` is a projective `⌈A⌉_par^CPC`-fier of
`A`. -/
theorem isProjectiveEFier_upwardApproxParCPC_of_isProjectiveEFier_biimp
    {A : IntFormula (Var ⊕ Par)} {θ : Var → IntFormula (Var ⊕ Par)}
    (hθ : IsProjectiveEFier (ClassicIntProvable.dneSet (Var ⊕ Par)) .top
      (A.biimp (upwardApproxParCPC A)) θ) :
    IsProjectiveEFier (ClassicIntProvable.dneSet (Var ⊕ Par)) (upwardApproxParCPC A) A θ :=
  isProjectiveEFier_of_isProjectiveEFier_biimp (upwardApproxParCPC_spec A) hθ

/-- In CPC, projectivity of `A ↔ ⌈A⌉_par^CPC` implies `⌈A⌉_par^CPC`-projectivity of `A`. -/
theorem isEProjective_upwardApproxParCPC_of_isProjective_biimp {A : IntFormula (Var ⊕ Par)}
    (hproj : IsProjective (ClassicIntProvable.dneSet (Var ⊕ Par))
      (A.biimp (upwardApproxParCPC A))) :
    IsEProjective (ClassicIntProvable.dneSet (Var ⊕ Par)) (upwardApproxParCPC A) A :=
  isEProjective_of_isProjective_biimp_postInterpolant (upwardApproxParCPC_spec A) hproj

/-- In CPC, projectivity of `A ↔ ⌈A⌉_par^CPC` implies `par`-projectivity of `A`. -/
theorem isParProjective_cpc_of_isProjective_biimp_upwardApproxParCPC {A : IntFormula (Var ⊕ Par)}
    (hproj : IsProjective (ClassicIntProvable.dneSet (Var ⊕ Par))
      (A.biimp (upwardApproxParCPC A))) :
    IsParProjective (ClassicIntProvable.dneSet (Var ⊕ Par)) A :=
  isParProjective_of_isProjective_biimp_postInterpolant (upwardApproxParCPC_spec A) hproj

/-- In CPC, `A ↔ ⌈A⌉_par^CPC` is projective iff `⌈A⌉_par^CPC → A` is projective. -/
theorem isProjective_biimp_upwardApproxParCPC_iff_imp (A : IntFormula (Var ⊕ Par)) :
    IsProjective (ClassicIntProvable.dneSet (Var ⊕ Par)) (A.biimp (upwardApproxParCPC A)) ↔
      IsProjective (ClassicIntProvable.dneSet (Var ⊕ Par)) ((upwardApproxParCPC A).imp A) :=
  isProjective_biimp_iff_isProjective_imp isParamSubstClosed_dneSet (upwardApproxParCPC_spec A)

/-- In CPC, projectivity of `⌈A⌉_par^CPC → A` implies `par`-projectivity of `A`. -/
theorem isParProjective_cpc_of_isProjective_imp_upwardApproxParCPC {A : IntFormula (Var ⊕ Par)}
    (hproj : IsProjective (ClassicIntProvable.dneSet (Var ⊕ Par))
      ((upwardApproxParCPC A).imp A)) :
    IsParProjective (ClassicIntProvable.dneSet (Var ⊕ Par)) A :=
  isParProjective_of_isProjective_imp_postInterpolant isParamSubstClosed_dneSet
    (upwardApproxParCPC_spec A) hproj

end ProjectivityOfBiimp

/-! ### Most General `B`-fier from a Projective Unifier of `A ↔ B` -/

section MostGeneralParametrifier
variable {Var Par : Type u}

/-- For any substitution-closed theory `T` and uniform post-interpolant `B` of `A` relative to `T`,
every projective unifier `θ` of `A ↔ B` is more general than every `B`-fier `γ` of `A`. -/
theorem moreGeneral_of_isProjective_biimp_postInterpolant_of_isEFier
    {T : Set (IntFormula (Var ⊕ Par))} (hT : IsParamSubstClosed T)
    {A B : IntFormula (Var ⊕ Par)} (hB : IsParPostInterpolant T A B)
    {θ γ : Var → IntFormula (Var ⊕ Par)}
    (hθ : IsProjectiveEFier T .top (A.biimp B) θ) (hγ : IsEFier T B A γ) :
    MoreGeneral T γ θ :=
  hθ.moreGeneral_of_isUnifier hT ((isUnifier_biimp_iff_isEFier hB.isParametric).mpr hγ)

/-- **Most General `B`-fier Property** (general substitution-closed theory `T`): if `B` is a
uniform post-interpolant of `A` relative to `T`, then every projective unifier `θ` of `A ↔ B` is a
`B`-fier of `A` that is more general than every `B`-fier `γ` of `A`. -/
theorem isEFier_and_forall_moreGeneral_of_isProjectiveEFier_biimp
    {T : Set (IntFormula (Var ⊕ Par))} (hT : IsParamSubstClosed T)
    {A B : IntFormula (Var ⊕ Par)} (hB : IsParPostInterpolant T A B)
    {θ : Var → IntFormula (Var ⊕ Par)}
    (hθ : IsProjectiveEFier T .top (A.biimp B) θ) :
    IsEFier T B A θ ∧
      ∀ γ : Var → IntFormula (Var ⊕ Par), IsEFier T B A γ → MoreGeneral T γ θ :=
  ⟨(isProjectiveEFier_of_isProjectiveEFier_biimp hB hθ).2,
    fun _ hγ ↦ moreGeneral_of_isProjective_biimp_postInterpolant_of_isEFier hT hB hθ hγ⟩

/-- In IPC, every projective unifier `θ` of `A ↔ ⌈A⌉_par` is more general than every
`⌈A⌉_par`-fier `γ` of `A`. -/
theorem moreGeneral_of_isProjective_biimp_upwardApproxPar_of_isEFier
    {A : IntFormula (Var ⊕ Par)} {θ γ : Var → IntFormula (Var ⊕ Par)}
    (hθ : IsProjectiveEFier (∅ : Set (IntFormula (Var ⊕ Par))) .top
      (A.biimp (upwardApproxPar A)) θ)
    (hγ : IsEFier (∅ : Set (IntFormula (Var ⊕ Par))) (upwardApproxPar A) A γ) :
    MoreGeneral (∅ : Set (IntFormula (Var ⊕ Par))) γ θ :=
  moreGeneral_of_isProjective_biimp_postInterpolant_of_isEFier isParamSubstClosed_empty
    (upwardApproxPar_spec A) hθ hγ

/-- **Most General `⌈A⌉_par`-fier Property in IPC**: every projective unifier `θ` of
`A ↔ ⌈A⌉_par` is a `⌈A⌉_par`-fier of `A` that is more general than every `⌈A⌉_par`-fier `γ` of
`A`. -/
theorem isEFier_and_forall_moreGeneral_of_isProjectiveEFier_biimp_ipc
    {A : IntFormula (Var ⊕ Par)} {θ : Var → IntFormula (Var ⊕ Par)}
    (hθ : IsProjectiveEFier (∅ : Set (IntFormula (Var ⊕ Par))) .top
      (A.biimp (upwardApproxPar A)) θ) :
    IsEFier (∅ : Set (IntFormula (Var ⊕ Par))) (upwardApproxPar A) A θ ∧
      ∀ γ : Var → IntFormula (Var ⊕ Par),
        IsEFier (∅ : Set (IntFormula (Var ⊕ Par))) (upwardApproxPar A) A γ →
          MoreGeneral (∅ : Set (IntFormula (Var ⊕ Par))) γ θ :=
  isEFier_and_forall_moreGeneral_of_isProjectiveEFier_biimp isParamSubstClosed_empty
    (upwardApproxPar_spec A) hθ

/-- In CPC, every projective unifier `θ` of `A ↔ ⌈A⌉_par^CPC` is more general than every
`⌈A⌉_par^CPC`-fier `γ` of `A`. -/
theorem moreGeneral_of_isProjective_biimp_upwardApproxParCPC_of_isEFier
    {A : IntFormula (Var ⊕ Par)} {θ γ : Var → IntFormula (Var ⊕ Par)}
    (hθ : IsProjectiveEFier (ClassicIntProvable.dneSet (Var ⊕ Par)) .top
      (A.biimp (upwardApproxParCPC A)) θ)
    (hγ : IsEFier (ClassicIntProvable.dneSet (Var ⊕ Par)) (upwardApproxParCPC A) A γ) :
    MoreGeneral (ClassicIntProvable.dneSet (Var ⊕ Par)) γ θ :=
  moreGeneral_of_isProjective_biimp_postInterpolant_of_isEFier isParamSubstClosed_dneSet
    (upwardApproxParCPC_spec A) hθ hγ

/-- **Most General `⌈A⌉_par^CPC`-fier Property in CPC**: every projective unifier `θ` of
`A ↔ ⌈A⌉_par^CPC` is a `⌈A⌉_par^CPC`-fier of `A` that is more general than every
`⌈A⌉_par^CPC`-fier `γ` of `A`. -/
theorem isEFier_and_forall_moreGeneral_of_isProjectiveEFier_biimp_cpc
    {A : IntFormula (Var ⊕ Par)} {θ : Var → IntFormula (Var ⊕ Par)}
    (hθ : IsProjectiveEFier (ClassicIntProvable.dneSet (Var ⊕ Par)) .top
      (A.biimp (upwardApproxParCPC A)) θ) :
    IsEFier (ClassicIntProvable.dneSet (Var ⊕ Par)) (upwardApproxParCPC A) A θ ∧
      ∀ γ : Var → IntFormula (Var ⊕ Par),
        IsEFier (ClassicIntProvable.dneSet (Var ⊕ Par)) (upwardApproxParCPC A) A γ →
          MoreGeneral (ClassicIntProvable.dneSet (Var ⊕ Par)) γ θ :=
  isEFier_and_forall_moreGeneral_of_isProjectiveEFier_biimp isParamSubstClosed_dneSet
    (upwardApproxParCPC_spec A) hθ

end MostGeneralParametrifier

/-! ### Concrete Evaluation on `p ∧ x` -/

section ConcreteWitness
variable {Var Par : Type u}

/-- Concrete witness in IPC: the upward approximation of `parAtom p ∧ varAtom x` is provably
equivalent to `parAtom p`. -/
theorem upwardApproxPar_parAtom_and_varAtom (p : Par) (x : Var) :
    IntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
      ((parAtom p).biimp (upwardApproxPar ((parAtom p).and (varAtom x)))) :=
  biimp_upwardApproxPar_of_isEProjective (isParametric_parAtom p)
    (isEProjective_parAtom_and_varAtom ∅ p x)

/-- Concrete witness in CPC: the classical upward approximation of `parAtom p ∧ varAtom x` is
classically provably equivalent to `parAtom p`. -/
theorem upwardApproxParCPC_parAtom_and_varAtom (p : Par) (x : Var) :
    ClassicIntProvable (∅ : Set (IntFormula (Var ⊕ Par)))
      ((parAtom p).biimp (upwardApproxParCPC ((parAtom p).and (varAtom x)))) :=
  biimp_upwardApproxParCPC_of_isEProjective (isParametric_parAtom p)
    (isEProjective_parAtom_and_varAtom (ClassicIntProvable.dneSet (Var ⊕ Par)) p x)

end ConcreteWitness
end Papers.arxiv_2403_19525
