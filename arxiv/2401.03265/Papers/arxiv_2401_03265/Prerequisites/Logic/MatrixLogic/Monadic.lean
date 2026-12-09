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
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Finite.Powerset

import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Zorn

/-!
# Caleiro–Marcelino Axiomatization of Finite Monadic Matrices

This module formalizes the Caleiro–Marcelino algorithmic axiomatization of finite monadic logical
matrices by finite $\Theta$-analytic $\textsc{Set-Set}$ Hilbert calculi (Caleiro–Marcelino 2019,
Theorem 3.5):

1. **Separators and monadicity**: `LogicalMatrix.IsSeparator`, `LogicalMatrix.Separates`,
   `LogicalMatrix.IsMonadic`, finite separator extraction (`IsMonadic.exists_finite_separators`),
   truth-value separator profiles (`LogicalMatrix.sepProfile`), and profile injectivity under
   separation.
2. **The Caleiro–Marcelino calculus `caleiroMarcelinoCalculus M Θ`**: schema rules separating
   non-matrix valuations on unary profiles and faithfully simulating every operation symbol of `L`
   across arbitrary arities `n : ℕ` (including nullary constants and trivial designated sets).
3. **Soundness, finitariness, $\Theta$-analytic completeness, and concrete witnesses**:
   soundness for `M` (`caleiroMarcelinoCalculus.soundForMatrix`), finite presentation under finite
   signature and finite carrier (`caleiroMarcelinoCalculus.finite_schemas`), combined
   $\Theta$-analyticity and completeness via bounded Zorn extension
   (`caleiroMarcelinoCalculus.provableIn_sepSubtermClosure_of_setSetRel`,
   `caleiroMarcelinoCalculus.isThetaAnalytic`,
   `caleiroMarcelinoCalculus.setSetProvable_iff_setSetRel`),
   main existence theorem (`LogicalMatrix.exists_finite_thetaAnalytic_calculus`), a nontrivial
   3-valued monadic witness, and an explicit non-monadic counterexample on `Language.empty`.

## Main declarations

- `MatrixLogic.LogicalMatrix.IsSeparator`, `MatrixLogic.LogicalMatrix.Separates`,
  `MatrixLogic.LogicalMatrix.IsMonadic`,
  `MatrixLogic.LogicalMatrix.IsMonadic.exists_finite_separators`.
- `MatrixLogic.LogicalMatrix.sepProfile`, `MatrixLogic.LogicalMatrix.sepProfile_injective`.
- `MatrixLogic.caleiroValRule`, `MatrixLogic.caleiroOpRule`,
  `MatrixLogic.caleiroMarcelinoCalculus`, `MatrixLogic.caleiroMarcelinoCalculus.soundForMatrix`,
  `MatrixLogic.caleiroMarcelinoCalculus.isFinitary`,
  `MatrixLogic.caleiroMarcelinoCalculus.finite_schemas`,
  `MatrixLogic.caleiroMarcelinoCalculus.provableIn_sepSubtermClosure_of_setSetRel`,
  `MatrixLogic.caleiroMarcelinoCalculus.setSetProvable_iff_setSetRel`,
  `MatrixLogic.caleiroMarcelinoCalculus.isThetaAnalytic`,
  `MatrixLogic.LogicalMatrix.exists_finite_thetaAnalytic_calculus`.
- `MatrixLogic.threeValNegMatrix_monadic`, `MatrixLogic.threeValEmpty_not_monadic`.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language

namespace MatrixLogic

/-! ### Unary Separators, Monadic Matrices, and Truth-Value Profiles -/

section MonadicSeparators

variable {L : Language.{u, v}} {A : Type w} [L.Structure A] [Nonempty A]

/-- A unary schema $\theta : L.\mathrm{Term}\,\mathrm{Unit}$ separates two truth values
`x y : A` in a matrix `M` when it evaluates inside `M.designated` on one and outside
`M.designated` on the other. -/
def LogicalMatrix.IsSeparator (M : LogicalMatrix L A) (θ : L.Term Unit) (x y : A) : Prop :=
  (θ.realize (fun _ ↦ x) ∈ M.designated ∧ θ.realize (fun _ ↦ y) ∉ M.designated) ∨
    (θ.realize (fun _ ↦ y) ∈ M.designated ∧ θ.realize (fun _ ↦ x) ∉ M.designated)

/-- Definitional expansion of `LogicalMatrix.IsSeparator`. -/
theorem LogicalMatrix.isSeparator_def (M : LogicalMatrix L A) (θ : L.Term Unit) (x y : A) :
    M.IsSeparator θ x y ↔
      (θ.realize (fun _ ↦ x) ∈ M.designated ∧ θ.realize (fun _ ↦ y) ∉ M.designated) ∨
        (θ.realize (fun _ ↦ y) ∈ M.designated ∧ θ.realize (fun _ ↦ x) ∉ M.designated) :=
  Iff.rfl

/-- Logical iff characterization of `LogicalMatrix.IsSeparator`. -/
@[simp, grind =]
theorem LogicalMatrix.isSeparator_iff_not_iff (M : LogicalMatrix L A) (θ : L.Term Unit)
    (x y : A) :
    M.IsSeparator θ x y ↔
      ¬ (θ.realize (fun _ ↦ x) ∈ M.designated ↔ θ.realize (fun _ ↦ y) ∈ M.designated) := by
  simp only [LogicalMatrix.IsSeparator, not_iff]
  tauto

/-- Symmetry of `LogicalMatrix.IsSeparator`. -/
theorem LogicalMatrix.IsSeparator.symm {M : LogicalMatrix L A} {θ : L.Term Unit} {x y : A}
    (h : M.IsSeparator θ x y) : M.IsSeparator θ y x := by
  rw [LogicalMatrix.isSeparator_iff_not_iff] at h ⊢
  exact fun heqv ↦ h heqv.symm

/-- A unary schema set `Θ` separates a matrix `M` when every pair of distinct truth values in `A`
is separated by some `θ ∈ Θ`. -/
def LogicalMatrix.Separates (M : LogicalMatrix L A) (Θ : Set (L.Term Unit)) : Prop :=
  ∀ ⦃x y : A⦄, x ≠ y → ∃ θ ∈ Θ, M.IsSeparator θ x y

/-- Definitional expansion of `LogicalMatrix.Separates`. -/
theorem LogicalMatrix.separates_def (M : LogicalMatrix L A) (Θ : Set (L.Term Unit)) :
    M.Separates Θ ↔ ∀ ⦃x y : A⦄, x ≠ y → ∃ θ ∈ Θ, M.IsSeparator θ x y := Iff.rfl

/-- Monotonicity of `LogicalMatrix.Separates` in `Θ`. -/
theorem LogicalMatrix.Separates.mono {M : LogicalMatrix L A} {Θ₁ Θ₂ : Set (L.Term Unit)}
    (h : M.Separates Θ₁) (hsub : Θ₁ ⊆ Θ₂) : M.Separates Θ₂ := by
  intro x y hne
  obtain ⟨θ, hθ, hsep⟩ := h hne
  exact ⟨θ, hsub hθ, hsep⟩

/-- A logical matrix `M` is monadic when some unary schema separates each pair of distinct truth
values. -/
def LogicalMatrix.IsMonadic (M : LogicalMatrix L A) : Prop :=
  M.Separates Set.univ

/-- Definitional expansion of `LogicalMatrix.IsMonadic`. -/
theorem LogicalMatrix.isMonadic_iff (M : LogicalMatrix L A) :
    M.IsMonadic ↔ ∀ ⦃x y : A⦄, x ≠ y → ∃ θ : L.Term Unit, M.IsSeparator θ x y := by
  simp only [LogicalMatrix.IsMonadic, LogicalMatrix.Separates, Set.mem_univ, true_and]

/-- Any separating set witnesses monadicity. -/
theorem LogicalMatrix.Separates.isMonadic {M : LogicalMatrix L A} {Θ : Set (L.Term Unit)}
    (h : M.Separates Θ) : M.IsMonadic :=
  h.mono (Set.subset_univ _)

/-- Every finite monadic matrix admits a finite separating set `Θ`. -/
theorem LogicalMatrix.IsMonadic.exists_finite_separators [Finite A] {M : LogicalMatrix L A}
    (h : M.IsMonadic) :
    ∃ Θ : Set (L.Term Unit), Θ.Finite ∧ M.Separates Θ := by
  classical
  let Diff := {p : A × A // p.1 ≠ p.2}
  let pick : Diff → L.Term Unit := fun p ↦ Classical.choose (h p.2)
  refine ⟨Set.range pick, Set.finite_range pick, ?_⟩
  intro x y hne
  exact ⟨pick ⟨(x, y), hne⟩, ⟨⟨(x, y), hne⟩, rfl⟩, (Classical.choose_spec (h hne)).2⟩

/-- Extended separator profile of a truth value `x : A` inside `insert (Term.var ()) Θ`:
the subset of schemas `θ ∈ insert (Term.var ()) Θ` evaluating to a designated value on `x`. -/
def LogicalMatrix.sepProfile (M : LogicalMatrix L A) (Θ : Set (L.Term Unit)) (x : A) :
    Set (L.Term Unit) :=
  {θ ∈ insert (Term.var ()) Θ | θ.realize (fun _ ↦ x) ∈ M.designated}

/-- Membership characterization for `LogicalMatrix.sepProfile`. -/
@[simp, grind =]
theorem LogicalMatrix.mem_sepProfile_iff (M : LogicalMatrix L A) (Θ : Set (L.Term Unit))
    (x : A) (θ : L.Term Unit) :
    θ ∈ M.sepProfile Θ x ↔
      θ ∈ insert (Term.var ()) Θ ∧ θ.realize (fun _ ↦ x) ∈ M.designated :=
  Iff.rfl

/-- Every `sepProfile M Θ x` is contained in `insert (Term.var ()) Θ`. -/
theorem LogicalMatrix.sepProfile_subset (M : LogicalMatrix L A) (Θ : Set (L.Term Unit)) (x : A) :
    M.sepProfile Θ x ⊆ insert (Term.var ()) Θ :=
  fun _ h ↦ h.1

/-- When `Θ` separates `M`, the profile map `M.sepProfile Θ : A → Set (L.Term Unit)` is
injective. -/
theorem LogicalMatrix.sepProfile_injective {M : LogicalMatrix L A} {Θ : Set (L.Term Unit)}
    (hsep : M.Separates Θ) : Function.Injective (M.sepProfile Θ) := by
  intro x y heq
  by_contra hne
  obtain ⟨θ, hθΘ, hxy⟩ := hsep hne
  have hmem : θ ∈ insert (Term.var ()) Θ := Set.mem_insert_of_mem _ hθΘ
  have heqv : θ ∈ M.sepProfile Θ x ↔ θ ∈ M.sepProfile Θ y := by rw [heq]
  simp only [LogicalMatrix.mem_sepProfile_iff, hmem, true_and] at heqv
  exact (LogicalMatrix.isSeparator_iff_not_iff M θ x y).mp hxy heqv

end MonadicSeparators

/-! ### Caleiro–Marcelino Calculus Construction, Soundness, and Finiteness -/

section CaleiroMarcelinoCalculus

variable {L : Language.{u, v}} {A : Type w} [L.Structure A] [Nonempty A]
variable {P : Type*}

/-- Type-1 Caleiro–Marcelino valuation rule on `p₀ : P`, eliminating subsets `X` of
`insert (Term.var ()) Θ` that are not realized as `M.sepProfile Θ a` for any `a : A`. -/
def caleiroValRule (Θ : Set (L.Term Unit)) (p₀ : P) (X : Set (L.Term Unit)) : SetSetRule L P where
  premises := (fun θ : L.Term Unit ↦ θ.applyUnary (Term.var p₀)) '' X
  conclusions :=
    (fun θ : L.Term Unit ↦ θ.applyUnary (Term.var p₀)) '' (insert (Term.var ()) Θ \ X)

/-- Head schema formula for `caleiroOpRule`. -/
def caleiroOpHead (vars : ℕ ↪ P) {n : ℕ} (c : L.Functions n) (θ : L.Term Unit) : L.Term P :=
  θ.applyUnary (Term.func c fun i : Fin n ↦ Term.var (vars i.1))

/-- Argument premise formulas for `caleiroOpRule`. -/
def caleiroArgPremises (M : LogicalMatrix L A) (Θ : Set (L.Term Unit))
    (vars : ℕ ↪ P) {n : ℕ} (a : Fin n → A) : Set (L.Term P) :=
  ⋃ i : Fin n,
    (fun θ' : L.Term Unit ↦ θ'.applyUnary (Term.var (vars i.1))) '' M.sepProfile Θ (a i)

/-- Argument conclusion formulas for `caleiroOpRule`. -/
def caleiroArgConclusions (M : LogicalMatrix L A) (Θ : Set (L.Term Unit))
    (vars : ℕ ↪ P) {n : ℕ} (a : Fin n → A) : Set (L.Term P) :=
  ⋃ i : Fin n,
    (fun θ' : L.Term Unit ↦ θ'.applyUnary (Term.var (vars i.1))) ''
      (insert (Term.var ()) Θ \ M.sepProfile Θ (a i))

/-- Type-2 Caleiro–Marcelino operation rule simulating `c : L.Functions n` on argument tuple
`a : Fin n → A` and schema `θ : L.Term Unit` over distinct schema variables `vars : ℕ ↪ P`. -/
noncomputable def caleiroOpRule (M : LogicalMatrix L A) (Θ : Set (L.Term Unit))
    (vars : ℕ ↪ P) {n : ℕ} (c : L.Functions n) (a : Fin n → A) (θ : L.Term Unit) :
    SetSetRule L P := by
  classical
  exact if θ.realize (fun _ ↦ Structure.funMap c a) ∈ M.designated then
    ⟨caleiroArgPremises M Θ vars a,
      insert (caleiroOpHead vars c θ) (caleiroArgConclusions M Θ vars a)⟩
  else
    ⟨insert (caleiroOpHead vars c θ) (caleiroArgPremises M Θ vars a),
      caleiroArgConclusions M Θ vars a⟩

/-- Positive branch evaluation of `caleiroOpRule`. -/
theorem caleiroOpRule_of_mem (M : LogicalMatrix L A) (Θ : Set (L.Term Unit))
    (vars : ℕ ↪ P) {n : ℕ} (c : L.Functions n) (a : Fin n → A) (θ : L.Term Unit)
    (hD : θ.realize (fun _ ↦ Structure.funMap c a) ∈ M.designated) :
    caleiroOpRule M Θ vars c a θ =
      ⟨caleiroArgPremises M Θ vars a,
        insert (caleiroOpHead vars c θ) (caleiroArgConclusions M Θ vars a)⟩ := by
  classical
  dsimp only [caleiroOpRule]
  split_ifs
  rfl

/-- Negative branch evaluation of `caleiroOpRule`. -/
theorem caleiroOpRule_of_notMem (M : LogicalMatrix L A) (Θ : Set (L.Term Unit))
    (vars : ℕ ↪ P) {n : ℕ} (c : L.Functions n) (a : Fin n → A) (θ : L.Term Unit)
    (hD : θ.realize (fun _ ↦ Structure.funMap c a) ∉ M.designated) :
    caleiroOpRule M Θ vars c a θ =
      ⟨insert (caleiroOpHead vars c θ) (caleiroArgPremises M Θ vars a),
        caleiroArgConclusions M Θ vars a⟩ := by
  classical
  dsimp only [caleiroOpRule]
  split_ifs
  rfl

/-- The Caleiro–Marcelino $\textsc{Set-Set}$ calculus $\mathsf{R}_{\mathbb{M}}^{\Theta}$
associated to a logical matrix `M` and unary separator set `Θ` over an infinite variable carrier
`P`. -/
noncomputable def caleiroMarcelinoCalculus (M : LogicalMatrix L A) (Θ : Set (L.Term Unit))
    (P : Type*) [Infinite P] : SetSetCalculus L P where
  schemas :=
    {r | ∃ X ⊆ insert (Term.var ()) Θ,
      X ∉ Set.range (M.sepProfile Θ) ∧
        r = caleiroValRule Θ (Infinite.natEmbedding P 0) X} ∪
    {r | ∃ (nc : Σ n, L.Functions n) (a : Fin nc.1 → A) (θ : L.Term Unit),
      θ ∈ insert (Term.var ()) Θ ∧
        r = caleiroOpRule M Θ (Infinite.natEmbedding P) nc.2 a θ}

/-- Soundness of every `caleiroValRule` eliminated outside `Set.range (M.sepProfile Θ)`. -/
theorem caleiroValRule_sound (M : LogicalMatrix L A) {Θ : Set (L.Term Unit)} (p₀ : P)
    {X : Set (L.Term Unit)} (hXsub : X ⊆ insert (Term.var ()) Θ)
    (hXnot : X ∉ Set.range (M.sepProfile Θ)) :
    M.setSetRel P (caleiroValRule Θ p₀ X).premises (caleiroValRule Θ p₀ X).conclusions := by
  rw [LogicalMatrix.setSetRel_iff]
  intro v hv
  by_contra hnot
  push Not at hnot
  apply hXnot
  refine ⟨v p₀, ?_⟩
  ext θ
  simp only [LogicalMatrix.mem_sepProfile_iff]
  constructor
  · intro ⟨hθins, hθD⟩
    by_contra hθX
    have hmem : θ.applyUnary (Term.var p₀) ∈ (caleiroValRule Θ p₀ X).conclusions :=
      ⟨θ, ⟨hθins, hθX⟩, rfl⟩
    have hD : (θ.applyUnary (Term.var p₀)).realize v ∉ M.designated := hnot _ hmem
    simp only [Term.realize_applyUnary, Term.realize_var] at hD
    exact hD hθD
  · intro hθX
    refine ⟨hXsub hθX, ?_⟩
    have hmem : θ.applyUnary (Term.var p₀) ∈ (caleiroValRule Θ p₀ X).premises := ⟨θ, hθX, rfl⟩
    have hD := hv _ hmem
    simpa only [Term.realize_applyUnary, Term.realize_var] using hD

/-- Soundness of every `caleiroOpRule` whenever `Θ` separates `M`. -/
theorem caleiroOpRule_sound {M : LogicalMatrix L A} {Θ : Set (L.Term Unit)}
    (hsep : M.Separates Θ) (vars : ℕ ↪ P) {n : ℕ} (c : L.Functions n) (a : Fin n → A)
    (θ : L.Term Unit) :
    M.setSetRel P (caleiroOpRule M Θ vars c a θ).premises
      (caleiroOpRule M Θ vars c a θ).conclusions := by
  classical
  rw [LogicalMatrix.setSetRel_iff]
  intro v hv
  by_contra hnot
  push Not at hnot
  have hargPre_sub : caleiroArgPremises M Θ vars a ⊆ (caleiroOpRule M Θ vars c a θ).premises := by
    by_cases hD : θ.realize (fun _ ↦ Structure.funMap c a) ∈ M.designated
    · rw [caleiroOpRule_of_mem M Θ vars c a θ hD]
    · rw [caleiroOpRule_of_notMem M Θ vars c a θ hD]
      exact Set.subset_insert _ _
  have hargConc_sub :
      caleiroArgConclusions M Θ vars a ⊆ (caleiroOpRule M Θ vars c a θ).conclusions := by
    by_cases hD : θ.realize (fun _ ↦ Structure.funMap c a) ∈ M.designated
    · rw [caleiroOpRule_of_mem M Θ vars c a θ hD]
      exact Set.subset_insert _ _
    · rw [caleiroOpRule_of_notMem M Θ vars c a θ hD]
  have hv_arg : ∀ i : Fin n, v (vars i.1) = a i := by
    intro i
    apply M.sepProfile_injective hsep
    ext θ'
    simp only [LogicalMatrix.mem_sepProfile_iff]
    constructor
    · intro ⟨hθ'ins, hθ'D⟩
      by_contra hθ'a
      have hmem : θ'.applyUnary (Term.var (vars i.1)) ∈ caleiroArgConclusions M Θ vars a := by
        refine Set.mem_iUnion.mpr ⟨i, θ', ⟨hθ'ins, ?_⟩, rfl⟩
        simpa only [LogicalMatrix.mem_sepProfile_iff, hθ'ins, true_and] using hθ'a
      have hD := hnot _ (hargConc_sub hmem)
      simp only [Term.realize_applyUnary, Term.realize_var] at hD
      exact hD hθ'D
    · intro ⟨hθ'ins, hθ'D⟩
      refine ⟨hθ'ins, ?_⟩
      have hmem : θ'.applyUnary (Term.var (vars i.1)) ∈ caleiroArgPremises M Θ vars a :=
        Set.mem_iUnion.mpr ⟨i, θ', ⟨hθ'ins, hθ'D⟩, rfl⟩
      have hD := hv _ (hargPre_sub hmem)
      simpa only [Term.realize_applyUnary, Term.realize_var] using hD
  have hhead_val :
      (caleiroOpHead vars c θ).realize v = θ.realize (fun _ ↦ Structure.funMap c a) := by
    simp only [caleiroOpHead, Term.realize_applyUnary, Term.realize_func, Term.realize_var, hv_arg]
  by_cases hD : θ.realize (fun _ ↦ Structure.funMap c a) ∈ M.designated
  · rw [caleiroOpRule_of_mem M Θ vars c a θ hD] at hnot
    have hfail := hnot (caleiroOpHead vars c θ) (Set.mem_insert _ _)
    rw [hhead_val] at hfail
    exact hfail hD
  · rw [caleiroOpRule_of_notMem M Θ vars c a θ hD] at hv
    have hsucc := hv (caleiroOpHead vars c θ) (Set.mem_insert _ _)
    rw [hhead_val] at hsucc
    exact hD hsucc

/-- Soundness of `caleiroMarcelinoCalculus M Θ` for `M` whenever `Θ` separates `M`. -/
theorem caleiroMarcelinoCalculus.soundForMatrix {M : LogicalMatrix L A} {Θ : Set (L.Term Unit)}
    (hsep : M.Separates Θ) (P : Type*) [Infinite P] :
    (caleiroMarcelinoCalculus M Θ P).SoundForMatrix M := by
  rintro r (⟨X, hXsub, hXnot, rfl⟩ | ⟨nc, a, θ, _, rfl⟩)
  · exact caleiroValRule_sound M _ hXsub hXnot
  · exact caleiroOpRule_sound hsep (Infinite.natEmbedding P) nc.2 a θ

/-- Finitariness of `caleiroMarcelinoCalculus M Θ P` whenever `Θ` is finite. -/
theorem caleiroMarcelinoCalculus.isFinitary {M : LogicalMatrix L A} {Θ : Set (L.Term Unit)}
    (hΘ : Θ.Finite) (P : Type*) [Infinite P] :
    (caleiroMarcelinoCalculus M Θ P).IsFinitary := by
  classical
  have hΘhat : (insert (Term.var () : L.Term Unit) Θ).Finite := hΘ.insert _
  rintro r (⟨X, hXsub, _, rfl⟩ | ⟨⟨n, c⟩, a, θ, _, rfl⟩)
  · constructor
    · exact (hΘhat.subset hXsub).image _
    · exact hΘhat.sdiff.image _
  · have hpre : (caleiroArgPremises M Θ (Infinite.natEmbedding P) a).Finite :=
      Set.finite_iUnion fun i ↦ (hΘhat.subset (M.sepProfile_subset Θ (a i))).image _
    have hconc : (caleiroArgConclusions M Θ (Infinite.natEmbedding P) a).Finite :=
      Set.finite_iUnion fun i ↦ hΘhat.sdiff.image _
    by_cases hD : θ.realize (fun _ ↦ Structure.funMap c a) ∈ M.designated
    · rw [caleiroOpRule_of_mem M Θ (Infinite.natEmbedding P) c a θ hD]
      exact ⟨hpre, hconc.insert _⟩
    · rw [caleiroOpRule_of_notMem M Θ (Infinite.natEmbedding P) c a θ hD]
      exact ⟨hpre.insert _, hconc⟩

/-- Finite presentation of `caleiroMarcelinoCalculus M Θ P` when `L` has finitely many operation
symbols, `A` is finite, and `Θ` is finite. -/
theorem caleiroMarcelinoCalculus.finite_schemas [Finite (Σ n, L.Functions n)] [Finite A]
    {M : LogicalMatrix L A} {Θ : Set (L.Term Unit)} (hΘ : Θ.Finite)
    (P : Type*) [Infinite P] :
    (caleiroMarcelinoCalculus M Θ P).schemas.Finite := by
  classical
  have hΘhat : (insert (Term.var () : L.Term Unit) Θ).Finite := hΘ.insert _
  have h1 : {r : SetSetRule L P | ∃ X ⊆ insert (Term.var ()) Θ,
      X ∉ Set.range (M.sepProfile Θ) ∧
        r = caleiroValRule Θ (Infinite.natEmbedding P 0) X}.Finite := by
    refine (hΘhat.powerset.image (caleiroValRule Θ (Infinite.natEmbedding P 0))).subset ?_
    rintro r ⟨X, hXsub, _, rfl⟩
    exact ⟨X, hXsub, rfl⟩
  have h2 : {r : SetSetRule L P | ∃ (nc : Σ n, L.Functions n) (a : Fin nc.1 → A)
      (θ : L.Term Unit), θ ∈ insert (Term.var ()) Θ ∧
        r = caleiroOpRule M Θ (Infinite.natEmbedding P) nc.2 a θ}.Finite := by
    have hU : (⋃ (nc : Σ n, L.Functions n) (a : Fin nc.1 → A),
        (fun θ ↦ caleiroOpRule M Θ (Infinite.natEmbedding P) nc.2 a θ) ''
          insert (Term.var ()) Θ).Finite :=
      Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦ hΘhat.image _
    refine hU.subset ?_
    rintro r ⟨nc, a, θ, hθ, rfl⟩
    exact Set.mem_iUnion.mpr ⟨nc, Set.mem_iUnion.mpr ⟨a, ⟨θ, hθ, rfl⟩⟩⟩
  exact h1.union h2

end CaleiroMarcelinoCalculus

/-! ### Completeness and Theta-Analyticity of Caleiro–Marcelino Calculi -/

section CompletenessAndAnalyticity

variable {L : Language.{u, v}} {A : Type w} [L.Structure A] [Nonempty A]
variable {P : Type*}

/-- Simultaneous $\Theta$-analytic completeness of `caleiroMarcelinoCalculus M Θ P`:
whenever `M.setSetRel P Γ Δ` and `Θ` is a finite separator set for `M`, there is a bounded
derivation of `Γ ▷ Δ` inside `Term.sepSubtermClosure Θ (Γ ∪ Δ)`. -/
theorem caleiroMarcelinoCalculus.provableIn_sepSubtermClosure_of_setSetRel
    {M : LogicalMatrix L A} {Θ : Set (L.Term Unit)} (hΘ : Θ.Finite) (hsep : M.Separates Θ)
    {P : Type*} [Infinite P] {Γ Δ : Set (L.Term P)} (hM : M.setSetRel P Γ Δ) :
    SetSetProvableIn (caleiroMarcelinoCalculus M Θ P)
      (Term.sepSubtermClosure Θ (Γ ∪ Δ)) Γ Δ := by
  classical
  let R := caleiroMarcelinoCalculus M Θ P
  let S := Term.sepSubtermClosure Θ (Γ ∪ Δ)
  let Θhat : Set (L.Term Unit) := insert (Term.var ()) Θ
  have hfin : R.IsFinitary := caleiroMarcelinoCalculus.isFinitary hΘ P
  have hΓΔS : Γ ∪ Δ ⊆ S :=
    (Term.subset_setSubtermClosure (Γ ∪ Δ)).trans
      (Term.setSubtermClosure_subset_sepSubtermClosure Θ (Γ ∪ Δ))
  have hΓS : Γ ⊆ S := Set.subset_union_left.trans hΓΔS
  have hΔS : Δ ⊆ S := Set.subset_union_right.trans hΓΔS
  by_contra hnot
  let Pairs := {p : Set (L.Term P) × Set (L.Term P) //
    Γ ⊆ p.1 ∧ p.1 ⊆ S ∧ Δ ⊆ p.2 ∧ p.2 ⊆ S ∧ ¬ SetSetProvableIn R S p.1 p.2}
  let rel : Pairs → Pairs → Prop := fun p q ↦ p.1.1 ⊆ q.1.1 ∧ p.1.2 ⊆ q.1.2
  have hrel_trans : ∀ {a b c : Pairs}, rel a b → rel b c → rel a c :=
    fun hab hbc ↦ ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
  have hchain : ∀ c : Set Pairs, IsChain rel c → ∃ ub : Pairs, ∀ p ∈ c, rel p ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · let T : Set (L.Term P) := ⋃ p ∈ c, p.1.1
      let F : Set (L.Term P) := ⋃ p ∈ c, p.1.2
      obtain ⟨p₀, hp₀⟩ := hne
      have hΓT : Γ ⊆ T := p₀.2.1.trans (Set.subset_biUnion_of_mem (u := fun p ↦ p.1.1) hp₀)
      have hTS : T ⊆ S := Set.iUnion₂_subset fun p _ ↦ p.2.2.1
      have hΔF : Δ ⊆ F :=
        p₀.2.2.2.1.trans (Set.subset_biUnion_of_mem (u := fun p ↦ p.1.2) hp₀)
      have hFS : F ⊆ S := Set.iUnion₂_subset fun p _ ↦ p.2.2.2.2.1
      have hTF : ¬ SetSetProvableIn R S T F := by
        rintro ⟨d⟩
        obtain ⟨T₀, F₀, hT₀, hF₀, ⟨d₀⟩⟩ := d.finitary hfin
        have hex_fin : ∀ (s : Finset (L.Term P)) (f : Pairs → Set (L.Term P)),
            (∀ p q, rel p q → f p ⊆ f q) → ↑s ⊆ ⋃ p ∈ c, f p →
            ∃ q ∈ c, ↑s ⊆ f q := by
          intro s f hmono hs
          induction s using Finset.induction_on with
          | empty => exact ⟨p₀, hp₀, by simp⟩
          | @insert a s' _ ih =>
            rw [Finset.coe_insert, Set.insert_subset_iff] at hs
            obtain ⟨q₁, hq₁c, hq₁sub⟩ := ih hs.2
            have ha_mem : a ∈ ⋃ p ∈ c, f p := hs.1
            simp only [Set.mem_iUnion, exists_prop] at ha_mem
            rcases ha_mem with ⟨q₂, hq₂c, haq₂⟩
            rcases hc.total hq₁c hq₂c with h12 | h21
            · refine ⟨q₂, hq₂c, ?_⟩
              rw [Finset.coe_insert, Set.insert_subset_iff]
              exact ⟨haq₂, hq₁sub.trans (hmono q₁ q₂ h12)⟩
            · refine ⟨q₁, hq₁c, ?_⟩
              rw [Finset.coe_insert, Set.insert_subset_iff]
              exact ⟨hmono q₂ q₁ h21 haq₂, hq₁sub⟩
        obtain ⟨q₁, hq₁c, hq₁sub⟩ := hex_fin T₀ (fun p ↦ p.1.1) (fun _ _ hpq ↦ hpq.1) hT₀
        obtain ⟨q₂, hq₂c, hq₂sub⟩ := hex_fin F₀ (fun p ↦ p.1.2) (fun _ _ hpq ↦ hpq.2) hF₀
        rcases hc.total hq₁c hq₂c with h12 | h21
        · exact q₂.2.2.2.2.2 ⟨d₀.weaken Set.Subset.rfl (hq₁sub.trans h12.1) hq₂sub⟩
        · exact q₁.2.2.2.2.2 ⟨d₀.weaken Set.Subset.rfl hq₁sub (hq₂sub.trans h21.2)⟩
      exact ⟨⟨(T, F), hΓT, hTS, hΔF, hFS, hTF⟩, fun p hp ↦
        ⟨Set.subset_biUnion_of_mem (u := fun q ↦ q.1.1) hp,
         Set.subset_biUnion_of_mem (u := fun q ↦ q.1.2) hp⟩⟩
    · refine ⟨⟨(Γ, Δ), Set.Subset.rfl, hΓS, Set.Subset.rfl, hΔS, hnot⟩, fun p hp ↦ ?_⟩
      exact False.elim (hne ⟨p, hp⟩)
  obtain ⟨⟨⟨T, F⟩, hΓT, hTS, hΔF, hFS, hnotTF⟩, hmax⟩ :=
    exists_maximal_of_chains_bounded (r := rel) hchain hrel_trans
  have hcomplete : ∀ φ ∈ S, φ ∈ T ∨ φ ∈ F := by
    intro φ hφS
    by_cases hT : SetSetProvableIn R S (insert φ T) F
    · by_cases hF : SetSetProvableIn R S T (insert φ F)
      · exact False.elim (hnotTF (SetSetProvableIn.cut hT hF))
      · right
        have hle : rel ⟨(T, F), hΓT, hTS, hΔF, hFS, hnotTF⟩
            ⟨(T, insert φ F), hΓT, hTS, hΔF.trans (Set.subset_insert φ F),
              Set.insert_subset hφS hFS, hF⟩ :=
          ⟨Set.Subset.rfl, Set.subset_insert φ F⟩
        exact (hmax _ hle).2 (Set.mem_insert φ F)
    · left
      have hle : rel ⟨(T, F), hΓT, hTS, hΔF, hFS, hnotTF⟩
          ⟨(insert φ T, F), hΓT.trans (Set.subset_insert φ T), Set.insert_subset hφS hTS,
            hΔF, hFS, hT⟩ :=
        ⟨Set.subset_insert φ T, Set.Subset.rfl⟩
      exact (hmax _ hle).1 (Set.mem_insert φ T)
  have hdisj : T ∩ F = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro φ ⟨hφT, hφF⟩
    exact hnotTF ⟨SetSetDerivIn.overlap ⟨φ, hφT, hφF⟩⟩
  have hnotT_to_F : ∀ {φ : L.Term P}, φ ∈ S → φ ∉ T → φ ∈ F := fun {φ} hφS hnT ↦
    (hcomplete φ hφS).resolve_left hnT
  have happly_mem_S : ∀ {ψ : L.Term P} {θ : L.Term Unit},
      ψ ∈ Term.setSubtermClosure (Γ ∪ Δ) → θ ∈ Θhat → θ.applyUnary ψ ∈ S := by
    intro ψ θ hψ hθ
    rcases Set.mem_insert_iff.mp hθ with rfl | hθΘ
    · rw [Term.applyUnary_var]
      exact Term.setSubtermClosure_subset_sepSubtermClosure Θ (Γ ∪ Δ) hψ
    · exact Or.inr ⟨θ, hθΘ, ψ, hψ, rfl⟩
  have hval_profile : ∀ {ψ : L.Term P}, ψ ∈ Term.setSubtermClosure (Γ ∪ Δ) →
      ∃ a : A, ∀ θ ∈ Θhat, θ.applyUnary ψ ∈ T ↔ θ ∈ M.sepProfile Θ a := by
    intro ψ hψ
    let X : Set (L.Term Unit) := {θ ∈ Θhat | θ.applyUnary ψ ∈ T}
    have hXsub : X ⊆ Θhat := fun _ h ↦ h.1
    by_cases hX : X ∈ Set.range (M.sepProfile Θ)
    · rcases hX with ⟨a, ha⟩
      refine ⟨a, fun θ hθ ↦ ?_⟩
      have heq : θ ∈ M.sepProfile Θ a ↔ θ ∈ X := by rw [ha]
      rw [heq]
      exact ⟨fun h ↦ ⟨hθ, h⟩, fun h ↦ h.2⟩
    · exfalso
      apply hnotTF
      let p₀ := Infinite.natEmbedding P 0
      let σ : P → L.Term P := fun _ ↦ ψ
      have hr : caleiroValRule Θ p₀ X ∈ R.schemas := Or.inl ⟨X, hXsub, hX, rfl⟩
      refine ⟨SetSetDerivIn.step (caleiroValRule Θ p₀ X) σ hr ?_ ?_ ?_⟩
      · rintro γ ⟨θ, hθX, rfl⟩
        rw [Term.subst_applyUnary]
        exact hθX.2
      · rintro δ ⟨θ, ⟨hθins, _⟩, rfl⟩
        rw [Term.subst_applyUnary]
        exact happly_mem_S hψ hθins
      · intro δ hδ
        refine SetSetDerivIn.overlap ?_
        rcases hδ with ⟨θ, ⟨hθins, hθnX⟩, rfl⟩
        have hnT : θ.applyUnary ψ ∉ T := fun hT ↦ hθnX ⟨hθins, hT⟩
        have hF : θ.applyUnary ψ ∈ F := hnotT_to_F (happly_mem_S hψ hθins) hnT
        rw [Term.subst_applyUnary]
        exact ⟨θ.applyUnary ψ, Set.mem_insert _ _, hF⟩
  have hprofile_node : ∀ {ψ : L.Term P} (hψ : ψ ∈ Term.setSubtermClosure (Γ ∪ Δ)),
      ∃ a : A, ∀ θ ∈ Θhat, θ.applyUnary ψ ∈ T ↔ θ ∈ M.sepProfile Θ a := fun hψ ↦ hval_profile hψ
  let nodeVal : ∀ {ψ : L.Term P}, ψ ∈ Term.setSubtermClosure (Γ ∪ Δ) → A :=
    fun hψ ↦ Classical.choose (hprofile_node hψ)
  have hnodeVal_spec : ∀ {ψ : L.Term P} (hψ : ψ ∈ Term.setSubtermClosure (Γ ∪ Δ))
      (θ : L.Term Unit), θ ∈ Θhat → (θ.applyUnary ψ ∈ T ↔ θ ∈ M.sepProfile Θ (nodeVal hψ)) :=
    fun hψ ↦ Classical.choose_spec (hprofile_node hψ)
  let v : P → A := fun p ↦
    if hp : Term.var p ∈ Term.setSubtermClosure (Γ ∪ Δ) then nodeVal hp else Classical.arbitrary A
  have hrealize_eq : ∀ ψ : L.Term P, ∀ (hψ : ψ ∈ Term.setSubtermClosure (Γ ∪ Δ)),
      ψ.realize v = nodeVal hψ := by
    intro ψ
    induction ψ with
    | var p =>
      intro hψ
      rw [Term.realize_var]
      dsimp only [v]
      split_ifs with hn
      · rfl
      · exact False.elim (hn hψ)
    | func c ts ih =>
      intro hψ
      have hts_mem : ∀ i, ts i ∈ Term.setSubtermClosure (Γ ∪ Δ) := fun i ↦
        Term.isSubterm_mem_setSubtermClosure
          ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨i, Term.isSubterm_refl _⟩)) hψ
      let a : Fin _ → A := fun i ↦ nodeVal (hts_mem i)
      have ha_eq : (fun i ↦ (ts i).realize v) = a := funext fun i ↦ ih i (hts_mem i)
      rw [Term.realize_func, ha_eq]
      symm
      by_contra hne
      obtain ⟨θ₀, hθ₀Θ, hsep₀⟩ := hsep hne
      have hθ₀hat : θ₀ ∈ Θhat := Set.mem_insert_of_mem _ hθ₀Θ
      let vars := Infinite.natEmbedding P
      let σ : P → L.Term P := fun p ↦
        if h : ∃ i : Fin _, vars i.1 = p then ts (Classical.choose h) else Term.var p
      have hσ_vars : ∀ i, σ (vars i.1) = ts i := by
        intro i
        have hex : ∃ j : Fin _, vars j.1 = vars i.1 := ⟨i, rfl⟩
        have hpos : σ (vars i.1) = ts (Classical.choose hex) := by
          dsimp only [σ]
          split_ifs
          rfl
        have heq : Classical.choose hex = i :=
          Fin.ext (vars.injective (Classical.choose_spec hex))
        rw [hpos, heq]
      have hsub_head : (caleiroOpHead vars c θ₀).subst σ =
          θ₀.applyUnary (Term.func c ts) := by
        dsimp only [caleiroOpHead]
        rw [Term.subst_applyUnary]
        change θ₀.applyUnary (Term.func c fun i ↦ σ (vars i.1)) = θ₀.applyUnary (Term.func c ts)
        simp only [hσ_vars]
      have hargPre_T : ∀ ξ ∈ caleiroArgPremises M Θ vars a, ξ.subst σ ∈ T := by
        rintro ξ hξ
        simp only [caleiroArgPremises, Set.mem_iUnion, Set.mem_image] at hξ
        rcases hξ with ⟨i, θ', hθ'a, rfl⟩
        rw [Term.subst_applyUnary]
        change θ'.applyUnary (σ (vars i.1)) ∈ T
        rw [hσ_vars]
        exact (hnodeVal_spec (hts_mem i) θ' hθ'a.1).mpr hθ'a
      have hargConc_S : ∀ δ ∈ caleiroArgConclusions M Θ vars a, δ.subst σ ∈ S := by
        rintro δ hδ
        simp only [caleiroArgConclusions, Set.mem_iUnion, Set.mem_image] at hδ
        rcases hδ with ⟨i, θ', hθ'na, rfl⟩
        rw [Term.subst_applyUnary]
        change θ'.applyUnary (σ (vars i.1)) ∈ S
        rw [hσ_vars]
        exact happly_mem_S (hts_mem i) hθ'na.1
      have hargConc_F : ∀ δ ∈ caleiroArgConclusions M Θ vars a, δ.subst σ ∈ F := by
        rintro δ hδ
        simp only [caleiroArgConclusions, Set.mem_iUnion, Set.mem_image] at hδ
        rcases hδ with ⟨i, θ', hθ'na, rfl⟩
        rw [Term.subst_applyUnary]
        change θ'.applyUnary (σ (vars i.1)) ∈ F
        rw [hσ_vars]
        have hnT : θ'.applyUnary (ts i) ∉ T := fun hT ↦
          hθ'na.2 ((hnodeVal_spec (hts_mem i) θ' hθ'na.1).mp hT)
        exact hnotT_to_F (happly_mem_S (hts_mem i) hθ'na.1) hnT
      apply hnotTF
      have hr : caleiroOpRule M Θ vars c a θ₀ ∈ R.schemas :=
        Or.inr ⟨⟨_, c⟩, a, θ₀, hθ₀hat, rfl⟩
      by_cases hD : θ₀.realize (fun _ ↦ Structure.funMap c a) ∈ M.designated
      · have hbD : θ₀.realize (fun _ ↦ nodeVal hψ) ∉ M.designated := by
          rcases hsep₀ with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact False.elim (h2 hD)
          · exact h2
        have hhead_F : θ₀.applyUnary (Term.func c ts) ∈ F := by
          refine hnotT_to_F (happly_mem_S hψ hθ₀hat) fun hT ↦ ?_
          have hprof := (hnodeVal_spec hψ θ₀ hθ₀hat).mp hT
          exact hbD hprof.2
        have hru := caleiroOpRule_of_mem M Θ vars c a θ₀ hD
        refine ⟨SetSetDerivIn.step (caleiroOpRule M Θ vars c a θ₀) σ hr ?_ ?_ ?_⟩
        · rw [hru]
          exact hargPre_T
        · rw [hru]
          rintro δ hδ
          rcases Set.mem_insert_iff.mp hδ with rfl | hδ'
          · rw [hsub_head]
            exact happly_mem_S hψ hθ₀hat
          · exact hargConc_S δ hδ'
        · intro δ hδ
          refine SetSetDerivIn.overlap ?_
          rw [hru] at hδ
          rcases Set.mem_insert_iff.mp hδ with rfl | hδ'
          · rw [hsub_head]
            exact ⟨θ₀.applyUnary (Term.func c ts), Set.mem_insert _ _, hhead_F⟩
          · exact ⟨δ.subst σ, Set.mem_insert _ _, hargConc_F δ hδ'⟩
      · have hbD : θ₀.realize (fun _ ↦ nodeVal hψ) ∈ M.designated := by
          rcases hsep₀ with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · exact False.elim (hD h1)
        have hhead_T : θ₀.applyUnary (Term.func c ts) ∈ T :=
          (hnodeVal_spec hψ θ₀ hθ₀hat).mpr ⟨hθ₀hat, hbD⟩
        have hru := caleiroOpRule_of_notMem M Θ vars c a θ₀ hD
        refine ⟨SetSetDerivIn.step (caleiroOpRule M Θ vars c a θ₀) σ hr ?_ ?_ ?_⟩
        · rw [hru]
          rintro γ hγ
          rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
          · rw [hsub_head]
            exact hhead_T
          · exact hargPre_T γ hγ'
        · rw [hru]
          exact hargConc_S
        · intro δ hδ
          rw [hru] at hδ
          exact SetSetDerivIn.overlap ⟨_, Set.mem_insert _ _, hargConc_F δ hδ⟩
  rw [LogicalMatrix.setSetRel_iff] at hM
  have hvΓ : ∀ γ ∈ Γ, γ.realize v ∈ M.designated := by
    intro γ hγ
    have hγsub : γ ∈ Term.setSubtermClosure (Γ ∪ Δ) :=
      Term.subset_setSubtermClosure (Γ ∪ Δ) (Or.inl hγ)
    rw [hrealize_eq γ hγsub]
    have hvar_in : (Term.var () : L.Term Unit) ∈ Θhat := Set.mem_insert _ _
    have hprof := (hnodeVal_spec hγsub (Term.var ()) hvar_in).mp
      (by simpa only [Term.applyUnary_var] using hΓT hγ)
    simpa only [Term.realize_var] using hprof.2
  obtain ⟨δ, hδΔ, hδD⟩ := hM v hvΓ
  have hδsub : δ ∈ Term.setSubtermClosure (Γ ∪ Δ) :=
    Term.subset_setSubtermClosure (Γ ∪ Δ) (Or.inr hδΔ)
  rw [hrealize_eq δ hδsub] at hδD
  have hvar_in : (Term.var () : L.Term Unit) ∈ Θhat := Set.mem_insert _ _
  have hδT : δ ∈ T := by
    simpa only [Term.applyUnary_var] using
      (hnodeVal_spec hδsub (Term.var ()) hvar_in).mpr ⟨hvar_in, hδD⟩
  exact Set.notMem_empty δ (hdisj ▸ ⟨hδT, hΔF hδΔ⟩)

/-- Exact equivalence between `SetSetProvable (caleiroMarcelinoCalculus M Θ P)` and
`M.setSetRel P` when `Θ` is a finite separator set for `M`. -/
theorem caleiroMarcelinoCalculus.setSetProvable_iff_setSetRel {M : LogicalMatrix L A}
    {Θ : Set (L.Term Unit)} (hΘ : Θ.Finite) (hsep : M.Separates Θ)
    (P : Type*) [Infinite P] (Γ Δ : Set (L.Term P)) :
    SetSetProvable (caleiroMarcelinoCalculus M Θ P) Γ Δ ↔ M.setSetRel P Γ Δ := by
  constructor
  · exact SetSetCalculus.sound (caleiroMarcelinoCalculus.soundForMatrix hsep P)
  · intro hM
    obtain ⟨d⟩ := caleiroMarcelinoCalculus.provableIn_sepSubtermClosure_of_setSetRel
      hΘ hsep hM
    exact ⟨d.weaken (Set.subset_univ _) Set.Subset.rfl Set.Subset.rfl⟩

/-- $\Theta$-analyticity of `caleiroMarcelinoCalculus M Θ P` for every finite separator set `Θ`
(Caleiro–Marcelino 2019, Theorem 3.5). -/
theorem caleiroMarcelinoCalculus.isThetaAnalytic {M : LogicalMatrix L A}
    {Θ : Set (L.Term Unit)} (hΘ : Θ.Finite) (hsep : M.Separates Θ)
    (P : Type*) [Infinite P] :
    (caleiroMarcelinoCalculus M Θ P).IsThetaAnalytic Θ := by
  intro Γ Δ hprov
  have hM : M.setSetRel P Γ Δ :=
    (caleiroMarcelinoCalculus.setSetProvable_iff_setSetRel hΘ hsep P Γ Δ).mp hprov
  exact caleiroMarcelinoCalculus.provableIn_sepSubtermClosure_of_setSetRel hΘ hsep hM

/-- **Caleiro–Marcelino Axiomatization Theorem (2019, Theorem 3.5)**: every finite monadic
logical matrix over a signature with finitely many function symbols is axiomatized by a finite
$\Theta$-analytic $\textsc{Set-Set}$ calculus for a finite separator set `Θ`. -/
theorem LogicalMatrix.exists_finite_thetaAnalytic_calculus [Finite (Σ n, L.Functions n)]
    [Finite A] (M : LogicalMatrix L A) (hmon : M.IsMonadic) (P : Type*) [Infinite P] :
    ∃ (Θ : Set (L.Term Unit)) (R : SetSetCalculus L P),
      Θ.Finite ∧ M.Separates Θ ∧ R.schemas.Finite ∧ R.IsFinitary ∧
        R.IsThetaAnalytic Θ ∧ SetSetProvable R = M.setSetRel P := by
  obtain ⟨Θ, hΘ, hsep⟩ := hmon.exists_finite_separators
  refine ⟨Θ, caleiroMarcelinoCalculus M Θ P, hΘ, hsep,
    caleiroMarcelinoCalculus.finite_schemas hΘ P,
    caleiroMarcelinoCalculus.isFinitary hΘ P,
    caleiroMarcelinoCalculus.isThetaAnalytic hΘ hsep P, ?_⟩
  ext Γ Δ
  exact caleiroMarcelinoCalculus.setSetProvable_iff_setSetRel hΘ hsep P Γ Δ

end CompletenessAndAnalyticity

/-! ### Concrete Monadic Witness and Non-Monadic Counterexample -/

section Examples

/-- Signature with a single unary operation symbol (negation) and no other function symbols. -/
def unaryNegLanguage : Language.{0, 0} where
  Functions
    | 1 => Unit
    | _ => Empty
  Relations _ := Empty

/-- Involutive 3-valued negation `0 ↦ 2`, `1 ↦ 1`, `2 ↦ 0` on `Fin 3`. -/
def threeValNeg : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 1
  | 2 => 0

@[simp]
theorem threeValNeg_zero : threeValNeg 0 = 2 := rfl

@[simp]
theorem threeValNeg_one : threeValNeg 1 = 1 := rfl

@[simp]
theorem threeValNeg_two : threeValNeg 2 = 0 := rfl

/-- Three-valued truth carrier `Fin 3` equipped with `threeValNeg` under `unaryNegLanguage`. -/
instance : unaryNegLanguage.Structure (Fin 3) where
  funMap := fun {n} f x ↦ match n, f with
    | 1, () => threeValNeg (x 0)
    | 0, f => Empty.elim f
    | _ + 2, f => Empty.elim f
  RelMap := fun {_} r _ ↦ Empty.elim r

/-- Concrete 3-valued matrix with unary negation and designated singleton `{0}`. -/
def threeValNegMatrix : LogicalMatrix unaryNegLanguage (Fin 3) where
  designated := {0}

/-- Positive witness: `threeValNegMatrix` is monadic with concrete nontrivial separator pair
`{var (), ¬ var ()}` (in Lean `v4.36.0-rc2` with standard axioms only). -/
theorem threeValNegMatrix_monadic :
    threeValNegMatrix.Separates
        {Term.var (), Term.func (L := unaryNegLanguage) (l := 1) () fun _ ↦ Term.var ()} ∧
      threeValNegMatrix.IsMonadic := by
  let θ₀ : unaryNegLanguage.Term Unit := Term.var ()
  let θ₁ : unaryNegLanguage.Term Unit :=
    Term.func (L := unaryNegLanguage) (l := 1) () fun _ ↦ Term.var ()
  have hθ₁_val : ∀ z : Fin 3, θ₁.realize (fun _ ↦ z) = threeValNeg z := fun _ ↦ rfl
  have hsep : threeValNegMatrix.Separates {θ₀, θ₁} := by
    intro x y hne
    fin_cases x <;> fin_cases y
    · exact absurd rfl hne
    · refine ⟨θ₀, Set.mem_insert _ _, Or.inl ⟨?_, ?_⟩⟩ <;>
        simp only [θ₀, Term.realize_var, threeValNegMatrix, Set.mem_singleton_iff] <;> decide
    · refine ⟨θ₀, Set.mem_insert _ _, Or.inl ⟨?_, ?_⟩⟩ <;>
        simp only [θ₀, Term.realize_var, threeValNegMatrix, Set.mem_singleton_iff] <;> decide
    · refine ⟨θ₀, Set.mem_insert _ _, Or.inr ⟨?_, ?_⟩⟩ <;>
        simp only [θ₀, Term.realize_var, threeValNegMatrix, Set.mem_singleton_iff] <;> decide
    · exact absurd rfl hne
    · refine ⟨θ₁, Set.mem_insert_of_mem _ (Set.mem_singleton _), Or.inr ⟨?_, ?_⟩⟩ <;>
        simp only [hθ₁_val, threeValNegMatrix, Set.mem_singleton_iff] <;> decide
    · refine ⟨θ₀, Set.mem_insert _ _, Or.inr ⟨?_, ?_⟩⟩ <;>
        simp only [θ₀, Term.realize_var, threeValNegMatrix, Set.mem_singleton_iff] <;> decide
    · refine ⟨θ₁, Set.mem_insert_of_mem _ (Set.mem_singleton _), Or.inl ⟨?_, ?_⟩⟩ <;>
        simp only [hθ₁_val, threeValNegMatrix, Set.mem_singleton_iff] <;> decide
    · exact absurd rfl hne
  exact ⟨hsep, hsep.isMonadic⟩

/-- Canonical `Language.empty` structure on `Fin 3` used for the non-monadic counterexample. -/
@[instance_reducible]
def threeValEmptyStruct : Language.empty.Structure (Fin 3) where
  funMap := fun {_} f _ ↦ Empty.elim f
  RelMap := fun {_} r _ ↦ Empty.elim r

/-- Three-valued matrix over `Language.empty` with designated singleton `{0}`. -/
def threeValEmptyMatrix : @LogicalMatrix Language.empty (Fin 3) threeValEmptyStruct _ :=
  @LogicalMatrix.mk Language.empty (Fin 3) threeValEmptyStruct _ {0}

/-- Counterexample showing hypothesis sharpness of `IsMonadic`: on `Language.empty`, every
unary term is a variable, so `threeValEmptyMatrix` fails to separate `1` and `2` and is
therefore not monadic. -/
theorem threeValEmpty_not_monadic :
    ¬ @LogicalMatrix.IsMonadic Language.empty (Fin 3) threeValEmptyStruct _
        threeValEmptyMatrix := by
  intro hmon
  obtain ⟨θ, hsep⟩ :=
    ((@LogicalMatrix.isMonadic_iff Language.empty (Fin 3) threeValEmptyStruct _
        threeValEmptyMatrix).mp hmon) (by decide : (1 : Fin 3) ≠ 2)
  cases θ with
  | var _ =>
    rw [@LogicalMatrix.isSeparator_def Language.empty (Fin 3) threeValEmptyStruct _
      threeValEmptyMatrix] at hsep
    rcases hsep with ⟨h1, _⟩ | ⟨h2, _⟩
    · simp only [Term.realize_var, Set.mem_singleton_iff, threeValEmptyMatrix] at h1
      exact absurd h1 (by decide)
    · simp only [Term.realize_var, Set.mem_singleton_iff, threeValEmptyMatrix] at h2
      exact absurd h2 (by decide)
  | func f _ => exact Empty.elim f

end Examples

end MatrixLogic
