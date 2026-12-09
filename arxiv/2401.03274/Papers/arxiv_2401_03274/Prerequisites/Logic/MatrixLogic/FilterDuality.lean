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

public import PaperLib.Logic.MatrixLogic.Calculi
import PaperLib.Logic.AlgebraicLogic.Algebraizable

/-!
# Multi-Variable Subformula Closures, Smallest Set-Set Logics, and Matrix Filter Duality

This module develops reusable proof-theoretic infrastructure for multiple-conclusion
($\textsc{Set-Set}$) Hilbert calculi and logical matrices over arbitrary first-order algebraic
signatures `L` and variable carriers `P` (Shoesmith and Smiley, 1978; Caleiro and Marcelino, 2019):

1. **Multi-variable $\Theta$-subformula closures**: `FirstOrder.Language.Term.genSepSubtermClosure`
   and `FirstOrder.Language.Term.binSepSubtermClosure`, generalizing unary $\Theta$-subformula
   closures to arbitrary multi-variable separator sets $\Theta \subseteq L.\mathrm{Term}\,P$ and
   binary connective schemas $C : L.\mathrm{Term}\,(\mathrm{Fin}\,2)$, with finiteness,
   monotonicity, subterm-preservation under substitutions, and exact bridge theorems to unary and
   binary schemas.
2. **Bounded multi-formula Cut, calculus modifications, and smallest-logic characterization**:
   tree-grafting multi-formula and finite-set Cut (`SetSetProvableIn.cut_set`,
   `SetSetProvableIn.cut_finset`), calculus modification operations (`SetSetCalculus.erase`,
   `SetSetCalculus.replace`, `SetSetCalculus.replacePair`), mutual rule-derivability equivalence
   (`setSetProvable_mono_of_derivable`, `setSetProvable_eq_of_mutual_derivable`), and the
   Shoesmith–Smiley characterization of `SetSetProvable R` as the smallest $\textsc{Set-Set}$ logic
   containing `R` (`SetSetProvable.le_of_isSetSetLogic`, `SetSetCalculus.smallest_isSetSetLogic`).
3. **Matrix filter complementation and upside-down rule duality**: `LogicalMatrix.compl`,
   `SetSetRule.flip`, and `SetSetCalculus.flip`, proving via bounded Zorn extension that rule
   inversion reverses bounded and unbounded derivability (`SetSetProvableIn.flip_iff`,
   `SetSetProvable.flip_iff`), swaps soundness and adequacy with matrix filter complementation, and
   preserves both unary `IsThetaAnalytic` and multi-variable `IsGenThetaAnalytic`.

## Main declarations

- `FirstOrder.Language.Term.IsSubterm.subst`,
  `FirstOrder.Language.Term.genSepSubtermClosure`,
  `FirstOrder.Language.Term.finite_genSepSubtermClosure`,
  `FirstOrder.Language.Term.binSepSubtermClosure`,
  `FirstOrder.Language.Term.binSepSubtermClosure_eq_genSepSubtermClosure`,
  `FirstOrder.Language.Term.sepSubtermClosure_eq_genSepSubtermClosure`.
- `MatrixLogic.SetSetProvableIn.cut_set`, `MatrixLogic.SetSetProvableIn.cut_finset`,
  `MatrixLogic.SetSetCalculus.CompleteForMatrix`, `MatrixLogic.SetSetCalculus.AdequateForMatrix`,
  `MatrixLogic.SetSetCalculus.IsGenThetaAnalytic`,
  `MatrixLogic.SetSetCalculus.erase`, `MatrixLogic.SetSetCalculus.replace`,
  `MatrixLogic.SetSetCalculus.replacePair`,
  `MatrixLogic.setSetProvable_mono_of_derivable`,
  `MatrixLogic.setSetProvable_eq_of_mutual_derivable`,
  `MatrixLogic.SetSetProvable.le_of_isSetSetLogic`,
  `MatrixLogic.SetSetCalculus.smallest_isSetSetLogic`.
- `MatrixLogic.LogicalMatrix.compl`, `MatrixLogic.LogicalMatrix.compl_setSetRel_iff`,
  `MatrixLogic.SetSetRule.flip`, `MatrixLogic.SetSetCalculus.flip`,
  `MatrixLogic.SetSetCalculus.flip_isFinitary_iff`,
  `MatrixLogic.SetSetCalculus.flip_soundForMatrix_compl`,
  `MatrixLogic.SetSetProvableIn.flip_iff`, `MatrixLogic.SetSetProvable.flip_iff`,
  `MatrixLogic.SetSetCalculus.flip_isThetaAnalytic_iff`,
  `MatrixLogic.SetSetCalculus.flip_isGenThetaAnalytic_iff`.
-/

universe u v w

open FirstOrder FirstOrder.Language

/-! ### Multi-Variable Separator Subformula Closures on Terms -/

namespace FirstOrder.Language.Term

section GenSepSubtermClosure

variable {L : Language.{u, v}} {α β : Type*}

private theorem subst_congr_vars {t : L.Term α} {σ₁ σ₂ : α → L.Term β}
    (h : Set.EqOn σ₁ σ₂ t.vars) : t.subst σ₁ = t.subst σ₂ := by
  induction t with
  | var p => exact h (by simp only [vars_var, Set.mem_singleton_iff])
  | func f ts ih =>
    simp only [subst]
    refine congrArg (func f) (funext fun i ↦ ih i fun x hx ↦ ?_)
    exact h (by simp only [vars_func, Set.mem_iUnion]; exact ⟨i, hx⟩)

@[expose] public section

/-- Subterms are preserved under term substitution. -/
theorem IsSubterm.subst {s t : L.Term α} (h : s.IsSubterm t) (σ : α → L.Term β) :
    (s.subst σ).IsSubterm (t.subst σ) := by
  induction t with
  | var x =>
    rw [isSubterm_var_iff] at h; subst h; exact isSubterm_refl _
  | func f ts ih =>
    rw [isSubterm_func_iff] at h
    rcases h with rfl | ⟨i, hi⟩
    · exact isSubterm_refl _
    · simp only [Term.subst]
      exact (isSubterm_func_iff _ _ _).mpr (Or.inr ⟨i, ih i hi⟩)

/-- Every subterm of `θ.subst σ` is either a substituted subterm of `θ` or a subterm of `σ p` for
some `p ∈ θ.vars`. -/
theorem isSubterm_subst_or {θ : L.Term α} {σ : α → L.Term β} {ψ : L.Term β}
    (h : ψ.IsSubterm (θ.subst σ)) :
    (∃ s : L.Term α, s.IsSubterm θ ∧ ψ = s.subst σ) ∨ ∃ p ∈ θ.vars, ψ.IsSubterm (σ p) := by
  induction θ with
  | var p => exact Or.inr ⟨p, by simp only [vars_var, Set.mem_singleton_iff], h⟩
  | func f ts ih =>
    simp only [subst, isSubterm_func_iff] at h
    rcases h with rfl | ⟨i, hi⟩
    · exact Or.inl ⟨func f ts, isSubterm_refl _, rfl⟩
    · rcases ih i hi with ⟨s, hs, rfl⟩ | ⟨p, hp, hψ⟩
      · exact Or.inl ⟨s, (isSubterm_func_iff _ _ _).mpr (Or.inr ⟨i, hs⟩), rfl⟩
      · exact Or.inr ⟨p, by simp only [vars_func, Set.mem_iUnion]; exact ⟨i, hp⟩, hψ⟩

/-- Generalized multi-variable $\Theta$-subformula closure of `Ω : Set (L.Term α)` relative to an
arbitrary formula set `Θ : Set (L.Term α)`: `setSubtermClosure Ω` together with all instances
`θ.subst σ` (`θ ∈ Θ`) mapping `θ.vars` into `setSubtermClosure Ω`. -/
def genSepSubtermClosure (Θ Ω : Set (L.Term α)) : Set (L.Term α) :=
  setSubtermClosure Ω ∪
    {χ | ∃ θ ∈ Θ, ∃ σ : α → L.Term α, (∀ p ∈ θ.vars, σ p ∈ setSubtermClosure Ω) ∧ χ = θ.subst σ}

theorem genSepSubtermClosure_def (Θ Ω : Set (L.Term α)) :
    genSepSubtermClosure Θ Ω =
      setSubtermClosure Ω ∪
        {χ | ∃ θ ∈ Θ, ∃ σ : α → L.Term α,
          (∀ p ∈ θ.vars, σ p ∈ setSubtermClosure Ω) ∧ χ = θ.subst σ} := rfl

theorem mem_genSepSubtermClosure_iff {Θ Ω : Set (L.Term α)} {χ : L.Term α} :
    χ ∈ genSepSubtermClosure Θ Ω ↔
      χ ∈ setSubtermClosure Ω ∨
        ∃ θ ∈ Θ, ∃ σ : α → L.Term α,
          (∀ p ∈ θ.vars, σ p ∈ setSubtermClosure Ω) ∧ χ = θ.subst σ :=
  Iff.rfl

/-- Every formula of `setSubtermClosure Ω` belongs to `genSepSubtermClosure Θ Ω`. -/
theorem setSubtermClosure_subset_genSepSubtermClosure (Θ Ω : Set (L.Term α)) :
    setSubtermClosure Ω ⊆ genSepSubtermClosure Θ Ω :=
  Set.subset_union_left

/-- Every formula of `Ω` belongs to `genSepSubtermClosure Θ Ω`. -/
theorem subset_genSepSubtermClosure (Θ Ω : Set (L.Term α)) :
    Ω ⊆ genSepSubtermClosure Θ Ω :=
  (subset_setSubtermClosure Ω).trans (setSubtermClosure_subset_genSepSubtermClosure Θ Ω)

@[simp]
theorem genSepSubtermClosure_empty_left (Ω : Set (L.Term α)) :
    genSepSubtermClosure (∅ : Set (L.Term α)) Ω = setSubtermClosure Ω := by
  ext χ
  simp only [mem_genSepSubtermClosure_iff, Set.mem_empty_iff_false, false_and, exists_false,
    or_false]

@[simp]
theorem genSepSubtermClosure_insert_var (p : α) (Θ Ω : Set (L.Term α)) :
    genSepSubtermClosure (insert (var p : L.Term α) Θ) Ω = genSepSubtermClosure Θ Ω := by
  ext χ
  simp only [mem_genSepSubtermClosure_iff, Set.mem_insert_iff]
  constructor
  · rintro (h | ⟨θ, rfl | hθ, σ, hσ, rfl⟩)
    · exact Or.inl h
    · exact Or.inl (hσ p (by simp only [vars_var, Set.mem_singleton_iff]))
    · exact Or.inr ⟨θ, hθ, σ, hσ, rfl⟩
  · rintro (h | ⟨θ, hθ, σ, hσ, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨θ, Or.inr hθ, σ, hσ, rfl⟩

/-- Generalized `{var p}`-subformula closure reduces to `setSubtermClosure`. -/
theorem genSepSubtermClosure_singleton_var (p : α) (Ω : Set (L.Term α)) :
    genSepSubtermClosure ({var p} : Set (L.Term α)) Ω = setSubtermClosure Ω := by
  have hs : ({var p} : Set (L.Term α)) = insert (var p) ∅ := by ext; simp
  rw [hs, genSepSubtermClosure_insert_var, genSepSubtermClosure_empty_left]

/-- Monotonicity of `genSepSubtermClosure` in both `Θ` and `Ω`. -/
theorem genSepSubtermClosure_mono {Θ₁ Θ₂ Ω₁ Ω₂ : Set (L.Term α)}
    (hΘ : Θ₁ ⊆ Θ₂) (hΩ : Ω₁ ⊆ Ω₂) :
    genSepSubtermClosure Θ₁ Ω₁ ⊆ genSepSubtermClosure Θ₂ Ω₂ := by
  intro χ hχ
  rcases mem_genSepSubtermClosure_iff.mp hχ with hsub | ⟨θ, hθ, σ, hσ, rfl⟩
  · exact Or.inl (setSubtermClosure_mono hΩ hsub)
  · exact Or.inr ⟨θ, hΘ hθ, σ, fun p hp ↦ setSubtermClosure_mono hΩ (hσ p hp), rfl⟩

/-- When `Ω` is nonempty, `genSepSubtermClosure Θ Ω` agrees with quantifying over total
substitutions mapping every variable into `setSubtermClosure Ω`. -/
theorem mem_genSepSubtermClosure_iff_forall {Θ Ω : Set (L.Term α)} (hΩ : Ω.Nonempty)
    {χ : L.Term α} :
    χ ∈ genSepSubtermClosure Θ Ω ↔
      χ ∈ setSubtermClosure Ω ∨
        ∃ θ ∈ Θ, ∃ σ : α → L.Term α, (∀ p, σ p ∈ setSubtermClosure Ω) ∧ χ = θ.subst σ := by
  classical
  obtain ⟨φ₀, hφ₀⟩ := hΩ
  have hφ₀S : φ₀ ∈ setSubtermClosure Ω := subset_setSubtermClosure Ω hφ₀
  simp only [mem_genSepSubtermClosure_iff]
  refine or_congr_right ⟨?_, fun ⟨θ, hθ, σ, hσ, hχ⟩ ↦ ⟨θ, hθ, σ, fun p _ ↦ hσ p, hχ⟩⟩
  rintro ⟨θ, hθ, σ, hσ, rfl⟩
  refine ⟨θ, hθ, fun p ↦ if p ∈ θ.vars then σ p else φ₀, fun p ↦ ?_,
    subst_congr_vars fun p hp ↦ by simp only [hp, ↓reduceIte]⟩
  dsimp only
  split_ifs with hp
  · exact hσ p hp
  · exact hφ₀S

/-- Generalized $\Theta$-subformula closure of a finite set `Ω` under finite `Θ` is finite. -/
theorem finite_genSepSubtermClosure {Θ Ω : Set (L.Term α)} (hΘ : Θ.Finite) (hΩ : Ω.Finite) :
    (genSepSubtermClosure Θ Ω).Finite := by
  classical
  have hS : (setSubtermClosure Ω).Finite := finite_setSubtermClosure hΩ
  have _ : Finite (setSubtermClosure Ω) := hS.to_subtype
  have hinst : ∀ θ : L.Term α,
      ({χ | ∃ σ : α → L.Term α, (∀ p ∈ θ.vars, σ p ∈ setSubtermClosure Ω) ∧ χ = θ.subst σ} :
        Set (L.Term α)).Finite := by
    intro θ
    have _ : Finite θ.vars := (finite_vars θ).to_subtype
    let extSubst : (θ.vars → setSubtermClosure Ω) → α → L.Term α :=
      fun f p ↦ if hp : p ∈ θ.vars then (f ⟨p, hp⟩).1 else θ
    refine (Set.finite_range fun f : θ.vars → setSubtermClosure Ω ↦ θ.subst (extSubst f)).subset ?_
    rintro χ ⟨σ, hσ, rfl⟩
    exact ⟨fun p ↦ ⟨σ p.1, hσ p.1 p.2⟩,
      subst_congr_vars fun p hp ↦ by simp only [extSubst, hp, ↓reduceDIte]⟩
  refine hS.union ((hΘ.biUnion fun θ _ ↦ hinst θ).subset ?_)
  rintro χ ⟨θ, hθ, σ, hσ, rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨θ, hθ, σ, hσ, rfl⟩

/-- Binary-connective $\Theta$-subformula closure of `Ω : Set (L.Term α)` under a binary schema
`C : L.Term (Fin 2)`: `setSubtermClosure Ω` together with `C.applyBin φ ψ` for all
`φ, ψ ∈ setSubtermClosure Ω`. -/
def binSepSubtermClosure (C : L.Term (Fin 2)) (Ω : Set (L.Term α)) : Set (L.Term α) :=
  setSubtermClosure Ω ∪
    {χ | ∃ φ ∈ setSubtermClosure Ω, ∃ ψ ∈ setSubtermClosure Ω, χ = C.applyBin φ ψ}

theorem binSepSubtermClosure_def (C : L.Term (Fin 2)) (Ω : Set (L.Term α)) :
    binSepSubtermClosure C Ω =
      setSubtermClosure Ω ∪
        {χ | ∃ φ ∈ setSubtermClosure Ω, ∃ ψ ∈ setSubtermClosure Ω, χ = C.applyBin φ ψ} := rfl

theorem mem_binSepSubtermClosure_iff {C : L.Term (Fin 2)} {Ω : Set (L.Term α)} {χ : L.Term α} :
    χ ∈ binSepSubtermClosure C Ω ↔
      χ ∈ setSubtermClosure Ω ∨
        ∃ φ ∈ setSubtermClosure Ω, ∃ ψ ∈ setSubtermClosure Ω, χ = C.applyBin φ ψ :=
  Iff.rfl

/-- Every formula of `setSubtermClosure Ω` lies in `binSepSubtermClosure C Ω`. -/
theorem setSubtermClosure_subset_binSepSubtermClosure (C : L.Term (Fin 2)) (Ω : Set (L.Term α)) :
    setSubtermClosure Ω ⊆ binSepSubtermClosure C Ω :=
  Set.subset_union_left

/-- Monotonicity of `binSepSubtermClosure` in `Ω`. -/
theorem binSepSubtermClosure_mono {C : L.Term (Fin 2)} {Ω₁ Ω₂ : Set (L.Term α)}
    (hΩ : Ω₁ ⊆ Ω₂) : binSepSubtermClosure C Ω₁ ⊆ binSepSubtermClosure C Ω₂ := by
  intro χ hχ
  rcases mem_binSepSubtermClosure_iff.mp hχ with hsub | ⟨φ, hφ, ψ, hψ, rfl⟩
  · exact Or.inl (setSubtermClosure_mono hΩ hsub)
  · exact Or.inr ⟨φ, setSubtermClosure_mono hΩ hφ, ψ, setSubtermClosure_mono hΩ hψ, rfl⟩

/-- Binary-schema closure of a finite set `Ω` is finite. -/
theorem finite_binSepSubtermClosure (C : L.Term (Fin 2)) {Ω : Set (L.Term α)} (hΩ : Ω.Finite) :
    (binSepSubtermClosure C Ω).Finite := by
  have hS : (setSubtermClosure Ω).Finite := finite_setSubtermClosure hΩ
  refine hS.union (((hS.prod hS).image fun q : L.Term α × L.Term α ↦ C.applyBin q.1 q.2).subset ?_)
  rintro χ ⟨φ, hφ, ψ, hψ, rfl⟩
  exact ⟨(φ, ψ), ⟨hφ, hψ⟩, rfl⟩

/-- Inclusion of `binSepSubtermClosure C Ω` into
`genSepSubtermClosure {C.applyBin (var p₁) (var p₂)} Ω` for distinct variables `p₁ ≠ p₂`. -/
theorem binSepSubtermClosure_subset_genSepSubtermClosure (C : L.Term (Fin 2)) {p₁ p₂ : α}
    (hp : p₁ ≠ p₂) (Ω : Set (L.Term α)) :
    binSepSubtermClosure C Ω ⊆ genSepSubtermClosure {C.applyBin (var p₁) (var p₂)} Ω := by
  classical
  intro χ hχ
  rcases mem_binSepSubtermClosure_iff.mp hχ with hsub | ⟨φ, hφ, ψ, hψ, rfl⟩
  · exact Or.inl hsub
  · refine Or.inr ⟨C.applyBin (var p₁) (var p₂), Set.mem_singleton _,
      fun p ↦ if p = p₁ then φ else ψ, fun p hmem ↦ ?_, ?_⟩
    · have hvars := vars_applyBin_subset C (var p₁) (var p₂) hmem
      simp only [vars_var, Set.mem_union, Set.mem_singleton_iff] at hvars
      rcases hvars with rfl | rfl
      · simp only [↓reduceIte, hφ]
      · simp only [hp.symm, ↓reduceIte, hψ]
    · simp only [subst_applyBin, subst, ↓reduceIte, hp.symm]

/-- Exact equality
`binSepSubtermClosure C Ω = genSepSubtermClosure {C.applyBin (var p₁) (var p₂)} Ω`
for distinct variables `p₁ ≠ p₂` whenever `C` uses at least one variable or `Ω` is nonempty. -/
theorem binSepSubtermClosure_eq_genSepSubtermClosure (C : L.Term (Fin 2)) {p₁ p₂ : α}
    (hp : p₁ ≠ p₂) {Ω : Set (L.Term α)} (hnonempty : C.vars.Nonempty ∨ Ω.Nonempty) :
    binSepSubtermClosure C Ω = genSepSubtermClosure {C.applyBin (var p₁) (var p₂)} Ω := by
  classical
  have hmem0 : (0 : Fin 2) ∈ C.vars → p₁ ∈ (C.applyBin (var p₁) (var p₂)).vars := fun h0 ↦ by
    rw [applyBin_def, vars_subst]
    exact Set.mem_iUnion₂.mpr ⟨0, h0,
      by simp only [Matrix.cons_val_zero, vars_var, Set.mem_singleton_iff]⟩
  have hmem1 : (1 : Fin 2) ∈ C.vars → p₂ ∈ (C.applyBin (var p₁) (var p₂)).vars := fun h1 ↦ by
    rw [applyBin_def, vars_subst]
    exact Set.mem_iUnion₂.mpr ⟨1, h1, by simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one,
      vars_var, Set.mem_singleton_iff]⟩
  refine Set.Subset.antisymm (binSepSubtermClosure_subset_genSepSubtermClosure C hp Ω) ?_
  intro χ hχ
  rcases mem_genSepSubtermClosure_iff.mp hχ with hsub | ⟨θ, hθ, σ, hσ, rfl⟩
  · exact Or.inl hsub
  · rw [Set.mem_singleton_iff] at hθ; subst hθ
    have hS_ne : (setSubtermClosure Ω).Nonempty := by
      rcases hnonempty with ⟨i, hi⟩ | ⟨φ₀, hφ₀⟩
      · fin_cases i
        · exact ⟨σ p₁, hσ p₁ (hmem0 hi)⟩
        · exact ⟨σ p₂, hσ p₂ (hmem1 hi)⟩
      · exact ⟨φ₀, subset_setSubtermClosure Ω hφ₀⟩
    obtain ⟨φ₀, hφ₀S⟩ := hS_ne
    let φ' : L.Term α := if (0 : Fin 2) ∈ C.vars then σ p₁ else φ₀
    let ψ' : L.Term α := if (1 : Fin 2) ∈ C.vars then σ p₂ else φ₀
    refine Or.inr ⟨φ', by dsimp only [φ']; split_ifs with h0; exacts [hσ p₁ (hmem0 h0), hφ₀S],
      ψ', by dsimp only [ψ']; split_ifs with h1; exacts [hσ p₂ (hmem1 h1), hφ₀S], ?_⟩
    rw [subst_applyBin, subst, subst, applyBin_def, applyBin_def]
    refine subst_congr_vars fun i hi ↦ ?_
    fin_cases i
    · change ![σ p₁, σ p₂] 0 = ![φ', ψ'] 0
      change (0 : Fin 2) ∈ C.vars at hi
      simp only [Matrix.cons_val_zero, φ', hi, ↓reduceIte]
    · change ![σ p₁, σ p₂] 1 = ![φ', ψ'] 1
      change (1 : Fin 2) ∈ C.vars at hi
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, ψ', hi, ↓reduceIte]

/-- Exact equality between unary `sepSubtermClosure Θ Ω` and `genSepSubtermClosure` on univariate
instantiations at `p₀ : α` whenever every `θ ∈ Θ` uses `()` or `Ω` is nonempty. -/
theorem sepSubtermClosure_eq_genSepSubtermClosure (Θ : Set (L.Term Unit)) (p₀ : α)
    {Ω : Set (L.Term α)} (h : (∀ θ ∈ Θ, () ∈ θ.vars) ∨ Ω.Nonempty) :
    sepSubtermClosure Θ Ω =
      genSepSubtermClosure ((fun θ : L.Term Unit ↦ θ.applyUnary (var p₀)) '' Θ) Ω := by
  classical
  ext χ
  simp only [mem_sepSubtermClosure_iff, mem_genSepSubtermClosure_iff, Set.mem_image]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨θ, hθ, ψ, hψ, rfl⟩
    refine ⟨θ.applyUnary (var p₀), ⟨θ, hθ, rfl⟩, fun _ ↦ ψ, fun _ _ ↦ hψ, ?_⟩
    simp only [subst_applyUnary, subst]
  · rintro ⟨_, ⟨θ, hθ, rfl⟩, σ, hσ, rfl⟩
    rw [subst_applyUnary, subst]
    by_cases hu : () ∈ θ.vars
    · refine ⟨θ, hθ, σ p₀, hσ p₀ ?_, rfl⟩
      rw [vars_applyUnary_of_mem hu]
      simp only [vars_var, Set.mem_singleton_iff]
    · rcases h with hall | ⟨φ₀, hφ₀⟩
      · exact False.elim (hu (hall θ hθ))
      · refine ⟨θ, hθ, φ₀, subset_setSubtermClosure Ω hφ₀, ?_⟩
        rw [applyUnary_def, applyUnary_def]
        exact subst_congr_vars fun u hu' ↦ False.elim (hu (by cases u; exact hu'))

/-- Subformula closure of `sepSubtermClosure Θ Ω` when every subterm of each `θ ∈ Θ` lies in
`insert (var ()) Θ`. -/
theorem isSubterm_mem_sepSubtermClosure_of_subterms {Θ : Set (L.Term Unit)} {Ω : Set (L.Term α)}
    (hΘ : ∀ θ ∈ Θ, ∀ s, s.IsSubterm θ → s ∈ Θ ∨ s = var ())
    {ψ χ : L.Term α} (hsub : ψ.IsSubterm χ) (hχ : χ ∈ sepSubtermClosure Θ Ω) :
    ψ ∈ sepSubtermClosure Θ Ω := by
  rcases mem_sepSubtermClosure_iff.mp hχ with hS | ⟨θ, hθ, φ, hφ, rfl⟩
  · exact Or.inl (isSubterm_mem_setSubtermClosure hsub hS)
  · rw [applyUnary_def] at hsub
    rcases isSubterm_subst_or hsub with ⟨s, hs, rfl⟩ | ⟨_, _, hψφ⟩
    · rcases hΘ θ hθ s hs with hsΘ | rfl
      · exact Or.inr ⟨s, hsΘ, φ, hφ, rfl⟩
      · exact Or.inl hφ
    · exact Or.inl (isSubterm_mem_setSubtermClosure hψφ hφ)

/-- Subformula closure of `genSepSubtermClosure Θ Ω` when every subterm of each `θ ∈ Θ` is either
in `Θ` or a variable. -/
theorem isSubterm_mem_genSepSubtermClosure_of_subterms {Θ Ω : Set (L.Term α)}
    (hΘ : ∀ θ ∈ Θ, ∀ s, s.IsSubterm θ → s ∈ Θ ∨ ∃ p, s = var p)
    {ψ χ : L.Term α} (hsub : ψ.IsSubterm χ) (hχ : χ ∈ genSepSubtermClosure Θ Ω) :
    ψ ∈ genSepSubtermClosure Θ Ω := by
  rcases mem_genSepSubtermClosure_iff.mp hχ with hS | ⟨θ, hθ, σ, hσ, rfl⟩
  · exact Or.inl (isSubterm_mem_setSubtermClosure hsub hS)
  · rcases isSubterm_subst_or hsub with ⟨s, hs, rfl⟩ | ⟨p, hp, hψσ⟩
    · rcases hΘ θ hθ s hs with hsΘ | ⟨p, rfl⟩
      · exact Or.inr ⟨s, hsΘ, σ, fun p hp ↦ hσ p (vars_subset_of_isSubterm hs hp), rfl⟩
      · have hp : p ∈ θ.vars :=
          vars_subset_of_isSubterm hs (by simp only [vars_var, Set.mem_singleton_iff])
        exact Or.inl (hσ p hp)
    · exact Or.inl (isSubterm_mem_setSubtermClosure hψσ (hσ p hp))

end

end GenSepSubtermClosure

end FirstOrder.Language.Term

/-! ### Bounded Multi-Formula Cut, Rule Modifications, Mutual Derivability, and Smallest Logic -/

namespace MatrixLogic

section CutAndSmallestLogic

variable {L : Language.{u, v}} {P : Type w}

@[expose] public section

/-- Overlap `(O)` for `SetSetProvableIn R S`. -/
theorem SetSetProvableIn.overlap {R : SetSetCalculus L P} {S Γ Δ : Set (L.Term P)}
    (h : (Γ ∩ Δ).Nonempty) : SetSetProvableIn R S Γ Δ :=
  ⟨SetSetDerivIn.overlap h⟩

/-- Monotonicity (dilution) of `SetSetProvableIn` in bound `S`, antecedent `Γ`, and succedent
`Δ`. -/
theorem SetSetProvableIn.weaken {R : SetSetCalculus L P} {S S' Γ Γ' Δ Δ' : Set (L.Term P)}
    (hd : SetSetProvableIn R S Γ Δ) (hS : S ⊆ S') (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') :
    SetSetProvableIn R S' Γ' Δ' := by
  rw [setSetProvableIn_iff] at hd ⊢
  obtain ⟨d⟩ := hd
  exact ⟨d.weaken hS hΓ hΔ⟩

/-- Substitution functoriality on `SetSetProvableIn`. -/
theorem SetSetProvableIn.subst {R : SetSetCalculus L P} (τ : P → L.Term P)
    {S Γ Δ : Set (L.Term P)} (hd : SetSetProvableIn R S Γ Δ) :
    SetSetProvableIn R ((fun φ ↦ φ.subst τ) '' S)
      ((fun φ ↦ φ.subst τ) '' Γ) ((fun φ ↦ φ.subst τ) '' Δ) := by
  rw [setSetProvableIn_iff] at hd ⊢
  obtain ⟨d⟩ := hd
  exact ⟨d.subst τ⟩

/-- Multi-formula Cut (tree grafting) on `SetSetProvableIn`: if `Γ ▷_R^S Ψ` and
`insert ψ Γ ▷_R^S Δ` for every `ψ ∈ Ψ`, then `Γ ▷_R^S Δ` without requiring `Ψ ⊆ S` or finitariness.
-/
theorem SetSetProvableIn.cut_set {R : SetSetCalculus L P} {S Γ Ψ Δ : Set (L.Term P)}
    (hΨ : SetSetProvableIn R S Γ Ψ)
    (hstep : ∀ ψ ∈ Ψ, SetSetProvableIn R S (insert ψ Γ) Δ) :
    SetSetProvableIn R S Γ Δ := by
  rw [setSetProvableIn_iff] at hΨ
  obtain ⟨d⟩ := hΨ
  induction d with
  | @overlap Γ' _ h =>
    rcases h with ⟨ψ, hψΓ', hψΨ⟩
    exact (hstep ψ hψΨ).weaken Set.Subset.rfl (Set.insert_subset hψΓ' Set.Subset.rfl)
      Set.Subset.rfl
  | @step Γ' _ r σ hr hpre hS _ ih =>
    rw [setSetProvableIn_iff]
    refine ⟨SetSetDerivIn.step r σ hr hpre hS fun δ hδ ↦ Classical.choice ?_⟩
    rw [← setSetProvableIn_iff]
    exact ih δ hδ fun ψ hψ ↦ (hstep ψ hψ).weaken Set.Subset.rfl
      (Set.insert_subset_insert (Set.subset_insert _ _)) Set.Subset.rfl

/-- Multi-formula Cut with side succedent `Δ`: if `Γ ▷_R^S Ψ ∪ Δ` and `insert ψ Γ ▷_R^S Δ` for
every `ψ ∈ Ψ`, then `Γ ▷_R^S Δ`. -/
theorem SetSetProvableIn.cut_union {R : SetSetCalculus L P} {S Γ Ψ Δ : Set (L.Term P)}
    (hΨ : SetSetProvableIn R S Γ (Ψ ∪ Δ))
    (hstep : ∀ ψ ∈ Ψ, SetSetProvableIn R S (insert ψ Γ) Δ) :
    SetSetProvableIn R S Γ Δ :=
  SetSetProvableIn.cut_set hΨ fun χ hχ ↦ by
    rcases hχ with hχΨ | hχΔ
    · exact hstep χ hχΨ
    · exact SetSetProvableIn.overlap ⟨χ, Set.mem_insert _ _, hχΔ⟩

/-- Finite-succedent Cut on `SetSetProvableIn`: if `Γ ▷_R^S ↑Ψ` for a finite set `Ψ` and
`insert ψ Γ ▷_R^S Δ` for every `ψ ∈ Ψ`, then `Γ ▷_R^S Δ`. -/
theorem SetSetProvableIn.cut_finset {R : SetSetCalculus L P} {S Γ Δ : Set (L.Term P)}
    {Ψ : Finset (L.Term P)}
    (hΨ : SetSetProvableIn R S Γ ↑Ψ)
    (hstep : ∀ ψ ∈ Ψ, SetSetProvableIn R S (insert ψ Γ) Δ) :
    SetSetProvableIn R S Γ Δ :=
  SetSetProvableIn.cut_set hΨ fun ψ hψ ↦ hstep ψ (Finset.mem_coe.mp hψ)

/-- A $\textsc{Set-Set}$ calculus `R` is complete for a logical matrix `M` when every semantic
consecution `M.setSetRel P Γ Δ` is provable in `R`. -/
def SetSetCalculus.CompleteForMatrix {A : Type*} [L.Structure A] [Nonempty A]
    (R : SetSetCalculus L P) (M : LogicalMatrix L A) : Prop :=
  ∀ ⦃Γ Δ : Set (L.Term P)⦄, M.setSetRel P Γ Δ → SetSetProvable R Γ Δ

theorem SetSetCalculus.completeForMatrix_iff {A : Type*} [L.Structure A] [Nonempty A]
    (R : SetSetCalculus L P) (M : LogicalMatrix L A) :
    R.CompleteForMatrix M ↔ ∀ ⦃Γ Δ : Set (L.Term P)⦄, M.setSetRel P Γ Δ → SetSetProvable R Γ Δ :=
  Iff.rfl

/-- A $\textsc{Set-Set}$ calculus `R` is adequate for (axiomatizes) a logical matrix `M` when
`SetSetProvable R` coincides with `M.setSetRel P`. -/
def SetSetCalculus.AdequateForMatrix {A : Type*} [L.Structure A] [Nonempty A]
    (R : SetSetCalculus L P) (M : LogicalMatrix L A) : Prop :=
  SetSetProvable R = M.setSetRel P

theorem SetSetCalculus.adequateForMatrix_def {A : Type*} [L.Structure A] [Nonempty A]
    (R : SetSetCalculus L P) (M : LogicalMatrix L A) :
    R.AdequateForMatrix M ↔ SetSetProvable R = M.setSetRel P :=
  Iff.rfl

/-- Rule-level soundness `R.SoundForMatrix M` is equivalent to inclusion
`SetSetProvable R ≤ M.setSetRel P`. -/
theorem SetSetCalculus.soundForMatrix_iff_setSetProvable_le {A : Type*} [L.Structure A]
    [Nonempty A] (R : SetSetCalculus L P) (M : LogicalMatrix L A) :
    R.SoundForMatrix M ↔ ∀ ⦃Γ Δ : Set (L.Term P)⦄, SetSetProvable R Γ Δ → M.setSetRel P Γ Δ :=
  ⟨fun hsound _ _ hd ↦ SetSetCalculus.sound hsound hd,
   fun hle _ hr ↦ hle (SetSetProvable.rule_base hr)⟩

/-- Adequacy for `M` is equivalent to simultaneous soundness and completeness for `M`. -/
theorem SetSetCalculus.adequateForMatrix_iff_sound_and_complete {A : Type*} [L.Structure A]
    [Nonempty A] (R : SetSetCalculus L P) (M : LogicalMatrix L A) :
    R.AdequateForMatrix M ↔ R.SoundForMatrix M ∧ R.CompleteForMatrix M := by
  rw [SetSetCalculus.adequateForMatrix_def, SetSetCalculus.soundForMatrix_iff_setSetProvable_le,
    SetSetCalculus.completeForMatrix_iff]
  refine ⟨fun heq ↦ ?_, fun ⟨hsound, hcomp⟩ ↦ ?_⟩
  · rw [heq]; exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩
  · ext Γ Δ; exact ⟨fun h ↦ hsound h, fun h ↦ hcomp h⟩

/-- Generalized multi-variable $\Theta$-analyticity of a $\textsc{Set-Set}$ calculus `R` relative to
an arbitrary formula set `Θ : Set (L.Term P)`: every provable consecution `Γ ▷_R Δ` admits a
derivation bounded inside `Term.genSepSubtermClosure Θ (Γ ∪ Δ)`. -/
def SetSetCalculus.IsGenThetaAnalytic (R : SetSetCalculus L P) (Θ : Set (L.Term P)) : Prop :=
  ∀ Γ Δ : Set (L.Term P),
    SetSetProvable R Γ Δ → SetSetProvableIn R (Term.genSepSubtermClosure Θ (Γ ∪ Δ)) Γ Δ

theorem SetSetCalculus.isGenThetaAnalytic_iff (R : SetSetCalculus L P) (Θ : Set (L.Term P)) :
    R.IsGenThetaAnalytic Θ ↔
      ∀ Γ Δ : Set (L.Term P),
        SetSetProvable R Γ Δ → SetSetProvableIn R (Term.genSepSubtermClosure Θ (Γ ∪ Δ)) Γ Δ :=
  Iff.rfl

/-- Generalized $\varnothing$-analyticity coincides with standard analyticity `R.IsAnalytic`. -/
theorem SetSetCalculus.isGenThetaAnalytic_empty_iff_isAnalytic (R : SetSetCalculus L P) :
    R.IsGenThetaAnalytic ∅ ↔ R.IsAnalytic := by
  rw [SetSetCalculus.isGenThetaAnalytic_iff, SetSetCalculus.isAnalytic_iff,
    SetSetCalculus.isThetaAnalytic_iff]
  have hclosure : ∀ Ω : Set (L.Term P),
      Term.genSepSubtermClosure (∅ : Set (L.Term P)) Ω = Term.sepSubtermClosure ∅ Ω := by
    intro Ω; ext χ
    simp only [Term.genSepSubtermClosure_empty_left, Term.mem_sepSubtermClosure_iff,
      Set.mem_empty_iff_false, false_and, exists_false, or_false]
  simp only [hclosure]

/-- Removing a single rule schema `r₀` from a $\textsc{Set-Set}$ calculus `R`. -/
def SetSetCalculus.erase (R : SetSetCalculus L P) (r₀ : SetSetRule L P) :
    SetSetCalculus L P where
  schemas := R.schemas \ {r₀}

theorem SetSetCalculus.erase_def (R : SetSetCalculus L P) (r₀ : SetSetRule L P) :
    R.erase r₀ = ⟨R.schemas \ {r₀}⟩ := rfl

@[simp, grind =]
theorem SetSetCalculus.schemas_erase (R : SetSetCalculus L P) (r₀ : SetSetRule L P) :
    (R.erase r₀).schemas = R.schemas \ {r₀} := rfl

/-- Erasing a rule preserves finitariness of rules. -/
theorem SetSetCalculus.erase_isFinitary {R : SetSetCalculus L P} (hfin : R.IsFinitary)
    (r₀ : SetSetRule L P) : (R.erase r₀).IsFinitary :=
  fun r hr ↦ hfin r hr.1

/-- Erasing a rule preserves finiteness of the schema set. -/
theorem SetSetCalculus.finite_schemas_erase {R : SetSetCalculus L P} (hfin : R.schemas.Finite)
    (r₀ : SetSetRule L P) : (R.erase r₀).schemas.Finite :=
  hfin.sdiff

/-- Replacing a rule schema `r₀` by `r'` in a $\textsc{Set-Set}$ calculus `R`. -/
def SetSetCalculus.replace (R : SetSetCalculus L P) (r₀ r' : SetSetRule L P) :
    SetSetCalculus L P where
  schemas := insert r' (R.schemas \ {r₀})

theorem SetSetCalculus.replace_def (R : SetSetCalculus L P) (r₀ r' : SetSetRule L P) :
    R.replace r₀ r' = ⟨insert r' (R.schemas \ {r₀})⟩ := rfl

@[simp, grind =]
theorem SetSetCalculus.schemas_replace (R : SetSetCalculus L P) (r₀ r' : SetSetRule L P) :
    (R.replace r₀ r').schemas = insert r' (R.schemas \ {r₀}) := rfl

/-- Replacing a rule by a finitary rule preserves finitariness. -/
theorem SetSetCalculus.replace_isFinitary {R : SetSetCalculus L P} (hfin : R.IsFinitary)
    (r₀ : SetSetRule L P) {r' : SetSetRule L P} (hr' : r'.IsFinitary) :
    (R.replace r₀ r').IsFinitary := by
  rintro r (rfl | hr); exacts [hr', hfin r hr.1]

/-- Replacing a rule preserves finiteness of the schema set. -/
theorem SetSetCalculus.finite_schemas_replace {R : SetSetCalculus L P} (hfin : R.schemas.Finite)
    (r₀ r' : SetSetRule L P) : (R.replace r₀ r').schemas.Finite :=
  hfin.sdiff.insert r'

/-- Replacing a pair of rule schemas `r₁, r₂` by `r'` in a $\textsc{Set-Set}$ calculus `R`. -/
def SetSetCalculus.replacePair (R : SetSetCalculus L P) (r₁ r₂ r' : SetSetRule L P) :
    SetSetCalculus L P where
  schemas := insert r' (R.schemas \ {r₁, r₂})

theorem SetSetCalculus.replacePair_def (R : SetSetCalculus L P) (r₁ r₂ r' : SetSetRule L P) :
    R.replacePair r₁ r₂ r' = ⟨insert r' (R.schemas \ {r₁, r₂})⟩ := rfl

@[simp, grind =]
theorem SetSetCalculus.schemas_replacePair (R : SetSetCalculus L P) (r₁ r₂ r' : SetSetRule L P) :
    (R.replacePair r₁ r₂ r').schemas = insert r' (R.schemas \ {r₁, r₂}) := rfl

/-- Replacing a pair of rules by a finitary rule preserves finitariness. -/
theorem SetSetCalculus.replacePair_isFinitary {R : SetSetCalculus L P} (hfin : R.IsFinitary)
    (r₁ r₂ : SetSetRule L P) {r' : SetSetRule L P} (hr' : r'.IsFinitary) :
    (R.replacePair r₁ r₂ r').IsFinitary := by
  rintro r (rfl | hr); exacts [hr', hfin r hr.1]

/-- Replacing a pair of rules preserves finiteness of the schema set. -/
theorem SetSetCalculus.finite_schemas_replacePair {R : SetSetCalculus L P}
    (hfin : R.schemas.Finite) (r₁ r₂ r' : SetSetRule L P) :
    (R.replacePair r₁ r₂ r').schemas.Finite :=
  hfin.sdiff.insert r'

/-- If every rule schema of `R₁` is derivable in `R₂`, then every consecution provable in `R₁` is
provable in `R₂`. -/
theorem setSetProvable_mono_of_derivable {R₁ R₂ : SetSetCalculus L P}
    (hder : ∀ r ∈ R₁.schemas, SetSetProvable R₂ r.premises r.conclusions)
    {Γ Δ : Set (L.Term P)} (hd : SetSetProvable R₁ Γ Δ) :
    SetSetProvable R₂ Γ Δ := by
  rw [setSetProvable_iff] at hd
  obtain ⟨d⟩ := hd
  induction d with
  | overlap h => exact SetSetProvable.overlap h
  | @step Γ' Δ' r σ hr hpre _ _ ih =>
    have hr₂ : SetSetProvable R₂ Γ' ((fun φ ↦ φ.subst σ) '' r.conclusions) :=
      SetSetProvable.dilution (SetSetProvable.subst σ (hder r hr))
        (by rintro _ ⟨γ, hγ, rfl⟩; exact hpre γ hγ) Set.Subset.rfl
    rw [setSetProvable_iff, ← setSetProvableIn_iff] at hr₂ ⊢
    refine SetSetProvableIn.cut_set hr₂ ?_
    rintro _ ⟨δ, hδ, rfl⟩
    have hchild := ih δ hδ
    rwa [setSetProvable_iff, ← setSetProvableIn_iff] at hchild

/-- If two $\textsc{Set-Set}$ calculi mutually derive each other's schemas, they induce the exact
same consequence relation. -/
theorem setSetProvable_eq_of_mutual_derivable {R₁ R₂ : SetSetCalculus L P}
    (h12 : ∀ r ∈ R₁.schemas, SetSetProvable R₂ r.premises r.conclusions)
    (h21 : ∀ r ∈ R₂.schemas, SetSetProvable R₁ r.premises r.conclusions) :
    SetSetProvable R₁ = SetSetProvable R₂ := by
  ext Γ Δ
  exact ⟨setSetProvable_mono_of_derivable h12, setSetProvable_mono_of_derivable h21⟩

/-- Every $\textsc{Set-Set}$ logic `Q` validating all rule schemas of `R` contains
`SetSetProvable R` (Shoesmith–Smiley smallest-logic property). -/
theorem SetSetProvable.le_of_isSetSetLogic {R : SetSetCalculus L P} {Q : SetSetRelation L P}
    [IsSetSetLogic Q] (hR : ∀ r ∈ R.schemas, Q r.premises r.conclusions)
    {Γ Δ : Set (L.Term P)} (hd : SetSetProvable R Γ Δ) :
    Q Γ Δ := by
  rw [setSetProvable_iff] at hd
  obtain ⟨d⟩ := hd
  induction d with
  | overlap h => exact IsSetSetLogic.overlap h
  | @step Γ' Δ' r σ hr hpre _ _ ih =>
    have hinst : Q Γ' ((fun φ ↦ φ.subst σ) '' r.conclusions) :=
      IsSetSetLogic.dilution (IsSetSetLogic.subst_invariance σ (hR r hr))
        (by rintro _ ⟨γ, hγ, rfl⟩; exact hpre γ hγ) Set.Subset.rfl
    refine IsSetSetLogic.cut_set hinst ?_
    rintro _ ⟨δ, hδ, rfl⟩
    exact ih δ hδ

/-- Full smallest-logic characterization for finitary $\textsc{Set-Set}$ calculi: `SetSetProvable R`
is a $\textsc{Set-Set}$ logic containing every schema of `R`, and is contained in every
$\textsc{Set-Set}$ logic containing `R`'s schemas. -/
theorem SetSetCalculus.smallest_isSetSetLogic {R : SetSetCalculus L P} (hfin : R.IsFinitary) :
    IsSetSetLogic (SetSetProvable R) ∧
      (∀ r ∈ R.schemas, SetSetProvable R r.premises r.conclusions) ∧
      ∀ (Q : SetSetRelation L P) [IsSetSetLogic Q],
        (∀ r ∈ R.schemas, Q r.premises r.conclusions) →
        ∀ Γ Δ, SetSetProvable R Γ Δ → Q Γ Δ :=
  ⟨R.isSetSetLogic hfin, fun _ hr ↦ SetSetProvable.rule_base hr,
    fun _ _ hR _ _ hd ↦ SetSetProvable.le_of_isSetSetLogic hR hd⟩

end

end CutAndSmallestLogic

/-! ### Matrix Filter Complementation and Upside-Down Rule Duality -/

section FilterComplementationAndFlip

variable {L : Language.{u, v}}

section MatrixCompl

variable {A : Type w} [L.Structure A] [Nonempty A] {P : Type*}

@[expose] public section

/-- Filter-complemented logical matrix reversing designated and undesignated truth values on the
same underlying `L`-algebra `A`. -/
def LogicalMatrix.compl (M : LogicalMatrix L A) : LogicalMatrix L A where
  designated := M.designatedᶜ

theorem LogicalMatrix.compl_def (M : LogicalMatrix L A) :
    M.compl = ⟨M.designatedᶜ⟩ := rfl

@[simp, grind =]
theorem LogicalMatrix.compl_designated (M : LogicalMatrix L A) :
    M.compl.designated = M.designatedᶜ := rfl

@[simp]
theorem LogicalMatrix.compl_compl (M : LogicalMatrix L A) :
    M.compl.compl = M := by
  ext x
  simp only [LogicalMatrix.compl_designated, Set.mem_compl_iff, not_not]

/-- Countermodels of `M.compl` on `(Γ, Δ)` are precisely countermodels of `M` on `(Δ, Γ)`. -/
theorem LogicalMatrix.countermodels_compl_iff (M : LogicalMatrix L A) (v : P → A)
    (Γ Δ : Set (L.Term P)) :
    M.compl.Countermodels v Γ Δ ↔ M.Countermodels v Δ Γ := by
  simp only [LogicalMatrix.countermodels_iff, LogicalMatrix.compl_designated, Set.mem_compl_iff,
    not_not, and_comm]

/-- Semantic consequence in `M.compl` swaps antecedent and succedent relative to `M`. -/
theorem LogicalMatrix.compl_setSetRel_iff (M : LogicalMatrix L A) {Γ Δ : Set (L.Term P)} :
    M.compl.setSetRel P Γ Δ ↔ M.setSetRel P Δ Γ := by
  rw [LogicalMatrix.setSetRel_iff, LogicalMatrix.setSetRel_iff]
  simp only [LogicalMatrix.compl_designated, Set.mem_compl_iff]
  constructor
  · intro h v hvΔ
    by_contra hnot; push Not at hnot
    obtain ⟨δ, hδΔ, hδnD⟩ := h v hnot
    exact hδnD (hvΔ δ hδΔ)
  · intro h v hvΓ
    by_contra hnot; push Not at hnot
    obtain ⟨γ, hγΓ, hγD⟩ := h v hnot
    exact hvΓ γ hγΓ hγD

end

end MatrixCompl

section RuleFlip

variable {P : Type w}

@[expose] public section

/-- Upside-down dual of a $\textsc{Set-Set}$ rule schema, swapping premises and conclusions. -/
def SetSetRule.flip (r : SetSetRule L P) : SetSetRule L P where
  premises := r.conclusions
  conclusions := r.premises

theorem SetSetRule.flip_def (r : SetSetRule L P) :
    r.flip = ⟨r.conclusions, r.premises⟩ := rfl

@[simp, grind =]
theorem SetSetRule.flip_premises (r : SetSetRule L P) :
    r.flip.premises = r.conclusions := rfl

@[simp, grind =]
theorem SetSetRule.flip_conclusions (r : SetSetRule L P) :
    r.flip.conclusions = r.premises := rfl

@[simp]
theorem SetSetRule.flip_flip (r : SetSetRule L P) :
    r.flip.flip = r := rfl

/-- Function involutivity of `SetSetRule.flip`. -/
theorem SetSetRule.flip_involutive :
    Function.Involutive (SetSetRule.flip (L := L) (P := P)) :=
  SetSetRule.flip_flip

/-- Substitution commutes with `SetSetRule.flip`. -/
@[simp]
theorem SetSetRule.subst_flip (σ : P → L.Term P) (r : SetSetRule L P) :
    r.flip.subst σ = (r.subst σ).flip := by
  ext <;> simp only [SetSetRule.subst_premises, SetSetRule.subst_conclusions,
    SetSetRule.flip_premises, SetSetRule.flip_conclusions]

/-- Rule inversion preserves finitariness. -/
theorem SetSetRule.flip_isFinitary_iff (r : SetSetRule L P) :
    r.flip.IsFinitary ↔ r.IsFinitary := by
  simp only [SetSetRule.isFinitary_iff, SetSetRule.flip_premises, SetSetRule.flip_conclusions,
    and_comm]

/-- Dual $\textsc{Set-Set}$ calculus obtained by turning every rule schema of `R` upside down. -/
def SetSetCalculus.flip (R : SetSetCalculus L P) : SetSetCalculus L P where
  schemas := SetSetRule.flip '' R.schemas

theorem SetSetCalculus.flip_def (R : SetSetCalculus L P) :
    R.flip = ⟨SetSetRule.flip '' R.schemas⟩ := rfl

@[simp, grind =]
theorem SetSetCalculus.flip_schemas (R : SetSetCalculus L P) :
    R.flip.schemas = SetSetRule.flip '' R.schemas := rfl

/-- Membership characterization for `R.flip.schemas` via `r.flip`. -/
theorem SetSetCalculus.mem_flip_schemas_iff {R : SetSetCalculus L P} {r : SetSetRule L P} :
    r ∈ R.flip.schemas ↔ r.flip ∈ R.schemas := by
  simp only [SetSetCalculus.flip_schemas, Set.mem_image]
  exact ⟨fun ⟨r', hr', heq⟩ ↦ heq ▸ hr', fun hr ↦ ⟨r.flip, hr, r.flip_flip⟩⟩

@[simp]
theorem SetSetCalculus.flip_flip (R : SetSetCalculus L P) :
    R.flip.flip = R := by
  ext r
  rw [SetSetCalculus.mem_flip_schemas_iff, SetSetCalculus.mem_flip_schemas_iff, r.flip_flip]

/-- Calculus inversion preserves finitariness of rules. -/
theorem SetSetCalculus.flip_isFinitary_iff (R : SetSetCalculus L P) :
    R.flip.IsFinitary ↔ R.IsFinitary := by
  simp only [SetSetCalculus.isFinitary_iff, SetSetCalculus.flip_schemas, Set.forall_mem_image,
    SetSetRule.flip_premises, SetSetRule.flip_conclusions, and_comm]

/-- Calculus inversion preserves finiteness of the schema collection. -/
theorem SetSetCalculus.finite_flip_schemas_iff (R : SetSetCalculus L P) :
    R.flip.schemas.Finite ↔ R.schemas.Finite :=
  Set.finite_image_iff SetSetRule.flip_involutive.injective.injOn

/-- Soundness of `R.flip` for `M.compl` is equivalent to soundness of `R` for `M`. -/
theorem SetSetCalculus.flip_soundForMatrix_compl {A : Type*} [L.Structure A] [Nonempty A]
    (R : SetSetCalculus L P) (M : LogicalMatrix L A) :
    R.flip.SoundForMatrix M.compl ↔ R.SoundForMatrix M := by
  simp only [SetSetCalculus.soundForMatrix_iff, SetSetCalculus.flip_schemas, Set.forall_mem_image,
    SetSetRule.flip_premises, SetSetRule.flip_conclusions, LogicalMatrix.compl_setSetRel_iff]

end

private theorem setSetProvableIn_of_flip {R : SetSetCalculus L P} (hfin : R.IsFinitary)
    {S Γ Δ : Set (L.Term P)} (hΓ : Γ ⊆ S) (hΔ : Δ ⊆ S)
    (hd : SetSetProvableIn R.flip S Γ Δ) :
    SetSetProvableIn R S Δ Γ := by
  classical
  by_contra hnot
  let Pairs := {p : Set (L.Term P) × Set (L.Term P) //
    Δ ⊆ p.1 ∧ p.1 ⊆ S ∧ Γ ⊆ p.2 ∧ p.2 ⊆ S ∧ ¬ SetSetProvableIn R S p.1 p.2}
  let rel : Pairs → Pairs → Prop := fun p q ↦ p.1.1 ⊆ q.1.1 ∧ p.1.2 ⊆ q.1.2
  have hrel_trans : ∀ {a b c : Pairs}, rel a b → rel b c → rel a c :=
    fun hab hbc ↦ ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
  have hchain : ∀ c : Set Pairs, IsChain rel c → ∃ ub : Pairs, ∀ p ∈ c, rel p ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · let T : Set (L.Term P) := ⋃ p ∈ c, p.1.1
      let F : Set (L.Term P) := ⋃ p ∈ c, p.1.2
      obtain ⟨p₀, hp₀⟩ := hne
      have hΔT : Δ ⊆ T := p₀.2.1.trans (Set.subset_biUnion_of_mem (u := fun p ↦ p.1.1) hp₀)
      have hTS : T ⊆ S := Set.iUnion₂_subset fun p _ ↦ p.2.2.1
      have hΓF : Γ ⊆ F :=
        p₀.2.2.2.1.trans (Set.subset_biUnion_of_mem (u := fun p ↦ p.1.2) hp₀)
      have hFS : F ⊆ S := Set.iUnion₂_subset fun p _ ↦ p.2.2.2.2.1
      have hTF : ¬ SetSetProvableIn R S T F := by
        intro hprov
        rw [setSetProvableIn_iff] at hprov
        obtain ⟨d⟩ := hprov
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
            have ha_mem := hs.1
            simp only [Set.mem_iUnion, exists_prop] at ha_mem
            rcases ha_mem with ⟨q₂, hq₂c, haq₂⟩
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
      exact ⟨⟨(T, F), hΔT, hTS, hΓF, hFS, hTF⟩, fun p hp ↦
        ⟨Set.subset_biUnion_of_mem (u := fun q ↦ q.1.1) hp,
         Set.subset_biUnion_of_mem (u := fun q ↦ q.1.2) hp⟩⟩
    · exact ⟨⟨(Δ, Γ), Set.Subset.rfl, hΔ, Set.Subset.rfl, hΓ, hnot⟩,
        fun p hp ↦ False.elim (hne ⟨p, hp⟩)⟩
  obtain ⟨⟨⟨T, F⟩, hΔT, hTS, hΓF, hFS, hnotTF⟩, hmax⟩ :=
    exists_maximal_of_chains_bounded (r := rel) hchain hrel_trans
  have hcomplete : ∀ φ ∈ S, φ ∈ T ∨ φ ∈ F := fun φ hφS ↦ by
    by_cases hT : SetSetProvableIn R S (insert φ T) F
    · by_cases hF : SetSetProvableIn R S T (insert φ F)
      · exact False.elim (hnotTF (SetSetProvableIn.cut hT hF))
      · exact Or.inr ((hmax ⟨(T, insert φ F), hΔT, hTS, hΓF.trans (Set.subset_insert φ F),
          Set.insert_subset hφS hFS, hF⟩ ⟨Set.Subset.rfl, Set.subset_insert φ F⟩).2
          (Set.mem_insert φ F))
    · exact Or.inl ((hmax ⟨(insert φ T, F), hΔT.trans (Set.subset_insert φ T),
        Set.insert_subset hφS hTS, hΓF, hFS, hT⟩ ⟨Set.subset_insert φ T, Set.Subset.rfl⟩).1
        (Set.mem_insert φ T))
  have hrefute : ∀ {Γ' Δ' : Set (L.Term P)},
      SetSetDerivIn R.flip S Γ' Δ' → Γ' ⊆ F → Δ' ⊆ T → False := by
    intro Γ' Δ' d
    induction d with
    | overlap h =>
      intro hΓ'F hΔ'T
      rcases h with ⟨φ, hφΓ', hφΔ'⟩
      exact hnotTF (SetSetProvableIn.overlap ⟨φ, hΔ'T hφΔ', hΓ'F hφΓ'⟩)
    | @step Γ' Δ' r' σ hr' hpre hS _ ih =>
      intro hΓ'F hΔ'T
      rcases hr' with ⟨r, hr, rfl⟩
      have hprem_T : ∀ γ ∈ r.premises, γ.subst σ ∈ T := fun γ hγ ↦
        (hcomplete (γ.subst σ) (hS γ hγ)).resolve_right fun hF ↦
          ih γ hγ (Set.insert_subset hF hΓ'F) hΔ'T
      apply hnotTF
      rw [setSetProvableIn_iff]
      refine ⟨SetSetDerivIn.step r σ hr hprem_T
        (fun δ hδ ↦ hFS (hΓ'F (hpre δ hδ))) fun δ hδ ↦ ?_⟩
      exact SetSetDerivIn.overlap ⟨δ.subst σ, Set.mem_insert _ _, hΓ'F (hpre δ hδ)⟩
  rw [setSetProvableIn_iff] at hd
  obtain ⟨d⟩ := hd
  exact hrefute d hΓF hΔT

@[expose] public section

/-- Bounded duality for `R.flip`: when `R` is finitary and `Γ, Δ ⊆ S`, `Γ ▷_{R.flip}^S Δ` holds
iff `Δ ▷_R^S Γ`. -/
theorem SetSetProvableIn.flip_iff {R : SetSetCalculus L P} (hfin : R.IsFinitary)
    {S Γ Δ : Set (L.Term P)} (hΓ : Γ ⊆ S) (hΔ : Δ ⊆ S) :
    SetSetProvableIn R.flip S Γ Δ ↔ SetSetProvableIn R S Δ Γ := by
  refine ⟨setSetProvableIn_of_flip hfin hΓ hΔ, fun h ↦ ?_⟩
  have hflip := setSetProvableIn_of_flip (R := R.flip) (R.flip_isFinitary_iff.mpr hfin) hΔ hΓ
  rw [R.flip_flip] at hflip
  exact hflip h

/-- Unbounded duality for `R.flip`: when `R` is finitary, `Γ ▷_{R.flip} Δ` holds iff `Δ ▷_R Γ`. -/
theorem SetSetProvable.flip_iff {R : SetSetCalculus L P} (hfin : R.IsFinitary)
    {Γ Δ : Set (L.Term P)} :
    SetSetProvable R.flip Γ Δ ↔ SetSetProvable R Δ Γ := by
  rw [setSetProvable_iff, ← setSetProvableIn_iff,
    SetSetProvableIn.flip_iff hfin (Set.subset_univ _) (Set.subset_univ _),
    setSetProvableIn_iff, ← setSetProvable_iff]

/-- Completeness of `R.flip` for `M.compl` is equivalent to completeness of `R` for `M` when `R`
is finitary. -/
theorem SetSetCalculus.flip_completeForMatrix_compl {A : Type*} [L.Structure A] [Nonempty A]
    {R : SetSetCalculus L P} (hfin : R.IsFinitary) (M : LogicalMatrix L A) :
    R.flip.CompleteForMatrix M.compl ↔ R.CompleteForMatrix M := by
  simp only [SetSetCalculus.completeForMatrix_iff, LogicalMatrix.compl_setSetRel_iff,
    SetSetProvable.flip_iff hfin]
  exact ⟨fun h Γ Δ hM ↦ h hM, fun h Γ Δ hM ↦ h hM⟩

/-- Adequacy of `R.flip` for `M.compl` is equivalent to adequacy of `R` for `M` when `R` is
finitary. -/
theorem SetSetCalculus.flip_adequateForMatrix_compl {A : Type*} [L.Structure A] [Nonempty A]
    {R : SetSetCalculus L P} (hfin : R.IsFinitary) (M : LogicalMatrix L A) :
    R.flip.AdequateForMatrix M.compl ↔ R.AdequateForMatrix M := by
  rw [SetSetCalculus.adequateForMatrix_iff_sound_and_complete,
    SetSetCalculus.adequateForMatrix_iff_sound_and_complete,
    SetSetCalculus.flip_soundForMatrix_compl, SetSetCalculus.flip_completeForMatrix_compl hfin]

end

private theorem flip_closure_analytic_iff {R : SetSetCalculus L P} (hfin : R.IsFinitary)
    {cl : Set (L.Term P) → Set (L.Term P)} (hcl : ∀ Ω, Ω ⊆ cl Ω) :
    (∀ Γ Δ, SetSetProvable R.flip Γ Δ → SetSetProvableIn R.flip (cl (Γ ∪ Δ)) Γ Δ) ↔
      (∀ Γ Δ, SetSetProvable R Γ Δ → SetSetProvableIn R (cl (Γ ∪ Δ)) Γ Δ) := by
  have haux : ∀ {R' : SetSetCalculus L P}, R'.IsFinitary →
      (∀ Γ Δ, SetSetProvable R' Γ Δ → SetSetProvableIn R' (cl (Γ ∪ Δ)) Γ Δ) →
      ∀ Γ Δ, SetSetProvable R'.flip Γ Δ → SetSetProvableIn R'.flip (cl (Γ ∪ Δ)) Γ Δ := by
    intro R' hfin' hana Γ Δ hprov
    have hbd := hana Δ Γ ((SetSetProvable.flip_iff hfin').mp hprov)
    rw [Set.union_comm] at hbd
    exact (SetSetProvableIn.flip_iff hfin'
      (Set.subset_union_left.trans (hcl (Γ ∪ Δ)))
      (Set.subset_union_right.trans (hcl (Γ ∪ Δ)))).mpr hbd
  refine ⟨fun h ↦ ?_, haux hfin⟩
  have hback := haux (R.flip_isFinitary_iff.mpr hfin) h
  rwa [R.flip_flip] at hback

@[expose] public section

/-- Calculus inversion preserves unary $\Theta$-analyticity whenever `R` is finitary. -/
theorem SetSetCalculus.flip_isThetaAnalytic_iff {R : SetSetCalculus L P} (hfin : R.IsFinitary)
    (Θ : Set (L.Term Unit)) :
    R.flip.IsThetaAnalytic Θ ↔ R.IsThetaAnalytic Θ :=
  flip_closure_analytic_iff hfin fun Ω ↦
    (Term.subset_setSubtermClosure Ω).trans (Term.setSubtermClosure_subset_sepSubtermClosure Θ Ω)

/-- Calculus inversion preserves generalized multi-variable $\Theta$-analyticity whenever `R` is
finitary. -/
theorem SetSetCalculus.flip_isGenThetaAnalytic_iff {R : SetSetCalculus L P} (hfin : R.IsFinitary)
    (Θ : Set (L.Term P)) :
    R.flip.IsGenThetaAnalytic Θ ↔ R.IsGenThetaAnalytic Θ :=
  flip_closure_analytic_iff hfin (Term.subset_genSepSubtermClosure Θ)

end

end RuleFlip

end FilterComplementationAndFlip

end MatrixLogic
