module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Dietrich Kuske,
   Christian Schwarz, "Boolean basis, formula size, and number of modal operators",
   arXiv:2408.11651, https://arxiv.org/abs/2408.11651v4, DOI:
   https://doi.org/10.46298/lmcs-21(3:10)2025. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11651.Prerequisites.Logic.Modal.ModalBasis
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Translations, Succinctness Classes, and Linear Basis Reductions

Core definitions and basic API for $\kappa$-translations, polynomial translations, sub-exponential
translations, and equal succinctness of modal logics $\mathrm{ML}[F]$ over pointed Kripke classes
$\mathcal{S}$, together with linear conjunction-elimination and constant-elimination translations,
formalized under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2408_11651.HasKappaTranslations`,
  `Papers.arxiv_2408_11651.HasPolyTranslations`,
  `Papers.arxiv_2408_11651.IsSubexponential`,
  `Papers.arxiv_2408_11651.HasSubexpTranslations`,
  `Papers.arxiv_2408_11651.EquallySuccinct`
* `Papers.arxiv_2408_11651.HasPolyTranslations.refl`,
  `Papers.arxiv_2408_11651.HasPolyTranslations.trans`,
  `Papers.arxiv_2408_11651.HasPolyTranslations.toSubexp`,
  `Papers.arxiv_2408_11651.EquallySuccinct.equivalence`,
  `Papers.arxiv_2408_11651.not_isSubexponential_of_exp_lower`
* `Papers.arxiv_2408_11651.deMorganNoConj`, `Papers.arxiv_2408_11651.extDeMorganNoConj`,
  `Papers.arxiv_2408_11651.hasPolyTranslations_deMorgan_to_noConj`,
  `Papers.arxiv_2408_11651.hasPolyTranslations_extDeMorgan_to_noConj`,
  `Papers.arxiv_2408_11651.hasPolyTranslations_elimConstants`

## Source correspondence
* `final.tex` (`arXiv:2408.11651v4`): Definition 2.2
  (`\label{def:succinctness}`, lines 512–528), succinctness classes (lines 530–541), and
  conjunction/constant elimination in Section 3.4 (`\label{SS-proof-main-theorem}`,
  lines 1685–1727).

## Formalization Notes
None.
-/

public section

universe w u

namespace Papers.arxiv_2408_11651

open BooleanOp PointedKripke

/-! ### Translations and Succinctness Definitions -/

/-- `ML[F]` has `κ`-translations with respect to `𝒮` in `ML[G]` if every `φ : ML[F]` is
`𝒮`-equivalent to some `ψ : ML[G]` of size at most `κ |φ|`. -/
def HasKappaTranslations (V : Type u) (𝒮 : Set (PointedKripke.{w, u} V))
    (F G : Set BooleanOp) (κ : ℕ → ℕ) : Prop :=
  ∀ φ : ModalBasisFormula F V, ∃ ψ : ModalBasisFormula G V,
    EquivIn 𝒮 φ ψ ∧ ψ.size ≤ κ φ.size

theorem hasKappaTranslations_def (V : Type u) (𝒮 : Set (PointedKripke.{w, u} V))
    (F G : Set BooleanOp) (κ : ℕ → ℕ) :
    HasKappaTranslations V 𝒮 F G κ =
      ∀ φ : ModalBasisFormula F V, ∃ ψ : ModalBasisFormula G V,
        EquivIn 𝒮 φ ψ ∧ ψ.size ≤ κ φ.size := by
  rfl

@[simp, grind =]
theorem hasKappaTranslations_iff {V : Type u} {𝒮 : Set (PointedKripke.{w, u} V)}
    {F G : Set BooleanOp} {κ : ℕ → ℕ} :
    HasKappaTranslations V 𝒮 F G κ ↔
      ∀ φ : ModalBasisFormula F V, ∃ ψ : ModalBasisFormula G V,
        EquivIn 𝒮 φ ψ ∧ ψ.size ≤ κ φ.size := by
  rfl

/-- `ML[F]` has polynomial translations with respect to `𝒮` in `ML[G]` if it has
`κ`-translations for some polynomial function `κ : ℕ → ℕ`. -/
def HasPolyTranslations (V : Type u) (𝒮 : Set (PointedKripke.{w, u} V))
    (F G : Set BooleanOp) : Prop :=
  ∃ p : Polynomial ℕ, HasKappaTranslations V 𝒮 F G (fun n ↦ p.eval n)

theorem hasPolyTranslations_def (V : Type u) (𝒮 : Set (PointedKripke.{w, u} V))
    (F G : Set BooleanOp) :
    HasPolyTranslations V 𝒮 F G =
      ∃ p : Polynomial ℕ, HasKappaTranslations V 𝒮 F G (fun n ↦ p.eval n) := by
  rfl

@[simp, grind =]
theorem hasPolyTranslations_iff {V : Type u} {𝒮 : Set (PointedKripke.{w, u} V)}
    {F G : Set BooleanOp} :
    HasPolyTranslations V 𝒮 F G ↔
      ∃ p : Polynomial ℕ, HasKappaTranslations V 𝒮 F G (fun n ↦ p.eval n) := by
  rfl

/-- A growth bound `κ : ℕ → ℕ` is sub-exponential if `log (κ n) / n → 0` as `n → ∞`. -/
def IsSubexponential (κ : ℕ → ℕ) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ Real.log (κ n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0)

theorem isSubexponential_def (κ : ℕ → ℕ) :
    IsSubexponential κ =
      Filter.Tendsto (fun n : ℕ ↦ Real.log (κ n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  rfl

@[simp, grind =]
theorem isSubexponential_iff {κ : ℕ → ℕ} :
    IsSubexponential κ ↔
      Filter.Tendsto (fun n : ℕ ↦ Real.log (κ n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  rfl

/-- `ML[F]` has sub-exponential translations with respect to `𝒮` in `ML[G]`. -/
def HasSubexpTranslations (V : Type u) (𝒮 : Set (PointedKripke.{w, u} V))
    (F G : Set BooleanOp) : Prop :=
  ∃ κ : ℕ → ℕ, IsSubexponential κ ∧ HasKappaTranslations V 𝒮 F G κ

theorem hasSubexpTranslations_def (V : Type u) (𝒮 : Set (PointedKripke.{w, u} V))
    (F G : Set BooleanOp) :
    HasSubexpTranslations V 𝒮 F G =
      ∃ κ : ℕ → ℕ, IsSubexponential κ ∧ HasKappaTranslations V 𝒮 F G κ := by
  rfl

@[simp, grind =]
theorem hasSubexpTranslations_iff {V : Type u} {𝒮 : Set (PointedKripke.{w, u} V)}
    {F G : Set BooleanOp} :
    HasSubexpTranslations V 𝒮 F G ↔
      ∃ κ : ℕ → ℕ, IsSubexponential κ ∧ HasKappaTranslations V 𝒮 F G κ := by
  rfl

/-- Two logics `ML[F]` and `ML[G]` are equally succinct with respect to `𝒮` if each admits
polynomial translations into the other. -/
def EquallySuccinct (V : Type u) (𝒮 : Set (PointedKripke.{w, u} V))
    (F G : Set BooleanOp) : Prop :=
  HasPolyTranslations V 𝒮 F G ∧ HasPolyTranslations V 𝒮 G F

theorem equallySuccinct_def (V : Type u) (𝒮 : Set (PointedKripke.{w, u} V))
    (F G : Set BooleanOp) :
    EquallySuccinct V 𝒮 F G =
      (HasPolyTranslations V 𝒮 F G ∧ HasPolyTranslations V 𝒮 G F) := by
  rfl

@[simp, grind =]
theorem equallySuccinct_iff {V : Type u} {𝒮 : Set (PointedKripke.{w, u} V)}
    {F G : Set BooleanOp} :
    EquallySuccinct V 𝒮 F G ↔
      HasPolyTranslations V 𝒮 F G ∧ HasPolyTranslations V 𝒮 G F := by
  rfl

/-! ### Closure, Monotonicity, and Sub-Exponential Growth Lemmas -/

section BasicProperties

variable {V : Type u} {𝒮 𝒮₁ 𝒮₂ : Set (PointedKripke.{w, u} V)}
  {F F₁ F₂ G G₁ G₂ H : Set BooleanOp}

theorem HasKappaTranslations.anti_class (hsub : 𝒮₁ ⊆ 𝒮₂) {κ : ℕ → ℕ}
    (h : HasKappaTranslations V 𝒮₂ F G κ) : HasKappaTranslations V 𝒮₁ F G κ := fun φ ↦
  let ⟨ψ, heq, hsz⟩ := h φ; ⟨ψ, heq.anti_class hsub, hsz⟩

theorem HasKappaTranslations.mono_kappa {κ₁ κ₂ : ℕ → ℕ} (hle : ∀ n, κ₁ n ≤ κ₂ n)
    (h : HasKappaTranslations V 𝒮 F G κ₁) : HasKappaTranslations V 𝒮 F G κ₂ := fun φ ↦
  let ⟨ψ, heq, hsz⟩ := h φ; ⟨ψ, heq, hsz.trans (hle φ.size)⟩

theorem HasKappaTranslations.mono_left (hsub : F₁ ⊆ F₂) {κ : ℕ → ℕ}
    (h : HasKappaTranslations V 𝒮 F₂ G κ) : HasKappaTranslations V 𝒮 F₁ G κ := fun φ ↦ by
  obtain ⟨ψ, heq, hsz⟩ := h (φ.castLE hsub)
  refine ⟨ψ, (EquivIn.refl 𝒮 φ).castLE_right hsub |>.trans heq, by simpa using hsz⟩

theorem HasKappaTranslations.mono_right (hsub : G₁ ⊆ G₂) {κ : ℕ → ℕ}
    (h : HasKappaTranslations V 𝒮 F G₁ κ) : HasKappaTranslations V 𝒮 F G₂ κ := fun φ ↦ by
  obtain ⟨ψ, heq, hsz⟩ := h φ
  exact ⟨ψ.castLE hsub, heq.castLE_right hsub, by simpa using hsz⟩

theorem HasKappaTranslations.comp {κ₁ κ₂ : ℕ → ℕ} (hκ₂ : Monotone κ₂)
    (h₁ : HasKappaTranslations V 𝒮 F G κ₁) (h₂ : HasKappaTranslations V 𝒮 G H κ₂) :
    HasKappaTranslations V 𝒮 F H (fun n ↦ κ₂ (κ₁ n)) := fun φ ↦ by
  obtain ⟨ψ, heq₁, hsz₁⟩ := h₁ φ
  obtain ⟨χ, heq₂, hsz₂⟩ := h₂ ψ
  exact ⟨χ, heq₁.trans heq₂, hsz₂.trans (hκ₂ hsz₁)⟩

private lemma polynomial_eval_monotone (p : Polynomial ℕ) : Monotone (fun n ↦ p.eval n) := by
  intro a b hab; dsimp only
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

theorem HasPolyTranslations.refl (V : Type u) (𝒮 : Set (PointedKripke.{w, u} V))
    (F : Set BooleanOp) : HasPolyTranslations V 𝒮 F F :=
  ⟨Polynomial.X, fun φ ↦ ⟨φ, EquivIn.refl 𝒮 φ, by simp⟩⟩

theorem HasPolyTranslations.anti_class (hsub : 𝒮₁ ⊆ 𝒮₂)
    (h : HasPolyTranslations V 𝒮₂ F G) : HasPolyTranslations V 𝒮₁ F G :=
  let ⟨p, hp⟩ := h; ⟨p, hp.anti_class hsub⟩

theorem HasPolyTranslations.mono_left (hsub : F₁ ⊆ F₂)
    (h : HasPolyTranslations V 𝒮 F₂ G) : HasPolyTranslations V 𝒮 F₁ G :=
  let ⟨p, hp⟩ := h; ⟨p, hp.mono_left hsub⟩

theorem HasPolyTranslations.mono_right (hsub : G₁ ⊆ G₂)
    (h : HasPolyTranslations V 𝒮 F G₁) : HasPolyTranslations V 𝒮 F G₂ :=
  let ⟨p, hp⟩ := h; ⟨p, hp.mono_right hsub⟩

theorem HasPolyTranslations.trans (h₁ : HasPolyTranslations V 𝒮 F G)
    (h₂ : HasPolyTranslations V 𝒮 G H) : HasPolyTranslations V 𝒮 F H := by
  obtain ⟨p₁, hp₁⟩ := h₁; obtain ⟨p₂, hp₂⟩ := h₂
  refine ⟨p₂.comp p₁, fun φ ↦ ?_⟩
  obtain ⟨ψ, heq₁, hsz₁⟩ := hp₁ φ
  obtain ⟨χ, heq₂, hsz₂⟩ := hp₂ ψ
  exact ⟨χ, heq₁.trans heq₂, by
    simpa [Polynomial.eval_comp] using hsz₂.trans (polynomial_eval_monotone p₂ hsz₁)⟩

theorem HasPolyTranslations.of_exists_mul_pow {c d : ℕ}
    (h : HasKappaTranslations V 𝒮 F G (fun n ↦ c * n ^ d)) :
    HasPolyTranslations V 𝒮 F G :=
  ⟨Polynomial.C c * Polynomial.X ^ d, by
    simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using h⟩

theorem HasPolyTranslations.of_linear {c : ℕ}
    (h : HasKappaTranslations V 𝒮 F G (fun n ↦ c * n)) :
    HasPolyTranslations V 𝒮 F G :=
  HasPolyTranslations.of_exists_mul_pow (d := 1) (by simpa using h)

theorem HasSubexpTranslations.anti_class (hsub : 𝒮₁ ⊆ 𝒮₂)
    (h : HasSubexpTranslations V 𝒮₂ F G) : HasSubexpTranslations V 𝒮₁ F G :=
  let ⟨κ, hsube, htr⟩ := h; ⟨κ, hsube, htr.anti_class hsub⟩

theorem EquallySuccinct.refl (V : Type u) (𝒮 : Set (PointedKripke.{w, u} V))
    (F : Set BooleanOp) : EquallySuccinct V 𝒮 F F :=
  ⟨HasPolyTranslations.refl V 𝒮 F, HasPolyTranslations.refl V 𝒮 F⟩

theorem EquallySuccinct.symm (h : EquallySuccinct V 𝒮 F G) : EquallySuccinct V 𝒮 G F :=
  ⟨h.2, h.1⟩

theorem EquallySuccinct.trans (h₁ : EquallySuccinct V 𝒮 F G) (h₂ : EquallySuccinct V 𝒮 G H) :
    EquallySuccinct V 𝒮 F H :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

theorem EquallySuccinct.anti_class (hsub : 𝒮₁ ⊆ 𝒮₂) (h : EquallySuccinct V 𝒮₂ F G) :
    EquallySuccinct V 𝒮₁ F G :=
  ⟨h.1.anti_class hsub, h.2.anti_class hsub⟩

/-- Equal succinctness with respect to `𝒮` is an equivalence relation on Boolean bases. -/
theorem EquallySuccinct.equivalence (V : Type u) (𝒮 : Set (PointedKripke.{w, u} V)) :
    Equivalence (EquallySuccinct V 𝒮) :=
  ⟨EquallySuccinct.refl V 𝒮, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

private lemma polynomial_eval_le_const_mul_pow (p : Polynomial ℕ) (n : ℕ) (hn : 1 ≤ n) :
    p.eval n ≤ (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * n ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

private lemma tendsto_log_div_self_nat :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  simpa [Function.comp_def, Real.rpow_one] using h1.comp tendsto_natCast_atTop_atTop

/-- Every polynomial function `ℕ → ℕ` is sub-exponential. -/
theorem isSubexponential_polynomial (p : Polynomial ℕ) :
    IsSubexponential (fun n ↦ p.eval n) := by
  rw [isSubexponential_iff]
  let C : ℕ := 1 + ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i
  have hCpos : (0 : ℝ) < (C : ℝ) := by positivity
  let upper : ℕ → ℝ := fun n ↦
    Real.log (C : ℝ) / (n : ℝ) + (p.natDegree : ℝ) * (Real.log (n : ℝ) / (n : ℝ))
  have hupper : Filter.Tendsto upper Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.log (C : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto
        (fun n : ℕ ↦ (p.natDegree : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul tendsto_log_div_self_nat
    simpa [upper] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩
    exact div_nonneg (Real.log_natCast_nonneg (p.eval n)) (Nat.cast_nonneg n)
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    set val : ℕ := p.eval n
    by_cases h0 : val = 0
    · rw [h0, Nat.cast_zero, Real.log_zero, zero_div]
      have hlogC : 0 ≤ Real.log (C : ℝ) := Real.log_natCast_nonneg C
      have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
      positivity
    · have hp_pos : (0 : ℝ) < (val : ℝ) := by positivity
      have hle_nat : val ≤ C * n ^ p.natDegree :=
        (polynomial_eval_le_const_mul_pow p n hn).trans
          (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
      have hle_real : (val : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ p.natDegree := by exact_mod_cast hle_nat
      have hlog : Real.log (val : ℝ) ≤
          Real.log (C : ℝ) + (p.natDegree : ℝ) * Real.log (n : ℝ) := by
        calc Real.log (val : ℝ)
            ≤ Real.log ((C : ℝ) * (n : ℝ) ^ p.natDegree) := Real.log_le_log hp_pos hle_real
          _ = Real.log (C : ℝ) + Real.log ((n : ℝ) ^ p.natDegree) :=
              Real.log_mul hCpos.ne' (pow_pos hn_pos _).ne'
          _ = Real.log (C : ℝ) + (p.natDegree : ℝ) * Real.log (n : ℝ) := by rw [Real.log_pow]
      dsimp only [upper]
      rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right hlog hn_pos.le

/-- Polynomial translations are in particular sub-exponential translations. -/
theorem HasPolyTranslations.toSubexp (h : HasPolyTranslations V 𝒮 F G) :
    HasSubexpTranslations V 𝒮 F G :=
  let ⟨p, hp⟩ := h; ⟨fun n ↦ p.eval n, isSubexponential_polynomial p, hp⟩

/-- If `s n → ∞`, `s n ≤ c * n + d` with `0 < c`, and `2 ^ n ≤ κ (s n)` for all `n`, then `κ`
is not sub-exponential. -/
theorem not_isSubexponential_of_exp_lower_seq {κ s : ℕ → ℕ} {c d : ℕ} (hc : 0 < c)
    (hs_top : Filter.Tendsto s Filter.atTop Filter.atTop)
    (hs_le : ∀ n : ℕ, s n ≤ c * n + d)
    (hbound : ∀ n : ℕ, 2 ^ n ≤ κ (s n)) : ¬ IsSubexponential κ := by
  intro hsub
  rw [isSubexponential_iff] at hsub
  have hcomp := hsub.comp hs_top
  have hpos : (0 : ℝ) < Real.log 2 / (2 * (c : ℝ)) := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hev := (tendsto_order.mp hcomp).2 (Real.log 2 / (2 * (c : ℝ))) hpos
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hs_top 1)
  let n : ℕ := max (max N₁ N₂) (max d 1)
  have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hnN₂ : N₂ ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hnd : d ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn1 : 1 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hlt := hN₁ n hnN₁
  dsimp only [Function.comp_apply] at hlt
  have hs_pos_nat : 0 < s n := hN₂ n hnN₂
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hκ_ge : (2 : ℝ) ^ n ≤ (κ (s n) : ℝ) := by exact_mod_cast hbound n
  have hlog_ge : (n : ℝ) * Real.log 2 ≤ Real.log (κ (s n) : ℝ) := by
    rw [← Real.log_pow]; exact Real.log_le_log h2pos hκ_ge
  have hden_pos : (0 : ℝ) < (s n : ℝ) := by exact_mod_cast hs_pos_nat
  have hden_le : (s n : ℝ) ≤ (2 * (c : ℝ)) * (n : ℝ) := by
    have hcd : s n ≤ 2 * c * n := by
      have h1 : d ≤ c * n := hnd.trans (Nat.le_mul_of_pos_left n hc)
      have h2 := hs_le n
      have h3 : 2 * c * n = c * n + c * n := by ring
      omega
    exact_mod_cast hcd
  have hfrac_ge : Real.log 2 / (2 * (c : ℝ)) ≤ Real.log (κ (s n) : ℝ) / (s n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    calc Real.log 2 * (s n : ℝ)
        ≤ Real.log 2 * ((2 * (c : ℝ)) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hden_le (Real.log_pos (by norm_num)).le
      _ = ((n : ℝ) * Real.log 2) * (2 * (c : ℝ)) := by ring
      _ ≤ Real.log (κ (s n) : ℝ) * (2 * (c : ℝ)) :=
          mul_le_mul_of_nonneg_right hlog_ge (by positivity)
  linarith

/-- If `2 ^ n ≤ κ (c * n + d)` for all `n` with `0 < c`, then `κ` is not sub-exponential. -/
theorem not_isSubexponential_of_exp_lower {κ : ℕ → ℕ} {c d : ℕ} (hc : 0 < c)
    (hbound : ∀ n : ℕ, 2 ^ n ≤ κ (c * n + d)) : ¬ IsSubexponential κ := by
  refine not_isSubexponential_of_exp_lower_seq hc ?_ (fun _ ↦ le_rfl) hbound
  refine Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b, fun n hn ↦ ?_⟩
  have := Nat.mul_le_mul_right n hc; omega

end BasicProperties

/-! ### Conjunction Elimination and Constant Elimination (Section 3.4) -/

/-- Conjunction-free De Morgan basis `{⊤, ⊥, ¬, ∨}`. -/
def deMorganNoConj : Set BooleanOp := {verum, falsum, neg, disj}

theorem deMorganNoConj_def : deMorganNoConj = {verum, falsum, neg, disj} := by rfl

@[simp, grind =]
theorem mem_deMorganNoConj_iff {f : BooleanOp} :
    f ∈ deMorganNoConj ↔ f = verum ∨ f = falsum ∨ f = neg ∨ f = disj := by
  simp [deMorganNoConj]

theorem finite_deMorganNoConj : deMorganNoConj.Finite := by
  rw [deMorganNoConj_def]; exact Set.toFinite _

/-- Conjunction-free extended De Morgan basis `{⊤, ⊥, ¬, ∨, ↔}`. -/
def extDeMorganNoConj : Set BooleanOp := {verum, falsum, neg, disj, biimp}

theorem extDeMorganNoConj_def : extDeMorganNoConj = {verum, falsum, neg, disj, biimp} := by rfl

@[simp, grind =]
theorem mem_extDeMorganNoConj_iff {f : BooleanOp} :
    f ∈ extDeMorganNoConj ↔ f = verum ∨ f = falsum ∨ f = neg ∨ f = disj ∨ f = biimp := by
  simp [extDeMorganNoConj]

theorem finite_extDeMorganNoConj : extDeMorganNoConj.Finite := by
  rw [extDeMorganNoConj_def]; exact Set.toFinite _

private def elimConjExt {V : Type u} :
    ModalBasisFormula extDeMorganBasis V → ModalBasisFormula extDeMorganNoConj V
  | .var p => .var p
  | .dia φ => .dia (elimConjExt φ)
  | .app f _ args =>
      if h : f = neg then
        ModalBasisFormula.neg (by simp) (elimConjExt (args ⟨0, by rw [h]; decide⟩))
      else if h : f = conj then
        ModalBasisFormula.neg (by simp)
          (ModalBasisFormula.disj (by simp)
            (ModalBasisFormula.neg (by simp) (elimConjExt (args ⟨0, by rw [h]; decide⟩)))
            (ModalBasisFormula.neg (by simp) (elimConjExt (args ⟨1, by rw [h]; decide⟩))))
      else if h : f = disj then
        ModalBasisFormula.disj (by simp)
          (elimConjExt (args ⟨0, by rw [h]; decide⟩))
          (elimConjExt (args ⟨1, by rw [h]; decide⟩))
      else if h : f = biimp then
        ModalBasisFormula.biimp (by simp)
          (elimConjExt (args ⟨0, by rw [h]; decide⟩))
          (elimConjExt (args ⟨1, by rw [h]; decide⟩))
      else if f = verum then ModalBasisFormula.verum (by simp)
      else ModalBasisFormula.falsum (by simp)

private lemma elimConjExt_equiv {V : Type u} (φ : ModalBasisFormula extDeMorganBasis V) :
    EquivIn (classK : Set (PointedKripke.{w, u} V)) φ (elimConjExt φ) := by
  rw [equivIn_iff_forall_satisfiesAt isWorldClosed_classK]
  intro S _ v
  induction φ generalizing v with
  | var _ => rfl
  | dia _ ih => exact exists_congr fun u ↦ and_congr_right fun _ ↦ ih u
  | app f hf a ih =>
    rcases mem_extDeMorganBasis_iff.mp hf with hdm | rfl
    · rcases mem_deMorganBasis_iff.mp hdm with rfl | rfl | rfl | rfl | rfl
      · have heq : ModalBasisFormula.app neg hf a =
            ModalBasisFormula.neg hf (a ⟨0, by decide⟩) :=
          congrArg _ (funext fun i ↦ by fin_cases i; rfl)
        rw [elimConjExt]; simp only [↓reduceDIte]; rw [heq]
        simp only [satisfiesAt_neg, ih ⟨0, by decide⟩ v]
      · have heq : ModalBasisFormula.app conj hf a =
            ModalBasisFormula.conj hf (a ⟨0, by decide⟩) (a ⟨1, by decide⟩) :=
          congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
        have hne : conj ≠ neg := by decide
        rw [elimConjExt]; simp only [hne, ↓reduceDIte]; rw [heq]
        simp only [satisfiesAt_conj, satisfiesAt_neg, satisfiesAt_disj,
          ih ⟨0, by decide⟩ v, ih ⟨1, by decide⟩ v]
        tauto
      · have heq : ModalBasisFormula.app disj hf a =
            ModalBasisFormula.disj hf (a ⟨0, by decide⟩) (a ⟨1, by decide⟩) :=
          congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
        have h1 : disj ≠ neg := by decide
        have h2 : disj ≠ conj := by decide
        rw [elimConjExt]; simp only [h1, h2, ↓reduceDIte]; rw [heq]
        simp only [satisfiesAt_disj, ih ⟨0, by decide⟩ v, ih ⟨1, by decide⟩ v]
      · have heq : ModalBasisFormula.app verum hf a = ModalBasisFormula.verum hf :=
          congrArg _ (funext fun i ↦ Fin.elim0 i)
        have h1 : verum ≠ neg := by decide
        have h2 : verum ≠ conj := by decide
        have h3 : verum ≠ disj := by decide
        have h4 : verum ≠ biimp := by decide
        rw [elimConjExt]; simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]; rw [heq]
        simp only [satisfiesAt_verum]
      · have heq : ModalBasisFormula.app falsum hf a = ModalBasisFormula.falsum hf :=
          congrArg _ (funext fun i ↦ Fin.elim0 i)
        have h1 : falsum ≠ neg := by decide
        have h2 : falsum ≠ conj := by decide
        have h3 : falsum ≠ disj := by decide
        have h4 : falsum ≠ biimp := by decide
        have h5 : falsum ≠ verum := by decide
        rw [elimConjExt]; simp only [h1, h2, h3, h4, h5, ↓reduceDIte, ↓reduceIte]; rw [heq]
        simp only [satisfiesAt_falsum]
    · have heq : ModalBasisFormula.app biimp hf a =
          ModalBasisFormula.biimp hf (a ⟨0, by decide⟩) (a ⟨1, by decide⟩) :=
        congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
      have h1 : biimp ≠ neg := by decide
      have h2 : biimp ≠ conj := by decide
      have h3 : biimp ≠ disj := by decide
      rw [elimConjExt]; simp only [h1, h2, h3, ↓reduceDIte]; rw [heq]
      simp only [satisfiesAt_biimp, ih ⟨0, by decide⟩ v, ih ⟨1, by decide⟩ v]

private lemma elimConjExt_size_le {V : Type u} (φ : ModalBasisFormula extDeMorganBasis V) :
    (elimConjExt φ).size ≤ 4 * φ.size := by
  induction φ with
  | var _ => simp [elimConjExt]
  | dia _ ih => simp only [elimConjExt, ModalBasisFormula.size_dia]; omega
  | app f hf a ih =>
    rcases mem_extDeMorganBasis_iff.mp hf with hdm | rfl
    · rcases mem_deMorganBasis_iff.mp hdm with rfl | rfl | rfl | rfl | rfl
      · have heq : ModalBasisFormula.app neg hf a =
            ModalBasisFormula.neg hf (a ⟨0, by decide⟩) :=
          congrArg _ (funext fun i ↦ by fin_cases i; rfl)
        have h0 := ih ⟨0, by decide⟩
        rw [elimConjExt]; simp only [↓reduceDIte]; rw [heq]
        simp only [ModalBasisFormula.size_neg]; omega
      · have heq : ModalBasisFormula.app conj hf a =
            ModalBasisFormula.conj hf (a ⟨0, by decide⟩) (a ⟨1, by decide⟩) :=
          congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
        have h0 := ih ⟨0, by decide⟩
        have h1 := ih ⟨1, by decide⟩
        have hne : conj ≠ neg := by decide
        rw [elimConjExt]; simp only [hne, ↓reduceDIte]; rw [heq]
        simp only [ModalBasisFormula.size_neg, ModalBasisFormula.size_disj,
          ModalBasisFormula.size_conj]; omega
      · have heq : ModalBasisFormula.app disj hf a =
            ModalBasisFormula.disj hf (a ⟨0, by decide⟩) (a ⟨1, by decide⟩) :=
          congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
        have h0 := ih ⟨0, by decide⟩
        have h1 := ih ⟨1, by decide⟩
        have h1' : disj ≠ neg := by decide
        have h2' : disj ≠ conj := by decide
        rw [elimConjExt]; simp only [h1', h2', ↓reduceDIte]; rw [heq]
        simp only [ModalBasisFormula.size_disj]; omega
      · have h1 : verum ≠ neg := by decide
        have h2 : verum ≠ conj := by decide
        have h3 : verum ≠ disj := by decide
        have h4 : verum ≠ biimp := by decide
        rw [elimConjExt]; simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte,
          ModalBasisFormula.size_verum]
        have hpos := ModalBasisFormula.one_le_size (ModalBasisFormula.app verum hf a)
        omega
      · have h1 : falsum ≠ neg := by decide
        have h2 : falsum ≠ conj := by decide
        have h3 : falsum ≠ disj := by decide
        have h4 : falsum ≠ biimp := by decide
        have h5 : falsum ≠ verum := by decide
        rw [elimConjExt]; simp only [h1, h2, h3, h4, h5, ↓reduceDIte, ↓reduceIte,
          ModalBasisFormula.size_falsum]
        have hpos := ModalBasisFormula.one_le_size (ModalBasisFormula.app falsum hf a)
        omega
    · have heq : ModalBasisFormula.app biimp hf a =
          ModalBasisFormula.biimp hf (a ⟨0, by decide⟩) (a ⟨1, by decide⟩) :=
        congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
      have h0 := ih ⟨0, by decide⟩
      have h1 := ih ⟨1, by decide⟩
      have h1' : biimp ≠ neg := by decide
      have h2' : biimp ≠ conj := by decide
      have h3' : biimp ≠ disj := by decide
      rw [elimConjExt]; simp only [h1', h2', h3', ↓reduceDIte]; rw [heq]
      simp only [ModalBasisFormula.size_biimp]; omega

private def elimConjDM {V : Type u} :
    ModalBasisFormula deMorganBasis V → ModalBasisFormula deMorganNoConj V
  | .var p => .var p
  | .dia φ => .dia (elimConjDM φ)
  | .app f _ args =>
      if h : f = neg then
        ModalBasisFormula.neg (by simp) (elimConjDM (args ⟨0, by rw [h]; decide⟩))
      else if h : f = conj then
        ModalBasisFormula.neg (by simp)
          (ModalBasisFormula.disj (by simp)
            (ModalBasisFormula.neg (by simp) (elimConjDM (args ⟨0, by rw [h]; decide⟩)))
            (ModalBasisFormula.neg (by simp) (elimConjDM (args ⟨1, by rw [h]; decide⟩))))
      else if h : f = disj then
        ModalBasisFormula.disj (by simp)
          (elimConjDM (args ⟨0, by rw [h]; decide⟩))
          (elimConjDM (args ⟨1, by rw [h]; decide⟩))
      else if f = verum then ModalBasisFormula.verum (by simp)
      else ModalBasisFormula.falsum (by simp)

private lemma deMorganNoConj_subset_extDeMorganNoConj : deMorganNoConj ⊆ extDeMorganNoConj := by
  intro g hg; simp only [mem_deMorganNoConj_iff, mem_extDeMorganNoConj_iff] at hg ⊢; tauto

private lemma castLE_neg_eq {V : Type u} {F₁ F₂ : Set BooleanOp} (hsub : F₁ ⊆ F₂)
    (h : neg ∈ F₁) (φ : ModalBasisFormula F₁ V) :
    (ModalBasisFormula.neg h φ).castLE hsub = ModalBasisFormula.neg (hsub h) (φ.castLE hsub) :=
  rfl

private lemma castLE_disj_eq {V : Type u} {F₁ F₂ : Set BooleanOp} (hsub : F₁ ⊆ F₂)
    (h : disj ∈ F₁) (φ ψ : ModalBasisFormula F₁ V) :
    (ModalBasisFormula.disj h φ ψ).castLE hsub =
      ModalBasisFormula.disj (hsub h) (φ.castLE hsub) (ψ.castLE hsub) := by
  change ModalBasisFormula.app disj (hsub h) _ = ModalBasisFormula.app disj (hsub h) _
  congr 1; funext i; fin_cases i <;> rfl

private lemma castLE_verum_eq {V : Type u} {F₁ F₂ : Set BooleanOp} (hsub : F₁ ⊆ F₂)
    (h : verum ∈ F₁) :
    (ModalBasisFormula.verum h : ModalBasisFormula F₁ V).castLE hsub =
      ModalBasisFormula.verum (hsub h) := by
  change ModalBasisFormula.app verum (hsub h) _ = ModalBasisFormula.app verum (hsub h) _
  congr 1; funext i; exact Fin.elim0 i

private lemma castLE_falsum_eq {V : Type u} {F₁ F₂ : Set BooleanOp} (hsub : F₁ ⊆ F₂)
    (h : falsum ∈ F₁) :
    (ModalBasisFormula.falsum h : ModalBasisFormula F₁ V).castLE hsub =
      ModalBasisFormula.falsum (hsub h) := by
  change ModalBasisFormula.app falsum (hsub h) _ = ModalBasisFormula.app falsum (hsub h) _
  congr 1; funext i; exact Fin.elim0 i

private lemma elimConjDM_cast {V : Type u} (φ : ModalBasisFormula deMorganBasis V) :
    (elimConjDM φ).castLE deMorganNoConj_subset_extDeMorganNoConj =
      elimConjExt (φ.castLE deMorganBasis_subset_extDeMorganBasis) := by
  induction φ with
  | var _ => rfl
  | dia _ ih =>
    simp only [elimConjDM, elimConjExt, ModalBasisFormula.castLE_dia, ih]
  | app f hf a ih =>
    rcases mem_deMorganBasis_iff.mp hf with rfl | rfl | rfl | rfl | rfl
    · rw [elimConjDM, ModalBasisFormula.castLE_app, elimConjExt]
      simp only [↓reduceDIte, castLE_neg_eq, ih ⟨0, by decide⟩]
    · have hne : conj ≠ neg := by decide
      rw [elimConjDM, ModalBasisFormula.castLE_app, elimConjExt]
      simp only [hne, ↓reduceDIte, castLE_neg_eq, castLE_disj_eq,
        ih ⟨0, by decide⟩, ih ⟨1, by decide⟩]
    · have h1 : disj ≠ neg := by decide
      have h2 : disj ≠ conj := by decide
      rw [elimConjDM, ModalBasisFormula.castLE_app, elimConjExt]
      simp only [h1, h2, ↓reduceDIte, castLE_disj_eq, ih ⟨0, by decide⟩, ih ⟨1, by decide⟩]
    · have h1 : verum ≠ neg := by decide
      have h2 : verum ≠ conj := by decide
      have h3 : verum ≠ disj := by decide
      have h4 : verum ≠ biimp := by decide
      rw [elimConjDM, ModalBasisFormula.castLE_app, elimConjExt]
      simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, castLE_verum_eq]
    · have h1 : falsum ≠ neg := by decide
      have h2 : falsum ≠ conj := by decide
      have h3 : falsum ≠ disj := by decide
      have h4 : falsum ≠ biimp := by decide
      have h5 : falsum ≠ verum := by decide
      rw [elimConjDM, ModalBasisFormula.castLE_app, elimConjExt]
      simp only [h1, h2, h3, h4, h5, ↓reduceDIte, ↓reduceIte, castLE_falsum_eq]

/-- Replacing `α ∧ β` by `¬(¬α ∨ ¬β)` gives a linear `4 * n` translation of `ML[deMorganBasis]`
into `ML[{⊤, ⊥, ¬, ∨}]` over `classK`. -/
theorem hasKappaTranslations_deMorgan_to_noConj (V : Type u) :
    HasKappaTranslations V (classK : Set (PointedKripke.{w, u} V))
      deMorganBasis deMorganNoConj (fun n ↦ 4 * n) := fun φ ↦ by
  refine ⟨elimConjDM φ, ?_, ?_⟩
  · have hcast := elimConjDM_cast φ
    have heq := elimConjExt_equiv.{w, u} (φ.castLE deMorganBasis_subset_extDeMorganBasis)
    rw [← hcast] at heq
    exact (EquivIn.refl _ φ).castLE_right deMorganBasis_subset_extDeMorganBasis |>.trans
      (heq.trans ((EquivIn.refl _ (elimConjDM φ)).castLE_left
        deMorganNoConj_subset_extDeMorganNoConj))
  · have hsz := elimConjExt_size_le (φ.castLE deMorganBasis_subset_extDeMorganBasis)
    rw [← elimConjDM_cast φ, ModalBasisFormula.size_castLE, ModalBasisFormula.size_castLE] at hsz
    exact hsz

/-- `ML[deMorganBasis]` has polynomial translations into `ML[{⊤, ⊥, ¬, ∨}]` over `classK`. -/
theorem hasPolyTranslations_deMorgan_to_noConj (V : Type u) :
    HasPolyTranslations V (classK : Set (PointedKripke.{w, u} V))
      deMorganBasis deMorganNoConj :=
  HasPolyTranslations.of_linear (hasKappaTranslations_deMorgan_to_noConj V)

/-- Replacing `α ∧ β` by `¬(¬α ∨ ¬β)` gives a linear `4 * n` translation of
`ML[extDeMorganBasis]` into `ML[{⊤, ⊥, ¬, ∨, ↔}]` over `classK`. -/
theorem hasKappaTranslations_extDeMorgan_to_noConj (V : Type u) :
    HasKappaTranslations V (classK : Set (PointedKripke.{w, u} V))
      extDeMorganBasis extDeMorganNoConj (fun n ↦ 4 * n) := fun φ ↦
  ⟨elimConjExt φ, elimConjExt_equiv φ, elimConjExt_size_le φ⟩

/-- `ML[extDeMorganBasis]` has polynomial translations into `ML[{⊤, ⊥, ¬, ∨, ↔}]` over `classK`. -/
theorem hasPolyTranslations_extDeMorgan_to_noConj (V : Type u) :
    HasPolyTranslations V (classK : Set (PointedKripke.{w, u} V))
      extDeMorganBasis extDeMorganNoConj :=
  HasPolyTranslations.of_linear (hasKappaTranslations_extDeMorgan_to_noConj V)

private noncomputable def elimConstantsAux {V : Type u} {G : Set BooleanOp}
    (tt ff : PropBasisFormula G V) :
    ModalBasisFormula (G ∪ {verum, falsum}) V → ModalBasisFormula G V
  | .var p => .var p
  | .dia φ => .dia (elimConstantsAux tt ff φ)
  | .app f hf args => by
      classical
      exact if hg : f ∈ G then .app f hg (fun i ↦ elimConstantsAux tt ff (args i))
      else if f = verum then ModalBasisFormula.ofProp tt
      else ModalBasisFormula.ofProp ff

private lemma elimConstantsAux_equiv {V : Type u} {G : Set BooleanOp}
    {tt ff : PropBasisFormula G V}
    (htt : PropBasisFormula.Equiv tt (.verum verum_mem_deMorganBasis))
    (hff : PropBasisFormula.Equiv ff (.falsum falsum_mem_deMorganBasis))
    (φ : ModalBasisFormula (G ∪ {verum, falsum}) V) :
    EquivIn (classK : Set (PointedKripke.{w, u} V)) φ (elimConstantsAux tt ff φ) := by
  rw [equivIn_iff_forall_satisfiesAt isWorldClosed_classK]
  intro S _ v
  induction φ generalizing v with
  | var _ => rfl
  | dia _ ih => exact exists_congr fun u ↦ and_congr_right fun _ ↦ ih u
  | app f hf a ih =>
    classical
    simp only [elimConstantsAux]
    split_ifs with hg hv
    · simp only [satisfiesAt_app]
      exact iff_of_eq (congrArg (f · = true) (funext fun i ↦ decide_eq_decide.mpr (ih i v)))
    · subst hv
      have heq : ModalBasisFormula.app verum hf a = ModalBasisFormula.verum hf :=
        congrArg _ (funext fun i ↦ Fin.elim0 i)
      rw [heq, satisfiesAt_verum, satisfiesAt_ofProp, PropBasisFormula.equiv_iff.mp htt _]
      simp
    · have hfl : f = falsum := by
        rcases hf with hfG | hfC
        · exact absurd hfG hg
        · rcases hfC with rfl | rfl
          · exact absurd rfl hv
          · rfl
      subst hfl
      have heq : ModalBasisFormula.app falsum hf a = ModalBasisFormula.falsum hf :=
        congrArg _ (funext fun i ↦ Fin.elim0 i)
      rw [heq, satisfiesAt_ofProp, PropBasisFormula.equiv_iff.mp hff _]
      simp

private lemma elimConstantsAux_size_le {V : Type u} {G : Set BooleanOp}
    (tt ff : PropBasisFormula G V) (φ : ModalBasisFormula (G ∪ {verum, falsum}) V) :
    (elimConstantsAux tt ff φ).size ≤ max tt.size ff.size * φ.size := by
  set C := max tt.size ff.size
  have hC1 : 1 ≤ C := le_trans tt.one_le_size (le_max_left _ _)
  induction φ with
  | var _ => simpa [elimConstantsAux] using hC1
  | dia _ ih =>
    simp only [elimConstantsAux, ModalBasisFormula.size_dia, Nat.mul_add, Nat.mul_one]; omega
  | app f hf a ih =>
    classical
    simp only [elimConstantsAux]
    split_ifs with hg hv
    · simp only [ModalBasisFormula.size_app, Nat.mul_add, Nat.mul_one, Finset.mul_sum]
      exact Nat.add_le_add hC1 (Finset.sum_le_sum fun i _ ↦ ih i)
    · simp only [ModalBasisFormula.size_ofProp]
      exact (le_max_left tt.size ff.size).trans
        (Nat.le_mul_of_pos_right C (ModalBasisFormula.size_pos _))
    · simp only [ModalBasisFormula.size_ofProp]
      exact (le_max_right tt.size ff.size).trans
        (Nat.le_mul_of_pos_right C (ModalBasisFormula.size_pos _))

private lemma elimConstantsAux_diaCount {V : Type u} {G : Set BooleanOp}
    (tt ff : PropBasisFormula G V) (φ : ModalBasisFormula (G ∪ {verum, falsum}) V) :
    (elimConstantsAux tt ff φ).diaCount = φ.diaCount := by
  induction φ with
  | var _ => rfl
  | dia _ ih => simp [elimConstantsAux, ih]
  | app f hf a ih =>
    classical
    simp only [elimConstantsAux]
    split_ifs with hg hv
    · simp [ih]
    · subst hv
      have h0 : (ModalBasisFormula.app verum hf a).diaCount = 0 := by
        simp [ModalBasisFormula.diaCount_app, arity_verum]
      simp [h0]
    · have hfl : f = falsum := by
        rcases hf with hfG | hfC
        · exact absurd hfG hg
        · rcases hfC with rfl | rfl
          · exact absurd rfl hv
          · rfl
      subst hfl
      have h0 : (ModalBasisFormula.app falsum hf a).diaCount = 0 := by
        simp [ModalBasisFormula.diaCount_app, arity_falsum]
      simp [h0]

/-- For any complete basis `G`, replacing `⊤` and `⊥` by equivalent `PL[G]`-formulas gives a
linear, `diaCount`-preserving translation of `ML[G ∪ {⊤, ⊥}]` into `ML[G]` over `classK`. -/
theorem exists_linear_elimConstants_diaCount {V : Type u} {G : Set BooleanOp}
    (hG : IsComplete V G) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ φ : ModalBasisFormula (G ∪ {verum, falsum}) V,
      ∃ ψ : ModalBasisFormula G V,
        EquivIn (classK : Set (PointedKripke.{w, u} V)) φ ψ ∧
        ψ.size ≤ c * φ.size ∧ ψ.diaCount = φ.diaCount := by
  obtain ⟨tt, htt⟩ := isComplete_iff.mp hG (.verum verum_mem_deMorganBasis)
  obtain ⟨ff, hff⟩ := isComplete_iff.mp hG (.falsum falsum_mem_deMorganBasis)
  refine ⟨max tt.size ff.size, le_trans tt.one_le_size (le_max_left _ _), fun φ ↦
    ⟨elimConstantsAux tt ff φ, elimConstantsAux_equiv htt hff φ,
      elimConstantsAux_size_le tt ff φ, elimConstantsAux_diaCount tt ff φ⟩⟩

/-- For any complete basis `G`, replacing `⊤` and `⊥` by equivalent `PL[G]`-formulas gives a
linear translation of `ML[G ∪ {⊤, ⊥}]` into `ML[G]` over `classK`. -/
theorem exists_linear_elimConstants {V : Type u} {G : Set BooleanOp} (hG : IsComplete V G) :
    ∃ c : ℕ, 1 ≤ c ∧ HasKappaTranslations V (classK : Set (PointedKripke.{w, u} V))
      (G ∪ {verum, falsum}) G (fun n ↦ c * n) := by
  obtain ⟨c, hc, htr⟩ := exists_linear_elimConstants_diaCount.{w, u} hG
  exact ⟨c, hc, fun φ ↦ let ⟨ψ, heq, hsz, _⟩ := htr φ; ⟨ψ, heq, hsz⟩⟩

/-- For any complete basis `G`, `ML[G ∪ {⊤, ⊥}]` has polynomial translations in `ML[G]` over
`classK`. -/
theorem hasPolyTranslations_elimConstants {V : Type u} {G : Set BooleanOp} (hG : IsComplete V G) :
    HasPolyTranslations V (classK : Set (PointedKripke.{w, u} V)) (G ∪ {verum, falsum}) G :=
  let ⟨_, _, htr⟩ := exists_linear_elimConstants.{w, u} hG
  HasPolyTranslations.of_linear htr

end Papers.arxiv_2408_11651
