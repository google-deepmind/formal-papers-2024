module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Jacob Fox, Xiaoyu He, Dhruv
   Mubayi, Huy Tuan Pham, Andrew Suk, Jacques Verstraëte, "A question of Erdős and Graham on
   Egyptian fractions", arXiv:2404.16016 (v2), https://arxiv.org/abs/2404.16016. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Egyptian Fraction Counting (`arXiv:2404.16016`)

Shared definitions for the formalization of Conlon–Fox–He–Mubayi–Pham–Suk–Verstraëte,
*A Question of Erdős and Graham on Egyptian Fractions* (`arXiv:2404.16016v2`):

* `egyptianSum`, `egyptianSumRat`: reciprocal sums `∑_{a ∈ A} 1 / a` over `ℝ` and `ℚ`.
* `egyptianCountLe`, `egyptianCountEq`: counts of subsets `A ⊆ [n]` with `s(A) ≤ x` or `s(A) = x`.
* `binEnt2`: binary entropy in base `2`, `h(p) = -p log₂ p - (1 - p) log₂ (1 - p)`.
* `optProb`, `optEnt`, `limitMean`, `limitConst`: the maximum-entropy distribution `P(x)`
  and the limiting integral constants `c_x` and `λ`.
* `IsPowersmooth`: `t`-powersmooth positive integers (all prime-power factors `≤ t`).
* `symmRep`, `subsetSumsUpTo`: symmetric modular representatives in `(-q / 2, q / 2]` and
  bounded-size subset sums `Σ^{[s]}(A)`.
-/

public section

open Finset Real
open scoped BigOperators

namespace Papers.arxiv_2404_16016

/-- Real-valued sum of reciprocals `s(A) = ∑_{a ∈ A} 1 / a`. -/
noncomputable def egyptianSum (A : Finset ℕ) : ℝ :=
  ∑ a ∈ A, (1 : ℝ) / a

/-- Rational-valued sum of reciprocals `∑_{a ∈ A} 1 / a` for `A ⊆ [n]`. -/
def egyptianSumRat (A : Finset ℕ) : ℚ :=
  ∑ a ∈ A, (1 : ℚ) / a

/-- Number of subsets `A ⊆ {1, …, n}` with `s(A) ≤ x`. -/
noncomputable def egyptianCountLe (n : ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter fun A ↦ egyptianSum A ≤ x).card

/-- Number of subsets `A ⊆ {1, …, n}` with `s(A) = x` (in `ℚ`). -/
def egyptianCountEq (n : ℕ) (x : ℚ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter fun A ↦ egyptianSumRat A = x).card

/-- Base-2 binary entropy `h(p) = (-p log p - (1 - p) log (1 - p)) / log 2`. -/
noncomputable def binEnt2 (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Optimal Bernoulli parameter `p_m = 1 / (1 + exp(c * n / m))`. -/
noncomputable def optProb (c : ℝ) (m n : ℕ) : ℝ :=
  1 / (1 + Real.exp (c * n / m))

/-- Entropy `H(P(x)) = ∑_{m=1}^n h(p_m)` of the product distribution with parameter `c`. -/
noncomputable def optEnt (c : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, binEnt2 (optProb c m n)

/-- Limiting mean integral `∫₀¹ (y (1 + exp(λ / y)))⁻¹ dy`. -/
noncomputable def limitMean (lam : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, 1 / (y * (1 + Real.exp (lam / y)))

/-- Limiting entropy constant `∫₀¹ h(1 / (1 + exp(λ / y))) dy`. -/
noncomputable def limitConst (lam : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, binEnt2 (1 / (1 + Real.exp (lam / y)))

/-- A positive integer `n` is `t`-powersmooth if every prime-power divisor `p ^ k ∣ n`
satisfies `p ^ k ≤ t`. -/
@[expose] def IsPowersmooth (t : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ p k : ℕ, p.Prime → p ^ k ∣ n → (p ^ k : ℝ) ≤ t

/-- Unique integer representative `ī ∈ (-q / 2, q / 2]` congruent to `i` modulo `q`. -/
def symmRep (q : ℕ) (i : ℤ) : ℤ :=
  let r := i % (q : ℤ)
  if 2 * r ≤ (q : ℤ) then r else r - (q : ℤ)

/-- Collection `Σ^{[s]}(A)` of sums of subsets of `A` of cardinality at most `s`. -/
@[expose] def subsetSumsUpTo (s : ℕ) (A : Finset ℤ) : Finset ℤ :=
  (A.powerset.filter fun B ↦ B.card ≤ s).image fun B ↦ ∑ x ∈ B, x

theorem egyptianSum_def (A : Finset ℕ) :
    egyptianSum A = ∑ a ∈ A, (1 : ℝ) / a := by rfl

theorem egyptianSumRat_def (A : Finset ℕ) :
    egyptianSumRat A = ∑ a ∈ A, (1 : ℚ) / a := by rfl

theorem egyptianCountLe_def (n : ℕ) (x : ℝ) :
    egyptianCountLe n x = ((Finset.Icc 1 n).powerset.filter fun A ↦ egyptianSum A ≤ x).card := by
  rfl

theorem egyptianCountEq_def (n : ℕ) (x : ℚ) :
    egyptianCountEq n x =
      ((Finset.Icc 1 n).powerset.filter fun A ↦ egyptianSumRat A = x).card := by
  rfl

theorem egyptianSum_eq_cast_egyptianSumRat (A : Finset ℕ) :
    egyptianSum A = (egyptianSumRat A : ℝ) := by
  rw [egyptianSum_def, egyptianSumRat_def]
  push_cast
  rfl

theorem binEnt2_def (p : ℝ) :
    binEnt2 p = Real.binEntropy p / Real.log 2 := by rfl

theorem optProb_def (c : ℝ) (m n : ℕ) :
    optProb c m n = 1 / (1 + Real.exp (c * n / m)) := by rfl

theorem optEnt_def (c : ℝ) (n : ℕ) :
    optEnt c n = ∑ m ∈ Finset.Icc 1 n, binEnt2 (optProb c m n) := by rfl

theorem limitMean_def (lam : ℝ) :
    limitMean lam = ∫ y in (0 : ℝ)..1, 1 / (y * (1 + Real.exp (lam / y))) := by rfl

theorem limitConst_def (lam : ℝ) :
    limitConst lam = ∫ y in (0 : ℝ)..1, binEnt2 (1 / (1 + Real.exp (lam / y))) := by rfl

theorem isPowersmooth_iff (t : ℝ) (n : ℕ) :
    IsPowersmooth t n ↔ 0 < n ∧ ∀ p k : ℕ, p.Prime → p ^ k ∣ n → (p ^ k : ℝ) ≤ t := by rfl

theorem egyptianSum_nonneg (A : Finset ℕ) : 0 ≤ egyptianSum A := by
  unfold egyptianSum
  exact sum_nonneg fun _ _ ↦ by positivity

theorem egyptianSum_eq_ratCast (A : Finset ℕ) :
    egyptianSum A = (egyptianSumRat A : ℝ) := by
  unfold egyptianSum egyptianSumRat
  push_cast
  rfl

theorem binEnt2_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEnt2 p := by
  unfold binEnt2
  exact div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_nonneg one_le_two)

theorem binEnt2_le_one (p : ℝ) : binEnt2 p ≤ 1 := by
  unfold binEnt2
  rw [div_le_one (Real.log_pos one_lt_two)]
  exact Real.binEntropy_le_log_two

theorem binEnt2_zero : binEnt2 0 = 0 := by
  simp [binEnt2]

theorem binEnt2_one : binEnt2 1 = 0 := by
  simp [binEnt2]

theorem optProb_pos (c : ℝ) (m n : ℕ) : 0 < optProb c m n := by
  unfold optProb
  positivity

theorem optProb_lt_one (c : ℝ) (m n : ℕ) : optProb c m n < 1 := by
  unfold optProb
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (c * n / m)]

theorem symmRep_modEq (q : ℕ) (i : ℤ) :
    symmRep q i ≡ i [ZMOD q] := by
  unfold symmRep
  dsimp only
  split_ifs
  · exact Int.mod_modEq i q
  · rw [Int.modEq_iff_dvd]
    have hmod := Int.mod_modEq i q
    rw [Int.modEq_iff_dvd] at hmod
    rcases hmod with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    linarith

theorem symmRep_bounds {q : ℕ} (hq : 0 < q) (i : ℤ) :
    -(q : ℤ) < 2 * symmRep q i ∧ 2 * symmRep q i ≤ (q : ℤ) := by
  unfold symmRep
  dsimp only
  have hqpos : (0 : ℤ) < q := Int.natCast_pos.mpr hq
  have hr0 : 0 ≤ i % (q : ℤ) := Int.emod_nonneg i hqpos.ne'
  have hrq : i % (q : ℤ) < q := Int.emod_lt_of_pos i hqpos
  split_ifs with h
  · exact ⟨by linarith, h⟩
  · exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2404_16016
