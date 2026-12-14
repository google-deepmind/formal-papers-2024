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

public import Papers.arxiv_2404_16016.Defs
public import Papers.arxiv_2404_16016.Entropy
public import Papers.arxiv_2404_16016.EntropyLower
public import Papers.arxiv_2404_16016.ModularInverses
public import Papers.arxiv_2404_16016.ModularInversesThm
public import Papers.arxiv_2404_16016.Absorption
public import Papers.arxiv_2404_16016.AbsorptionMain
public import Papers.arxiv_2404_16016.AbsorptionLoop
public import Papers.arxiv_2404_16016.MainCount

import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witnesses (`arXiv:2404.16016`)

Concrete non-degenerate witnesses verifying that all custom predicates, numeric definitions,
and joint theorem hypotheses in this formalization are non-vacuous and do not collapse via
totalizations:

* `egyptian_1_witness`: `{2, 3, 6} ⊆ [6]` sums to `1`, so `egyptianCountEq 6 1 ≥ 1` and
  `egyptianSum {2, 3, 6} = 1`.
* `powersmooth_witness`: `12` is `4`-powersmooth (`12 = 2^2 * 3`), while `8` is not.
* `lem_opt_dis_hyps`: `n = 4`, `x = 1` satisfies `0 < x < (1 / 2) ∑_{m=1}^4 1 / m = 25 / 24`,
  giving a unique `c > 0` with `0 < optEnt c 4`.
* `lem_nbh_hyps`: `q = 7`, `k = 1`, `d = ![1]`, `a = ![2]` satisfies all hypotheses of
  `lem_nbh` (including `b₁ ≤ 7`).
* `claim_absorption_step_hyps`: `ε = 1, L = 2, Q = {3}, B 3 = {3}` satisfies
  `claim_absorption_step`.
* `thm_main_count_explicit_den_witness`: `(1/2 : ℚ).den = 2` is `(16^(1 - 1/4) / 2)`-powersmooth
  (`2 ≤ 4`).
* `thm_main_hyps`: `q = 9`, `δ = 1/2`, `ε = 1/2`, `I = {4, 5}` satisfies all hypotheses of
  `thm_main` (including `IsPrimePow 9`).
-/

public section

open Finset Real
open scoped BigOperators

namespace Papers.arxiv_2404_16016

/-- Non-trivial Egyptian fraction representation of `1`: `1/2 + 1/3 + 1/6 = 1`. -/
theorem egyptian_1_witness :
    ({2, 3, 6} : Finset ℕ) ⊆ Finset.Icc 1 6 ∧
      egyptianSumRat {2, 3, 6} = 1 ∧ egyptianSum {2, 3, 6} = 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [egyptianSumRat_def]
    norm_num
  · rw [egyptianSum_eq_ratCast]
    have : egyptianSumRat {2, 3, 6} = 1 := by rw [egyptianSumRat_def]; norm_num
    rw [this]
    norm_num

/-- `12 = 2^2 * 3` is `4`-powersmooth, whereas `8 = 2^3` is not `4`-powersmooth. -/
theorem powersmooth_witness :
    IsPowersmooth 4 12 ∧ ¬ IsPowersmooth 4 8 := by
  constructor
  · rw [isPowersmooth_iff]
    refine ⟨by decide, fun p k hp hdvd ↦ ?_⟩
    by_cases hk0 : k = 0
    · subst hk0; norm_num
    have hpk_le : p ^ k ≤ 12 := Nat.le_of_dvd (by decide) hdvd
    have hp_le : p ≤ 12 := Nat.le_of_dvd (by decide) (dvd_trans (dvd_pow_self p hk0) hdvd)
    have h2k : 2 ^ k ≤ 12 := le_trans (Nat.pow_le_pow_left hp.two_le k) hpk_le
    have hk_le : k ≤ 3 := by
      by_contra hk
      have h16 : 16 ≤ 2 ^ k := le_trans (by decide : 16 ≤ 2 ^ 4)
        (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    interval_cases p <;> interval_cases k <;>
      first | exact absurd hp (by decide) | exact absurd hdvd (by decide) | norm_num
  · rw [isPowersmooth_iff]
    push Not
    intro _
    refine ⟨2, 3, Nat.prime_two, by decide, by norm_num⟩

/-- Joint hypotheses of `lem_opt_dis_unique` and `lem_main_ent_upper` hold for `n = 4, x = 1`. -/
theorem lem_opt_dis_hyps :
    0 < (4 : ℕ) ∧ (0 : ℝ) < 1 ∧
      (1 : ℝ) < (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc (1 : ℕ) 4, (1 : ℝ) / m := by
  refine ⟨by decide, by norm_num, ?_⟩
  have hIcc : (Finset.Icc (1 : ℕ) 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
  rw [hIcc]
  norm_num

/-- Joint hypotheses of `lem_nbh` hold for `q = 7, k = 1, d = ![1], a = ![2]`. -/
theorem lem_nbh_hyps :
    1 < (7 : ℕ) ∧ 0 < (1 : ℕ) ∧ (∀ i : Fin 1, 0 < (![2] : Fin 1 → ℕ) i) ∧
      ∀ i : Fin 1,
        2 * (((∏ j : Fin 1, (![2] : Fin 1 → ℕ) j : ℕ) : ℝ) / 7) ^ (1 / (1 : ℝ)) ≤
          ((![2] : Fin 1 → ℕ) i : ℝ) := by
  refine ⟨by decide, by decide, fun i ↦ by fin_cases i; decide, fun i ↦ ?_⟩
  fin_cases i
  norm_num

/-- Joint hypotheses of `claim_sol_count` hold for `q = 5, T = 1, B_I = 2, B_J = 3,
`I = {2}`, `J = {3}` (`2 * 3 ≡ 1 [ZMOD 5]`, `|symmRep 5 3| ≤ 5 / 2 ≤ 3`). -/
theorem claim_sol_count_hyps :
    3 ≤ (5 : ℕ) ∧ 0 < (1 : ℕ) ∧ (1 : ℕ) < 5 ∧ Nat.Coprime 1 5 ∧
      (0 : ℝ) ≤ 2 ∧ (2 : ℝ) * 3 ≤ (5 : ℝ) ^ 2 ∧
      (∀ i ∈ ({2} : Finset ℕ), 1 ≤ i ∧ (i : ℝ) ≤ 2) ∧
      (∀ j₀ ∈ ({3} : Finset ℤ), 0 ≤ j₀ ∧ j₀ < 5 ∧
        (∃ i ∈ ({2} : Finset ℕ), (i : ℤ) * j₀ ≡ 1 [ZMOD 5]) ∧
        |(symmRep 5 ((1 : ℕ) * j₀) : ℝ)| ≤ 3) := by
  refine ⟨by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi
    exact ⟨by decide, by norm_num⟩
  · intro j₀ hj₀
    simp only [Finset.mem_singleton] at hj₀
    subst hj₀
    refine ⟨by decide, by decide, ⟨2, Finset.mem_singleton_self 2, by decide⟩, ?_⟩
    have hbd := symmRep_bounds (q := 5) (by decide) ((1 : ℕ) * (3 : ℤ))
    have hbdZ1 : (-3 : ℤ) ≤ symmRep 5 ((1 : ℕ) * (3 : ℤ)) := by omega
    have hbdZ2 : symmRep 5 ((1 : ℕ) * (3 : ℤ)) ≤ 3 := by omega
    rw [abs_le]
    exact ⟨by exact_mod_cast hbdZ1, by exact_mod_cast hbdZ2⟩

/-- Joint hypotheses of `claim_absorption_step` hold for `ε = 1, L = 2, Q = {3}, B 3 = {3}`
(`3 ∈ [3, 6]`, `1 ≤ ⌊3^(1/2)⌋₊`). -/
theorem claim_absorption_step_hyps :
    (0 : ℝ) < 1 ∧ 1 ≤ (2 : ℕ) ∧ (∀ q ∈ ({3} : Finset ℕ), 2 < q) ∧
      (∀ q ∈ ({3} : Finset ℕ),
        ({3} : Finset ℕ) ⊆ Finset.Icc ⌈(q : ℝ) ^ (1 : ℝ)⌉₊ ⌊2 * (q : ℝ) ^ (1 : ℝ)⌋₊ ∧
        ({3} : Finset ℕ).card ≤ ⌊(q : ℝ) ^ ((1 : ℝ) / 2)⌋₊) := by
  refine ⟨by norm_num, by decide, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · simp only [Finset.mem_singleton] at hq
    subst hq
    decide
  · simp only [Finset.mem_singleton] at hq
    subst hq
    constructor
    · rw [Real.rpow_one, show ((3 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) from rfl, Nat.ceil_natCast,
        show 2 * ((3 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
      decide
    · have h3 : 1 ≤ ⌊(3 : ℝ) ^ ((1 : ℝ) / 2)⌋₊ := by
        rw [Nat.one_le_floor_iff, ← Real.sqrt_eq_rpow]
        exact Real.one_le_sqrt.mpr (by norm_num)
      simpa using h3

/-- `(1 / 2 : ℚ)` has `(16^(1 - 1/4) / 2)`-powersmooth denominator (`2 ≤ 4`),
witnessing `thm_main_count_explicit`. -/
theorem thm_main_count_explicit_den_witness :
    IsPowersmooth ((16 : ℝ) ^ (1 - (1 / 4 : ℝ)) / 2) (1 / 2 : ℚ).den := by
  have hden : (1 / 2 : ℚ).den = 2 := by norm_num
  rw [hden]
  refine ⟨by decide, fun p k hp hdvd ↦ ?_⟩
  have hpk_le : p ^ k ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have h4 : (2 : ℝ) ≤ (16 : ℝ) ^ (1 - (1 / 4 : ℝ)) / 2 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num, h16, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact le_trans (by exact_mod_cast hpk_le) h4

/-- Joint hypotheses of `thm_main` hold for `δ = 1/2, ε = 1/2, q = 9, I = {4, 5}`
(`IsPrimePow 9`, `{4, 5} ⊆ [3, 6]`, coprime to `9`, `2 ≥ 3 / 2`). -/
theorem thm_main_hyps :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ IsPrimePow 9 ∧
      ({4, 5} : Finset ℕ) ⊆ Finset.Icc ⌈(9 : ℝ) ^ (1 / 2 : ℝ)⌉₊ ⌊2 * (9 : ℝ) ^ (1 / 2 : ℝ)⌋₊ ∧
      (∀ i ∈ ({4, 5} : Finset ℕ), Nat.Coprime i 9) ∧
      (1 / 2 : ℝ) * (9 : ℝ) ^ (1 / 2 : ℝ) ≤ (({4, 5} : Finset ℕ).card : ℝ) := by
  have h9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
    rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num, by norm_num, ⟨3, 2, Nat.prime_three.prime, by decide, by norm_num⟩,
    ?_, ?_, ?_⟩
  · rw [h9, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast,
      show 2 * ((3 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
    decide
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> decide
  · rw [h9]
    have hcard : ({4, 5} : Finset ℕ).card = 2 := by decide
    rw [hcard]
    norm_num

end Papers.arxiv_2404_16016
