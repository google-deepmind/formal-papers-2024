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
public import Mathlib.Data.ZMod.Defs

import PaperLib.NumberTheory.Divisor.WigertBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Subset Sums of Modular Inverses (Section 3)

Formalization of Section 3 of `arXiv:2404.16016v2`:

* `lem_nbh`: Dirichlet-type simultaneous approximation modulo `q` (Lemma 4, with the sharp
  repair hypothesis `2 * (A / q)^(1/k) ≤ a i`, i.e., `b_i ≤ q`).
* `lem_nbh_counterexample`: counterexample showing Lemma 4 requires `b_i ≤ q`.
* `ProperIntGAP`, `HomogeneousAPBuildHyp`: statement of Theorem 3.2 (`[CFP]`).
* `claim_sol_count`: Claim 1 (`eq:sol-count`) modular solution-count upper bound via the Wigert
  divisor bound (`card_divisors_le_of_le_sq`).
-/

public section

open Finset Real
open scoped BigOperators

namespace Papers.arxiv_2404_16016

private lemma prod_div_rpow_eq {k : ℕ} (hk : 0 < k) (q : ℕ) (hq : 0 < q)
    (a : Fin k → ℕ) (ha : ∀ i, 0 < a i) :
    let A : ℝ := ∏ i : Fin k, (a i : ℝ)
    ∏ i : Fin k, (2 * ((q : ℝ) / (2 * ((q : ℝ) / a i) * (A / q) ^ (1 / (k : ℝ))))) =
      (q : ℝ) := by
  intro A
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hA : 0 < A := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (ha i)
  have hAq : 0 < A / q := div_pos hA hqR
  have hpow : ((A / q) ^ (1 / (k : ℝ))) ^ k = A / q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hAq.le]
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    simp [hkR]
  have hsimp : ∀ i : Fin k,
      2 * ((q : ℝ) / (2 * ((q : ℝ) / a i) * (A / q) ^ (1 / (k : ℝ)))) =
        (a i : ℝ) / (A / q) ^ (1 / (k : ℝ)) := by
    intro i
    have hai : (a i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ha i).ne'
    have hpow_ne : (A / q) ^ (1 / (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hAq _).ne'
    field_simp
  simp_rw [hsimp, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow]
  change A / (A / q) = q
  field_simp

/-- **Lemma 4 (`lem:nbh`), repaired.** Given `q ≥ 2`, `k ≥ 1`, integers `d₁, …, dₖ`, and
positive integers `a₁, …, aₖ` with `A = ∏ aᵢ` satisfying `2 (A / q)^{1/k} ≤ aᵢ` (so each
approximation threshold `bᵢ ≤ q`), there exist `0 < T < q` and integers `dᵢ'` with
`T * dᵢ ≡ dᵢ' [ZMOD q]` and `|dᵢ'| ≤ 2 (q / aᵢ) (A / q)^{1/k}`. -/
theorem lem_nbh {q k : ℕ} (hq : 1 < q) (hk : 0 < k) (d : Fin k → ℤ) (a : Fin k → ℕ)
    (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 2 * (((∏ j : Fin k, a j : ℕ) : ℝ) / q) ^ (1 / (k : ℝ)) ≤ a i) :
    ∃ T : ℕ, 0 < T ∧ T < q ∧ ∃ d' : Fin k → ℤ, ∀ i : Fin k,
      ((T : ℤ) * d i ≡ d' i [ZMOD q]) ∧
      |(d' i : ℝ)| ≤ 2 * ((q : ℝ) / a i) *
        (((∏ j : Fin k, a j : ℕ) : ℝ) / q) ^ (1 / (k : ℝ)) := by
  classical
  have hqpos : 0 < q := lt_trans Nat.zero_lt_one hq
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hqpos
  let A : ℝ := ∏ j : Fin k, (a j : ℝ)
  have hAcast : ((∏ j : Fin k, a j : ℕ) : ℝ) = A := by push_cast; rfl
  have hA : 0 < A := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (ha i)
  let b : Fin k → ℝ := fun i ↦ 2 * ((q : ℝ) / a i) * (A / q) ^ (1 / (k : ℝ))
  have hb_pos : ∀ i, 0 < b i := fun i ↦ by
    have hai : (0 : ℝ) < a i := Nat.cast_pos.mpr (ha i)
    have hAq : 0 < A / q := div_pos hA hqR
    exact mul_pos (mul_pos two_pos (div_pos hqR hai)) (Real.rpow_pos_of_pos hAq _)
  have hb_le_q : ∀ i, b i ≤ q := fun i ↦ by
    have hai : (0 : ℝ) < a i := Nat.cast_pos.mpr (ha i)
    have hbi := hb i
    rw [hAcast] at hbi
    calc
      b i = (q : ℝ) * (2 * (A / q) ^ (1 / (k : ℝ)) / a i) := by dsimp only [b]; ring
      _ ≤ (q : ℝ) * 1 := by
        gcongr
        exact (div_le_one hai).mpr hbi
      _ = q := mul_one _
  let m : Fin k → ℕ := fun i ↦ if b i = q then 1 else ⌊(q : ℝ) / b i⌋₊ + 1
  have hm_pos : ∀ i, 0 < m i := fun i ↦ by
    dsimp only [m]
    split_ifs <;> omega
  have hm_lt : ∀ i, (m i : ℝ) < 2 * ((q : ℝ) / b i) := fun i ↦ by
    dsimp only [m]
    split_ifs with heq
    · rw [heq, div_self hqR.ne']
      norm_num
    · have hlt : b i < q := lt_of_le_of_ne (hb_le_q i) heq
      have h1 : 1 < (q : ℝ) / b i := (one_lt_div (hb_pos i)).mpr hlt
      have hfl : (⌊(q : ℝ) / b i⌋₊ : ℝ) ≤ (q : ℝ) / b i := Nat.floor_le (by positivity)
      push_cast
      linarith
  have hprod_lt : Fintype.card ((i : Fin k) → Fin (m i)) < Fintype.card (Fin q) := by
    rw [Fintype.card_pi, Fintype.card_fin]
    simp only [Fintype.card_fin]
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_prod]
    have hi0 : Fin k := ⟨0, hk⟩
    calc
      ∏ i : Fin k, (m i : ℝ) < ∏ i : Fin k, (2 * ((q : ℝ) / b i)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ hi0),
          ← Finset.mul_prod_erase _ (fun i ↦ 2 * ((q : ℝ) / b i)) (Finset.mem_univ hi0)]
        refine mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hm_lt hi0) ?_
          (Nat.cast_pos.mpr (hm_pos hi0)).le
          (Finset.prod_pos fun i _ ↦ mul_pos two_pos (div_pos hqR (hb_pos i)))
        gcongr with i _
        exact (hm_lt i).le
      _ = (q : ℝ) := prod_div_rpow_eq hk q hqpos a ha
  let f : Fin q → ((i : Fin k) → Fin (m i)) := fun s i ↦
    let r : ℝ := (((s : ℤ) * d i % (q : ℤ) : ℤ) : ℝ)
    ⟨if b i = q then 0 else ⌊r / b i⌋₊, by
      split_ifs with heq
      · simp only [m, heq, ↓reduceIte]; exact Nat.zero_lt_one
      · simp only [m, heq, ↓reduceIte]
        have hr_lt : r < q := by
          dsimp only [r]
          exact_mod_cast Int.emod_lt_of_pos ((s : ℤ) * d i) (Int.natCast_pos.mpr hqpos)
        have hlt : r / b i < (q : ℝ) / b i := div_lt_div_of_pos_right hr_lt (hb_pos i)
        have hfl_lt : ⌊r / b i⌋₊ ≤ ⌊(q : ℝ) / b i⌋₊ := Nat.floor_mono hlt.le
        omega⟩
  obtain ⟨s₁, s₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hprod_lt
  wlog hlt : (s₁ : ℕ) < (s₂ : ℕ) generalizing s₁ s₂
  · exact this s₂ s₁ hne.symm hfeq.symm
      (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_iff.mpr hne).symm)
  refine ⟨(s₂ : ℕ) - (s₁ : ℕ), Nat.sub_pos_of_lt hlt, by omega,
    fun i ↦ ((s₂ : ℤ) * d i % (q : ℤ)) - ((s₁ : ℤ) * d i % (q : ℤ)), fun i ↦ ⟨?_, ?_⟩⟩
  · push_cast [hlt.le]
    have h1 := Int.mod_modEq ((s₁ : ℤ) * d i) q
    have h2 := Int.mod_modEq ((s₂ : ℤ) * d i) q
    simpa [sub_mul] using (h2.sub h1).symm
  · rw [hAcast]
    change |((((s₂ : ℤ) * d i % (q : ℤ)) - ((s₁ : ℤ) * d i % (q : ℤ)) : ℤ) : ℝ)| ≤ b i
    have hqZ : (0 : ℤ) < q := Int.natCast_pos.mpr hqpos
    have hr1_0 : 0 ≤ (((s₁ : ℤ) * d i % (q : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.emod_nonneg _ hqZ.ne'
    have hr1_q : (((s₁ : ℤ) * d i % (q : ℤ) : ℤ) : ℝ) < q := by
      exact_mod_cast Int.emod_lt_of_pos _ hqZ
    have hr2_0 : 0 ≤ (((s₂ : ℤ) * d i % (q : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.emod_nonneg _ hqZ.ne'
    have hr2_q : (((s₂ : ℤ) * d i % (q : ℤ) : ℤ) : ℝ) < q := by
      exact_mod_cast Int.emod_lt_of_pos _ hqZ
    have hfi := congrArg Fin.val (congrFun hfeq i)
    dsimp only [f] at hfi
    split_ifs at hfi with heq
    · rw [heq]
      push_cast
      rw [abs_le]
      constructor <;> linarith
    · let r₁ : ℝ := (((s₁ : ℤ) * d i % (q : ℤ) : ℤ) : ℝ)
      let r₂ : ℝ := (((s₂ : ℤ) * d i % (q : ℤ) : ℤ) : ℝ)
      have hfl1 : (⌊r₁ / b i⌋₊ : ℝ) ≤ r₁ / b i := Nat.floor_le (div_nonneg hr1_0 (hb_pos i).le)
      have hfl2 : (⌊r₂ / b i⌋₊ : ℝ) ≤ r₂ / b i := Nat.floor_le (div_nonneg hr2_0 (hb_pos i).le)
      have hlt1 : r₁ / b i < (⌊r₁ / b i⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlt2 : r₂ / b i < (⌊r₂ / b i⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hcast : (⌊r₁ / b i⌋₊ : ℝ) = (⌊r₂ / b i⌋₊ : ℝ) := by exact_mod_cast hfi
      have hdiv : |r₂ / b i - r₁ / b i| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have hdiv2 : |r₂ - r₁| / b i ≤ 1 := by
        rw [← abs_of_pos (hb_pos i), ← abs_div]
        simpa [sub_div] using hdiv
      push_cast
      exact (div_le_one (hb_pos i)).mp hdiv2

/-- Counterexample showing Lemma 4 (`lem:nbh`) fails without the threshold bound `bᵢ ≤ q`:
for `q = 5`, `k = 2`, `d = ![1, 1]`, `a = ![25, 1]`, no `0 < T < 5` admits `d'₁ ≡ T [ZMOD 5]` with
`|d'₁| ≤ 2 * (5 / 25) * (25 / 5)^(1/2) = 2 / √5 < 1`. -/
theorem lem_nbh_counterexample :
    ∃ (q k : ℕ) (d : Fin k → ℤ) (a : Fin k → ℕ),
      1 < q ∧ 0 < k ∧ (∀ i, 0 < a i) ∧ (∀ i, IsCoprime (d i) (q : ℤ)) ∧
      ¬ ∃ T : ℕ, 0 < T ∧ T < q ∧ ∃ d' : Fin k → ℤ, ∀ i : Fin k,
        ((T : ℤ) * d i ≡ d' i [ZMOD q]) ∧
        |(d' i : ℝ)| ≤ 2 * ((q : ℝ) / a i) *
          (((∏ j : Fin k, a j : ℕ) : ℝ) / q) ^ (1 / (k : ℝ)) := by
  refine ⟨5, 2, ![1, 1], ![25, 1], by decide, by decide, fun i ↦ by fin_cases i <;> decide,
    fun i ↦ by fin_cases i <;> exact isCoprime_one_left, ?_⟩
  rintro ⟨T, hT0, hTq, d', hd'⟩
  obtain ⟨hmod, hle⟩ := hd' 0
  have hprod : ((∏ j : Fin 2, (![25, 1] : Fin 2 → ℕ) j : ℕ) : ℝ) = 25 := by norm_num
  rw [hprod] at hle
  have hpow : ((25 : ℝ) / 5) ^ (1 / (2 : ℝ)) < 5 / 2 := by
    have h25 : ((25 : ℝ) / 5) = 5 := by norm_num
    rw [h25, ← Real.sqrt_eq_rpow]
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlt1 : |(d' 0 : ℝ)| < 1 := by
    calc
      |(d' 0 : ℝ)| ≤ 2 * ((5 : ℝ) / ((![25, 1] : Fin 2 → ℕ) 0 : ℕ)) *
          ((25 : ℝ) / 5) ^ (1 / (2 : ℝ)) := hle
      _ = (2 / 5 : ℝ) * ((25 : ℝ) / 5) ^ (1 / (2 : ℝ)) := by norm_num
      _ < (2 / 5 : ℝ) * (5 / 2) := by gcongr
      _ = 1 := by norm_num
  have hd0 : d' 0 = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt1)
  rw [hd0, Matrix.cons_val_zero, mul_one] at hmod
  have hdvd : (5 : ℤ) ∣ (T : ℤ) :=
    Int.dvd_of_emod_eq_zero (by simpa [Int.ModEq, Int.zero_emod] using hmod)
  have h5T : (5 : ℤ) ≤ T := Int.le_of_dvd (by omega) hdvd
  omega

/-- A proper `k`-dimensional generalized arithmetic progression in `ℤ` of the form
`{x₀ + ∑_{i=1}^k ℓᵢ xᵢ | 0 ≤ ℓᵢ < Lᵢ}`. -/
structure ProperIntGAP (k : ℕ) where
  /-- Initial shift `x₀` of the generalized arithmetic progression. -/
  base : ℤ
  /-- Component common differences `xᵢ`. -/
  step : Fin k → ℤ
  /-- Component lengths `Lᵢ`. -/
  len : Fin k → ℕ
  /-- Positivity of every component length `Lᵢ > 0`. -/
  len_pos : ∀ i, 0 < len i
  /-- Properness: all `∏ Lᵢ` index tuples yield distinct elements. -/
  proper : ((Finset.univ.pi fun i ↦ Finset.range (len i)).image
    fun ℓ ↦ base + ∑ i : Fin k, (ℓ i (Finset.mem_univ i) : ℤ) * step i).card = ∏ i : Fin k, len i

/-- Membership set of a `ProperIntGAP`. -/
@[expose] def ProperIntGAP.toFinset {k : ℕ} (P : ProperIntGAP k) : Finset ℤ :=
  (Finset.univ.pi fun i ↦ Finset.range (P.len i)).image
    fun ℓ ↦ P.base + ∑ i : Fin k, (ℓ i (Finset.mem_univ i) : ℤ) * P.step i

/-- Homogeneous `c s P` dilation of `P` with centered steps. -/
@[expose] def ProperIntGAP.isHomogeneousTranslateOf {k : ℕ} (Q P : ProperIntGAP k) (scale : ℝ) :
    Prop :=
  (∀ i, Q.step i = P.step i) ∧
  (∃ d : ℤ, d ∣ Q.base ∧ ∀ i, d ∣ P.step i) ∧
  (∀ i, (Q.len i : ℝ) ≥ scale * (P.len i : ℝ))

/-- **Theorem 3.2 (`[CFP]`, Conlon–Fox–Pham)** stated as an explicit hypothesis:
for any `β > 1` and `0 < η < 1`, there exist `c > 0` and `k ≥ 1` such that every dense
subset `A ⊆ [n]` (`|A| = m`, `n ≤ m^β`) and `s ∈ [m^η, c m / log m]` admits `Â ⊆ A`
contained in a proper GAP `P` of dimension `≤ k` whose `s`-subset sums contain a homogeneous
translate of `c s P`. -/
@[expose] def HomogeneousAPBuildHyp : Prop :=
  ∀ (β η : ℝ), 1 < β → 0 < η → η < 1 →
    ∃ (c : ℝ) (k : ℕ), 0 < c ∧ 0 < k ∧
      ∀ (n : ℕ) (A : Finset ℤ) (s : ℕ),
        (∀ a ∈ A, 1 ≤ a ∧ a ≤ (n : ℤ)) →
        (n : ℝ) ≤ (A.card : ℝ) ^ β →
        ((A.card : ℝ) ^ η ≤ (s : ℝ) ∧ (s : ℝ) ≤ c * A.card / Real.log A.card) →
        ∃ (Ahat : Finset ℤ) (d : ℕ) (P : ProperIntGAP d),
          d ≤ k ∧ Ahat ⊆ A ∧
          ((A.card : ℝ) - c⁻¹ * s * Real.log A.card ≤ Ahat.card) ∧
          (∀ a ∈ insert 0 Ahat, a ∈ P.toFinset) ∧
          ∃ (A' : Finset ℤ) (Q : ProperIntGAP d),
            A' ⊆ Ahat ∧ A'.card ≤ s ∧
            Q.isHomogeneousTranslateOf P (c * s) ∧
            ∀ z ∈ Q.toFinset, z ∈ subsetSumsUpTo s A'

/-- **Wigert divisor bound** specialized from `PaperLib.Nat.card_divisors_le_exp_global`:
there exists `C > 0` such that for every `q ≥ 3` and `1 ≤ m ≤ q^2`, the number of divisors
`τ(m)` is at most `exp (C * log q / log (log q))`. -/
theorem card_divisors_le_of_le_sq :
    ∃ C > (0 : ℝ), ∀ {q m : ℕ}, 3 ≤ q → 1 ≤ m → m ≤ q ^ 2 →
      (m.divisors.card : ℝ) ≤ Real.exp (C * Real.log q / Real.log (Real.log q)) := by
  refine ⟨2 * max 1 PaperLib.Nat.wigertGlobalConst, by positivity, ?_⟩
  intro q m hq hm1 hm2
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlogq : Real.log 3 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have hllq : 0 < Real.log (Real.log q) := Real.log_pos (lt_of_lt_of_le hlog3 hlogq)
  have hll_le : Real.log (Real.log q) ≤ Real.log q := by
    have hq_pos : 0 < Real.log q := lt_trans (by norm_num) (lt_of_lt_of_le hlog3 hlogq)
    linarith [Real.log_le_sub_one_of_pos hq_pos]
  have hge1 : 1 ≤ Real.log q / Real.log (Real.log q) := (one_le_div hllq).mpr hll_le
  have hC1 : (1 : ℝ) ≤ max 1 PaperLib.Nat.wigertGlobalConst := le_max_left _ _
  have hCW : PaperLib.Nat.wigertGlobalConst ≤ max 1 PaperLib.Nat.wigertGlobalConst :=
    le_max_right _ _
  by_cases hm16 : m < 16
  · have hcard : (m.divisors.card : ℝ) ≤ 6 := by
      have : m.divisors.card ≤ 6 := by interval_cases m <;> decide
      exact_mod_cast this
    have hexp : (6 : ℝ) ≤ Real.exp
        (2 * max 1 PaperLib.Nat.wigertGlobalConst * Real.log q / Real.log (Real.log q)) := by
      calc
        (6 : ℝ) ≤ Real.exp 2 := by
          have : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        _ ≤ Real.exp (2 * max 1 PaperLib.Nat.wigertGlobalConst *
            (Real.log q / Real.log (Real.log q))) := by
          gcongr
          nlinarith
        _ = Real.exp (2 * max 1 PaperLib.Nat.wigertGlobalConst *
            Real.log q / Real.log (Real.log q)) := by ring_nf
    exact le_trans hcard hexp
  · have hm_ge16 : 16 ≤ m := by omega
    have hw := PaperLib.Nat.card_divisors_le_exp_global (x := m) (by omega)
    refine hw.trans (Real.exp_le_exp.mpr ?_)
    have hlogm_le : Real.log m ≤ 2 * Real.log q := by
      have hm_le : (m : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hm2
      calc
        Real.log m ≤ Real.log ((q : ℝ) ^ 2) := Real.log_le_log (by positivity) hm_le
        _ = 2 * Real.log q := by rw [Real.log_pow]; norm_num
    by_cases hmq : m ≤ q
    · have hlog16 : Real.exp 1 < Real.log 16 := by
        have h24 : (16 : ℝ) = 2 ^ 4 := by norm_num
        have hlt : Real.exp 1 < 4 * Real.log 2 := by
          have := Real.log_two_gt_d9
          linarith [Real.exp_one_lt_d9]
        calc
          Real.exp 1 < 4 * Real.log 2 := hlt
          _ = Real.log (2 ^ 4) := by rw [Real.log_pow]; norm_num
          _ = Real.log 16 := by rw [← h24]
      have hlogm_gt_e : Real.exp 1 < Real.log m :=
        lt_of_lt_of_le hlog16 (Real.log_le_log (by norm_num) (by exact_mod_cast hm_ge16))
      have hlogm_pos : 0 < Real.log m := lt_trans (Real.exp_pos 1) hlogm_gt_e
      have hlogq_pos : 0 < Real.log q := lt_trans (by norm_num) (lt_of_lt_of_le hlog3 hlogq)
      have hlogmq : Real.log m ≤ Real.log q :=
        Real.log_le_log (by positivity) (by exact_mod_cast hmq)
      have hllm_ge1 : 1 ≤ Real.log (Real.log m) := by
        rw [← Real.exp_le_exp, Real.exp_log hlogm_pos]
        exact hlogm_gt_e.le
      have hdiff : Real.log (Real.log q) - Real.log (Real.log m) =
          Real.log (Real.log q / Real.log m) := by
        rw [Real.log_div hlogq_pos.ne' hlogm_pos.ne']
      have hlog_div_le : Real.log (Real.log q / Real.log m) ≤ Real.log q / Real.log m - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hlogq_pos hlogm_pos)
      have hcross : Real.log m * Real.log (Real.log q) ≤ Real.log q * Real.log (Real.log m) := by
        have h1 : Real.log (Real.log q) ≤
            Real.log (Real.log m) + (Real.log q / Real.log m - 1) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hlogm_pos.le
        have h3 : Real.log m * (Real.log q / Real.log m - 1) = Real.log q - Real.log m := by
          field_simp [hlogm_pos.ne']
        have h4 : Real.log m * Real.log (Real.log m) + (Real.log q - Real.log m) ≤
            Real.log q * Real.log (Real.log m) := by nlinarith
        linarith
      have hmono : Real.log m / Real.log (Real.log m) ≤ Real.log q / Real.log (Real.log q) :=
        (div_le_div_iff₀ (by linarith) hllq).mpr hcross
      have hnonneg : 0 ≤ Real.log m / Real.log (Real.log m) :=
        div_nonneg hlogm_pos.le (by linarith)
      calc
        PaperLib.Nat.wigertGlobalConst * Real.log m / Real.log (Real.log m)
          = PaperLib.Nat.wigertGlobalConst * (Real.log m / Real.log (Real.log m)) := by ring
        _ ≤ (2 * max 1 PaperLib.Nat.wigertGlobalConst) * (Real.log q / Real.log (Real.log q)) := by
          gcongr
          linarith
        _ = 2 * max 1 PaperLib.Nat.wigertGlobalConst * Real.log q / Real.log (Real.log q) := by ring
    · have hqm : q < m := Nat.lt_of_not_le hmq
      have hlog_qm : Real.log q ≤ Real.log m :=
        Real.log_le_log (by positivity) (by exact_mod_cast hqm.le)
      have hll_qm : Real.log (Real.log q) ≤ Real.log (Real.log m) :=
        Real.log_le_log (lt_trans (by norm_num) (lt_of_lt_of_le hlog3 hlogq)) hlog_qm
      calc
        PaperLib.Nat.wigertGlobalConst * Real.log m / Real.log (Real.log m)
          ≤ max 1 PaperLib.Nat.wigertGlobalConst * (2 * Real.log q) / Real.log (Real.log q) := by
            gcongr
        _ = 2 * max 1 PaperLib.Nat.wigertGlobalConst * Real.log q / Real.log (Real.log q) := by ring

/-- **Claim 1 (`eq:sol-count`)**, uniform-constant version:
there exists an absolute constant `C > 0` such that for all `q ≥ 3`, `0 < T < q` with
`Nat.Coprime T q`, `I ⊆ [1, B_I]`, and `J ⊆ [0, q)` satisfying the modular-inverse and
symmetric-representative hypotheses with `B_I * B_J ≤ q ^ 2`, we have
`J.card ≤ (2 * ⌊B_I * B_J / q⌋₊ + 2) * exp (C * log q / log (log q))`. -/
theorem claim_sol_count_uniform :
    ∃ C > (0 : ℝ), ∀ {q T : ℕ}, 3 ≤ q → 0 < T → T < q → Nat.Coprime T q →
      ∀ {B_I B_J : ℝ}, 0 ≤ B_I → B_I * B_J ≤ (q : ℝ) ^ 2 →
      ∀ {I : Finset ℕ}, (∀ i ∈ I, 1 ≤ i) → (∀ i ∈ I, (i : ℝ) ≤ B_I) →
      ∀ {J : Finset ℤ}, (∀ j₀ ∈ J, 0 ≤ j₀ ∧ j₀ < q) →
        (∀ j₀ ∈ J, ∃ i ∈ I, ((i : ℤ) * j₀ ≡ 1 [ZMOD q])) →
        (∀ j₀ ∈ J, |(symmRep q (T * j₀) : ℝ)| ≤ B_J) →
        (J.card : ℝ) ≤
          ((2 * ⌊B_I * B_J / q⌋₊ + 2 : ℕ) : ℝ) *
            Real.exp (C * Real.log q / Real.log (Real.log q)) := by
  classical
  obtain ⟨C, hC, hWig⟩ := card_divisors_le_of_le_sq
  refine ⟨C, hC, fun {q T} hq hT0 hTq hcop {B_I B_J} hBI hbound_sq {I} hI_pos hI_le {J}
      hJ_range hJ_inv hJ_rep ↦ ?_⟩
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  let M : ℕ := ⌊B_I * B_J / q⌋₊
  let xRange : Finset ℤ := Finset.Icc (-(M : ℤ) - 1) (M : ℤ)
  have hxRange_card : xRange.card = 2 * M + 2 := by
    simp only [xRange, Int.card_Icc]
    omega
  let xRangeGood : Finset ℤ :=
    xRange.filter fun x ↦ ((q : ℤ) * x + T).natAbs ≤ q ^ 2
  have hxRangeGood_card : xRangeGood.card ≤ 2 * M + 2 := by
    calc
      xRangeGood.card ≤ xRange.card := Finset.card_filter_le _ _
      _ = 2 * M + 2 := hxRange_card
  let target : Finset (Σ _ : ℤ, ℕ) :=
    xRangeGood.sigma fun x ↦ ((q : ℤ) * x + T).natAbs.divisors
  -- Map each `j₀ ∈ J` to `(x, i)` where `i * symmRep q (T * j₀) = q * x + T`.
  have hJ_exists : ∀ j₀ ∈ J, ∃ p ∈ target,
      ∃ i : ℕ, p.2 = i ∧ i ∈ I ∧
        (i : ℤ) * symmRep q ((T : ℤ) * j₀) = (q : ℤ) * p.1 + T := by
    intro j₀ hj₀
    obtain ⟨i, hiI, hinv⟩ := hJ_inv j₀ hj₀
    have hmod_sym : symmRep q ((T : ℤ) * j₀) ≡ (T : ℤ) * j₀ [ZMOD q] := symmRep_modEq q _
    have hprod_mod : (i : ℤ) * symmRep q ((T : ℤ) * j₀) ≡ (T : ℤ) [ZMOD q] := by
      calc
        (i : ℤ) * symmRep q ((T : ℤ) * j₀)
          ≡ (i : ℤ) * ((T : ℤ) * j₀) [ZMOD q] := Int.ModEq.mul_left _ hmod_sym
        _ = (T : ℤ) * ((i : ℤ) * j₀) := by ring
        _ ≡ (T : ℤ) * 1 [ZMOD q] := Int.ModEq.mul_left _ hinv
        _ = T := mul_one _
    rcases Int.modEq_iff_dvd.mp hprod_mod.symm with ⟨x, hx⟩
    have hx_eq : (i : ℤ) * symmRep q ((T : ℤ) * j₀) = (q : ℤ) * x + T := by linarith
    have hprod_abs : |((i : ℤ) * symmRep q ((T : ℤ) * j₀) : ℝ)| ≤ B_I * B_J := by
      have hi1 : (0 : ℝ) ≤ ((i : ℤ) : ℝ) := by positivity
      have hi2 : ((i : ℤ) : ℝ) ≤ B_I := by exact_mod_cast hI_le i hiI
      have hj2 : |(symmRep q ((T : ℤ) * j₀) : ℝ)| ≤ B_J := hJ_rep j₀ hj₀
      rw [abs_mul, abs_of_nonneg hi1]
      exact mul_le_mul hi2 hj2 (abs_nonneg _) hBI
    have h1 : |((q : ℤ) * x + T : ℝ)| ≤ B_I * B_J := by
      have hcast : ((i : ℤ) * symmRep q ((T : ℤ) * j₀) : ℝ) = ((q : ℤ) * x + T : ℝ) := by
        exact_mod_cast hx_eq
      rwa [← hcast]
    have hx_mem : x ∈ xRange := by
      rw [Finset.mem_Icc]
      have habs := abs_le.mp h1
      constructor
      · have hneg : -(B_I * B_J) ≤ (q : ℝ) * x + T := habs.1
        have hlt : ((-(M : ℝ) - 1) - 1) * q < (q : ℝ) * x := by
          have hM : B_I * B_J / q < (M : ℝ) + 1 := Nat.lt_floor_add_one _
          have hBM : B_I * B_J < ((M : ℝ) + 1) * q := (div_lt_iff₀ hqR).mp hM
          have hTqR : (T : ℝ) < q := by exact_mod_cast hTq
          linarith
        have hltZ : -(M : ℤ) - 2 < x := by
          have : ((-(M : ℝ) - 2) : ℝ) < x := by
            have := lt_of_mul_lt_mul_right (by linarith : (-(M : ℝ) - 2) * q < x * q) hqR.le
            exact this
          exact_mod_cast this
        omega
      · have hpos : (q : ℝ) * x + T ≤ B_I * B_J := habs.2
        have hlt : (q : ℝ) * x < ((M : ℝ) + 1) * q := by
          have hM : B_I * B_J / q < (M : ℝ) + 1 := Nat.lt_floor_add_one _
          have hBM : B_I * B_J < ((M : ℝ) + 1) * q := (div_lt_iff₀ hqR).mp hM
          have hT0R : (0 : ℝ) < T := by exact_mod_cast hT0
          linarith
        have hltZ : x < (M : ℤ) + 1 := by
          have : (x : ℝ) < (M : ℝ) + 1 :=
            lt_of_mul_lt_mul_right (by linarith : (x : ℝ) * q < ((M : ℝ) + 1) * q) hqR.le
          exact_mod_cast this
        omega
    have hnz : (q : ℤ) * x + T ≠ 0 := by
      intro h0
      have hdvd : (q : ℤ) ∣ (T : ℤ) := ⟨-x, by linarith⟩
      have hqle : (q : ℤ) ≤ T := Int.le_of_dvd (by omega) hdvd
      omega
    have hidvd : i ∣ ((q : ℤ) * x + T).natAbs := by
      have hdvdZ : (i : ℤ) ∣ (q : ℤ) * x + T := ⟨symmRep q ((T : ℤ) * j₀), hx_eq.symm⟩
      exact Int.natCast_dvd.mp (by simpa using hdvdZ)
    have hx_good : x ∈ xRangeGood := by
      refine Finset.mem_filter.mpr ⟨hx_mem, ?_⟩
      have hleR : (((((q : ℤ) * x + T).natAbs : ℕ) : ℝ)) ≤ (q : ℝ) ^ 2 := by
        have hEq : (((((q : ℤ) * x + T).natAbs : ℕ) : ℝ)) = |((q : ℤ) * x + T : ℝ)| := by
          rcases le_total 0 ((q : ℤ) * x + T) with h | h
          · rw [abs_of_nonneg (by exact_mod_cast h)]
            have hZ : (((((q : ℤ) * x + T).natAbs : ℕ) : ℤ)) = (q : ℤ) * x + T := by omega
            calc
              (((((q : ℤ) * x + T).natAbs : ℕ) : ℝ))
                = ((((((q : ℤ) * x + T).natAbs : ℕ) : ℤ) : ℝ)) := (Int.cast_natCast _).symm
              _ = (((q : ℤ) * x + T : ℤ) : ℝ) := congrArg Int.cast hZ
              _ = ((q : ℝ) * x + T : ℝ) := by push_cast; rfl
          · rw [abs_of_nonpos (by exact_mod_cast h)]
            have hZ : (((((q : ℤ) * x + T).natAbs : ℕ) : ℤ)) = -((q : ℤ) * x + T) := by omega
            calc
              (((((q : ℤ) * x + T).natAbs : ℕ) : ℝ))
                = ((((((q : ℤ) * x + T).natAbs : ℕ) : ℤ) : ℝ)) := (Int.cast_natCast _).symm
              _ = ((-((q : ℤ) * x + T) : ℤ) : ℝ) := congrArg Int.cast hZ
              _ = -((q : ℝ) * x + T : ℝ) := by push_cast; rfl
        calc
          (((((q : ℤ) * x + T).natAbs : ℕ) : ℝ)) = |((q : ℤ) * x + T : ℝ)| := hEq
          _ ≤ B_I * B_J := h1
          _ ≤ (q : ℝ) ^ 2 := hbound_sq
      exact_mod_cast hleR
    refine ⟨⟨x, i⟩, Finset.mem_sigma.mpr ⟨hx_good, Nat.mem_divisors.mpr ⟨hidvd, ?_⟩⟩,
      i, rfl, hiI, hx_eq⟩
    exact Int.natAbs_ne_zero.mpr hnz
  -- Build an injection `J → target`.
  let f : J → target := fun j₀ ↦ ⟨(hJ_exists j₀.1 j₀.2).choose, (hJ_exists j₀.1 j₀.2).choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hfeq
    have hs₁ := (hJ_exists j₁.1 j₁.2).choose_spec.2
    have hs₂ := (hJ_exists j₂.1 j₂.2).choose_spec.2
    rcases hs₁ with ⟨i₁, hi₁_eq, hi₁I, hmul₁⟩
    rcases hs₂ with ⟨i₂, hi₂_eq, hi₂I, hmul₂⟩
    have hpeq : (hJ_exists j₁.1 j₁.2).choose = (hJ_exists j₂.1 j₂.2).choose :=
      congrArg Subtype.val hfeq
    have hx_eq : (hJ_exists j₁.1 j₁.2).choose.1 = (hJ_exists j₂.1 j₂.2).choose.1 :=
      congrArg Sigma.fst hpeq
    have hi_eq : i₁ = i₂ := by
      rw [← hi₁_eq, ← hi₂_eq]
      exact congrArg Sigma.snd hpeq
    subst hi_eq
    have hmul_eq : (i₁ : ℤ) * symmRep q ((T : ℤ) * j₁.1) =
        (i₁ : ℤ) * symmRep q ((T : ℤ) * j₂.1) := by
      rw [hmul₁, hmul₂, hx_eq]
    have hi1_pos : (i₁ : ℤ) ≠ 0 := by
      have := hI_pos i₁ hi₁I
      omega
    have hsym_eq : symmRep q ((T : ℤ) * j₁.1) = symmRep q ((T : ℤ) * j₂.1) :=
      mul_left_cancel₀ hi1_pos hmul_eq
    have hmod_T : (T : ℤ) * j₁.1 ≡ (T : ℤ) * j₂.1 [ZMOD q] := by
      calc
        (T : ℤ) * j₁.1 ≡ symmRep q ((T : ℤ) * j₁.1) [ZMOD q] := (symmRep_modEq q _).symm
        _ = symmRep q ((T : ℤ) * j₂.1) := hsym_eq
        _ ≡ (T : ℤ) * j₂.1 [ZMOD q] := symmRep_modEq q _
    have hmod_j : j₁.1 ≡ j₂.1 [ZMOD q] := by
      have hdvd : (q : ℤ) ∣ (T : ℤ) * (j₂.1 - j₁.1) := by
        have h := Int.modEq_iff_dvd.mp hmod_T
        convert h using 1
        ring
      have hcopZ : IsCoprime (q : ℤ) (T : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast hcop.symm.gcd_eq_one)
      exact Int.modEq_iff_dvd.mpr (hcopZ.dvd_of_dvd_mul_left hdvd)
    have hj₁ := hJ_range j₁.1 j₁.2
    have hj₂ := hJ_range j₂.1 j₂.2
    have hmod_eq : j₁.1 % q = j₂.1 % q := hmod_j
    rw [Int.emod_eq_of_lt hj₁.1 hj₁.2, Int.emod_eq_of_lt hj₂.1 hj₂.2] at hmod_eq
    exact Subtype.ext hmod_eq
  have hcard_le : J.card ≤ target.card := by
    have h := Fintype.card_le_of_injective f hf_inj
    simpa using h
  have htarget_le : (target.card : ℝ) ≤
      (xRangeGood.card : ℝ) * Real.exp (C * Real.log q / Real.log (Real.log q)) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    calc
      ∑ x ∈ xRangeGood, (((((q : ℤ) * x + T).natAbs).divisors.card : ℕ) : ℝ)
        ≤ ∑ _x ∈ xRangeGood, Real.exp (C * Real.log q / Real.log (Real.log q)) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hnz : (q : ℤ) * x + T ≠ 0 := by
            intro h0
            have hdvd : (q : ℤ) ∣ (T : ℤ) := ⟨-x, by linarith⟩
            have hqle : (q : ℤ) ≤ T := Int.le_of_dvd (by omega) hdvd
            omega
          have hm1 : 1 ≤ ((q : ℤ) * x + T).natAbs := Nat.one_le_iff_ne_zero.mpr
            (Int.natAbs_ne_zero.mpr hnz)
          have hm2 : ((q : ℤ) * x + T).natAbs ≤ q ^ 2 := (Finset.mem_filter.mp hx).2
          exact hWig hq hm1 hm2
      _ = (xRangeGood.card : ℝ) * Real.exp (C * Real.log q / Real.log (Real.log q)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc
    (J.card : ℝ) ≤ target.card := by exact_mod_cast hcard_le
    _ ≤ (xRangeGood.card : ℝ) * Real.exp (C * Real.log q / Real.log (Real.log q)) := htarget_le
    _ ≤ ((2 * M + 2 : ℕ) : ℝ) * Real.exp (C * Real.log q / Real.log (Real.log q)) := by
        gcongr

/-- **Claim 1 (`eq:sol-count`)**, modular solution-count bound:
Suppose `q ≥ 3`, `0 < T < q` with `Nat.Coprime T q`, `I ⊆ [1, B_I]`, `J ⊆ [0, q)` such that every
`j₀ ∈ J` has an inverse `i ∈ I` (`(i : ℤ) * j₀ ≡ 1 [ZMOD q]`) and satisfies
`|symmRep q (T * j₀)| ≤ B_J`. Let `M = ⌊(B_I * B_J : ℝ) / q⌋₊`. If `B_I * B_J ≤ q ^ 2`, then
`J.card ≤ (2 * M + 2) * exp (C * log q / log (log q))`. -/
theorem claim_sol_count {q T : ℕ} (hq : 3 ≤ q) (hT0 : 0 < T) (hTq : T < q)
    (hcop : Nat.Coprime T q) {B_I B_J : ℝ} (hBI : 0 ≤ B_I)
    (hbound_sq : B_I * B_J ≤ (q : ℝ) ^ 2)
    {I : Finset ℕ} (hI_pos : ∀ i ∈ I, 1 ≤ i) (hI_le : ∀ i ∈ I, (i : ℝ) ≤ B_I)
    {J : Finset ℤ} (hJ_range : ∀ j₀ ∈ J, 0 ≤ j₀ ∧ j₀ < q)
    (hJ_inv : ∀ j₀ ∈ J, ∃ i ∈ I, ((i : ℤ) * j₀ ≡ 1 [ZMOD q]))
    (hJ_rep : ∀ j₀ ∈ J, |(symmRep q (T * j₀) : ℝ)| ≤ B_J) :
    ∃ C > (0 : ℝ),
      (J.card : ℝ) ≤
        ((2 * ⌊B_I * B_J / q⌋₊ + 2 : ℕ) : ℝ) *
          Real.exp (C * Real.log q / Real.log (Real.log q)) := by
  obtain ⟨C, hC, h⟩ := claim_sol_count_uniform
  exact ⟨C, hC, h hq hT0 hTq hcop hBI hbound_sq hI_pos hI_le hJ_range hJ_inv hJ_rep⟩

end Papers.arxiv_2404_16016
