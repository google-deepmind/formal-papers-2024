module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Purevdorj Tuvaandorj, "A Combinatorial
   Central Limit Theorem for Stratified Randomization", arXiv:2402.14764,
   https://arxiv.org/abs/2402.14764. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2402_14764.ImbensRosenbaumIV
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Counterexamples for Source Statement Discrepancies

This module formalizes three explicit counterexamples on genuine real-valued carriers under
standard Lean axioms for statement discrepancies in the source preprint:

1. **Unbounded higher moments under a pointwise finiteness condition**: With a single stratum
   of size `n ≥ 2` and `δ = 1`, taking `b i = (-1 : ℝ) ^ i` and
   `c n i = ± (n : ℝ) ^ (1 / 2)` on `i ∈ {0, 1}` (and `0` otherwise) satisfies the uniform
   fifth-moment bound `n⁻¹ ∑ |b i| ^ 5 < 2`, uniform stratum covariance lower bound
   `singleStratumCov (2 * m) = 4 * m / (2 * m - 1) > 2`, and pointwise finiteness of
   `n⁻¹ ∑ |c n i| ^ 5` for every `n`, yet `n⁻¹ ∑ |c n i| ^ 5 = 2 * n ^ (3 / 2) → ∞` as `n → ∞`
   and the Lyapunov upper bound equals `√2 * n ^ (1 / 2)` rather than converging to `0`.
2. **Unregularized Lebesgue integral versus grid Riemann sum**: For `m ≥ 2` and `δ = 1`, the
   single-point spike score `spikeScore m x` supported at `1 / (m + 1)` has zero Lebesgue
   integral `∫ x in 0..1, |spikeScore m x| ^ 3 = 0 < 1`, yet its grid Riemann sum equals
   `(m + 1) ^ 2 > 0` and its discrete third moment `(m : ℝ)⁻¹ ∑ |spikeScore m (i / (m + 1))| ^ 3`
   diverges to `+∞` as `m → ∞`.
3. **Unscaled versus scaled variance lower bound in Proposition 4.1**: With a single stratum of
   size `n = 2 * (m + 1)`, taking `q_{1,0} = 1`, `q_{1,1} = -1`, `q_{1,i} = 0` (`i ≥ 2`), and
   `ρ_{1,j} = (-1)^j` satisfies `(n - S) → ∞`, both moment conditions (a) and (b), and
   `σ^2 = 4(m + 1)/(2m + 1) > 2`, yet `n⁻¹ σ^2 = 2/(2m + 1) → 0` and the standardized statistic
   assigns probability `0` to `(0, 1]` for every `m ≥ 1`, failing to converge to `𝒩(0, 1)`.
-/

@[expose] public section

namespace Papers.arxiv_2402_14764

open scoped BigOperators
open Filter MeasureTheory

/-! ### Counterexample 1: Unbounded fifth moment -/

/-- Alternating unit sequence `i ↦ (-1 : ℝ) ^ i` used as the uniformly bounded factor `b`. -/
def counterexampleB (i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i

/-- Two-point spike array `c n` supported at indices `0` and `1` with amplitude `n ^ (1 / 2)`. -/
noncomputable def counterexampleC (n i : ℕ) : ℝ :=
  if i = 0 then (n : ℝ) ^ ((1 : ℝ) / 2)
  else if i = 1 then -((n : ℝ) ^ ((1 : ℝ) / 2))
  else 0

/-- Lyapunov fifth-moment upper bound expression for a single stratum of size `n` and `δ = 1`. -/
noncomputable def lyapunovFifthMomentBound (n : ℕ) : ℝ :=
  (n : ℝ) ^ ((-5 : ℝ) / 4) *
    (∑ i : Fin n, |counterexampleB i| ^ (5 : ℝ)) ^ ((1 : ℝ) / 2) *
    (∑ i : Fin n, |counterexampleC n i| ^ (5 : ℝ)) ^ ((1 : ℝ) / 2)

/-- Single-stratum sample covariance expression `Σ_n` for `counterexampleB` and
`counterexampleC n`. -/
noncomputable def singleStratumCov (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ((n : ℝ) - 1)⁻¹ *
    (∑ i : Fin n, (counterexampleB i - (n : ℝ)⁻¹ * ∑ j : Fin n, counterexampleB j) ^ 2) *
    (∑ i : Fin n, (counterexampleC n i - (n : ℝ)⁻¹ * ∑ j : Fin n, counterexampleC n j) ^ 2)

/-- Each entry of `counterexampleB` has fifth absolute power equal to `1`. -/
lemma counterexampleB_abs_rpow_five (i : ℕ) : |counterexampleB i| ^ (5 : ℝ) = 1 := by
  have habs : |counterexampleB i| = 1 := by
    simp [counterexampleB, abs_pow]
  rw [habs, Real.one_rpow]

/-- The empirical fifth moment of `counterexampleB` on `Fin n` equals `1` for every `n ≥ 1`. -/
lemma counterexampleB_mean_fifth_moment {n : ℕ} (hn : 0 < n) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, |counterexampleB i| ^ (5 : ℝ) = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp_rw [counterexampleB_abs_rpow_five]
  simp [hn_ne]

/-- Over an even sample size `2 * m`, the entries of `counterexampleB` sum to zero. -/
lemma counterexampleB_sum_even (m : ℕ) :
    ∑ i : Fin (2 * m), counterexampleB i = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsum :
        ∑ i : Fin (2 * (m + 1)), counterexampleB i =
          ∑ i : Fin (2 * m + 2), counterexampleB i := by
      refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun a b _ _ h => Fin.ext (Fin.mk.inj h)) ?_ (fun _ _ => rfl)
      intro b _
      exact ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [hsum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    simp only [counterexampleB, pow_add, pow_one]
    ring

private lemma sum_fin_eq_zero_one {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ)
    (hf : ∀ i : Fin n, (i : ℕ) ≠ 0 → (i : ℕ) ≠ 1 → f i = 0) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h => by
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  congr 1
  rw [Finset.sum_eq_single i1]
  · intro b hb_mem hb1
    have hb0 : b ≠ i0 := (Finset.mem_erase.mp hb_mem).1
    exact hf b (fun h => hb0 (Fin.ext h)) (fun h => hb1 (Fin.ext h))
  · intro hnot
    exact absurd (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩) hnot

/-- For `n ≥ 2`, the entries of `counterexampleC n` on `Fin n` sum to zero. -/
lemma counterexampleC_sum_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ i : Fin n, counterexampleC n i = 0 := by
  rw [sum_fin_eq_zero_one hn _ (fun b hb0 hb1 => by simp [counterexampleC, hb0, hb1])]
  simp [counterexampleC]

/-- For `n ≥ 2`, the sum of fifth absolute powers of `counterexampleC n` on `Fin n` is
`2 * (n : ℝ) ^ (5 / 2)`. -/
lemma counterexampleC_sum_fifth_moment {n : ℕ} (hn : 2 ≤ n) :
    ∑ i : Fin n, |counterexampleC n i| ^ (5 : ℝ) = 2 * (n : ℝ) ^ ((5 : ℝ) / 2) := by
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [sum_fin_eq_zero_one hn _ (fun b hb0 hb1 => by simp [counterexampleC, hb0, hb1])]
  have hpow : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ (5 : ℝ) = (n : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_mul hn_nonneg]
    norm_num
  simp only [counterexampleC, ↓reduceIte, one_ne_zero, abs_neg,
    abs_of_nonneg (Real.rpow_nonneg hn_nonneg _), hpow]
  ring

/-- For `n ≥ 2`, the empirical fifth moment of `counterexampleC n` equals
`2 * (n : ℝ) ^ (3 / 2)`. -/
lemma counterexampleC_mean_fifth_moment {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, |counterexampleC n i| ^ (5 : ℝ) = 2 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [counterexampleC_sum_fifth_moment hn]
  have hpow : (n : ℝ)⁻¹ * (n : ℝ) ^ ((5 : ℝ) / 2) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
    norm_num
  calc
    (n : ℝ)⁻¹ * (2 * (n : ℝ) ^ ((5 : ℝ) / 2)) =
        2 * ((n : ℝ)⁻¹ * (n : ℝ) ^ ((5 : ℝ) / 2)) := by ring
    _ = 2 * (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [hpow]

/-- For every `n ≥ 2`, the Lyapunov fifth-moment bound equals `√2 * n ^ (1 / 2)` rather than
tending to `0`. -/
lemma lyapunovFifthMomentBound_eq {n : ℕ} (hn : 2 ≤ n) :
    lyapunovFifthMomentBound n = Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := hn_pos.le
  have hb_sum : ∑ i : Fin n, |counterexampleB i| ^ (5 : ℝ) = (n : ℝ) := by
    simp_rw [counterexampleB_abs_rpow_five]
    simp
  rw [lyapunovFifthMomentBound, hb_sum, counterexampleC_sum_fifth_moment hn]
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_nonneg _)]
  rw [← Real.rpow_mul hn_nonneg]
  have hexp1 : ((5 : ℝ) / 2) * ((1 : ℝ) / 2) = (5 : ℝ) / 4 := by norm_num
  rw [hexp1, Real.sqrt_eq_rpow]
  calc
    (n : ℝ) ^ ((-5 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 2) *
        ((2 : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((5 : ℝ) / 4)) =
        (2 : ℝ) ^ ((1 : ℝ) / 2) *
          ((n : ℝ) ^ ((-5 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((5 : ℝ) / 4)) := by
      ring
    _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (((-5 : ℝ) / 4) + (1 : ℝ) / 2 + (5 : ℝ) / 4) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      norm_num

/-- For every even sample size `2 * m ≥ 2`, the single-stratum covariance `singleStratumCov (2 * m)`
is uniformly bounded below by `2` (explicitly, `4 * m / (2 * m - 1) > 2`). -/
lemma two_lt_singleStratumCov_of_even {m : ℕ} (hm : 1 ≤ m) :
    2 < singleStratumCov (2 * m) := by
  have hn2 : 2 ≤ 2 * m := by omega
  have hn_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_nonneg : (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := hn_pos.le
  have hn1_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr hn2
    linarith
  have hb_mean : ((2 * m : ℕ) : ℝ)⁻¹ * ∑ j : Fin (2 * m), counterexampleB j = 0 := by
    rw [counterexampleB_sum_even, mul_zero]
  have hc_mean : ((2 * m : ℕ) : ℝ)⁻¹ * ∑ j : Fin (2 * m), counterexampleC (2 * m) j = 0 := by
    rw [counterexampleC_sum_eq_zero hn2, mul_zero]
  have hb_ss :
      ∑ i : Fin (2 * m),
        (counterexampleB i - ((2 * m : ℕ) : ℝ)⁻¹ * ∑ j : Fin (2 * m), counterexampleB j) ^ 2 =
        ((2 * m : ℕ) : ℝ) := by
    have hsq : ∀ i : Fin (2 * m),
        (counterexampleB i - ((2 * m : ℕ) : ℝ)⁻¹ * ∑ j : Fin (2 * m), counterexampleB j) ^ 2 =
          1 := by
      intro i
      rw [hb_mean, sub_zero, counterexampleB, ← pow_mul, mul_comm, pow_mul]
      norm_num
    simp_rw [hsq]
    simp
  have hc_ss :
      ∑ i : Fin (2 * m),
        (counterexampleC (2 * m) i -
          ((2 * m : ℕ) : ℝ)⁻¹ * ∑ j : Fin (2 * m), counterexampleC (2 * m) j) ^ 2 =
        2 * ((2 * m : ℕ) : ℝ) := by
    simp only [hc_mean, sub_zero]
    rw [sum_fin_eq_zero_one hn2 _ (fun b hb0 hb1 => by simp [counterexampleC, hb0, hb1])]
    have hsq : (((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = ((2 * m : ℕ) : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hn_nonneg]
    simp only [counterexampleC, ↓reduceIte, one_ne_zero, neg_sq, hsq]
    ring
  unfold singleStratumCov
  rw [hb_ss, hc_ss]
  have hval : ((2 * m : ℕ) : ℝ)⁻¹ * (((2 * m : ℕ) : ℝ) - 1)⁻¹ * ((2 * m : ℕ) : ℝ) *
      (2 * ((2 * m : ℕ) : ℝ)) = 2 * ((2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - 1) := by
    field_simp [hn_pos.ne', hn1_pos.ne']
  rw [hval, lt_div_iff₀ hn1_pos]
  linarith

/-- For every even sample size `2 * m ≥ 2`, the single-stratum covariance `singleStratumCov (2 * m)`
is strictly positive. -/
lemma singleStratumCov_pos_of_even {m : ℕ} (hm : 1 ≤ m) :
    0 < singleStratumCov (2 * m) := by
  linarith [two_lt_singleStratumCov_of_even hm]

/-- Counterexample showing that pointwise finiteness of the `(4 + δ)`-moment of `c` without a
uniform upper bound does not prevent the `(4 + δ)`-moment from diverging to `+∞` or keep the
Lyapunov upper bound from diverging to `+∞`, even under the uniform covariance lower bound
`2 < singleStratumCov (2 * m)`. -/
theorem exists_unbounded_fifth_moment_counterexample :
    ∃ (b : ℕ → ℝ) (c : ℕ → ℕ → ℝ),
      (∀ n : ℕ, 2 ≤ n → (n : ℝ)⁻¹ * ∑ i : Fin n, |b i| ^ (5 : ℝ) < 2) ∧
      (∀ m : ℕ, 1 ≤ m →
        2 < ((2 * m : ℕ) : ℝ)⁻¹ * (((2 * m : ℕ) : ℝ) - 1)⁻¹ *
          (∑ i : Fin (2 * m),
            (b i - ((2 * m : ℕ) : ℝ)⁻¹ * ∑ j : Fin (2 * m), b j) ^ 2) *
          (∑ i : Fin (2 * m),
            (c (2 * m) i - ((2 * m : ℕ) : ℝ)⁻¹ * ∑ j : Fin (2 * m), c (2 * m) j) ^ 2)) ∧
      (∀ n : ℕ, ∃ M : ℝ, (n : ℝ)⁻¹ * ∑ i : Fin n, |c n i| ^ (5 : ℝ) ≤ M) ∧
      Filter.Tendsto
        (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, |c n i| ^ (5 : ℝ))
        Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, 2 ≤ n →
        (n : ℝ) ^ ((-5 : ℝ) / 4) *
          (∑ i : Fin n, |b i| ^ (5 : ℝ)) ^ ((1 : ℝ) / 2) *
          (∑ i : Fin n, |c n i| ^ (5 : ℝ)) ^ ((1 : ℝ) / 2) =
          Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
  refine ⟨counterexampleB, counterexampleC, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [counterexampleB_mean_fifth_moment (by omega)]
    norm_num
  · intro m hm
    exact two_lt_singleStratumCov_of_even hm
  · intro n
    exact ⟨(n : ℝ)⁻¹ * ∑ i : Fin n, |counterexampleC n i| ^ (5 : ℝ), le_rfl⟩
  · have htend_rpow :
        Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
    refine (Filter.tendsto_congr' ?_).mpr htend_rpow
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact counterexampleC_mean_fifth_moment hn
  · intro n hn
    exact lyapunovFifthMomentBound_eq hn

/-! ### Counterexample 2: Unregularized Lebesgue integral versus grid Riemann sum -/

/-- Score function supported at the single grid point `1 / (m + 1)` with height `m + 1`. -/
noncomputable def spikeScore (m : ℕ) (x : ℝ) : ℝ :=
  if x = 1 / ((m : ℝ) + 1) then (m : ℝ) + 1 else 0

/-- For every `m`, `x ↦ |spikeScore m x| ^ 3` vanishes almost everywhere on `ℝ`. -/
lemma spikeScore_ae_eq_zero (m : ℕ) :
    (fun x : ℝ => |spikeScore m x| ^ (3 : ℝ)) =ᵐ[volume] 0 := by
  rw [Filter.EventuallyEq, ae_iff]
  have hsub :
      {x : ℝ | ¬ |spikeScore m x| ^ (3 : ℝ) = (0 : ℝ)} ⊆ {1 / ((m : ℝ) + 1)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hx ⊢
    by_contra hne
    apply hx
    have hzero : spikeScore m x = 0 := ite_eq_right_iff.mpr fun h => absurd h hne
    rw [hzero, abs_zero]
    exact Real.zero_rpow (by norm_num)
  exact measure_mono_null hsub (measure_singleton _)

/-- The Lebesgue integral of `|spikeScore m x| ^ 3` over `[0, 1]` vanishes for every `m`. -/
lemma intervalIntegral_spikeScore_cube (m : ℕ) :
    ∫ x in (0 : ℝ)..1, |spikeScore m x| ^ (3 : ℝ) = 0 := by
  rw [intervalIntegral.integral_congr_ae ((spikeScore_ae_eq_zero m).mono fun x hx _ => hx)]
  simp

/-- For `m ≥ 2`, the sum of `|spikeScore m (i / (m + 1))| ^ 3` over `i = 1, ..., m` equals
`(m + 1) ^ 3`. -/
lemma spikeScore_grid_sum {m : ℕ} (hm : 2 ≤ m) :
    ∑ i : Fin m, |spikeScore m (((i : ℝ) + 1) / ((m : ℝ) + 1))| ^ (3 : ℝ) =
      ((m : ℝ) + 1) ^ 3 := by
  let i0 : Fin m := ⟨0, by omega⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm_ne : (m : ℝ) + 1 ≠ 0 := hm_pos.ne'
  rw [Finset.sum_eq_single i0]
  · simp only [spikeScore, i0, Nat.cast_zero, zero_add, ↓reduceIte, abs_of_pos hm_pos]
    exact Real.rpow_natCast ((m : ℝ) + 1) 3
  · intro i _ hi0
    have hi_ne_zero : (i : ℕ) ≠ 0 := fun h => hi0 (Fin.ext h)
    have hnum_ne : (i : ℝ) + 1 ≠ 1 := by
      have hi_pos : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hi_ne_zero)
      linarith
    have harg_ne : ((i : ℝ) + 1) / ((m : ℝ) + 1) ≠ 1 / ((m : ℝ) + 1) := by
      intro hdiv
      have hmul : ((i : ℝ) + 1) * ((m : ℝ) + 1)⁻¹ = 1 * ((m : ℝ) + 1)⁻¹ := by
        simpa [div_eq_mul_inv] using hdiv
      exact hnum_ne (mul_right_cancel₀ (inv_ne_zero hm_ne) hmul)
    have hzero : spikeScore m (((i : ℝ) + 1) / ((m : ℝ) + 1)) = 0 :=
      ite_eq_right_iff.mpr fun h => absurd h harg_ne
    rw [hzero, abs_zero]
    exact Real.zero_rpow (by norm_num)
  · intro hnot
    exact absurd (Finset.mem_univ i0) hnot

/-- For `m ≥ 2`, the grid Riemann sum `(m + 1)⁻¹ ∑ |spikeScore m (i / (m + 1))| ^ 3` equals
`(m + 1) ^ 2`. -/
lemma spikeScore_riemann_sum {m : ℕ} (hm : 2 ≤ m) :
    ((m : ℝ) + 1)⁻¹ *
      ∑ i : Fin m, |spikeScore m (((i : ℝ) + 1) / ((m : ℝ) + 1))| ^ (3 : ℝ) =
      ((m : ℝ) + 1) ^ 2 := by
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [spikeScore_grid_sum hm]
  field_simp [hm_ne]

/-- For `m ≥ 2`, the discrete third moment `m⁻¹ ∑ |spikeScore m (i / (m + 1))| ^ 3` equals
`(m + 1) ^ 3 / m`. -/
lemma spikeScore_discrete_third_moment {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ)⁻¹ *
      ∑ i : Fin m, |spikeScore m (((i : ℝ) + 1) / ((m : ℝ) + 1))| ^ (3 : ℝ) =
      ((m : ℝ) + 1) ^ 3 / (m : ℝ) := by
  rw [spikeScore_grid_sum hm, div_eq_mul_inv, mul_comm]

/-- Counterexample showing that without regularity assumptions on a score function `φ : (0, 1) → ℝ`,
a uniform bound on `∫_0^1 |φ(x)| ^ 3 dx` neither bounds the grid Riemann sum above by the
integral nor prevents the discrete third moment from diverging to `+∞`. -/
theorem exists_spikeScore_integral_counterexample :
    ∃ φ : ℕ → ℝ → ℝ,
      (∀ m : ℕ, 2 ≤ m → ∫ x in (0 : ℝ)..1, |φ m x| ^ (3 : ℝ) = 0) ∧
      (∀ m : ℕ, 2 ≤ m →
        ∫ x in (0 : ℝ)..1, |φ m x| ^ (3 : ℝ) <
          ((m : ℝ) + 1)⁻¹ * ∑ i : Fin m, |φ m (((i : ℝ) + 1) / ((m : ℝ) + 1))| ^ (3 : ℝ)) ∧
      Filter.Tendsto
        (fun m : ℕ =>
          (m : ℝ)⁻¹ * ∑ i : Fin m, |φ m (((i : ℝ) + 1) / ((m : ℝ) + 1))| ^ (3 : ℝ))
        Filter.atTop Filter.atTop := by
  refine ⟨spikeScore, ?_, ?_, ?_⟩
  · intro m _
    exact intervalIntegral_spikeScore_cube m
  · intro m hm
    rw [intervalIntegral_spikeScore_cube m, spikeScore_riemann_sum hm]
    positivity
  · have htend_id : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    have htend_ge :
        Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ 3 / (m : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ htend_id
      filter_upwards [eventually_ge_atTop 2] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [le_div_iff₀ hm_pos]
      nlinarith
    refine (Filter.tendsto_congr' ?_).mpr htend_ge
    filter_upwards [eventually_ge_atTop 2] with m hm
    exact spikeScore_discrete_third_moment hm

/-! ### Counterexample 3: Unscaled vs. scaled variance bound in Proposition 4.1 -/

/-- Two-point response score `q_{1,0} = 1`, `q_{1,1} = -1`, `q_{1,i} = 0` (`i ≥ 2`) on a single
stratum of size `2 * (m + 1)`. -/
def counterexampleQ (m : ℕ) (_ : Fin 1) (i : Fin (2 * (m + 1))) : ℝ :=
  if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then -1 else 0

/-- Alternating instrument score `ρ_{1,j} = (-1)^j` on a single stratum of size `2 * (m + 1)`. -/
def counterexampleRho (m : ℕ) (_ : Fin 1) (j : Fin (2 * (m + 1))) : ℝ :=
  (-1 : ℝ) ^ (j : ℕ)

private lemma sum_counterexampleQ_eq_zero (m : ℕ) :
    ∑ i : Fin (2 * (m + 1)), counterexampleQ m 0 i = 0 := by
  rw [sum_fin_eq_zero_one (by omega) _ (fun b hb0 hb1 => by simp [counterexampleQ, hb0, hb1])]
  simp [counterexampleQ]

private lemma sum_counterexampleQ_abs_rpow_eq_two (m : ℕ) {p : ℝ} (hp : p ≠ 0) :
    ∑ i : Fin (2 * (m + 1)), |counterexampleQ m 0 i| ^ p = 2 := by
  rw [sum_fin_eq_zero_one (by omega) _
    (fun b hb0 hb1 => by simp [counterexampleQ, hb0, hb1, Real.zero_rpow hp])]
  simp only [counterexampleQ, ↓reduceIte, one_ne_zero, abs_one, abs_neg, Real.one_rpow]
  norm_num

/-- Exact randomization expectation `imbensRosenbaumMean` vanishes for `(counterexampleQ m,
counterexampleRho m)`. -/
lemma imbensRosenbaumMean_counterexample (m : ℕ) :
    imbensRosenbaumMean (counterexampleQ m) (counterexampleRho m) = 0 := by
  simp [imbensRosenbaumMean_def, stratumScoreMean_def, sum_counterexampleQ_eq_zero m]

/-- Exact unscaled randomization variance `imbensRosenbaumVar` equals
`4 * (m + 1) / (2 * m + 1) > 2` for `(counterexampleQ m, counterexampleRho m)`. -/
lemma imbensRosenbaumVar_counterexample (m : ℕ) :
    imbensRosenbaumVar (counterexampleQ m) (counterexampleRho m) =
      4 * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) := by
  have h2le : 2 ≤ 2 * (m + 1) := by omega
  have hq_mean : stratumScoreMean (counterexampleQ m) 0 = 0 := by
    simp [stratumScoreMean_def, sum_counterexampleQ_eq_zero m]
  have hρ_mean : stratumScoreMean (counterexampleRho m) 0 = 0 := by
    rw [stratumScoreMean_def]
    have hsum0 : ∑ i : Fin (2 * (m + 1)), counterexampleRho m 0 i = 0 :=
      counterexampleB_sum_even (m + 1)
    simp [hsum0]
  have hq_ss :
      ∑ i : Fin (2 * (m + 1)),
        (centeredStratumScore (counterexampleQ m) 0 i) ^ 2 = 2 := by
    simp only [centeredStratumScore_def, hq_mean, sub_zero]
    have hsq := sum_counterexampleQ_abs_rpow_eq_two m (p := (2 : ℝ)) (by norm_num)
    simpa [Real.rpow_two, sq_abs] using hsq
  have hρ_ss :
      ∑ j : Fin (2 * (m + 1)),
        (centeredStratumScore (counterexampleRho m) 0 j) ^ 2 = 2 * ((m : ℝ) + 1) := by
    simp only [centeredStratumScore_def, hρ_mean, sub_zero]
    have hsq : ∀ j : Fin (2 * (m + 1)), (counterexampleRho m 0 j) ^ 2 = 1 := by
      intro j
      dsimp only [counterexampleRho]
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    simp_rw [hsq]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [imbensRosenbaumVar_def, Finset.sum_filter, Fin.sum_univ_one,
    ite_eq_left_iff.mpr (fun h => absurd h2le h), hq_ss, hρ_ss]
  have hcast : (((2 * (m + 1) : ℕ) : ℝ) - 1) = 2 * (m : ℝ) + 1 := by
    push_cast
    ring
  rw [hcast]
  ring

/-- For every `m ≥ 1` and every permutation `π`, the standardized Imbens–Rosenbaum statistic for
`(counterexampleQ m, counterexampleRho m)` never lies in `(0, 1]`. -/
lemma imbensRosenbaumStat_counterexample_not_mem_Ioc {m : ℕ} (hm : 1 ≤ m)
    (π : StratifiedPerm (fun _ : Fin 1 => 2 * (m + 1))) :
    (imbensRosenbaumStat (counterexampleQ m) (counterexampleRho m) π -
      imbensRosenbaumMean (counterexampleQ m) (counterexampleRho m)) /
      Real.sqrt (imbensRosenbaumVar (counterexampleQ m) (counterexampleRho m)) ∉
      Set.Ioc (0 : ℝ) 1 := by
  rw [imbensRosenbaumMean_counterexample m, sub_zero, Set.mem_Ioc, not_and_or]
  have hvar_eq := imbensRosenbaumVar_counterexample m
  have hden_pos :
      0 < Real.sqrt (imbensRosenbaumVar (counterexampleQ m) (counterexampleRho m)) := by
    rw [hvar_eq]
    exact Real.sqrt_pos.mpr (by positivity)
  let i0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
  let i1 : Fin (2 * (m + 1)) := ⟨1, by omega⟩
  have hstat :
      imbensRosenbaumStat (counterexampleQ m) (counterexampleRho m) π =
        counterexampleRho m 0 (π 0 i0) - counterexampleRho m 0 (π 0 i1) := by
    rw [imbensRosenbaumStat_def, Fin.sum_univ_one]
    have hi01 : i0 ≠ i1 := fun h => by
      have hv := congrArg Fin.val h
      simp [i0, i1] at hv
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have htail :
        ∑ i ∈ Finset.univ.erase i0,
          counterexampleQ m 0 i * counterexampleRho m 0 (π 0 i) =
          counterexampleQ m 0 i1 * counterexampleRho m 0 (π 0 i1) := by
      rw [Finset.sum_eq_single i1]
      · intro b hb_mem hb1
        have hb0 : b ≠ i0 := (Finset.mem_erase.mp hb_mem).1
        have hb0' : (b : ℕ) ≠ 0 := fun h => hb0 (Fin.ext h)
        have hb1' : (b : ℕ) ≠ 1 := fun h => hb1 (Fin.ext h)
        simp [counterexampleQ, hb0', hb1']
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩) hnot
    rw [htail]
    simp [counterexampleQ, i0, i1, sub_eq_add_neg]
  have hval :
      imbensRosenbaumStat (counterexampleQ m) (counterexampleRho m) π = -2 ∨
      imbensRosenbaumStat (counterexampleQ m) (counterexampleRho m) π = 0 ∨
      imbensRosenbaumStat (counterexampleQ m) (counterexampleRho m) π = 2 := by
    rw [hstat]
    rcases neg_one_pow_eq_or ℝ (π 0 i0 : ℕ) with h0 | h0 <;>
    rcases neg_one_pow_eq_or ℝ (π 0 i1 : ℕ) with h1 | h1 <;>
    simp only [counterexampleRho, h0, h1]
    · right; left; norm_num
    · right; right; norm_num
    · left; norm_num
    · right; left; norm_num
  rcases hval with hneg | hzero | hpos
  · left
    rw [hneg, not_lt]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hden_pos.le
  · left
    rw [hzero, zero_div]
    exact lt_irrefl 0
  · right
    rw [hpos, not_le, lt_div_iff₀ hden_pos, one_mul, hvar_eq]
    have hlt_sq : 4 * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) < (2 : ℝ) ^ 2 := by
      have hm_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hm_pos]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      linarith
    calc
      Real.sqrt (4 * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) < Real.sqrt ((2 : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) hlt_sq
      _ = 2 := Real.sqrt_sq (by norm_num)

/-- The standard normal distribution assigns strictly positive probability to `(0, 1]`. -/
lemma gaussianReal_real_Ioc_pos :
    0 < (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc (0 : ℝ) 1) := by
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  rw [MeasureTheory.measureReal_def,
    ProbabilityTheory.gaussianReal_apply_eq_integral 0 hv (Set.Ioc 0 1),
    ENNReal.toReal_ofReal (integral_nonneg fun x =>
      (ProbabilityTheory.gaussianPDFReal_pos 0 1 x hv).le),
    ← intervalIntegral.integral_of_le zero_le_one]
  have hcont : Continuous (ProbabilityTheory.gaussianPDFReal 0 1) := by
    unfold ProbabilityTheory.gaussianPDFReal
    fun_prop
  exact intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
    (fun x _ => (ProbabilityTheory.gaussianPDFReal_pos 0 1 x hv).le)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ProbabilityTheory.gaussianPDFReal_pos 0 1 (1 / 2) hv⟩

/-- Counterexample showing that the unscaled variance hypothesis `liminf σ^2 > λ > 0` in
Proposition 4.1 is insufficient without scaling by `n⁻¹`: with `S = 1`,
`n_1 = 2(m + 1)`, `q = (1, -1, 0, ...)`, and `ρ_j = (-1)^j`, `(n - S) → ∞`, both moment
conditions (a) and (b) hold, and `σ^2 > 2`, yet `n⁻¹ σ^2 → 0` and the standardized statistic
assigns probability `0` to `(0, 1]` for all `m ≥ 1` while `𝒩(0, 1)` assigns positive mass. -/
theorem exists_unscaled_variance_counterexample :
    ∃ (q ρ : (m : ℕ) → Fin 1 → Fin (2 * (m + 1)) → ℝ),
      Filter.Tendsto (fun m : ℕ => (∑ _ : Fin 1, 2 * (m + 1)) - 1)
        Filter.atTop Filter.atTop ∧
      (∀ m : ℕ, 2 < imbensRosenbaumVar (q m) (ρ m)) ∧
      (∀ m : ℕ,
        ((∑ _ : Fin 1, ((2 * (m + 1) : ℕ) : ℝ)))⁻¹ *
          ∑ s : Fin 1, ∑ i : Fin (2 * (m + 1)), |ρ m s i| ^ (5 : ℝ) < 2) ∧
      (∀ m : ℕ,
        ((∑ _ : Fin 1, ((2 * (m + 1) : ℕ) : ℝ)))⁻¹ *
          ∑ s : Fin 1, ∑ i : Fin (2 * (m + 1)), |q m s i| ^ (5 : ℝ) < 2) ∧
      Filter.Tendsto
        (fun m : ℕ =>
          ((∑ _ : Fin 1, ((2 * (m + 1) : ℕ) : ℝ)))⁻¹ * imbensRosenbaumVar (q m) (ρ m))
        Filter.atTop (nhds 0) ∧
      (∀ m : ℕ, 1 ≤ m →
        (uniformStratifiedPermMeasure (fun _ : Fin 1 => 2 * (m + 1))).real
          {π : StratifiedPerm (fun _ : Fin 1 => 2 * (m + 1)) |
            (imbensRosenbaumStat (q m) (ρ m) π - imbensRosenbaumMean (q m) (ρ m)) /
              Real.sqrt (imbensRosenbaumVar (q m) (ρ m)) ∈ Set.Ioc (0 : ℝ) 1} = 0) ∧
      0 < (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc (0 : ℝ) 1) := by
  refine ⟨counterexampleQ, counterexampleRho,
    ?_, ?_, ?_, ?_, ?_, ?_, gaussianReal_real_Ioc_pos⟩
  · refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => ?_⟩
    have hsum : (∑ _ : Fin 1, 2 * (m + 1)) = 2 * (m + 1) := Fin.sum_univ_one _
    omega
  · intro m
    rw [imbensRosenbaumVar_counterexample m]
    have hm_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    rw [lt_div_iff₀ hm_pos]
    linarith
  · intro m
    simp only [Fin.sum_univ_one]
    have habs : ∀ i : Fin (2 * (m + 1)), |counterexampleRho m 0 i| ^ (5 : ℝ) = 1 :=
      fun i => counterexampleB_abs_rpow_five (i : ℕ)
    simp_rw [habs]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hne : ((2 * (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [inv_mul_cancel₀ hne]
    norm_num
  · intro m
    simp only [Fin.sum_univ_one]
    rw [sum_counterexampleQ_abs_rpow_eq_two m (p := (5 : ℝ)) (by norm_num)]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hcast : ((2 * (m + 1) : ℕ) : ℝ) = 2 * ((m : ℝ) + 1) := by push_cast; ring
    rw [hcast]
    have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
    have heq : (2 * ((m : ℝ) + 1))⁻¹ * 2 = ((m : ℝ) + 1)⁻¹ := by field_simp
    rw [heq]
    exact lt_of_le_of_lt (inv_le_one_of_one_le₀ h1) (by norm_num)
  · have htend_zero :
        Tendsto (fun m : ℕ => (2 : ℝ) / (2 * (m : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1
          ((tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    refine (Filter.tendsto_congr fun m => ?_).mpr htend_zero
    simp only [Fin.sum_univ_one, imbensRosenbaumVar_counterexample m]
    have hcast : ((2 * (m + 1) : ℕ) : ℝ) = 2 * ((m : ℝ) + 1) := by push_cast; ring
    rw [hcast]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1, hm2]
    norm_num
  · intro m hm
    have hemp :
        {π : StratifiedPerm (fun _ : Fin 1 => 2 * (m + 1)) |
          (imbensRosenbaumStat (counterexampleQ m) (counterexampleRho m) π -
            imbensRosenbaumMean (counterexampleQ m) (counterexampleRho m)) /
            Real.sqrt (imbensRosenbaumVar (counterexampleQ m) (counterexampleRho m)) ∈
            Set.Ioc (0 : ℝ) 1} = ∅ := by
      ext π
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact imbensRosenbaumStat_counterexample_not_mem_Ioc hm π
    rw [hemp]
    simp

end Papers.arxiv_2402_14764
