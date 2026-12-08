/-
Copyright (c) 2026 Pietro Bogani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Papers.arxiv_2411_03854.CyclicPdConvolution
import Mathlib.Tactic.IntervalCases

/-!
# Failure of Coven–Meyerowitz condition (T1)

The no-ternary-factor argument reuses the checked hour-10 source in
`research/WeakTiling.problem_4_2/hour10/WeakTiling.problem_4_2.lean`. The arithmetic bridge to
the exact upstream cyclic mask polynomial was AI-generated with OpenAI Codex and OpenAI Batch.
-/

namespace Papers.arxiv_2411_03854.CyclicPdCounterexample

theorem noT1_of_card_noTernary
    (hcard : cyclicSet.card = 60)
    (hnoTernary : ∀ j : ℕ,
      ¬ Polynomial.cyclotomic (3 ^ (j + 1)) ℤ ∣ ZMod.setMaskPoly cyclicSet) :
    ¬ ZMod.SatisfiesT1 cyclicSet := by
  classical
  intro ht
  rw [ZMod.satisfiesT1_iff_nat] at ht
  have hp : Nat.Prime 3 := by decide
  have hminFac (s : ℕ) (hs : s ∈ ZMod.primePowCyclotomicDivisors cyclicSet) :
      ¬ 3 ∣ s.minFac := by
    obtain ⟨_, hpp, hcycl⟩ := ZMod.mem_primePowCyclotomicDivisors_iff.mp hs
    intro h3
    have hs1 : s ≠ 1 := hpp.ne_one
    have hmin : s.minFac = 3 := by
      rcases (Nat.dvd_prime (Nat.minFac_prime hs1)).mp h3 with h | h
      · omega
      · exact h.symm
    have hpow := hpp.minFac_pow_factorization_eq
    rw [hmin] at hpow
    cases hf : s.factorization 3 with
    | zero =>
        have heq : s = 1 := by
          simpa only [hf, pow_zero] using hpow.symm
        exact hs1 heq
    | succ j =>
        have heq : 3 ^ (j + 1) = s := by
          simpa only [hf, Nat.succ_eq_add_one] using hpow
        exact hnoTernary j (heq.symm ▸ hcycl)
  have hprod (S : Finset ℕ) (hS : ∀ s ∈ S, ¬ 3 ∣ s.minFac) :
      ¬ 3 ∣ S.prod Nat.minFac := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
        intro hd
        rw [Finset.prod_insert ha] at hd
        rcases hp.dvd_mul.mp hd with hd | hd
        · exact hS a (Finset.mem_insert_self a S) hd
        · exact ih (fun s hs => hS s (Finset.mem_insert_of_mem hs)) hd
  apply hprod (ZMod.primePowCyclotomicDivisors cyclicSet) hminFac
  rw [← ht, hcard]
  decide

private def maskAtTwo : ℤ := (sites.map fun a => (2 : ℤ) ^ a).sum

private theorem maskAtTwo_eval : (ZMod.setMaskPoly cyclicSet).eval (2 : ℤ) = maskAtTwo := by
  have hval (a : ℕ) (ha : a ∈ sites.toFinset) : (a : ZMod 1800).val = a :=
    ZMod.val_natCast_of_lt (sitesBounded a (List.mem_toFinset.mp ha))
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod 1800)) (↑sites.toFinset : Set ℕ) := by
    intro a ha b hb hab
    exact (hval a ha).symm.trans ((congrArg ZMod.val hab).trans (hval b hb))
  rw [ZMod.setMaskPoly_def, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  rw [cyclicSet, Finset.sum_image hinj]
  calc
    _ = ∑ a ∈ sites.toFinset, (2 : ℤ) ^ a :=
      Finset.sum_congr rfl fun a ha => by rw [hval a ha]
    _ = maskAtTwo := List.sum_toFinset _ sitesNodup

private def ternaryAtTwo (j : ℕ) : ℤ := 1 + 2 ^ (3 ^ j) + (2 ^ (3 ^ j)) ^ 2

private theorem ternaryAtTwo_eval (j : ℕ) :
    (Polynomial.cyclotomic (3 ^ (j + 1)) ℤ).eval 2 = ternaryAtTwo j := by
  rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum (by decide : Nat.Prime 3)]
  simp [ternaryAtTwo, Finset.sum_range_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem no_ternary_factor (j : ℕ) :
    ¬ Polynomial.cyclotomic (3 ^ (j + 1)) ℤ ∣ ZMod.setMaskPoly cyclicSet := by
  intro h
  have hd := Polynomial.eval_dvd (x := (2 : ℤ)) h
  rw [maskAtTwo_eval, ternaryAtTwo_eval] at hd
  by_cases hj : j ≤ 6
  · interval_cases j <;> (exfalso; exact (by decide +kernel : ¬ _) hd)
  · have h7 : 7 ≤ j := by omega
    have hg : 3 ^ 7 ≤ (3 : ℕ) ^ j := Nat.pow_le_pow_right (by decide) h7
    have hbound : (2 : ℤ) ^ (3 ^ 7 : ℕ) ≤ 2 ^ (3 ^ j) := pow_le_pow_right₀ (by decide) hg
    have hpositive : 0 < maskAtTwo := by decide +kernel
    have hsmall : maskAtTwo < (2 : ℤ) ^ (3 ^ 7 : ℕ) := by decide +kernel
    have hlarge : maskAtTwo < ternaryAtTwo j := by
      unfold ternaryAtTwo
      have hs : 0 ≤ ((2 : ℤ) ^ (3 ^ j)) ^ 2 := sq_nonneg _
      omega
    exact (not_lt_of_ge (Int.le_of_dvd hpositive hd)) hlarge

theorem cyclicSet_not_satisfiesT1 : ¬ ZMod.SatisfiesT1 cyclicSet :=
  noT1_of_card_noTernary cyclicSet_card no_ternary_factor

end Papers.arxiv_2411_03854.CyclicPdCounterexample
