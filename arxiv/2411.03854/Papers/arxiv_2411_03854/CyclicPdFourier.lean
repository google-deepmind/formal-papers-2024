/-
Copyright (c) 2026 Pietro Bogani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Papers.arxiv_2411_03854.CyclicPdFourierTable
import Papers.arxiv_2411_03854.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier positivity for the cyclic witness

The proof uses the PaperLib divisor-Ramanujan formula at commit
`73c76b4ba5589d4214cc55baeacc7d3984d29c86`. The witness and its arithmetic replay are credited
in `CyclicPdFourierTable.lean`. This Lean adaptation was AI-generated with OpenAI Codex.
-/

namespace Papers.arxiv_2411_03854.CyclicPdCounterexample

def cyclicSet : Finset (ZMod 1800) :=
  sites.toFinset.image fun a : Nat => (a : ZMod 1800)

noncomputable def complement (x : ZMod 1800) : ℝ :=
  (numerator x.val : ℝ) / 240

theorem complement_stepFun : ZMod.IsStepFun 1800 complement := by
  intro x y hxy
  simp only [complement, numerator, hxy]

private theorem divisorGcd (d : ℕ) (hd : d ∈ Nat.divisors 1800) :
    Nat.gcd (d : ZMod 1800).val 1800 = d := by
  have hdvd := Nat.dvd_of_mem_divisors hd
  rcases eq_or_lt_of_le (Nat.le_of_dvd (by decide : 0 < 1800) hdvd) with rfl | hlt
  · change Nat.gcd ((1800 : ℕ) : ZMod 1800).val 1800 = 1800
    rw [ZMod.natCast_self 1800]
    simp
  · rw [ZMod.val_natCast_of_lt hlt, Nat.gcd_eq_left hdvd]

private theorem scaledDft (ξ : ZMod 1800) :
    (240 : ℝ) * ZMod.dftReal 1800 complement ξ = (spectrumNumerator ξ.val : ℝ) := by
  rw [ZMod.dftReal_eq_sum_divisors_ramanujanSum complement complement_stepFun,
    Finset.mul_sum, spectrumNumerator, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [complement, numerator, divisorGcd d hd,
    Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hd), Int.cast_mul, Int.cast_natCast]
  ring

theorem complement_dftReal_nonnegative (ξ : ZMod 1800) :
    0 ≤ ZMod.dftReal 1800 complement ξ := by
  let g := Nat.gcd ξ.val 1800
  have hgmem : g ∈ Nat.divisors 1800 :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by decide⟩
  have hstep : ZMod.dftReal 1800 complement ξ = ZMod.dftReal 1800 complement (g : ZMod 1800) :=
    ZMod.isStepFun_dftReal complement complement_stepFun (divisorGcd g hgmem).symm
  rw [hstep]
  have hgval : (g : ZMod 1800).val = 0 ∨ (g : ZMod 1800).val ∈ Nat.divisors 1800 := by
    have hgle := Nat.le_of_dvd (by decide : 0 < 1800) (Nat.dvd_of_mem_divisors hgmem)
    rcases eq_or_lt_of_le hgle with heq | hlt
    · left
      rw [heq, ZMod.natCast_self 1800]
      simp
    · right
      rw [ZMod.val_natCast_of_lt hlt]
      exact hgmem
  have hsign : (0 : ℝ) ≤ 240 * ZMod.dftReal 1800 complement (g : ZMod 1800) := by
    rw [scaledDft, spectrumNumerator_table _ hgval, Int.cast_natCast]
    exact spectrumTable_nonnegative _
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < 240)).mp hsign

theorem complement_fourier_nonnegative (ξ : ZMod 1800) :
    Papers.arxiv_2411_03854.IsNonnegReal
      (ZMod.dft (Complex.ofReal ∘ complement) ξ) := by
  rw [ZMod.dft_of_isStepFun_eq_ofReal_dftReal complement complement_stepFun ξ]
  exact Papers.arxiv_2411_03854.isNonnegReal_ofReal_iff.mpr
    (complement_dftReal_nonnegative ξ)

end Papers.arxiv_2411_03854.CyclicPdCounterexample
