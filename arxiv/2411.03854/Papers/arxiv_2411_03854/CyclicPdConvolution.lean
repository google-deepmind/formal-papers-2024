/-
Copyright (c) 2026 Pietro Bogani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Papers.arxiv_2411_03854.CyclicPdFourier
import Mathlib.Tactic.NormNum

/-!
# The cyclic covering certificate

The literal sites and integer row certificate reuse `WeakTiling.problem_4_2/hour10`.
The translation to the upstream real convolution was AI-generated with OpenAI Codex.
-/

namespace Papers.arxiv_2411_03854.CyclicPdCounterexample

private theorem siteVal (a : ℕ) (ha : a ∈ sites.toFinset) : (a : ZMod 1800).val = a :=
  ZMod.val_natCast_of_lt (sitesBounded a (List.mem_toFinset.mp ha))

private theorem sitesCastInj :
    Set.InjOn (fun a : ℕ => (a : ZMod 1800)) (↑sites.toFinset : Set ℕ) := by
  intro a ha b hb hab
  exact (siteVal a ha).symm.trans ((congrArg ZMod.val hab).trans (siteVal b hb))

theorem cyclicSet_card : cyclicSet.card = 60 := by
  rw [cyclicSet, Finset.card_image_of_injOn sitesCastInj,
    List.toFinset_card_of_nodup sitesNodup, sitesLength]

private theorem shiftedVal (x : ZMod 1800) (a : ℕ) (ha : a ∈ sites.toFinset) :
    (x - (a : ZMod 1800)).val = (x.val + 1800 - a) % 1800 := by
  have hle : a ≤ x.val + 1800 := by
    have := sitesBounded a (List.mem_toFinset.mp ha)
    omega
  have hcast : ((x.val + 1800 - a : ℕ) : ZMod 1800) = x - (a : ZMod 1800) := by
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val]
    rw [ZMod.natCast_self 1800, add_zero]
  rw [← hcast, ZMod.val_natCast]

theorem complement_convolution :
    ZMod.realConv (ZMod.setRealWeight cyclicSet) complement = fun _ ↦ 1 := by
  funext x
  rw [ZMod.realConv_apply]
  simp only [ZMod.setRealWeight_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [cyclicSet, Finset.sum_image sitesCastInj]
  have hsum : (∑ a ∈ sites.toFinset, numerator ((x.val + 1800 - a) % 1800)) = 240 := by
    calc
      _ = coveringRow x.val := List.sum_toFinset _ sitesNodup
      _ = 240 := coveringRowEq x.val x.val_lt
  calc
    (∑ a ∈ sites.toFinset, complement (x - (a : ZMod 1800))) =
        ∑ a ∈ sites.toFinset, (numerator ((x.val + 1800 - a) % 1800) : ℝ) / 240 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [complement, shiftedVal x a ha]
    _ = 1 := by
      rw [← Finset.sum_div, ← Nat.cast_sum, hsum]
      norm_num

end Papers.arxiv_2411_03854.CyclicPdCounterexample
