/-
Copyright (c) 2026 Jeffrey Arnold. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Arnold
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vydhourie Thiyageswaran, Tyler McCormick,
   Jennifer Brennan, "Data-adaptive exposure thresholds for the Horvitz-Thompson estimator of the
   Average Treatment Effect in experiments with network interference", arXiv:2405.15887 (v2),
   https://arxiv.org/abs/2405.15887. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15887.Statistics.DesignBased.Designs
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum

/-!
# One unit's assignment and a count of treated units under fair coins

Under the Bernoulli design that treats every unit independently with probability `1/2`, the
assignment `zᵢ` of a unit `i` and the number of treated units in a set `S` not containing `i`
are independent, `zᵢ` a fair coin and the count `Binomial(|S|, 1/2)`. This is the law behind
every closed-form exposure probability of a fractional or threshold exposure under unit
randomization.

## Main results

* `sum_inter_powerset_union`: summing a function of `T ∩ A` over the subsets `T` of a disjoint
  union `A ∪ B` multiplies the sum over the subsets of `A` by `2^|B|`.
* `sum_fun_unit_count`: `∑_{z : U → Bool} F(zᵢ, #{j ∈ S : zⱼ}) =
  2^{|U| - |S| - 1} ∑_m C(|S|, m) (F(true, m) + F(false, m))` for `i ∉ S`.
* `bernUniform_half_E_unit_count`: under `bernUniform U (1/2)`, the expectation of
  `F(zᵢ, #{j ∈ S : zⱼ})` is `(1/2)^{|S| + 1} ∑_m C(|S|, m) (F(true, m) + F(false, m))`.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased

namespace Statistics.DesignBased

variable {U : Type*} [DecidableEq U]

/-- Summing a function of `T ∩ A` over the subsets of `A ∪ B`, for disjoint
sets, is `2^|B|` times the sum over the subsets of `A`. -/
theorem sum_inter_powerset_union {M : Type*} [AddCommMonoid M] (A B : Finset U)
    (hAB : Disjoint A B) (f : Finset U → M) :
    ∑ T ∈ (A ∪ B).powerset, f (T ∩ A) = 2 ^ B.card • ∑ T ∈ A.powerset, f T := by
  induction B using Finset.induction_on with
  | empty =>
    simp only [union_empty, card_empty, pow_zero, one_smul]
    exact sum_congr rfl fun T hT => by rw [inter_eq_left.mpr (mem_powerset.mp hT)]
  | insert b B hb ih =>
    have hbA : b ∉ A := fun h => (disjoint_left.mp hAB h) (mem_insert_self b B)
    have hAB' : Disjoint A B := hAB.mono_right (subset_insert b B)
    have hb' : b ∉ A ∪ B := by simp [hbA, hb]
    rw [union_insert, sum_powerset_insert hb', card_insert_of_notMem hb, pow_succ, mul_smul]
    have : ∀ T ∈ (A ∪ B).powerset, f (insert b T ∩ A) = f (T ∩ A) := fun T _ => by
      rw [insert_inter_of_notMem hbA]
    rw [sum_congr rfl this, ih hAB', two_smul, smul_add]

variable [Fintype U]

/-- The identification of assignments `U → Bool` with treated sets. -/
def boolFunEquivFinset : (U → Bool) ≃ Finset U where
  toFun z := univ.filter fun j => z j = true
  invFun T j := decide (j ∈ T)
  left_inv z := by funext j; simp
  right_inv T := by ext j; simp

/-- **Fair coins: a unit's assignment and a count.** For a unit `i` outside a set
`S` and any function `F`, the sum of `F(zᵢ, #{j ∈ S : zⱼ})` over all
assignments is `2^{|U| - |S| - 1} ∑_{m ≤ |S|} C(|S|, m) (F(true, m) + F(false, m))`. -/
theorem sum_fun_unit_count {M : Type*} [AddCommMonoid M] (i : U) (S : Finset U) (hi : i ∉ S)
    (F : Bool → ℕ → M) :
    ∑ z : U → Bool, F (z i) (S.filter fun j => z j = true).card
      = 2 ^ (Fintype.card U - S.card - 1) •
          ∑ m ∈ range (S.card + 1), (S.card.choose m) • (F true m + F false m) := by
  set A := insert i S with hA
  set B := univ \ A with hB
  have hAB : Disjoint A B := disjoint_sdiff
  have hU : A ∪ B = univ := by simp [hB]
  have hcardB : B.card = Fintype.card U - S.card - 1 := by
    rw [hB, card_sdiff_of_subset (subset_univ _), card_univ, hA, card_insert_of_notMem hi]
    omega
  let f : Finset U → M := fun T => F (decide (i ∈ T)) (T ∩ S).card
  have hstep : ∀ z : U → Bool, F (z i) (S.filter fun j => z j = true).card
      = f (boolFunEquivFinset z ∩ A) := by
    intro z
    simp only [f, boolFunEquivFinset, Equiv.coe_fn_mk, mem_inter, mem_filter, mem_univ,
      true_and, hA, mem_insert_self, and_true, Bool.decide_eq_true]
    congr 2
    ext j
    simp only [mem_filter, mem_inter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨hj, hz⟩; exact ⟨⟨hz, Or.inr hj⟩, hj⟩
    · rintro ⟨⟨hz, _⟩, hj⟩; exact ⟨hj, hz⟩
  calc ∑ z : U → Bool, F (z i) (S.filter fun j => z j = true).card
      = ∑ T : Finset U, f (T ∩ A) := by
        rw [← Equiv.sum_comp boolFunEquivFinset.symm]
        refine sum_congr rfl fun T _ => ?_
        rw [hstep]; simp
    _ = ∑ T ∈ (A ∪ B).powerset, f (T ∩ A) := by rw [hU, powerset_univ]
    _ = 2 ^ B.card • ∑ T ∈ A.powerset, f T := sum_inter_powerset_union A B hAB f
    _ = _ := by
        rw [hcardB, hA, sum_powerset_insert hi]
        congr 1
        have h0 : ∀ T ∈ S.powerset, f T = F false T.card := fun T hT => by
          have hTS := mem_powerset.mp hT
          simp only [f, inter_eq_left.mpr hTS]
          congr 1
          simp only [decide_eq_false_iff_not]
          exact fun h => hi (hTS h)
        have h1 : ∀ T ∈ S.powerset, f (insert i T) = F true T.card := fun T hT => by
          have hTS := mem_powerset.mp hT
          simp only [f, mem_insert_self, decide_true, insert_inter_of_notMem hi,
            inter_eq_left.mpr hTS]
        rw [sum_congr rfl h0, sum_congr rfl h1, sum_powerset_apply_card,
          sum_powerset_apply_card, ← sum_add_distrib, add_comm]
        refine sum_congr rfl fun m _ => ?_
        rw [smul_add, add_comm]

/-- Under the fair-coin Bernoulli design every assignment has probability
`(1/2)^|U|`. -/
theorem bernUniform_half_p (z : U → Bool) :
    (bernUniform U (1 / 2) (by norm_num) (by norm_num)).p z = (1 / 2) ^ Fintype.card U := by
  change ∏ j, (coinDesign (1 / 2) _ _).p (z j) = _
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases z j <;> norm_num [coinDesign]

/-- **Fair-coin Bernoulli design: a unit's assignment and a count.** Under `bernUniform U
(1/2)`, for a unit `i` outside a set `S`, the expectation of
`F(zᵢ, #{j ∈ S : zⱼ})` is `(1/2)^{|S| + 1} ∑_{m ≤ |S|} C(|S|, m) (F(true, m) + F(false, m))`:
`zᵢ` is a fair coin, independent of a `Binomial(|S|, 1/2)` count. -/
theorem bernUniform_half_E_unit_count (i : U) (S : Finset U) (hi : i ∉ S)
    (F : Bool → ℕ → ℝ) :
    (bernUniform U (1 / 2) (by norm_num) (by norm_num)).E
        (fun z => F (z i) (S.filter fun j => z j = true).card)
      = (1 / 2) ^ (S.card + 1) *
          ∑ m ∈ range (S.card + 1), (S.card.choose m : ℝ) * (F true m + F false m) := by
  unfold FiniteDesign.E
  simp only [bernUniform_half_p]
  rw [← Finset.mul_sum, sum_fun_unit_count i S hi F]
  have hS : S.card + 1 ≤ Fintype.card U := by
    have := Finset.card_le_univ (insert i S)
    rwa [card_insert_of_notMem hi] at this
  simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc]
  congr 1
  rw [show (1 / 2 : ℝ) ^ Fintype.card U
      = (1 / 2) ^ (Fintype.card U - S.card - 1) * (1 / 2) ^ (S.card + 1) by
    rw [← pow_add]; congr 1; omega]
  rw [mul_comm ((1 / 2 : ℝ) ^ (Fintype.card U - S.card - 1)), mul_assoc, ← mul_pow]
  norm_num

end Statistics.DesignBased

end Papers.arxiv_2405_15887
