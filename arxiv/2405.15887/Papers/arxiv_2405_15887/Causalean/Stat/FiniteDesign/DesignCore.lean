/-
Copyright (c) 2026 Jiyuan Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiyuan Tan

Derived from Causalean (https://github.com/Jiyuan-Tan/CausalSmith, commit
176974158fbbdd62b709ba138d9bdcd3140acad3), Copyright 2026 Jiyuan Tan, licensed under the
Apache License, Version 2.0. Modified by Jeffrey Arnold, 2026: moved into
`Papers.arxiv_2405_15887`, pruned to the declarations this formalization uses, and adapted
to the formal-papers source policy.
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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Finite probability distributions and moments

`FiniteDesign` is a probability distribution on a finite sample space. This file defines its
expectation, variance and event probability as finite sums, with their elementary algebra, so no
integrability assumptions are needed.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Finset

namespace Causalean
namespace Experimentation
namespace DesignBased

/-- A probability distribution on a finite type: a probability mass function `p` on a finite
type `Ω` whose values are nonnegative and sum to one.

Design-based causal inference reads `Ω` as an assignment space and `p` as the experimenter's
randomization weights; nothing in this file depends on that reading. -/
structure FiniteDesign (Ω : Type*) [Fintype Ω] where
  /-- Probability mass at the outcome `z`. -/
  p : Ω → ℝ
  /-- Design probabilities are nonnegative. -/
  p_nonneg : ∀ z, 0 ≤ p z
  /-- Design probabilities sum to one. -/
  p_sum : ∑ z, p z = 1

namespace FiniteDesign

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

/-- For a finite probability distribution and a real-valued
statistic of the realized outcome, the expectation is the
probability-weighted sum of that statistic over all assignments. -/
def E (X : Ω → ℝ) : ℝ := ∑ z, D.p z * X z

/-- For a finite probability distribution and a real-valued
statistic of the realized outcome, the variance is the design
expectation of the statistic's squared deviation from its expectation. -/
def Var (X : Ω → ℝ) : ℝ := D.E (fun z => (X z - D.E X) ^ 2)

/-- For an event with decidable membership, its indicator
statistic assigns one to assignments in the event and zero to all other assignments. -/
def ind (A : Ω → Prop) [DecidablePred A] : Ω → ℝ := fun z => if A z then 1 else 0

/-- For a finite probability distribution and an event with
decidable membership, the design probability of the event is the design
expectation of its indicator statistic. -/
def Pr (A : Ω → Prop) [DecidablePred A] : ℝ := D.E (ind A)

/-! ### Linearity of expectation -/

/-- The expectation of a sum is the sum of expectations. -/
lemma E_add (X Y : Ω → ℝ) : D.E (fun z => X z + Y z) = D.E X + D.E Y := by
  simp only [E, mul_add, Finset.sum_add_distrib]

/-- The expectation of a difference is the difference of expectations. -/
lemma E_sub (X Y : Ω → ℝ) : D.E (fun z => X z - Y z) = D.E X - D.E Y := by
  simp only [E, mul_sub, Finset.sum_sub_distrib]

/-- Multiplying a random variable by a constant on the left multiplies its expectation by that
constant. -/
lemma E_const_mul (c : ℝ) (X : Ω → ℝ) : D.E (fun z => c * X z) = c * D.E X := by
  simp only [E, Finset.mul_sum]; congr 1; funext z; ring

/-- Multiplying a random variable by a constant on the right multiplies its expectation by that
constant. -/
lemma E_mul_const (X : Ω → ℝ) (c : ℝ) : D.E (fun z => X z * c) = D.E X * c := by
  simp only [E, Finset.sum_mul]; congr 1; funext z; ring

/-- **Linearity of expectation over a finite sum.** For a finite index set `s` over
an index type `ι` and a family of random variables `f`, the design
expectation of the finite sum `∑ᵢ∈s fᵢ` equals the finite sum of the expectations
`∑ᵢ∈s E[fᵢ]`. -/
lemma E_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    D.E (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, D.E (f i) := by
  simp only [E, Finset.mul_sum]
  rw [Finset.sum_comm]

end FiniteDesign

end DesignBased
end Experimentation
end Causalean

end Papers.arxiv_2405_15887
