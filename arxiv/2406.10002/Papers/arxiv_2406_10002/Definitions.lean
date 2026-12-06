/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Monico, "An elementary proof of a
   universal approximation theorem", arXiv:2406.10002 (v2), https://arxiv.org/abs/2406.10002.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Elementary Universal Approximation Theorem: Core Definitions

Core definitions from Section 2 of Chris Monico's *An elementary proof of a universal approximation
theorem* (`arXiv:2406.10002v2`):
- `IsSquashingFunction`: 0-1 squashing (sigmoidal) activation function `σ : ℝ → ℝ`.
- `sigmoid` and `isSquashingFunction_sigmoid`: concrete witness `σ(x) = 1 / (1 + e^(-x))`.
- `NN` and `NNSigmaLayer`: neural network function classes `𝒩_k` and `𝒩_k^σ`.
- `nnSetInCK`: restriction of `𝒩_k` to the Banach space `C(K, ℝ)` with the uniform (`sup`) norm.
- Basic algebraic closure properties and continuity of network functions.
-/

namespace Papers.arxiv_2406_10002

open Filter Topology

public section

/-- A 0-1 squashing (sigmoidal) function `σ : ℝ → ℝ` (Section 2):
increasing (`Monotone`), continuous, with `lim_{x → -∞} σ(x) = 0` and `lim_{x → ∞} σ(x) = 1`. -/
structure IsSquashingFunction (σ : ℝ → ℝ) : Prop where
  monotone : Monotone σ
  continuous : Continuous σ
  tendsto_atBot : Tendsto σ atBot (𝓝 0)
  tendsto_atTop : Tendsto σ atTop (𝓝 1)

/-- The standard logistic sigmoid `σ(x) = 1 / (1 + exp(-x))`. -/
@[expose] noncomputable def sigmoid (x : ℝ) : ℝ :=
  1 / (1 + Real.exp (-x))

/-- Every 0-1 squashing function satisfies `0 ≤ σ x` for all `x : ℝ`. -/
lemma IsSquashingFunction.nonneg {σ : ℝ → ℝ} (hσ : IsSquashingFunction σ) (x : ℝ) :
    0 ≤ σ x := by
  by_contra hlt
  push Not at hlt
  have hev := (hσ.tendsto_atBot.eventually (lt_mem_nhds hlt))
  rw [eventually_atBot] at hev
  obtain ⟨M, hM⟩ := hev
  have h1 : σ (min M x) ≤ σ x := hσ.monotone (min_le_right M x)
  have h2 : σ x < σ (min M x) := hM (min M x) (min_le_left M x)
  linarith

/-- Every 0-1 squashing function satisfies `σ x ≤ 1` for all `x : ℝ`. -/
lemma IsSquashingFunction.le_one {σ : ℝ → ℝ} (hσ : IsSquashingFunction σ) (x : ℝ) :
    σ x ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hev := (hσ.tendsto_atTop.eventually (gt_mem_nhds hgt))
  rw [eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  have h1 : σ x ≤ σ (max M x) := hσ.monotone (le_max_right M x)
  have h2 : σ (max M x) < σ x := hM (max M x) (le_max_left M x)
  linarith

/-- Every value `y ∈ (0, 1)` is attained by a 0-1 squashing function `σ`. -/
lemma IsSquashingFunction.exists_eq {σ : ℝ → ℝ} (hσ : IsSquashingFunction σ) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) : ∃ x : ℝ, σ x = y := by
  have hbot := hσ.tendsto_atBot.eventually (gt_mem_nhds hy0)
  have htop := hσ.tendsto_atTop.eventually (lt_mem_nhds hy1)
  rw [eventually_atBot] at hbot
  rw [eventually_atTop] at htop
  obtain ⟨M₁, hM₁⟩ := hbot
  obtain ⟨M₂, hM₂⟩ := htop
  let a := min M₁ M₂
  let b := max M₁ M₂
  have hab : a ≤ b := le_trans (min_le_left M₁ M₂) (le_max_left M₁ M₂)
  have ha : σ a < y := hM₁ a (min_le_left M₁ M₂)
  have hb : y < σ b := hM₂ b (le_max_right M₁ M₂)
  have hmem : y ∈ Set.Icc (σ a) (σ b) := ⟨le_of_lt ha, le_of_lt hb⟩
  have hivt := intermediate_value_Icc hab hσ.continuous.continuousOn hmem
  obtain ⟨x, _, hx⟩ := hivt
  exact ⟨x, hx⟩

/-- The standard logistic sigmoid is a 0-1 squashing function. -/
theorem isSquashingFunction_sigmoid : IsSquashingFunction sigmoid where
  monotone := by
    intro x y hxy
    unfold sigmoid
    have hpos1 : 0 < 1 + Real.exp (-x) := by positivity
    have hpos2 : 0 < 1 + Real.exp (-y) := by positivity
    rw [one_div_le_one_div hpos1 hpos2]
    have : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    linarith
  continuous := by
    unfold sigmoid
    refine Continuous.div continuous_const ?_ ?_
    · exact continuous_const.add (Real.continuous_exp.comp continuous_neg)
    · intro x; positivity
  tendsto_atBot := by
    unfold sigmoid
    have hexp : Tendsto (fun x : ℝ => Real.exp (-x)) atBot atTop :=
      Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
    have hden : Tendsto (fun x : ℝ => 1 + Real.exp (-x)) atBot atTop :=
      tendsto_atTop_add_const_left atBot 1 hexp
    exact tendsto_const_nhds.div_atTop hden
  tendsto_atTop := by
    unfold sigmoid
    have hexp : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hden : Tendsto (fun x : ℝ => 1 + Real.exp (-x)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hexp
    have hinv := hden.inv₀ (by norm_num)
    simpa [one_div] using hinv

/-- Affine functions on `ℝ^n` (`𝒩_1` in Section 2). -/
@[expose] def NN1 (n : ℕ) : Set ((Fin n → ℝ) → ℝ) :=
  {f | ∃ (a₀ : ℝ) (a : Fin n → ℝ), f = fun x => a₀ + ∑ i : Fin n, a i * x i}

/-- Post-composition with `σ`: `{σ ∘ f | f ∈ S}`. -/
@[expose] def NNSigma (σ : ℝ → ℝ) {n : ℕ} (S : Set ((Fin n → ℝ) → ℝ)) :
    Set ((Fin n → ℝ) → ℝ) :=
  {F | ∃ f ∈ S, F = fun x => σ (f x)}

/-- Finite affine combinations of functions in `S`:
`{a₀ + ∑_{j=1}^m a_j F_j | F_j ∈ S, a_j ∈ ℝ}`. -/
@[expose] def NNNext {n : ℕ} (S : Set ((Fin n → ℝ) → ℝ)) : Set ((Fin n → ℝ) → ℝ) :=
  {g | ∃ (m : ℕ) (a₀ : ℝ) (a : Fin m → ℝ) (F : Fin m → (Fin n → ℝ) → ℝ),
    (∀ j, F j ∈ S) ∧ g = fun x => a₀ + ∑ j : Fin m, a j * F j x}

/-- Neural network pre-activation function class `𝒩_k` (Section 2):
`𝒩_1` is the set of affine functions, and `𝒩_{k+1}` is the set of finite affine combinations of
functions in `𝒩_k^σ`. For `k = 0`, defaults to `∅` (all results use `k ≥ 1`). -/
@[expose] def NN (σ : ℝ → ℝ) (n : ℕ) : ℕ → Set ((Fin n → ℝ) → ℝ)
  | 0 => ∅
  | 1 => NN1 n
  | k + 2 => NNNext (NNSigma σ (NN σ n (k + 1)))

/-- Neural network post-activation node output class `𝒩_k^σ = {σ ∘ f | f ∈ 𝒩_k}` (Section 2). -/
@[expose] def NNSigmaLayer (σ : ℝ → ℝ) (n k : ℕ) : Set ((Fin n → ℝ) → ℝ) :=
  NNSigma σ (NN σ n k)

/-- `𝒩_k^σ ⊆ 𝒩_{k+1}` for every `k ≥ 1`. -/
lemma NNSigmaLayer_subset_NN_succ {σ : ℝ → ℝ} {n k : ℕ} (hk : 1 ≤ k) :
    NNSigmaLayer σ n k ⊆ NN σ n (k + 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  intro G hG
  refine ⟨1, 0, fun _ => 1, fun _ => G, fun _ => hG, ?_⟩
  funext x
  simp

/-- Any finite sum of functions in `𝒩_k^σ` lies in `𝒩_{k+1}` (for `k ≥ 1`). -/
lemma NN_sum_NNSigmaLayer {σ : ℝ → ℝ} {n k N : ℕ} (hk : 1 ≤ k)
    (F : Fin N → (Fin n → ℝ) → ℝ) (hF : ∀ j, F j ∈ NNSigmaLayer σ n k) :
    (fun x => ∑ j : Fin N, F j x) ∈ NN σ n (k + 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  refine ⟨N, 0, fun _ => 1, F, hF, ?_⟩
  funext x
  simp

/-- Every `𝒩_k` (for `k ≥ 1`) is closed under affine combinations `a₀ + a₁ g₁ + a₂ g₂`. -/
lemma NN_affine_comb {σ : ℝ → ℝ} {n k : ℕ} (hk : 1 ≤ k)
    {g₁ g₂ : (Fin n → ℝ) → ℝ} (hg₁ : g₁ ∈ NN σ n k) (hg₂ : g₂ ∈ NN σ n k)
    (a₀ a₁ a₂ : ℝ) :
    (fun x => a₀ + a₁ * g₁ x + a₂ * g₂ x) ∈ NN σ n k := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      obtain ⟨b₀, b, rfl⟩ := hg₁
      obtain ⟨c₀, c, rfl⟩ := hg₂
      refine ⟨a₀ + a₁ * b₀ + a₂ * c₀, fun i => a₁ * b i + a₂ * c i, ?_⟩
      funext x
      simp only [add_mul, mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
      ring
    | succ k'' =>
      obtain ⟨m₁, b₀, b, F₁, hF₁, rfl⟩ := hg₁
      obtain ⟨m₂, c₀, c, F₂, hF₂, rfl⟩ := hg₂
      let a : Fin (m₁ + m₂) → ℝ := Fin.addCases (fun i => a₁ * b i) (fun j => a₂ * c j)
      let F : Fin (m₁ + m₂) → (Fin n → ℝ) → ℝ := Fin.addCases F₁ F₂
      refine ⟨m₁ + m₂, a₀ + a₁ * b₀ + a₂ * c₀, a, F, ?_, ?_⟩
      · intro idx
        refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
        · simpa [F] using hF₁ i
        · simpa [F] using hF₂ j
      · funext x
        rw [Fin.sum_univ_add]
        have h1 : ∑ i : Fin m₁, a (Fin.castAdd m₂ i) * F (Fin.castAdd m₂ i) x =
            a₁ * ∑ i : Fin m₁, b i * F₁ i x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [a, F, mul_assoc]
        have h2 : ∑ j : Fin m₂, a (Fin.natAdd m₁ j) * F (Fin.natAdd m₁ j) x =
            a₂ * ∑ j : Fin m₂, c j * F₂ j x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [a, F, mul_assoc]
        rw [h1, h2]
        ring

/-- Every constant function lies in `𝒩_k` for all `k ≥ 1`. -/
lemma NN_const {σ : ℝ → ℝ} {n k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    (fun _ : Fin n → ℝ => c) ∈ NN σ n k := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero => exact ⟨c, fun _ => 0, by funext x; simp⟩
    | succ k'' => exact ⟨0, c, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, by funext x; simp⟩

/-- If `g ∈ 𝒩_k` (`k ≥ 1`), then `s + t * g ∈ 𝒩_k` for all `s, t ∈ ℝ`. -/
lemma NN_affine_scale {σ : ℝ → ℝ} {n k : ℕ} (hk : 1 ≤ k)
    {g : (Fin n → ℝ) → ℝ} (hg : g ∈ NN σ n k) (s t : ℝ) :
    (fun x => s + t * g x) ∈ NN σ n k := by
  have h := NN_affine_comb hk hg (NN_const hk 0) s t 0
  simpa using h

private lemma continuous_sum_fin {α : Type*} [TopologicalSpace α] {m : ℕ}
    (f : Fin m → α → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => ∑ i : Fin m, f i x) := by
  induction m with
  | zero => simp [continuous_const]
  | succ m ih =>
    simp_rw [Fin.sum_univ_castSucc]
    exact (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)).add (hf (Fin.last m))

/-- Every function in `𝒩_k` is continuous (assuming `σ` is continuous). -/
lemma NN_continuous {σ : ℝ → ℝ} (hσ : Continuous σ) {n k : ℕ}
    {g : (Fin n → ℝ) → ℝ} (hg : g ∈ NN σ n k) : Continuous g := by
  induction k generalizing g with
  | zero => exact False.elim hg
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨a₀, a, rfl⟩ := hg
      refine continuous_const.add (continuous_sum_fin _ fun i => ?_)
      exact continuous_const.mul (continuous_apply i)
    | succ k' =>
      obtain ⟨m, a₀, a, F, hF, rfl⟩ := hg
      refine continuous_const.add (continuous_sum_fin _ fun j => ?_)
      obtain ⟨f, hf, hFeq⟩ := hF j
      rw [hFeq]
      exact continuous_const.mul (hσ.comp (ih hf))

/-- Every function in `𝒩_k^σ` is continuous (assuming `σ` is continuous). -/
lemma NNSigmaLayer_continuous {σ : ℝ → ℝ} (hσ : Continuous σ) {n k : ℕ}
    {G : (Fin n → ℝ) → ℝ} (hG : G ∈ NNSigmaLayer σ n k) : Continuous G := by
  obtain ⟨g, hg, rfl⟩ := hG
  exact hσ.comp (NN_continuous hσ hg)

/-- The subset of `C(K, ℝ)` consisting of restrictions of functions in `𝒩_k` to `K`. -/
@[expose] def nnSetInCK (σ : ℝ → ℝ) {n : ℕ} (K : Set (Fin n → ℝ)) (k : ℕ) : Set C(K, ℝ) :=
  {F | ∃ f ∈ NN σ n k, ∀ x : K, F x = f x.val}

end

end Papers.arxiv_2406_10002
