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

public import Papers.arxiv_2405_15887.Setting
public import Papers.arxiv_2405_15887.Statistics.DesignBased.ProductDesign

/-!
# The estimated mean squared error, under independent coins

Units take the coins of their clusters: `zᵢ = ω(c i)` for independent Bernoulli(`p`) coins `ω`.
With `c = id` this is unit-level randomization; otherwise it is cluster-level randomization. The
file defines the estimators of §3 and Appendix A.1 of the paper.

## Main definitions

* `coinAssign c`: the assignment of units by the coins of their clusters.
* `reads G c i`: the coins that determine `zᵢ` and `eᵢ`.
* `IsLocal G c s L`: every unit has a neighbor and reads at most `s` coins, and each coin is read
  by at most `L` units.
* `varEst`: the variance estimator `v̂(τ̂_h)` of Appendix A.1.
* `slopeHat`, `slopeStar`: the least-squares slope `γ̂` of the outcome on the exposure, and the
  slope `γ*` of the best average linear fit.
* `biasHat`, `mseHat`: the bias signal `b̂(τ̂_h)` of §3 and `M̂(h) = b̂² + v̂`.

## Main results

* `slopeStar_isMin`: `γ*` is the slope of the least-squares line in expectation.
* `pow_le_treat`, `pow_le_ctrl`: the exposure probabilities are at least `q^s`.
* `jointProb_of_disjoint`: units that read disjoint coins have independent exposure events.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased Statistics.DesignBased

namespace TMB

variable {U C : Type*} [DecidableEq U] [DecidableEq C]

/-- Units take the coins of their clusters: `zᵢ = ω(c i)`. -/
def coinAssign (c : U → C) (ω : C → Bool) : U → Bool := fun i => ω (c i)

/-- The coins that determine the assignment and exposure of unit `i`: those of its closed
neighborhood. -/
def reads (G : Graph U) (c : U → C) (i : U) : Finset C := (G.cnbhd i).image c

/-- Every unit has a neighbor and reads at most `s` coins, and each coin is read by at most `L`
units. -/
structure IsLocal [Fintype U] (G : Graph U) (c : U → C) (s L : ℕ) : Prop where
  /-- Every unit has a neighbor. -/
  deg_pos : ∀ i, 0 < G.deg i
  /-- Every unit reads at most `s` coins. -/
  reads_card : ∀ i, (reads G c i).card ≤ s
  /-- Every coin is read by at most `L` units. -/
  readers_card : ∀ k, (readers (reads G c) k).card ≤ L

/-- The average of a statistic over the units. -/
noncomputable def avg [Fintype U] (x : U → ℝ) : ℝ := (1 / (Fintype.card U : ℝ)) * ∑ i, x i

lemma mem_reads_self (G : Graph U) (c : U → C) (i : U) : c i ∈ reads G c i :=
  mem_image_of_mem c (mem_insert_self _ _)

lemma reads_nonempty (G : Graph U) (c : U → C) (i : U) : (reads G c i).Nonempty :=
  ⟨_, mem_reads_self G c i⟩

lemma expo_readsOnly (G : Graph U) (c : U → C) (i : U) :
    ReadsOnly (reads G c i) fun ω => expo G (coinAssign c ω) i := by
  intro ω ω' h
  have hf : (G.N i).filter (fun j => coinAssign c ω j = true)
      = (G.N i).filter (fun j => coinAssign c ω' j = true) :=
    Finset.filter_congr fun j hj => by
      have : ω (c j) = ω' (c j) := h _ (mem_image_of_mem c (mem_insert_of_mem hj))
      simp only [coinAssign, this]
  simp only [expo, nbrCount, hf]

lemma coin_readsOnly (G : Graph U) (c : U → C) (i : U) :
    ReadsOnly (reads G c i) fun ω => coinAssign c ω i :=
  fun _ _ h => h _ (mem_reads_self G c i)

lemma treatEvt_readsOnly (G : Graph U) (c : U → C) (h : ℝ) (i : U) :
    ReadsOnly (reads G c i) fun ω => treatEvt G h i (coinAssign c ω) := fun ω ω' hω => by
  have h1 := expo_readsOnly G c i ω ω' hω
  have h2 := coin_readsOnly G c i ω ω' hω
  simp only at h1 h2
  simp only [treatEvt, h1, h2]

lemma ctrlEvt_readsOnly (G : Graph U) (c : U → C) (h : ℝ) (i : U) :
    ReadsOnly (reads G c i) fun ω => ctrlEvt G h i (coinAssign c ω) := fun ω ω' hω => by
  have h1 := expo_readsOnly G c i ω ω' hω
  have h2 := coin_readsOnly G c i ω ω' hω
  simp only at h1 h2
  simp only [ctrlEvt, h1, h2]

lemma outcome_readsOnly (G : Graph U) (c : U → C) (α : ℝ) (g : Bool → ℝ) (f : ℝ → ℝ)
    (ε : U → ℝ) (i : U) :
    ReadsOnly (reads G c i) fun ω => outcome G α g f ε i (coinAssign c ω) := fun ω ω' hω => by
  have h1 := expo_readsOnly G c i ω ω' hω
  have h2 := coin_readsOnly G c i ω ω' hω
  simp only at h1 h2
  simp only [outcome, h1, h2]

lemma expo_nonneg (G : Graph U) (z : U → Bool) (i : U) : 0 ≤ expo G z i := by
  unfold expo; positivity

lemma expo_le_one (G : Graph U) (z : U → Bool) (i : U) : expo G z i ≤ 1 := by
  unfold expo nbrCount Graph.deg
  exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (Nat.cast_nonneg _)

lemma expo_all_true (G : Graph U) {i : U} (hd : 0 < G.deg i) :
    expo G (fun _ => true) i = 1 := by
  have h1 : nbrCount G true (fun _ => true) i = G.deg i := by
    unfold nbrCount Graph.deg; simp
  unfold expo
  rw [h1, div_self (by exact_mod_cast hd.ne')]

lemma expo_all_false (G : Graph U) (i : U) : expo G (fun _ => false) i = 0 := by
  unfold expo nbrCount; simp

variable [Fintype U] [Fintype C]

/-! ### The estimators -/

section Estimators

variable {Ω : Type*} [Fintype Ω]

/-- The joint probability of exposure condition `σ` for unit `i` and `σ'` for unit `j`. -/
noncomputable def jointProb (D : FiniteDesign Ω) (a : Ω → U → Bool)
    (σ σ' : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)] [∀ i, DecidablePred (σ' i)]
    (i j : U) : ℝ :=
  D.Pr (fun ω => σ i (a ω) ∧ σ' j (a ω))

/-- **Appendix A.1.** The variance estimator `v̂(τ̂_h)` of the threshold-`h` Horvitz-Thompson
estimator, term by term as displayed, with `π¹ᵢ`, `π⁰ᵢ` and `πˣʸᵢⱼ` the exposure probabilities at
threshold `h`. The sums over `j` with `π¹⁰ᵢⱼ > 0` or `π¹⁰ᵢⱼ = 0` include `j = i`, as displayed. -/
noncomputable def varEst (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : Graph U) (h : ℝ)
    (μ : U → (U → Bool) → ℝ) (ω : Ω) : ℝ :=
  let n : ℝ := Fintype.card U
  let I1 := fun i => expInd a (treatEvt G h) i ω
  let I0 := fun i => expInd a (ctrlEvt G h) i ω
  let π1 := expProb D a (treatEvt G h)
  let π0 := expProb D a (ctrlEvt G h)
  let π11 := jointProb D a (treatEvt G h) (treatEvt G h)
  let π00 := jointProb D a (ctrlEvt G h) (ctrlEvt G h)
  let π10 := jointProb D a (treatEvt G h) (ctrlEvt G h)
  let Y := fun i => μ i (a ω)
  ∑ i, I1 i * Y i ^ 2 / (n ^ 2 * π1 i) * (1 / π1 i - 1)
    + ∑ i, ∑ j ∈ univ.filter (· ≠ i),
        I1 i * I1 j * Y i * Y j / (n ^ 2 * π11 i j) * (π11 i j / (π1 i * π1 j) - 1)
    + ∑ i, I0 i * Y i ^ 2 / (n ^ 2 * π0 i) * (1 / π0 i - 1)
    + ∑ i, ∑ j ∈ univ.filter (· ≠ i),
        I0 i * I0 j * Y i * Y j / (n ^ 2 * π00 i j) * (π00 i j / (π0 i * π0 j) - 1)
    - 2 / n ^ 2 * ∑ i, ∑ j ∈ univ.filter (fun j => 0 < π10 i j),
        I1 i * I0 j * Y i * Y j * (1 / (π1 i * π0 j) - 1 / π10 i j)
    + 2 / n ^ 2 * ∑ i, ∑ j ∈ univ.filter (fun j => π10 i j = 0),
        (I1 i * Y i ^ 2 / (2 * π1 i) + I0 j * Y j ^ 2 / (2 * π0 j))

/-- The least-squares slope `γ̂` of the observed outcomes on the exposures, with an intercept. -/
noncomputable def slopeHat (a : Ω → U → Bool) (G : Graph U) (μ : U → (U → Bool) → ℝ)
    (ω : Ω) : ℝ :=
  (avg (fun i => expo G (a ω) i * μ i (a ω))
      - avg (fun i => expo G (a ω) i) * avg (fun i => μ i (a ω)))
    / (avg (fun i => expo G (a ω) i ^ 2) - avg (fun i => expo G (a ω) i) ^ 2)

/-- The slope `γ*` of the best average linear fit of the outcome on the exposure: the slope of
the line minimizing the expected mean squared residual (`slopeStar_isMin`). -/
noncomputable def slopeStar (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : Graph U)
    (μ : U → (U → Bool) → ℝ) : ℝ :=
  (D.E (fun ω => avg fun i => expo G (a ω) i * μ i (a ω))
      - D.E (fun ω => avg fun i => expo G (a ω) i) * D.E (fun ω => avg fun i => μ i (a ω)))
    / (D.E (fun ω => avg fun i => expo G (a ω) i ^ 2)
      - D.E (fun ω => avg fun i => expo G (a ω) i) ^ 2)

/-- The weight `W_h` of the bias signal: `b̂(τ̂_h) = γ̂ W_h`. -/
noncomputable def biasWeight (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : Graph U) (h : ℝ)
    (ω : Ω) : ℝ :=
  avg fun i => (1 - expo G (a ω) i) * expInd a (treatEvt G h) i ω / expProb D a (treatEvt G h) i
    + expo G (a ω) i * expInd a (ctrlEvt G h) i ω / expProb D a (ctrlEvt G h) i

/-- **§3.** The absolute bias signal `b̂(τ̂_h) = (1/n)∑ᵢ (1 − eᵢ)γ̂ 1{zᵢ = 1, eᵢ ≥ h}/π¹ᵢ
+ (1/n)∑ᵢ eᵢ γ̂ 1{zᵢ = 0, eᵢ ≤ 1 − h}/π⁰ᵢ`. -/
noncomputable def biasHat (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : Graph U)
    (μ : U → (U → Bool) → ℝ) (h : ℝ) (ω : Ω) : ℝ :=
  slopeHat a G μ ω * biasWeight D a G h ω

/-- The estimated mean squared error `M̂(h) = b̂(τ̂_h)² + v̂(τ̂_h)`. -/
noncomputable def mseHat (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : Graph U)
    (μ : U → (U → Bool) → ℝ) (h : ℝ) (ω : Ω) : ℝ :=
  biasHat D a G μ h ω ^ 2 + varEst D a G h μ ω

/-- `b̂(τ̂_h)` written out as in §3 of the paper. -/
theorem biasHat_eq (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : Graph U)
    (μ : U → (U → Bool) → ℝ) (h : ℝ) (ω : Ω) :
    biasHat D a G μ h ω
      = 1 / (Fintype.card U : ℝ) * ∑ i, (1 - expo G (a ω) i) * slopeHat a G μ ω
          * expInd a (treatEvt G h) i ω / expProb D a (treatEvt G h) i
        + 1 / (Fintype.card U : ℝ) * ∑ i, expo G (a ω) i * slopeHat a G μ ω
          * expInd a (ctrlEvt G h) i ω / expProb D a (ctrlEvt G h) i := by
  unfold biasHat biasWeight avg
  rw [← mul_add, ← sum_add_distrib, mul_left_comm, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

lemma E_const (D : FiniteDesign Ω) (c : ℝ) : D.E (fun _ => c) = c := by
  unfold FiniteDesign.E; rw [← sum_mul, D.p_sum, one_mul]

/-- **The best average linear fit.** When the exposure varies, the line with slope `γ*` and
intercept `E Ȳ − γ* E ē` minimizes the expected mean squared residual over all lines. -/
theorem slopeStar_isMin [Nonempty U] (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : Graph U)
    (μ : U → (U → Bool) → ℝ)
    (hvar : 0 < D.E (fun ω => avg fun i => expo G (a ω) i ^ 2)
      - D.E (fun ω => avg fun i => expo G (a ω) i) ^ 2) (α' γ' : ℝ) :
    D.E (fun ω => avg fun i => (μ i (a ω) - (D.E (fun ω => avg fun i => μ i (a ω))
        - slopeStar D a G μ * D.E (fun ω => avg fun i => expo G (a ω) i))
        - slopeStar D a G μ * expo G (a ω) i) ^ 2)
      ≤ D.E (fun ω => avg fun i => (μ i (a ω) - α' - γ' * expo G (a ω) i) ^ 2) := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : ∀ x y : ℝ, D.E (fun ω => avg fun i => (μ i (a ω) - x - y * expo G (a ω) i) ^ 2)
      = D.E (fun ω => avg fun i => μ i (a ω) ^ 2) - 2 * x * D.E (fun ω => avg fun i => μ i (a ω))
        - 2 * y * D.E (fun ω => avg fun i => expo G (a ω) i * μ i (a ω)) + x ^ 2
        + 2 * x * y * D.E (fun ω => avg fun i => expo G (a ω) i)
        + y ^ 2 * D.E (fun ω => avg fun i => expo G (a ω) i ^ 2) := by
    intro x y
    have : (fun ω => avg fun i => (μ i (a ω) - x - y * expo G (a ω) i) ^ 2)
        = fun ω => ((((avg fun i => μ i (a ω) ^ 2) - 2 * x * avg fun i => μ i (a ω))
          - 2 * y * avg fun i => expo G (a ω) i * μ i (a ω)) + x ^ 2)
          + 2 * x * y * (avg fun i => expo G (a ω) i)
          + y ^ 2 * avg fun i => expo G (a ω) i ^ 2 := by
      funext ω
      have hx : x ^ 2 = 1 / (Fintype.card U : ℝ) * ∑ _i : U, x ^ 2 := by
        rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
      rw [hx]
      simp only [avg, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [this, D.E_add, D.E_add, D.E_add, D.E_sub, D.E_sub, D.E_const_mul, D.E_const_mul,
      D.E_const_mul, D.E_const_mul, E_const]
  rw [key, key]
  unfold slopeStar
  set my := D.E (fun ω => avg fun i => μ i (a ω))
  set me := D.E (fun ω => avg fun i => expo G (a ω) i)
  set mey := D.E (fun ω => avg fun i => expo G (a ω) i * μ i (a ω))
  set mee := D.E (fun ω => avg fun i => expo G (a ω) i ^ 2)
  have hγ : (mey - me * my) / (mee - me ^ 2) * (mee - me ^ 2) = mey - me * my :=
    div_mul_cancel₀ _ hvar.ne'
  set γs := (mey - me * my) / (mee - me ^ 2)
  have e1 : γs * (γs * (mee - me ^ 2)) = γs * (mey - me * my) := by rw [hγ]
  have e2 : γ' * (γs * (mee - me ^ 2)) = γ' * (mey - me * my) := by rw [hγ]
  have h1 := sq_nonneg (α' - my + γ' * me)
  have h2 := mul_nonneg hvar.le (sq_nonneg (γ' - γs))
  linarith only [e1, e2, h1, h2]

end Estimators

/-! ### Probability floors and independence -/

section Coins

variable {G : Graph U} {c : U → C} {s L : ℕ} {p q : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}

lemma coin_floor (hqp : q ≤ p) (hqp' : q ≤ 1 - p) (b : Bool) :
    q ≤ (coinDesign p hp0 hp1).p b := by cases b <;> assumption

/-- A possible event that reads at most `m` coins has probability at least `q^m`. -/
lemma pow_le_Pr (hq0 : 0 < q) (hqp : q ≤ p) (hqp' : q ≤ 1 - p) {S : Finset C} {m : ℕ}
    (hS : S.card ≤ m) (A : (C → Bool) → Prop) [DecidablePred A] (hA : ReadsOnly S A)
    (ω₀ : C → Bool) (h₀ : A ω₀) : q ^ m ≤ (bernUniform C p hp0 hp1).Pr A :=
  (pow_le_pow_of_le_one hq0.le (by linarith) hS).trans
    (pow_le_Pr_of_agree (fun _ => coinDesign p hp0 hp1) hq0.le
      (fun _ => coin_floor hqp hqp') S ω₀ A fun ω h => by rw [hA ω ω₀ h]; exact h₀)

lemma pow_le_treat (hG : IsLocal G c s L) (hq0 : 0 < q) (hqp : q ≤ p) (hqp' : q ≤ 1 - p)
    {h : ℝ} (hh : h ≤ 1) (i : U) :
    q ^ s ≤ expProb (bernUniform C p hp0 hp1) (coinAssign c) (treatEvt G h) i :=
  pow_le_Pr hq0 hqp hqp' (hG.reads_card i) _ (treatEvt_readsOnly G c h i) (fun _ => true)
    ⟨rfl, by change h ≤ expo G (fun _ => true) i; rwa [expo_all_true G (hG.deg_pos i)]⟩

lemma pow_le_ctrl (hG : IsLocal G c s L) (hq0 : 0 < q) (hqp : q ≤ p) (hqp' : q ≤ 1 - p)
    {h : ℝ} (hh : h ≤ 1) (i : U) :
    q ^ s ≤ expProb (bernUniform C p hp0 hp1) (coinAssign c) (ctrlEvt G h) i :=
  pow_le_Pr hq0 hqp hqp' (hG.reads_card i) _ (ctrlEvt_readsOnly G c h i) (fun _ => false)
    ⟨rfl, by change expo G (fun _ => false) i ≤ 1 - h; rw [expo_all_false]; linarith⟩

omit [Fintype U] in
/-- Exposure events of units that read disjoint coins are independent. -/
lemma jointProb_of_disjoint {σ σ' : U → (U → Bool) → Prop} [∀ i, DecidablePred (σ i)]
    [∀ i, DecidablePred (σ' i)]
    (hσ : ∀ i, ReadsOnly (reads G c i) fun ω => σ i (coinAssign c ω))
    (hσ' : ∀ i, ReadsOnly (reads G c i) fun ω => σ' i (coinAssign c ω)) {i j : U}
    (hd : Disjoint (reads G c i) (reads G c j)) :
    jointProb (bernUniform C p hp0 hp1) (coinAssign c) σ σ' i j
      = expProb (bernUniform C p hp0 hp1) (coinAssign c) σ i
        * expProb (bernUniform C p hp0 hp1) (coinAssign c) σ' j := by
  have h := E_mul_of_disjoint (fun _ : C => coinDesign p hp0 hp1) hd
    (F := expInd (coinAssign c) σ i) (G := expInd (coinAssign c) σ' j)
    (fun ω ω' h => by
      have := hσ i ω ω' h
      simp only at this
      simp only [expInd, FiniteDesign.ind, this])
    (fun ω ω' h => by
      have := hσ' j ω ω' h
      simp only at this
      simp only [expInd, FiniteDesign.ind, this])
  refine Eq.trans ?_ h
  unfold jointProb FiniteDesign.Pr
  congr 1
  funext ω
  simp only [FiniteDesign.ind, expInd]
  by_cases h1 : σ i (coinAssign c ω) <;> by_cases h2 : σ' j (coinAssign c ω) <;> simp [h1, h2]

/-- A joint exposure event of two units is impossible or has probability at least `q^(2s)`. -/
lemma jointProb_floor (hG : IsLocal G c s L) (hq0 : 0 < q) (hqp : q ≤ p) (hqp' : q ≤ 1 - p)
    {σ σ' : U → (U → Bool) → Prop} [∀ i, DecidablePred (σ i)] [∀ i, DecidablePred (σ' i)]
    (hσ : ∀ i, ReadsOnly (reads G c i) fun ω => σ i (coinAssign c ω))
    (hσ' : ∀ i, ReadsOnly (reads G c i) fun ω => σ' i (coinAssign c ω)) {i j : U}
    (ω₀ : C → Bool) (h1 : σ i (coinAssign c ω₀)) (h2 : σ' j (coinAssign c ω₀)) :
    q ^ (2 * s) ≤ jointProb (bernUniform C p hp0 hp1) (coinAssign c) σ σ' i j := by
  refine pow_le_Pr hq0 hqp hqp' (S := reads G c i ∪ reads G c j)
    ((card_union_le _ _).trans (by have := hG.reads_card i; have := hG.reads_card j; omega))
    _ (fun ω ω' h => ?_) ω₀ ⟨h1, h2⟩
  have e1 := hσ i ω ω' fun k hk => h k (mem_union_left _ hk)
  have e2 := hσ' j ω ω' fun k hk => h k (mem_union_right _ hk)
  simp only at e1 e2
  simp only [e1, e2]

omit [DecidableEq U] [Fintype U] in
lemma expInd_mem {Ω : Type*} (a : Ω → U → Bool) (σ : U → (U → Bool) → Prop)
    [∀ i, DecidablePred (σ i)] (i : U) (ω : Ω) : 0 ≤ expInd a σ i ω ∧ expInd a σ i ω ≤ 1 := by
  unfold expInd FiniteDesign.ind; split_ifs <;> norm_num

end Coins

end TMB

end Papers.arxiv_2405_15887
