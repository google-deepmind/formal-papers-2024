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

public import Papers.arxiv_2405_15887.VarianceBounds
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Concentration of the bias signal

The bias signal `b̂(τ̂_h) = γ̂ W_h` is a smooth function of five averages of local statistics, each
of which concentrates by McDiarmid's inequality.

## Main results

* `expo_variation_ge`: the expected spread of the exposures is at least `q^s / 2`, so the
  population slope `γ*` is well defined.
* `slope_mul_close`: the perturbation bound for `γ̂ W_h` in the five averages.
* `Pr_biasHat_dev_le`: `P(|b̂ − γ* E W_h| ≥ r) ≤ 10 exp(−κ n r²)` for `0 < r ≤ r₀`, with a rate
  `κ = devRate B q s L r₀` that does not depend on `n`, the graph or the threshold.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased Statistics.DesignBased

namespace TMB

/-! ### Elementary probability -/

section Pr

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

lemma Pr_mono {A B : Ω → Prop} [DecidablePred A] [DecidablePred B] (h : ∀ ω, A ω → B ω) :
    D.Pr A ≤ D.Pr B := by
  refine D.E_mono fun ω => ?_
  unfold FiniteDesign.ind
  by_cases hA : A ω
  · rw [ite_eq_left hA, ite_eq_left (h ω hA)]
  · rw [ite_eq_right hA]; split_ifs <;> norm_num

lemma Pr_le_one (A : Ω → Prop) [DecidablePred A] : D.Pr A ≤ 1 := by
  refine (D.E_mono (Y := fun _ => 1) fun ω => ?_).trans (E_const D 1).le
  unfold FiniteDesign.ind; split_ifs <;> norm_num

lemma Pr_or_le (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    D.Pr (fun ω => A ω ∨ B ω) ≤ D.Pr A + D.Pr B := by
  unfold FiniteDesign.Pr
  rw [← D.E_add]
  refine D.E_mono fun ω => ?_
  unfold FiniteDesign.ind
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB]

lemma abs_E_le {X : Ω → ℝ} {B : ℝ} (h : ∀ ω, |X ω| ≤ B) : |D.E X| ≤ B := by
  rw [abs_le]
  constructor
  · calc -B = D.E fun _ => -B := (E_const D _).symm
      _ ≤ D.E X := D.E_mono fun ω => (abs_le.mp (h ω)).1
  · calc D.E X ≤ D.E fun _ => B := D.E_mono fun ω => (abs_le.mp (h ω)).2
      _ = B := E_const D _

end Pr

lemma abs_avg_le {U : Type*} [Fintype U] [Nonempty U] {x : U → ℝ} {B : ℝ} (h : ∀ i, |x i| ≤ B) :
    |avg x| ≤ B := by
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  unfold avg
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (Fintype.card U : ℝ))]
  calc 1 / (Fintype.card U : ℝ) * |∑ i, x i| ≤ 1 / (Fintype.card U : ℝ) * ∑ _i : U, B :=
        mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i))
          (by positivity)
    _ = B := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp

lemma avg_nonneg {U : Type*} [Fintype U] {x : U → ℝ} (h : ∀ i, 0 ≤ x i) : 0 ≤ avg x :=
  mul_nonneg (by positivity) (sum_nonneg fun i _ => h i)

/-! ### The perturbation bound -/

/-- The Lipschitz constant of `γ̂ W_h` in the five averages, for outcomes bounded by `B`, weights
bounded by `R`, and exposure spread at least `κ`. -/
noncomputable def lipConst (B R κ : ℝ) : ℝ :=
  R * ((2 + B) * 2 / κ + 12 * B / κ ^ 2) + 2 * B / κ

lemma lipConst_pos {B R κ : ℝ} (hB : 0 ≤ B) (hR : 0 < R) (hκ : 0 < κ) : 0 < lipConst B R κ := by
  unfold lipConst; positivity

lemma slope_mul_close {x1 x2 x3 x4 x5 m1 m2 m3 m4 m5 B R κ t : ℝ} (hκ : 0 < κ)
    (h1 : |x1 - m1| ≤ t) (h2 : |x2 - m2| ≤ t) (h3 : |x3 - m3| ≤ t) (h4 : |x4 - m4| ≤ t)
    (h5 : |x5 - m5| ≤ t) (hx2 : |x2| ≤ 1) (hx3 : |x3| ≤ B) (hx5 : |x5| ≤ R) (hm1 : |m1| ≤ B)
    (hm2 : |m2| ≤ 1) (hm3 : |m3| ≤ B) (hvar : κ ≤ m4 - m2 ^ 2) (ht : 6 * t ≤ κ) :
    |(x1 - x2 * x3) / (x4 - x2 ^ 2) * x5 - (m1 - m2 * m3) / (m4 - m2 ^ 2) * m5|
      ≤ lipConst B R κ * t := by
  have ht0 : 0 ≤ t := (abs_nonneg _).trans h1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hx3
  have hR0 : 0 ≤ R := (abs_nonneg _).trans hx5
  set N' := x1 - x2 * x3 with hN'
  set N := m1 - m2 * m3 with hN
  set V' := x4 - x2 ^ 2 with hV'
  set V := m4 - m2 ^ 2 with hV
  have dN : |N' - N| ≤ (2 + B) * t := by
    have e : N' - N = (x1 - m1) - (x2 - m2) * x3 - m2 * (x3 - m3) := by rw [hN', hN]; ring
    have a1 : |(x2 - m2) * x3| ≤ t * B := by
      rw [abs_mul]; exact mul_le_mul h2 hx3 (abs_nonneg _) ht0
    have a2 : |m2 * (x3 - m3)| ≤ 1 * t := by
      rw [abs_mul]; exact mul_le_mul hm2 h3 (abs_nonneg _) zero_le_one
    rw [e]
    have b1 := abs_sub ((x1 - m1) - (x2 - m2) * x3) (m2 * (x3 - m3))
    have b2 := abs_sub (x1 - m1) ((x2 - m2) * x3)
    linarith
  have dV : |V' - V| ≤ 3 * t := by
    have e : V' - V = (x4 - m4) - (x2 - m2) * (x2 + m2) := by rw [hV', hV]; ring
    have a1 : |(x2 - m2) * (x2 + m2)| ≤ t * 2 := by
      rw [abs_mul]
      exact mul_le_mul h2 ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) ht0
    rw [e]
    have b1 := abs_sub (x4 - m4) ((x2 - m2) * (x2 + m2))
    linarith
  have hV0 : 0 < V := hκ.trans_le hvar
  have hV'k : κ / 2 ≤ V' := by linarith [(abs_le.mp dV).1]
  have hV'0 : 0 < V' := by linarith
  have hNB : |N| ≤ 2 * B := by
    have a1 : |m2 * m3| ≤ 1 * B := by
      rw [abs_mul]; exact mul_le_mul hm2 hm3 (abs_nonneg _) zero_le_one
    have b1 := abs_sub m1 (m2 * m3)
    rw [hN]; linarith
  have dγ : |N' / V' - N / V| ≤ ((2 + B) * 2 / κ + 12 * B / κ ^ 2) * t := by
    have e : N' / V' - N / V = (N' - N) / V' + N * (V - V') / (V' * V) := by
      field_simp; ring
    have a1 : |(N' - N) / V'| ≤ (2 + B) * t / (κ / 2) := by
      rw [abs_div, abs_of_pos hV'0]
      exact div_le_div₀ (by positivity) dN (by positivity) hV'k
    have a2 : |N * (V - V') / (V' * V)| ≤ (2 * B) * (3 * t) / (κ / 2 * κ) := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hV'0 hV0), abs_sub_comm V V']
      exact div_le_div₀ (by positivity) (mul_le_mul hNB dV (abs_nonneg _) (by positivity))
        (by positivity) (mul_le_mul hV'k hvar hκ.le hV'0.le)
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add a1 a2).trans_eq ?_)
    field_simp; ring
  have hγ : |N / V| ≤ 2 * B / κ := by
    rw [abs_div, abs_of_pos hV0]
    exact div_le_div₀ (by positivity) hNB hκ hvar
  have e : N' / V' * x5 - N / V * m5 = (N' / V' - N / V) * x5 + N / V * (x5 - m5) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have c1 : |N' / V' - N / V| * |x5| ≤ ((2 + B) * 2 / κ + 12 * B / κ ^ 2) * t * R :=
    mul_le_mul dγ hx5 (abs_nonneg _) (by positivity)
  have c2 : |N / V| * |x5 - m5| ≤ 2 * B / κ * t :=
    mul_le_mul hγ h5 (abs_nonneg _) (by positivity)
  unfold lipConst
  linarith

/-! ### The spread of the exposures -/

variable {U C : Type*} [DecidableEq U] [DecidableEq C] [Fintype U] [Fintype C] [Nonempty U]
  {G : Graph U} {c : U → C} {s L : ℕ} {p q : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}

omit [Nonempty U] in
/-- Each unit's exposure has variance at least `q^s / 2`: it is `1` and `0` with probability at
least `q^s` each. -/
lemma expo_var_ge (hG : IsLocal G c s L) (hq0 : 0 < q) (hqp : q ≤ p) (hqp' : q ≤ 1 - p) (i : U) :
    q ^ s / 2 ≤ (bernUniform C p hp0 hp1).E (fun ω => expo G (coinAssign c ω) i ^ 2)
      - (bernUniform C p hp0 hp1).E (fun ω => expo G (coinAssign c ω) i) ^ 2 := by
  classical
  set D := bernUniform C p hp0 hp1
  set m := D.E (fun ω => expo G (coinAssign c ω) i) with hm
  have hr := expo_readsOnly G c i
  have p1 : q ^ s ≤ D.Pr (fun ω => expo G (coinAssign c ω) i = 1) :=
    pow_le_Pr hq0 hqp hqp' (hG.reads_card i) _ (fun ω ω' h => by
      have := hr ω ω' h
      simp only at this
      simp only [this]) (fun _ => true) (expo_all_true G (hG.deg_pos i))
  have p0 : q ^ s ≤ D.Pr (fun ω => expo G (coinAssign c ω) i = 0) :=
    pow_le_Pr hq0 hqp hqp' (hG.reads_card i) _ (fun ω ω' h => by
      have := hr ω ω' h
      simp only at this
      simp only [this]) (fun _ => false) (expo_all_false G i)
  have e : D.E (fun ω => expo G (coinAssign c ω) i ^ 2) - m ^ 2
      = D.E (fun ω => (expo G (coinAssign c ω) i - m) ^ 2) := by
    have : (fun ω => (expo G (coinAssign c ω) i - m) ^ 2)
        = fun ω => (expo G (coinAssign c ω) i ^ 2 - 2 * m * expo G (coinAssign c ω) i) + m ^ 2 := by
      funext ω; ring
    rw [this, D.E_add, D.E_sub, D.E_const_mul, E_const, ← hm]; ring
  have low : (1 - m) ^ 2 * D.Pr (fun ω => expo G (coinAssign c ω) i = 1)
      + m ^ 2 * D.Pr (fun ω => expo G (coinAssign c ω) i = 0)
      ≤ D.E (fun ω => (expo G (coinAssign c ω) i - m) ^ 2) := by
    unfold FiniteDesign.Pr
    rw [← D.E_const_mul, ← D.E_const_mul, ← D.E_add]
    refine D.E_mono fun ω => ?_
    unfold FiniteDesign.ind
    by_cases h1 : expo G (coinAssign c ω) i = 1
    · simp [h1]
    · by_cases h0 : expo G (coinAssign c ω) i = 0
      · simp [h0]
      · simp only [h1, h0, ite_false, mul_zero, add_zero]; positivity
  rw [e]
  have hq : 0 < q ^ s := by positivity
  nlinarith [mul_le_mul_of_nonneg_left p1 (sq_nonneg (1 - m)),
    mul_le_mul_of_nonneg_left p0 (sq_nonneg m), mul_nonneg hq.le (sq_nonneg (1 - 2 * m))]

/-- The expected spread of the exposures is at least `q^s / 2`. -/
theorem expo_variation_ge (hG : IsLocal G c s L) (hq0 : 0 < q) (hqp : q ≤ p) (hqp' : q ≤ 1 - p) :
    q ^ s / 2 ≤ (bernUniform C p hp0 hp1).E
        (fun ω => avg fun i => expo G (coinAssign c ω) i ^ 2)
      - (bernUniform C p hp0 hp1).E (fun ω => avg fun i => expo G (coinAssign c ω) i) ^ 2 := by
  set D := bernUniform C p hp0 hp1
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  unfold avg
  rw [D.E_const_mul, D.E_const_mul, D.E_sum, D.E_sum]
  set m : U → ℝ := fun i => D.E (fun ω => expo G (coinAssign c ω) i) with hm
  have hcs : (∑ i, m i) ^ 2 ≤ Fintype.card U * ∑ i, m i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset U)) (f := m)
    rwa [card_univ] at this
  have hsum : Fintype.card U * (q ^ s / 2) ≤ ∑ i,
      (D.E (fun ω => expo G (coinAssign c ω) i ^ 2) - m i ^ 2) := by
    calc Fintype.card U * (q ^ s / 2) = ∑ _i : U, q ^ s / 2 := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun i _ => expo_var_ge hG hq0 hqp hqp' i
  rw [sum_sub_distrib] at hsum
  have h2 : (1 / (Fintype.card U : ℝ) * ∑ i, m i) ^ 2
      ≤ 1 / (Fintype.card U : ℝ) * ∑ i, m i ^ 2 := by
    rw [mul_pow]
    calc (1 / (Fintype.card U : ℝ)) ^ 2 * (∑ i, m i) ^ 2
        ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * (Fintype.card U * ∑ i, m i ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = _ := by field_simp
  have h3 : q ^ s / 2 ≤ 1 / (Fintype.card U : ℝ)
      * (∑ i, D.E (fun ω => expo G (coinAssign c ω) i ^ 2) - ∑ i, m i ^ 2) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hn]; linarith
  rw [mul_sub] at h3
  linarith

/-! ### Concentration of the bias signal -/

/-- The rate in `Pr_biasHat_dev_le`. It depends on the outcome bound `B`, the coin floor `q`, the
locality constants `s`, `L`, and the largest deviation `r₀` considered. -/
noncomputable def devRate (B q : ℝ) (s L : ℕ) (r₀ : ℝ) : ℝ :=
  min 1 (q ^ s / 2 * lipConst B (q ^ s)⁻¹ (q ^ s / 2) / (3 * r₀)) ^ 2
    / (8 * lipConst B (q ^ s)⁻¹ (q ^ s / 2) ^ 2 * (B + (q ^ s)⁻¹) ^ 2 * L * s)

lemma devRate_pos {B q r₀ : ℝ} {s L : ℕ} (hB : 0 ≤ B) (hq : 0 < q) (hs : 0 < s) (hL : 0 < L)
    (hr : 0 < r₀) : 0 < devRate B q s L r₀ := by
  have h1 : 0 < q ^ s := by positivity
  have h2 := lipConst_pos hB (inv_pos.mpr h1) (half_pos h1)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  unfold devRate
  have : 0 < min 1 (q ^ s / 2 * lipConst B (q ^ s)⁻¹ (q ^ s / 2) / (3 * r₀)) :=
    lt_min one_pos (by positivity)
  positivity

omit [Nonempty U] in
lemma biasWeight_term_mem (hG : IsLocal G c s L) (hq0 : 0 < q) (hqp : q ≤ p) (hqp' : q ≤ 1 - p)
    {h : ℝ} (hh : h ≤ 1) (i : U) (ω : C → Bool) :
    |(1 - expo G (coinAssign c ω) i) * expInd (coinAssign c) (treatEvt G h) i ω
        / expProb (bernUniform C p hp0 hp1) (coinAssign c) (treatEvt G h) i
      + expo G (coinAssign c ω) i * expInd (coinAssign c) (ctrlEvt G h) i ω
        / expProb (bernUniform C p hp0 hp1) (coinAssign c) (ctrlEvt G h) i| ≤ (q ^ s)⁻¹ := by
  have hr : 0 < q ^ s := by positivity
  have h1 := div_mem_of_floor (expInd_mem (coinAssign c) (treatEvt G h) i ω) hr
    (pow_le_treat (hp0 := hp0) (hp1 := hp1) hG hq0 hqp hqp' hh i)
  have h2 := div_mem_of_floor (expInd_mem (coinAssign c) (ctrlEvt G h) i ω) hr
    (pow_le_ctrl (hp0 := hp0) (hp1 := hp1) hG hq0 hqp hqp' hh i)
  have e0 := expo_nonneg G (coinAssign c ω) i
  have e1 := expo_le_one G (coinAssign c ω) i
  rw [mul_div_assoc, mul_div_assoc, abs_of_nonneg (add_nonneg
    (mul_nonneg (by linarith) h1.1) (mul_nonneg e0 h2.1))]
  nlinarith [mul_le_mul_of_nonneg_left h1.2 (by linarith : 0 ≤ 1 - expo G (coinAssign c ω) i),
    mul_le_mul_of_nonneg_left h2.2 e0]

/-- **Concentration of the bias signal.** For outcomes bounded by `B` that depend on the coins a
unit reads, `P(|b̂(τ̂_h) − γ* E W_h| ≥ r) ≤ 10 exp(−κ n r²)` for `0 < r ≤ r₀`, with
`κ = devRate B q s L r₀`. -/
theorem Pr_biasHat_dev_le (hG : IsLocal G c s L) (hq0 : 0 < q) (hqp : q ≤ p) (hqp' : q ≤ 1 - p)
    (hs : 0 < s) (hL : 0 < L) {h : ℝ} (hh : h ≤ 1) (μ : U → (U → Bool) → ℝ) {B : ℝ}
    (hμ : ∀ i, ReadsOnly (reads G c i) fun ω => μ i (coinAssign c ω)) (hB : ∀ i z, |μ i z| ≤ B)
    {r r₀ : ℝ} (hr : 0 < r) (hr₀ : r ≤ r₀) :
    (bernUniform C p hp0 hp1).Pr (fun ω =>
        r ≤ |biasHat (bernUniform C p hp0 hp1) (coinAssign c) G μ h ω
          - slopeStar (bernUniform C p hp0 hp1) (coinAssign c) G μ
            * (bernUniform C p hp0 hp1).E
                (biasWeight (bernUniform C p hp0 hp1) (coinAssign c) G h)|)
      ≤ 10 * Real.exp (-(devRate B q s L r₀ * Fintype.card U * r ^ 2)) := by
  classical
  set D := bernUniform C p hp0 hp1 with hD
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hB0 : 0 ≤ B := by
    obtain ⟨i⟩ := ‹Nonempty U›
    exact (abs_nonneg _).trans (hB i fun _ => true)
  have hqs : 0 < q ^ s := by positivity
  have hR1 : 1 ≤ (q ^ s)⁻¹ := (one_le_inv₀ hqs).mpr (pow_le_one₀ hq0.le (by linarith))
  set R := (q ^ s)⁻¹ with hR
  set κ := q ^ s / 2 with hκ
  have hκ0 : 0 < κ := half_pos hqs
  set K := lipConst B R κ with hK
  have hK0 : 0 < K := lipConst_pos hB0 (by linarith) hκ0
  set θ := min 1 (κ * K / (3 * r₀)) with hθ
  have hr₀0 : 0 < r₀ := hr.trans_le hr₀
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  -- the deviation of each average that is allowed
  set t := θ * r / (2 * K) with ht
  have ht0 : 0 < t := by positivity
  have hKt : K * t = θ * r / 2 := by rw [ht]; field_simp
  have h6t : 6 * t ≤ κ := by
    have h1 : θ * r ≤ κ * K / 3 := by
      calc θ * r ≤ κ * K / (3 * r₀) * r₀ :=
            mul_le_mul (min_le_right _ _) hr₀ hr.le (by positivity)
        _ = κ * K / 3 := by field_simp
    rw [ht, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  set M := B + R with hM
  have hM0 : 0 < M := by linarith
  -- the five local statistics
  let e : U → (C → Bool) → ℝ := fun i ω => expo G (coinAssign c ω) i
  let Y : U → (C → Bool) → ℝ := fun i ω => μ i (coinAssign c ω)
  let W : U → (C → Bool) → ℝ := fun i ω =>
    (1 - expo G (coinAssign c ω) i) * expInd (coinAssign c) (treatEvt G h) i ω
        / expProb D (coinAssign c) (treatEvt G h) i
      + expo G (coinAssign c ω) i * expInd (coinAssign c) (ctrlEvt G h) i ω
        / expProb D (coinAssign c) (ctrlEvt G h) i
  have he : ∀ i ω, |e i ω| ≤ 1 := fun i ω => by
    rw [abs_of_nonneg (expo_nonneg _ _ _)]; exact expo_le_one _ _ _
  have hY : ∀ i ω, |Y i ω| ≤ B := fun i ω => hB i _
  have heY : ∀ i ω, |e i ω * Y i ω| ≤ B := fun i ω => by
    rw [abs_mul]
    calc |e i ω| * |Y i ω| ≤ 1 * B := mul_le_mul (he i ω) (hY i ω) (abs_nonneg _) zero_le_one
      _ = B := one_mul _
  have he2 : ∀ i ω, |e i ω ^ 2| ≤ 1 := fun i ω => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (he i ω)
  have hW : ∀ i ω, |W i ω| ≤ R := fun i ω => biasWeight_term_mem hG hq0 hqp hqp' hh i ω
  have re : ∀ i, ReadsOnly (reads G c i) (e i) := expo_readsOnly G c
  have rY : ∀ i, ReadsOnly (reads G c i) (Y i) := hμ
  have dev : ∀ X : U → (C → Bool) → ℝ, (∀ i, ReadsOnly (reads G c i) (X i)) →
      (∀ i ω, |X i ω| ≤ M) →
      D.Pr (fun ω => t ≤ |avg (fun i => X i ω) - D.E (fun ω => avg fun i => X i ω)|)
        ≤ 2 * Real.exp (-(devRate B q s L r₀ * Fintype.card U * r ^ 2)) := by
    intro X hX hXM
    refine (Pr_avg_dev_le (reads G c) (fun _ => coinDesign p hp0 hp1) X hX hM0 hXM
      (reads_nonempty G c) hs hL hG.reads_card hG.readers_card ht0.le).trans_eq ?_
    congr 3
    have : devRate B q s L r₀ = θ ^ 2 / (8 * K ^ 2 * M ^ 2 * L * s) := rfl
    rw [this, ht]
    field_simp
    ring
  have d1 := dev (fun i ω => e i ω * Y i ω)
    (fun i ω ω' h => by simp only [re i ω ω' h, rY i ω ω' h]) fun i ω => by linarith [heY i ω]
  have d2 := dev e re fun i ω => by linarith [he i ω]
  have d3 := dev Y rY fun i ω => by linarith [hY i ω]
  have d4 := dev (fun i ω => e i ω ^ 2) (fun i ω ω' h => by simp only [re i ω ω' h])
    fun i ω => by linarith [he2 i ω]
  have d5 := dev W (fun i ω ω' hω => by
      have h1 := treatEvt_readsOnly G c h i ω ω' hω
      have h2 := ctrlEvt_readsOnly G c h i ω ω' hω
      have h3 := expo_readsOnly G c i ω ω' hω
      simp only at h1 h2 h3
      simp only [W, expInd, FiniteDesign.ind, h1, h2, h3]) fun i ω => by linarith [hW i ω]
  have hvar : κ ≤ D.E (fun ω => avg fun i => e i ω ^ 2) - D.E (fun ω => avg fun i => e i ω) ^ 2 :=
    expo_variation_ge hG hq0 hqp hqp'
  -- off the five events the bias signal is close
  have hsub : ∀ ω, r ≤ |biasHat D (coinAssign c) G μ h ω - slopeStar D (coinAssign c) G μ
        * D.E (biasWeight D (coinAssign c) G h)| →
      (t ≤ |avg (fun i => e i ω * Y i ω) - D.E (fun ω => avg fun i => e i ω * Y i ω)|
        ∨ t ≤ |avg (fun i => e i ω) - D.E (fun ω => avg fun i => e i ω)|
        ∨ t ≤ |avg (fun i => Y i ω) - D.E (fun ω => avg fun i => Y i ω)|
        ∨ t ≤ |avg (fun i => e i ω ^ 2) - D.E (fun ω => avg fun i => e i ω ^ 2)|
        ∨ t ≤ |avg (fun i => W i ω) - D.E (fun ω => avg fun i => W i ω)|) := by
    intro ω hω
    by_contra hne
    push Not at hne
    obtain ⟨g1, g2, g3, g4, g5⟩ := hne
    have hclose := slope_mul_close hκ0 g1.le g2.le g3.le g4.le g5.le
      (abs_avg_le fun i => he i ω) (abs_avg_le fun i => hY i ω) (abs_avg_le fun i => hW i ω)
      (abs_E_le D fun ω => abs_avg_le fun i => heY i ω)
      (abs_E_le D fun ω => abs_avg_le fun i => he i ω)
      (abs_E_le D fun ω => abs_avg_le fun i => hY i ω) hvar h6t
    have h1 : r ≤ K * t := hω.trans hclose
    rw [hKt] at h1
    nlinarith
  refine (Pr_mono D hsub).trans ?_
  refine (Pr_or_le D _ _).trans ?_
  have s2 := Pr_or_le D (fun ω => t ≤ |avg (fun i => e i ω) - D.E (fun ω => avg fun i => e i ω)|)
    (fun ω => t ≤ |avg (fun i => Y i ω) - D.E (fun ω => avg fun i => Y i ω)|
        ∨ t ≤ |avg (fun i => e i ω ^ 2) - D.E (fun ω => avg fun i => e i ω ^ 2)|
        ∨ t ≤ |avg (fun i => W i ω) - D.E (fun ω => avg fun i => W i ω)|)
  have s3 := Pr_or_le D (fun ω => t ≤ |avg (fun i => Y i ω) - D.E (fun ω => avg fun i => Y i ω)|)
    (fun ω => t ≤ |avg (fun i => e i ω ^ 2) - D.E (fun ω => avg fun i => e i ω ^ 2)|
        ∨ t ≤ |avg (fun i => W i ω) - D.E (fun ω => avg fun i => W i ω)|)
  have s4 := Pr_or_le D
    (fun ω => t ≤ |avg (fun i => e i ω ^ 2) - D.E (fun ω => avg fun i => e i ω ^ 2)|)
    (fun ω => t ≤ |avg (fun i => W i ω) - D.E (fun ω => avg fun i => W i ω)|)
  linarith

end TMB

end Papers.arxiv_2405_15887
