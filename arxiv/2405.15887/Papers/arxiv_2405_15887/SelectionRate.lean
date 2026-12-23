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

public import Papers.arxiv_2405_15887.Concentration
public import Papers.arxiv_2405_15887.Selection

/-!
# The exponential bound for the selected threshold

The proofs of the second inequalities of Theorem 1 and Corollary 1, for independent coins shared
by clusters of units, with an unspecified rate that does not depend on the population.

The paper reduces the deviation of the bias signal `b̂ = γ̂ W_h` to that of the slope `γ̂`, a step
that is not a valid inclusion (`step_slope_counterexample`). Here the deviation of `b̂` is bounded
directly (`Pr_biasHat_dev_le`). The variance terms need no concentration: `v̂` and the true
variance are both `O(1/n)` for every assignment.

## Main definitions

* `fitOutcome`: the best average linear fit `α + g(zᵢ) + γ* eᵢ`.
* `mseStar`, `mseTrue`: `M*(h)` and `M**(h)`, the true mean squared errors of `τ̂_h` under the
  best average linear fit and under the outcome model.
* `biasStar`, `biasTrue`: the corresponding biases `b*` and `b**`.

## Main results

* `Pr_mse_dev_le`: the deviation bound at one threshold.
* `exists_rate_mseStar`: Theorem 1's second inequality, up to the value of the rate.
* `exists_rate_mseTrue`: Corollary 1's second inequality, up to the value of the rate.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased Statistics.DesignBased

namespace TMB

/-! ### The criteria -/

section Criteria

variable {U Ω : Type*} [DecidableEq U] [Fintype U] [Fintype Ω]

/-- The best average linear fit `α + g(zᵢ) + γ* eᵢ` of the outcomes `α + g(zᵢ) + f(eᵢ) + εᵢ`. As
`zᵢ` is binary, `α + g(zᵢ)` is `α' + βzᵢ` with `α' = α + g(0)` and `β = g(1) − g(0)`. -/
noncomputable def fitOutcome (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : Graph U) (α : ℝ)
    (g : Bool → ℝ) (f : ℝ → ℝ) (ε : U → ℝ) : U → (U → Bool) → ℝ :=
  outcome G α g (fun e => slopeStar D a G (outcome G α g f ε) * e) fun _ => 0

/-- The bias `b*(τ̂_h)` of `τ̂_h` under the best average linear fit. -/
noncomputable def biasStar (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : Graph U) (α : ℝ)
    (g : Bool → ℝ) (f : ℝ → ℝ) (ε : U → ℝ) (h : ℝ) : ℝ :=
  D.E (htH D a G h (fitOutcome D a G α g f ε)) - ate (fitOutcome D a G α g f ε)

/-- `M*(h)`: the true mean squared error of `τ̂_h` under the best average linear fit. -/
noncomputable def mseStar (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : Graph U) (α : ℝ)
    (g : Bool → ℝ) (f : ℝ → ℝ) (ε : U → ℝ) (h : ℝ) : ℝ :=
  mse D a G (fitOutcome D a G α g f ε) h

/-- The true bias `b**(τ̂_h)` of `τ̂_h`. -/
noncomputable def biasTrue (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : Graph U) (α : ℝ)
    (g : Bool → ℝ) (f : ℝ → ℝ) (ε : U → ℝ) (h : ℝ) : ℝ :=
  D.E (htH D a G h (outcome G α g f ε)) - ate (outcome G α g f ε)

/-- `M**(h)`: the true mean squared error of `τ̂_h`. -/
noncomputable def mseTrue (D : FiniteDesign Ω) (a : Ω → U → Bool) (G : Graph U) (α : ℝ)
    (g : Bool → ℝ) (f : ℝ → ℝ) (ε : U → ℝ) (h : ℝ) : ℝ :=
  mse D a G (outcome G α g f ε) h

end Criteria

/-- `min(1, 10 e^{−x}) ≤ e^{1 − x/4}`. -/
lemma absorb_const {P x : ℝ} (h1 : P ≤ 1) (h10 : P ≤ 10 * Real.exp (-x)) :
    P ≤ Real.exp (1 - x / 4) := by
  rcases le_total x 4 with hx | hx
  · exact h1.trans (Real.one_le_exp (by linarith))
  · refine h10.trans ?_
    have h4 : (10 : ℝ) ≤ Real.exp 4 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [e]
      calc (10 : ℝ) ≤ 2 ^ 4 := by norm_num
        _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    calc 10 * Real.exp (-x) ≤ Real.exp 4 * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
      _ = Real.exp (4 - x) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (1 - x / 4) := Real.exp_le_exp.mpr (by linarith)

section Rate

variable {U C : Type*} [DecidableEq U] [DecidableEq C] [Fintype U] [Fintype C] [Nonempty U]
  {G : Graph U} {c : U → C} {s L : ℕ} {p q : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}

/-- The slope of the best average linear fit is at most `4B/q^s` in absolute value. -/
lemma abs_slopeStar_le (hG : IsLocal G c s L) (hq0 : 0 < q) (hqp : q ≤ p) (hqp' : q ≤ 1 - p)
    (μ : U → (U → Bool) → ℝ) {B : ℝ} (hB : ∀ i z, |μ i z| ≤ B) :
    |slopeStar (bernUniform C p hp0 hp1) (coinAssign c) G μ| ≤ 2 * B / (q ^ s / 2) := by
  set D := bernUniform C p hp0 hp1
  have hB0 : 0 ≤ B := by
    obtain ⟨i⟩ := ‹Nonempty U›
    exact (abs_nonneg _).trans (hB i fun _ => true)
  have hκ : 0 < q ^ s / 2 := by positivity
  have he : ∀ i z, |expo G z i| ≤ 1 := fun i z => by
    rw [abs_of_nonneg (expo_nonneg _ _ _)]; exact expo_le_one _ _ _
  have hv := expo_variation_ge (hp0 := hp0) (hp1 := hp1) hG hq0 hqp hqp'
  have h1 : |D.E (fun ω => avg fun i => expo G (coinAssign c ω) i * μ i (coinAssign c ω))| ≤ B :=
    abs_E_le D fun ω => abs_avg_le fun i => by
      rw [abs_mul]
      calc _ ≤ 1 * B := mul_le_mul (he i _) (hB i _) (abs_nonneg _) zero_le_one
        _ = B := one_mul _
  have h2 : |D.E (fun ω => avg fun i => expo G (coinAssign c ω) i)| ≤ 1 :=
    abs_E_le D fun ω => abs_avg_le fun i => he i _
  have h3 : |D.E (fun ω => avg fun i => μ i (coinAssign c ω))| ≤ B :=
    abs_E_le D fun ω => abs_avg_le fun i => hB i _
  unfold slopeStar
  rw [abs_div, abs_of_pos (hκ.trans_le hv)]
  refine div_le_div₀ (by positivity) ?_ hκ hv
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  nlinarith [mul_le_mul h2 h3 (abs_nonneg _) zero_le_one]

lemma abs_htH_le (hG : IsLocal G c s L) (hq0 : 0 < q) (hqp : q ≤ p) (hqp' : q ≤ 1 - p)
    {h : ℝ} (hh : h ≤ 1) (μ : U → (U → Bool) → ℝ) {B : ℝ} (hB : ∀ i z, |μ i z| ≤ B)
    (ω : C → Bool) :
    |htH (bernUniform C p hp0 hp1) (coinAssign c) G h μ ω| ≤ (q ^ s)⁻¹ * B := by
  have hr : 0 < q ^ s := by positivity
  refine abs_avg_le fun i => ?_
  have h1 := div_mem_of_floor (expInd_mem (coinAssign c) (treatEvt G h) i ω) hr
    (pow_le_treat (hp0 := hp0) (hp1 := hp1) hG hq0 hqp hqp' hh i)
  have h2 := div_mem_of_floor (expInd_mem (coinAssign c) (ctrlEvt G h) i ω) hr
    (pow_le_ctrl (hp0 := hp0) (hp1 := hp1) hG hq0 hqp hqp' hh i)
  rw [abs_mul]
  refine mul_le_mul ?_ (hB i _) (abs_nonneg _) (by positivity)
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The deviation bound at one threshold.** Let the criterion be `b₂ + v`, with `b₂` within
`δt < Δ/8` of `(γ* E W_h)²` and `v` within `Cv/n` of `v̂` for every assignment. For `0 < Δ ≤ Δm`,
`|γ* E W_h| ≤ U₀`, and a rate `k` at most `devRate/4` and `1/(3Cv)`, the deviation
`|M̂(h) − (b₂ + v)| ≥ Δ/2` has probability at most
`max(exp(1 − knΔ/8), exp(1 − knΔ²/(16U₀)²))`. -/
theorem Pr_mse_dev_le (hG : IsLocal G c s L) (hq0 : 0 < q) (hqp : q ≤ p) (hqp' : q ≤ 1 - p)
    (hs : 0 < s) (hL : 0 < L) {h : ℝ} (hh : h ≤ 1) (μ : U → (U → Bool) → ℝ) {B : ℝ}
    (hμ : ∀ i, ReadsOnly (reads G c i) fun ω => μ i (coinAssign c ω)) (hB : ∀ i z, |μ i z| ≤ B)
    {Δ Δm U₀ b₂ v δt Cv k : ℝ} (hΔ : 0 < Δ) (hΔm : Δ ≤ Δm) (hU : 0 < U₀) (hk : 0 < k)
    (hbU : |slopeStar (bernUniform C p hp0 hp1) (coinAssign c) G μ
      * (bernUniform C p hp0 hp1).E (biasWeight (bernUniform C p hp0 hp1) (coinAssign c) G h)| ≤ U₀)
    (hb₂ : |(slopeStar (bernUniform C p hp0 hp1) (coinAssign c) G μ
      * (bernUniform C p hp0 hp1).E
        (biasWeight (bernUniform C p hp0 hp1) (coinAssign c) G h)) ^ 2 - b₂| ≤ δt)
    (hδt : δt < Δ / 8)
    (hv : ∀ ω, |varEst (bernUniform C p hp0 hp1) (coinAssign c) G h μ ω - v|
      ≤ Cv / Fintype.card U)
    (hkd : k ≤ devRate B q s L (Real.sqrt Δm) / 4) (hkv : k * (3 * Cv) ≤ 1) :
    (bernUniform C p hp0 hp1).Pr (fun ω => Δ / 2 ≤
        |mseHat (bernUniform C p hp0 hp1) (coinAssign c) G μ h ω - (b₂ + v)|)
      ≤ max (Real.exp (-(k * Fintype.card U * (Δ / 8)) + 1))
        (Real.exp (-(k * Fintype.card U * (Δ ^ 2 / (16 * U₀) ^ 2)) + 1)) := by
  classical
  set D := bernUniform C p hp0 hp1 with hD
  set b := slopeStar D (coinAssign c) G μ * D.E (biasWeight D (coinAssign c) G h) with hb
  set n : ℝ := (Fintype.card U : ℝ) with hndef
  have hn : 0 < n := by rw [hndef]; exact_mod_cast Fintype.card_pos
  rcases le_or_gt (n * Δ) (24 * Cv) with hsmall | hbig
  · -- `nΔ` is bounded: the first exponential is at least one
    refine (Pr_le_one D _).trans (le_max_of_le_left (Real.one_le_exp ?_))
    have : k * (n * Δ) ≤ k * (24 * Cv) := mul_le_mul_of_nonneg_left hsmall hk.le
    linarith
  · set r2 := min (Δ / 8) (Δ ^ 2 / (16 * U₀) ^ 2) with hr2
    have hr20 : 0 < r2 := lt_min (by positivity) (by positivity)
    have hΔm0 : 0 < Δm := hΔ.trans_le hΔm
    have hsub : ∀ ω, Δ / 2 ≤ |mseHat D (coinAssign c) G μ h ω - (b₂ + v)| →
        Real.sqrt r2 ≤ |biasHat D (coinAssign c) G μ h ω - b| := by
      intro ω hω
      have hCv : Cv / n < Δ / 24 := by rw [div_lt_iff₀ hn]; linarith
      have hdev : Δ / 4 < |biasHat D (coinAssign c) G μ h ω ^ 2 - b ^ 2| := by
        have e : mseHat D (coinAssign c) G μ h ω - (b₂ + v)
            = (biasHat D (coinAssign c) G μ h ω ^ 2 - b ^ 2) + (b ^ 2 - b₂)
              + (varEst D (coinAssign c) G h μ ω - v) := by unfold mseHat; ring
        rw [e] at hω
        have a1 := abs_add_three (biasHat D (coinAssign c) G μ h ω ^ 2 - b ^ 2) (b ^ 2 - b₂)
          (varEst D (coinAssign c) G h μ ω - v)
        have a2 := hv ω
        linarith
      have h2 : r2 ≤ (biasHat D (coinAssign c) G μ h ω - b) ^ 2 := by
        rcases bias_sq_event_subset hU hbU hΔ hdev with h | h
        · exact (min_le_left _ _).trans h.le
        · exact (min_le_right _ _).trans h.le
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h2
    have hrle : Real.sqrt r2 ≤ Real.sqrt Δm :=
      Real.sqrt_le_sqrt ((min_le_left _ _).trans (by linarith))
    have hmain := (Pr_mono D hsub).trans (Pr_biasHat_dev_le (hp0 := hp0) (hp1 := hp1) hG hq0 hqp
      hqp' hs hL hh μ hμ hB (Real.sqrt_pos.mpr hr20) hrle)
    rw [Real.sq_sqrt hr20.le] at hmain
    refine (absorb_const (Pr_le_one D _) hmain).trans ?_
    have hle : 1 - devRate B q s L (Real.sqrt Δm) * n * r2 / 4 ≤ -(k * n * r2) + 1 := by
      have := mul_le_mul_of_nonneg_right hkd (by positivity : 0 ≤ n * r2)
      linarith
    refine (Real.exp_le_exp.mpr hle).trans ?_
    rcases min_choice (Δ / 8) (Δ ^ 2 / (16 * U₀) ^ 2) with h | h
    · rw [hr2, h]; exact le_max_left _ _
    · rw [hr2, h]; exact le_max_right _ _

end Rate

/-! ### The bounds over the candidate thresholds -/

section Bounds

variable {U C : Type*} [DecidableEq U] [DecidableEq C] [Fintype U] [Fintype C] [Nonempty U]
  {G : Graph U} {c : U → C} {s L : ℕ} {p q : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}

omit [Nonempty U] in
lemma biasStar_eq (hG : IsLocal G c s L) (hq0 : 0 < q) (hqp : q ≤ p) (hqp' : q ≤ 1 - p)
    {h : ℝ} (hh : h ≤ 1) (α : ℝ) (g : Bool → ℝ) (f : ℝ → ℝ) (ε : U → ℝ) :
    biasStar (bernUniform C p hp0 hp1) (coinAssign c) G α g f ε h
      = -(slopeStar (bernUniform C p hp0 hp1) (coinAssign c) G (outcome G α g f ε)
        * (bernUniform C p hp0 hp1).E
          (biasWeight (bernUniform C p hp0 hp1) (coinAssign c) G h)) := by
  have hr : 0 < q ^ s := by positivity
  exact bias_linear _ _ G hG.deg_pos h
    (fun i => (hr.trans_le (pow_le_treat hG hq0 hqp hqp' hh i)).ne')
    (fun i => (hr.trans_le (pow_le_ctrl hG hq0 hqp hqp' hh i)).ne') α g _ _

/-- The constant in the `O(1/n)` bounds on the variance terms. -/
noncomputable def varConst (A B q : ℝ) (s L : ℕ) : ℝ :=
  9 * (s * L : ℕ) * ((A + B + 2 * B / (q ^ s / 2)) / q ^ s) ^ 2

/-- The variance estimator is within `varConst / n` of the true variance under the outcome model
and under the best average linear fit, for every assignment; both variances are at most
`varConst / n`. -/
lemma var_terms_le (hG : IsLocal G c s L) (hq0 : 0 < q) (hqp : q ≤ p) (hqp' : q ≤ 1 - p)
    {h : ℝ} (hh : h ≤ 1) (α : ℝ) (g : Bool → ℝ) (f : ℝ → ℝ) (ε : U → ℝ) {A B : ℝ}
    (hA : ∀ b, |α + g b| ≤ A) (hB : ∀ i z, |outcome G α g f ε i z| ≤ B)
    (ν : U → (U → Bool) → ℝ)
    (hν : ν = outcome G α g f ε ∨
      ν = fitOutcome (bernUniform C p hp0 hp1) (coinAssign c) G α g f ε) :
    (∀ ω, |varEst (bernUniform C p hp0 hp1) (coinAssign c) G h (outcome G α g f ε) ω
        - (bernUniform C p hp0 hp1).Var (htH (bernUniform C p hp0 hp1) (coinAssign c) G h ν)|
        ≤ varConst A B q s L / Fintype.card U)
      ∧ 0 ≤ (bernUniform C p hp0 hp1).Var (htH (bernUniform C p hp0 hp1) (coinAssign c) G h ν)
      ∧ (bernUniform C p hp0 hp1).Var (htH (bernUniform C p hp0 hp1) (coinAssign c) G h ν)
        ≤ varConst A B q s L / Fintype.card U := by
  set D := bernUniform C p hp0 hp1 with hD
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA true)
  have hB0 : 0 ≤ B := by
    obtain ⟨i⟩ := ‹Nonempty U›
    exact (abs_nonneg _).trans (hB i fun _ => true)
  have hr : 0 < q ^ s := by positivity
  set T := A + B + 2 * B / (q ^ s / 2) with hT
  have hγ0 : 0 ≤ 2 * B / (q ^ s / 2) := by positivity
  have hBT : B ≤ T := by linarith
  have hνB : ∀ i z, |ν i z| ≤ T := by
    intro i z
    rcases hν with rfl | rfl
    · exact (hB i z).trans hBT
    · have hγ := abs_slopeStar_le (hp0 := hp0) (hp1 := hp1) hG hq0 hqp hqp' _ hB
      have e : fitOutcome D (coinAssign c) G α g f ε i z = (α + g (z i))
          + slopeStar D (coinAssign c) G (outcome G α g f ε) * expo G z i := by
        simp only [fitOutcome, outcome, add_zero]
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have h1 : |slopeStar D (coinAssign c) G (outcome G α g f ε) * expo G z i|
          ≤ 2 * B / (q ^ s / 2) * 1 := by
        rw [abs_mul, abs_of_nonneg (expo_nonneg G z i)]
        exact mul_le_mul hγ (expo_le_one G z i) (expo_nonneg G z i) hγ0
      linarith [hA (z i)]
  have hνr : ∀ i, ReadsOnly (reads G c i) fun ω => ν i (coinAssign c ω) := by
    rcases hν with rfl | rfl <;> exact outcome_readsOnly G c α g _ _
  have h1 := Var_htH_le (hp0 := hp0) (hp1 := hp1) hG hq0 hqp hqp' hh ν hνr hνB
  have h0 : 0 ≤ D.Var (htH D (coinAssign c) G h ν) :=
    sum_nonneg fun ω _ => mul_nonneg (D.p_nonneg ω) (sq_nonneg _)
  have hKn : (0 : ℝ) ≤ (s * L : ℕ) * (T / q ^ s) ^ 2 / Fintype.card U := by positivity
  have hC : varConst A B q s L / Fintype.card U
      = 9 * ((s * L : ℕ) * (T / q ^ s) ^ 2 / Fintype.card U) := by unfold varConst; ring
  refine ⟨fun ω => ?_, h0, by rw [hC]; linarith⟩
  have h2 := abs_varEst_le (hp0 := hp0) (hp1 := hp1) hG hq0 hqp hqp' hh (outcome G α g f ε)
    (fun i z => (hB i z).trans hBT) ω
  have h3 : 8 * ((s * L : ℕ) : ℝ) * (T / q ^ s) ^ 2 / Fintype.card U
      = 8 * ((s * L : ℕ) * (T / q ^ s) ^ 2 / Fintype.card U) := by ring
  rw [h3] at h2
  rw [hC]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg h0]
  linarith

/-- An upper bound on both criteria, hence on any gap between their values. -/
noncomputable def gapConst (A B q : ℝ) (s L : ℕ) : ℝ :=
  (2 * B / (q ^ s / 2) * (q ^ s)⁻¹) ^ 2 + ((q ^ s)⁻¹ * B + 2 * B) ^ 2 + varConst A B q s L + 1

/-- The rate in the exponential bounds: it depends on the bounds `A` and `B` on the outcomes, the
coin floor `q` and the locality constants `s`, `L`, not on the population. -/
noncomputable def rate (A B q : ℝ) (s L : ℕ) : ℝ :=
  min (devRate B q s L (Real.sqrt (gapConst A B q s L)) / 4) (1 / (3 * varConst A B q s L + 1))

lemma varConst_nonneg (A B : ℝ) {q : ℝ} (s L : ℕ) : 0 ≤ varConst A B q s L := by
  unfold varConst; positivity

lemma gapConst_pos (A B : ℝ) {q : ℝ} (s L : ℕ) : 0 < gapConst A B q s L := by
  have := varConst_nonneg A B (q := q) s L
  unfold gapConst; positivity

lemma rate_pos {A B q : ℝ} {s L : ℕ} (hB : 0 ≤ B) (hq : 0 < q) (hs : 0 < s) (hL : 0 < L) :
    0 < rate A B q s L := by
  have h1 := devRate_pos hB hq hs hL (Real.sqrt_pos.mpr (gapConst_pos A B (q := q) s L))
  have h2 := varConst_nonneg A B (q := q) s L
  exact lt_min (by positivity) (by positivity)

lemma rate_mul_varConst_le (A B : ℝ) {q : ℝ} (s L : ℕ) :
    rate A B q s L * (3 * varConst A B q s L) ≤ 1 := by
  have h2 := varConst_nonneg A B (q := q) s L
  calc rate A B q s L * (3 * varConst A B q s L)
      ≤ 1 / (3 * varConst A B q s L + 1) * (3 * varConst A B q s L) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ ≤ 1 := by rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith

/-- A gap between two values in `[0, m]` is at most `m`. -/
lemma gap_le {x y Δ m : ℝ} (hx : 0 ≤ x) (hxm : x ≤ m) (hy : 0 ≤ y) (hym : y ≤ m)
    (h : Δ ≤ |x - y|) : Δ ≤ m := h.trans (by rw [abs_le]; constructor <;> linarith)

/-- **Theorem 1, second inequality.** With `k = rate A B q s L`, the sum over the candidate
thresholds of `P(|M̂(h) − M*(h)| ≥ Δ/2)` is at most
`|H| max(exp(1 − knΔ/8), exp(1 − knΔ²/(16U₀)²))`. -/
theorem sum_Pr_mseStar_le (hG : IsLocal G c s L) (hq0 : 0 < q) (hqp : q ≤ p) (hqp' : q ≤ 1 - p)
    (hs : 0 < s) (hL : 0 < L) (α : ℝ) (g : Bool → ℝ) (f : ℝ → ℝ) (ε : U → ℝ) {A B : ℝ}
    (hA : ∀ b, |α + g b| ≤ A) (hB : ∀ i z, |outcome G α g f ε i z| ≤ B) {H : Finset ℝ}
    (hH : ∀ h ∈ H, h ≤ 1) (hH2 : H.Nontrivial) {Δ U₀ : ℝ} (hΔ : 0 < Δ) (hU : 0 < U₀)
    (hgap : ∀ h ∈ H, ∀ h' ∈ H, h ≠ h' →
      Δ ≤ |mseStar (bernUniform C p hp0 hp1) (coinAssign c) G α g f ε h
        - mseStar (bernUniform C p hp0 hp1) (coinAssign c) G α g f ε h'|)
    (hbU : ∀ h ∈ H, |biasStar (bernUniform C p hp0 hp1) (coinAssign c) G α g f ε h| ≤ U₀) :
    ∑ h ∈ H, (bernUniform C p hp0 hp1).Pr (fun ω => Δ / 2 ≤
        |mseHat (bernUniform C p hp0 hp1) (coinAssign c) G (outcome G α g f ε) h ω
          - mseStar (bernUniform C p hp0 hp1) (coinAssign c) G α g f ε h|)
      ≤ H.card * max (Real.exp (-(rate A B q s L * Fintype.card U * (Δ / 8)) + 1))
        (Real.exp (-(rate A B q s L * Fintype.card U * (Δ ^ 2 / (16 * U₀) ^ 2)) + 1)) := by
  classical
  set D := bernUniform C p hp0 hp1 with hD
  have hn : (1 : ℝ) ≤ Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hB0 : 0 ≤ B := by
    obtain ⟨i⟩ := ‹Nonempty U›
    exact (abs_nonneg _).trans (hB i fun _ => true)
  have hr : 0 < q ^ s := by positivity
  have hVc := varConst_nonneg A B (q := q) s L
  have hMb : ∀ h ∈ H, 0 ≤ mseStar D (coinAssign c) G α g f ε h
      ∧ mseStar D (coinAssign c) G α g f ε h ≤ gapConst A B q s L := by
    intro h hh
    obtain ⟨-, v0, v1⟩ := var_terms_le (hp0 := hp0) (hp1 := hp1) hG hq0 hqp hqp' (hH h hh) α g f ε
      hA hB _ (Or.inr rfl)
    have hb : |biasStar D (coinAssign c) G α g f ε h| ≤ 2 * B / (q ^ s / 2) * (q ^ s)⁻¹ := by
      rw [biasStar_eq hG hq0 hqp hqp' (hH h hh), abs_neg, abs_mul]
      exact mul_le_mul (abs_slopeStar_le hG hq0 hqp hqp' _ hB)
        (abs_E_le D fun ω => abs_avg_le fun i => biasWeight_term_mem hG hq0 hqp hqp' (hH h hh) i ω)
        (abs_nonneg _) (by positivity)
    have hb2 := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
    have v2 : varConst A B q s L / Fintype.card U ≤ varConst A B q s L := div_le_self hVc hn
    have e : mseStar D (coinAssign c) G α g f ε h = biasStar D (coinAssign c) G α g f ε h ^ 2
      + D.Var (htH D (coinAssign c) G h (fitOutcome D (coinAssign c) G α g f ε)) := rfl
    rw [e]
    refine ⟨add_nonneg (sq_nonneg _) v0, ?_⟩
    unfold gapConst
    linarith [sq_nonneg ((q ^ s)⁻¹ * B + 2 * B)]
  have hΔm : Δ ≤ gapConst A B q s L := by
    obtain ⟨h, hh, h', hh', hne⟩ := hH2
    exact gap_le (hMb h hh).1 (hMb h hh).2 (hMb h' hh').1 (hMb h' hh').2 (hgap h hh h' hh' hne)
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun h hh => ?_
  have hbs := biasStar_eq (hp0 := hp0) (hp1 := hp1) hG hq0 hqp hqp' (hH h hh) α g f ε
  have hbU' := hbU h hh
  rw [hbs, abs_neg] at hbU'
  exact Pr_mse_dev_le (b₂ := biasStar D (coinAssign c) G α g f ε h ^ 2) (δt := 0) hG hq0 hqp hqp'
    hs hL (hH h hh) _ (outcome_readsOnly G c α g f ε) hB hΔ hΔm hU (rate_pos hB0 hq0 hs hL) hbU'
    (by rw [hbs, neg_sq, sub_self, abs_zero]) (by positivity)
    (var_terms_le hG hq0 hqp hqp' (hH h hh) α g f ε hA hB _ (Or.inr rfl)).1
    (min_le_left _ _) (rate_mul_varConst_le A B s L)

/-- **Corollary 1, second inequality.** If `|f(e) − γ*e| ≤ δ` on `[0, 1]` and
`δ̃ = 16δ² + 8δU*`, then with `k = rate A B q s L` the sum over the candidate thresholds of
`P(|M̂(h) − M**(h)| ≥ Δ/2)` is at most
`|H| max(exp(1 − kn(Δ/8 − δ̃)), exp(1 − kn(Δ²/(16U₀)² − δ̃)))`. -/
theorem sum_Pr_mseTrue_le (hG : IsLocal G c s L) (hq0 : 0 < q) (hqp : q ≤ p) (hqp' : q ≤ 1 - p)
    (hs : 0 < s) (hL : 0 < L) (α : ℝ) (g : Bool → ℝ) (f : ℝ → ℝ) (ε : U → ℝ) {A B : ℝ}
    (hA : ∀ b, |α + g b| ≤ A) (hB : ∀ i z, |outcome G α g f ε i z| ≤ B) {H : Finset ℝ}
    (hH : ∀ h ∈ H, h ≤ 1) (hH2 : H.Nontrivial) {Δ U₀ Us δ : ℝ} (hΔ : 0 < Δ) (hU : 0 < U₀)
    (hgap : ∀ h ∈ H, ∀ h' ∈ H, h ≠ h' →
      Δ ≤ |mseTrue (bernUniform C p hp0 hp1) (coinAssign c) G α g f ε h
        - mseTrue (bernUniform C p hp0 hp1) (coinAssign c) G α g f ε h'|)
    (hbU : ∀ h ∈ H, |biasStar (bernUniform C p hp0 hp1) (coinAssign c) G α g f ε h| ≤ U₀)
    (hbUs : ∀ h ∈ H, |biasTrue (bernUniform C p hp0 hp1) (coinAssign c) G α g f ε h| ≤ Us)
    (hδ : ∀ e ∈ Set.Icc (0 : ℝ) 1, |f e - slopeStar (bernUniform C p hp0 hp1) (coinAssign c) G
      (outcome G α g f ε) * e| ≤ δ) :
    ∑ h ∈ H, (bernUniform C p hp0 hp1).Pr (fun ω => Δ / 2 ≤
        |mseHat (bernUniform C p hp0 hp1) (coinAssign c) G (outcome G α g f ε) h ω
          - mseTrue (bernUniform C p hp0 hp1) (coinAssign c) G α g f ε h|)
      ≤ H.card * max
        (Real.exp (-(rate A B q s L * Fintype.card U * (Δ / 8 - (16 * δ ^ 2 + 8 * δ * Us))) + 1))
        (Real.exp (-(rate A B q s L * Fintype.card U
          * (Δ ^ 2 / (16 * U₀) ^ 2 - (16 * δ ^ 2 + 8 * δ * Us))) + 1)) := by
  classical
  set D := bernUniform C p hp0 hp1 with hD
  set δt := 16 * δ ^ 2 + 8 * δ * Us with hδt
  have hn : (1 : ℝ) ≤ Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hB0 : 0 ≤ B := by
    obtain ⟨i⟩ := ‹Nonempty U›
    exact (abs_nonneg _).trans (hB i fun _ => true)
  have hr : 0 < q ^ s := by positivity
  have hVc := varConst_nonneg A B (q := q) s L
  have hk := rate_pos (A := A) hB0 hq0 hs hL
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ 0 ⟨le_rfl, zero_le_one⟩)
  have hUs0 : 0 ≤ Us := by
    obtain ⟨h, hh, -⟩ := hH2
    exact (abs_nonneg _).trans (hbUs h hh)
  have hδt0 : 0 ≤ δt := by positivity
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun h hh => ?_
  rcases le_or_gt (Δ / 8) δt with hcase | hcase
  · -- `δ̃ ≥ Δ/8`: the first exponential is at least one
    refine (Pr_le_one D _).trans (le_max_of_le_left (Real.one_le_exp ?_))
    have : rate A B q s L * Fintype.card U * (Δ / 8 - δt) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  have hMb : ∀ h ∈ H, 0 ≤ mseTrue D (coinAssign c) G α g f ε h
      ∧ mseTrue D (coinAssign c) G α g f ε h ≤ gapConst A B q s L := by
    intro h hh
    obtain ⟨-, v0, v1⟩ := var_terms_le (hp0 := hp0) (hp1 := hp1) hG hq0 hqp hqp' (hH h hh) α g f ε
      hA hB _ (Or.inl rfl)
    have hb : |biasTrue D (coinAssign c) G α g f ε h| ≤ (q ^ s)⁻¹ * B + 2 * B := by
      refine (abs_sub _ _).trans (add_le_add
        (abs_E_le D fun ω => abs_htH_le hG hq0 hqp hqp' (hH h hh) _ hB ω) ?_)
      refine abs_avg_le fun i => (abs_sub _ _).trans ?_
      linarith [hB i fun _ => true, hB i fun _ => false]
    have hb2 := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
    have v2 : varConst A B q s L / Fintype.card U ≤ varConst A B q s L := div_le_self hVc hn
    have e : mseTrue D (coinAssign c) G α g f ε h = biasTrue D (coinAssign c) G α g f ε h ^ 2
      + D.Var (htH D (coinAssign c) G h (outcome G α g f ε)) := rfl
    rw [e]
    refine ⟨add_nonneg (sq_nonneg _) v0, ?_⟩
    unfold gapConst
    linarith [sq_nonneg (2 * B / (q ^ s / 2) * (q ^ s)⁻¹)]
  have hΔm : Δ ≤ gapConst A B q s L := by
    obtain ⟨h, hh, h', hh', hne⟩ := hH2
    exact gap_le (hMb h hh).1 (hMb h hh).2 (hMb h' hh').1 (hMb h' hh').2 (hgap h hh h' hh' hne)
  have hbs := biasStar_eq (hp0 := hp0) (hp1 := hp1) hG hq0 hqp hqp' (hH h hh) α g f ε
  have hbU' := hbU h hh
  rw [hbs, abs_neg] at hbU'
  -- the two biases are within `4δ`
  have hbb : |biasStar D (coinAssign c) G α g f ε h - biasTrue D (coinAssign c) G α g f ε h|
      ≤ 4 * δ := by
    have hπ1 := fun i => hr.trans_le (pow_le_treat (hp0 := hp0) (hp1 := hp1) hG hq0 hqp hqp'
      (hH h hh) i)
    have hπ0 := fun i => hr.trans_le (pow_le_ctrl (hp0 := hp0) (hp1 := hp1) hG hq0 hqp hqp'
      (hH h hh) i)
    have e : biasStar D (coinAssign c) G α g f ε h
        = D.E (htH D (coinAssign c) G h (outcome G α g
            (fun e => slopeStar D (coinAssign c) G (outcome G α g f ε) * e) ε))
          - ate (outcome G α g
            (fun e => slopeStar D (coinAssign c) G (outcome G α g f ε) * e) ε) := by
      rw [hbs, bias_linear D (coinAssign c) G hG.deg_pos h (fun i => (hπ1 i).ne')
        fun i => (hπ0 i).ne']
    rw [e]
    refine abs_bias_sub_le D (coinAssign c) (treatEvt G h) (ctrlEvt G h) _ _ δ hπ1 hπ0
      fun i z => ?_
    have := hδ (expo G z i) ⟨expo_nonneg G z i, expo_le_one G z i⟩
    rw [abs_sub_comm] at this
    refine le_of_eq_of_le (congrArg _ ?_) this
    simp only [outcome]; ring
  have hsq := abs_sq_sub_sq_le_deltaTilde hbb (hbUs h hh)
  have hmain := Pr_mse_dev_le (b₂ := biasTrue D (coinAssign c) G α g f ε h ^ 2) (δt := δt) hG hq0
    hqp hqp' hs hL (hH h hh) _ (outcome_readsOnly G c α g f ε) hB hΔ hΔm hU hk hbU'
    (by rw [← neg_sq, ← hbs]; exact hsq) hcase
    (var_terms_le hG hq0 hqp hqp' (hH h hh) α g f ε hA hB _ (Or.inl rfl)).1
    (min_le_left _ _) (rate_mul_varConst_le A B s L)
  refine hmain.trans (max_le_max (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)) <;>
  · have : 0 ≤ rate A B q s L * Fintype.card U * δt := by positivity
    rw [mul_sub]
    linarith

end Bounds

end TMB

end Papers.arxiv_2405_15887
