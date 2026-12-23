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

public import Papers.arxiv_2405_15887.Causalean.Experimentation.DesignBased.EdgeVarianceBound
public import Papers.arxiv_2405_15887.Setting

/-!
# Theorem 1 and Corollary 1: selecting the threshold

The deterministic and finite-design parts of the threshold-selection bounds of
the paper, §4 and Appendix A.5.

## Main results

* `selection_error_le`: the union bound of Theorem 1 with non-strict events,
  `P{ĥ ≠ h*} ≤ ∑_h P{|M̂(h) − M*(h)| ≥ Δ/2}`.
* `selection_error_le_strict`: the printed strict form, when the boundary events have
  probability zero.
* `bias_sq_event_subset`: step 3 of the proof,
  `|b̂² − b*²| > Δ/4 ⇒ (b̂ − b*)² > Δ/8 ∨ (b̂ − b*)² > Δ²/(16U)²` when `|b*| ≤ U`.
* `step_slope_counterexample`: the pointwise inclusion behind step 4 fails: `(γ̂W − γ*w)² > x` does
  not imply `(γ̂ − γ*)² > x`, even for weights in `[0, 1]`.
* `cor1_selection_error_le`: Corollary 1's first inequality, centered at the true `M**`.
* `abs_bias_sub_le`: Corollary 1's `|b* − b**| ≤ 4δ` when the outcomes differ by at most `δ`.
* `abs_sq_sub_sq_le_deltaTilde`: `|b*² − b**²| ≤ 16δ² + 8δU*`.
* `event_subset_of_close`: `|M* − M**| ≤ δ̃` and `|M̂ − M**| > Δ/2` give `|M̂ − M*| > Δ/2 − δ̃`.
-/

@[expose] public section

namespace Papers.arxiv_2405_15887

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased

namespace TMB

variable {Ω : Type*} [Fintype Ω]

/-! ### Theorem 1 -/

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- **Theorem 1, first inequality (non-strict events).** Let `h*` minimize `M*` with gap
`Δ` and let `ĥ(ω)` minimize `M̂(ω, ·)` under a design. Then
`P{ĥ ≠ h*} ≤ ∑_h P{|M̂(h) − M*(h)| ≥ Δ/2}`. -/
theorem selection_error_le (D : FiniteDesign Ω) (Mstar : H → ℝ) (Mhat : Ω → H → ℝ)
    (hstar : H) (hhat : Ω → H) (Δ : ℝ)
    (hgap : ∀ h, h ≠ hstar → Mstar hstar + Δ ≤ Mstar h)
    (hmin : ∀ ω h, Mhat ω (hhat ω) ≤ Mhat ω h) :
    D.Pr (fun ω => hhat ω ≠ hstar)
      ≤ ∑ h, D.Pr (fun ω => Δ / 2 ≤ |Mhat ω h - Mstar h|) := by
  classical
  unfold FiniteDesign.Pr
  rw [← FiniteDesign.E_sum]
  refine D.E_mono fun ω => ?_
  unfold FiniteDesign.ind
  split_ifs with hne
  · -- some threshold deviates by at least `Δ/2`
    by_contra hlt
    push Not at hlt
    have hall : ∀ h, |Mhat ω h - Mstar h| < Δ / 2 := by
      intro h
      by_contra hh
      push Not at hh
      have : (1 : ℝ) ≤ ∑ h', (if Δ / 2 ≤ |Mhat ω h' - Mstar h'| then (1 : ℝ) else 0) := by
        calc (1 : ℝ) = if Δ / 2 ≤ |Mhat ω h - Mstar h| then 1 else 0 := by rw [ite_eq_left hh]
          _ ≤ _ := single_le_sum (f := fun h' => if Δ / 2 ≤ |Mhat ω h' - Mstar h'| then
              (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (mem_univ h)
      linarith
    have h1 := abs_lt.mp (hall (hhat ω))
    have h2 := abs_lt.mp (hall hstar)
    have h3 := hgap _ hne
    have h4 := hmin ω hstar
    linarith
  · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- **Theorem 1, first inequality as printed (strict events).** Under the hypotheses of
`selection_error_le`, if each boundary event `|M̂(h) − M*(h)| = Δ/2` has probability
zero, then `P{ĥ ≠ h*} ≤ ∑_h P{|M̂(h) − M*(h)| > Δ/2}`. -/
theorem selection_error_le_strict (D : FiniteDesign Ω) (Mstar : H → ℝ) (Mhat : Ω → H → ℝ)
    (hstar : H) (hhat : Ω → H) (Δ : ℝ)
    (hgap : ∀ h, h ≠ hstar → Mstar hstar + Δ ≤ Mstar h)
    (hmin : ∀ ω h, Mhat ω (hhat ω) ≤ Mhat ω h)
    (hbdry : ∀ h, D.Pr (fun ω => |Mhat ω h - Mstar h| = Δ / 2) = 0) :
    D.Pr (fun ω => hhat ω ≠ hstar)
      ≤ ∑ h, D.Pr (fun ω => Δ / 2 < |Mhat ω h - Mstar h|) := by
  classical
  refine (selection_error_le D Mstar Mhat hstar hhat Δ hgap hmin).trans_eq
    (sum_congr rfl fun h _ => ?_)
  have hsplit : FiniteDesign.ind (fun ω => Δ / 2 ≤ |Mhat ω h - Mstar h|)
      = fun ω => FiniteDesign.ind (fun ω => Δ / 2 < |Mhat ω h - Mstar h|) ω
        + FiniteDesign.ind (fun ω => |Mhat ω h - Mstar h| = Δ / 2) ω := by
    funext ω
    unfold FiniteDesign.ind
    rcases lt_trichotomy (Δ / 2) |Mhat ω h - Mstar h| with hl | he | hg
    · simp [hl, hl.le, hl.ne']
    · simp [he]
    · simp [not_le.mpr hg, not_lt.mpr hg.le, hg.ne]
  unfold FiniteDesign.Pr
  rw [hsplit, FiniteDesign.E_add]
  have := hbdry h
  unfold FiniteDesign.Pr at this
  rw [this, add_zero]

/-- **Theorem 1, step 3 of the proof.** For `|b*| ≤ U` with `U > 0` and `Δ > 0`,
if `|b̂² − b*²| > Δ/4` then `(b̂ − b*)² > Δ/8` or `(b̂ − b*)² > Δ²/(16U)²`. -/
theorem bias_sq_event_subset {bhat bstar U Δ : ℝ} (hU : 0 < U) (hb : |bstar| ≤ U)
    (hΔ : 0 < Δ) (h : Δ / 4 < |bhat ^ 2 - bstar ^ 2|) :
    Δ / 8 < (bhat - bstar) ^ 2 ∨ Δ ^ 2 / (16 * U) ^ 2 < (bhat - bstar) ^ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  set d := bhat - bstar
  have hd : |d| ≤ Δ / (16 * U) := by
    rw [← abs_of_pos (show 0 < Δ / (16 * U) by positivity)]
    apply sq_le_sq.mp
    rw [div_pow]; exact h2
  have hfac : bhat ^ 2 - bstar ^ 2 = d * (d + 2 * bstar) := by ring
  have hbound : |bhat ^ 2 - bstar ^ 2| ≤ d ^ 2 + 2 * U * |d| := by
    rw [hfac, abs_mul]
    calc |d| * |d + 2 * bstar| ≤ |d| * (|d| + 2 * U) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |d + 2 * bstar| ≤ |d| + |2 * bstar| := abs_add_le _ _
            _ ≤ |d| + 2 * U := by rw [abs_mul]; norm_num; linarith
      _ = d ^ 2 + 2 * U * |d| := by rw [mul_add, ← sq, sq_abs]; ring
  have h3 : 2 * U * |d| ≤ Δ / 8 := by
    calc 2 * U * |d| ≤ 2 * U * (Δ / (16 * U)) := by gcongr
      _ = Δ / 8 := by field_simp; ring
  linarith

/-- **The pointwise inclusion behind step 4 of the proof of Theorem 1 fails.** It is not true that
`(γ̂W − γ*w)² > x` implies `(γ̂ − γ*)² > x`, even with both weights in `[0, 1]`: take
`γ̂ = γ* = 2`, `W = 1`, `w = 1/2`, `x = 1/2`. This refutes only the deterministic
inclusion, for arbitrary reals. The paper's step is a probability inequality about the random HT
weight `W(Z)`, which is neither proved nor refuted here. -/
theorem step_slope_counterexample :
    ¬ ∀ γhat γstar W w x : ℝ, 0 ≤ W → W ≤ 1 → 0 ≤ w → w ≤ 1 → 0 < x →
      x < (γhat * W - γstar * w) ^ 2 → x < (γhat - γstar) ^ 2 := by
  intro h
  have := h 2 2 1 (1 / 2) (1 / 2) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at this

/-! ### Corollary 1 -/

/-- **Corollary 1, first inequality (non-strict events).** Let `h**` minimize the true
criterion `M**` with gap `Δ` and let `ĥ(ω)` minimize `M̂(ω, ·)` under
a design. Then `P{ĥ ≠ h**} ≤ ∑_h P{|M̂(h) − M**(h)| ≥ Δ/2}`. As in Theorem 1,
the strict form needs a condition on ties. -/
theorem cor1_selection_error_le (D : FiniteDesign Ω) (Mss : H → ℝ) (Mhat : Ω → H → ℝ)
    (hss : H) (hhat : Ω → H) (Δ : ℝ)
    (hgap : ∀ h, h ≠ hss → Mss hss + Δ ≤ Mss h)
    (hmin : ∀ ω h, Mhat ω (hhat ω) ≤ Mhat ω h) :
    D.Pr (fun ω => hhat ω ≠ hss)
      ≤ ∑ h, D.Pr (fun ω => Δ / 2 ≤ |Mhat ω h - Mss h|) :=
  selection_error_le D Mss Mhat hss hhat Δ hgap hmin

variable {U : Type*} [Fintype U]

/-- **Corollary 1, the bias step.** For the exposure HT estimator under a design with
positive exposure probabilities, if two outcome models differ by at most `δ`
everywhere, then their biases differ by at most `4δ`. -/
theorem abs_bias_sub_le (D : FiniteDesign Ω) (a : Ω → U → Bool) (σ1 σ0 : U → (U → Bool) → Prop)
    [∀ i, DecidablePred (σ1 i)] [∀ i, DecidablePred (σ0 i)] [Nonempty U]
    (μ ν : U → (U → Bool) → ℝ) (δ : ℝ) (hπ1 : ∀ i, 0 < expProb D a σ1 i)
    (hπ0 : ∀ i, 0 < expProb D a σ0 i)
    (hδ : ∀ i z, |μ i z - ν i z| ≤ δ) :
    |(D.E (htExp D a σ1 σ0 μ) - gate μ) - (D.E (htExp D a σ1 σ0 ν) - gate ν)| ≤ 4 * δ := by
  -- each HT term moves by at most `δ`
  have term : ∀ (σ : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)] i,
      0 < expProb D a σ i →
      |D.E (fun ω => expInd a σ i ω * μ i (a ω)) / expProb D a σ i
        - D.E (fun ω => expInd a σ i ω * ν i (a ω)) / expProb D a σ i| ≤ δ := by
    intro σ _ i hπ
    rw [div_sub_div_same, ← FiniteDesign.E_sub, abs_div, abs_of_pos hπ, div_le_iff₀ hπ]
    have hind : ∀ ω, 0 ≤ expInd a σ i ω := fun ω => by
      unfold expInd FiniteDesign.ind; split_ifs <;> norm_num
    have hlo : D.E (fun ω => -(δ * expInd a σ i ω)) ≤
        D.E (fun ω => expInd a σ i ω * μ i (a ω) - expInd a σ i ω * ν i (a ω)) :=
      D.E_mono fun ω => by
        have := neg_abs_le (μ i (a ω) - ν i (a ω))
        nlinarith [hind ω, hδ i (a ω)]
    have hhi : D.E (fun ω => expInd a σ i ω * μ i (a ω) - expInd a σ i ω * ν i (a ω)) ≤
        D.E (fun ω => δ * expInd a σ i ω) :=
      D.E_mono fun ω => by
        have := le_abs_self (μ i (a ω) - ν i (a ω))
        nlinarith [hind ω, hδ i (a ω)]
    have hE : D.E (fun ω => δ * expInd a σ i ω) = δ * expProb D a σ i := by
      rw [FiniteDesign.E_const_mul]; rfl
    have hE' : D.E (fun ω => -(δ * expInd a σ i ω)) = -(δ * expProb D a σ i) := by
      rw [show (fun ω => -(δ * expInd a σ i ω)) = fun ω => (-δ) * expInd a σ i ω by
        funext ω; ring, FiniteDesign.E_const_mul]
      unfold expProb FiniteDesign.Pr expInd; ring
    rw [abs_le]
    constructor <;> linarith
  rw [E_htExp_eq, E_htExp_eq]
  unfold gate
  have hsum : ∀ i : U, |(D.E (fun ω => expInd a σ1 i ω * μ i (a ω)) / expProb D a σ1 i
        - D.E (fun ω => expInd a σ0 i ω * μ i (a ω)) / expProb D a σ0 i)
      - (D.E (fun ω => expInd a σ1 i ω * ν i (a ω)) / expProb D a σ1 i
        - D.E (fun ω => expInd a σ0 i ω * ν i (a ω)) / expProb D a σ0 i)
      - ((μ i (fun _ => true) - μ i (fun _ => false))
        - (ν i (fun _ => true) - ν i (fun _ => false)))| ≤ 4 * δ := by
    intro i
    have t1 := abs_le.mp (term σ1 i (hπ1 i))
    have t0 := abs_le.mp (term σ0 i (hπ0 i))
    have u1 := abs_le.mp (hδ i (fun _ => true))
    have u0 := abs_le.mp (hδ i (fun _ => false))
    rw [abs_le]
    constructor <;> linarith [t1.1, t1.2, t0.1, t0.2, u1.1, u1.2, u0.1, u0.2]
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have : (1 / (Fintype.card U : ℝ)) * ∑ i, (D.E (fun ω => expInd a σ1 i ω * μ i (a ω)) /
        expProb D a σ1 i - D.E (fun ω => expInd a σ0 i ω * μ i (a ω)) / expProb D a σ0 i)
      - (1 / (Fintype.card U : ℝ)) * ∑ i, (μ i (fun _ => true) - μ i (fun _ => false))
      - ((1 / (Fintype.card U : ℝ)) * ∑ i, (D.E (fun ω => expInd a σ1 i ω * ν i (a ω)) /
        expProb D a σ1 i - D.E (fun ω => expInd a σ0 i ω * ν i (a ω)) / expProb D a σ0 i)
      - (1 / (Fintype.card U : ℝ)) * ∑ i, (ν i (fun _ => true) - ν i (fun _ => false)))
      = (1 / (Fintype.card U : ℝ)) * ∑ i : U,
        ((D.E (fun ω => expInd a σ1 i ω * μ i (a ω)) / expProb D a σ1 i
          - D.E (fun ω => expInd a σ0 i ω * μ i (a ω)) / expProb D a σ0 i)
        - (D.E (fun ω => expInd a σ1 i ω * ν i (a ω)) / expProb D a σ1 i
          - D.E (fun ω => expInd a σ0 i ω * ν i (a ω)) / expProb D a σ0 i)
        - ((μ i (fun _ => true) - μ i (fun _ => false))
          - (ν i (fun _ => true) - ν i (fun _ => false)))) := by
    simp only [sum_sub_distrib]; ring
  rw [this, abs_mul, abs_of_pos (by positivity)]
  calc 1 / (Fintype.card U : ℝ) * |∑ i : U, _| ≤ 1 / (Fintype.card U : ℝ) * ∑ i : U, 4 * δ :=
        mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
          hsum i)) (by positivity)
    _ = 4 * δ := by
        rw [sum_const, card_univ, nsmul_eq_mul]; field_simp

/-- **Corollary 1, the squared-bias step.** If `|b* − b**| ≤ 4δ` and
`|b**| ≤ U*`, then `|b*² − b**²| ≤ δ̃ = 16δ² + 8δU*`. -/
theorem abs_sq_sub_sq_le_deltaTilde {bs bss δ U : ℝ} (hb : |bs - bss| ≤ 4 * δ)
    (hU : |bss| ≤ U) : |bs ^ 2 - bss ^ 2| ≤ 16 * δ ^ 2 + 8 * δ * U := by
  have hδ : 0 ≤ δ := by linarith [abs_nonneg (bs - bss)]
  have hfac : bs ^ 2 - bss ^ 2 = (bs - bss) * ((bs - bss) + 2 * bss) := by ring
  rw [hfac, abs_mul]
  have h2 : |(bs - bss) + 2 * bss| ≤ 4 * δ + 2 * U := by
    calc |(bs - bss) + 2 * bss| ≤ |bs - bss| + |2 * bss| := abs_add_le _ _
      _ ≤ 4 * δ + 2 * U := by rw [abs_mul]; norm_num; linarith
  calc |bs - bss| * |(bs - bss) + 2 * bss| ≤ (4 * δ) * (4 * δ + 2 * U) :=
        mul_le_mul hb h2 (abs_nonneg _) (by linarith)
    _ = 16 * δ ^ 2 + 8 * δ * U := by ring

/-- **Corollary 1, the triangle step.** If `|M* − M**| ≤ δ̃` and
`|M̂ − M**| > Δ/2`, then `|M̂ − M*| > Δ/2 − δ̃`. -/
theorem event_subset_of_close {Mhat Ms Mss Δ δt : ℝ} (hM : |Ms - Mss| ≤ δt)
    (h : Δ / 2 < |Mhat - Mss|) : Δ / 2 - δt < |Mhat - Ms| := by
  have := abs_sub_le Mhat Ms Mss
  linarith

end TMB

end Papers.arxiv_2405_15887
