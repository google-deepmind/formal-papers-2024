/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2411_11610.Approximate
public import Papers.arxiv_2411_11610.Extension

import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Examples and counterexamples

This file shows that the hypotheses of the main results can be satisfied, and that three statements
of `arXiv:2411.11610v2` need a correction.

## Main declarations

* `exampleProblem`: predictive control problems for the scalar system `x⁺ = -x + x³ + u + w`.
* `example_isCBF`: Theorems 2, 3 and 5 apply if the terminal set satisfies the constraints strictly.
* `exists_not_isCBF_hPB`: Theorem 2 fails under Assumption 2 as stated.
* `certified_not_feasible`: a certified input need not be feasible in the safety filter (9).
* `approx_not_isClassKCBF`: the last claim of Section V-B fails as stated.
-/

public section

open Set Filter Topology Metric

namespace Papers.arxiv_2411_11610

/-! ### Theorem 2 with terminal constraints which are only satisfied with equality -/

/-- The scalar system `x⁺ = -x + x³ + u + w` with `𝒰 = {0}`. -/
@[expose] def exampleSystem : ControlSystem ℝ ℝ ℝ where
  f x u w := -x + x ^ 3 + u + w
  continuous_f := by fun_prop
  inputs := {0}
  isCompact_inputs := isCompact_singleton

lemma exampleSystem_nom (x : ℝ) : exampleSystem.nom x 0 = -x + x ^ 3 := by
  simp [ControlSystem.nom, exampleSystem]

/-- `|-x + x³| = |x| - |x|³` for `|x| ≤ 1`. -/
lemma abs_example {x : ℝ} (hx : |x| ≤ 1) : |-x + x ^ 3| = |x| - |x| ^ 3 := by
  have h1 : -x + x ^ 3 = -(x * (1 - x ^ 2)) := by ring
  have h2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx
  rw [h1, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr h2), ← sq_abs]
  ring

/-- `h_f(x) = |x|` is a CBF on `[-1/2, 1/2]` with decrease function `|x|³`. -/
lemma isCBFWith_abs : IsCBFWith exampleSystem (fun x ↦ |x|) (fun x ↦ |x| ^ 3)
    {x | |x| ≤ 1 / 2} := by
  have hD : {x : ℝ | |x| ≤ 1 / 2} = closedBall 0 (1 / 2) := by ext; simp
  have hcomp : IsCompact {x : ℝ | |x| ≤ 1 / 2} := hD ▸ isCompact_closedBall _ _
  have key : ∀ x : ℝ, |x| ≤ 1 / 2 → ∃ u ∈ exampleSystem.inputs,
      exampleSystem.nom x u ∈ {x : ℝ | |x| ≤ 1 / 2} ∧ |exampleSystem.nom x u| ≤ |x| - |x| ^ 3 := by
    intro x hx
    have h1 := abs_example (hx.trans (by norm_num))
    have h2 : 0 ≤ |x| ^ 3 := by positivity
    refine ⟨0, rfl, ?_, ?_⟩
    · rw [exampleSystem_nom]
      change |-x + x ^ 3| ≤ 1 / 2
      linarith
    · rw [exampleSystem_nom, h1]
  refine ⟨hcomp, hcomp.inter_right (isClosed_le continuous_abs continuous_const),
    ⟨0, by simp [safeSet]⟩, continuous_abs.continuousOn, (continuous_abs.pow 3).continuousOn,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have : 0 < |x| := not_le.mp fun h ↦ hx.2 ⟨hx.1, h⟩
    positivity
  · exact (nextInf_le_iff hcomp.isClosed continuous_abs.continuousOn x _).mpr (key x hx.1)
  · obtain ⟨u, hu, hmem, hle⟩ := key x hx.1
    have h1 : |x| ≤ 0 := hx.2
    have h2 : 0 ≤ |x| ^ 3 := by positivity
    exact (nextInf_le_iff hcomp.isClosed continuous_abs.continuousOn x _).mpr
      ⟨u, hu, hmem, by linarith⟩

/-- The predictive control problem with horizon `N = 1`, terminal CBF `h_f(x) = |x|` on
`𝒟_f = [-1/2, 1/2]`, so that `𝒮_f = {0}`, and a constraint function `c_x` with `c_x(0) ≤ 0`. -/
@[expose] noncomputable def exampleProblem (c : ℝ → ℝ) (hc : Continuous c)
    (hc1 : ∀ x, |x| - 1 ≤ c x) (hc0 : c 0 ≤ 0) : PCBFProblem ℝ ℝ ℝ Unit where
  sys := exampleSystem
  c x _ := c x
  continuous_c := continuous_pi fun _ ↦ hc
  isCompact_soft ξ _ := by
    refine (isCompact_closedBall (0 : ℝ) (ξ () + 1)).of_isClosed_subset
      (isClosed_le (continuous_pi fun _ ↦ hc) continuous_const) fun x hx ↦ ?_
    have h1 : c x ≤ ξ () := hx ()
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    linarith [hc1 x]
  N := 1
  N_pos := one_pos
  Δ i := i
  Δ_zero := Nat.cast_zero
  Δ_strictMono := Nat.strictMono_cast
  hf x := |x|
  continuous_hf := continuous_abs
  γf := 1 / 2
  γf_pos := by norm_num
  isCBF_hf := ⟨_, isCBFWith_abs⟩
  terminal_subset x hx _ := by
    have : x = 0 := abs_nonpos_iff.mp hx
    subst this
    simpa using hc0

/-- **Non-vacuity**: for `c_x(x) = |x| - 1` the terminal safe set satisfies the constraints
strictly, so that the conclusions of Theorem 2, Theorem 3 and Theorem 5 hold for this problem. -/
theorem example_isCBF :
    ∃ P : PCBFProblem ℝ ℝ ℝ Unit, (∀ x, P.hf x ≤ 0 → ∀ j, P.c x j < -P.Δ (P.N - 1)) ∧
      ∃ αf > 0, IsCBF P.sys (P.hPB αf) (P.DPB αf) ∧ IsCBF P.sys (P.hCE αf 1) (P.DPB αf) ∧
        IsISS (closedLoop P.sys (P.hPB αf) 1 fun _ ↦ univ) {0} (P.SPB αf) (P.DPB αf) := by
  let P := exampleProblem (fun x ↦ |x| - 1) (by fun_prop) (fun _ ↦ le_rfl) (by simp)
  have hP : ∀ x, P.hf x ≤ 0 → ∀ j, P.c x j < -P.Δ (P.N - 1) := fun x hx _ ↦ by
    have : x = 0 := abs_nonpos_iff.mp hx
    subst this
    simp [P, exampleProblem]
  obtain ⟨a₁, ha₁, h₁⟩ := P.exists_isCBF_hPB hP
  obtain ⟨a₂, -, h₂⟩ := P.exists_isCBF_hCE hP
  obtain ⟨a₃, -, h₃⟩ := P.exists_isISS_closedLoop hP one_pos le_rfl isCompact_singleton
    (mem_singleton (0 : ℝ))
  obtain ⟨a₄, -, h₄⟩ := P.exists_isRobustlyInvariant_exact hP one_pos
  let a := max a₁ (max a₂ (max a₃ a₄))
  have ha : a₁ ≤ a ∧ a₂ ≤ a ∧ a₃ ≤ a ∧ a₄ ≤ a := by simp [a]
  have ha0 : 0 < a := ha₁.trans_le ha.1
  exact ⟨P, hP, a, ha0, ⟨_, h₁ a ha.1⟩, ⟨_, (h₂ a ha.2.1 1 zero_le_one).2⟩,
    (h₃ a ha.2.2.1 _ (P.continuous_hPB ha0.le) (fun _ _ ↦ rfl) _ (h₄ a ha.2.2.2 _)).2⟩

/-- The PCBF of the example. -/
lemma example_hPB {c : ℝ → ℝ} (hc : Continuous c) (hc1 : ∀ x, |x| - 1 ≤ c x) (hc0 : c 0 ≤ 0)
    {αf : ℝ} (hα : 0 ≤ αf) (x : ℝ) :
    (exampleProblem c hc hc1 hc0).hPB αf x = αf * |-x + x ^ 3| + max 0 (c x) := by
  set P := exampleProblem c hc hc1 hc0 with hP
  obtain ⟨us, hus, h, -⟩ := P.exists_optimal hα x
  have hu0 : us 0 = 0 := hus 0 (mem_univ 0)
  have htraj : P.traj x us 1 = -x + x ^ 3 := by
    rw [PCBFProblem.traj, PCBFProblem.traj, hu0]
    exact exampleSystem_nom x
  have hpen : P.penalty x 0 = max 0 (c x) := by
    rw [PCBFProblem.penalty, EuclideanSpace.norm_eq]
    simp [hP, exampleProblem]
  have hN : P.N = 1 := rfl
  have hΔ : P.Δ 0 = 0 := P.Δ_zero
  have hf : ∀ y, P.hf y = |y| := fun _ ↦ rfl
  rw [h, PCBFProblem.cost, hN, Finset.sum_range_one, hΔ, PCBFProblem.traj, hpen, htraj, hf,
    max_eq_right (abs_nonneg _)]

/-- **Theorem 2 fails under Assumption 2 as stated.**  There is a problem which satisfies
Assumptions 1 and 2, with `𝒮_f ⊆ 𝒳̄_{N-1}(0)`, such that `h_PB` is not a CBF on `𝒟_PB` for any
`α_f > 0`.  In the example `𝒮_f = {0}` lies on the boundary of the constraint `x ≤ 0`, and from
small negative states the system jumps to positive states.  The slack which this requires is linear
in `|x|`, but the decrease of `h_f` is only cubic. -/
theorem exists_not_isCBF_hPB : ∃ P : PCBFProblem ℝ ℝ ℝ Unit,
    ∀ αf > 0, ¬ IsCBF P.sys (P.hPB αf) (P.DPB αf) := by
  have hc : Continuous fun x : ℝ ↦ max x (|x| - 1) := by fun_prop
  have hc0 : max (0 : ℝ) (|(0 : ℝ)| - 1) ≤ 0 := by simp
  refine ⟨exampleProblem (fun x ↦ max x (|x| - 1)) hc (fun _ ↦ le_max_right _ _) hc0,
    fun αf hα ⟨Δh, H⟩ ↦ ?_⟩
  set P := exampleProblem (fun x ↦ max x (|x| - 1)) hc (fun _ ↦ le_max_right _ _) hc0 with hP
  have hform : ∀ x, P.hPB αf x = αf * |-x + x ^ 3| + max 0 (max x (|x| - 1)) :=
    example_hPB hc _ hc0 hα.le
  -- the state `-r` with `0 < r ≤ 1/2` and `α_f r² < 1`
  obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ αf * r ^ 2 < 1 := by
    refine ⟨1 / (2 * (1 + αf)), by positivity, ?_, ?_⟩
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    · rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
      nlinarith
  set s := r - r ^ 3 with hs
  have hr3 : 0 < r ^ 3 := by positivity
  have hs0 : 0 < s := by
    have : r ^ 3 = r * r ^ 2 := by ring
    have : r * r ^ 2 ≤ r * (1 / 4) := mul_le_mul_of_nonneg_left (by nlinarith) hr0.le
    linarith
  have hsr : s ≤ r := by linarith
  have hnext : -(-r) + (-r) ^ 3 = s := by rw [hs]; ring
  have h1 : P.hPB αf (-r) = αf * s := by
    rw [hform, hnext, abs_of_pos hs0, abs_neg, abs_of_pos hr0,
      max_eq_left (max_le (by linarith) (by linarith)), add_zero]
  have h2 : P.hPB αf s = αf * (s - s ^ 3) + s := by
    have h3 := abs_example (x := s) (by rw [abs_of_pos hs0]; linarith)
    rw [abs_of_pos hs0] at h3
    rw [hform, h3, abs_of_pos hs0, max_eq_left (show s - 1 ≤ s by linarith), max_eq_right hs0.le]
  have hgrow : P.hPB αf (-r) < P.hPB αf s := by
    rw [h1, h2]
    have h3 : αf * s ^ 2 ≤ αf * r ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hsr 2) hα.le
    have h4 : s * (αf * s ^ 2) < s * 1 := mul_lt_mul_of_pos_left (h3.trans_lt hr2) hs0
    have h5 : αf * (s - s ^ 3) = αf * s - s * (αf * s ^ 2) := by ring
    linarith
  have hpos : 0 < P.hPB αf (-r) := by rw [h1]; positivity
  have hmem : -r ∈ P.DPB αf \ safeSet (P.hPB αf) (P.DPB αf) := by
    refine ⟨?_, fun h ↦ absurd h.2 (not_le.mpr hpos)⟩
    change P.hPB αf (-r) ≤ αf * (1 / 2)
    rw [h1]
    exact mul_le_mul_of_nonneg_left (hsr.trans hr1) hα.le
  obtain ⟨u, hu, -, hle⟩ := (nextInf_le_iff H.isCompact_domain.isClosed H.continuousOn (-r) _).mp
    (H.nextInf_le _ hmem)
  have hu0 : u = 0 := hu
  have hx : P.sys.nom (-r) u = s := by
    rw [hu0, ← hnext]
    exact exampleSystem_nom (-r)
  rw [hx] at hle
  linarith [H.decrease_pos _ hmem]

/-! ### Certified inputs -/

/-- The scalar integrator `x⁺ = x + u + w` with `𝒰 = [-1, 1]`. -/
@[expose] def integrator : ControlSystem ℝ ℝ ℝ where
  f x u w := x + u + w
  continuous_f := by fun_prop
  inputs := Icc (-1) 1
  isCompact_inputs := isCompact_Icc

/-- **A certified input need not be feasible in (9)**, so that it need not be optimal in (9)
either. For the scalar integrator, `ĥ(x) = x` and `c_Δ = 1`, the input `u_p = -1/2` in the state
`x = 1/2` is certified as `ĥ(f(x, u_p, 0)) = 0`, but (9) requires the maximal decrease `1`. -/
theorem certified_not_feasible : IsCertified integrator (fun x ↦ x) (1 / 2) (-1 / 2) ∧
    (-1 / 2 : ℝ) ∉ filterInputs integrator (fun x ↦ x) 1 (1 / 2) := by
  constructor
  · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num [ControlSystem.nom, integrator]
  · rintro ⟨-, hle⟩
    have hnom : ∀ x u, integrator.nom x u = x + u := fun x u ↦ add_zero _
    have h1 := le_approxDecrease (sys := integrator) (hhat := fun x ↦ x) continuous_id
      (x := 1 / 2) (u := -1) ⟨le_rfl, by norm_num⟩
    have h2 : decreaseGain integrator (fun x ↦ x) 1 (1 / 2) = 1 := by
      rw [decreaseGain]
      split_ifs <;> rfl
    rw [h2, one_mul] at hle
    simp only [hnom] at h1 hle
    linarith

/-! ### Approximations which are not control barrier functions -/

/-- The scalar system `x⁺ = 3/2 - |x| + u + w` with `𝒰 = {0}`. -/
@[expose] noncomputable def foldSystem : ControlSystem ℝ ℝ ℝ where
  f x u w := 3 / 2 - |x| + u + w
  continuous_f := by fun_prop
  inputs := {0}
  isCompact_inputs := isCompact_singleton

lemma foldSystem_nom (x : ℝ) : foldSystem.nom x 0 = 3 / 2 - |x| := by
  simp [ControlSystem.nom, foldSystem]

/-- **The last claim of Section V-B fails as stated.**  For `ĥ(x) = |x| - 1` and `γ̂ = 1` the
decrease `Δĥ` is positive on `𝒟̂ ∖ 𝒮̂`, but `max {0, ĥ}` is not a CBF according to Definition 4,
because the safe set `𝒮̂ = [-1, 1]` is not control invariant: the state `0` is mapped to `3/2`. -/
theorem approx_not_isClassKCBF :
    (∀ x : ℝ, |x| - 1 ≤ 1 → 0 < |x| - 1 → 0 < approxDecrease foldSystem (fun x ↦ |x| - 1) x) ∧
      ¬ IsClassKCBF foldSystem (fun x ↦ max 0 (|x| - 1)) {x | |x| - 1 ≤ 1} := by
  constructor
  · intro x hx hx'
    have h1 := le_approxDecrease (sys := foldSystem) (hhat := fun x ↦ |x| - 1)
      (by fun_prop) (x := x) (u := 0) rfl
    simp only [foldSystem_nom] at h1
    have h2 : abs (3 / 2 - |x|) < |x| := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  · intro H
    have h0 : (0 : ℝ) ∈ safeSet (fun x : ℝ ↦ max 0 (|x| - 1)) {x | |x| - 1 ≤ 1} := by
      simp [safeSet]
    obtain ⟨α₃, h₃, hdec⟩ := H.exists_decrease
    obtain ⟨u, hu, -, hle⟩ := (nextInf_le_iff H.isCompact_domain.isClosed
      (by fun_prop : Continuous fun x : ℝ ↦ max 0 (|x| - 1)).continuousOn 0 _).mp (hdec 0 h0.1)
    have hu0 : u = 0 := hu
    rw [hu0, foldSystem_nom, infDist_zero_of_mem h0, h₃.map_zero] at hle
    norm_num at hle

end Papers.arxiv_2411_11610
