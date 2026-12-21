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
* `integratorProblem`, `integratorProblem_nonVacuous`: Theorems 1, 2, 3 and 5 apply to an
  integrator with the inputs `[-1, 1]`, the horizon `N = 2`, the disturbances `[-1/4, 1/4]` and the
  non-constant approximation `integratorApprox` with error `ε_h = 1/8`.
  `integratorProblem_isRobustlyInvariant` proves the invariance assumption of Theorem 5 for it.
* `integratorProblem_hbarPB_neg`, `integratorProblem_ΔhPB_pos`,
  `integratorProblem_isCBFWith_approx`: `h̄_PB`, `h_CE` and `Δh_PB` take non-zero values, and
  `isCBFWith_approx` applies to an approximation with a non-zero error.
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

/-! ### A non-degenerate predictive control problem -/

lemma integrator_nom (x u : ℝ) : integrator.nom x u = x + u := add_zero _

lemma neg_mem_integrator_inputs {x : ℝ} (hx : |x| ≤ 1) : -x ∈ integrator.inputs := by
  rw [abs_le] at hx
  exact ⟨by linarith, by linarith⟩

/-- `h_f(x) = |x| - 1/2` is a CBF for the integrator on `𝒟_f = [-1, 1]` with decrease function
`|x|`: the input `u = -x` steers every state of `𝒟_f` to `0`. -/
lemma isCBFWith_integrator : IsCBFWith integrator (fun x ↦ |x| - 1 / 2) (fun x ↦ |x|)
    {x | |x| - 1 / 2 ≤ 1 / 2} := by
  have hD : {x : ℝ | |x| - 1 / 2 ≤ 1 / 2} = closedBall 0 1 := by
    ext x
    simp only [mem_ofPred_eq, mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    constructor <;> intro h <;> linarith
  have hcomp : IsCompact {x : ℝ | |x| - 1 / 2 ≤ 1 / 2} := hD ▸ isCompact_closedBall _ _
  have hcont : Continuous fun x : ℝ ↦ |x| - 1 / 2 := by fun_prop
  have key : ∀ x : ℝ, |x| - 1 / 2 ≤ 1 / 2 → ∃ u ∈ integrator.inputs,
      integrator.nom x u ∈ {x : ℝ | |x| - 1 / 2 ≤ 1 / 2} ∧
        |integrator.nom x u| - 1 / 2 ≤ |x| - 1 / 2 - |x| := fun x hx ↦
    ⟨-x, neg_mem_integrator_inputs (by linarith), by norm_num [integrator_nom],
      by simp [integrator_nom]⟩
  refine ⟨hcomp, hcomp.inter_right (isClosed_le hcont continuous_const),
    ⟨0, by norm_num [safeSet]⟩, hcont.continuousOn, continuous_abs.continuousOn,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have : 1 / 2 < |x| := not_le.mp fun h ↦ hx.2 ⟨hx.1, by linarith⟩
    linarith
  · exact (nextInf_le_iff hcomp.isClosed hcont.continuousOn x _).mpr (key x hx.1)
  · obtain ⟨u, hu, hmem, hle⟩ := key x hx.1
    exact (nextInf_le_iff hcomp.isClosed hcont.continuousOn x _).mpr
      ⟨u, hu, hmem, by linarith [abs_nonneg x]⟩

/-- The predictive control problem for the integrator `x⁺ = x + u + w` with `𝒰 = [-1, 1]`, the
constraint `|x| ≤ 2`, the horizon `N = 2` with the tightenings `Δ_i = i`, and the terminal CBF
`h_f(x) = |x| - 1/2` on `𝒟_f = [-1, 1]`. -/
@[expose] noncomputable def integratorProblem : PCBFProblem ℝ ℝ ℝ Unit where
  sys := integrator
  c x _ := |x| - 2
  continuous_c := continuous_pi fun _ ↦ by fun_prop
  isCompact_soft ξ _ := by
    refine (isCompact_closedBall (0 : ℝ) (ξ () + 2)).of_isClosed_subset
      (isClosed_le (continuous_pi fun _ ↦ by fun_prop) continuous_const) fun x hx ↦ ?_
    have h1 : |x| - 2 ≤ ξ () := hx ()
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    linarith
  N := 2
  N_pos := two_pos
  Δ i := i
  Δ_zero := Nat.cast_zero
  Δ_strictMono := Nat.strictMono_cast
  hf x := |x| - 1 / 2
  continuous_hf := by fun_prop
  γf := 1 / 2
  γf_pos := by norm_num
  isCBF_hf := ⟨_, isCBFWith_integrator⟩
  terminal_subset x hx _ := by
    have h1 : |x| - 1 / 2 ≤ 0 := hx
    change |x| - 2 ≤ -((2 - 1 : ℕ) : ℝ)
    norm_num
    linarith

/-- The terminal safe set `𝒮_f = [-1/2, 1/2]` satisfies the tightened constraints strictly. -/
lemma integratorProblem_strict : ∀ x, integratorProblem.hf x ≤ 0 →
    ∀ j, integratorProblem.c x j < -integratorProblem.Δ (integratorProblem.N - 1) := by
  intro x hx _
  have h1 : |x| - 1 / 2 ≤ 0 := hx
  change |x| - 2 < -((2 - 1 : ℕ) : ℝ)
  norm_num
  linarith

lemma integratorProblem_penalty (y t : ℝ) :
    integratorProblem.penalty y t = max 0 (|y| - 2 + t) := by
  rw [PCBFProblem.penalty, EuclideanSpace.norm_eq]
  simp [integratorProblem]

/-- The cost of the integrator problem: `α_f max {0, |x₂| - 1/2} + max {0, |x₀| - 2} +
max {0, |x₁| - 1}`. -/
lemma integratorProblem_cost (αf x : ℝ) (us : ℕ → ℝ) :
    integratorProblem.cost αf x us = αf * max 0 (|x + us 0 + us 1| - 1 / 2) +
      (max 0 (|x| - 2) + max 0 (|x + us 0| - 1)) := by
  have h2 : integratorProblem.N = 2 := rfl
  simp only [PCBFProblem.cost, h2, Finset.sum_range_succ, Finset.sum_range_zero,
    integratorProblem_penalty]
  simp [PCBFProblem.traj, integratorProblem, integrator_nom]
  ring_nf

lemma integratorProblem_const_mem_inputSeqs {a : ℝ} (ha : |a| ≤ 1) :
    (fun _ ↦ a) ∈ integratorProblem.inputSeqs := fun _ _ ↦ by
  rw [abs_le] at ha
  exact ha

/-- `h_PB = 0` on `[-2, 2]`: the inputs `-x/2, -x/2` reach `0` without violating any constraint. -/
lemma integratorProblem_hPB_eq_zero {αf x : ℝ} (hα : 0 ≤ αf) (hx : |x| ≤ 2) :
    integratorProblem.hPB αf x = 0 := by
  obtain ⟨-, -, -, hmin⟩ := integratorProblem.exists_optimal hα x
  refine le_antisymm
    ((hmin _ (integratorProblem_const_mem_inputSeqs (a := -(x / 2)) ?_)).trans_eq ?_)
    (integratorProblem.hPB_nonneg hα x)
  · rw [abs_neg, abs_div, abs_two]
    linarith
  · rw [integratorProblem_cost, show x + -(x / 2) + -(x / 2) = 0 by ring,
      show x + -(x / 2) = x / 2 by ring, abs_div, abs_two]
    simp [max_eq_left (by linarith : |x| - 2 ≤ 0), max_eq_left (by linarith : |x| / 2 - 1 ≤ 0)]

/-- `h_PB ≤ 1` on `[-5/2, 5/2]`, by the inputs `-2x/5, -2x/5`. -/
lemma integratorProblem_hPB_le_one {αf x : ℝ} (hα : 0 ≤ αf) (hx : |x| ≤ 5 / 2) :
    integratorProblem.hPB αf x ≤ 1 := by
  obtain ⟨-, -, -, hmin⟩ := integratorProblem.exists_optimal hα x
  have hu : |-(2 * x / 5)| ≤ 1 := by
    rw [abs_neg, abs_div, abs_mul]
    norm_num
    linarith
  refine (hmin _ (integratorProblem_const_mem_inputSeqs hu)).trans ?_
  rw [integratorProblem_cost, show x + -(2 * x / 5) + -(2 * x / 5) = x / 5 by ring,
    show x + -(2 * x / 5) = 3 * x / 5 by ring]
  have h1 : |x / 5| - 1 / 2 ≤ 0 := by rw [abs_div]; norm_num; linarith
  have h2 : max 0 (|x| - 2) ≤ 1 / 2 := max_le (by norm_num) (by linarith)
  have h3 : max 0 (|3 * x / 5| - 1) ≤ 1 / 2 :=
    max_le (by norm_num) (by rw [abs_div, abs_mul]; norm_num; linarith)
  rw [max_eq_left h1, mul_zero, zero_add]
  linarith

/-- `max {0, |x| - 2} ≤ h_PB(x)`. -/
lemma integratorProblem_le_hPB {αf : ℝ} (hα : 0 ≤ αf) (x : ℝ) :
    max 0 (|x| - 2) ≤ integratorProblem.hPB αf x := by
  have h := integratorProblem.penalty_le_hPB hα x
  rwa [integratorProblem_penalty, add_zero] at h

/-- `𝒟_PB ⊆ (-3, 3)`: from `|x| ≥ 3` the terminal state violates `h_f ≤ 0` by at least `1/2`. -/
lemma abs_lt_three_of_mem_DPB {αf x : ℝ} (hα : 0 ≤ αf) (hx : x ∈ integratorProblem.DPB αf) :
    |x| < 3 := by
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨us, hus, h, -⟩ := integratorProblem.exists_optimal hα x
  have hu : ∀ i, |us i| ≤ 1 := fun i ↦ abs_le.mpr (hus i (mem_univ i))
  have h1 : |x| - 2 ≤ |x + us 0 + us 1| := by
    have := abs_sub_abs_le_abs_sub x (-(us 0) - us 1)
    have := abs_sub (-(us 0)) (us 1)
    rw [abs_neg] at this
    rw [show x - (-us 0 - us 1) = x + us 0 + us 1 by ring] at *
    linarith [hu 0, hu 1]
  have h2 : (1 : ℝ) / 2 ≤ max 0 (|x + us 0 + us 1| - 1 / 2) := le_max_of_le_right (by linarith)
  have h3 : integratorProblem.hPB αf x ≤ αf * (1 / 2) := hx
  rw [h, integratorProblem_cost] at h3
  nlinarith [mul_le_mul_of_nonneg_left h2 hα, le_max_right 0 (|x| - 2),
    le_max_left 0 (|x + us 0| - 1)]

lemma integratorProblem_nom (x u : ℝ) : integratorProblem.sys.nom x u = x + u := add_zero _

/-- From every state of `𝒟_PB` the admissible input `-x/3` leads to `𝒮_PB`. -/
lemma integratorProblem_step {αf x : ℝ} (hα : 0 ≤ αf) (hx : |x| < 3) :
    -(x / 3) ∈ integratorProblem.sys.inputs ∧
      integratorProblem.hPB αf (integratorProblem.sys.nom x (-(x / 3))) = 0 := by
  refine ⟨neg_mem_integrator_inputs ?_, integratorProblem_hPB_eq_zero hα ?_⟩
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  · rw [integratorProblem_nom, show x + -(x / 3) = 2 * x / 3 by ring, abs_div, abs_mul]
    norm_num
    linarith

/-- **Robust invariance** of `𝒟_PB` (Definition 5) under Algorithm 1 with `c_Δ = 1`, for the
disturbances `𝒲 = [-1/4, 1/4]`, arbitrary proposed inputs and every continuous approximation `ĥ_PB`
of `h_PB` with error at most `ε ≤ 1/8`: every applied input leads the nominal system to `h_PB ≤ 2ε`,
hence to `[-9/4, 9/4]`, and a disturbance of size at most `1/4` keeps `h_PB` below
`1 ≤ α_f γ_f`. -/
lemma integratorProblem_isRobustlyInvariant {αf ε : ℝ} (hα : 2 ≤ αf) (hε : ε ≤ 1 / 8)
    {hhat : ℝ → ℝ} (hc : Continuous hhat) (herr : ∀ y, |integratorProblem.hPB αf y - hhat y| ≤ ε)
    (Up : ℝ → Set ℝ) :
    IsRobustlyInvariant (closedLoop integratorProblem.sys hhat 1 Up) (Icc (-1 / 4) (1 / 4))
      (integratorProblem.DPB αf) := by
  have hα0 : 0 ≤ αf := by linarith
  have herr' : ∀ y, integratorProblem.hPB αf y ≤ hhat y + ε ∧
      hhat y ≤ integratorProblem.hPB αf y + ε :=
    fun y ↦ by have := abs_le.mp (herr y); constructor <;> linarith [this.1, this.2]
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (herr 0)
  intro x hx w hw y hy
  obtain ⟨up, -, u, hu, rfl⟩ := hy
  have hnext : integratorProblem.hPB αf (integratorProblem.sys.nom x u) ≤ 2 * ε := by
    rcases hu with ⟨hcert, rfl⟩ | ⟨-, hmem, -⟩
    · linarith [hcert.2, (herr' (integratorProblem.sys.nom x u)).1]
    · obtain ⟨hstar, h3⟩ := integratorProblem_step hα0 (abs_lt_three_of_mem_DPB hα0 hx)
      have h1 := le_approxDecrease hc (x := x) hstar
      have h2 : decreaseGain integratorProblem.sys hhat 1 x = 1 := by
        rw [decreaseGain]
        split_ifs <;> rfl
      have h4 := hmem.2
      rw [h2, one_mul] at h4
      linarith [(herr' (integratorProblem.sys.nom x u)).1,
        (herr' (integratorProblem.sys.nom x (-(x / 3)))).2]
  have habs : |x + u| ≤ 9 / 4 := by
    have h := integratorProblem_le_hPB hα0 (integratorProblem.sys.nom x u)
    rw [integratorProblem_nom] at h hnext
    linarith [le_max_right 0 (|x + u| - 2)]
  change integratorProblem.hPB αf (x + u + w) ≤ αf * (1 / 2)
  have hw' : |w| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
  have h5 : |x + u + w| ≤ 5 / 2 := (abs_add_le _ _).trans (by linarith)
  linarith [integratorProblem_hPB_le_one hα0 h5]

/-- The approximation `ĥ_PB(x) = h_PB(x) + min {1, |x|} / 8` of the PCBF, with error at most `1/8`.
It differs from `h_PB` by a non-constant amount, so that it changes which inputs are certified and
which inputs the safety filter (9) admits. -/
@[expose] noncomputable def integratorApprox (αf : ℝ) (x : ℝ) : ℝ :=
  integratorProblem.hPB αf x + min 1 |x| / 8

lemma continuous_integratorApprox {αf : ℝ} (hα : 0 ≤ αf) : Continuous (integratorApprox αf) :=
  (integratorProblem.continuous_hPB hα).add ((continuous_const.min continuous_abs).div_const _)

lemma abs_sub_integratorApprox_le (αf x : ℝ) :
    |integratorProblem.hPB αf x - integratorApprox αf x| ≤ 1 / 8 := by
  rw [integratorApprox, sub_add_cancel_left, abs_neg, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_nonneg (le_min zero_le_one (abs_nonneg x))]
  linarith [min_le_left 1 |x|]

/-- **Non-vacuity of Theorems 1, 2, 3 and 5** on a problem with a non-trivial input set, horizon
`N = 2` (so that `Δ_{N-1} = 1`), the disturbances `𝒲 = [-1/4, 1/4]` and, for Theorem 5, the
approximation `ĥ_PB = integratorApprox α_f`, which differs from `h_PB` by the non-constant amount
`min {1, |x|} / 8 ≤ ε_h = 1/8`.  For some `α_f ≥ 2`:
* `h_PB` is a CBF on `𝒟_PB` (Theorem 2),
* the safe set `𝒮_PB` is asymptotically stable in `𝒟_PB` under the feedback `κ(x) = -x/3`, which
  selects safe inputs (Theorem 1),
* `h_CE` is a CBF on `𝒟_PB` (Theorem 3),
* the closed loop under Algorithm 1 with `ĥ_PB = h_PB` is input-to-state stable (Theorem 5 for
  `ε_h = 0`), and
* the estimate of Theorem 5 holds for `ĥ_PB = integratorApprox α_f` and `ε_h = 1/8`.
The robust invariance which Theorem 5 assumes is proved by `integratorProblem_isRobustlyInvariant`,
for both approximations. -/
theorem integratorProblem_nonVacuous : ∃ αf ≥ 2,
    IsCBFWith integratorProblem.sys (integratorProblem.hPB αf) (integratorProblem.ΔhPB αf)
      (integratorProblem.DPB αf) ∧
    IsAsymptoticallyStable (fun x ↦ integratorProblem.sys.nom x (-(x / 3)))
      (integratorProblem.SPB αf) (integratorProblem.DPB αf) ∧
    IsCBFWith integratorProblem.sys (integratorProblem.hCE αf 1) (integratorProblem.ΔhPB αf)
      (integratorProblem.DPB αf) ∧
    IsISS (closedLoop integratorProblem.sys (integratorProblem.hPB αf) 1 fun _ ↦ univ)
      (Icc (-1 / 4) (1 / 4)) (integratorProblem.SPB αf) (integratorProblem.DPB αf) ∧
    ∃ β σw σe, IsClassKL β ∧ IsClassK σw ∧ IsClassK σe ∧
      ∀ (x w : ℕ → ℝ) (i : ℕ), x 0 ∈ integratorProblem.DPB αf →
        (∀ k < i, w k ∈ Icc (-1 / 4) (1 / 4) ∧ x (k + 1) ∈ closedLoop integratorProblem.sys
          (integratorApprox αf) 1 (fun _ ↦ univ) (x k) (w k)) →
        infDist (x i) (integratorProblem.SPB αf) ≤
          β (infDist (x 0) (integratorProblem.SPB αf)) i + σw (⨆ k : Fin i, ‖w k‖) +
            σe (1 / 8) := by
  have hP := integratorProblem_strict
  have hW : IsCompact (Icc (-1 / 4 : ℝ) (1 / 4)) := isCompact_Icc
  have h0 : (0 : ℝ) ∈ Icc (-1 / 4 : ℝ) (1 / 4) := by norm_num
  obtain ⟨a₁, -, h₁⟩ := integratorProblem.exists_isCBF_hPB hP
  obtain ⟨a₂, -, h₂⟩ := integratorProblem.exists_isCBF_hCE hP
  obtain ⟨a₃, -, h₃⟩ := integratorProblem.exists_isISS_closedLoop hP one_pos le_rfl hW h0
  obtain ⟨a₄, -, h₄⟩ := integratorProblem.exists_closedLoop_bound hP one_pos le_rfl hW h0
  let a := max 2 (max a₁ (max a₂ (max a₃ a₄)))
  have ha : 2 ≤ a ∧ a₁ ≤ a ∧ a₂ ≤ a ∧ a₃ ≤ a ∧ a₄ ≤ a := by simp [a]
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have H := h₁ a ha.2.1
  have hinv0 := integratorProblem_isRobustlyInvariant ha.1 (ε := 0) (by norm_num)
    (integratorProblem.continuous_hPB ha0) (fun y ↦ by simp) fun _ ↦ univ
  refine ⟨a, ha.1, H, ?_, (h₂ a ha.2.2.1 1 zero_le_one).2,
    (h₃ a ha.2.2.2.1 _ (integratorProblem.continuous_hPB ha0) (fun _ _ ↦ rfl) _ hinv0).2, ?_⟩
  · have hsafe : ∀ x ∈ integratorProblem.DPB a, -(x / 3) ∈ safeInputs integratorProblem.sys
        (integratorProblem.hPB a) (integratorProblem.ΔhPB a) (integratorProblem.DPB a) x := by
      intro x hx
      obtain ⟨hu, h0⟩ := integratorProblem_step ha0 (abs_lt_three_of_mem_DPB ha0 hx)
      have hinf : 0 ≤ sInf ((fun u ↦ integratorProblem.hPB a (integratorProblem.sys.nom x u)) ''
          integratorProblem.sys.inputs) :=
        Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ integratorProblem.hPB_nonneg ha0 _
      refine ⟨hu, fun _ ↦ ?_, fun _ ↦ h0.le⟩
      rw [h0, PCBFProblem.ΔhPB]
      linarith
    have hmaps : MapsTo (fun x ↦ integratorProblem.sys.nom x (-(x / 3)))
        (integratorProblem.DPB a) (integratorProblem.DPB a) := fun x hx ↦ by
      change integratorProblem.hPB a _ ≤ a * (1 / 2)
      rw [(integratorProblem_step ha0 (abs_lt_three_of_mem_DPB ha0 hx)).2]
      linarith
    have h := (H.isAsymptoticallyStable hsafe hmaps).1
    rwa [integratorProblem.safeSet_hPB ha0] at h
  · obtain ⟨β, σw, σe, hβ, hσw, hσe, hb⟩ := h₄ a ha.2.2.2.2
    exact ⟨β, σw, σe, hβ, hσw, hσe, hb _ (continuous_integratorApprox ha0) (1 / 8)
      (fun y _ ↦ abs_sub_integratorApprox_le a y) _
      (integratorProblem_isRobustlyInvariant ha.1 le_rfl (continuous_integratorApprox ha0)
        (abs_sub_integratorApprox_le a) _)⟩

/-- **Non-vacuity of `h̄_PB` and `h_CE`**: in the state `0 ∈ 𝒮_PB` the optimal value of (12) is at
most `-1/2`, so that `h_CE(0) < 0 = h_PB(0)`. -/
theorem integratorProblem_hbarPB_neg {αf : ℝ} (hα : 0 < αf) :
    (0 : ℝ) ∈ integratorProblem.SPB αf ∧ integratorProblem.hbarPB 0 ≤ -1 / 2 ∧
      integratorProblem.hCE αf 1 0 < 0 ∧ integratorProblem.hPB αf 0 = 0 := by
  have hPB0 : integratorProblem.hPB αf 0 = 0 := integratorProblem_hPB_eq_zero hα.le (by norm_num)
  have hfeas : integratorProblem.IsFeasibleSigned 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ -1 / 2)
      (-1 / 2) := by
    refine ⟨rfl, fun i _ ↦ ?_, fun i _ ↦ ?_, fun i hi _ ↦ ?_, ?_⟩
    · rw [integratorProblem_nom, add_zero]
    · exact ⟨by norm_num, by norm_num⟩
    · have hi' : (i : ℝ) ≤ 1 := by
        have : i ≤ 1 := Nat.lt_succ_iff.mp hi
        exact_mod_cast this
      change |(0 : ℝ)| - 2 ≤ -(i : ℝ) + -1 / 2
      norm_num
      linarith
    · change |(0 : ℝ)| - 1 / 2 ≤ -1 / 2
      norm_num
  have hbar : integratorProblem.hbarPB 0 ≤ -1 / 2 :=
    ((integratorProblem.isLeast_hbarPB 0).2 ⟨_, _, _, _, hfeas, rfl⟩).trans
      (integratorProblem.maxSlack_le_iff.mpr ⟨le_rfl, fun _ _ _ ↦ le_rfl⟩)
  have hS : (0 : ℝ) ∈ integratorProblem.SPB αf := hPB0
  refine ⟨hS, hbar, ?_, hPB0⟩
  have hCE0 : integratorProblem.hCE αf 1 0 = integratorProblem.hbarPB 0 := by
    simp [PCBFProblem.hCE, hS]
  linarith

/-- **Non-vacuity of `Δh_PB`**: the state `9/4` lies in `𝒟_PB ∖ 𝒮_PB` and the decrease of `h_PB`
there is positive. -/
theorem integratorProblem_ΔhPB_pos {αf : ℝ} (hα : 2 ≤ αf) :
    (9 / 4 : ℝ) ∈ integratorProblem.DPB αf \ integratorProblem.SPB αf ∧
      0 < integratorProblem.ΔhPB αf (9 / 4) := by
  have hα0 : 0 ≤ αf := by linarith
  have hlow : 1 / 4 ≤ integratorProblem.hPB αf (9 / 4) := by
    have h := integratorProblem_le_hPB hα0 (9 / 4)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4)] at h
    norm_num at h ⊢
    linarith
  have hup : integratorProblem.hPB αf (9 / 4) ≤ 1 :=
    integratorProblem_hPB_le_one hα0 (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hnext : integratorProblem.hPB αf (integratorProblem.sys.nom (9 / 4) (-1)) = 0 :=
    integratorProblem_hPB_eq_zero hα0 (by rw [integratorProblem_nom]; norm_num)
  have hinf : sInf ((fun u ↦ integratorProblem.hPB αf (integratorProblem.sys.nom (9 / 4) u)) ''
      integratorProblem.sys.inputs) ≤ 0 :=
    hnext ▸ csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ integratorProblem.hPB_nonneg hα0 _⟩
      ⟨-1, neg_mem_integrator_inputs (by norm_num), rfl⟩
  refine ⟨⟨show _ ≤ αf * (1 / 2) by linarith, fun h ↦ ?_⟩, ?_⟩
  · have h' : integratorProblem.hPB αf (9 / 4) = 0 := h
    linarith
  · rw [PCBFProblem.ΔhPB]
    linarith

/-- **Non-vacuity of `isCBFWith_approx`**: its hypotheses hold for the approximation
`ĥ(x) = h_PB(x) - min {1, |x|} / 4` of the PCBF of `integratorProblem`, which differs from `h_PB` by
a non-constant amount of at most `1/4`, with `γ̂ = α_f/2 - 1/4`.  The sublevel set `{ĥ ≤ γ̂}` lies
in `𝒟_PB`. -/
theorem integratorProblem_isCBFWith_approx {αf : ℝ} (hα : 2 ≤ αf) :
    IsCBFWith integratorProblem.sys (fun x ↦ integratorProblem.hPB αf x - min 1 |x| / 4)
        (approxDecrease integratorProblem.sys fun x ↦ integratorProblem.hPB αf x - min 1 |x| / 4)
        {x | integratorProblem.hPB αf x - min 1 |x| / 4 ≤ αf / 2 - 1 / 4} ∧
      IsClassKCBF integratorProblem.sys
        (fun x ↦ max 0 (integratorProblem.hPB αf x - min 1 |x| / 4))
        {x | integratorProblem.hPB αf x - min 1 |x| / 4 ≤ αf / 2 - 1 / 4} := by
  have hα0 : 0 ≤ αf := by linarith
  have hg : ∀ x : ℝ, 0 ≤ min 1 |x| / 4 ∧ min 1 |x| / 4 ≤ 1 / 4 := fun x ↦
    ⟨by positivity, by linarith [min_le_left 1 |x|]⟩
  have hc : Continuous fun x ↦ integratorProblem.hPB αf x - min 1 |x| / 4 :=
    (integratorProblem.continuous_hPB hα0).sub ((continuous_const.min continuous_abs).div_const _)
  have hDPB : ∀ x, integratorProblem.hPB αf x - min 1 |x| / 4 ≤ αf / 2 - 1 / 4 →
      x ∈ integratorProblem.DPB αf := fun x hx ↦
    show _ ≤ αf * (1 / 2) by linarith [(hg x).2]
  have hD : IsCompact {x | integratorProblem.hPB αf x - min 1 |x| / 4 ≤ αf / 2 - 1 / 4} :=
    (integratorProblem.isCompact_DPB hα0).of_isClosed_subset (isClosed_le hc continuous_const) hDPB
  refine isCBFWith_approx hc (by linarith) hD
    ⟨0, by rw [integratorProblem_hPB_eq_zero hα0 (by norm_num)]; norm_num⟩ (fun x hx hpos ↦ ?_)
    fun x hx ↦ ?_
  · obtain ⟨hu, h0⟩ := integratorProblem_step hα0 (abs_lt_three_of_mem_DPB hα0 (hDPB x hx))
    have h := le_approxDecrease hc (x := x) hu
    rw [h0] at h
    linarith [(hg (integratorProblem.sys.nom x (-(x / 3)))).1]
  · have hx' : x ∈ integratorProblem.DPB αf :=
      show _ ≤ αf * (1 / 2) by linarith [(hg x).2]
    obtain ⟨hu, h0⟩ := integratorProblem_step hα0 (abs_lt_three_of_mem_DPB hα0 hx')
    exact ⟨_, hu, by rw [h0]; linarith [(hg (integratorProblem.sys.nom x (-(x / 3)))).1]⟩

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
