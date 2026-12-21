/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_11610.CBF

import Mathlib.Tactic
import Mathlib.Topology.Order.Compact

/-!
# The predictive control barrier function

Section III of `arXiv:2411.11610v2`: the predictive control barrier function (PCBF) `h_PB`, the
optimal value of the soft-constrained predictive optimisation problem (7), and the proof that it is
a CBF (Theorem 2 and Corollary 1).

The paper cites Theorem 2 with the assumption `𝒮_f ⊆ 𝒳̄_{N-1}(0)` on the terminal safe set.  With
this assumption the statement fails, see `Examples.lean`.  Here it is proved if the terminal safe
set satisfies the tightened constraints strictly, `c_x < -Δ_{N-1}` on `𝒮_f`.

## Main declarations

* `PCBFProblem`: the data of the problem, with Assumptions 1 and 2.
* `PCBFProblem.hPB`: the PCBF (7), `PCBFProblem.isLeast_hPB`: the minimum exists.
* `PCBFProblem.exists_isCBF_hPB`: Theorem 2.
* `PCBFProblem.exists_isClassKCBF_hPB`: Corollary 1.
-/

public section

open Set Filter Topology Metric

namespace Papers.arxiv_2411_11610

/-- The data of the predictive control problems (6), (7) and (12), with Assumptions 1 and 2. -/
structure PCBFProblem (X U W ι : Type*) [MetricSpace X] [TopologicalSpace U] [TopologicalSpace W]
    [Zero W] where
  /-- The system (1) with its input constraints. -/
  sys : ControlSystem X U W
  /-- The constraint function `c_x`. -/
  c : X → ι → ℝ
  /-- `c_x` is continuous (Assumption 1). -/
  continuous_c : Continuous c
  /-- The soft-constrained sets `𝒳(ξ)` are compact for `ξ ≥ 0` (Assumption 1). -/
  isCompact_soft : ∀ ξ : ι → ℝ, 0 ≤ ξ → IsCompact {x | c x ≤ ξ}
  /-- The horizon `N`. -/
  N : ℕ
  /-- `N ≥ 1`. -/
  N_pos : 0 < N
  /-- The constraint tightenings `Δ_i`.  Only `Δ_0, …, Δ_{N-1}` are used. -/
  Δ : ℕ → ℝ
  /-- `Δ_0 = 0`. -/
  Δ_zero : Δ 0 = 0
  /-- `Δ_i > Δ_{i-1}`. -/
  Δ_strictMono : StrictMono Δ
  /-- The terminal CBF `h_f`. -/
  hf : X → ℝ
  /-- `h_f` is continuous. -/
  continuous_hf : Continuous hf
  /-- The level `γ_f` of the terminal domain `𝒟_f = {x | h_f(x) ≤ γ_f}`. -/
  γf : ℝ
  /-- `γ_f > 0`. -/
  γf_pos : 0 < γf
  /-- `h_f` is a CBF on `𝒟_f` (Assumption 2). -/
  isCBF_hf : IsCBF sys hf {x | hf x ≤ γf}
  /-- `𝒮_f ⊆ 𝒳̄_{N-1}(0)` (Assumption 2). -/
  terminal_subset : ∀ x, hf x ≤ 0 → ∀ j, c x j ≤ -Δ (N - 1)

namespace PCBFProblem
variable {X U W ι : Type*} [MetricSpace X] [TopologicalSpace U] [TopologicalSpace W] [Zero W]

section Definitions
variable [Fintype ι] (P : PCBFProblem X U W ι)

/-- The constraints of the problem (7): a state sequence, an input sequence, slack variables `ξ_i`
for `i < N` and a terminal slack variable `ξ_N`. -/
@[expose] def IsFeasible (x : X) (xs : ℕ → X) (us : ℕ → U) (ξ : ℕ → ι → ℝ) (ξN : ℝ) : Prop :=
  xs 0 = x ∧ (∀ i < P.N, xs (i + 1) = P.sys.nom (xs i) (us i)) ∧ (∀ i < P.N, us i ∈ P.sys.inputs) ∧
    (∀ i < P.N, ∀ j, P.c (xs i) j ≤ -P.Δ i + ξ i j ∧ 0 ≤ ξ i j) ∧ P.hf (xs P.N) ≤ ξN ∧ 0 ≤ ξN

/-- The objective values `α_f ξ_N + ∑_{i < N} ‖ξ_i‖` of the problem (7). -/
@[expose] def values (αf : ℝ) (x : X) : Set ℝ :=
  {v | ∃ xs us ξ ξN, P.IsFeasible x xs us ξ ξN ∧
    v = αf * ξN + ∑ i ∈ Finset.range P.N, ‖(WithLp.toLp 2 (ξ i) : EuclideanSpace ℝ ι)‖}

/-- **The PCBF** `h_PB`, the optimal value of the problem (7).  The minimum exists, see
`isLeast_hPB`. -/
@[expose] noncomputable def hPB (αf : ℝ) (x : X) : ℝ := sInf (P.values αf x)

/-- The domain `𝒟_PB = {x | h_PB(x) ≤ α_f γ_f}`. -/
@[expose] def DPB (αf : ℝ) : Set X := {x | P.hPB αf x ≤ αf * P.γf}

/-- The safe set `𝒮_PB = {x | h_PB(x) = 0}`. -/
@[expose] def SPB (αf : ℝ) : Set X := {x | P.hPB αf x = 0}

end Definitions

/-! ### Predicted trajectories -/

section Trajectories
variable (P : PCBFProblem X U W ι)

/-- The nominal trajectory from `x` under the inputs `𝐮`. -/
@[expose] def traj (x : X) (us : ℕ → U) : ℕ → X
  | 0 => x
  | i + 1 => P.sys.nom (traj x us i) (us i)

lemma continuous_traj (i : ℕ) : Continuous fun p : X × (ℕ → U) ↦ P.traj p.1 p.2 i := by
  induction i with
  | zero => exact continuous_fst
  | succ i ih =>
    exact P.sys.continuous_nom.comp (ih.prodMk ((continuous_apply i).comp continuous_snd))

lemma traj_congr (x : X) {us vs : ℕ → U} {n : ℕ} (h : ∀ i < n, us i = vs i) :
    ∀ i ≤ n, P.traj x us i = P.traj x vs i := by
  intro i
  induction i with
  | zero => exact fun _ ↦ rfl
  | succ i ih => exact fun hi ↦ by rw [traj, traj, ih (by lia), h i (by lia)]

lemma eq_traj {x : X} {xs : ℕ → X} {us : ℕ → U} {n : ℕ} (h0 : xs 0 = x)
    (h : ∀ i < n, xs (i + 1) = P.sys.nom (xs i) (us i)) : ∀ i ≤ n, xs i = P.traj x us i := by
  intro i
  induction i with
  | zero => exact fun _ ↦ h0
  | succ i ih => exact fun hi ↦ by rw [h i (by lia), ih (by lia), traj]

/-- The input sequence `(u_1, …, u_{N-1}, u_f)` which is shifted by one step and extended by `u_f`.
-/
@[expose] def shift (us : ℕ → U) (uf : U) (i : ℕ) : U := if i + 1 < P.N then us (i + 1) else uf

lemma traj_shift (x : X) (us : ℕ → U) (uf : U) : ∀ i < P.N,
    P.traj (P.sys.nom x (us 0)) (P.shift us uf) i = P.traj x us (i + 1) := by
  intro i
  induction i with
  | zero => exact fun _ ↦ rfl
  | succ i ih =>
    intro hi
    rw [traj, ih (by lia), shift, ite_eq_left hi]
    rfl

lemma traj_shift_last (x : X) (us : ℕ → U) (uf : U) :
    P.traj (P.sys.nom x (us 0)) (P.shift us uf) P.N = P.sys.nom (P.traj x us P.N) uf := by
  obtain ⟨M, hM⟩ : ∃ M, P.N = M + 1 := ⟨P.N - 1, by have := P.N_pos; lia⟩
  have h1 := P.traj_shift x us uf M (by lia)
  have h2 : P.shift us uf M = uf := ite_eq_right (by lia)
  rw [hM, traj, h1, h2]

/-- The terminal domain is compact. -/
lemma isCompact_Df : IsCompact {x | P.hf x ≤ P.γf} := by
  obtain ⟨_, H⟩ := P.isCBF_hf
  exact H.isCompact_domain

lemma mem_safeSet_hf {x : X} : x ∈ safeSet P.hf {x | P.hf x ≤ P.γf} ↔ P.hf x ≤ 0 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans P.γf_pos.le, h⟩⟩

/-- From every state of `𝒮_f` an admissible input keeps the nominal system in `𝒮_f`. -/
lemma exists_terminal_input {x : X} (hx : P.hf x ≤ 0) :
    ∃ u ∈ P.sys.inputs, P.hf (P.sys.nom x u) ≤ 0 := by
  obtain ⟨_, H⟩ := P.isCBF_hf
  obtain ⟨u, hu, -⟩ := H.exists_safeInput (hx.trans P.γf_pos.le)
  exact ⟨u, hu.1, hu.2.2 (P.mem_safeSet_hf.mpr hx)⟩

lemma exists_hf_nonpos : ∃ x, P.hf x ≤ 0 := by
  obtain ⟨_, H⟩ := P.isCBF_hf
  obtain ⟨x, hx⟩ := H.nonempty_safeSet
  exact ⟨x, hx.2⟩

lemma inputs_nonempty : P.sys.inputs.Nonempty := by
  obtain ⟨x, hx⟩ := P.exists_hf_nonpos
  obtain ⟨u, hu, -⟩ := P.exists_terminal_input hx
  exact ⟨u, hu⟩

/-- The admissible input sequences. -/
@[expose] def inputSeqs : Set (ℕ → U) := univ.pi fun _ ↦ P.sys.inputs

lemma isCompact_inputSeqs : IsCompact P.inputSeqs :=
  isCompact_univ_pi fun _ ↦ P.sys.isCompact_inputs

lemma inputSeqs_nonempty : P.inputSeqs.Nonempty := by
  obtain ⟨u, hu⟩ := P.inputs_nonempty
  exact ⟨fun _ ↦ u, fun _ _ ↦ hu⟩

lemma shift_mem {us : ℕ → U} (hus : us ∈ P.inputSeqs) {uf : U} (huf : uf ∈ P.sys.inputs) :
    P.shift us uf ∈ P.inputSeqs := fun i _ ↦ by
  rw [shift]
  split_ifs
  · exact hus (i + 1) (mem_univ _)
  · exact huf

/-- An input sequence which is admissible for `i < N` agrees there with an element of
`inputSeqs`. -/
lemma exists_mem_inputSeqs {us : ℕ → U} (hus : ∀ i < P.N, us i ∈ P.sys.inputs) :
    ∃ vs ∈ P.inputSeqs, ∀ i < P.N, us i = vs i := by
  obtain ⟨u, hu⟩ := P.inputs_nonempty
  refine ⟨fun i ↦ if i < P.N then us i else u, fun i _ ↦ ?_, fun i hi ↦ (ite_eq_left hi).symm⟩
  change (if i < P.N then us i else u) ∈ _
  split_ifs with h
  · exact hus i h
  · exact hu

/-- From every state of `𝒮_f` the nominal system can be kept in `𝒮_f`. -/
lemma exists_inputSeq_terminal {x : X} (hx : P.hf x ≤ 0) :
    ∃ us ∈ P.inputSeqs, ∀ i, P.hf (P.traj x us i) ≤ 0 := by
  have : Nonempty U := ⟨P.inputs_nonempty.choose⟩
  choose! κ hκ hκ' using fun (y : X) (hy : P.hf y ≤ 0) ↦ P.exists_terminal_input hy
  let z : ℕ → X := fun i ↦ (fun y ↦ P.sys.nom y (κ y))^[i] x
  have hz : ∀ i, P.hf (z i) ≤ 0 := fun i ↦ by
    induction i with
    | zero => exact hx
    | succ i ih =>
      change P.hf ((fun y ↦ P.sys.nom y (κ y))^[i + 1] x) ≤ 0
      rw [Function.iterate_succ_apply']
      exact hκ' _ ih
  have htraj : ∀ i, P.traj x (fun i ↦ κ (z i)) i = z i := fun i ↦ by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [traj, ih]
      exact (Function.iterate_succ_apply' (fun y ↦ P.sys.nom y (κ y)) i x).symm
  exact ⟨fun i ↦ κ (z i), fun i _ ↦ hκ _ (hz i), fun i ↦ by rw [htraj]; exact hz i⟩

end Trajectories

/-! ### The optimal slack variables -/

section Cost
variable [Fintype ι] (P : PCBFProblem X U W ι)

/-- The Euclidean norm is monotone on non-negative vectors. -/
lemma norm_toLp_le {a b : ι → ℝ} (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j) :
    ‖(WithLp.toLp 2 a : EuclideanSpace ℝ ι)‖ ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℝ ι)‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  simp only [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_abs_of_nonneg (ha j) (hab j)) 2

/-- The norm `‖max {0, c_x(y) + t 𝟏}‖` of the smallest slack for the constraint tightened by `t`. -/
@[expose] noncomputable def penalty (y : X) (t : ℝ) : ℝ :=
  ‖(WithLp.toLp 2 (fun j ↦ max 0 (P.c y j + t)) : EuclideanSpace ℝ ι)‖

lemma penalty_nonneg (y : X) (t : ℝ) : 0 ≤ P.penalty y t := norm_nonneg _

lemma penalty_mono (y : X) {s t : ℝ} (hst : s ≤ t) : P.penalty y s ≤ P.penalty y t :=
  norm_toLp_le (fun _ ↦ le_max_left _ _) fun _ ↦ max_le_max le_rfl (by linarith)

lemma le_penalty (y : X) (t : ℝ) (j : ι) : P.c y j + t ≤ P.penalty y t := by
  have h := PiLp.norm_apply_le (WithLp.toLp 2 (fun j ↦ max 0 (P.c y j + t)) : EuclideanSpace ℝ ι) j
  exact (le_max_right _ _).trans ((le_abs_self _).trans h)

lemma penalty_eq_zero_iff (y : X) (t : ℝ) : P.penalty y t = 0 ↔ ∀ j, P.c y j + t ≤ 0 := by
  constructor
  · exact fun h j ↦ (P.le_penalty y t j).trans h.le
  · intro h
    have : (fun j ↦ max 0 (P.c y j + t)) = 0 := funext fun j ↦ max_eq_left (h j)
    rw [penalty, this, WithLp.toLp_zero, norm_zero]

lemma penalty_strict (y : X) {s t : ℝ} (hst : s < t) (hpos : 0 < P.penalty y t) :
    P.penalty y s < P.penalty y t := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < P.c y j + t := by
    by_contra hcon
    exact hpos.ne' ((P.penalty_eq_zero_iff y t).mpr fun j ↦ not_lt.mp fun hj ↦ hcon ⟨j, hj⟩)
  rw [penalty, penalty, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · simp only [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_abs_of_nonneg (le_max_left _ _)
      (max_le_max le_rfl (by linarith))) 2
  · simp only [Real.norm_eq_abs, abs_of_nonneg (le_max_left (0 : ℝ) _)]
    exact pow_lt_pow_left₀ ((max_lt hj (by linarith)).trans_le (le_max_right _ _))
      (le_max_left _ _) two_ne_zero

lemma continuous_penalty (t : ℝ) : Continuous fun y ↦ P.penalty y t := by
  refine continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_))
  exact continuous_const.max (((continuous_apply j).comp P.continuous_c).add continuous_const)

/-- The objective of (7) with the smallest slack variables. -/
@[expose] noncomputable def cost (αf : ℝ) (x : X) (us : ℕ → U) : ℝ :=
  αf * max 0 (P.hf (P.traj x us P.N)) + ∑ i ∈ Finset.range P.N, P.penalty (P.traj x us i) (P.Δ i)

lemma cost_congr (αf : ℝ) (x : X) {us vs : ℕ → U} (h : ∀ i < P.N, us i = vs i) :
    P.cost αf x us = P.cost αf x vs := by
  have h1 := P.traj_congr x h
  rw [cost, cost, h1 P.N le_rfl]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h1 i (Finset.mem_range.mp hi).le]

lemma continuous_cost (αf : ℝ) : Continuous fun p : X × (ℕ → U) ↦ P.cost αf p.1 p.2 :=
  (continuous_const.mul (continuous_const.max (P.continuous_hf.comp (P.continuous_traj _)))).add
    (continuous_finsetSum _ fun i _ ↦ (P.continuous_penalty _).comp (P.continuous_traj i))

/-- The minimum over the slack variables and the state sequence. -/
lemma isLeast_values {αf : ℝ} (hα : 0 ≤ αf) (x : X) {us : ℕ → U} (hus : us ∈ P.inputSeqs)
    (hmin : ∀ vs ∈ P.inputSeqs, P.cost αf x us ≤ P.cost αf x vs) :
    IsLeast (P.values αf x) (P.cost αf x us) := by
  constructor
  · refine ⟨P.traj x us, us, fun i j ↦ max 0 (P.c (P.traj x us i) j + P.Δ i),
      max 0 (P.hf (P.traj x us P.N)), ⟨rfl, fun _ _ ↦ rfl, fun i _ ↦ hus i (mem_univ i),
        fun i _ j ↦ ⟨?_, le_max_left _ _⟩, le_max_right _ _, le_max_left _ _⟩, rfl⟩
    linarith [le_max_right 0 (P.c (P.traj x us i) j + P.Δ i)]
  · rintro _ ⟨xs, vs, ξ, ξN, ⟨h0, hdyn, hvs, hξ, hN, hN0⟩, rfl⟩
    obtain ⟨vs', hvs', heq⟩ := P.exists_mem_inputSeqs hvs
    have hxs := P.eq_traj h0 hdyn
    refine (hmin vs' hvs').trans ((P.cost_congr αf x heq).symm.le.trans ?_)
    refine add_le_add (mul_le_mul_of_nonneg_left (max_le hN0 ?_) hα)
      (Finset.sum_le_sum fun i hi ↦ ?_)
    · rw [← hxs _ le_rfl]; exact hN
    · have hi' := Finset.mem_range.mp hi
      rw [← hxs i hi'.le]
      refine norm_toLp_le (fun _ ↦ le_max_left _ _) fun j ↦ max_le (hξ i hi' j).2 ?_
      linarith [(hξ i hi' j).1]

/-- An optimal input sequence exists. -/
lemma exists_optimal {αf : ℝ} (hα : 0 ≤ αf) (x : X) : ∃ us ∈ P.inputSeqs,
    P.hPB αf x = P.cost αf x us ∧ ∀ vs ∈ P.inputSeqs, P.hPB αf x ≤ P.cost αf x vs := by
  obtain ⟨us, hus, hmin⟩ := P.isCompact_inputSeqs.exists_isMinOn P.inputSeqs_nonempty
    ((P.continuous_cost αf).comp (continuous_const.prodMk continuous_id) :
      Continuous fun us ↦ P.cost αf x us).continuousOn
  have h : P.hPB αf x = P.cost αf x us := (P.isLeast_values hα x hus hmin).csInf_eq
  exact ⟨us, hus, h, fun vs hvs ↦ h.le.trans (hmin hvs)⟩

/-- **Theorem 2, existence**: the minimum (7) exists for every state. -/
theorem isLeast_hPB {αf : ℝ} (hα : 0 ≤ αf) (x : X) : IsLeast (P.values αf x) (P.hPB αf x) := by
  obtain ⟨us, hus, h, hmin⟩ := P.exists_optimal hα x
  rw [h]
  exact P.isLeast_values hα x hus fun vs hvs ↦ h.symm.le.trans (hmin vs hvs)

lemma cost_nonneg {αf : ℝ} (hα : 0 ≤ αf) (x : X) (us : ℕ → U) : 0 ≤ P.cost αf x us :=
  add_nonneg (mul_nonneg hα (le_max_left _ _)) (Finset.sum_nonneg fun _ _ ↦ P.penalty_nonneg _ _)

lemma hPB_nonneg {αf : ℝ} (hα : 0 ≤ αf) (x : X) : 0 ≤ P.hPB αf x := by
  obtain ⟨us, -, h, -⟩ := P.exists_optimal hα x
  exact h ▸ P.cost_nonneg hα x us

/-- The PCBF is continuous. -/
theorem continuous_hPB {αf : ℝ} (hα : 0 ≤ αf) : Continuous (P.hPB αf) := by
  have h := P.isCompact_inputSeqs.continuous_sInf (f := fun x us ↦ P.cost αf x us)
    (P.continuous_cost αf)
  refine h.congr fun x ↦ ?_
  obtain ⟨us, hus, h, hmin⟩ := P.exists_optimal hα x
  rw [h]
  refine IsLeast.csInf_eq ⟨⟨us, hus, rfl⟩, ?_⟩
  rintro _ ⟨vs, hvs, rfl⟩
  exact h.symm.le.trans (hmin vs hvs)

/-- The cost vanishes if and only if all tightened constraints hold without slack. -/
lemma cost_eq_zero_iff {αf : ℝ} (hα : 0 < αf) (x : X) (us : ℕ → U) :
    P.cost αf x us = 0 ↔ P.hf (P.traj x us P.N) ≤ 0 ∧
      ∀ i < P.N, ∀ j, P.c (P.traj x us i) j + P.Δ i ≤ 0 := by
  have h1 : 0 ≤ αf * max 0 (P.hf (P.traj x us P.N)) := mul_nonneg hα.le (le_max_left _ _)
  have h2 : ∀ i ∈ Finset.range P.N, 0 ≤ P.penalty (P.traj x us i) (P.Δ i) :=
    fun _ _ ↦ P.penalty_nonneg _ _
  rw [cost, add_eq_zero_iff_of_nonneg h1 (Finset.sum_nonneg h2),
    Finset.sum_eq_zero_iff_of_nonneg h2, mul_eq_zero_iff_left hα.ne', max_eq_left_iff]
  simp only [Finset.mem_range, penalty_eq_zero_iff]

/-! ### The decrease of the PCBF -/

/-- The cost of the shifted input sequence. -/
lemma cost_shift_add (αf : ℝ) (x : X) (us : ℕ → U) (uf : U) :
    P.cost αf (P.sys.nom x (us 0)) (P.shift us uf) + P.penalty x 0 +
      ∑ i ∈ Finset.range (P.N - 1), (P.penalty (P.traj x us (i + 1)) (P.Δ (i + 1)) -
        P.penalty (P.traj x us (i + 1)) (P.Δ i)) + αf * max 0 (P.hf (P.traj x us P.N)) =
      P.cost αf x us + P.penalty (P.traj x us P.N) (P.Δ (P.N - 1)) +
        αf * max 0 (P.hf (P.sys.nom (P.traj x us P.N) uf)) := by
  obtain ⟨M, hM⟩ : ∃ M, P.N = M + 1 := ⟨P.N - 1, by have := P.N_pos; lia⟩
  have h1 : ∑ i ∈ Finset.range P.N, P.penalty
      (P.traj (P.sys.nom x (us 0)) (P.shift us uf) i) (P.Δ i) =
        ∑ i ∈ Finset.range P.N, P.penalty (P.traj x us (i + 1)) (P.Δ i) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [P.traj_shift x us uf i (Finset.mem_range.mp hi)]
  rw [cost, cost, h1, traj_shift_last]
  simp only [hM, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ (fun i ↦ P.penalty (P.traj x us (i + 1)) (P.Δ i)),
    Finset.sum_range_succ' (fun i ↦ P.penalty (P.traj x us i) (P.Δ i)), Finset.sum_sub_distrib,
    P.Δ_zero]
  change _ = _ + (_ + P.penalty x 0) + _ + _
  ring

/-- The terminal decrease.  If the terminal safe set satisfies the tightened constraints strictly
and `α_f` is sufficiently large, then the decrease of `α_f h_f` outweighs the slack of the terminal
state. -/
lemma exists_terminal_decrease (hstrict : ∀ x, P.hf x ≤ 0 → ∀ j, P.c x j < -P.Δ (P.N - 1)) :
    ∃ α₀ > 0, ∀ αf ≥ α₀, ∀ y, P.hf y ≤ P.γf → ∃ u ∈ P.sys.inputs,
      P.penalty y (P.Δ (P.N - 1)) + αf * max 0 (P.hf (P.sys.nom y u)) ≤ αf * max 0 (P.hf y) ∧
      (0 < P.hf y →
        P.penalty y (P.Δ (P.N - 1)) + αf * max 0 (P.hf (P.sys.nom y u)) < αf * max 0 (P.hf y)) := by
  obtain ⟨Δh, H⟩ := P.isCBF_hf
  obtain ⟨_, _, α₃, _, _, h₃, hall⟩ := H.exists_comparison
  set D : Set X := {x | P.hf x ≤ P.γf} with hD
  set V : Set X := {y | ∀ j, P.c y j < -P.Δ (P.N - 1)} with hV
  have hVopen : IsOpen V := by
    have : V = ⋂ j, {y | P.c y j < -P.Δ (P.N - 1)} := by ext; simp [hV]
    rw [this]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_lt ((continuous_apply j).comp P.continuous_c) continuous_const
  have hK : IsCompact (D \ V) := H.isCompact_domain.diff hVopen
  have hdist : ∀ y ∈ D, 0 < P.hf y → 0 < infDist y (safeSet P.hf D) := fun y hy hpos ↦
    (H.isCompact_safeSet.isClosed.notMem_iff_infDist_pos H.nonempty_safeSet).mp fun h ↦
      absurd h.2 (not_le.mpr hpos)
  have hV0 : ∀ y ∈ V, P.penalty y (P.Δ (P.N - 1)) = 0 := fun y hy ↦
    (P.penalty_eq_zero_iff y _).mpr fun j ↦ by linarith [hy j]
  -- `α₀` is chosen such that `α₀ α₃` exceeds the slack outside of `V`
  obtain ⟨α₀, hα₀, hbig⟩ : ∃ α₀ > 0, ∀ y ∈ D \ V,
      P.penalty y (P.Δ (P.N - 1)) < α₀ * α₃ (infDist y (safeSet P.hf D)) := by
    rcases (D \ V).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy ↦ by rw [he] at hy; exact hy.elim⟩
    · obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne
        (continuous_infDist_pt (safeSet P.hf D)).continuousOn
      obtain ⟨y₁, hy₁, hmax⟩ := hK.exists_isMaxOn hne
        (P.continuous_penalty (P.Δ (P.N - 1))).continuousOn
      have hd₀ : 0 < infDist y₀ (safeSet P.hf D) := hdist y₀ hy₀.1
        (not_le.mp fun h ↦ hy₀.2 (hstrict y₀ h))
      have hm := h₃.pos hd₀
      have hp := P.penalty_nonneg y₁ (P.Δ (P.N - 1))
      refine ⟨(P.penalty y₁ (P.Δ (P.N - 1)) + 1) / α₃ (infDist y₀ (safeSet P.hf D)),
        div_pos (by linarith) hm, fun y hy ↦ ?_⟩
      have h1 : P.penalty y (P.Δ (P.N - 1)) ≤ P.penalty y₁ (P.Δ (P.N - 1)) := hmax hy
      have h2 := h₃.mono hd₀.le (hmin hy)
      rw [div_mul_eq_mul_div, lt_div_iff₀ hm]
      have h3 := mul_le_mul_of_nonneg_left h2
        (show 0 ≤ P.penalty y₁ (P.Δ (P.N - 1)) + 1 by linarith)
      have h4 := mul_lt_mul_of_pos_right (show P.penalty y (P.Δ (P.N - 1)) <
        P.penalty y₁ (P.Δ (P.N - 1)) + 1 by linarith) hm
      linarith
  refine ⟨α₀, hα₀, fun αf hαf y hy ↦ ?_⟩
  have hαpos : 0 < αf := hα₀.trans_le hαf
  obtain ⟨u, hu, -⟩ := H.exists_safeInput hy
  have hdec := mul_le_mul_of_nonneg_left ((hall y hy).2.2.2.2 u hu) hαpos.le
  rw [mul_sub] at hdec
  have hd0 : 0 ≤ α₃ (infDist y (safeSet P.hf D)) := h₃.nonneg infDist_nonneg
  refine ⟨u, hu.1, ?_⟩
  by_cases hyV : y ∈ V
  · rw [hV0 y hyV, zero_add]
    refine ⟨by linarith [mul_nonneg hαpos.le hd0], fun hpos ↦ ?_⟩
    linarith [mul_pos hαpos (h₃.pos (hdist y hy hpos))]
  · have h1 := hbig y ⟨hy, hyV⟩
    have h2 := mul_le_mul_of_nonneg_right hαf hd0
    exact ⟨by linarith, fun _ ↦ by linarith⟩

/-- From every state of `𝒟_PB` an admissible input does not increase the PCBF, and decreases it
strictly outside of `𝒮_PB`. -/
lemma exists_decrease_hPB (hstrict : ∀ x, P.hf x ≤ 0 → ∀ j, P.c x j < -P.Δ (P.N - 1)) :
    ∃ α₀ > 0, ∀ αf ≥ α₀, ∀ x ∈ P.DPB αf, ∃ u ∈ P.sys.inputs,
      P.hPB αf (P.sys.nom x u) ≤ P.hPB αf x ∧
      (0 < P.hPB αf x → P.hPB αf (P.sys.nom x u) < P.hPB αf x) := by
  obtain ⟨α₀, hα₀, hterm⟩ := P.exists_terminal_decrease hstrict
  refine ⟨α₀, hα₀, fun αf hαf x hx ↦ ?_⟩
  have hαpos : 0 < αf := hα₀.trans_le hαf
  obtain ⟨us, hus, hopt, -⟩ := P.exists_optimal hαpos.le x
  have hsum : 0 ≤ ∑ i ∈ Finset.range P.N, P.penalty (P.traj x us i) (P.Δ i) :=
    Finset.sum_nonneg fun _ _ ↦ P.penalty_nonneg _ _
  have hyD : P.hf (P.traj x us P.N) ≤ P.γf := by
    have h1 : P.hPB αf x ≤ αf * P.γf := hx
    rw [hopt, cost] at h1
    have h2 : αf * max 0 (P.hf (P.traj x us P.N)) ≤ αf * P.γf := by linarith
    exact (le_max_right _ _).trans (le_of_mul_le_mul_left h2 hαpos)
  obtain ⟨uf, huf, hle, hlt⟩ := hterm αf hαf _ hyD
  obtain ⟨_, _, _, hmin⟩ := P.exists_optimal hαpos.le (P.sys.nom x (us 0))
  have hnext := hmin _ (P.shift_mem hus huf)
  have hid := P.cost_shift_add αf x us uf
  have hp0 := P.penalty_nonneg x 0
  have hterms : ∀ i ∈ Finset.range (P.N - 1), 0 ≤ P.penalty (P.traj x us (i + 1)) (P.Δ (i + 1)) -
      P.penalty (P.traj x us (i + 1)) (P.Δ i) := fun i _ ↦
    sub_nonneg.mpr (P.penalty_mono _ (P.Δ_strictMono (Nat.lt_succ_self i)).le)
  have hsum' := Finset.sum_nonneg hterms
  refine ⟨us 0, hus 0 (mem_univ 0), by rw [hopt]; linarith, fun hpos ↦ ?_⟩
  rw [hopt] at hpos ⊢
  -- at least one slack variable is positive
  by_cases h1 : 0 < P.hf (P.traj x us P.N)
  · linarith [hlt h1]
  by_cases h2 : 0 < P.penalty x 0
  · linarith
  obtain ⟨i, hi, j, hij⟩ : ∃ i < P.N, ∃ j, 0 < P.c (P.traj x us i) j + P.Δ i := by
    by_contra hcon
    push Not at hcon
    exact hpos.ne' ((P.cost_eq_zero_iff hαpos x us).mpr ⟨not_lt.mp h1, hcon⟩)
  have hpen : 0 < P.penalty (P.traj x us i) (P.Δ i) := hij.trans_le (P.le_penalty _ _ j)
  rcases i with _ | i
  · rw [P.Δ_zero] at hpen
    exact absurd hpen h2
  · have h3 : 0 < ∑ i ∈ Finset.range (P.N - 1), (P.penalty (P.traj x us (i + 1)) (P.Δ (i + 1)) -
        P.penalty (P.traj x us (i + 1)) (P.Δ i)) :=
      Finset.sum_pos' hterms ⟨i, Finset.mem_range.mpr (by lia),
        sub_pos.mpr (P.penalty_strict _ (P.Δ_strictMono (Nat.lt_succ_self i)) hpen)⟩
    linarith

/-! ### Theorem 2 and Corollary 1 -/

lemma penalty_le_hPB {αf : ℝ} (hα : 0 ≤ αf) (x : X) : P.penalty x 0 ≤ P.hPB αf x := by
  obtain ⟨us, -, h, -⟩ := P.exists_optimal hα x
  have h1 := Finset.single_le_sum (f := fun i ↦ P.penalty (P.traj x us i) (P.Δ i))
    (fun _ _ ↦ P.penalty_nonneg _ _) (Finset.mem_range.mpr P.N_pos)
  have h2 : P.penalty (P.traj x us 0) (P.Δ 0) = P.penalty x 0 := by rw [P.Δ_zero, traj]
  rw [h, cost, ← h2]
  linarith [mul_nonneg hα (le_max_left 0 (P.hf (P.traj x us P.N)))]

/-- `𝒟_PB` is compact. -/
theorem isCompact_DPB {αf : ℝ} (hα : 0 ≤ αf) : IsCompact (P.DPB αf) := by
  refine (P.isCompact_soft (fun _ ↦ αf * P.γf) fun _ ↦ mul_nonneg hα P.γf_pos.le).of_isClosed_subset
    (isClosed_le (P.continuous_hPB hα) continuous_const) fun x hx j ↦ ?_
  have h1 := P.le_penalty x 0 j
  have h2 : P.hPB αf x ≤ αf * P.γf := hx
  linarith [P.penalty_le_hPB hα x]

/-- `𝒮_PB` is the safe set of `h_PB` on `𝒟_PB`. -/
lemma safeSet_hPB {αf : ℝ} (hα : 0 ≤ αf) : safeSet (P.hPB αf) (P.DPB αf) = P.SPB αf := by
  ext x
  constructor
  · exact fun h ↦ le_antisymm h.2 (P.hPB_nonneg hα x)
  · exact fun h ↦ ⟨(show P.hPB αf x = 0 from h).le.trans (mul_nonneg hα P.γf_pos.le),
      (show P.hPB αf x = 0 from h).le⟩

/-- `𝒮_f ⊆ 𝒮_PB`. -/
theorem hf_subset_SPB {αf : ℝ} (hα : 0 < αf) {x : X} (hx : P.hf x ≤ 0) : x ∈ P.SPB αf := by
  obtain ⟨us, hus, hS⟩ := P.exists_inputSeq_terminal hx
  obtain ⟨_, _, _, hmin⟩ := P.exists_optimal hα.le x
  refine le_antisymm ((hmin us hus).trans (le_of_eq ?_)) (P.hPB_nonneg hα.le x)
  refine (P.cost_eq_zero_iff hα x us).mpr ⟨hS _, fun i hi j ↦ ?_⟩
  have h1 := P.terminal_subset _ (hS i) j
  have h2 := P.Δ_strictMono.monotone (show i ≤ P.N - 1 by lia)
  linarith

/-- The decrease function of the PCBF: the largest decrease over all admissible inputs. -/
@[expose] noncomputable def ΔhPB (αf : ℝ) (x : X) : ℝ :=
  P.hPB αf x - sInf ((fun u ↦ P.hPB αf (P.sys.nom x u)) '' P.sys.inputs)

/-- **Theorem 2** (Wabersich and Zeilinger): if the terminal safe set satisfies the tightened
constraints strictly and `α_f` is sufficiently large, then `h_PB` is a CBF according to Definition 1
with domain `𝒟_PB`, and by `safeSet_hPB` its safe set is `𝒮_PB`. -/
theorem exists_isCBF_hPB (hstrict : ∀ x, P.hf x ≤ 0 → ∀ j, P.c x j < -P.Δ (P.N - 1)) :
    ∃ α₀ > 0, ∀ αf ≥ α₀, IsCBFWith P.sys (P.hPB αf) (P.ΔhPB αf) (P.DPB αf) := by
  obtain ⟨α₀, hα₀, hdec⟩ := P.exists_decrease_hPB hstrict
  refine ⟨α₀, hα₀, fun αf hαf ↦ ?_⟩
  have hα : 0 < αf := hα₀.trans_le hαf
  have hcont := P.continuous_hPB hα.le
  have hjoint : Continuous fun p : X × U ↦ P.hPB αf (P.sys.nom p.1 p.2) :=
    hcont.comp P.sys.continuous_nom
  -- the infimum over the inputs is attained, and is attained within `𝒟_PB`
  have hinf : ∀ x ∈ P.DPB αf, ∃ u ∈ P.sys.inputs, P.sys.nom x u ∈ P.DPB αf ∧
      P.hPB αf (P.sys.nom x u) = P.hPB αf x - P.ΔhPB αf x ∧ 0 ≤ P.ΔhPB αf x ∧
      (0 < P.hPB αf x → 0 < P.ΔhPB αf x) := fun x hx ↦ by
    obtain ⟨u, hu, hmin⟩ := P.sys.isCompact_inputs.exists_isMinOn P.inputs_nonempty
      (hjoint.comp (continuous_const.prodMk continuous_id) :
        Continuous fun u ↦ P.hPB αf (P.sys.nom x u)).continuousOn
    have hs : sInf ((fun u ↦ P.hPB αf (P.sys.nom x u)) '' P.sys.inputs) =
        P.hPB αf (P.sys.nom x u) :=
      IsLeast.csInf_eq ⟨⟨u, hu, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hmin hv⟩
    obtain ⟨v, hv, hle, hlt⟩ := hdec αf hαf x hx
    have huv : P.hPB αf (P.sys.nom x u) ≤ P.hPB αf (P.sys.nom x v) := hmin hv
    refine ⟨u, hu, (huv.trans hle).trans hx, by rw [ΔhPB, hs]; ring, ?_, fun hpos ↦ ?_⟩
    · rw [ΔhPB, hs]; linarith
    · rw [ΔhPB, hs]; linarith [hlt hpos]
  have hclosed := (P.isCompact_DPB hα.le).isClosed
  refine ⟨P.isCompact_DPB hα.le, ?_, ?_, hcont.continuousOn, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · exact (P.isCompact_DPB hα.le).inter_right (isClosed_le hcont continuous_const)
  · obtain ⟨x, hx⟩ := P.exists_hf_nonpos
    rw [P.safeSet_hPB hα.le]
    exact ⟨x, P.hf_subset_SPB hα hx⟩
  · exact (hcont.sub (P.sys.isCompact_inputs.continuous_sInf
      (f := fun x u ↦ P.hPB αf (P.sys.nom x u)) hjoint)).continuousOn
  · obtain ⟨_, _, _, _, _, hpos⟩ := hinf x hx.1
    exact hpos (not_le.mp fun h ↦ hx.2 ⟨hx.1, h⟩)
  · obtain ⟨u, hu, hmem, heq, -⟩ := hinf x hx.1
    exact (nextInf_le_iff hclosed hcont.continuousOn x _).mpr ⟨u, hu, hmem, heq.le⟩
  · obtain ⟨u, hu, hmem, heq, h0, -⟩ := hinf x hx.1
    exact (nextInf_le_iff hclosed hcont.continuousOn x _).mpr
      ⟨u, hu, hmem, by linarith [hx.2]⟩

/-- **Corollary 1**: under the conditions of Theorem 2, `h_PB` is a CBF according to Definition 4.
-/
theorem exists_isClassKCBF_hPB (hstrict : ∀ x, P.hf x ≤ 0 → ∀ j, P.c x j < -P.Δ (P.N - 1)) :
    ∃ α₀ > 0, ∀ αf ≥ α₀, IsClassKCBF P.sys (P.hPB αf) (P.DPB αf) := by
  obtain ⟨α₀, hα₀, h⟩ := P.exists_isCBF_hPB hstrict
  refine ⟨α₀, hα₀, fun αf hαf ↦ ?_⟩
  have h1 := IsCBF.isClassKCBF ⟨_, h αf hαf⟩
  have h2 : (fun x ↦ max 0 (P.hPB αf x)) = P.hPB αf :=
    funext fun x ↦ max_eq_right (P.hPB_nonneg (hα₀.le.trans hαf) x)
  rwa [h2] at h1

end Cost
end PCBFProblem

end Papers.arxiv_2411_11610
