/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2411_11610.Predictive

import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# The continuous extension of the predictive control barrier function

Section IV-B of `arXiv:2411.11610v2`: the function `h_CE` which agrees with `h_PB` outside of the
safe set `𝒮_PB` and is non-positive on `𝒮_PB`, and the proof that it is a CBF (Theorem 3 and Remark
3).

The proof differs from the one in the paper.  As `h̄_PB` is continuous on the whole state space, and
`h̄_PB(x) ≤ 0` holds exactly on `𝒮_PB`, the extension equals `h_PB + c_h min {0, h̄_PB}`, which is
continuous.

## Main declarations

* `PCBFProblem.hbarPB`: the optimal value (12).
* `PCBFProblem.hCE`: the extension (11), with the scaling `c_h` of Remark 3.
* `PCBFProblem.exists_isCBF_hCE`: Theorem 3 and Remark 3.
* `PCBFProblem.hbarPB_eq_zero`: `h̄_PB = 0` on the boundary of `𝒮_PB` relative to `𝒟_PB`.
-/

public section

open Set Filter Topology Metric

namespace Papers.arxiv_2411_11610

section Transfer
variable {X U W : Type*} [MetricSpace X] [TopologicalSpace U] [TopologicalSpace W] [Zero W]
  {sys : ControlSystem X U W} {h h' Δh : X → ℝ} {D : Set X}

/-- A CBF remains a CBF with the same decrease function if it is replaced on its safe set by
non-positive values, provided that the result is continuous. -/
lemma IsCBFWith.congr_outside (H : IsCBFWith sys h Δh D) (hcont : ContinuousOn h' D)
    (hle : ∀ x ∈ D, h' x ≤ h x) (heq : ∀ x ∈ D \ safeSet h D, h' x = h x) :
    safeSet h' D = safeSet h D ∧ IsCBFWith sys h' Δh D := by
  have hS : safeSet h' D = safeSet h D := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ⟨hx.1, (hle x hx.1).trans hx.2⟩⟩
    by_contra hcon
    exact hcon ⟨hx.1, (heq x ⟨hx.1, hcon⟩) ▸ hx.2⟩
  have hinf : ∀ x, sys.nextInf h' D x ≤ sys.nextInf h D x := fun x ↦
    iInf₂_mono fun u _ ↦ iInf_mono fun hmem ↦ EReal.coe_le_coe_iff.mpr (hle _ hmem)
  refine ⟨hS, H.isCompact_domain, hS ▸ H.isCompact_safeSet, hS ▸ H.nonempty_safeSet, hcont,
    H.continuousOn_decrease, hS ▸ H.decrease_pos, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hS] at hx
    rw [heq x hx]
    exact (hinf x).trans (H.nextInf_le x hx)
  · rw [hS] at hx
    exact (hinf x).trans (H.nextInf_le_zero x hx)

end Transfer

namespace PCBFProblem
variable {X U W ι : Type*} [MetricSpace X] [TopologicalSpace U] [TopologicalSpace W] [Zero W]

section Definitions
variable (P : PCBFProblem X U W ι)

/-- The constraints of the problem (12): as in (7), but the slack variables may be negative. -/
@[expose] def IsFeasibleSigned (x : X) (xs : ℕ → X) (us : ℕ → U) (ξ : ℕ → ι → ℝ) (ξN : ℝ) : Prop :=
  xs 0 = x ∧ (∀ i < P.N, xs (i + 1) = P.sys.nom (xs i) (us i)) ∧ (∀ i < P.N, us i ∈ P.sys.inputs) ∧
    (∀ i < P.N, ∀ j, P.c (xs i) j ≤ -P.Δ i + ξ i j) ∧ P.hf (xs P.N) ≤ ξN

/-- The maximum `max_{i,j} {[ξ_i]_j, ξ_N}` over `i < N` and all components `j`.  The index `none`
stands for the terminal slack variable. -/
@[expose] noncomputable def maxSlack (ξ : ℕ → ι → ℝ) (ξN : ℝ) : ℝ :=
  ⨆ o : Option (Fin P.N × ι), o.elim ξN fun p ↦ ξ p.1 p.2

/-- The objective values of the problem (12). -/
@[expose] def signedValues (x : X) : Set ℝ :=
  {v | ∃ xs us ξ ξN, P.IsFeasibleSigned x xs us ξ ξN ∧ v = P.maxSlack ξ ξN}

/-- The optimal value `h̄_PB` of the problem (12).  The minimum exists, see `isLeast_hbarPB`. -/
@[expose] noncomputable def hbarPB (x : X) : ℝ := sInf (P.signedValues x)

open Classical in
/-- **The continuous extension** `h_CE` of the PCBF: `h_PB` outside of `𝒮_PB` and `c_h h̄_PB` on
`𝒮_PB`.  Eq. (11) is the case `c_h = 1`, and Remark 3 allows for `c_h ≥ 0`. -/
@[expose] noncomputable def hCE [Fintype ι] (αf ch : ℝ) (x : X) : ℝ :=
  if x ∈ P.SPB αf then ch * P.hbarPB x else P.hPB αf x

/-- The objective of (12) with the smallest slack variables. -/
@[expose] noncomputable def signedCost (x : X) (us : ℕ → U) : ℝ :=
  P.maxSlack (fun i j ↦ P.c (P.traj x us i) j + P.Δ i) (P.hf (P.traj x us P.N))

end Definitions

section Finite
variable [Finite ι] (P : PCBFProblem X U W ι)

lemma maxSlack_le_iff {ξ : ℕ → ι → ℝ} {ξN a : ℝ} :
    P.maxSlack ξ ξN ≤ a ↔ ξN ≤ a ∧ ∀ i < P.N, ∀ j, ξ i j ≤ a := by
  rw [maxSlack, ciSup_le_iff (Set.finite_range _).bddAbove, Option.forall]
  exact and_congr Iff.rfl ⟨fun h i hi j ↦ h (⟨i, hi⟩, j), fun h p ↦ h p.1 p.1.2 p.2⟩

lemma continuous_signedCost : Continuous fun p : X × (ℕ → U) ↦ P.signedCost p.1 p.2 := by
  cases nonempty_fintype ι
  have h : (fun p : X × (ℕ → U) ↦ P.signedCost p.1 p.2) = fun p ↦
      Finset.univ.sup' Finset.univ_nonempty fun o : Option (Fin P.N × ι) ↦
        o.elim (P.hf (P.traj p.1 p.2 P.N)) fun q ↦ P.c (P.traj p.1 p.2 q.1) q.2 + P.Δ q.1 :=
    funext fun p ↦ (Finset.sup'_univ_eq_ciSup _).symm
  rw [h]
  refine Continuous.finset_sup'_apply _ fun o _ ↦ ?_
  rcases o with _ | q
  · exact P.continuous_hf.comp (P.continuous_traj _)
  · exact ((continuous_apply q.2).comp (P.continuous_c.comp (P.continuous_traj _))).add
      continuous_const

/-- An optimal input sequence of the problem (12) exists. -/
lemma exists_optimal_signed (x : X) : ∃ us ∈ P.inputSeqs,
    IsLeast (P.signedValues x) (P.signedCost x us) ∧
      ∀ vs ∈ P.inputSeqs, P.signedCost x us ≤ P.signedCost x vs := by
  obtain ⟨us, hus, hmin⟩ := P.isCompact_inputSeqs.exists_isMinOn P.inputSeqs_nonempty
    (P.continuous_signedCost.comp (continuous_const.prodMk continuous_id) :
      Continuous fun us ↦ P.signedCost x us).continuousOn
  refine ⟨us, hus, ⟨?_, ?_⟩, fun vs hvs ↦ hmin hvs⟩
  · exact ⟨P.traj x us, us, fun i j ↦ P.c (P.traj x us i) j + P.Δ i, P.hf (P.traj x us P.N),
      ⟨rfl, fun _ _ ↦ rfl, fun i _ ↦ hus i (mem_univ i), fun i _ j ↦ by linarith, le_rfl⟩, rfl⟩
  · rintro _ ⟨xs, vs, ξ, ξN, ⟨h0, hdyn, hvs, hξ, hN⟩, rfl⟩
    obtain ⟨vs', hvs', heq⟩ := P.exists_mem_inputSeqs hvs
    have hxs := P.eq_traj h0 hdyn
    have hcongr := P.traj_congr x heq
    obtain ⟨h1, h2⟩ := P.maxSlack_le_iff.mp (le_refl (P.maxSlack ξ ξN))
    have hle : P.signedCost x us ≤ P.signedCost x vs' := hmin hvs'
    refine hle.trans (P.maxSlack_le_iff.mpr ⟨?_, fun i hi j ↦ ?_⟩)
    · rw [← hcongr _ le_rfl, ← hxs _ le_rfl]
      exact hN.trans h1
    · rw [← hcongr _ hi.le, ← hxs _ hi.le]
      linarith [hξ i hi j, h2 i hi j]

/-- The minimum (12) exists for every state. -/
theorem isLeast_hbarPB (x : X) : IsLeast (P.signedValues x) (P.hbarPB x) := by
  obtain ⟨us, -, h, -⟩ := P.exists_optimal_signed x
  rw [hbarPB, h.csInf_eq]
  exact h

/-- `h̄_PB` is continuous, on the whole state space. -/
theorem continuous_hbarPB : Continuous P.hbarPB := by
  refine (P.isCompact_inputSeqs.continuous_sInf (f := fun x us ↦ P.signedCost x us)
    P.continuous_signedCost).congr fun x ↦ ?_
  obtain ⟨us, hus, h, hmin⟩ := P.exists_optimal_signed x
  rw [hbarPB, h.csInf_eq]
  refine IsLeast.csInf_eq ⟨⟨us, hus, rfl⟩, ?_⟩
  rintro _ ⟨vs, hvs, rfl⟩
  exact hmin vs hvs

end Finite

section Extension
variable [Fintype ι] (P : PCBFProblem X U W ι)

/-- `h̄_PB` is non-positive exactly on the safe set `𝒮_PB`. -/
theorem hbarPB_nonpos_iff {αf : ℝ} (hα : 0 < αf) (x : X) : P.hbarPB x ≤ 0 ↔ x ∈ P.SPB αf := by
  constructor
  · intro h
    obtain ⟨us, hus, hleast, -⟩ := P.exists_optimal_signed x
    rw [hbarPB, hleast.csInf_eq, signedCost, maxSlack_le_iff] at h
    obtain ⟨_, _, _, hmin⟩ := P.exists_optimal hα.le x
    exact le_antisymm ((hmin us hus).trans ((P.cost_eq_zero_iff hα x us).mpr h).le)
      (P.hPB_nonneg hα.le x)
  · intro h
    obtain ⟨us, hus, hopt, -⟩ := P.exists_optimal hα.le x
    obtain ⟨vs, -, hleast, hmin⟩ := P.exists_optimal_signed x
    rw [hbarPB, hleast.csInf_eq]
    refine (hmin us hus).trans (P.maxSlack_le_iff.mpr ((P.cost_eq_zero_iff hα x us).mp ?_))
    rw [← hopt]
    exact h

lemma hCE_eq {αf : ℝ} (hα : 0 < αf) (ch : ℝ) (x : X) :
    P.hCE αf ch x = P.hPB αf x + ch * min 0 (P.hbarPB x) := by
  rw [hCE]
  split_ifs with h
  · rw [min_eq_right ((P.hbarPB_nonpos_iff hα x).mpr h), show P.hPB αf x = 0 from h, zero_add]
  · rw [min_eq_left (not_le.mp fun h' ↦ h ((P.hbarPB_nonpos_iff hα x).mp h')).le, mul_zero,
      add_zero]

/-- The extension is continuous. -/
theorem continuous_hCE {αf : ℝ} (hα : 0 < αf) (ch : ℝ) : Continuous (P.hCE αf ch) :=
  ((P.continuous_hPB hα.le).add (continuous_const.mul
    (continuous_const.min P.continuous_hbarPB))).congr fun x ↦ (P.hCE_eq hα ch x).symm

/-- `h̄_PB = 0` on the boundary of `𝒮_PB` relative to `𝒟_PB`. -/
theorem hbarPB_eq_zero {αf : ℝ} (hα : 0 < αf) {x : X} (hx : x ∈ P.SPB αf)
    (hx' : x ∈ closure (P.DPB αf \ P.SPB αf)) : P.hbarPB x = 0 := by
  refine le_antisymm ((P.hbarPB_nonpos_iff hα x).mpr hx) ?_
  refine closure_minimal (s := P.DPB αf \ P.SPB αf) (t := {y | 0 ≤ P.hbarPB y}) (fun y hy ↦ ?_)
    (isClosed_le continuous_const P.continuous_hbarPB) hx'
  exact (not_le.mp fun h ↦ hy.2 ((P.hbarPB_nonpos_iff hα y).mp h)).le

/-- **Theorem 3 and Remark 3**: under the conditions of Theorem 2, the extension `h_CE` is a CBF
according to Definition 1 for every `c_h ≥ 0`, with the same safe set `𝒮_PB` and the same decrease
function as `h_PB`.  Theorem 3 is the case `c_h = 1`. -/
theorem exists_isCBF_hCE (hstrict : ∀ x, P.hf x ≤ 0 → ∀ j, P.c x j < -P.Δ (P.N - 1)) :
    ∃ α₀ > 0, ∀ αf ≥ α₀, ∀ ch ≥ 0, safeSet (P.hCE αf ch) (P.DPB αf) = P.SPB αf ∧
      IsCBFWith P.sys (P.hCE αf ch) (P.ΔhPB αf) (P.DPB αf) := by
  obtain ⟨α₀, hα₀, h⟩ := P.exists_isCBF_hPB hstrict
  refine ⟨α₀, hα₀, fun αf hαf ch hch ↦ ?_⟩
  have hα : 0 < αf := hα₀.trans_le hαf
  rw [← P.safeSet_hPB hα.le]
  refine (h αf hαf).congr_outside (P.continuous_hCE hα ch).continuousOn (fun x _ ↦ ?_)
    fun x hx ↦ ?_
  · rw [P.hCE_eq hα]
    linarith [mul_nonpos_of_nonneg_of_nonpos hch (min_le_left 0 (P.hbarPB x))]
  · rw [P.safeSet_hPB hα.le] at hx
    exact ite_eq_right hx.2

end Extension
end PCBFProblem

end Papers.arxiv_2411_11610
