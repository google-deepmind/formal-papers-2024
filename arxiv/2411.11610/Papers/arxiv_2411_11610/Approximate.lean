/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2411_11610.Predictive
public import Papers.arxiv_2411_11610.Stability

import Mathlib.Tactic
import Mathlib.Topology.Order.Compact

/-!
# The safety filter with an approximate control barrier function

Sections IV-A and V-B of `arXiv:2411.11610v2`: the safety filter (9) with the maximal decrease
(10), Algorithm 1, its recursive feasibility (Proposition 1), and the stability of the closed loop
with respect to approximation errors and disturbances (Theorem 5).

As remarked in the paper, the analysis applies to continuous approximations of any CBF in the sense
of Definition 4.  It is carried out in this generality, and then specialised to the PCBF.

## Main declarations

* `approxDecrease`: the maximal decrease (10).
* `filterInputs`: the feasible set of the safety filter (9).
* `algInputs`: the inputs which Algorithm 1 may apply.
* `exists_mem_filterInputs`, `algInputs_nonempty`: Proposition 1.
* `le_of_mem_algInputs`: the decrease estimate in the proof of Theorem 5, see also Remark 5.
* `IsClassKCBF.exists_closedLoop_bound`, `PCBFProblem.exists_closedLoop_bound`: Theorem 5.
* `IsClassKCBF.isISSCBF_closedLoop`, `PCBFProblem.exists_isISS_closedLoop`: the case `ε_h = 0`.
* `isCBFWith_approx`: when an approximation is itself a CBF.
-/

public section

open Set Filter Topology Metric

namespace Papers.arxiv_2411_11610

section Definitions
variable {X U W : Type*} [MetricSpace X] [MetricSpace U] [TopologicalSpace W] [Zero W]
  (sys : ControlSystem X U W) (hhat : X → ℝ)

/-- The maximal decrease `Δĥ(x) = max_{u ∈ 𝒰} (ĥ(x) - ĥ(f(x, u, 0)))` of eq. (10). -/
@[expose] noncomputable def approxDecrease (x : X) : ℝ :=
  sSup ((fun u ↦ hhat x - hhat (sys.nom x u)) '' sys.inputs)

open Classical in
/-- The factor `c_Δ` in eq. (9): it is `1` if `Δĥ(x) < 0`, and the chosen `c ∈ (0, 1]` otherwise.
-/
@[expose] noncomputable def decreaseGain (c : ℝ) (x : X) : ℝ :=
  if approxDecrease sys hhat x < 0 then 1 else c

/-- The feasible set `𝒰_ĥ(x)` of the safety filter (9). -/
@[expose] def filterInputs (c : ℝ) (x : X) : Set U :=
  {u ∈ sys.inputs |
    hhat (sys.nom x u) - hhat x ≤ -(decreaseGain sys hhat c x * approxDecrease sys hhat x)}

/-- Line 4 of Algorithm 1: the proposed input is deemed to be safe. -/
@[expose] def IsCertified (x : X) (up : U) : Prop := up ∈ sys.inputs ∧ hhat (sys.nom x up) ≤ 0

/-- The inputs which **Algorithm 1** may apply in the state `x` if `u_p` is proposed: `u_p` itself
if it is certified, and otherwise the solutions of the safety filter (9). -/
@[expose] def algInputs (c : ℝ) (up : U) (x : X) : Set U :=
  {u | (IsCertified sys hhat x up ∧ u = up) ∨ (¬ IsCertified sys hhat x up ∧
    u ∈ filterInputs sys hhat c x ∧ ∀ v ∈ filterInputs sys hhat c x, dist u up ≤ dist v up)}

/-- The closed loop `x(k+1) ∈ F̂(x(k), w(k))` under Algorithm 1, where the proposed inputs in the
state `x` are arbitrary elements of `Up x`. -/
@[expose] def closedLoop (c : ℝ) (Up : X → Set U) (x : X) (w : W) : Set X :=
  {y | ∃ up ∈ Up x, ∃ u ∈ algInputs sys hhat c up x, y = sys.f x u w}

end Definitions

/-! ### Proposition 1 -/

section Feasibility
variable {X U W : Type*} [MetricSpace X] [MetricSpace U] [TopologicalSpace W] [Zero W]
  {sys : ControlSystem X U W} {hhat : X → ℝ} {c : ℝ}

lemma continuous_decrease_pair (sys : ControlSystem X U W) (hc : Continuous hhat) :
    Continuous fun p : X × U ↦ hhat p.1 - hhat (sys.nom p.1 p.2) :=
  (hc.comp continuous_fst).sub (hc.comp sys.continuous_nom)

/-- The maximum (10) is attained. -/
lemma exists_approxDecrease_eq (hc : Continuous hhat) (hU : sys.inputs.Nonempty) (x : X) :
    ∃ u ∈ sys.inputs, hhat x - hhat (sys.nom x u) = approxDecrease sys hhat x := by
  obtain ⟨u, hu, hmax⟩ := sys.isCompact_inputs.exists_isMaxOn hU
    ((continuous_decrease_pair sys hc).comp (continuous_const.prodMk continuous_id) :
      Continuous fun u ↦ hhat x - hhat (sys.nom x u)).continuousOn
  have h : IsGreatest ((fun u ↦ hhat x - hhat (sys.nom x u)) '' sys.inputs)
      (hhat x - hhat (sys.nom x u)) :=
    ⟨⟨u, hu, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hmax hv⟩
  exact ⟨u, hu, h.csSup_eq.symm⟩

lemma le_approxDecrease (hc : Continuous hhat) {x : X} {u : U} (hu : u ∈ sys.inputs) :
    hhat x - hhat (sys.nom x u) ≤ approxDecrease sys hhat x :=
  le_csSup (sys.isCompact_inputs.bddAbove_image
    ((continuous_decrease_pair sys hc).comp (continuous_const.prodMk continuous_id) :
      Continuous fun u ↦ hhat x - hhat (sys.nom x u)).continuousOn) ⟨u, hu, rfl⟩

lemma decreaseGain_mul_le (hc1 : c ≤ 1) (x : X) :
    decreaseGain sys hhat c x * approxDecrease sys hhat x ≤ approxDecrease sys hhat x := by
  rw [decreaseGain]
  split_ifs with h
  · rw [one_mul]
  · exact mul_le_of_le_one_left (not_lt.mp h) hc1

/-- **Proposition 1**: the safety filter (9) with the maximal decrease (10) is feasible in every
state, inside or outside of the domain of the CBF. -/
theorem exists_mem_filterInputs (hc : Continuous hhat) (hU : sys.inputs.Nonempty) (hc1 : c ≤ 1)
    (x : X) : (filterInputs sys hhat c x).Nonempty := by
  obtain ⟨u, hu, heq⟩ := exists_approxDecrease_eq hc hU x
  have := decreaseGain_mul_le (sys := sys) (hhat := hhat) hc1 x
  exact ⟨u, hu, by linarith⟩

/-- Consequently, Algorithm 1 can always compute an input: the minimum in (9) is attained. -/
theorem algInputs_nonempty (hc : Continuous hhat) (hU : sys.inputs.Nonempty) (hc1 : c ≤ 1)
    (up : U) (x : X) : (algInputs sys hhat c up x).Nonempty := by
  by_cases hcert : IsCertified sys hhat x up
  · exact ⟨up, Or.inl ⟨hcert, rfl⟩⟩
  · have hcomp : IsCompact (filterInputs sys hhat c x) :=
      sys.isCompact_inputs.inter_right (isClosed_le ((hc.comp
        (sys.continuous_nom.comp (continuous_const.prodMk continuous_id))).sub continuous_const)
          continuous_const)
    obtain ⟨u, hu, hmin⟩ := hcomp.exists_isMinOn (exists_mem_filterInputs hc hU hc1 x)
      (continuous_id.dist continuous_const : Continuous fun u ↦ dist u up).continuousOn
    exact ⟨u, Or.inr ⟨hcert, hu, fun v hv ↦ hmin hv⟩⟩

lemma mem_inputs_of_mem_algInputs {up u : U} {x : X} (hu : u ∈ algInputs sys hhat c up x) :
    u ∈ sys.inputs := by
  rcases hu with ⟨h, rfl⟩ | ⟨-, h, -⟩
  · exact h.1
  · exact h.1

/-! ### Theorem 5 -/

/-- **The decrease estimate in the proof of Theorem 5.**  Suppose that some admissible input
decreases `h ≥ 0` by `a ≥ 0` within `𝒟`.  Then every input which Algorithm 1 applies decreases `h`
by `c a`, up to the error of `ĥ` in the current state and twice the uniform error bound `ε`.

With `|e_h(x)| ≤ ε` this is the estimate of the paper, and the separate contribution of the error in
the current state is used in Remark 5.  Both branches of Algorithm 1 are covered. -/
theorem le_of_mem_algInputs {h : X → ℝ} {D : Set X} {ε a : ℝ} (hc : Continuous hhat) (hc0 : 0 < c)
    (hc1 : c ≤ 1) (hnn : ∀ x ∈ D, 0 ≤ h x) (herr : ∀ x ∈ D, |h x - hhat x| ≤ ε) {x : X}
    (ha : 0 ≤ a) {v : U} (hv : v ∈ sys.inputs) (hvD : sys.nom x v ∈ D)
    (hdec : h (sys.nom x v) ≤ h x - a) {up u : U} (hu : u ∈ algInputs sys hhat c up x)
    (huD : sys.nom x u ∈ D) :
    h (sys.nom x u) ≤ h x - c * a + |h x - hhat x| + 2 * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (herr _ hvD)
  have hca : c * a ≤ a := mul_le_of_le_one_left ha hc1
  have h1 := abs_le.mp (herr _ huD)
  have h2 := abs_le.mp (herr _ hvD)
  have h3 := hnn _ hvD
  have h4 := abs_nonneg (h x - hhat x)
  rcases hu with ⟨hcert, rfl⟩ | ⟨-, hmem, -⟩
  · linarith [hcert.2]
  · obtain ⟨-, hle⟩ := hmem
    set g := decreaseGain sys hhat c x with hg
    have hgc : c ≤ g ∧ g ≤ 1 := by
      rw [hg, decreaseGain]
      split_ifs
      · exact ⟨hc1, le_rfl⟩
      · exact ⟨le_rfl, hc1⟩
    have h5 : hhat x - h x + a - ε ≤ approxDecrease sys hhat x := by
      linarith [le_approxDecrease (sys := sys) hc hv (x := x)]
    have h6 := mul_le_mul_of_nonneg_left h5 (hc0.le.trans hgc.1)
    have h7 := mul_le_mul_of_nonneg_right hgc.1 ha
    have h8 := mul_le_mul_of_nonneg_right hgc.2 hε
    have h9 : (1 - g) * (hhat x - h x) ≤ |h x - hhat x| := by
      rw [abs_sub_comm]
      calc (1 - g) * (hhat x - h x) ≤ (1 - g) * |hhat x - h x| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
        _ ≤ |hhat x - h x| := mul_le_of_le_one_left (abs_nonneg _) (by linarith [hc0])
    have h10 : g * (hhat x - h x + a - ε) =
        (hhat x - h x) - (1 - g) * (hhat x - h x) + g * a - g * ε := by ring
    linarith

/-- **Remark 5**: if the error in the current state is bounded by `γ + ε̃` with `2 γ < c a`, where
`a` is the decrease of `h`, then only `ε̃` and the uniform bound `ε` count, and there remains a
decrease of more than `c a / 2`. -/
theorem le_of_mem_algInputs_of_error_le {h : X → ℝ} {D : Set X} {ε ε' γ a : ℝ}
    (hc : Continuous hhat) (hc0 : 0 < c) (hc1 : c ≤ 1) (hnn : ∀ x ∈ D, 0 ≤ h x)
    (herr : ∀ x ∈ D, |h x - hhat x| ≤ ε) {x : X} (herr' : |h x - hhat x| ≤ γ + ε') (ha : 0 ≤ a)
    (hγ : 2 * γ < c * a) {v : U} (hv : v ∈ sys.inputs) (hvD : sys.nom x v ∈ D)
    (hdec : h (sys.nom x v) ≤ h x - a) {up u : U} (hu : u ∈ algInputs sys hhat c up x)
    (huD : sys.nom x u ∈ D) : h (sys.nom x u) < h x - c * a / 2 + ε' + 2 * ε := by
  linarith [le_of_mem_algInputs hc hc0 hc1 hnn herr ha hv hvD hdec hu huD]

end Feasibility

section Closed
variable {X U W : Type*} [MetricSpace X] [MetricSpace U] [NormedAddCommGroup W]
  {sys : ControlSystem X U W} {h : X → ℝ} {D : Set X} {c : ℝ}

/-- A class `𝒦` modulus of continuity on a compact space. -/
lemma exists_le_isClassK_of_compactSpace {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {a b : Y → ℝ} (ha : Continuous a) (hb : Continuous b) (ha0 : ∀ y, 0 ≤ a y)
    (hab : ∀ y, a y = 0 → b y ≤ 0) : ∃ σ, IsClassK σ ∧ ∀ y, b y ≤ σ (a y) := by
  obtain ⟨M, hM⟩ := (isCompact_range hb).bddAbove
  refine exists_le_isClassK a b ha0 (M := M) (fun y ↦ hM ⟨y, rfl⟩) fun ε hε ↦ ?_
  have hK : IsCompact {y | ε ≤ b y} := (isClosed_le continuous_const hb).isCompact
  rcases {y | ε ≤ b y}.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun y _ ↦ not_lt.mp fun hlt ↦ ?_⟩
    have h1 : y ∈ {y | ε ≤ b y} := hlt.le
    rw [he] at h1
    exact h1.elim
  · obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne ha.continuousOn
    have hy' : ε ≤ b y := hy
    have hpos : 0 < a y := lt_of_le_of_ne (ha0 y) fun h0 ↦ by linarith [hab y h0.symm]
    refine ⟨a y / 2, half_pos hpos, fun z hz ↦ not_lt.mp fun hlt ↦ ?_⟩
    have : a y ≤ a z := hmin hlt.le
    linarith

/-- The effect of the disturbance on `h` is bounded by a class `𝒦` function, which does not depend
on the approximation of `h`. -/
lemma exists_disturbance_bound (hD : IsCompact D) (hh : ContinuousOn h D) {Ws : Set W}
    (hW : IsCompact Ws) : ∃ σ, IsClassK σ ∧ ∀ x ∈ D, ∀ u ∈ sys.inputs, ∀ w ∈ Ws,
      sys.nom x u ∈ D → sys.f x u w ∈ D → h (sys.f x u w) ≤ h (sys.nom x u) + σ ‖w‖ := by
  have hnom : Continuous fun p : X × U × W ↦ sys.nom p.1 p.2.1 :=
    sys.continuous_nom.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  let K : Set (X × U × W) := (D ×ˢ sys.inputs ×ˢ Ws) ∩
    ((fun p ↦ sys.nom p.1 p.2.1) ⁻¹' D ∩ (fun p ↦ sys.f p.1 p.2.1 p.2.2) ⁻¹' D)
  have hK : IsCompact K := (hD.prod (sys.isCompact_inputs.prod hW)).inter_right
    ((hD.isClosed.preimage hnom).inter (hD.isClosed.preimage sys.continuous_f))
  have := isCompact_iff_compactSpace.mp hK
  obtain ⟨σ, hσ, hle⟩ := exists_le_isClassK_of_compactSpace (Y := K) (a := fun p ↦ ‖p.1.2.2‖)
    (b := fun p ↦ h (sys.f p.1.1 p.1.2.1 p.1.2.2) - h (sys.nom p.1.1 p.1.2.1))
    (continuous_norm.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
    ((hh.comp_continuous (sys.continuous_f.comp continuous_subtype_val) fun p ↦ p.2.2.2).sub
      (hh.comp_continuous (hnom.comp continuous_subtype_val) fun p ↦ p.2.2.1))
    (fun _ ↦ norm_nonneg _) fun p hp ↦ by
      rw [norm_eq_zero.mp hp]
      exact (sub_self _).le
  refine ⟨σ, hσ, fun x hx u hu w hw h1 h2 ↦ ?_⟩
  have := hle ⟨(x, u, w), ⟨hx, hu, hw⟩, h1, h2⟩
  linarith

lemma IsClassKCBF.nonneg (H : IsClassKCBF sys h D) {x : X} (hx : x ∈ D) : 0 ≤ h x := by
  obtain ⟨α₁, _, h₁, _, hb⟩ := H.exists_bounds
  exact (h₁.nonneg infDist_nonneg).trans (hb x hx).1

/-- The one-step estimate for the closed loop under Algorithm 1 (the proof of Theorem 5).  The
comparison functions do not depend on the approximation `ĥ` nor on the error bound `ε`. -/
theorem IsClassKCBF.exists_step_bound (H : IsClassKCBF sys h D) (hh : ContinuousOn h D)
    (hc0 : 0 < c) (hc1 : c ≤ 1) {Ws : Set W} (hW : IsCompact Ws) (h0 : 0 ∈ Ws) :
    ∃ α₃ σ, IsClassK α₃ ∧ IsClassK σ ∧ ∀ hhat : X → ℝ, Continuous hhat → ∀ ε,
      (∀ x ∈ D, |h x - hhat x| ≤ ε) → ∀ Up, IsRobustlyInvariant (closedLoop sys hhat c Up) Ws D →
      ∀ x ∈ D, ∀ w ∈ Ws, ∀ y ∈ closedLoop sys hhat c Up x w,
        h y ≤ h x - α₃ (infDist x (safeSet h D)) + (4 * ε + σ ‖w‖) := by
  obtain ⟨α₃, h₃, hdec⟩ := H.exists_decrease
  obtain ⟨σ, hσ, hdist⟩ := exists_disturbance_bound (sys := sys) H.isCompact_domain hh hW
  refine ⟨_, σ, h₃.const_mul hc0, hσ, fun hhat hcont ε herr Up hinv x hx w hw y hy ↦ ?_⟩
  obtain ⟨v, hv, hvD, hvle⟩ := (nextInf_le_iff H.isCompact_domain.isClosed hh x _).mp (hdec x hx)
  have hyD := hinv x hx w hw hy
  obtain ⟨up, hup, u, hu, rfl⟩ := hy
  have hnomD : sys.nom x u ∈ D := hinv x hx 0 h0 ⟨up, hup, u, hu, rfl⟩
  have h1 := le_of_mem_algInputs hcont hc0 hc1 (fun z hz ↦ H.nonneg hz) herr
    (h₃.nonneg infDist_nonneg) hv hvD hvle hu hnomD
  have h2 := hdist x hx u (mem_inputs_of_mem_algInputs hu) w hw hnomD hyD
  linarith [herr x hx, (abs_nonneg _).trans (herr x hx)]

/-- **Theorem 5 for a general CBF.**  Let `h` be a continuous CBF according to Definition 4, and let
`𝒲` be a compact set of disturbances with `0 ∈ 𝒲`.  There are `β ∈ 𝒦ℒ` and `σ_w, σ_e ∈ 𝒦` such that
for every continuous approximation `ĥ` with error at most `ε` on `𝒟`, and arbitrary proposed inputs,
if `𝒟` is robustly positively invariant for the closed loop under Algorithm 1, then
`‖x(i)‖_𝒮 ≤ β(‖x(0)‖_𝒮, i) + σ_w(‖𝐰_i‖) + σ_e(ε)`. -/
theorem IsClassKCBF.exists_closedLoop_bound (H : IsClassKCBF sys h D) (hh : ContinuousOn h D)
    (hc0 : 0 < c) (hc1 : c ≤ 1) {Ws : Set W} (hW : IsCompact Ws) (h0 : 0 ∈ Ws) :
    ∃ β σw σe, IsClassKL β ∧ IsClassK σw ∧ IsClassK σe ∧ ∀ hhat : X → ℝ, Continuous hhat → ∀ ε,
      (∀ x ∈ D, |h x - hhat x| ≤ ε) → ∀ Up, IsRobustlyInvariant (closedLoop sys hhat c Up) Ws D →
      ∀ (x : ℕ → X) (w : ℕ → W) (i : ℕ), x 0 ∈ D →
        (∀ k < i, w k ∈ Ws ∧ x (k + 1) ∈ closedLoop sys hhat c Up (x k) (w k)) →
          infDist (x i) (safeSet h D) ≤
            β (infDist (x 0) (safeSet h D)) i + σw (⨆ k : Fin i, ‖w k‖) + σe ε := by
  obtain ⟨α₁, α₂, h₁, h₂, hb⟩ := H.exists_bounds
  obtain ⟨α₃, σ, h₃, hσ, hstep⟩ := H.exists_step_bound hh hc0 hc1 hW h0
  obtain ⟨R, hR⟩ := exists_infDist_le (safeSet h D) H.isCompact_domain
  obtain ⟨β, γ, hβ, hγ, hiss⟩ := exists_iss_bound h₁ h₂ h₃ R
  refine ⟨β, fun s ↦ γ (2 * σ s), fun s ↦ γ (8 * s), hβ, hγ.comp (hσ.const_mul two_pos),
    hγ.comp (IsClassK.id.const_mul (by norm_num)), fun hhat hcont ε herr Up hinv x w i hx0 hx ↦ ?_⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans (herr _ hx0)
  have hmem := hinv.mem hx0 hx
  have hs := hσ.nonneg (iSup_fin_norm_nonneg w i)
  have h1 := hiss (fun k ↦ infDist (x k) (safeSet h D)) (fun k ↦ h (x k))
    (4 * ε + σ (⨆ k : Fin i, ‖w k‖)) i (by positivity)
    (fun k hk ↦ ⟨infDist_nonneg, hR _ (hmem k hk), hb _ (hmem k hk)⟩) fun k hk ↦ by
      have h2 := hstep hhat hcont ε herr Up hinv _ (hmem k hk.le) _ (hx k hk).1 _ (hx k hk).2
      have h3 := hσ.mono (norm_nonneg _) (norm_le_iSup_fin w hk)
      linarith
  have h4 := hγ.add_le (a := 4 * ε) (by positivity) hs
  rw [← mul_assoc, show (2 : ℝ) * 4 = 8 by norm_num] at h4
  linarith

/-- **Theorem 5 without approximation error**: then `h` is an ISS-CBF according to Definition 7 for
the closed loop under Algorithm 1. -/
theorem IsClassKCBF.isISSCBF_closedLoop (H : IsClassKCBF sys h D) (hh : ContinuousOn h D)
    (hc0 : 0 < c) (hc1 : c ≤ 1) {Ws : Set W} (hW : IsCompact Ws) (h0 : 0 ∈ Ws) {hhat : X → ℝ}
    (hcont : Continuous hhat) (heq : EqOn h hhat D) {Up : X → Set U}
    (hinv : IsRobustlyInvariant (closedLoop sys hhat c Up) Ws D) :
    IsISSCBF (closedLoop sys hhat c Up) Ws h (safeSet h D) D := by
  obtain ⟨α₁, α₂, h₁, h₂, hb⟩ := H.exists_bounds
  obtain ⟨α₃, σ, h₃, hσ, hstep⟩ := H.exists_step_bound hh hc0 hc1 hW h0
  have hstep' := hstep hhat hcont 0 (fun x hx ↦ by rw [heq hx, sub_self, abs_zero]) Up hinv
  refine ⟨H.isCompact_safeSet, H.isCompact_domain, H.nonempty_safeSet, fun x hx ↦ hx.1, ?_, hinv,
    α₁, α₂, α₃, σ, h₁, h₂, h₃, hσ, fun x hx ↦ ⟨(hb x hx).1, (hb x hx).2, fun w hw y hy ↦ ?_⟩⟩
  · intro x hx w hw y hy
    have hw0 : w = 0 := hw
    subst hw0
    have h4 := hstep' x hx.1 0 h0 y hy
    rw [norm_zero, hσ.map_zero, infDist_zero_of_mem hx, h₃.map_zero] at h4
    exact ⟨hinv x hx.1 0 h0 hy, by linarith [hx.2]⟩
  · linarith [hstep' x hx w hw y hy]

end Closed

/-! ### The predictive control barrier function -/

namespace PCBFProblem
variable {X U W ι : Type*} [MetricSpace X] [MetricSpace U] [NormedAddCommGroup W] [Fintype ι]
  (P : PCBFProblem X U W ι)

/-- **Theorem 5**: the stability of the closed loop under Algorithm 1 with respect to the
disturbances and to the approximation error of the PCBF.  The assumptions are those of Theorem 2,
Assumption 3 (the error of `ĥ_PB` is at most `ε_h` on `𝒟_PB`), and robust positive invariance of
`𝒟_PB`. -/
theorem exists_closedLoop_bound (hstrict : ∀ x, P.hf x ≤ 0 → ∀ j, P.c x j < -P.Δ (P.N - 1))
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {Ws : Set W} (hW : IsCompact Ws) (h0 : 0 ∈ Ws) :
    ∃ α₀ > 0, ∀ αf ≥ α₀, ∃ β σw σe, IsClassKL β ∧ IsClassK σw ∧ IsClassK σe ∧
      ∀ hhat : X → ℝ, Continuous hhat → ∀ εh, (∀ x ∈ P.DPB αf, |P.hPB αf x - hhat x| ≤ εh) →
      ∀ Up, IsRobustlyInvariant (closedLoop P.sys hhat c Up) Ws (P.DPB αf) →
      ∀ (x : ℕ → X) (w : ℕ → W) (i : ℕ), x 0 ∈ P.DPB αf →
        (∀ k < i, w k ∈ Ws ∧ x (k + 1) ∈ closedLoop P.sys hhat c Up (x k) (w k)) →
          infDist (x i) (P.SPB αf) ≤
            β (infDist (x 0) (P.SPB αf)) i + σw (⨆ k : Fin i, ‖w k‖) + σe εh := by
  obtain ⟨α₀, hα₀, h⟩ := P.exists_isClassKCBF_hPB hstrict
  refine ⟨α₀, hα₀, fun αf hαf ↦ ?_⟩
  have hα : 0 ≤ αf := hα₀.le.trans hαf
  have := (h αf hαf).exists_closedLoop_bound (P.continuous_hPB hα).continuousOn hc0 hc1 hW h0
  rwa [P.safeSet_hPB hα] at this

/-- **Theorem 5 for `ε_h = 0`**: the PCBF is an ISS-CBF according to Definition 7, and the closed
loop under Algorithm 1 is input-to-state stable according to Definition 6. -/
theorem exists_isISS_closedLoop (hstrict : ∀ x, P.hf x ≤ 0 → ∀ j, P.c x j < -P.Δ (P.N - 1))
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {Ws : Set W} (hW : IsCompact Ws) (h0 : 0 ∈ Ws) :
    ∃ α₀ > 0, ∀ αf ≥ α₀, ∀ hhat : X → ℝ, Continuous hhat → EqOn (P.hPB αf) hhat (P.DPB αf) →
      ∀ Up, IsRobustlyInvariant (closedLoop P.sys hhat c Up) Ws (P.DPB αf) →
        IsISSCBF (closedLoop P.sys hhat c Up) Ws (P.hPB αf) (P.SPB αf) (P.DPB αf) ∧
        IsISS (closedLoop P.sys hhat c Up) Ws (P.SPB αf) (P.DPB αf) := by
  obtain ⟨α₀, hα₀, h⟩ := P.exists_isClassKCBF_hPB hstrict
  refine ⟨α₀, hα₀, fun αf hαf hhat hcont heq Up hinv ↦ ?_⟩
  have hα : 0 ≤ αf := hα₀.le.trans hαf
  have := (h αf hαf).isISSCBF_closedLoop (P.continuous_hPB hα).continuousOn hc0 hc1 hW h0 hcont heq
    hinv
  rw [P.safeSet_hPB hα] at this
  exact ⟨this, this.isISS⟩

/-- Without approximation errors and without disturbances, the assumption of robust positive
invariance holds, for arbitrary proposed inputs. -/
theorem exists_isRobustlyInvariant_exact
    (hstrict : ∀ x, P.hf x ≤ 0 → ∀ j, P.c x j < -P.Δ (P.N - 1)) {c : ℝ} (hc0 : 0 < c) :
    ∃ α₀ > 0, ∀ αf ≥ α₀, ∀ Up,
      IsRobustlyInvariant (closedLoop P.sys (P.hPB αf) c Up) {0} (P.DPB αf) := by
  obtain ⟨α₀, hα₀, hdec⟩ := P.exists_decrease_hPB hstrict
  refine ⟨α₀, hα₀, fun αf hαf Up x hx w hw y hy ↦ ?_⟩
  have hα : 0 < αf := hα₀.trans_le hαf
  have hw0 : w = 0 := hw
  subst hw0
  obtain ⟨up, -, u, hu, rfl⟩ := hy
  change P.hPB αf (P.sys.nom x u) ≤ αf * P.γf
  rcases hu with ⟨hcert, rfl⟩ | ⟨-, hmem, -⟩
  · exact hcert.2.trans (mul_nonneg hα.le P.γf_pos.le)
  · obtain ⟨v, hv, hle, -⟩ := hdec αf hαf x hx
    have h1 : 0 ≤ approxDecrease P.sys (P.hPB αf) x :=
      (sub_nonneg.mpr hle).trans (le_approxDecrease (P.continuous_hPB hα.le) hv)
    have h2 : 0 ≤ decreaseGain P.sys (P.hPB αf) c x := by
      rw [decreaseGain]
      split_ifs
      · exact zero_le_one
      · exact hc0.le
    have h3 : P.hPB αf x ≤ αf * P.γf := hx
    linarith [hmem.2, mul_nonneg h2 h1]

end PCBFProblem

/-! ### Approximations which are control barrier functions -/

section ApproxCBF
variable {X U W : Type*} [MetricSpace X] [MetricSpace U] [TopologicalSpace W] [Zero W]
  {sys : ControlSystem X U W} {hhat : X → ℝ}

/-- The last claim of Section V-B, with a missing assumption added.  Let `𝒟̂ = {x | ĥ(x) ≤ γ̂}`
with `γ̂ > 0` be compact, let `𝒮̂ = {x | ĥ(x) ≤ 0}` be non-empty, and let `Δĥ > 0` on `𝒟̂ ∖ 𝒮̂`.  If
moreover from every state of `𝒮̂` some admissible input keeps the nominal system in `𝒮̂`, then `ĥ`
is a CBF according to Definition 1 and `max {0, ĥ}` is a CBF according to Definition 4.  Without the
last assumption the claim fails, see `Examples.lean`. -/
theorem isCBFWith_approx (hc : Continuous hhat) {γhat : ℝ} (hγ : 0 < γhat)
    (hD : IsCompact {x | hhat x ≤ γhat}) (hS : ∃ x, hhat x ≤ 0)
    (hpos : ∀ x, hhat x ≤ γhat → 0 < hhat x → 0 < approxDecrease sys hhat x)
    (hinv : ∀ x, hhat x ≤ 0 → ∃ u ∈ sys.inputs, hhat (sys.nom x u) ≤ 0) :
    IsCBFWith sys hhat (approxDecrease sys hhat) {x | hhat x ≤ γhat} ∧
      IsClassKCBF sys (fun x ↦ max 0 (hhat x)) {x | hhat x ≤ γhat} := by
  obtain ⟨x₀, hx₀⟩ := hS
  have hU : sys.inputs.Nonempty := (hinv x₀ hx₀).imp fun _ h ↦ h.1
  have H : IsCBFWith sys hhat (approxDecrease sys hhat) {x | hhat x ≤ γhat} := by
    refine ⟨hD, hD.inter_right (isClosed_le hc continuous_const), ⟨x₀, hx₀.trans hγ.le, hx₀⟩,
      hc.continuousOn, (sys.isCompact_inputs.continuous_sSup
        (f := fun x u ↦ hhat x - hhat (sys.nom x u))
          (continuous_decrease_pair sys hc)).continuousOn,
      fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · exact hpos x hx.1 (not_le.mp fun h ↦ hx.2 ⟨hx.1, h⟩)
    · obtain ⟨u, hu, heq⟩ := exists_approxDecrease_eq hc hU x
      have h1 := hpos x hx.1 (not_le.mp fun h ↦ hx.2 ⟨hx.1, h⟩)
      have h2 : hhat x ≤ γhat := hx.1
      exact (nextInf_le_iff hD.isClosed hc.continuousOn x _).mpr
        ⟨u, hu, show hhat (sys.nom x u) ≤ γhat by linarith, by linarith⟩
    · obtain ⟨u, hu, hle⟩ := hinv x hx.2
      exact (nextInf_le_iff hD.isClosed hc.continuousOn x _).mpr ⟨u, hu, hle.trans hγ.le, hle⟩
  exact ⟨H, IsCBF.isClassKCBF ⟨_, H⟩⟩

end ApproxCBF

end Papers.arxiv_2411_11610
