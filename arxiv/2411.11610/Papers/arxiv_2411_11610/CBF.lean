/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2411_11610.ComparisonFunctions

import Mathlib.Tactic
import Mathlib.Topology.Order.Lattice

/-!
# Control barrier functions

Sections II and V-A of *Approximate predictive control barrier function for discrete-time systems*
(Didier and Zeilinger, `arXiv:2411.11610v2`): the two definitions of a discrete-time control barrier
function (CBF) and their relation.

The distance `‖x‖_𝒮` of the paper is `Metric.infDist x 𝒮`.

## Main declarations

* `ControlSystem`: the system (1) with a compact input constraint set.
* `IsCBFWith`, `IsCBF`: Definition 1, with and without a given decrease function.
* `safeInputs`: Definition 2.
* `IsClassKCBF`: Definition 4.
* `exists_isClassK_le_of_pos`: Lemma 1.
* `exists_le_isClassK_of_frontier`: Lemma 2.
* `IsCBF.isClassKCBF`: Theorem 4.
-/

@[expose] public section

open Set Filter Topology Metric

namespace Papers.arxiv_2411_11610

/-- The system `x(k+1) = f(x(k), u(k), w(k))` of eq. (1) with continuous dynamics and a compact
input constraint set `𝒰`. -/
structure ControlSystem (X U W : Type*) [TopologicalSpace X] [TopologicalSpace U]
    [TopologicalSpace W] where
  /-- The dynamics `f`. -/
  f : X → U → W → X
  /-- The dynamics are jointly continuous. -/
  continuous_f : Continuous fun p : X × U × W ↦ f p.1 p.2.1 p.2.2
  /-- The input constraint set `𝒰`. -/
  inputs : Set U
  /-- `𝒰` is compact (Assumption 1). -/
  isCompact_inputs : IsCompact inputs

/-- The safe set `𝒮 = {x ∈ 𝒟 | h(x) ≤ 0}` of a function `h : 𝒟 → ℝ`. -/
def safeSet {X : Type*} (h : X → ℝ) (D : Set X) : Set X := {x ∈ D | h x ≤ 0}

section Definitions
variable {X U W : Type*} [MetricSpace X] [TopologicalSpace U] [TopologicalSpace W] [Zero W]
  (sys : ControlSystem X U W)

/-- The nominal dynamics `f(x, u, 0)`. -/
def ControlSystem.nom (x : X) (u : U) : X := sys.f x u 0

/-- `inf_{u ∈ 𝒰} {h(f(x, u, 0)) | f(x, u, 0) ∈ 𝒟}` as an extended real number, so that the infimum
is `∞` if no input leads to `𝒟`. -/
noncomputable def ControlSystem.nextInf (h : X → ℝ) (D : Set X) (x : X) : EReal :=
  ⨅ u ∈ sys.inputs, ⨅ _ : sys.nom x u ∈ D, (h (sys.nom x u) : EReal)

/-- **Definition 1**, with a given decrease function: `h : 𝒟 → ℝ` is a discrete-time CBF with safe
set `𝒮 = {x ∈ 𝒟 | h(x) ≤ 0}` and decrease function `Δh`. -/
structure IsCBFWith (h Δh : X → ℝ) (D : Set X) : Prop where
  /-- `𝒟` is compact. -/
  isCompact_domain : IsCompact D
  /-- `𝒮` is compact. -/
  isCompact_safeSet : IsCompact (safeSet h D)
  /-- `𝒮` is non-empty, and so is `𝒟 ⊇ 𝒮`. -/
  nonempty_safeSet : (safeSet h D).Nonempty
  /-- `h` is continuous on `𝒟`. -/
  continuousOn : ContinuousOn h D
  /-- `Δh` is continuous on `𝒟`. -/
  continuousOn_decrease : ContinuousOn Δh D
  /-- `Δh > 0` on `𝒟 ∖ 𝒮`. -/
  decrease_pos : ∀ x ∈ D \ safeSet h D, 0 < Δh x
  /-- The decrease condition (3a) on `𝒟 ∖ 𝒮`. -/
  nextInf_le : ∀ x ∈ D \ safeSet h D, sys.nextInf h D x ≤ ((h x - Δh x : ℝ) : EReal)
  /-- The invariance condition (3b) on `𝒮`. -/
  nextInf_le_zero : ∀ x ∈ safeSet h D, sys.nextInf h D x ≤ ((0 : ℝ) : EReal)

/-- **Definition 1**: `h : 𝒟 → ℝ` is a discrete-time CBF. -/
def IsCBF (h : X → ℝ) (D : Set X) : Prop := ∃ Δh, IsCBFWith sys h Δh D

/-- **Definition 2**: the safe inputs `𝒰_h(x)`. -/
def safeInputs (h Δh : X → ℝ) (D : Set X) (x : X) : Set U :=
  {u ∈ sys.inputs | (x ∈ D \ safeSet h D → h (sys.nom x u) - h x ≤ -Δh x) ∧
    (x ∈ safeSet h D → h (sys.nom x u) ≤ 0)}

/-- **Definition 4**: `h : 𝒟 → ℝ` is a discrete-time CBF in the sense of class `𝒦` comparison
functions. -/
structure IsClassKCBF (h : X → ℝ) (D : Set X) : Prop where
  /-- `𝒟` is compact. -/
  isCompact_domain : IsCompact D
  /-- `𝒮` is compact. -/
  isCompact_safeSet : IsCompact (safeSet h D)
  /-- `𝒮` is non-empty, and so is `𝒟 ⊇ 𝒮`. -/
  nonempty_safeSet : (safeSet h D).Nonempty
  /-- `α₁(‖x‖_𝒮) ≤ h(x) ≤ α₂(‖x‖_𝒮)`. -/
  exists_bounds : ∃ α₁ α₂, IsClassK α₁ ∧ IsClassK α₂ ∧ ∀ x ∈ D,
    α₁ (infDist x (safeSet h D)) ≤ h x ∧ h x ≤ α₂ (infDist x (safeSet h D))
  /-- `inf_{u ∈ 𝒰} {h(f(x, u, 0)) | f(x, u, 0) ∈ 𝒟} - h(x) ≤ -α₃(‖x‖_𝒮)`. -/
  exists_decrease : ∃ α₃, IsClassK α₃ ∧ ∀ x ∈ D,
    sys.nextInf h D x ≤ ((h x - α₃ (infDist x (safeSet h D)) : ℝ) : EReal)

end Definitions

section ComparisonLemmas
variable {X : Type*} [MetricSpace X] {S D : Set X} {γ : X → ℝ}

/-- `‖x‖_𝒮` is bounded on a compact set. -/
lemma exists_infDist_le (S : Set X) (hD : IsCompact D) : ∃ R, ∀ x ∈ D, infDist x S ≤ R := by
  obtain ⟨R, hR⟩ := hD.bddAbove_image (continuous_infDist_pt S).continuousOn
  exact ⟨R, fun x hx ↦ hR ⟨x, hx, rfl⟩⟩

/-- **Lemma 1**: a continuous function which is positive on `𝒟 ∖ 𝒮` is bounded below by a class `𝒦`
function of `‖x‖_𝒮`.  Compactness of `𝒮` is not needed. -/
theorem exists_isClassK_le_of_pos (hD : IsCompact D) (hγ : ContinuousOn γ (D \ S))
    (hpos : ∀ x ∈ D \ S, 0 < γ x) :
    ∃ α, IsClassK α ∧ ∀ x ∈ D \ S, α (infDist x S) ≤ γ x := by
  obtain ⟨α, hα, h⟩ := exists_isClassK_le (fun x : ↥(D \ S) ↦ infDist (x : X) S)
    (fun x ↦ γ x) (fun _ ↦ infDist_nonneg) (fun x ↦ (hpos x x.2).le) fun ε hε ↦ by
      set K : Set X := D ∩ {x | ε ≤ infDist x S} with hKdef
      have hsub : K ⊆ D \ S := fun x hx ↦ ⟨hx.1, fun hxS ↦ by
        have h1 : ε ≤ infDist x S := hx.2
        rw [infDist_zero_of_mem hxS] at h1
        linarith⟩
      have hK : IsCompact K :=
        hD.inter_right (isClosed_le continuous_const (continuous_infDist_pt S))
      rcases K.eq_empty_or_nonempty with he | hne
      · refine ⟨1, one_pos, fun x hx ↦ ?_⟩
        have h1 : (x : X) ∈ K := ⟨x.2.1, hx⟩
        rw [he] at h1
        exact h1.elim
      · obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne (hγ.mono hsub)
        exact ⟨γ y, hpos y (hsub hy), fun x hx ↦ hmin ⟨x.2.1, hx⟩⟩
  exact ⟨α, hα, fun x hx ↦ h ⟨x, hx⟩⟩

/-- A continuous function on a compact set `K` which is non-positive on `𝒮` is bounded above by a
class `𝒦` function of `‖x‖_𝒮`. -/
theorem exists_le_isClassK_of_nonpos {K : Set X} (hS : IsClosed S) (hSne : S.Nonempty)
    (hK : IsCompact K) (hγ : ContinuousOn γ K) (hzero : ∀ x ∈ K ∩ S, γ x ≤ 0) :
    ∃ β, IsClassK β ∧ ∀ x ∈ K, γ x ≤ β (infDist x S) := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image hγ
  obtain ⟨β, hβ, h⟩ := exists_le_isClassK (fun x : K ↦ infDist (x : X) S) (fun x ↦ γ x)
    (fun _ ↦ infDist_nonneg) (M := M) (fun x ↦ hM ⟨x, x.2, rfl⟩) fun ε hε ↦ by
      have hK' : IsCompact (K ∩ γ ⁻¹' Ici ε) :=
        hK.of_isClosed_subset (hγ.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici)
          inter_subset_left
      rcases (K ∩ γ ⁻¹' Ici ε).eq_empty_or_nonempty with he | hne
      · refine ⟨1, one_pos, fun x _ ↦ not_lt.mp fun hlt ↦ ?_⟩
        have h1 : (x : X) ∈ K ∩ γ ⁻¹' Ici ε := ⟨x.2, hlt.le⟩
        rw [he] at h1
        exact h1.elim
      · obtain ⟨y, hy, hmin⟩ := hK'.exists_isMinOn hne (continuous_infDist_pt S).continuousOn
        have hpos : 0 < infDist y S := (hS.notMem_iff_infDist_pos hSne).mp fun hyS ↦ by
          have h1 : ε ≤ γ y := hy.2
          linarith [hzero y ⟨hy.1, hyS⟩]
        refine ⟨infDist y S / 2, half_pos hpos, fun x hx ↦ not_lt.mp fun hlt ↦ ?_⟩
        have : infDist y S ≤ infDist (x : X) S := hmin ⟨x.2, hlt.le⟩
        linarith
  exact ⟨β, hβ, fun x hx ↦ h ⟨x, hx⟩⟩

/-- **Lemma 2**: a continuous function on `𝒟 ∖ int 𝒮` which vanishes on `∂𝒮` is bounded above by a
class `𝒦` function of `‖x‖_𝒮`. -/
theorem exists_le_isClassK_of_frontier (hS : IsCompact S) (hSne : S.Nonempty) (hD : IsCompact D)
    (hγ : ContinuousOn γ (D \ interior S)) (hzero : ∀ x ∈ frontier S, γ x = 0) :
    ∃ β, IsClassK β ∧ ∀ x ∈ D \ interior S, γ x ≤ β (infDist x S) :=
  exists_le_isClassK_of_nonpos hS.isClosed hSne (hD.diff isOpen_interior) hγ fun x hx ↦
    (hzero x ⟨subset_closure hx.2, hx.1.2⟩).le

end ComparisonLemmas

section Relation
variable {X U W : Type*} [MetricSpace X] [TopologicalSpace U] [TopologicalSpace W] [Zero W]
  {sys : ControlSystem X U W} {h Δh : X → ℝ} {D : Set X}

lemma ControlSystem.continuous_nom (sys : ControlSystem X U W) :
    Continuous fun p : X × U ↦ sys.nom p.1 p.2 :=
  sys.continuous_f.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

/-- The infimum in the CBF conditions is attained, so that an upper bound on it is the same as an
admissible input which achieves the bound. -/
lemma nextInf_le_iff (hD : IsClosed D) (hh : ContinuousOn h D) (x : X) (a : ℝ) :
    sys.nextInf h D x ≤ (a : EReal) ↔
      ∃ u ∈ sys.inputs, sys.nom x u ∈ D ∧ h (sys.nom x u) ≤ a := by
  have hcont : Continuous fun u ↦ sys.nom x u := sys.continuous_nom.comp
    (continuous_const.prodMk continuous_id)
  constructor
  · intro hle
    have hK : IsCompact (sys.inputs ∩ (fun u ↦ sys.nom x u) ⁻¹' D) :=
      sys.isCompact_inputs.inter_right (hD.preimage hcont)
    rcases (sys.inputs ∩ (fun u ↦ sys.nom x u) ⁻¹' D).eq_empty_or_nonempty with he | hne
    · have htop : sys.nextInf h D x = ⊤ := by
        refine iInf₂_eq_top.mpr fun u hu ↦ iInf_eq_top.mpr fun hmem ↦ ?_
        have h1 : u ∈ sys.inputs ∩ (fun u ↦ sys.nom x u) ⁻¹' D := ⟨hu, hmem⟩
        rw [he] at h1
        exact h1.elim
      rw [htop] at hle
      exact absurd hle (not_le.mpr (EReal.coe_lt_top a))
    · obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hne (hh.comp hcont.continuousOn fun u hu ↦ hu.2)
      refine ⟨u, hu.1, hu.2, EReal.coe_le_coe_iff.mp (le_trans ?_ hle)⟩
      exact le_iInf₂ fun v hv ↦ le_iInf fun hmem ↦ EReal.coe_le_coe_iff.mpr (hmin ⟨hv, hmem⟩)
  · rintro ⟨u, hu, hmem, hle⟩
    exact (iInf₂_le_of_le u hu (iInf_le _ hmem)).trans (EReal.coe_le_coe_iff.mpr hle)

omit [MetricSpace X] in
/-- The safe set is not changed by the truncation `max {0, h}`. -/
lemma safeSet_max (h : X → ℝ) (D : Set X) : safeSet (fun x ↦ max 0 (h x)) D = safeSet h D := by
  ext x
  simp [safeSet]

namespace IsCBFWith

/-- From every state of `𝒟` there is a safe input which keeps the nominal system in `𝒟`. -/
lemma exists_safeInput (H : IsCBFWith sys h Δh D) {x : X} (hx : x ∈ D) :
    ∃ u ∈ safeInputs sys h Δh D x, sys.nom x u ∈ D := by
  by_cases hxS : x ∈ safeSet h D
  · obtain ⟨u, hu, hmem, hle⟩ := (nextInf_le_iff H.isCompact_domain.isClosed H.continuousOn x 0).mp
      (H.nextInf_le_zero x hxS)
    exact ⟨u, ⟨hu, fun h' ↦ absurd hxS h'.2, fun _ ↦ hle⟩, hmem⟩
  · obtain ⟨u, hu, hmem, hle⟩ := (nextInf_le_iff H.isCompact_domain.isClosed H.continuousOn x _).mp
      (H.nextInf_le x ⟨hx, hxS⟩)
    exact ⟨u, ⟨hu, fun _ ↦ by linarith, fun h' ↦ absurd h' hxS⟩, hmem⟩

/-- The comparison functions of Theorem 4.  The decrease holds for *every* safe input. -/
theorem exists_comparison (H : IsCBFWith sys h Δh D) :
    ∃ α₁ α₂ α₃, IsClassK α₁ ∧ IsClassK α₂ ∧ IsClassK α₃ ∧ ∀ x ∈ D,
      α₁ (infDist x (safeSet h D)) ≤ max 0 (h x) ∧
      max 0 (h x) ≤ α₂ (infDist x (safeSet h D)) ∧
      α₃ (infDist x (safeSet h D)) ≤ max 0 (h x) ∧
      (x ∉ safeSet h D → α₃ (infDist x (safeSet h D)) ≤ Δh x) ∧
      ∀ u ∈ safeInputs sys h Δh D x,
        max 0 (h (sys.nom x u)) ≤ max 0 (h x) - α₃ (infDist x (safeSet h D)) := by
  have hpos : ∀ x ∈ D \ safeSet h D, 0 < h x := fun x hx ↦
    not_le.mp fun hle ↦ hx.2 ⟨hx.1, hle⟩
  obtain ⟨α₁, h₁, h₁'⟩ := exists_isClassK_le_of_pos H.isCompact_domain
    (H.continuousOn.mono sdiff_subset) hpos
  obtain ⟨α₂, h₂, h₂'⟩ := exists_le_isClassK_of_nonpos H.isCompact_safeSet.isClosed
    H.nonempty_safeSet H.isCompact_domain (continuousOn_const.sup H.continuousOn)
    (γ := fun x ↦ max 0 (h x)) fun x hx ↦ max_le le_rfl hx.2.2
  obtain ⟨α₃, h₃, h₃'⟩ := exists_isClassK_le_of_pos H.isCompact_domain
    ((H.continuousOn_decrease.mono sdiff_subset).inf
      (H.continuousOn.mono sdiff_subset)) (γ := fun x ↦ min (Δh x) (h x))
    fun x hx ↦ lt_min (H.decrease_pos x hx) (hpos x hx)
  refine ⟨α₁, α₂, α₃, h₁, h₂, h₃, fun x hx ↦ ?_⟩
  by_cases hxS : x ∈ safeSet h D
  · have h0 : infDist x (safeSet h D) = 0 := infDist_zero_of_mem hxS
    have hmax : max 0 (h x) = 0 := max_eq_left hxS.2
    rw [h0, h₁.map_zero, h₂.map_zero, h₃.map_zero, hmax]
    refine ⟨le_rfl, le_rfl, le_rfl, fun h' ↦ absurd hxS h', fun u hu ↦ ?_⟩
    rw [sub_zero]
    exact max_le le_rfl (hu.2.2 hxS)
  · have hxp := hpos x ⟨hx, hxS⟩
    have hmax : max 0 (h x) = h x := max_eq_right hxp.le
    have h3 := le_min_iff.mp (h₃' x ⟨hx, hxS⟩)
    refine ⟨(h₁' x ⟨hx, hxS⟩).trans (le_max_right _ _), h₂' x hx,
      h3.2.trans (le_max_right _ _), fun _ ↦ h3.1, fun u hu ↦ ?_⟩
    have h4 := hu.2.1 ⟨hx, hxS⟩
    rw [hmax]
    exact max_le (by linarith [h3.2]) (by linarith [h3.1])

end IsCBFWith

/-- **Theorem 4**: if `h` is a CBF according to Definition 1, then `h̃ = max {0, h}` is a CBF
according to Definition 4, with the same safe set (see `safeSet_max`). -/
theorem IsCBF.isClassKCBF (H : IsCBF sys h D) : IsClassKCBF sys (fun x ↦ max 0 (h x)) D := by
  obtain ⟨Δh, H⟩ := H
  obtain ⟨α₁, α₂, α₃, h₁, h₂, h₃, hall⟩ := H.exists_comparison
  have hS := safeSet_max h D
  refine ⟨H.isCompact_domain, hS ▸ H.isCompact_safeSet, hS ▸ H.nonempty_safeSet,
    ⟨α₁, α₂, h₁, h₂, fun x hx ↦ ?_⟩, ⟨α₃, h₃, fun x hx ↦ ?_⟩⟩
  · rw [hS]
    exact ⟨(hall x hx).1, (hall x hx).2.1⟩
  · rw [hS]
    obtain ⟨u, hu, hmem⟩ := H.exists_safeInput hx
    exact (nextInf_le_iff H.isCompact_domain.isClosed (continuousOn_const.sup H.continuousOn) x
      _).mpr ⟨u, hu.1, hmem, (hall x hx).2.2.2.2 u hu⟩

end Relation

end Papers.arxiv_2411_11610
