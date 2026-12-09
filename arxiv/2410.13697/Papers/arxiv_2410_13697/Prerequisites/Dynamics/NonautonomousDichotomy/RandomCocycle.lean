module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragičević, César M. Silva, Helder
   Vilarinho, "Admissibility and generalized nonuniform dichotomies for nonautonomous random
   dynamical systems", arXiv:2410.13697, https://arxiv.org/abs/2410.13697, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129441. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Metric Dynamical Systems, Nonautonomous Random Cocycles, and Random Norms

Reusable carrier definitions and foundational lemmas for discrete-time nonautonomous random
dynamical systems (NRDS) driven by invertible measure-preserving $\mathbb{Z}$-actions,
skew-product shifts, forward-invariant random variables, random norms on normed spaces, and
projection norm bounds from subspace unit-sphere separation, proved under standard Lean axioms.

## Main declarations

- `Dynamics.IsMeasurePreservingZAction`, `Dynamics.IsMetricDynamicalSystem`: invertible
  measure-preserving $\mathbb{Z}$-actions and metric dynamical systems on probability spaces.
- `Dynamics.IsZActionInvariant`, `Dynamics.zActionRestrict`, `Dynamics.skewShift`,
  `Dynamics.skewShiftRestrict`: $\theta$-invariant measurable sets, restricted $\mathbb{Z}$-actions,
  and skew-product shifts $\Theta(\ell, \omega) = (\ell + 1, \theta^1 \omega)$.
- `Dynamics.IsSkewShiftInvariant`, `Dynamics.IsSkewShiftRV`: forward $\Theta$-invariant maps and
  measurable real-valued forward $\Theta$-invariant random variables with algebraic and
  transcendental closure properties.
- `Dynamics.IsNRDS`, `Dynamics.IsLinearNRDS`, `Dynamics.isNRDS_of_isLinearNRDS`,
  `Dynamics.stronglyMeasurable_clm_apply`: strongly measurable nonautonomous random dynamical
  systems, linear operator cocycles, Borel measurability equivalences on second-countable spaces,
  and strong measurability of pointwise operator evaluation on arbitrary normed spaces.
- `Dynamics.IsRandomNorm`, `Dynamics.RandomNorm`, `Dynamics.RandomNorm.ofBaseNorm`: random norms
  on normed spaces equivalent pointwise to the ambient norm, with measurable evaluation along
  strongly measurable trajectories.
- `Dynamics.norm_proj_le_two_div_sep`: Minh--R\"abinger--Schnaubelt projection norm bound
  $\|P v\|_{\mathcal{N}} \le \max(1, 2 / c) \|v\|_{\mathcal{N}}$ from unit-sphere separation of
  complementary subspaces.

## Source correspondence

- L. Arnold, *Random Dynamical Systems*, Springer Monographs in Mathematics, Springer, 1998,
  Chapter 1 (`\label{def:rand-cocycle-mds}`, `\label{def:rand-cocycle-nrds}`).
- H. Cui and P. E. Kloeden, *Invariant forward attractors of non-autonomous random dynamical
  systems*, J. Differential Equations 265 (2018), 2625--2657 (`\label{def:rand-cocycle-nrds}`).
- Z. Lian and K. Lu, *Lyapunov Exponents and Invariant Manifolds for Random Dynamical Systems in a
  Banach Space*, Memoirs of the AMS 206 (2010), no. 967 (`\label{def:rand-cocycle-norm}`).
- N. Van Minh, F. R\"abinger, and R. Schnaubelt, *Exponential stability, expansiveness, and
  exponential dichotomy of evolution equations on the half-line*, Integral Equations Operator
  Theory 32 (1998), 332--353, Lemma 4.2 (`\label{lem:rand-cocycle-proj-sep}`).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Dynamics

private lemma stronglyMeasurable_comp_continuous_right {α β γ : Type*} [MeasurableSpace α]
    [TopologicalSpace β] [SeminormedAddCommGroup γ] {g : α → β → γ} {f : α → β}
    (hg_cont : ∀ a, Continuous (g a)) (hg_meas : ∀ b, StronglyMeasurable (fun a ↦ g a b))
    (hf : StronglyMeasurable f) : StronglyMeasurable (fun a ↦ g a (f a)) := by
  classical
  refine stronglyMeasurable_of_tendsto atTop (f := fun n a ↦ g a (hf.approx n a)) ?_ ?_
  · intro n
    let s := hf.approx n
    have heq : (fun a ↦ g a (s a)) =
        ∑ b ∈ s.range, (s ⁻¹' {b}).indicator (fun a' ↦ g a' b) := by
      ext a
      rw [Finset.sum_apply, Finset.sum_eq_single (s a)]
      · simp
      · intro b _ hb
        exact Set.indicator_of_notMem (by simpa [eq_comm] using hb) _
      · intro h
        exact (h (SimpleFunc.mem_range_self s a)).elim
    rw [heq]
    exact Finset.stronglyMeasurable_sum s.range fun b _ ↦
      (hg_meas b).indicator (s.measurableSet_fiber b)
  · rw [tendsto_pi_nhds]
    intro a
    exact (hg_cont a).continuousAt.tendsto.comp (hf.tendsto_approx a)

/-! ### Measure-preserving `ℤ`-actions, metric dynamical systems, and skew shifts -/

section MetricDynamicalSystem

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A map `θ : ℤ → Ω → Ω` is a measure-preserving `ℤ`-action with respect to `μ` if `(n, ω) ↦ θ n ω`
is jointly measurable on `ℤ × Ω`, each `θ n` preserves `μ`, `θ 0 = id`, and
`θ (m + n) = θ m ∘ θ n` for all `m, n : ℤ`. -/
def IsMeasurePreservingZAction (θ : ℤ → Ω → Ω) (μ : Measure Ω) : Prop :=
  Measurable (Function.uncurry θ) ∧ (∀ n : ℤ, MeasurePreserving (θ n) μ μ) ∧
    θ 0 = id ∧ ∀ m n : ℤ, θ (m + n) = θ m ∘ θ n

lemma isMeasurePreservingZAction_def (θ : ℤ → Ω → Ω) (μ : Measure Ω) :
    IsMeasurePreservingZAction θ μ ↔
      Measurable (Function.uncurry θ) ∧ (∀ n : ℤ, MeasurePreserving (θ n) μ μ) ∧
        θ 0 = id ∧ ∀ m n : ℤ, θ (m + n) = θ m ∘ θ n := Iff.rfl

@[simp, grind =]
lemma isMeasurePreservingZAction_iff {θ : ℤ → Ω → Ω} {μ : Measure Ω} :
    IsMeasurePreservingZAction θ μ ↔
      Measurable (Function.uncurry θ) ∧ (∀ n : ℤ, MeasurePreserving (θ n) μ μ) ∧
        θ 0 = id ∧ ∀ m n : ℤ, θ (m + n) = θ m ∘ θ n := Iff.rfl

/-- On `ℤ × Ω` (where `ℤ` carries the discrete power-set σ-algebra), joint measurability of
`Function.uncurry θ` is equivalent to measurability of `θ n` for every `n : ℤ`. -/
theorem measurable_uncurry_int_iff {α : Type*} [MeasurableSpace α] {f : ℤ → Ω → α} :
    Measurable (Function.uncurry f) ↔ ∀ n : ℤ, Measurable (f n) := by
  refine ⟨fun hf n ↦ hf.comp (Measurable.prodMk measurable_const measurable_id), fun hf ↦ ?_⟩
  exact measurable_from_prod_countable_right hf

namespace IsMeasurePreservingZAction

variable {θ : ℤ → Ω → Ω} {μ : Measure Ω}

lemma measurable_uncurry (hθ : IsMeasurePreservingZAction θ μ) :
    Measurable (Function.uncurry θ) := hθ.1

lemma measurable (hθ : IsMeasurePreservingZAction θ μ) (n : ℤ) : Measurable (θ n) :=
  (measurable_uncurry_int_iff.mp hθ.1) n

lemma measurePreserving (hθ : IsMeasurePreservingZAction θ μ) (n : ℤ) :
    MeasurePreserving (θ n) μ μ := hθ.2.1 n

lemma zero_eq_id (hθ : IsMeasurePreservingZAction θ μ) : θ 0 = id := hθ.2.2.1

lemma zero_apply (hθ : IsMeasurePreservingZAction θ μ) (ω : Ω) : θ 0 ω = ω :=
  congrFun hθ.zero_eq_id ω

lemma add_eq_comp (hθ : IsMeasurePreservingZAction θ μ) (m n : ℤ) : θ (m + n) = θ m ∘ θ n :=
  hθ.2.2.2 m n

lemma add_apply (hθ : IsMeasurePreservingZAction θ μ) (m n : ℤ) (ω : Ω) :
    θ (m + n) ω = θ m (θ n ω) :=
  congrFun (hθ.add_eq_comp m n) ω

lemma neg_apply_self (hθ : IsMeasurePreservingZAction θ μ) (n : ℤ) (ω : Ω) :
    θ (-n) (θ n ω) = ω := by
  rw [← hθ.add_apply, neg_add_cancel, hθ.zero_apply]

lemma apply_neg_self (hθ : IsMeasurePreservingZAction θ μ) (n : ℤ) (ω : Ω) :
    θ n (θ (-n) ω) = ω := by
  rw [← hθ.add_apply, add_neg_cancel, hθ.zero_apply]

lemma iterate_one (hθ : IsMeasurePreservingZAction θ μ) (n : ℕ) (ω : Ω) :
    (θ 1)^[n] ω = θ (n : ℤ) ω := by
  induction n with
  | zero => exact (hθ.zero_apply ω).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← hθ.add_apply]
    push_cast
    rw [add_comm]

end IsMeasurePreservingZAction

/-- A metric dynamical system on a probability space `(Ω, ℱ, μ)` is a measure-preserving
`ℤ`-action `θ` together with `IsProbabilityMeasure μ`. -/
def IsMetricDynamicalSystem (θ : ℤ → Ω → Ω) (μ : Measure Ω) : Prop :=
  IsMeasurePreservingZAction θ μ ∧ IsProbabilityMeasure μ

lemma isMetricDynamicalSystem_def (θ : ℤ → Ω → Ω) (μ : Measure Ω) :
    IsMetricDynamicalSystem θ μ ↔ IsMeasurePreservingZAction θ μ ∧ IsProbabilityMeasure μ :=
  Iff.rfl

@[simp, grind =]
lemma isMetricDynamicalSystem_iff {θ : ℤ → Ω → Ω} {μ : Measure Ω} :
    IsMetricDynamicalSystem θ μ ↔ IsMeasurePreservingZAction θ μ ∧ IsProbabilityMeasure μ :=
  Iff.rfl

namespace IsMetricDynamicalSystem

variable {θ : ℤ → Ω → Ω} {μ : Measure Ω}

lemma zAction (h : IsMetricDynamicalSystem θ μ) : IsMeasurePreservingZAction θ μ := h.1

lemma isProbabilityMeasure (h : IsMetricDynamicalSystem θ μ) : IsProbabilityMeasure μ := h.2

end IsMetricDynamicalSystem

/-- A subset `s ⊆ Ω` is `θ`-invariant if it is measurable and closed under `θ n` for every
`n : ℤ`. -/
def IsZActionInvariant (θ : ℤ → Ω → Ω) (s : Set Ω) : Prop :=
  MeasurableSet s ∧ ∀ (n : ℤ) {ω : Ω}, ω ∈ s → θ n ω ∈ s

lemma isZActionInvariant_def (θ : ℤ → Ω → Ω) (s : Set Ω) :
    IsZActionInvariant θ s ↔ MeasurableSet s ∧ ∀ (n : ℤ) {ω : Ω}, ω ∈ s → θ n ω ∈ s := Iff.rfl

@[simp, grind =]
lemma isZActionInvariant_iff {θ : ℤ → Ω → Ω} {s : Set Ω} :
    IsZActionInvariant θ s ↔ MeasurableSet s ∧ ∀ (n : ℤ) {ω : Ω}, ω ∈ s → θ n ω ∈ s := Iff.rfl

namespace IsZActionInvariant

variable {θ : ℤ → Ω → Ω} {s t : Set Ω}

lemma measurableSet (hs : IsZActionInvariant θ s) : MeasurableSet s := hs.1

lemma mem (hs : IsZActionInvariant θ s) (n : ℤ) {ω : Ω} (hω : ω ∈ s) : θ n ω ∈ s := hs.2 n hω

lemma mapsTo (hs : IsZActionInvariant θ s) (n : ℤ) : MapsTo (θ n) s s := fun _ hω ↦ hs.2 n hω

lemma univ : IsZActionInvariant θ Set.univ := ⟨MeasurableSet.univ, fun _ _ _ ↦ trivial⟩

lemma inter (hs : IsZActionInvariant θ s) (ht : IsZActionInvariant θ t) :
    IsZActionInvariant θ (s ∩ t) :=
  ⟨hs.1.inter ht.1, fun n _ hω ↦ ⟨hs.2 n hω.1, ht.2 n hω.2⟩⟩

/-- Any full-measure subset of a probability space is nonempty. -/
theorem nonempty_of_compl_null {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hfull : μ sᶜ = 0) : Nonempty ↥s := by
  by_contra hEmpty
  rw [not_nonempty_iff, Set.isEmpty_coe_sort] at hEmpty
  have h1 : μ Set.univ = 1 := measure_univ
  rw [← Set.compl_empty, ← hEmpty] at h1
  exact zero_ne_one (hfull.symm.trans h1)

end IsZActionInvariant

/-- Restriction of a `ℤ`-action `θ` to a `θ`-invariant set `s ⊆ Ω`. -/
def zActionRestrict {θ : ℤ → Ω → Ω} {s : Set Ω} (hs : IsZActionInvariant θ s) (n : ℤ) (ω : ↥s) :
    ↥s :=
  ⟨θ n ω.1, hs.mem n ω.2⟩

/-- Definitional unfolding of `zActionRestrict`. -/
theorem zActionRestrict_def {θ : ℤ → Ω → Ω} {s : Set Ω} (hs : IsZActionInvariant θ s) (n : ℤ)
    (ω : ↥s) : zActionRestrict hs n ω = ⟨θ n ω.1, hs.mem n ω.2⟩ := by
  rfl

/-- Coercion of `zActionRestrict hs n ω` to the ambient space `Ω`. -/
@[simp, grind =]
theorem coe_zActionRestrict {θ : ℤ → Ω → Ω} {s : Set Ω} (hs : IsZActionInvariant θ s) (n : ℤ)
    (ω : ↥s) : (zActionRestrict hs n ω : Ω) = θ n ω.1 := by
  rfl

lemma measurable_zActionRestrict {θ : ℤ → Ω → Ω} {μ : Measure Ω}
    (hθ : IsMeasurePreservingZAction θ μ) {s : Set Ω} (hs : IsZActionInvariant θ s) (n : ℤ) :
    Measurable (zActionRestrict hs n) :=
  ((hθ.measurable n).comp measurable_subtype_coe).subtype_mk

lemma zActionRestrict_zero {θ : ℤ → Ω → Ω} {μ : Measure Ω} (hθ : IsMeasurePreservingZAction θ μ)
    {s : Set Ω} (hs : IsZActionInvariant θ s) (ω : ↥s) :
    zActionRestrict hs 0 ω = ω :=
  Subtype.ext (by rw [coe_zActionRestrict, hθ.zero_apply])

lemma zActionRestrict_add {θ : ℤ → Ω → Ω} {μ : Measure Ω} (hθ : IsMeasurePreservingZAction θ μ)
    {s : Set Ω} (hs : IsZActionInvariant θ s) (m n : ℤ) (ω : ↥s) :
    zActionRestrict hs (m + n) ω = zActionRestrict hs m (zActionRestrict hs n ω) :=
  Subtype.ext (by simp [hθ.add_apply])

lemma zActionRestrict_neg_self {θ : ℤ → Ω → Ω} {μ : Measure Ω}
    (hθ : IsMeasurePreservingZAction θ μ) {s : Set Ω} (hs : IsZActionInvariant θ s) (n : ℤ)
    (ω : ↥s) : zActionRestrict hs (-n) (zActionRestrict hs n ω) = ω :=
  Subtype.ext (by simp [hθ.neg_apply_self])

lemma zActionRestrict_self_neg {θ : ℤ → Ω → Ω} {μ : Measure Ω}
    (hθ : IsMeasurePreservingZAction θ μ) {s : Set Ω} (hs : IsZActionInvariant θ s) (n : ℤ)
    (ω : ↥s) : zActionRestrict hs n (zActionRestrict hs (-n) ω) = ω :=
  Subtype.ext (by simp [hθ.apply_neg_self])

end MetricDynamicalSystem

section SkewShiftPlain

/-- The nonautonomous skew-product shift `Θ(ℓ, ω) = (ℓ + 1, θ 1 ω)` on `ℕ × Ω`. -/
def skewShift {Ω : Type*} (θ : ℤ → Ω → Ω) (p : ℕ × Ω) : ℕ × Ω := (p.1 + 1, θ 1 p.2)

theorem skewShift_def {Ω : Type*} (θ : ℤ → Ω → Ω) (p : ℕ × Ω) :
    skewShift θ p = (p.1 + 1, θ 1 p.2) := by
  rfl

@[simp, grind =]
theorem skewShift_apply {Ω : Type*} (θ : ℤ → Ω → Ω) (ℓ : ℕ) (ω : Ω) :
    skewShift θ (ℓ, ω) = (ℓ + 1, θ 1 ω) := by
  rfl

end SkewShiftPlain

section SkewShiftInvariant

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Iteration formula `(skewShift θ)^[n] (ℓ, ω) = (ℓ + n, θ n ω)` for a measure-preserving
`ℤ`-action. -/
theorem skewShift_iterate {θ : ℤ → Ω → Ω} {μ : Measure Ω} (hθ : IsMeasurePreservingZAction θ μ)
    (n ℓ : ℕ) (ω : Ω) : (skewShift θ)^[n] (ℓ, ω) = (ℓ + n, θ (n : ℤ) ω) := by
  induction n with
  | zero => simp [hθ.zero_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, skewShift_apply, ← hθ.add_apply]
    push_cast
    rw [Nat.add_assoc, add_comm (1 : ℤ)]

/-- Restricted skew-product shift `Θ(ℓ, ω) = (ℓ + 1, θ 1 ω)` on `ℕ × ↥s`. -/
def skewShiftRestrict {θ : ℤ → Ω → Ω} {s : Set Ω} (hs : IsZActionInvariant θ s) (p : ℕ × ↥s) :
    ℕ × ↥s :=
  (p.1 + 1, zActionRestrict hs 1 p.2)

theorem skewShiftRestrict_def {θ : ℤ → Ω → Ω} {s : Set Ω} (hs : IsZActionInvariant θ s)
    (p : ℕ × ↥s) : skewShiftRestrict hs p = (p.1 + 1, zActionRestrict hs 1 p.2) := by
  rfl

@[simp, grind =]
theorem skewShiftRestrict_apply {θ : ℤ → Ω → Ω} {s : Set Ω} (hs : IsZActionInvariant θ s) (ℓ : ℕ)
    (ω : ↥s) : skewShiftRestrict hs (ℓ, ω) = (ℓ + 1, zActionRestrict hs 1 ω) := by
  rfl

/-- Iteration formula `(skewShiftRestrict hs)^[n] (ℓ, ω) = (ℓ + n, θ^n ω)` on `ℕ × ↥s`. -/
theorem skewShiftRestrict_iterate {θ : ℤ → Ω → Ω} {μ : Measure Ω}
    (hθ : IsMeasurePreservingZAction θ μ) {s : Set Ω} (hs : IsZActionInvariant θ s) (n ℓ : ℕ)
    (ω : ↥s) :
    (skewShiftRestrict hs)^[n] (ℓ, ω) = (ℓ + n, zActionRestrict hs (n : ℤ) ω) := by
  induction n with
  | zero => simp [zActionRestrict_zero hθ]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, skewShiftRestrict_apply, ← zActionRestrict_add hθ]
    push_cast
    rw [Nat.add_assoc, add_comm (1 : ℤ)]

/-- A map `f : ℕ → ↥s → α` is forward `Θ`-invariant if `f 0 ω = f ℓ (θ^ℓ ω)` for all `ℓ : ℕ` and
`ω : ↥s`. -/
def IsSkewShiftInvariant {α : Type*} {θ : ℤ → Ω → Ω} {s : Set Ω} (hs : IsZActionInvariant θ s)
    (f : ℕ → ↥s → α) : Prop :=
  ∀ (ℓ : ℕ) (ω : ↥s), f 0 ω = f ℓ (zActionRestrict hs (ℓ : ℤ) ω)

lemma isSkewShiftInvariant_def {α : Type*} {θ : ℤ → Ω → Ω} {s : Set Ω}
    (hs : IsZActionInvariant θ s) (f : ℕ → ↥s → α) :
    IsSkewShiftInvariant hs f ↔ ∀ (ℓ : ℕ) (ω : ↥s), f 0 ω = f ℓ (zActionRestrict hs (ℓ : ℤ) ω) :=
  Iff.rfl

@[simp, grind =]
lemma isSkewShiftInvariant_iff {α : Type*} {θ : ℤ → Ω → Ω} {s : Set Ω}
    {hs : IsZActionInvariant θ s} {f : ℕ → ↥s → α} :
    IsSkewShiftInvariant hs f ↔ ∀ (ℓ : ℕ) (ω : ↥s), f 0 ω = f ℓ (zActionRestrict hs (ℓ : ℤ) ω) :=
  Iff.rfl

/-- Equivalence of `f 0 ω = f ℓ (θ^ℓ ω)` and step-invariance `f (ℓ + 1) (θ 1 ω) = f ℓ ω` for a
measure-preserving `ℤ`-action. -/
theorem isSkewShiftInvariant_iff_step {α : Type*} {θ : ℤ → Ω → Ω} {μ : Measure Ω}
    (hθ : IsMeasurePreservingZAction θ μ) {s : Set Ω} (hs : IsZActionInvariant θ s)
    {f : ℕ → ↥s → α} :
    IsSkewShiftInvariant hs f ↔ ∀ (ℓ : ℕ) (ω : ↥s), f (ℓ + 1) (zActionRestrict hs 1 ω) = f ℓ ω := by
  refine ⟨fun hf ℓ ω ↦ ?_, fun hstep ℓ ω ↦ ?_⟩
  · have h1 := hf ℓ (zActionRestrict hs (-(ℓ : ℤ)) ω)
    have h2 := hf (ℓ + 1) (zActionRestrict hs (-(ℓ : ℤ)) ω)
    rw [zActionRestrict_self_neg hθ] at h1
    have hshift : zActionRestrict hs ((ℓ + 1 : ℕ) : ℤ) (zActionRestrict hs (-(ℓ : ℤ)) ω) =
        zActionRestrict hs 1 ω := by
      rw [← zActionRestrict_add hθ]
      push_cast
      ring_nf
    rw [hshift] at h2
    exact h2.symm.trans h1
  · induction ℓ with
    | zero => simp [zActionRestrict_zero hθ]
    | succ k ih =>
      have hshift : zActionRestrict hs ((k + 1 : ℕ) : ℤ) ω =
          zActionRestrict hs 1 (zActionRestrict hs (k : ℤ) ω) := by
        rw [← zActionRestrict_add hθ]
        push_cast
        rw [add_comm]
      rw [hshift, hstep, ← ih]

namespace IsSkewShiftInvariant

variable {α : Type*} {θ : ℤ → Ω → Ω} {μ : Measure Ω} {s : Set Ω}
  {hs : IsZActionInvariant θ s} {f : ℕ → ↥s → α}

lemma shift_add (hθ : IsMeasurePreservingZAction θ μ) (hf : IsSkewShiftInvariant hs f)
    (n ℓ : ℕ) (ω : ↥s) : f (ℓ + n) (zActionRestrict hs (n : ℤ) ω) = f ℓ ω := by
  have hstep := (isSkewShiftInvariant_iff_step hθ hs).mp hf
  induction n with
  | zero => simp [zActionRestrict_zero hθ]
  | succ k ih =>
    have hshift : zActionRestrict hs ((k + 1 : ℕ) : ℤ) ω =
        zActionRestrict hs 1 (zActionRestrict hs (k : ℤ) ω) := by
      rw [← zActionRestrict_add hθ]
      push_cast
      rw [add_comm]
    rw [← Nat.add_assoc, hshift, hstep, ih]

lemma shift_sub (hθ : IsMeasurePreservingZAction θ μ) (hf : IsSkewShiftInvariant hs f)
    {n ℓ : ℕ} (hn : n ≤ ℓ) (ω : ↥s) :
    f (ℓ - n) (zActionRestrict hs (-(n : ℤ)) ω) = f ℓ ω := by
  have h := hf.shift_add hθ n (ℓ - n) (zActionRestrict hs (-(n : ℤ)) ω)
  rw [Nat.sub_add_cancel hn, zActionRestrict_self_neg hθ] at h
  exact h.symm

lemma eq_zero_pullback (hθ : IsMeasurePreservingZAction θ μ) (hf : IsSkewShiftInvariant hs f)
    (ℓ : ℕ) (ω : ↥s) : f ℓ ω = f 0 (zActionRestrict hs (-(ℓ : ℤ)) ω) := by
  simpa using (hf.shift_sub hθ (le_refl ℓ) ω).symm

end IsSkewShiftInvariant

/-- A map `f : ℕ → ↥s → ℝ` is a forward `Θ`-invariant random variable if `(ℓ, ω) ↦ f ℓ ω` is
measurable and `IsSkewShiftInvariant hs f` holds. -/
def IsSkewShiftRV {θ : ℤ → Ω → Ω} {s : Set Ω} (hs : IsZActionInvariant θ s)
    (f : ℕ → ↥s → ℝ) : Prop :=
  Measurable (Function.uncurry f) ∧ IsSkewShiftInvariant hs f

lemma isSkewShiftRV_def {θ : ℤ → Ω → Ω} {s : Set Ω} (hs : IsZActionInvariant θ s)
    (f : ℕ → ↥s → ℝ) :
    IsSkewShiftRV hs f ↔ Measurable (Function.uncurry f) ∧ IsSkewShiftInvariant hs f := Iff.rfl

@[simp, grind =]
lemma isSkewShiftRV_iff {θ : ℤ → Ω → Ω} {s : Set Ω} {hs : IsZActionInvariant θ s}
    {f : ℕ → ↥s → ℝ} :
    IsSkewShiftRV hs f ↔ Measurable (Function.uncurry f) ∧ IsSkewShiftInvariant hs f := Iff.rfl

namespace IsSkewShiftRV

variable {θ : ℤ → Ω → Ω} {μ : Measure Ω} {s : Set Ω} {hs : IsZActionInvariant θ s}
  {f g : ℕ → ↥s → ℝ}

lemma measurable_uncurry (hf : IsSkewShiftRV hs f) : Measurable (Function.uncurry f) := hf.1

lemma measurable_omega (hf : IsSkewShiftRV hs f) (ℓ : ℕ) : Measurable (f ℓ) :=
  hf.1.comp (Measurable.prodMk measurable_const measurable_id)

lemma invariant (hf : IsSkewShiftRV hs f) : IsSkewShiftInvariant hs f := hf.2

lemma shift_add (hθ : IsMeasurePreservingZAction θ μ) (hf : IsSkewShiftRV hs f) (n ℓ : ℕ)
    (ω : ↥s) : f (ℓ + n) (zActionRestrict hs (n : ℤ) ω) = f ℓ ω :=
  hf.2.shift_add hθ n ℓ ω

lemma shift_sub (hθ : IsMeasurePreservingZAction θ μ) (hf : IsSkewShiftRV hs f) {n ℓ : ℕ}
    (hn : n ≤ ℓ) (ω : ↥s) : f (ℓ - n) (zActionRestrict hs (-(n : ℤ)) ω) = f ℓ ω :=
  hf.2.shift_sub hθ hn ω

lemma const (hs : IsZActionInvariant θ s) (c : ℝ) : IsSkewShiftRV hs (fun _ _ ↦ c) :=
  ⟨measurable_const, fun _ _ ↦ rfl⟩

lemma comp {φ : ℝ → ℝ} (hf : IsSkewShiftRV hs f) (hφ : Measurable φ) :
    IsSkewShiftRV hs (fun ℓ ω ↦ φ (f ℓ ω)) :=
  ⟨hφ.comp hf.1, fun ℓ ω ↦ congr_arg φ (hf.2 ℓ ω)⟩

lemma add (hf : IsSkewShiftRV hs f) (hg : IsSkewShiftRV hs g) :
    IsSkewShiftRV hs (fun ℓ ω ↦ f ℓ ω + g ℓ ω) :=
  ⟨hf.1.add hg.1, fun ℓ ω ↦ by dsimp only; rw [hf.2 ℓ ω, hg.2 ℓ ω]⟩

lemma sub (hf : IsSkewShiftRV hs f) (hg : IsSkewShiftRV hs g) :
    IsSkewShiftRV hs (fun ℓ ω ↦ f ℓ ω - g ℓ ω) :=
  ⟨hf.1.sub hg.1, fun ℓ ω ↦ by dsimp only; rw [hf.2 ℓ ω, hg.2 ℓ ω]⟩

lemma mul (hf : IsSkewShiftRV hs f) (hg : IsSkewShiftRV hs g) :
    IsSkewShiftRV hs (fun ℓ ω ↦ f ℓ ω * g ℓ ω) :=
  ⟨hf.1.mul hg.1, fun ℓ ω ↦ by dsimp only; rw [hf.2 ℓ ω, hg.2 ℓ ω]⟩

lemma div (hf : IsSkewShiftRV hs f) (hg : IsSkewShiftRV hs g) :
    IsSkewShiftRV hs (fun ℓ ω ↦ f ℓ ω / g ℓ ω) :=
  ⟨hf.1.div hg.1, fun ℓ ω ↦ by dsimp only; rw [hf.2 ℓ ω, hg.2 ℓ ω]⟩

lemma inv (hf : IsSkewShiftRV hs f) : IsSkewShiftRV hs (fun ℓ ω ↦ (f ℓ ω)⁻¹) :=
  hf.comp measurable_inv

lemma sup (hf : IsSkewShiftRV hs f) (hg : IsSkewShiftRV hs g) :
    IsSkewShiftRV hs (fun ℓ ω ↦ max (f ℓ ω) (g ℓ ω)) :=
  ⟨hf.1.max hg.1, fun ℓ ω ↦ by dsimp only; rw [hf.2 ℓ ω, hg.2 ℓ ω]⟩

lemma inf (hf : IsSkewShiftRV hs f) (hg : IsSkewShiftRV hs g) :
    IsSkewShiftRV hs (fun ℓ ω ↦ min (f ℓ ω) (g ℓ ω)) :=
  ⟨hf.1.min hg.1, fun ℓ ω ↦ by dsimp only; rw [hf.2 ℓ ω, hg.2 ℓ ω]⟩

lemma exp (hf : IsSkewShiftRV hs f) : IsSkewShiftRV hs (fun ℓ ω ↦ Real.exp (f ℓ ω)) :=
  hf.comp Real.measurable_exp

lemma log (hf : IsSkewShiftRV hs f) : IsSkewShiftRV hs (fun ℓ ω ↦ Real.log (f ℓ ω)) :=
  hf.comp Real.measurable_log

lemma rpow (hf : IsSkewShiftRV hs f) (hg : IsSkewShiftRV hs g) :
    IsSkewShiftRV hs (fun ℓ ω ↦ f ℓ ω ^ g ℓ ω) :=
  ⟨hf.1.pow hg.1, fun ℓ ω ↦ by dsimp only; rw [hf.2 ℓ ω, hg.2 ℓ ω]⟩

/-- Pullback construction of a forward `Θ`-invariant random variable from a measurable time-`0`
profile `g : ↥s → ℝ`. -/
theorem ofZero {μ : Measure Ω} (hθ : IsMeasurePreservingZAction θ μ) (hs : IsZActionInvariant θ s)
    {g : ↥s → ℝ} (hg : Measurable g) :
    IsSkewShiftRV hs (fun ℓ ω ↦ g (zActionRestrict hs (-(ℓ : ℤ)) ω)) := by
  refine ⟨?_, fun ℓ ω ↦ ?_⟩
  · exact measurable_from_prod_countable_right fun ℓ ↦
      hg.comp (measurable_zActionRestrict hθ hs (-(ℓ : ℤ)))
  · dsimp only
    rw [zActionRestrict_neg_self hθ, Int.natCast_zero, neg_zero, zActionRestrict_zero hθ]

/-- Positive-integer ceiling `max 1 ⌈f ℓ ω⌉₊` preserves `IsSkewShiftRV`. -/
theorem natCeil_max_one (hf : IsSkewShiftRV hs f) :
    IsSkewShiftRV hs (fun ℓ ω ↦ ((max 1 (Nat.ceil (f ℓ ω)) : ℕ) : ℝ)) :=
  hf.comp ((measurable_from_top : Measurable fun n : ℕ ↦ ((max 1 n : ℕ) : ℝ)).comp
    Nat.measurable_ceil)

end IsSkewShiftRV

end SkewShiftInvariant

/-! ### Nonautonomous random dynamical systems and linear cocycles -/

section NRDS

/-- A measurable nonautonomous random dynamical system (NRDS) on a topological space `X` over `θ`:
for every `ℓ : ℕ` and `v : X`, `(n, ω) ↦ Φ n ℓ ω v` is strongly measurable, `Φ 0 ℓ ω = id`, and
`Φ (m + n) ℓ ω = Φ m (ℓ + n) (θ n ω) ∘ Φ n ℓ ω`. -/
def IsNRDS {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] (θ : ℤ → Ω → Ω)
    (Φ : ℕ → ℕ → Ω → X → X) : Prop :=
  (∀ (ℓ : ℕ) (v : X), StronglyMeasurable (fun p : ℕ × Ω ↦ Φ p.1 ℓ p.2 v)) ∧
    (∀ (ℓ : ℕ) (ω : Ω), Φ 0 ℓ ω = id) ∧
    ∀ (m n ℓ : ℕ) (ω : Ω), Φ (m + n) ℓ ω = Φ m (ℓ + n) (θ (n : ℤ) ω) ∘ Φ n ℓ ω

lemma isNRDS_def {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] (θ : ℤ → Ω → Ω)
    (Φ : ℕ → ℕ → Ω → X → X) :
    IsNRDS θ Φ ↔
      (∀ (ℓ : ℕ) (v : X), StronglyMeasurable (fun p : ℕ × Ω ↦ Φ p.1 ℓ p.2 v)) ∧
        (∀ (ℓ : ℕ) (ω : Ω), Φ 0 ℓ ω = id) ∧
        ∀ (m n ℓ : ℕ) (ω : Ω), Φ (m + n) ℓ ω = Φ m (ℓ + n) (θ (n : ℤ) ω) ∘ Φ n ℓ ω := Iff.rfl

@[simp, grind =]
lemma isNRDS_iff {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] {θ : ℤ → Ω → Ω}
    {Φ : ℕ → ℕ → Ω → X → X} :
    IsNRDS θ Φ ↔
      (∀ (ℓ : ℕ) (v : X), StronglyMeasurable (fun p : ℕ × Ω ↦ Φ p.1 ℓ p.2 v)) ∧
        (∀ (ℓ : ℕ) (ω : Ω), Φ 0 ℓ ω = id) ∧
        ∀ (m n ℓ : ℕ) (ω : Ω), Φ (m + n) ℓ ω = Φ m (ℓ + n) (θ (n : ℤ) ω) ∘ Φ n ℓ ω := Iff.rfl

/-- On a second-countable Borel pseudo-metrizable space `X`, `IsNRDS` is equivalent to literal
`(𝒫(ℕ) ⊗ ℱ, ℬ(X))`-measurability together with the cocycle axioms. -/
theorem isNRDS_iff_measurable {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {θ : ℤ → Ω → Ω} {Φ : ℕ → ℕ → Ω → X → X} :
    IsNRDS θ Φ ↔
      (∀ (ℓ : ℕ) (v : X), Measurable (fun p : ℕ × Ω ↦ Φ p.1 ℓ p.2 v)) ∧
        (∀ (ℓ : ℕ) (ω : Ω), Φ 0 ℓ ω = id) ∧
        ∀ (m n ℓ : ℕ) (ω : Ω), Φ (m + n) ℓ ω = Φ m (ℓ + n) (θ (n : ℤ) ω) ∘ Φ n ℓ ω := by
  simp only [isNRDS_iff, stronglyMeasurable_iff_measurable]

/-- A measurable linear NRDS on a normed space `X` over `θ`: a family `Φ : ℕ → ℕ → Ω → (X →L[𝕜] X)`
that is strongly measurable in `(n, ω)` for each `ℓ : ℕ` and `v : X` and forms a linear operator
cocycle over `skewShift θ`. -/
def IsLinearNRDS {𝕜 Ω X : Type*} [NormedField 𝕜] [MeasurableSpace Ω] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (θ : ℤ → Ω → Ω) (Φ : ℕ → ℕ → Ω → (X →L[𝕜] X)) : Prop :=
  (∀ (ℓ : ℕ) (v : X), StronglyMeasurable (fun p : ℕ × Ω ↦ Φ p.1 ℓ p.2 v)) ∧
    (∀ (ℓ : ℕ) (ω : Ω), Φ 0 ℓ ω = ContinuousLinearMap.id 𝕜 X) ∧
    ∀ (m n ℓ : ℕ) (ω : Ω), Φ (m + n) ℓ ω = (Φ m (ℓ + n) (θ (n : ℤ) ω)).comp (Φ n ℓ ω)

lemma isLinearNRDS_def {𝕜 Ω X : Type*} [NormedField 𝕜] [MeasurableSpace Ω] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (θ : ℤ → Ω → Ω) (Φ : ℕ → ℕ → Ω → (X →L[𝕜] X)) :
    IsLinearNRDS θ Φ ↔
      (∀ (ℓ : ℕ) (v : X), StronglyMeasurable (fun p : ℕ × Ω ↦ Φ p.1 ℓ p.2 v)) ∧
        (∀ (ℓ : ℕ) (ω : Ω), Φ 0 ℓ ω = ContinuousLinearMap.id 𝕜 X) ∧
        ∀ (m n ℓ : ℕ) (ω : Ω), Φ (m + n) ℓ ω = (Φ m (ℓ + n) (θ (n : ℤ) ω)).comp (Φ n ℓ ω) :=
  Iff.rfl

@[simp, grind =]
lemma isLinearNRDS_iff {𝕜 Ω X : Type*} [NormedField 𝕜] [MeasurableSpace Ω] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {θ : ℤ → Ω → Ω} {Φ : ℕ → ℕ → Ω → (X →L[𝕜] X)} :
    IsLinearNRDS θ Φ ↔
      (∀ (ℓ : ℕ) (v : X), StronglyMeasurable (fun p : ℕ × Ω ↦ Φ p.1 ℓ p.2 v)) ∧
        (∀ (ℓ : ℕ) (ω : Ω), Φ 0 ℓ ω = ContinuousLinearMap.id 𝕜 X) ∧
        ∀ (m n ℓ : ℕ) (ω : Ω), Φ (m + n) ℓ ω = (Φ m (ℓ + n) (θ (n : ℤ) ω)).comp (Φ n ℓ ω) :=
  Iff.rfl

/-- Every measurable linear NRDS induces a measurable `IsNRDS` upon pointwise vector evaluation. -/
theorem isNRDS_of_isLinearNRDS {𝕜 Ω X : Type*} [NormedField 𝕜] [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {θ : ℤ → Ω → Ω} {Φ : ℕ → ℕ → Ω → (X →L[𝕜] X)}
    (hΦ : IsLinearNRDS θ Φ) : IsNRDS θ (fun n ℓ ω v ↦ Φ n ℓ ω v) :=
  ⟨hΦ.1, fun ℓ ω ↦ by funext v; simp [hΦ.2.1 ℓ ω],
    fun m n ℓ ω ↦ by funext v; simp [hΦ.2.2 m n ℓ ω]⟩

/-- On a second-countable Borel normed space `X`, `IsLinearNRDS` is equivalent to Borel
measurability of `(n, ω) ↦ Φ n ℓ ω v` together with the linear cocycle axioms. -/
theorem isLinearNRDS_iff_measurable {𝕜 Ω X : Type*} [NormedField 𝕜] [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {θ : ℤ → Ω → Ω} {Φ : ℕ → ℕ → Ω → (X →L[𝕜] X)} :
    IsLinearNRDS θ Φ ↔
      (∀ (ℓ : ℕ) (v : X), Measurable (fun p : ℕ × Ω ↦ Φ p.1 ℓ p.2 v)) ∧
        (∀ (ℓ : ℕ) (ω : Ω), Φ 0 ℓ ω = ContinuousLinearMap.id 𝕜 X) ∧
        ∀ (m n ℓ : ℕ) (ω : Ω), Φ (m + n) ℓ ω = (Φ m (ℓ + n) (θ (n : ℤ) ω)).comp (Φ n ℓ ω) := by
  simp only [isLinearNRDS_iff, stronglyMeasurable_iff_measurable]

/-- Pointwise evaluation `a ↦ T a (y a)` of a strongly measurable operator family
`T : α → (X →L[𝕜] Y)` along a strongly measurable trajectory `y : α → X` is strongly measurable on
any normed spaces `X, Y` (without separability assumptions). -/
theorem stronglyMeasurable_clm_apply {α 𝕜 X Y : Type*} [MeasurableSpace α] [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {T : α → (X →L[𝕜] Y)} {y : α → X} (hT : ∀ v : X, StronglyMeasurable (fun a ↦ T a v))
    (hy : StronglyMeasurable y) : StronglyMeasurable (fun a ↦ T a (y a)) :=
  stronglyMeasurable_comp_continuous_right (fun a ↦ (T a).continuous) hT hy

namespace IsLinearNRDS

variable {𝕜 Ω X : Type*} [NormedField 𝕜] [MeasurableSpace Ω] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] {θ : ℤ → Ω → Ω} {Φ : ℕ → ℕ → Ω → (X →L[𝕜] X)}

lemma stronglyMeasurable_prod (hΦ : IsLinearNRDS θ Φ) (ℓ : ℕ) (v : X) :
    StronglyMeasurable (fun p : ℕ × Ω ↦ Φ p.1 ℓ p.2 v) := hΦ.1 ℓ v

lemma stronglyMeasurable_omega (hΦ : IsLinearNRDS θ Φ) (n ℓ : ℕ) (v : X) :
    StronglyMeasurable (fun ω : Ω ↦ Φ n ℓ ω v) :=
  (hΦ.1 ℓ v).comp_measurable (Measurable.prodMk measurable_const measurable_id)

/-- Strong measurability of `a ↦ Φ (fn a) (fℓ a) (fω a) v` for measurable index maps and fixed
`v : X`. -/
theorem stronglyMeasurable_apply {α : Type*} [MeasurableSpace α] (hΦ : IsLinearNRDS θ Φ)
    {fn fℓ : α → ℕ} {fω : α → Ω} (hn : Measurable fn) (hℓ : Measurable fℓ) (hω : Measurable fω)
    (v : X) : StronglyMeasurable (fun a ↦ Φ (fn a) (fℓ a) (fω a) v) := by
  classical
  have hcur : ∀ k : ℕ, StronglyMeasurable (fun a ↦ Φ (fn a) k (fω a) v) := fun k ↦
    (hΦ.1 k v).comp_measurable (Measurable.prodMk hn hω)
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun M a ↦ ∑ k ∈ Finset.range M,
      (fℓ ⁻¹' {k}).indicator (fun a' ↦ Φ (fn a') k (fω a') v) a) ?_ ?_
  · intro M
    have heq : (fun a ↦ ∑ k ∈ Finset.range M,
        (fℓ ⁻¹' {k}).indicator (fun a' ↦ Φ (fn a') k (fω a') v) a) =
        ∑ k ∈ Finset.range M, (fℓ ⁻¹' {k}).indicator (fun a' ↦ Φ (fn a') k (fω a') v) := by
      ext a; simp [Finset.sum_apply]
    rw [heq]
    exact Finset.stronglyMeasurable_sum (Finset.range M) fun k _ ↦
      (hcur k).indicator (hℓ (measurableSet_singleton k))
  · rw [tendsto_pi_nhds]
    intro a
    refine tendsto_atTop_of_eventually_const (i₀ := fℓ a + 1) fun M hM ↦ ?_
    rw [Finset.sum_eq_single (fℓ a)]
    · simp
    · intro k _ hk
      exact Set.indicator_of_notMem (by simpa [eq_comm] using hk) _
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hM)).elim

/-- Strong measurability of `a ↦ Φ (fn a) (fℓ a) (fω a) (y a)` along a strongly measurable
trajectory `y : α → X`. -/
theorem stronglyMeasurable_comp_apply {α : Type*} [MeasurableSpace α] (hΦ : IsLinearNRDS θ Φ)
    {fn fℓ : α → ℕ} {fω : α → Ω} {y : α → X} (hn : Measurable fn) (hℓ : Measurable fℓ)
    (hω : Measurable fω) (hy : StronglyMeasurable y) :
    StronglyMeasurable (fun a ↦ Φ (fn a) (fℓ a) (fω a) (y a)) :=
  stronglyMeasurable_clm_apply (fun v ↦ hΦ.stronglyMeasurable_apply hn hℓ hω v) hy

lemma zero_eq_id (hΦ : IsLinearNRDS θ Φ) (ℓ : ℕ) (ω : Ω) :
    Φ 0 ℓ ω = ContinuousLinearMap.id 𝕜 X := hΦ.2.1 ℓ ω

lemma zero_apply (hΦ : IsLinearNRDS θ Φ) (ℓ : ℕ) (ω : Ω) (v : X) : Φ 0 ℓ ω v = v := by
  simp [hΦ.zero_eq_id ℓ ω]

lemma add_eq_comp (hΦ : IsLinearNRDS θ Φ) (m n ℓ : ℕ) (ω : Ω) :
    Φ (m + n) ℓ ω = (Φ m (ℓ + n) (θ (n : ℤ) ω)).comp (Φ n ℓ ω) := hΦ.2.2 m n ℓ ω

lemma add_apply (hΦ : IsLinearNRDS θ Φ) (m n ℓ : ℕ) (ω : Ω) (v : X) :
    Φ (m + n) ℓ ω v = Φ m (ℓ + n) (θ (n : ℤ) ω) (Φ n ℓ ω v) :=
  DFunLike.congr_fun (hΦ.add_eq_comp m n ℓ ω) v

lemma succ_eq_comp (hΦ : IsLinearNRDS θ Φ) (n ℓ : ℕ) (ω : Ω) :
    Φ (n + 1) ℓ ω = (Φ 1 (ℓ + n) (θ (n : ℤ) ω)).comp (Φ n ℓ ω) := by
  rw [Nat.add_comm n 1, hΦ.add_eq_comp 1 n ℓ ω]

lemma succ_apply (hΦ : IsLinearNRDS θ Φ) (n ℓ : ℕ) (ω : Ω) (v : X) :
    Φ (n + 1) ℓ ω v = Φ 1 (ℓ + n) (θ (n : ℤ) ω) (Φ n ℓ ω v) :=
  DFunLike.congr_fun (hΦ.succ_eq_comp n ℓ ω) v

end IsLinearNRDS

end NRDS

/-! ### Random norms and subspace-separation projection norm bound -/

section RandomNorm

/-- Predicate characterizing a random norm `f : ℕ → Ω → X → ℝ` on a `𝕜`-normed space `X` over
`(Ω, ℱ)`: each `f ℓ ω` is a `𝕜`-norm on `X` equivalent to `‖·‖`, and `(ℓ, ω) ↦ f ℓ ω v` is
measurable for each fixed `v : X`. -/
def IsRandomNorm (𝕜 : Type*) {Ω X : Type*} [NormedField 𝕜] [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (f : ℕ → Ω → X → ℝ) : Prop :=
  (∀ (ℓ : ℕ) (ω : Ω) (v : X), 0 ≤ f ℓ ω v) ∧
    (∀ (ℓ : ℕ) (ω : Ω) (u v : X), f ℓ ω (u + v) ≤ f ℓ ω u + f ℓ ω v) ∧
    (∀ (ℓ : ℕ) (ω : Ω) (a : 𝕜) (v : X), f ℓ ω (a • v) = ‖a‖ * f ℓ ω v) ∧
    (∀ (ℓ : ℕ) (ω : Ω),
      ∃ c > 0, ∃ C > 0, ∀ v : X, c * ‖v‖ ≤ f ℓ ω v ∧ f ℓ ω v ≤ C * ‖v‖) ∧
    ∀ v : X, Measurable (fun p : ℕ × Ω ↦ f p.1 p.2 v)

lemma isRandomNorm_def (𝕜 : Type*) {Ω X : Type*} [NormedField 𝕜] [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (f : ℕ → Ω → X → ℝ) :
    IsRandomNorm 𝕜 f ↔
      (∀ (ℓ : ℕ) (ω : Ω) (v : X), 0 ≤ f ℓ ω v) ∧
        (∀ (ℓ : ℕ) (ω : Ω) (u v : X), f ℓ ω (u + v) ≤ f ℓ ω u + f ℓ ω v) ∧
        (∀ (ℓ : ℕ) (ω : Ω) (a : 𝕜) (v : X), f ℓ ω (a • v) = ‖a‖ * f ℓ ω v) ∧
        (∀ (ℓ : ℕ) (ω : Ω),
          ∃ c > 0, ∃ C > 0, ∀ v : X, c * ‖v‖ ≤ f ℓ ω v ∧ f ℓ ω v ≤ C * ‖v‖) ∧
        ∀ v : X, Measurable (fun p : ℕ × Ω ↦ f p.1 p.2 v) := Iff.rfl

@[simp, grind =]
lemma isRandomNorm_iff {𝕜 Ω X : Type*} [NormedField 𝕜] [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {f : ℕ → Ω → X → ℝ} :
    IsRandomNorm 𝕜 f ↔
      (∀ (ℓ : ℕ) (ω : Ω) (v : X), 0 ≤ f ℓ ω v) ∧
        (∀ (ℓ : ℕ) (ω : Ω) (u v : X), f ℓ ω (u + v) ≤ f ℓ ω u + f ℓ ω v) ∧
        (∀ (ℓ : ℕ) (ω : Ω) (a : 𝕜) (v : X), f ℓ ω (a • v) = ‖a‖ * f ℓ ω v) ∧
        (∀ (ℓ : ℕ) (ω : Ω),
          ∃ c > 0, ∃ C > 0, ∀ v : X, c * ‖v‖ ≤ f ℓ ω v ∧ f ℓ ω v ≤ C * ‖v‖) ∧
        ∀ v : X, Measurable (fun p : ℕ × Ω ↦ f p.1 p.2 v) := Iff.rfl

private lemma continuous_of_norm_axioms {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {g : X → ℝ} (hadd : ∀ u v : X, g (u + v) ≤ g u + g v)
    (hsmul : ∀ (a : 𝕜) (v : X), g (a • v) = ‖a‖ * g v)
    (hequiv : ∃ c > 0, ∃ C > 0, ∀ v : X, c * ‖v‖ ≤ g v ∧ g v ≤ C * ‖v‖) : Continuous g := by
  obtain ⟨_, _, C, hC, hbounds⟩ := hequiv
  have hneg : ∀ v : X, g (-v) = g v := fun v ↦ by
    rw [← neg_one_smul 𝕜 v, hsmul, norm_neg, norm_one, one_mul]
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε / C, div_pos hε hC, fun y hy ↦ ?_⟩
  have habs : |g y - g x| ≤ g (y - x) := by
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have h1 := hadd (y - x) x; rw [sub_add_cancel] at h1; linarith
    · have h1 := hadd (x - y) y; rw [sub_add_cancel, ← neg_sub y x, hneg] at h1; linarith
  rw [Real.dist_eq]
  exact habs.trans_lt (((hbounds (y - x)).2).trans_lt
    (dist_eq_norm y x ▸ (mul_lt_mul_of_pos_left hy hC).trans_eq (mul_div_cancel₀ ε hC.ne')))

/-- On a second-countable Borel normed space `X`, pointwise measurability of `(ℓ, ω) ↦ f ℓ ω v` in
`IsRandomNorm` is equivalent to joint measurability of `((ℓ, ω), v) ↦ f ℓ ω v` on `(ℕ × Ω) × X`. -/
theorem isRandomNorm_iff_jointlyMeasurable {𝕜 Ω X : Type*} [NormedField 𝕜] [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {f : ℕ → Ω → X → ℝ} :
    IsRandomNorm 𝕜 f ↔
      (∀ (ℓ : ℕ) (ω : Ω) (v : X), 0 ≤ f ℓ ω v) ∧
        (∀ (ℓ : ℕ) (ω : Ω) (u v : X), f ℓ ω (u + v) ≤ f ℓ ω u + f ℓ ω v) ∧
        (∀ (ℓ : ℕ) (ω : Ω) (a : 𝕜) (v : X), f ℓ ω (a • v) = ‖a‖ * f ℓ ω v) ∧
        (∀ (ℓ : ℕ) (ω : Ω),
          ∃ c > 0, ∃ C > 0, ∀ v : X, c * ‖v‖ ≤ f ℓ ω v ∧ f ℓ ω v ≤ C * ‖v‖) ∧
        Measurable fun p : (ℕ × Ω) × X ↦ f p.1.1 p.1.2 p.2 := by
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, ?_⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, fun v ↦
      h5.comp (Measurable.prodMk measurable_id measurable_const)⟩⟩
  exact (measurable_uncurry_of_continuous_of_measurable
    (fun p ↦ continuous_of_norm_axioms (h2 p.1 p.2) (h3 p.1 p.2) (h4 p.1 p.2)) h5).comp
    measurable_swap

/-- A bundled random norm on a `𝕜`-normed space `X` over `(Ω, ℱ)`. -/
@[ext]
structure RandomNorm (𝕜 Ω X : Type*) [NormedField 𝕜] [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] where
  /-- Underlying norm functional `(ℓ, ω, v) ↦ ‖v‖_{(ℓ, ω)}`. -/
  toFun : ℕ → Ω → X → ℝ
  /-- Proof that `toFun` satisfies `IsRandomNorm 𝕜`. -/
  isRandomNorm' : IsRandomNorm 𝕜 toFun

namespace RandomNorm

section General

variable {𝕜 Ω X : Type*} [NormedField 𝕜] [MeasurableSpace Ω] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- Coercion of a `RandomNorm` to a function `ℕ → Ω → X → ℝ`. -/
instance instCoeFun : CoeFun (RandomNorm 𝕜 Ω X) (fun _ ↦ ℕ → Ω → X → ℝ) where
  coe := RandomNorm.toFun

theorem mk_apply (f : ℕ → Ω → X → ℝ) (hf : IsRandomNorm 𝕜 f) (ℓ : ℕ) (ω : Ω) (v : X) :
    (⟨f, hf⟩ : RandomNorm 𝕜 Ω X) ℓ ω v = f ℓ ω v := by
  rfl

lemma isRandomNorm (N : RandomNorm 𝕜 Ω X) : IsRandomNorm 𝕜 N.toFun := N.isRandomNorm'

lemma nonneg (N : RandomNorm 𝕜 Ω X) (ℓ : ℕ) (ω : Ω) (v : X) : 0 ≤ N ℓ ω v :=
  N.isRandomNorm'.1 ℓ ω v

lemma add_le (N : RandomNorm 𝕜 Ω X) (ℓ : ℕ) (ω : Ω) (u v : X) :
    N ℓ ω (u + v) ≤ N ℓ ω u + N ℓ ω v :=
  N.isRandomNorm'.2.1 ℓ ω u v

@[simp, grind =]
lemma map_smul (N : RandomNorm 𝕜 Ω X) (ℓ : ℕ) (ω : Ω) (a : 𝕜) (v : X) :
    N ℓ ω (a • v) = ‖a‖ * N ℓ ω v :=
  N.isRandomNorm'.2.2.1 ℓ ω a v

lemma equiv_bounds (N : RandomNorm 𝕜 Ω X) (ℓ : ℕ) (ω : Ω) :
    ∃ c > 0, ∃ C > 0, ∀ v : X, c * ‖v‖ ≤ N ℓ ω v ∧ N ℓ ω v ≤ C * ‖v‖ :=
  N.isRandomNorm'.2.2.2.1 ℓ ω

lemma measurable_prod (N : RandomNorm 𝕜 Ω X) (v : X) :
    Measurable (fun p : ℕ × Ω ↦ N p.1 p.2 v) :=
  N.isRandomNorm'.2.2.2.2 v

lemma measurable_omega (N : RandomNorm 𝕜 Ω X) (ℓ : ℕ) (v : X) :
    Measurable (fun ω : Ω ↦ N ℓ ω v) :=
  (N.measurable_prod v).comp (Measurable.prodMk measurable_const measurable_id)

@[simp, grind =]
lemma norm_zero (N : RandomNorm 𝕜 Ω X) (ℓ : ℕ) (ω : Ω) : N ℓ ω 0 = 0 := by
  simpa using N.map_smul ℓ ω 0 (0 : X)

@[simp, grind =]
lemma norm_neg (N : RandomNorm 𝕜 Ω X) (ℓ : ℕ) (ω : Ω) (v : X) :
    N ℓ ω (-v) = N ℓ ω v := by
  rw [← neg_one_smul 𝕜 v, N.map_smul, _root_.norm_neg, norm_one, one_mul]

lemma sub_le (N : RandomNorm 𝕜 Ω X) (ℓ : ℕ) (ω : Ω) (u v : X) :
    N ℓ ω (u - v) ≤ N ℓ ω u + N ℓ ω v := by
  rw [sub_eq_add_neg, ← N.norm_neg ℓ ω v]; exact N.add_le ℓ ω u (-v)

lemma norm_sub_rev (N : RandomNorm 𝕜 Ω X) (ℓ : ℕ) (ω : Ω) (u v : X) :
    N ℓ ω (u - v) = N ℓ ω (v - u) := by
  rw [← neg_sub, N.norm_neg]

/-- Reverse triangle inequality `|N ℓ ω u - N ℓ ω v| ≤ N ℓ ω (u - v)` for a random norm. -/
theorem abs_sub_le (N : RandomNorm 𝕜 Ω X) (ℓ : ℕ) (ω : Ω) (u v : X) :
    |N ℓ ω u - N ℓ ω v| ≤ N ℓ ω (u - v) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := N.add_le ℓ ω (u - v) v; rw [sub_add_cancel] at h; linarith
  · have h := N.add_le ℓ ω (v - u) u; rw [sub_add_cancel, N.norm_sub_rev ℓ ω v u] at h; linarith

@[simp, grind =]
lemma eq_zero_iff (N : RandomNorm 𝕜 Ω X) (ℓ : ℕ) (ω : Ω) (v : X) : N ℓ ω v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ by rw [hv, N.norm_zero]⟩
  obtain ⟨c, hc, _, _, hbounds⟩ := N.equiv_bounds ℓ ω
  exact norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right (h0 ▸ (hbounds v).1) hc) (norm_nonneg v))

lemma pos_iff_ne_zero (N : RandomNorm 𝕜 Ω X) (ℓ : ℕ) (ω : Ω) (v : X) : 0 < N ℓ ω v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (N.nonneg ℓ ω v), ne_comm]
  exact not_congr (N.eq_zero_iff ℓ ω v)

/-- Finite-sum triangle inequality for a random norm. -/
lemma sum_le {ι : Type*} (N : RandomNorm 𝕜 Ω X) (ℓ : ℕ) (ω : Ω) (s : Finset ι) (f : ι → X) :
    N ℓ ω (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N ℓ ω (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (N.add_le ℓ ω (f a) _).trans (add_le_add_right ih _)

/-- Pointwise continuity of `v ↦ N ℓ ω v` for each `(ℓ, ω) ∈ ℕ × Ω`. -/
theorem continuous_apply (N : RandomNorm 𝕜 Ω X) (ℓ : ℕ) (ω : Ω) : Continuous (N ℓ ω) :=
  continuous_of_norm_axioms (N.add_le ℓ ω) (N.map_smul ℓ ω) (N.equiv_bounds ℓ ω)

/-- Measurability of `a ↦ N (fℓ a) (fω a) (y a)` along measurable index maps and a strongly
measurable trajectory `y : α → X` on any normed space `X`. -/
theorem measurable_apply {α : Type*} [MeasurableSpace α] (N : RandomNorm 𝕜 Ω X)
    {fℓ : α → ℕ} {fω : α → Ω} {y : α → X} (hℓ : Measurable fℓ) (hω : Measurable fω)
    (hy : StronglyMeasurable y) : Measurable (fun a ↦ N (fℓ a) (fω a) (y a)) := by
  refine StronglyMeasurable.measurable ?_
  exact stronglyMeasurable_comp_continuous_right
    (fun a ↦ N.continuous_apply (fℓ a) (fω a))
    (fun v ↦ ((N.measurable_prod v).comp (Measurable.prodMk hℓ hω)).stronglyMeasurable) hy

end General

/-- The constant random norm `(ℓ, ω, v) ↦ ‖v‖` induced by the ambient norm on `X`. -/
def ofBaseNorm (𝕜 Ω X : Type*) [NormedField 𝕜] [MeasurableSpace Ω] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : RandomNorm 𝕜 Ω X :=
  ⟨fun _ _ v ↦ ‖v‖,
    fun _ _ v ↦ norm_nonneg v,
    fun _ _ u v ↦ norm_add_le u v,
    fun _ _ a v ↦ norm_smul a v,
    fun _ _ ↦ ⟨1, zero_lt_one, 1, zero_lt_one, fun v ↦ ⟨by simp, by simp⟩⟩,
    fun _ ↦ measurable_const⟩

theorem ofBaseNorm_def (𝕜 Ω X : Type*) [NormedField 𝕜] [MeasurableSpace Ω] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    (ofBaseNorm 𝕜 Ω X).toFun = fun _ _ v ↦ ‖v‖ := by
  rfl

@[simp, grind =]
theorem ofBaseNorm_apply {𝕜 Ω X : Type*} [NormedField 𝕜] [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (ℓ : ℕ) (ω : Ω) (v : X) :
    ofBaseNorm 𝕜 Ω X ℓ ω v = ‖v‖ := by
  rfl

end RandomNorm

/-- Minh--R\"abinger--Schnaubelt projection norm bound: if `P : X →ₗ[ℝ] X` is a linear projection
with range contained in `V` and kernel contained in `Z`, and every unit pair `u ∈ V`, `z ∈ Z`
with respect to a random norm `N ℓ ω` satisfies `N ℓ ω (u + z) ≥ c > 0`, then
`N ℓ ω (P v) ≤ max 1 (2 / c) * N ℓ ω v` for all `v : X`. -/
theorem norm_proj_le_two_div_sep {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (N : RandomNorm ℝ Ω X) (ℓ : ℕ) (ω : Ω) {V Z : Submodule ℝ X}
    {P : X →ₗ[ℝ] X} (hPV : ∀ v : X, P v ∈ V) (hQZ : ∀ v : X, v - P v ∈ Z)
    {c : ℝ} (hc : 0 < c)
    (hsep : ∀ u ∈ V, ∀ z ∈ Z, N ℓ ω u = 1 → N ℓ ω z = 1 → c ≤ N ℓ ω (u + z)) (v : X) :
    N ℓ ω (P v) ≤ max 1 (2 / c) * N ℓ ω v := by
  set u₀ := P v
  set z₀ := v - P v
  by_cases hu₀ : u₀ = 0
  · rw [hu₀, N.norm_zero]
    exact mul_nonneg (le_max_of_le_left zero_le_one) (N.nonneg ℓ ω v)
  by_cases hz₀ : z₀ = 0
  · have hv : u₀ = v := (sub_eq_zero.mp hz₀).symm
    rw [hv]
    exact le_mul_of_one_le_left (N.nonneg ℓ ω v) (le_max_left 1 (2 / c))
  have hα : 0 < N ℓ ω u₀ := (N.pos_iff_ne_zero ℓ ω u₀).mpr hu₀
  have hβ : 0 < N ℓ ω z₀ := (N.pos_iff_ne_zero ℓ ω z₀).mpr hz₀
  set α := N ℓ ω u₀
  set β := N ℓ ω z₀
  let uhat := α⁻¹ • u₀
  let zhat := β⁻¹ • z₀
  have huhat_mem : uhat ∈ V := V.smul_mem α⁻¹ (hPV v)
  have hzhat_mem : zhat ∈ Z := Z.smul_mem β⁻¹ (hQZ v)
  have huhat_norm : N ℓ ω uhat = 1 := by
    rw [N.map_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα), inv_mul_cancel₀ hα.ne']
  have hzhat_norm : N ℓ ω zhat = 1 := by
    rw [N.map_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ), inv_mul_cancel₀ hβ.ne']
  have hsep_app : c ≤ N ℓ ω (uhat + zhat) :=
    hsep uhat huhat_mem zhat hzhat_mem huhat_norm hzhat_norm
  have hid : α • (uhat + zhat) = v + ((α - β) / β) • z₀ := by
    dsimp [uhat, zhat, u₀, z₀]
    rw [smul_add, smul_smul, mul_inv_cancel₀ hα.ne', one_smul, smul_smul,
      sub_div, div_self hβ.ne', sub_smul, one_smul, div_eq_mul_inv]
    abel
  have htri : α * c ≤ N ℓ ω v + |α - β| := by
    calc α * c ≤ α * N ℓ ω (uhat + zhat) := mul_le_mul_of_nonneg_left hsep_app hα.le
      _ = N ℓ ω (α • (uhat + zhat)) := by rw [N.map_smul, Real.norm_eq_abs, abs_of_pos hα]
      _ = N ℓ ω (v + ((α - β) / β) • z₀) := by rw [hid]
      _ ≤ N ℓ ω v + N ℓ ω (((α - β) / β) • z₀) := N.add_le ℓ ω _ _
      _ = N ℓ ω v + |α - β| := by
        rw [N.map_smul, Real.norm_eq_abs, abs_div, abs_of_pos hβ, div_mul_cancel₀ _ hβ.ne']
  have hrev : |α - β| ≤ N ℓ ω v := by
    have h1 : β = N ℓ ω (-z₀) := (N.norm_neg ℓ ω z₀).symm
    have h2 : u₀ - (-z₀) = v := by dsimp [u₀, z₀]; abel
    calc |α - β| = |N ℓ ω u₀ - N ℓ ω (-z₀)| := by rw [← h1]
      _ ≤ N ℓ ω (u₀ - (-z₀)) := N.abs_sub_le ℓ ω u₀ (-z₀)
      _ = N ℓ ω v := by rw [h2]
  have hα_le : α ≤ (2 / c) * N ℓ ω v := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  exact hα_le.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (2 / c)) (N.nonneg ℓ ω v))

end RandomNorm

end Dynamics
