/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Papers.arxiv_2411_11610.CBF

import Mathlib.Tactic

/-!
# Asymptotic stability and input-to-state stability of sets

Stability notions of `arXiv:2411.11610v2` for a compact set `𝒮` within a compact set `𝒟`, and the
two results which the paper cites: safe inputs render the safe set asymptotically stable, and an
input-to-state stability (ISS) CBF implies ISS.  Both are proved here from the scalar estimate
`exists_iss_bound`.

## Main declarations

* `IsAsymptoticallyStable`: Definition 3.
* `IsCBFWith.isAsymptoticallyStable`: Theorem 1.
* `IsRobustlyInvariant`: Definition 5.
* `IsISS`: Definition 6.
* `IsISSCBF`: Definition 7.
* `IsISSCBF.isISS`: Lemma 3.
-/

public section

open Set Filter Topology Metric

namespace Papers.arxiv_2411_11610

/-! ### Asymptotic stability -/

section Asymptotic
variable {X U W : Type*} [MetricSpace X]

/-- **Definition 3**: `𝒮` is an asymptotically stable set in `𝒟` for the system `x(k+1) = g(x(k))`.
The convergence `x(k) → 𝒮` is convergence of the distance `‖x(k)‖_𝒮` to `0`. -/
structure IsAsymptoticallyStable (g : X → X) (S D : Set X) : Prop where
  /-- `𝒮` is compact. -/
  isCompact_set : IsCompact S
  /-- `𝒟` is compact. -/
  isCompact_domain : IsCompact D
  /-- `𝒮` is non-empty, and so is `𝒟`. -/
  nonempty : S.Nonempty
  /-- `𝒮 ⊆ 𝒟`. -/
  subset : S ⊆ D
  /-- `𝒮` is positively invariant. -/
  mapsTo_set : MapsTo g S S
  /-- `𝒟` is positively invariant. -/
  mapsTo_domain : MapsTo g D D
  /-- Stability. -/
  stable : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ D, infDist x S < δ → ∀ k, infDist (g^[k] x) S < ε
  /-- Attractivity. -/
  attractive : ∃ δ > 0, ∀ x ∈ D, infDist x S < δ →
    Tendsto (fun k ↦ infDist (g^[k] x) S) atTop (𝓝 0)

variable [TopologicalSpace U] [TopologicalSpace W] [Zero W] {sys : ControlSystem X U W}
  {h Δh : X → ℝ} {D : Set X}

/-- **Theorem 1** (Wabersich and Zeilinger): let `h` be a CBF according to Definition 1 and let `κ`
be a feedback which selects safe inputs.  If `𝒟` is forward invariant for the closed loop, then the
safe set is forward invariant and asymptotically stable in `𝒟`.  Moreover, the state converges to
the safe set from all of `𝒟`. -/
theorem IsCBFWith.isAsymptoticallyStable (H : IsCBFWith sys h Δh D) {κ : X → U}
    (hκ : ∀ x ∈ D, κ x ∈ safeInputs sys h Δh D x) (hD : MapsTo (fun x ↦ sys.nom x (κ x)) D D) :
    IsAsymptoticallyStable (fun x ↦ sys.nom x (κ x)) (safeSet h D) D ∧
      ∀ x ∈ D, Tendsto (fun k ↦ infDist ((fun x ↦ sys.nom x (κ x))^[k] x) (safeSet h D)) atTop
        (𝓝 0) := by
  set g : X → X := fun x ↦ sys.nom x (κ x) with hg
  obtain ⟨α₁, α₂, α₃, h₁, h₂, h₃, hall⟩ := H.exists_comparison
  obtain ⟨R, hR⟩ := exists_infDist_le (safeSet h D) H.isCompact_domain
  obtain ⟨β, γ, hβ, hγ, hiss⟩ := exists_iss_bound h₁ h₂ h₃ R
  have hmem : ∀ x ∈ D, ∀ k, g^[k] x ∈ D := fun x hx k ↦ (hD.iterate k) hx
  have hbound : ∀ x ∈ D, ∀ k, infDist (g^[k] x) (safeSet h D) ≤
      β (infDist x (safeSet h D)) k := fun x hx k ↦ by
    have := hiss (fun k ↦ infDist (g^[k] x) (safeSet h D)) (fun k ↦ max 0 (h (g^[k] x))) 0 k le_rfl
      (fun j _ ↦ ⟨infDist_nonneg, hR _ (hmem x hx j), (hall _ (hmem x hx j)).1,
        (hall _ (hmem x hx j)).2.1⟩) fun j _ ↦ by
          have h4 := (hall _ (hmem x hx j)).2.2.2.2 _ (hκ _ (hmem x hx j))
          rw [add_zero, Function.iterate_succ_apply']
          exact h4
    rwa [hγ.map_zero, add_zero] at this
  have hlim : ∀ x ∈ D, Tendsto (fun k ↦ infDist (g^[k] x) (safeSet h D)) atTop (𝓝 0) :=
    fun x hx ↦ squeeze_zero (fun _ ↦ infDist_nonneg) (hbound x hx) (hβ.tendsto _ infDist_nonneg)
  refine ⟨⟨H.isCompact_safeSet, H.isCompact_domain, H.nonempty_safeSet, fun x hx ↦ hx.1,
    fun x hx ↦ ⟨hD hx.1, (hκ x hx.1).2.2 hx⟩, hD, fun ε hε ↦ ?_,
    ⟨1, one_pos, fun x hx _ ↦ hlim x hx⟩⟩, hlim⟩
  obtain ⟨δ, hδ, hsmall⟩ := (hβ.isClassK 0).exists_le hε
  exact ⟨δ, hδ, fun x hx hxδ k ↦ ((hbound x hx k).trans
    (hβ.antitone _ infDist_nonneg (Nat.zero_le k))).trans_lt (hsmall _ infDist_nonneg hxδ.le)⟩

end Asymptotic

/-! ### Input-to-state stability -/

section ISS
variable {X W : Type*} [MetricSpace X] [NormedAddCommGroup W]

/-- **Definition 5**: `𝒜` is robustly positively invariant for `x(k+1) ∈ F(x(k), w(k))` with
disturbances in `𝒲`. -/
@[expose] def IsRobustlyInvariant (F : X → W → Set X) (Ws : Set W) (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ w ∈ Ws, F x w ⊆ A

/-- **Definition 6**: `x(k+1) ∈ F(x(k), w(k))` with disturbances in `𝒲` is input-to-state stable in
`𝒟` with respect to `𝒮`.  The norm `‖𝐰_i‖` of `(w(0), …, w(i-1))` is the supremum norm. -/
structure IsISS (F : X → W → Set X) (Ws : Set W) (S D : Set X) : Prop where
  /-- `𝒮` is compact. -/
  isCompact_set : IsCompact S
  /-- `𝒟` is compact. -/
  isCompact_domain : IsCompact D
  /-- `𝒮` is non-empty, and so is `𝒟`. -/
  nonempty : S.Nonempty
  /-- `𝒮 ⊆ 𝒟`. -/
  subset : S ⊆ D
  /-- `𝒮` is `0`-input invariant. -/
  zero_invariant : IsRobustlyInvariant F {0} S
  /-- `𝒟` is robustly positively invariant. -/
  robust_invariant : IsRobustlyInvariant F Ws D
  /-- The ISS estimate. -/
  exists_bound : ∃ β σ, IsClassKL β ∧ IsClassK σ ∧ ∀ (x : ℕ → X) (w : ℕ → W) (i : ℕ), x 0 ∈ D →
    (∀ k < i, w k ∈ Ws ∧ x (k + 1) ∈ F (x k) (w k)) →
      infDist (x i) S ≤ β (infDist (x 0) S) i + σ (⨆ k : Fin i, ‖w k‖)

/-- **Definition 7**: `h : 𝒟 → ℝ` is an ISS-CBF for `x(k+1) ∈ F(x(k), w(k))` with disturbances in
`𝒲`. -/
structure IsISSCBF (F : X → W → Set X) (Ws : Set W) (h : X → ℝ) (S D : Set X) : Prop where
  /-- `𝒮` is compact. -/
  isCompact_set : IsCompact S
  /-- `𝒟` is compact. -/
  isCompact_domain : IsCompact D
  /-- `𝒮` is non-empty, and so is `𝒟`. -/
  nonempty : S.Nonempty
  /-- `𝒮 ⊆ 𝒟`. -/
  subset : S ⊆ D
  /-- `𝒮` is `0`-input invariant. -/
  zero_invariant : IsRobustlyInvariant F {0} S
  /-- `𝒟` is robustly positively invariant. -/
  robust_invariant : IsRobustlyInvariant F Ws D
  /-- The bounds (18a) and the decrease (18b). -/
  exists_bounds : ∃ α₁ α₂ α₃ σ, IsClassK α₁ ∧ IsClassK α₂ ∧ IsClassK α₃ ∧ IsClassK σ ∧
    ∀ x ∈ D, α₁ (infDist x S) ≤ h x ∧ h x ≤ α₂ (infDist x S) ∧
      ∀ w ∈ Ws, ∀ y ∈ F x w, h y - h x ≤ -α₃ (infDist x S) + σ ‖w‖

/-- The norm of a disturbance is at most the supremum norm of the sequence. -/
lemma norm_le_iSup_fin (w : ℕ → W) {i k : ℕ} (hk : k < i) : ‖w k‖ ≤ ⨆ j : Fin i, ‖w j‖ :=
  le_ciSup (f := fun j : Fin i ↦ ‖w j‖) (Set.finite_range _).bddAbove ⟨k, hk⟩

lemma iSup_fin_norm_nonneg (w : ℕ → W) (i : ℕ) : 0 ≤ ⨆ j : Fin i, ‖w j‖ :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

omit [MetricSpace X] [NormedAddCommGroup W] in
/-- Solutions which start in a robustly invariant set remain in it. -/
lemma IsRobustlyInvariant.mem {F : X → W → Set X} {Ws : Set W} {A : Set X}
    (hA : IsRobustlyInvariant F Ws A) {x : ℕ → X} {w : ℕ → W} {i : ℕ} (h0 : x 0 ∈ A)
    (hx : ∀ k < i, w k ∈ Ws ∧ x (k + 1) ∈ F (x k) (w k)) : ∀ k ≤ i, x k ∈ A := by
  intro k
  induction k with
  | zero => exact fun _ ↦ h0
  | succ k ih => exact fun hk ↦ hA _ (ih (by lia)) _ (hx k (by lia)).1 (hx k (by lia)).2

/-- **Lemma 3** (Jiang and Wang): a system with an ISS-CBF is ISS.  Neither continuity of the
dynamics nor continuity of the ISS-CBF is needed. -/
theorem IsISSCBF.isISS {F : X → W → Set X} {Ws : Set W} {h : X → ℝ} {S D : Set X}
    (H : IsISSCBF F Ws h S D) : IsISS F Ws S D := by
  obtain ⟨α₁, α₂, α₃, σ, h₁, h₂, h₃, hσ, hall⟩ := H.exists_bounds
  obtain ⟨R, hR⟩ := exists_infDist_le S H.isCompact_domain
  obtain ⟨β, γ, hβ, hγ, hiss⟩ := exists_iss_bound h₁ h₂ h₃ R
  refine ⟨H.isCompact_set, H.isCompact_domain, H.nonempty, H.subset, H.zero_invariant,
    H.robust_invariant, β, fun s ↦ γ (σ s), hβ, hγ.comp hσ, fun x w i h0 hx ↦ ?_⟩
  have hmem := H.robust_invariant.mem h0 hx
  refine hiss (fun k ↦ infDist (x k) S) (fun k ↦ h (x k)) _ i
    (hσ.nonneg (iSup_fin_norm_nonneg w i)) (fun k hk ↦ ⟨infDist_nonneg, hR _ (hmem k hk),
      (hall _ (hmem k hk)).1, (hall _ (hmem k hk)).2.1⟩) fun k hk ↦ ?_
  have h4 := (hall _ (hmem k hk.le)).2.2 _ (hx k hk).1 _ (hx k hk).2
  have h5 := hσ.mono (norm_nonneg _) (norm_le_iSup_fin w hk)
  linarith

end ISS

end Papers.arxiv_2411_11610
