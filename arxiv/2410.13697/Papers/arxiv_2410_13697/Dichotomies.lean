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

public import Papers.arxiv_2410_13697.Prerequisites.Dynamics.NonautonomousDichotomy.RandomCocycle
public import Papers.arxiv_2410_13697.GrowthRates

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Linear Nonautonomous Random Dynamical Systems and $\mu$-Dichotomies

Formalizes Section 2 of `arXiv:2410.13697`: unstable kernel restrictions and their bounded inverse
operators $\Phi(-n, \ell + n, \theta^n \omega) Q_{\Theta^n(\ell, \omega)}$, $\mu$-dichotomies with
respect to a random norm $\mathcal{N}$, shifted backward-estimate equivalence, bounded growth with
respect to $\mathcal{N}$, and exponential, polynomial, and shifted logarithmic specializations,
proved under standard Lean axioms. Non-invertible Remark 1 and prescribed-rate Example 2.4
cocycles are formalized in `Papers.arxiv_2410_13697.DichotomyExamples`.

## Main declarations

- `Papers.arxiv_2410_13697.IsUnstableBijective`, `Papers.arxiv_2410_13697.unstableBackOp`,
  `Papers.arxiv_2410_13697.cocycleBack`, `Papers.arxiv_2410_13697.cocycleBackFrom`:
  bijective unstable-kernel restriction predicate and bounded backward operators
  $\Phi(-n, \ell + n, \theta^n \omega) Q_{\Theta^n(\ell, \omega)}$ and
  $\Phi(-n, \ell, \omega) Q_{(\ell, \omega)}$.
- `Papers.arxiv_2410_13697.HasMuDichotomyOn`, `Papers.arxiv_2410_13697.HasMuDichotomy`:
  $\mu$-dichotomies with respect to a random norm $\mathcal{N}$ (`P_1`--`P_5`).
- `Papers.arxiv_2410_13697.HasBoundedGrowthOn`: upper growth estimate with respect to
  $\mathcal{N}$.
- `Papers.arxiv_2410_13697.unstable_est_iff_shifted`: shifted backward-estimate equivalence.
- `Papers.arxiv_2410_13697.exp_muDichotomy_bounds`,
  `Papers.arxiv_2410_13697.poly_muDichotomy_bounds`,
  `Papers.arxiv_2410_13697.log_muDichotomy_bounds`: exponential, polynomial, and shifted
  logarithmic specializations.

## Source correspondence

- `main.tex`, lines 322--360:
  `IsUnstableBijective`, `unstableBackOp`, `cocycleBack`, `HasMuDichotomyOn`, `HasMuDichotomy`.
- `main.tex`, lines 362--368:
  `cocycleBackFrom`, `unstable_est_iff_shifted`.
- `main.tex`, lines 373--414:
  `exp_muDichotomy_bounds`, `poly_muDichotomy_bounds`, `log_muDichotomy_bounds`.

## Formalization Notes

In `main.tex` lines 403--414, the logarithmic example sets $\mu_n = \log(n + 1)$, which vanishes at
$n = 0 \in \mathbb{Z}^+$ and fails the growth-rate axioms; `log_muDichotomy_bounds` uses the
shifted rate $\mu_n = \log(n + 2)$ (`logShiftTwoRate`). See `README.md#formalization-notes`
and `Papers/arxiv_2410_13697/Errata.lean`.
-/

public section

namespace Papers.arxiv_2410_13697

open Filter MeasureTheory Set TopologicalSpace Dynamics

/-! ### Unstable kernel bijectivity and backward continuous linear operator -/

section UnstableBack

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Bijectivity of the restriction of `T : X →L[ℝ] X` from `ker P₁` onto `ker P₂`. -/
def IsUnstableBijective (T P₁ P₂ : X →L[ℝ] X) : Prop :=
  (∀ u : X, P₁ u = 0 → P₂ (T u) = 0) ∧
    (∀ u : X, P₁ u = 0 → T u = 0 → u = 0) ∧
    ∀ w : X, P₂ w = 0 → ∃ u : X, P₁ u = 0 ∧ T u = w

lemma isUnstableBijective_def (T P₁ P₂ : X →L[ℝ] X) :
    IsUnstableBijective T P₁ P₂ ↔
      (∀ u : X, P₁ u = 0 → P₂ (T u) = 0) ∧
        (∀ u : X, P₁ u = 0 → T u = 0 → u = 0) ∧
        ∀ w : X, P₂ w = 0 → ∃ u : X, P₁ u = 0 ∧ T u = w := Iff.rfl

@[simp, grind =]
lemma isUnstableBijective_iff {T P₁ P₂ : X →L[ℝ] X} :
    IsUnstableBijective T P₁ P₂ ↔
      (∀ u : X, P₁ u = 0 → P₂ (T u) = 0) ∧
        (∀ u : X, P₁ u = 0 → T u = 0 → u = 0) ∧
        ∀ w : X, P₂ w = 0 → ∃ u : X, P₁ u = 0 ∧ T u = w := Iff.rfl

lemma isUnstableBijective_id (P : X →L[ℝ] X) :
    IsUnstableBijective (ContinuousLinearMap.id ℝ X) P P :=
  ⟨fun _ hu ↦ hu, fun _ _ hu ↦ hu, fun w hw ↦ ⟨w, hw, rfl⟩⟩

lemma IsUnstableBijective.comp {T₂ T₁ P₁ P₂ P₃ : X →L[ℝ] X}
    (h₂ : IsUnstableBijective T₂ P₂ P₃) (h₁ : IsUnstableBijective T₁ P₁ P₂) :
    IsUnstableBijective (T₂.comp T₁) P₁ P₃ := by
  refine ⟨fun u hu ↦ h₂.1 (T₁ u) (h₁.1 u hu),
    fun u hu h0 ↦ h₁.2.1 u hu (h₂.2.1 (T₁ u) (h₁.1 u hu) h0), fun w hw ↦ ?_⟩
  obtain ⟨v, hv, rfl⟩ := h₂.2.2 w hw
  obtain ⟨u, hu, rfl⟩ := h₁.2.2 v hv
  exact ⟨u, hu, rfl⟩

private lemma exists_ker_cle_of_isUnstableBijective [CompleteSpace X] {T P₁ P₂ : X →L[ℝ] X}
    (hbij : IsUnstableBijective T P₁ P₂) :
    ∃ e : LinearMap.ker (P₁ : X →ₗ[ℝ] X) ≃L[ℝ] LinearMap.ker (P₂ : X →ₗ[ℝ] X),
      ∀ u : LinearMap.ker (P₁ : X →ₗ[ℝ] X), (e u : X) = T u := by
  let K₁ : Submodule ℝ X := LinearMap.ker (P₁ : X →ₗ[ℝ] X)
  let K₂ : Submodule ℝ X := LinearMap.ker (P₂ : X →ₗ[ℝ] X)
  have hK₁ : IsClosed (K₁ : Set X) := P₁.isClosed_ker
  have hK₂ : IsClosed (K₂ : Set X) := P₂.isClosed_ker
  have : CompleteSpace K₁ := hK₁.completeSpace_coe
  have : CompleteSpace K₂ := hK₂.completeSpace_coe
  let f : K₁ →L[ℝ] K₂ := (T.comp K₁.subtypeL).codRestrict K₂ fun u ↦ hbij.1 u.1 u.2
  have hinj : LinearMap.ker (f : K₁ →ₗ[ℝ] K₂) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro u₁ u₂ hEq
    apply Subtype.ext
    have hsub : T (u₁.1 - u₂.1) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congr_arg Subtype.val hEq
    exact sub_eq_zero.mp (hbij.2.1 _ (K₁.sub_mem u₁.2 u₂.2) hsub)
  have hsurj : LinearMap.range (f : K₁ →ₗ[ℝ] K₂) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    obtain ⟨u, hu, hTu⟩ := hbij.2.2 w.1 w.2
    exact ⟨⟨u, hu⟩, Subtype.ext hTu⟩
  exact ⟨ContinuousLinearEquiv.ofBijective f hinj hsurj, fun _ ↦ rfl⟩

/-- Bounded backward operator `(T|_{ker P₁})⁻¹ ∘ (id - P₂) : X →L[ℝ] X` on a Banach space `X`,
defaulting to `0` when `P₂` is not idempotent or `T|_{ker P₁}` is not a topological isomorphism. -/
noncomputable def unstableBackOp (T P₁ P₂ : X →L[ℝ] X) : X →L[ℝ] X := by
  classical
  exact if h : IsIdempotentElem P₂ ∧
      ∃ e : LinearMap.ker (P₁ : X →ₗ[ℝ] X) ≃L[ℝ] LinearMap.ker (P₂ : X →ₗ[ℝ] X),
        ∀ u : LinearMap.ker (P₁ : X →ₗ[ℝ] X), (e u : X) = T u
  then
    let e := Classical.choose h.2
    (LinearMap.ker (P₁ : X →ₗ[ℝ] X)).subtypeL.comp
      (e.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ X - P₂).codRestrict (LinearMap.ker (P₂ : X →ₗ[ℝ] X))
          fun v ↦ by
            change P₂ (v - P₂ v) = 0
            rw [map_sub, sub_eq_zero]
            exact DFunLike.congr_fun h.1.eq v |>.symm))
  else 0

section Complete

variable [CompleteSpace X]

/-- Image of `unstableBackOp T P₁ P₂` lies in `ker P₁`. -/
theorem proj_unstableBackOp {T P₁ P₂ : X →L[ℝ] X} (hP₂ : IsIdempotentElem P₂)
    (hbij : IsUnstableBijective T P₁ P₂) (v : X) :
    P₁ (unstableBackOp T P₁ P₂ v) = 0 := by
  have hex : IsIdempotentElem P₂ ∧
      ∃ e : LinearMap.ker (P₁ : X →ₗ[ℝ] X) ≃L[ℝ] LinearMap.ker (P₂ : X →ₗ[ℝ] X),
        ∀ u : LinearMap.ker (P₁ : X →ₗ[ℝ] X), (e u : X) = T u :=
    ⟨hP₂, exists_ker_cle_of_isUnstableBijective hbij⟩
  simp only [unstableBackOp, hex]
  exact ((Classical.choose hex.2).symm _).2

/-- Forward composition identity `T (unstableBackOp T P₁ P₂ v) = v - P₂ v`. -/
theorem apply_unstableBackOp {T P₁ P₂ : X →L[ℝ] X} (hP₂ : IsIdempotentElem P₂)
    (hbij : IsUnstableBijective T P₁ P₂) (v : X) :
    T (unstableBackOp T P₁ P₂ v) = v - P₂ v := by
  have hex : IsIdempotentElem P₂ ∧
      ∃ e : LinearMap.ker (P₁ : X →ₗ[ℝ] X) ≃L[ℝ] LinearMap.ker (P₂ : X →ₗ[ℝ] X),
        ∀ u : LinearMap.ker (P₁ : X →ₗ[ℝ] X), (e u : X) = T u :=
    ⟨hP₂, exists_ker_cle_of_isUnstableBijective hbij⟩
  simp only [unstableBackOp, hex]
  let e := Classical.choose hex.2
  have he : ∀ u : LinearMap.ker (P₁ : X →ₗ[ℝ] X), (e u : X) = T u := Classical.choose_spec hex.2
  set qv : LinearMap.ker (P₂ : X →ₗ[ℝ] X) :=
    ⟨v - P₂ v, by
      change P₂ (v - P₂ v) = 0
      rw [map_sub, sub_eq_zero]
      exact (DFunLike.congr_fun hP₂.eq v).symm⟩
  change T ((e.symm qv : LinearMap.ker (P₁ : X →ₗ[ℝ] X)) : X) = v - P₂ v
  rw [← he (e.symm qv), e.apply_symm_apply]

/-- Unique characterization of `unstableBackOp T P₁ P₂ v` as the unique element of `ker P₁` mapped
by `T` to `v - P₂ v`. -/
theorem eq_unstableBackOp_iff {T P₁ P₂ : X →L[ℝ] X} (hP₂ : IsIdempotentElem P₂)
    (hbij : IsUnstableBijective T P₁ P₂) {v w : X} :
    w = unstableBackOp T P₁ P₂ v ↔ P₁ w = 0 ∧ T w = v - P₂ v := by
  refine ⟨fun h ↦ h ▸ ⟨proj_unstableBackOp hP₂ hbij v, apply_unstableBackOp hP₂ hbij v⟩,
    fun ⟨hw, hTw⟩ ↦ ?_⟩
  have hsub_ker : P₁ (w - unstableBackOp T P₁ P₂ v) = 0 := by
    rw [map_sub, hw, proj_unstableBackOp hP₂ hbij v, sub_zero]
  have hsub_T : T (w - unstableBackOp T P₁ P₂ v) = 0 := by
    rw [map_sub, hTw, apply_unstableBackOp hP₂ hbij v, sub_self]
  exact sub_eq_zero.mp (hbij.2.1 _ hsub_ker hsub_T)

lemma unstableBackOp_id {P : X →L[ℝ] X} (hP : IsIdempotentElem P) (v : X) :
    unstableBackOp (ContinuousLinearMap.id ℝ X) P P v = v - P v := by
  symm
  rw [eq_unstableBackOp_iff hP (isUnstableBijective_id P)]
  refine ⟨?_, rfl⟩
  rw [map_sub, sub_eq_zero]
  exact (DFunLike.congr_fun hP.eq v).symm

lemma unstableBackOp_apply_of_mem_ker {T P₁ P₂ : X →L[ℝ] X} (hP₂ : IsIdempotentElem P₂)
    (hbij : IsUnstableBijective T P₁ P₂) {u : X} (hu : P₁ u = 0) :
    unstableBackOp T P₁ P₂ (T u) = u := by
  symm
  rw [eq_unstableBackOp_iff hP₂ hbij]
  exact ⟨hu, by rw [hbij.1 u hu, sub_zero]⟩

lemma unstableBackOp_comp_proj {T P₁ P₂ : X →L[ℝ] X} (hP₂ : IsIdempotentElem P₂)
    (hbij : IsUnstableBijective T P₁ P₂) (v : X) :
    unstableBackOp T P₁ P₂ (P₂ v) = 0 := by
  have hPP : P₂ (P₂ v) = P₂ v := DFunLike.congr_fun hP₂.eq v
  symm
  rw [eq_unstableBackOp_iff hP₂ hbij]
  exact ⟨map_zero P₁, by rw [map_zero, hPP, sub_self]⟩

lemma unstableBackOp_id_sub_proj {T P₁ P₂ : X →L[ℝ] X} (hP₂ : IsIdempotentElem P₂)
    (hbij : IsUnstableBijective T P₁ P₂) (v : X) :
    unstableBackOp T P₁ P₂ (v - P₂ v) = unstableBackOp T P₁ P₂ v := by
  rw [map_sub, unstableBackOp_comp_proj hP₂ hbij, sub_zero]

lemma unstableBackOp_apply_comp {T P₁ P₂ : X →L[ℝ] X} (hP₁ : IsIdempotentElem P₁)
    (hP₂ : IsIdempotentElem P₂) (hcomm : P₂.comp T = T.comp P₁)
    (hbij : IsUnstableBijective T P₁ P₂) (v : X) :
    unstableBackOp T P₁ P₂ (T v) = v - P₁ v := by
  symm
  rw [eq_unstableBackOp_iff hP₂ hbij]
  refine ⟨?_, ?_⟩
  · rw [map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hP₁.eq v).symm
  · rw [map_sub, ← ContinuousLinearMap.comp_apply, ← hcomm, ContinuousLinearMap.comp_apply]

lemma unstableBackOp_comp {T₂ T₁ P₁ P₂ P₃ : X →L[ℝ] X} (hP₂ : IsIdempotentElem P₂)
    (hP₃ : IsIdempotentElem P₃) (h₂ : IsUnstableBijective T₂ P₂ P₃)
    (h₁ : IsUnstableBijective T₁ P₁ P₂) (v : X) :
    unstableBackOp (T₂.comp T₁) P₁ P₃ v =
      unstableBackOp T₁ P₁ P₂ (unstableBackOp T₂ P₂ P₃ v) := by
  symm
  rw [eq_unstableBackOp_iff hP₃ (h₂.comp h₁)]
  refine ⟨proj_unstableBackOp hP₂ h₁ _, ?_⟩
  rw [ContinuousLinearMap.comp_apply, apply_unstableBackOp hP₂ h₁,
    proj_unstableBackOp hP₃ h₂, sub_zero, apply_unstableBackOp hP₃ h₂]

end Complete

end UnstableBack

/-! ### Cocycle backward operators, `μ`-dichotomies, and Remark 2 -/

section MuDichotomy

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Backward unstable operator `Φ(-n, ℓ + n, θ^n ω) Q_{Θ^n(ℓ, ω)} : X →L[ℝ] X` along `s`. -/
noncomputable def cocycleBack {θ : ℤ → Ω → Ω} {s : Set Ω}
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (hs : IsZActionInvariant θ s)
    (P : ℕ → ↥s → (X →L[ℝ] X)) (n ℓ : ℕ) (ω : ↥s) : X →L[ℝ] X :=
  unstableBackOp (Φ n ℓ ω.1) (P ℓ ω) (P (ℓ + n) (zActionRestrict hs (n : ℤ) ω))

theorem cocycleBack_def {θ : ℤ → Ω → Ω} {s : Set Ω}
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (hs : IsZActionInvariant θ s)
    (P : ℕ → ↥s → (X →L[ℝ] X)) (n ℓ : ℕ) (ω : ↥s) :
    cocycleBack Φ hs P n ℓ ω =
      unstableBackOp (Φ n ℓ ω.1) (P ℓ ω) (P (ℓ + n) (zActionRestrict hs (n : ℤ) ω)) := by
  rfl

/-- Shifted backward unstable operator `Φ(-n, ℓ, ω) Q_{(ℓ, ω)} : X →L[ℝ] X` for `0 ≤ n ≤ ℓ`. -/
noncomputable def cocycleBackFrom {θ : ℤ → Ω → Ω} {s : Set Ω}
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (hs : IsZActionInvariant θ s)
    (P : ℕ → ↥s → (X →L[ℝ] X)) (n ℓ : ℕ) (ω : ↥s) : X →L[ℝ] X :=
  unstableBackOp (Φ n (ℓ - n) (zActionRestrict hs (-(n : ℤ)) ω).1)
    (P (ℓ - n) (zActionRestrict hs (-(n : ℤ)) ω)) (P ℓ ω)

theorem cocycleBackFrom_def {θ : ℤ → Ω → Ω} {s : Set Ω}
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (hs : IsZActionInvariant θ s)
    (P : ℕ → ↥s → (X →L[ℝ] X)) (n ℓ : ℕ) (ω : ↥s) :
    cocycleBackFrom Φ hs P n ℓ ω =
      unstableBackOp (Φ n (ℓ - n) (zActionRestrict hs (-(n : ℤ)) ω).1)
        (P (ℓ - n) (zActionRestrict hs (-(n : ℤ)) ω)) (P ℓ ω) := by
  rfl

lemma cocycleBackFrom_add {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω}
    (hθ : IsMeasurePreservingZAction θ μ_meas) {s : Set Ω} (hs : IsZActionInvariant θ s)
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (P : ℕ → ↥s → (X →L[ℝ] X)) (n ℓ : ℕ) (ω : ↥s) :
    cocycleBackFrom Φ hs P n (ℓ + n) (zActionRestrict hs (n : ℤ) ω) =
      cocycleBack Φ hs P n ℓ ω := by
  rw [cocycleBackFrom_def, cocycleBack_def, Nat.add_sub_cancel, zActionRestrict_neg_self hθ]

lemma cocycleBack_sub {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω}
    (hθ : IsMeasurePreservingZAction θ μ_meas) {s : Set Ω} (hs : IsZActionInvariant θ s)
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (P : ℕ → ↥s → (X →L[ℝ] X)) {n ℓ : ℕ} (hn : n ≤ ℓ)
    (ω : ↥s) :
    cocycleBack Φ hs P n (ℓ - n) (zActionRestrict hs (-(n : ℤ)) ω) =
      cocycleBackFrom Φ hs P n ℓ ω := by
  rw [cocycleBack_def, cocycleBackFrom_def, Nat.sub_add_cancel hn, zActionRestrict_self_neg hθ]

/-- Concrete witness predicate for a `μ`-dichotomy of a linear NRDS `Φ` with respect to a random
norm `N` on a `θ`-invariant set `s ⊆ Ω` with projection family `P` and forward `Θ`-invariant random
variables `lam` and `D`. -/
structure HasMuDichotomyOn [CompleteSpace X] {θ : ℤ → Ω → Ω} {s : Set Ω}
    (hs : IsZActionInvariant θ s) (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μ_rate : ℕ → ℝ)
    (N : RandomNorm ℝ Ω X) (P : ℕ → ↥s → (X →L[ℝ] X)) (lam D : ℕ → ↥s → ℝ) : Prop where
  /-- Each `P ℓ ω` is a bounded linear projection on `X`. -/
  isProj : ∀ (ℓ : ℕ) (ω : ↥s), IsIdempotentElem (P ℓ ω)
  /-- Strong measurability of `ω ↦ P ℓ ω v` on `s` for every `ℓ` and `v`. -/
  stronglyMeasurable_proj : ∀ (ℓ : ℕ) (v : X), StronglyMeasurable (fun ω : ↥s ↦ P ℓ ω v)
  /-- Commutation `P_{Θ^n(ℓ, ω)} ∘ Φ(n, ℓ, ω) = Φ(n, ℓ, ω) ∘ P_{(ℓ, ω)}`. -/
  comm_proj : ∀ (n ℓ : ℕ) (ω : ↥s),
    (P (ℓ + n) (zActionRestrict hs (n : ℤ) ω)).comp (Φ n ℓ ω.1) =
      (Φ n ℓ ω.1).comp (P ℓ ω)
  /-- Invertibility of `Φ(n, ℓ, ω)|_{ker P_{(ℓ, ω)}}` onto `ker P_{Θ^n(ℓ, ω)}`. -/
  unstable_bij : ∀ (n ℓ : ℕ) (ω : ↥s),
    IsUnstableBijective (Φ n ℓ ω.1) (P ℓ ω) (P (ℓ + n) (zActionRestrict hs (n : ℤ) ω))
  /-- Strong measurability of `(ℓ, ω) ↦ Φ(-n, ℓ+n, θ^n ω) Q_{Θ^n(ℓ, ω)} v`. -/
  stronglyMeasurable_back : ∀ (n : ℕ) (v : X),
    StronglyMeasurable (fun p : ℕ × ↥s ↦ cocycleBack Φ hs P n p.1 p.2 v)
  /-- Forward `Θ`-invariance and measurability of `lam`. -/
  rv_lam : IsSkewShiftRV hs lam
  /-- Positivity `0 < lam ℓ ω`. -/
  lam_pos : ∀ (ℓ : ℕ) (ω : ↥s), 0 < lam ℓ ω
  /-- Forward `Θ`-invariance and measurability of `D`. -/
  rv_D : IsSkewShiftRV hs D
  /-- Lower bound `1 ≤ D ℓ ω`. -/
  one_le_D : ∀ (ℓ : ℕ) (ω : ↥s), 1 ≤ D ℓ ω
  /-- Forward contraction estimate along stable fibers `P ℓ ω X`. -/
  stable_est : ∀ (n ℓ : ℕ) (ω : ↥s) (v : X),
    N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Φ n ℓ ω.1 (P ℓ ω v)) ≤
      D ℓ ω * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * N ℓ ω.1 v
  /-- Backward contraction estimate along unstable fibers `ker P`. -/
  unstable_est : ∀ (n ℓ : ℕ) (ω : ↥s) (v : X),
    N ℓ ω.1 (cocycleBack Φ hs P n ℓ ω v) ≤
      D ℓ ω * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) *
        N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 v

/-- A linear NRDS `Φ` admits a `μ`-dichotomy with respect to a random norm `N` over `(Ω, ℱ, μ_meas,
θ)` if there exist a `θ`-invariant measurable set `s ⊆ Ω` of full measure (`μ_meas sᶜ = 0`),
projections `P`, and forward `Θ`-invariant random variables `lam, D` satisfying
`HasMuDichotomyOn`. -/
def HasMuDichotomy [CompleteSpace X] (θ : ℤ → Ω → Ω) (μ_meas : Measure Ω)
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μ_rate : ℕ → ℝ) (N : RandomNorm ℝ Ω X) : Prop :=
  ∃ (s : Set Ω) (hs : IsZActionInvariant θ s), μ_meas sᶜ = 0 ∧
    ∃ (P : ℕ → ↥s → (X →L[ℝ] X)) (lam D : ℕ → ↥s → ℝ),
      HasMuDichotomyOn hs Φ μ_rate N P lam D

lemma hasMuDichotomy_def [CompleteSpace X] (θ : ℤ → Ω → Ω) (μ_meas : Measure Ω)
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μ_rate : ℕ → ℝ) (N : RandomNorm ℝ Ω X) :
    HasMuDichotomy θ μ_meas Φ μ_rate N ↔
      ∃ (s : Set Ω) (hs : IsZActionInvariant θ s), μ_meas sᶜ = 0 ∧
        ∃ (P : ℕ → ↥s → (X →L[ℝ] X)) (lam D : ℕ → ↥s → ℝ),
          HasMuDichotomyOn hs Φ μ_rate N P lam D := Iff.rfl

@[simp, grind =]
lemma hasMuDichotomy_iff [CompleteSpace X] {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω}
    {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} {μ_rate : ℕ → ℝ} {N : RandomNorm ℝ Ω X} :
    HasMuDichotomy θ μ_meas Φ μ_rate N ↔
      ∃ (s : Set Ω) (hs : IsZActionInvariant θ s), μ_meas sᶜ = 0 ∧
        ∃ (P : ℕ → ↥s → (X →L[ℝ] X)) (lam D : ℕ → ↥s → ℝ),
          HasMuDichotomyOn hs Φ μ_rate N P lam D := Iff.rfl

/-- Upper growth bound of a linear NRDS with respect to a random norm `N` on `s`. -/
def HasBoundedGrowthOn {θ : ℤ → Ω → Ω} {s : Set Ω} (hs : IsZActionInvariant θ s)
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μ_rate : ℕ → ℝ) (N : RandomNorm ℝ Ω X)
    (lam M : ℕ → ↥s → ℝ) : Prop :=
  IsSkewShiftRV hs lam ∧ (∀ (ℓ : ℕ) (ω : ↥s), 0 < lam ℓ ω) ∧
    IsSkewShiftRV hs M ∧ (∀ (ℓ : ℕ) (ω : ↥s), 1 ≤ M ℓ ω) ∧
    ∀ (n ℓ : ℕ) (ω : ↥s) (v : X),
      N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Φ n ℓ ω.1 v) ≤
        M ℓ ω * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam ℓ ω) * N ℓ ω.1 v

lemma hasBoundedGrowthOn_def {θ : ℤ → Ω → Ω} {s : Set Ω} (hs : IsZActionInvariant θ s)
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μ_rate : ℕ → ℝ) (N : RandomNorm ℝ Ω X)
    (lam M : ℕ → ↥s → ℝ) :
    HasBoundedGrowthOn hs Φ μ_rate N lam M ↔
      IsSkewShiftRV hs lam ∧ (∀ (ℓ : ℕ) (ω : ↥s), 0 < lam ℓ ω) ∧
        IsSkewShiftRV hs M ∧ (∀ (ℓ : ℕ) (ω : ↥s), 1 ≤ M ℓ ω) ∧
        ∀ (n ℓ : ℕ) (ω : ↥s) (v : X),
          N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Φ n ℓ ω.1 v) ≤
            M ℓ ω * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam ℓ ω) * N ℓ ω.1 v := Iff.rfl

@[simp, grind =]
lemma hasBoundedGrowthOn_iff {θ : ℤ → Ω → Ω} {s : Set Ω} {hs : IsZActionInvariant θ s}
    {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} {μ_rate : ℕ → ℝ} {N : RandomNorm ℝ Ω X}
    {lam M : ℕ → ↥s → ℝ} :
    HasBoundedGrowthOn hs Φ μ_rate N lam M ↔
      IsSkewShiftRV hs lam ∧ (∀ (ℓ : ℕ) (ω : ↥s), 0 < lam ℓ ω) ∧
        IsSkewShiftRV hs M ∧ (∀ (ℓ : ℕ) (ω : ↥s), 1 ≤ M ℓ ω) ∧
        ∀ (n ℓ : ℕ) (ω : ↥s) (v : X),
          N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Φ n ℓ ω.1 v) ≤
            M ℓ ω * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam ℓ ω) * N ℓ ω.1 v := Iff.rfl

namespace HasMuDichotomyOn

variable [CompleteSpace X] {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω} {s : Set Ω}
  {hs : IsZActionInvariant θ s} {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} {μ_rate : ℕ → ℝ}
  {N : RandomNorm ℝ Ω X} {P : ℕ → ↥s → (X →L[ℝ] X)} {lam D : ℕ → ↥s → ℝ}

lemma cocycleBack_zero (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hΦ : IsLinearNRDS θ Φ) (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D) (ℓ : ℕ) (ω : ↥s)
    (v : X) :
    cocycleBack Φ hs P 0 ℓ ω v = v - P ℓ ω v := by
  rw [cocycleBack_def, Nat.add_zero, Int.natCast_zero, zActionRestrict_zero hθ, hΦ.zero_eq_id]
  exact unstableBackOp_id (hd.isProj ℓ ω) v

lemma proj_cocycleBack (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D) (n ℓ : ℕ) (ω : ↥s) (v : X) :
    P ℓ ω (cocycleBack Φ hs P n ℓ ω v) = 0 :=
  proj_unstableBackOp (hd.isProj (ℓ + n) (zActionRestrict hs (n : ℤ) ω))
    (hd.unstable_bij n ℓ ω) v

lemma apply_cocycleBack (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D) (n ℓ : ℕ) (ω : ↥s) (v : X) :
    Φ n ℓ ω.1 (cocycleBack Φ hs P n ℓ ω v) =
      v - P (ℓ + n) (zActionRestrict hs (n : ℤ) ω) v :=
  apply_unstableBackOp (hd.isProj (ℓ + n) (zActionRestrict hs (n : ℤ) ω))
    (hd.unstable_bij n ℓ ω) v

lemma cocycleBack_apply_comp (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D) (n ℓ : ℕ) (ω : ↥s)
    (v : X) :
    cocycleBack Φ hs P n ℓ ω (Φ n ℓ ω.1 v) = v - P ℓ ω v :=
  unstableBackOp_apply_comp (hd.isProj ℓ ω)
    (hd.isProj (ℓ + n) (zActionRestrict hs (n : ℤ) ω)) (hd.comm_proj n ℓ ω)
    (hd.unstable_bij n ℓ ω) v

lemma cocycleBack_add (hθ : IsMeasurePreservingZAction θ μ_meas) (hΦ : IsLinearNRDS θ Φ)
    (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D) (m n ℓ : ℕ) (ω : ↥s) (v : X) :
    cocycleBack Φ hs P (m + n) ℓ ω v =
      cocycleBack Φ hs P n ℓ ω
        (cocycleBack Φ hs P m (ℓ + n) (zActionRestrict hs (n : ℤ) ω) v) := by
  have hshift : zActionRestrict hs ((m + n : ℕ) : ℤ) ω =
      zActionRestrict hs (m : ℤ) (zActionRestrict hs (n : ℤ) ω) := by
    rw [← zActionRestrict_add hθ]; push_cast; rfl
  have hlen : ℓ + (m + n) = (ℓ + n) + m := by omega
  rw [cocycleBack_def, cocycleBack_def, cocycleBack_def, hΦ.add_eq_comp,
    ← coe_zActionRestrict hs (n : ℤ) ω, hshift, hlen]
  exact unstableBackOp_comp
    (hd.isProj (ℓ + n) (zActionRestrict hs (n : ℤ) ω))
    (hd.isProj ((ℓ + n) + m) (zActionRestrict hs (m : ℤ) (zActionRestrict hs (n : ℤ) ω)))
    (hd.unstable_bij m (ℓ + n) (zActionRestrict hs (n : ℤ) ω))
    (hd.unstable_bij n ℓ ω) v

lemma stronglyMeasurable_joint_proj (hd : HasMuDichotomyOn hs Φ μ_rate N P lam D) (v : X) :
    StronglyMeasurable (fun p : ℕ × ↥s ↦ P p.1 p.2 v) := by
  classical
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun M p ↦ ∑ k ∈ Finset.range M,
      (Prod.fst ⁻¹' {k}).indicator (fun q : ℕ × ↥s ↦ P k q.2 v) p) ?_ ?_
  · intro M
    have heq : (fun p : ℕ × ↥s ↦ ∑ k ∈ Finset.range M,
        (Prod.fst ⁻¹' {k}).indicator (fun q : ℕ × ↥s ↦ P k q.2 v) p) =
        ∑ k ∈ Finset.range M, (Prod.fst ⁻¹' {k}).indicator (fun q : ℕ × ↥s ↦ P k q.2 v) := by
      ext p; simp [Finset.sum_apply]
    rw [heq]
    exact Finset.stronglyMeasurable_sum (Finset.range M) fun k _ ↦
      ((hd.stronglyMeasurable_proj k v).comp_measurable measurable_snd).indicator
        (measurable_fst (measurableSet_singleton k))
  · rw [tendsto_pi_nhds]
    intro p
    refine tendsto_atTop_of_eventually_const (i₀ := p.1 + 1) fun M hM ↦ ?_
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro k _ hk
      exact Set.indicator_of_notMem (by simpa [eq_comm] using hk) _
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hM)).elim

end HasMuDichotomyOn

/-- Equivalence between the unshifted backward contraction estimate and its shifted form for
forward `Θ`-invariant random variables `lam` and `D`. -/
theorem unstable_est_iff_shifted {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω}
    (hθ : IsMeasurePreservingZAction θ μ_meas) {s : Set Ω} (hs : IsZActionInvariant θ s)
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μ_rate : ℕ → ℝ) (N : RandomNorm ℝ Ω X)
    (P : ℕ → ↥s → (X →L[ℝ] X)) {lam D : ℕ → ↥s → ℝ}
    (hlam : IsSkewShiftInvariant hs lam) (hD : IsSkewShiftInvariant hs D) :
    (∀ (n ℓ : ℕ) (ω : ↥s) (v : X),
      N ℓ ω.1 (cocycleBack Φ hs P n ℓ ω v) ≤
        D ℓ ω * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) *
          N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 v) ↔
    (∀ (ℓ n : ℕ), n ≤ ℓ → ∀ (ω : ↥s) (v : X),
      N (ℓ - n) (zActionRestrict hs (-(n : ℤ)) ω).1 (cocycleBackFrom Φ hs P n ℓ ω v) ≤
        D ℓ ω * (μ_rate ℓ / μ_rate (ℓ - n)) ^ (-lam ℓ ω) * N ℓ ω.1 v) := by
  refine ⟨fun h ℓ n hn ω v ↦ ?_, fun h n ℓ ω v ↦ ?_⟩
  · have happ := h n (ℓ - n) (zActionRestrict hs (-(n : ℤ)) ω) v
    rwa [cocycleBack_sub hθ hs Φ P hn ω, Nat.sub_add_cancel hn, zActionRestrict_self_neg hθ,
      hD.shift_sub hθ hn ω, hlam.shift_sub hθ hn ω] at happ
  · have happ := h (ℓ + n) n (Nat.le_add_left n ℓ) (zActionRestrict hs (n : ℤ) ω) v
    rwa [cocycleBackFrom_add hθ hs Φ P n ℓ ω, Nat.add_sub_cancel, zActionRestrict_neg_self hθ,
      hD.shift_add hθ n ℓ ω, hlam.shift_add hθ n ℓ ω] at happ

/-! ### Specializations (Examples 2.1--2.3) -/

/-- Exponential dichotomy specialization: `μ_n = exp n` converts the rate factor
`(μ_{ℓ+n} / μ_ℓ)^{-λ(ℓ, ω)}` into `exp (-λ(ℓ, ω) * n)`. -/
theorem exp_muDichotomy_bounds [CompleteSpace X] {θ : ℤ → Ω → Ω} {s : Set Ω}
    {hs : IsZActionInvariant θ s} {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} {N : RandomNorm ℝ Ω X}
    {P : ℕ → ↥s → (X →L[ℝ] X)} {lam D : ℕ → ↥s → ℝ}
    (hd : HasMuDichotomyOn hs Φ discreteExpRate N P lam D) (n ℓ : ℕ) (ω : ↥s) (v : X) :
    N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Φ n ℓ ω.1 (P ℓ ω v)) ≤
        D ℓ ω * Real.exp (-lam ℓ ω * (n : ℝ)) * N ℓ ω.1 v ∧
      N ℓ ω.1 (cocycleBack Φ hs P n ℓ ω v) ≤
        D ℓ ω * Real.exp (-lam ℓ ω * (n : ℝ)) *
          N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 v := by
  have hfac : (discreteExpRate (ℓ + n) / discreteExpRate ℓ) ^ (-lam ℓ ω) =
      Real.exp (-lam ℓ ω * (n : ℝ)) := by
    rw [discreteExpRate_apply, discreteExpRate_apply, ← Real.exp_sub, ← Real.exp_mul]
    push_cast
    ring_nf
  exact ⟨hfac ▸ hd.stable_est n ℓ ω v, hfac ▸ hd.unstable_est n ℓ ω v⟩

/-- Polynomial dichotomy specialization: `μ_n = n + 1` gives decay factor
`((ℓ + n + 1) / (ℓ + 1))^{-λ(ℓ, ω)}`. -/
theorem poly_muDichotomy_bounds [CompleteSpace X] {θ : ℤ → Ω → Ω} {s : Set Ω}
    {hs : IsZActionInvariant θ s} {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} {N : RandomNorm ℝ Ω X}
    {P : ℕ → ↥s → (X →L[ℝ] X)} {lam D : ℕ → ↥s → ℝ}
    (hd : HasMuDichotomyOn hs Φ discretePolyRate N P lam D) (n ℓ : ℕ) (ω : ↥s) (v : X) :
    N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Φ n ℓ ω.1 (P ℓ ω v)) ≤
        D ℓ ω * (((ℓ : ℝ) + (n : ℝ) + 1) / ((ℓ : ℝ) + 1)) ^ (-lam ℓ ω) * N ℓ ω.1 v ∧
      N ℓ ω.1 (cocycleBack Φ hs P n ℓ ω v) ≤
        D ℓ ω * (((ℓ : ℝ) + (n : ℝ) + 1) / ((ℓ : ℝ) + 1)) ^ (-lam ℓ ω) *
          N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 v := by
  have hfac : discretePolyRate (ℓ + n) / discretePolyRate ℓ =
      ((ℓ : ℝ) + (n : ℝ) + 1) / ((ℓ : ℝ) + 1) := by
    simp [discretePolyRate_apply, Nat.cast_add]
  exact ⟨hfac ▸ hd.stable_est n ℓ ω v, hfac ▸ hd.unstable_est n ℓ ω v⟩

/-- Shifted logarithmic dichotomy specialization: `μ_n = log (n + 2)` gives decay factor
`(log (ℓ + n + 2) / log (ℓ + 2))^{-λ(ℓ, ω)}`. -/
theorem log_muDichotomy_bounds [CompleteSpace X] {θ : ℤ → Ω → Ω} {s : Set Ω}
    {hs : IsZActionInvariant θ s} {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} {N : RandomNorm ℝ Ω X}
    {P : ℕ → ↥s → (X →L[ℝ] X)} {lam D : ℕ → ↥s → ℝ}
    (hd : HasMuDichotomyOn hs Φ logShiftTwoRate N P lam D) (n ℓ : ℕ) (ω : ↥s) (v : X) :
    N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Φ n ℓ ω.1 (P ℓ ω v)) ≤
        D ℓ ω * (Real.log ((ℓ : ℝ) + (n : ℝ) + 2) / Real.log ((ℓ : ℝ) + 2)) ^ (-lam ℓ ω) *
          N ℓ ω.1 v ∧
      N ℓ ω.1 (cocycleBack Φ hs P n ℓ ω v) ≤
        D ℓ ω * (Real.log ((ℓ : ℝ) + (n : ℝ) + 2) / Real.log ((ℓ : ℝ) + 2)) ^ (-lam ℓ ω) *
          N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 v := by
  have hfac : logShiftTwoRate (ℓ + n) / logShiftTwoRate ℓ =
      Real.log ((ℓ : ℝ) + (n : ℝ) + 2) / Real.log ((ℓ : ℝ) + 2) := by
    simp [logShiftTwoRate_apply, Nat.cast_add]
  exact ⟨hfac ▸ hd.stable_est n ℓ ω v, hfac ▸ hd.unstable_est n ℓ ω v⟩

end MuDichotomy

end Papers.arxiv_2410_13697
