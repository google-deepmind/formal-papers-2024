/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Cristina Câmara, Jonathan R. Partington,
   "Kernels of paired operators and their adjoints", arXiv:2408.14120 (v2),
   https://arxiv.org/abs/2408.14120. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InvariantSubspace.Universal
public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Almost-Invariant Subspaces, Near Invariance, and $\mathcal{N}$-Stability

Develops almost-invariant subspaces, minimal invariance defects, the finite-rank commutator
theorem, nearly invariant subspaces with respect to an ambient subspace $\mathcal{N}$,
$\mathcal{N}$-stability, and Hardy-space backward-shift and conjugate-multiplier near invariance.

## Main declarations

- `ContinuousLinearMap.IsAlmostInvariant`, `ContinuousLinearMap.IsAlmostInvariantWithDefect`,
  `ContinuousLinearMap.IsAlmostInvariant.exists_defect`,
  `ContinuousLinearMap.IsAlmostInvariantWithDefect.unique`
- `ContinuousLinearMap.exists_finiteDimensional_disjoint_ker_of_hasFiniteRange_commutator`,
  `ContinuousLinearMap.exists_almostInvariantWithDefect_le_of_hasFiniteRange_commutator`,
  `ContinuousLinearMap.exists_orthogonal_almostInvariant_of_hasFiniteRange_commutator`
- `ContinuousLinearMap.IsNearlyInvariantWrt`, `ContinuousLinearMap.IsNearlyInvariantWrtWithDefect`,
  `ContinuousLinearMap.isNearlyInvariantWrtWithDefect_of_isAlmostInvariantWithDefect`,
  `ContinuousLinearMap.isNearlyInvariantWrt_iff_starProjection`
- `ContinuousLinearMap.IsSubspaceStableIn`, `ContinuousLinearMap.isSubspaceStableIn_ker_commute`
- `ContinuousLinearMap.IsNearlyBackwardShiftInvariant`,
  `ContinuousLinearMap.IsNearlyBackwardShiftInvariantWithDefect`,
  `ContinuousLinearMap.IsNearlyMultiplierInvariant`,
  `ContinuousLinearMap.IsNearlyMultiplierInvariantWithDefect`,
  `ContinuousLinearMap.isNearlyBackwardShiftInvariant_iff_isNearlyMultiplierInvariant_conj_z`,
  `ContinuousLinearMap.isNearlyBackwardShiftInvariant_iff_isNearlyInvariantWrt`
-/

public section
noncomputable section

open Filter MeasureTheory Submodule
open scoped ENNReal InnerProductSpace

namespace ContinuousLinearMap

/-! ### 1. Almost-Invariant Subspaces and Minimal Defect -/

section AlmostInvariant

variable {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F'] [NormedSpace ℂ F']

/-- A submodule $M \subseteq E$ is *almost invariant* under $X \in \mathcal{B}(E)$ if there
exists a finite-dimensional subspace $F \subseteq E$ disjoint from $M$ with
$X(M) \subseteq M + F$. -/
def IsAlmostInvariant (X : E →L[ℂ] E) (M : Submodule ℂ E) : Prop :=
  ∃ F : Submodule ℂ E, FiniteDimensional ℂ F ∧ Disjoint M F ∧ ∀ x ∈ M, X x ∈ M ⊔ F

/-- Definitional unfolding of `IsAlmostInvariant`. -/
theorem isAlmostInvariant_def (X : E →L[ℂ] E) (M : Submodule ℂ E) :
    IsAlmostInvariant X M =
      (∃ F : Submodule ℂ E, FiniteDimensional ℂ F ∧ Disjoint M F ∧ ∀ x ∈ M, X x ∈ M ⊔ F) := (rfl)

theorem isAlmostInvariant_iff (X : E →L[ℂ] E) (M : Submodule ℂ E) :
    IsAlmostInvariant X M ↔
      ∃ F : Submodule ℂ E, FiniteDimensional ℂ F ∧ Disjoint M F ∧ ∀ x ∈ M, X x ∈ M ⊔ F := Iff.rfl

/-- A submodule $M \subseteq E$ is *almost $X$-invariant with defect $m \in \mathbb{N}$* if
there is an $m$-dimensional $F$ disjoint from $M$ with $X(M) \subseteq M + F$, and $m$ is
minimal among dimensions of all such subspaces $F'$. -/
def IsAlmostInvariantWithDefect (X : E →L[ℂ] E) (M : Submodule ℂ E) (m : ℕ) : Prop :=
  ∃ F : Submodule ℂ E, FiniteDimensional ℂ F ∧ Module.finrank ℂ F = m ∧ Disjoint M F ∧
    (∀ x ∈ M, X x ∈ M ⊔ F) ∧ ∀ F' : Submodule ℂ E, FiniteDimensional ℂ F' → Disjoint M F' →
      (∀ x ∈ M, X x ∈ M ⊔ F') → m ≤ Module.finrank ℂ F'

/-- Definitional unfolding of `IsAlmostInvariantWithDefect`. -/
theorem isAlmostInvariantWithDefect_def (X : E →L[ℂ] E) (M : Submodule ℂ E) (m : ℕ) :
    IsAlmostInvariantWithDefect X M m = (∃ F : Submodule ℂ E, FiniteDimensional ℂ F ∧
      Module.finrank ℂ F = m ∧ Disjoint M F ∧ (∀ x ∈ M, X x ∈ M ⊔ F) ∧ ∀ F' : Submodule ℂ E,
        FiniteDimensional ℂ F' → Disjoint M F' → (∀ x ∈ M, X x ∈ M ⊔ F') →
          m ≤ Module.finrank ℂ F') := (rfl)

theorem isAlmostInvariantWithDefect_iff (X : E →L[ℂ] E) (M : Submodule ℂ E) (m : ℕ) :
    IsAlmostInvariantWithDefect X M m ↔ ∃ F : Submodule ℂ E, FiniteDimensional ℂ F ∧
      Module.finrank ℂ F = m ∧ Disjoint M F ∧ (∀ x ∈ M, X x ∈ M ⊔ F) ∧ ∀ F' : Submodule ℂ E,
        FiniteDimensional ℂ F' → Disjoint M F' → (∀ x ∈ M, X x ∈ M ⊔ F') →
          m ≤ Module.finrank ℂ F' := Iff.rfl

/-- An almost-invariant subspace with defect $m$ is almost invariant. -/
theorem IsAlmostInvariantWithDefect.isAlmostInvariant {X : E →L[ℂ] E} {M : Submodule ℂ E} {m : ℕ}
    (h : IsAlmostInvariantWithDefect X M m) : IsAlmostInvariant X M := by
  rcases h with ⟨F, hF, -, hdisj, hmem, -⟩; exact ⟨F, hF, hdisj, hmem⟩

/-- Any admissible finite-dimensional error space has dimension at least the defect. -/
theorem IsAlmostInvariantWithDefect.finrank_le {X : E →L[ℂ] E} {M : Submodule ℂ E} {m : ℕ}
    (h : IsAlmostInvariantWithDefect X M m) {F' : Submodule ℂ E} (hF' : FiniteDimensional ℂ F')
    (hdisj : Disjoint M F') (hmem : ∀ x ∈ M, X x ∈ M ⊔ F') : m ≤ Module.finrank ℂ F' := by
  rcases h with ⟨_, _, _, _, _, hmin⟩; exact hmin F' hF' hdisj hmem

/-- Every almost-invariant subspace admits a minimal defect $m \in \mathbb{N}$. -/
theorem IsAlmostInvariant.exists_defect {X : E →L[ℂ] E} {M : Submodule ℂ E}
    (h : IsAlmostInvariant X M) : ∃ m : ℕ, IsAlmostInvariantWithDefect X M m := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ F : Submodule ℂ E,
    FiniteDimensional ℂ F ∧ Module.finrank ℂ F = n ∧ Disjoint M F ∧ ∀ x ∈ M, X x ∈ M ⊔ F
  have hP : ∃ n, P n := by
    rcases h with ⟨F, hF, hdisj, hmem⟩; exact ⟨Module.finrank ℂ F, F, hF, rfl, hdisj, hmem⟩
  obtain ⟨F, hF, hrank, hdisj, hmem⟩ := Nat.find_spec hP
  exact ⟨Nat.find hP, F, hF, hrank, hdisj, hmem,
    fun F' hF' hdisj' hmem' ↦ Nat.find_min' hP ⟨F', hF', rfl, hdisj', hmem'⟩⟩

/-- The defect of an almost-invariant subspace is unique. -/
theorem IsAlmostInvariantWithDefect.unique {X : E →L[ℂ] E} {M : Submodule ℂ E} {m₁ m₂ : ℕ}
    (h₁ : IsAlmostInvariantWithDefect X M m₁) (h₂ : IsAlmostInvariantWithDefect X M m₂) :
    m₁ = m₂ := by
  rcases h₁ with ⟨_, hF₁, hr₁, hd₁, hm₁, hmin₁⟩
  rcases h₂ with ⟨_, hF₂, hr₂, hd₂, hm₂, hmin₂⟩
  exact le_antisymm (hr₂ ▸ hmin₁ _ hF₂ hd₂ hm₂) (hr₁ ▸ hmin₂ _ hF₁ hd₁ hm₁)

/-- Every almost-invariant subspace admits a unique minimal defect $m \in \mathbb{N}$. -/
theorem IsAlmostInvariant.existsUnique_defect {X : E →L[ℂ] E} {M : Submodule ℂ E}
    (h : IsAlmostInvariant X M) : ∃! m : ℕ, IsAlmostInvariantWithDefect X M m := by
  obtain ⟨m, hm⟩ := h.exists_defect; exact ⟨m, hm, fun _ hm' ↦ hm'.unique hm⟩

/-- A subspace is almost invariant iff it is almost invariant with some defect $m$. -/
theorem isAlmostInvariant_iff_exists_defect {X : E →L[ℂ] E} {M : Submodule ℂ E} :
    IsAlmostInvariant X M ↔ ∃ m : ℕ, IsAlmostInvariantWithDefect X M m :=
  ⟨IsAlmostInvariant.exists_defect, fun ⟨_, hm⟩ ↦ hm.isAlmostInvariant⟩

/-- Defect zero means exact $X$-invariance of $M$. -/
theorem isAlmostInvariantWithDefect_zero_iff (X : E →L[ℂ] E) (M : Submodule ℂ E) :
    IsAlmostInvariantWithDefect X M 0 ↔ M ∈ Module.End.invtSubmodule X.toLinearMap := by
  refine ⟨fun ⟨_, _, hr, _, hmem, _⟩ x hx ↦
      by simpa [Submodule.finrank_eq_zero.mp hr] using hmem x hx,
    fun hM ↦ ⟨⊥, inferInstance, finrank_bot ℂ E, disjoint_bot_right,
      fun x hx ↦ by simpa using hM hx, fun _ _ _ _ ↦ Nat.zero_le _⟩⟩

/-- Any $X$-invariant submodule is almost invariant (with defect $0$). -/
theorem isAlmostInvariant_of_invtSubmodule {X : E →L[ℂ] E} {M : Submodule ℂ E}
    (hM : M ∈ Module.End.invtSubmodule X.toLinearMap) : IsAlmostInvariant X M :=
  ((isAlmostInvariantWithDefect_zero_iff X M).mpr hM).isAlmostInvariant

/-- The zero subspace $\bot$ is almost invariant with defect $0$ for every operator. -/
theorem isAlmostInvariantWithDefect_bot (X : E →L[ℂ] E) : IsAlmostInvariantWithDefect X ⊥ 0 :=
  (isAlmostInvariantWithDefect_zero_iff X ⊥).mpr (Module.End.invtSubmodule.bot_mem _)

/-- The whole space $\top$ is almost invariant with defect $0$ for every operator. -/
theorem isAlmostInvariantWithDefect_top (X : E →L[ℂ] E) : IsAlmostInvariantWithDefect X ⊤ 0 :=
  (isAlmostInvariantWithDefect_zero_iff X ⊤).mpr (Module.End.invtSubmodule.top_mem _)

/-- On a finite-dimensional space, every subspace is almost invariant. -/
theorem isAlmostInvariant_of_finiteDimensional [FiniteDimensional ℂ E] (X : E →L[ℂ] E)
    (M : Submodule ℂ E) : IsAlmostInvariant X M := by
  obtain ⟨F, hMF⟩ := Submodule.exists_isCompl M
  exact ⟨F, inferInstance, hMF.disjoint, fun x _ ↦ hMF.codisjoint.eq_top ▸ Submodule.mem_top⟩

/-- Scaling an operator preserves almost-invariant subspaces. -/
theorem IsAlmostInvariant.smul {X : E →L[ℂ] E} {M : Submodule ℂ E}
    (h : IsAlmostInvariant X M) (c : ℂ) : IsAlmostInvariant (c • X) M := by
  rcases h with ⟨F, hF, hdisj, hmem⟩
  exact ⟨F, hF, hdisj, fun x hx ↦ by simpa using Submodule.smul_mem (M ⊔ F) c (hmem x hx)⟩

/-- Scaling by a nonzero scalar preserves almost invariance and defect. -/
theorem isAlmostInvariantWithDefect_smul_iff {X : E →L[ℂ] E} {M : Submodule ℂ E} {m : ℕ}
    {c : ℂ} (hc : c ≠ 0) :
    IsAlmostInvariantWithDefect (c • X) M m ↔ IsAlmostInvariantWithDefect X M m := by
  have hmem_iff (F' : Submodule ℂ E) :
      (∀ x ∈ M, (c • X) x ∈ M ⊔ F') ↔ (∀ x ∈ M, X x ∈ M ⊔ F') := by
    refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ by simpa using Submodule.smul_mem (M ⊔ F') c (h x hx)⟩
    have h1 := Submodule.smul_mem (M ⊔ F') c⁻¹ (by simpa using h x hx : c • X x ∈ M ⊔ F')
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
  simp only [isAlmostInvariantWithDefect_iff, hmem_iff]

/-- Shifting by a scalar multiple of the identity preserves almost invariance with defect $m$. -/
theorem isAlmostInvariantWithDefect_add_smul_id_iff (X : E →L[ℂ] E) (M : Submodule ℂ E)
    (m : ℕ) (c : ℂ) :
    IsAlmostInvariantWithDefect (c • ContinuousLinearMap.id ℂ E + X) M m ↔
      IsAlmostInvariantWithDefect X M m := by
  have hmem_iff (F' : Submodule ℂ E) :
      (∀ x ∈ M, (c • ContinuousLinearMap.id ℂ E + X) x ∈ M ⊔ F') ↔
        (∀ x ∈ M, X x ∈ M ⊔ F') := by
    refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
    · have hsub : (c • ContinuousLinearMap.id ℂ E + X) x - c • x = X x := by simp
      exact hsub ▸ (M ⊔ F').sub_mem (h x hx) (Submodule.mem_sup_left (M.smul_mem c hx))
    · simpa using (M ⊔ F').add_mem (Submodule.mem_sup_left (M.smul_mem c hx)) (h x hx)
  simp only [isAlmostInvariantWithDefect_iff, hmem_iff]

/-- Subtracting a scalar multiple of the identity preserves almost invariance with defect $m$. -/
theorem isAlmostInvariantWithDefect_sub_smul_id_iff (X : E →L[ℂ] E) (M : Submodule ℂ E)
    (m : ℕ) (c : ℂ) :
    IsAlmostInvariantWithDefect (X - c • ContinuousLinearMap.id ℂ E) M m ↔
      IsAlmostInvariantWithDefect X M m := by
  rw [show X - c • ContinuousLinearMap.id ℂ E = (-c) • ContinuousLinearMap.id ℂ E + X by
    ext x; simp [sub_eq_add_neg, add_comm], isAlmostInvariantWithDefect_add_smul_id_iff]

/-- Shifting by a scalar multiple of the identity preserves almost-invariant subspaces. -/
theorem isAlmostInvariant_add_smul_id_iff (X : E →L[ℂ] E) (M : Submodule ℂ E) (c : ℂ) :
    IsAlmostInvariant (c • ContinuousLinearMap.id ℂ E + X) M ↔ IsAlmostInvariant X M := by
  simp only [isAlmostInvariant_iff_exists_defect, isAlmostInvariantWithDefect_add_smul_id_iff]

/-- Subtracting a scalar multiple of the identity preserves almost-invariant subspaces. -/
theorem isAlmostInvariant_sub_smul_id_iff (X : E →L[ℂ] E) (M : Submodule ℂ E) (c : ℂ) :
    IsAlmostInvariant (X - c • ContinuousLinearMap.id ℂ E) M ↔ IsAlmostInvariant X M := by
  simp only [isAlmostInvariant_iff_exists_defect, isAlmostInvariantWithDefect_sub_smul_id_iff]

/-- Conjugation by a continuous linear equivalence preserves almost invariance and defect. -/
theorem isAlmostInvariantWithDefect_map_cle_iff (e : E ≃L[ℂ] F') (X : E →L[ℂ] E)
    (M : Submodule ℂ E) (m : ℕ) :
    IsAlmostInvariantWithDefect
        (e.toContinuousLinearMap.comp (X.comp e.symm.toContinuousLinearMap))
        (M.map e.toLinearMap) m ↔ IsAlmostInvariantWithDefect X M m := by
  let eL := e.toLinearEquiv
  let X' := e.toContinuousLinearMap.comp (X.comp e.symm.toContinuousLinearMap)
  have hdisj (F₀ : Submodule ℂ E) :
      Disjoint (M.map e.toLinearMap) (F₀.map e.toLinearMap) ↔ Disjoint M F₀ := by
    rw [disjoint_iff, disjoint_iff, ← Submodule.map_inf _ e.injective]
    exact ⟨fun h ↦ by simpa [Submodule.map_eq_bot_iff] using h,
      fun h ↦ by rw [h, Submodule.map_bot]⟩
  have hmem (F₀ : Submodule ℂ E) :
      (∀ y ∈ M.map e.toLinearMap, X' y ∈ M.map e.toLinearMap ⊔ F₀.map e.toLinearMap) ↔
        (∀ x ∈ M, X x ∈ M ⊔ F₀) := by
    rw [← Submodule.map_sup]
    refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ by
        rcases hy with ⟨x, hx, rfl⟩; exact ⟨X x, h x hx, by simp [X']⟩⟩
    obtain ⟨z, hz, hze⟩ := h (e x) ⟨x, hx, rfl⟩
    exact (e.injective (by simpa [X'] using hze)) ▸ hz
  have hrank (F₀ : Submodule ℂ E) :
      Module.finrank ℂ F₀ = Module.finrank ℂ (F₀.map e.toLinearMap) :=
    (eL.submoduleMap F₀).finrank_eq
  have hmap_symm (F₁ : Submodule ℂ F') : (F₁.map e.symm.toLinearMap).map e.toLinearMap = F₁ := by
    ext y; exact ⟨by rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, by simp⟩⟩
  constructor
  · rintro ⟨F₁, hF₁, hr₁, hd₁, hm₁, hmin₁⟩
    let F₀ := F₁.map e.symm.toLinearMap; have hF₀_map := hmap_symm F₁
    have : FiniteDimensional ℂ F₁ := hF₁
    refine ⟨F₀, inferInstance, (hrank F₀).trans (hF₀_map ▸ hr₁), (hdisj F₀).mp (hF₀_map ▸ hd₁),
      (hmem F₀).mp (hF₀_map ▸ hm₁), fun F₂ hF₂ hd₂ hm₂ ↦ ?_⟩
    have : FiniteDimensional ℂ (F₂.map e.toLinearMap) := inferInstance
    rw [hrank F₂]; exact hmin₁ (F₂.map e.toLinearMap) inferInstance
      ((hdisj F₂).mpr hd₂) ((hmem F₂).mpr hm₂)
  · rintro ⟨F₀, hF₀, hr₀, hd₀, hm₀, hmin₀⟩
    have : FiniteDimensional ℂ F₀ := hF₀
    refine ⟨F₀.map e.toLinearMap, inferInstance, (hrank F₀).symm.trans hr₀,
      (hdisj F₀).mpr hd₀, (hmem F₀).mpr hm₀, fun F₁ hF₁ hd₁ hm₁ ↦ ?_⟩
    let F₂ := F₁.map e.symm.toLinearMap; have hF₂_map := hmap_symm F₁
    have : FiniteDimensional ℂ F₁ := hF₁
    rw [← hF₂_map, ← hrank F₂]
    exact hmin₀ F₂ inferInstance ((hdisj F₂).mp (hF₂_map ▸ hd₁)) ((hmem F₂).mp (hF₂_map ▸ hm₁))

/-- Conjugation by a continuous linear equivalence preserves almost-invariant subspaces. -/
theorem isAlmostInvariant_map_cle_iff (e : E ≃L[ℂ] F') (X : E →L[ℂ] E) (M : Submodule ℂ E) :
    IsAlmostInvariant
        (e.toContinuousLinearMap.comp (X.comp e.symm.toContinuousLinearMap))
        (M.map e.toLinearMap) ↔ IsAlmostInvariant X M := by
  simp only [isAlmostInvariant_iff_exists_defect, isAlmostInvariantWithDefect_map_cle_iff]

end AlmostInvariant

section FiniteRankCommutator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Finite-rank commutator theorem (direct form).** On any complex normed space $E$, if
$X, T \in \mathcal{B}(E)$ have finite-rank commutator $X T - T X$ of rank $r$, then there
exists a finite-dimensional subspace $F \subseteq E$ of dimension at most $r$, disjoint from
$\ker T$, such that $X(\ker T) \subseteq \ker T \sqcup F$. -/
theorem exists_finiteDimensional_disjoint_ker_of_hasFiniteRange_commutator (X T : E →L[ℂ] E)
    (hcomm : (X ∘L T - T ∘L X : E →ₗ[ℂ] E).HasFiniteRange) :
    ∃ F : Submodule ℂ E, FiniteDimensional ℂ F ∧
      Module.finrank ℂ F ≤ Module.finrank ℂ (LinearMap.range (X ∘L T - T ∘L X : E →ₗ[ℂ] E)) ∧
      Disjoint (LinearMap.ker (T : E →ₗ[ℂ] E)) F ∧
      ∀ f ∈ LinearMap.ker (T : E →ₗ[ℂ] E), X f ∈ LinearMap.ker (T : E →ₗ[ℂ] E) ⊔ F := by
  let C : E →ₗ[ℂ] E := (X ∘L T - T ∘L X : E →ₗ[ℂ] E)
  have hC_fin : FiniteDimensional ℂ (LinearMap.range C) := .of_fg hcomm
  let W : Submodule ℂ E := ((LinearMap.ker (T : E →ₗ[ℂ] E)).map X.toLinearMap).map T.toLinearMap
  have hW_le_rangeC : W ≤ LinearMap.range C := by
    rintro y ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    have hTf : T f = 0 := hf
    exact ⟨-f, by simp [C, hTf]⟩
  have hW_le_rangeT : W ≤ LinearMap.range (T : E →ₗ[ℂ] E) := by
    rintro y ⟨z, -, rfl⟩; exact ⟨z, rfl⟩
  have hW_fin : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective (Submodule.inclusion hW_le_rangeC)
      (Submodule.inclusion_injective hW_le_rangeC)
  let b := Module.finBasis ℂ W
  have hlift (i : Fin (Module.finrank ℂ W)) : ∃ v : E, T v = (b i : E) := by
    obtain ⟨v, hv⟩ := hW_le_rangeT (b i).2; exact ⟨v, hv⟩
  choose v hv using hlift
  let F : Submodule ℂ E := Submodule.span ℂ (Set.range v)
  have hF_fin : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have hW_map : F.map T.toLinearMap = W := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      induction hy using Submodule.span_induction with
      | mem _ h => rcases h with ⟨i, rfl⟩; exact hv i ▸ (b i).2
      | zero => simp
      | add _ _ _ _ hx hy => simpa using W.add_mem hx hy
      | smul c _ _ hx => simpa using W.smul_mem c hx
    · have hspan : ∀ y : W, y ∈ Submodule.span ℂ (Set.range b) → (y : E) ∈ F.map T.toLinearMap :=
        fun y hy ↦ by
          induction hy using Submodule.span_induction with
          | mem _ h => rcases h with ⟨i, rfl⟩; exact ⟨v i, Submodule.subset_span ⟨i, rfl⟩, hv i⟩
          | zero => exact ⟨0, F.zero_mem, map_zero _⟩
          | add _ _ _ _ hx hy =>
            rcases hx with ⟨vx, hvx, hTx⟩; rcases hy with ⟨vy, hvy, hTy⟩
            exact ⟨vx + vy, F.add_mem hvx hvy, by rw [map_add]; exact congrArg₂ (· + ·) hTx hTy⟩
          | smul c _ _ hx =>
            rcases hx with ⟨vx, hvx, hTx⟩
            exact ⟨c • vx, F.smul_mem c hvx, by rw [map_smul]; exact congrArg (c • ·) hTx⟩
      intro w hw; exact hspan ⟨w, hw⟩ (b.mem_span ⟨w, hw⟩)
  have hdisj : Disjoint (LinearMap.ker (T : E →ₗ[ℂ] E)) F := by
    rw [disjoint_iff_inf_le]; rintro z ⟨hz_ker, hz_F⟩
    have hz_zero : T z = 0 := hz_ker
    have hz_span : z ∈ Submodule.span ℂ (Set.range v) := hz_F
    rw [Submodule.mem_span_range_iff_exists_fun] at hz_span; rcases hz_span with ⟨c, rfl⟩
    have hsum0 : ∑ i, c i • (b i : E) = 0 := by simpa [map_sum, map_smul, hv] using hz_zero
    have hW0 : ∑ i, c i • b i = 0 := Subtype.ext (by simpa using hsum0)
    simp [Fintype.linearIndependent_iff.mp b.linearIndependent c hW0]
  have hrank : Module.finrank ℂ F ≤ Module.finrank ℂ (LinearMap.range C) := by
    let φ : F →ₗ[ℂ] W :=
      { toFun := fun x ↦ ⟨T x.1, hW_map ▸ ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    have hφ_inj : Function.Injective φ := fun x y hxy ↦ Subtype.ext <| by
      have hTxy : T (x.1 - y.1) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
      have hsub : (x : E) - y ∈ LinearMap.ker (T : E →ₗ[ℂ] E) ⊓ F := ⟨hTxy, F.sub_mem x.2 y.2⟩
      rwa [hdisj.eq_bot, Submodule.mem_bot, sub_eq_zero] at hsub
    exact (LinearMap.finrank_le_finrank_of_injective hφ_inj).trans
      (Submodule.finrank_mono hW_le_rangeC)
  refine ⟨F, hF_fin, hrank, hdisj, fun f hf ↦ ?_⟩
  have hTXf : T (X f) ∈ F.map T.toLinearMap := by rw [hW_map]; exact ⟨X f, ⟨f, hf, rfl⟩, rfl⟩
  obtain ⟨y, hyF, hyT⟩ := hTXf
  have hsub : X f - y ∈ LinearMap.ker (T : E →ₗ[ℂ] E) := by
    have hyT' : T y = T (X f) := hyT; change T (X f - y) = 0; rw [map_sub, hyT', sub_self]
  rw [← sub_add_cancel (X f) y]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hsub) (Submodule.mem_sup_right hyF)

/-- **Finite-rank commutator theorem (almost-invariance form).** If $X T - T X$ has finite range,
then $\ker T$ is almost invariant under $X$. -/
theorem isAlmostInvariant_ker_of_hasFiniteRange_commutator (X T : E →L[ℂ] E)
    (hcomm : (X ∘L T - T ∘L X : E →ₗ[ℂ] E).HasFiniteRange) :
    IsAlmostInvariant X (LinearMap.ker (T : E →ₗ[ℂ] E)) := by
  obtain ⟨F, hF, -, hdisj, hmem⟩ :=
    exists_finiteDimensional_disjoint_ker_of_hasFiniteRange_commutator X T hcomm
  exact ⟨F, hF, hdisj, hmem⟩

/-- **Finite-rank commutator theorem (defect bound).** If $X T - T X$ has finite range, then
$\ker T$ is almost invariant under $X$ with minimal defect $m \le \dim \mathrm{ran}(X T - T X)$. -/
theorem exists_almostInvariantWithDefect_le_of_hasFiniteRange_commutator (X T : E →L[ℂ] E)
    (hcomm : (X ∘L T - T ∘L X : E →ₗ[ℂ] E).HasFiniteRange) :
    ∃ m : ℕ, m ≤ Module.finrank ℂ (LinearMap.range (X ∘L T - T ∘L X : E →ₗ[ℂ] E)) ∧
      IsAlmostInvariantWithDefect X (LinearMap.ker (T : E →ₗ[ℂ] E)) m := by
  obtain ⟨F, hF, hrank, hdisj, hmem⟩ :=
    exists_finiteDimensional_disjoint_ker_of_hasFiniteRange_commutator X T hcomm
  have hAI : IsAlmostInvariant X (LinearMap.ker (T : E →ₗ[ℂ] E)) := ⟨F, hF, hdisj, hmem⟩
  obtain ⟨m, hm⟩ := hAI.exists_defect
  exact ⟨m, (hm.finrank_le hF hdisj hmem).trans hrank, hm⟩

/-- If $X T - T X$ has finite range, then $X T - T X$ is a compact operator. -/
theorem isCompactOperator_commutator_of_hasFiniteRange (X T : E →L[ℂ] E)
    (hcomm : (X ∘L T - T ∘L X : E →ₗ[ℂ] E).HasFiniteRange) :
    IsCompactOperator (X ∘L T - T ∘L X) :=
  hcomm.isCompactOperator

/-- When $X$ and $T$ commute, $\ker T$ is $X$-invariant (defect $0$). -/
theorem isAlmostInvariantWithDefect_ker_zero_of_commute {X T : E →L[ℂ] E} (h : Commute X T) :
    IsAlmostInvariantWithDefect X (LinearMap.ker (T : E →ₗ[ℂ] E)) 0 := by
  rw [isAlmostInvariantWithDefect_zero_iff]
  intro x hx
  have hTx : T x = 0 := hx
  change T (X x) = 0
  have heq := congrArg (fun S : E →L[ℂ] E ↦ S x) h.eq
  simp only [mul_apply_eq_comp] at heq
  rw [← heq, hTx, map_zero]

end FiniteRankCommutator

section OrthogonalAlmostInvariant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- On a complex Hilbert space, for any closed almost $X$-invariant subspace $M$ with defect $m$,
the defect subspace $F$ can be chosen orthogonal to $M$ ($F \subseteq M^\perp$). -/
theorem IsAlmostInvariantWithDefect.exists_orthogonal {X : E →L[ℂ] E} {M : Submodule ℂ E} {m : ℕ}
    (hM : IsClosed (M : Set E)) (h : IsAlmostInvariantWithDefect X M m) :
    ∃ F : Submodule ℂ E, FiniteDimensional ℂ F ∧ Module.finrank ℂ F = m ∧ F ≤ Mᗮ ∧
      Disjoint M F ∧ ∀ x ∈ M, X x ∈ M ⊔ F := by
  have : CompleteSpace M := hM.completeSpace_coe
  rcases h with ⟨F₀, hF₀, hrank₀, -, hmem₀, hmin⟩
  let F : Submodule ℂ E := F₀.map (Mᗮ.starProjection : E →ₗ[ℂ] E)
  have : FiniteDimensional ℂ F₀ := hF₀
  have hF_fin : FiniteDimensional ℂ F := inferInstance
  have hF_orth : F ≤ Mᗮ := by rintro _ ⟨y, -, rfl⟩; exact Submodule.starProjection_apply_mem Mᗮ y
  have hF_disj : Disjoint M F := M.orthogonal_disjoint.mono_right hF_orth
  have hF_mem : ∀ x ∈ M, X x ∈ M ⊔ F := by
    intro x hx
    rcases Submodule.mem_sup.mp (hmem₀ x hx) with ⟨u, huM, v, hvF₀, huv⟩
    have hv_split : v = M.starProjection v + Mᗮ.starProjection v := by
      rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
    rw [show X x = (u + M.starProjection v) + Mᗮ.starProjection v by
      rw [← huv, add_assoc, ← hv_split]]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (M.add_mem huM (Submodule.starProjection_apply_mem M v)))
      (Submodule.mem_sup_right ⟨v, hvF₀, rfl⟩)
  have hle : Module.finrank ℂ F ≤ m :=
    (Submodule.finrank_map_le (Mᗮ.starProjection : E →ₗ[ℂ] E) F₀).trans_eq hrank₀
  exact ⟨F, hF_fin, le_antisymm hle (hmin F hF_fin hF_disj hF_mem), hF_orth, hF_disj, hF_mem⟩

/-- **Hilbert-space finite-rank commutator theorem.** If $X T - T X$ has finite range, then there
exists a finite-dimensional subspace $F \subseteq (\ker T)^\perp$ with
$\dim F \le \dim \mathrm{ran}(X T - T X)$ such that $X(\ker T) \subseteq \ker T \sqcup F$. -/
theorem exists_orthogonal_almostInvariant_of_hasFiniteRange_commutator (X T : E →L[ℂ] E)
    (hcomm : (X ∘L T - T ∘L X : E →ₗ[ℂ] E).HasFiniteRange) :
    ∃ F : Submodule ℂ E, FiniteDimensional ℂ F ∧
      Module.finrank ℂ F ≤
        Module.finrank ℂ (LinearMap.range (X ∘L T - T ∘L X : E →ₗ[ℂ] E)) ∧
      F ≤ (LinearMap.ker (T : E →ₗ[ℂ] E))ᗮ ∧ Disjoint (LinearMap.ker (T : E →ₗ[ℂ] E)) F ∧
      ∀ f ∈ LinearMap.ker (T : E →ₗ[ℂ] E), X f ∈ LinearMap.ker (T : E →ₗ[ℂ] E) ⊔ F := by
  obtain ⟨m, hm_le, hm⟩ :=
    exists_almostInvariantWithDefect_le_of_hasFiniteRange_commutator X T hcomm
  obtain ⟨F, hF_fin, hF_rank, hF_orth, hF_disj, hF_mem⟩ := hm.exists_orthogonal T.isClosed_ker
  exact ⟨F, hF_fin, hF_rank.symm ▸ hm_le, hF_orth, hF_disj, hF_mem⟩

/-- Hilbert-space finite-rank commutator theorem realizing the minimal defect $m$ on an orthogonal
defect subspace $F \subseteq (\ker T)^\perp$. -/
theorem exists_orthogonal_almostInvariantWithDefect_le_of_hasFiniteRange_commutator
    (X T : E →L[ℂ] E) (hcomm : (X ∘L T - T ∘L X : E →ₗ[ℂ] E).HasFiniteRange) :
    ∃ (m : ℕ) (F : Submodule ℂ E),
      m ≤ Module.finrank ℂ (LinearMap.range (X ∘L T - T ∘L X : E →ₗ[ℂ] E)) ∧
      IsAlmostInvariantWithDefect X (LinearMap.ker (T : E →ₗ[ℂ] E)) m ∧
      FiniteDimensional ℂ F ∧ Module.finrank ℂ F = m ∧
      F ≤ (LinearMap.ker (T : E →ₗ[ℂ] E))ᗮ ∧ Disjoint (LinearMap.ker (T : E →ₗ[ℂ] E)) F ∧
      ∀ f ∈ LinearMap.ker (T : E →ₗ[ℂ] E), X f ∈ LinearMap.ker (T : E →ₗ[ℂ] E) ⊔ F := by
  obtain ⟨m, hm_le, hm⟩ :=
    exists_almostInvariantWithDefect_le_of_hasFiniteRange_commutator X T hcomm
  obtain ⟨F, hF_fin, hF_rank, hF_orth, hF_disj, hF_mem⟩ := hm.exists_orthogonal T.isClosed_ker
  exact ⟨m, F, hm_le, hm, hF_fin, hF_rank, hF_orth, hF_disj, hF_mem⟩

end OrthogonalAlmostInvariant

/-! ### 2. Nearly $X$-Invariant Subspaces with Respect to $\mathcal{N}$ -/

section NearlyInvariantWrt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A submodule $M \subseteq E$ is *nearly $X$-invariant with respect to $\mathcal{N}$* if
$M \subseteq \mathcal{N}$ and $x \in M$, $X x \in \mathcal{N}$ imply $X x \in M$. -/
def IsNearlyInvariantWrt (X : E →L[ℂ] E) (M N : Submodule ℂ E) : Prop :=
  M ≤ N ∧ ∀ x ∈ M, X x ∈ N → X x ∈ M

/-- Definitional unfolding of `IsNearlyInvariantWrt`. -/
theorem isNearlyInvariantWrt_def (X : E →L[ℂ] E) (M N : Submodule ℂ E) :
    IsNearlyInvariantWrt X M N = (M ≤ N ∧ ∀ x ∈ M, X x ∈ N → X x ∈ M) := (rfl)

theorem isNearlyInvariantWrt_iff (X : E →L[ℂ] E) (M N : Submodule ℂ E) :
    IsNearlyInvariantWrt X M N ↔ M ≤ N ∧ ∀ x ∈ M, X x ∈ N → X x ∈ M := Iff.rfl

/-- Defect-$m$ version of `IsNearlyInvariantWrt`. -/
def IsNearlyInvariantWrtWithDefect (X : E →L[ℂ] E) (M N : Submodule ℂ E) (m : ℕ) : Prop :=
  M ≤ N ∧ ∃ F : Submodule ℂ E, FiniteDimensional ℂ F ∧ Module.finrank ℂ F = m ∧ Disjoint M F ∧
    (∀ x ∈ M, X x ∈ N → X x ∈ M ⊔ F) ∧ ∀ F' : Submodule ℂ E, FiniteDimensional ℂ F' →
      Disjoint M F' → (∀ x ∈ M, X x ∈ N → X x ∈ M ⊔ F') → m ≤ Module.finrank ℂ F'

/-- Definitional unfolding of `IsNearlyInvariantWrtWithDefect`. -/
theorem isNearlyInvariantWrtWithDefect_def (X : E →L[ℂ] E) (M N : Submodule ℂ E) (m : ℕ) :
    IsNearlyInvariantWrtWithDefect X M N m =
      (M ≤ N ∧ ∃ F : Submodule ℂ E, FiniteDimensional ℂ F ∧ Module.finrank ℂ F = m ∧
        Disjoint M F ∧ (∀ x ∈ M, X x ∈ N → X x ∈ M ⊔ F) ∧ ∀ F' : Submodule ℂ E,
          FiniteDimensional ℂ F' → Disjoint M F' → (∀ x ∈ M, X x ∈ N → X x ∈ M ⊔ F') →
            m ≤ Module.finrank ℂ F') := (rfl)

theorem isNearlyInvariantWrtWithDefect_iff (X : E →L[ℂ] E) (M N : Submodule ℂ E) (m : ℕ) :
    IsNearlyInvariantWrtWithDefect X M N m ↔
      M ≤ N ∧ ∃ F : Submodule ℂ E, FiniteDimensional ℂ F ∧ Module.finrank ℂ F = m ∧
        Disjoint M F ∧ (∀ x ∈ M, X x ∈ N → X x ∈ M ⊔ F) ∧ ∀ F' : Submodule ℂ E,
          FiniteDimensional ℂ F' → Disjoint M F' → (∀ x ∈ M, X x ∈ N → X x ∈ M ⊔ F') →
            m ≤ Module.finrank ℂ F' := Iff.rfl

/-- Near invariance w.r.t. $\mathcal{N}$ with defect $0$ is exact near invariance w.r.t.
$\mathcal{N}$. -/
theorem isNearlyInvariantWrtWithDefect_zero_iff (X : E →L[ℂ] E) (M N : Submodule ℂ E) :
    IsNearlyInvariantWrtWithDefect X M N 0 ↔ IsNearlyInvariantWrt X M N := by
  refine ⟨fun ⟨hMN, _, _, hr, _, hmem, _⟩ ↦
      ⟨hMN, fun x hx hXN ↦ by simpa [Submodule.finrank_eq_zero.mp hr] using hmem x hx hXN⟩,
    fun ⟨hMN, hmem⟩ ↦ ⟨hMN, ⊥, inferInstance, finrank_bot ℂ E, disjoint_bot_right,
      fun x hx hXN ↦ by simpa using hmem x hx hXN, fun _ _ _ _ ↦ Nat.zero_le _⟩⟩

/-- Uniqueness of the defect for nearly $X$-invariant subspaces w.r.t. $\mathcal{N}$. -/
theorem IsNearlyInvariantWrtWithDefect.unique {X : E →L[ℂ] E} {M N : Submodule ℂ E} {m₁ m₂ : ℕ}
    (h₁ : IsNearlyInvariantWrtWithDefect X M N m₁)
    (h₂ : IsNearlyInvariantWrtWithDefect X M N m₂) : m₁ = m₂ := by
  rcases h₁ with ⟨_, _, hF₁, hr₁, hd₁, hm₁, hmin₁⟩
  rcases h₂ with ⟨_, _, hF₂, hr₂, hd₂, hm₂, hmin₂⟩
  exact le_antisymm (hr₂ ▸ hmin₁ _ hF₂ hd₂ hm₂) (hr₁ ▸ hmin₂ _ hF₁ hd₁ hm₁)

/-- Every subspace $N$ is nearly $X$-invariant with respect to itself. -/
theorem isNearlyInvariantWrt_self (X : E →L[ℂ] E) (N : Submodule ℂ E) :
    IsNearlyInvariantWrt X N N :=
  ⟨le_rfl, fun _ _ hx ↦ hx⟩

/-- The zero subspace $\bot$ is nearly $X$-invariant with respect to every $N$. -/
theorem isNearlyInvariantWrt_bot (X : E →L[ℂ] E) (N : Submodule ℂ E) :
    IsNearlyInvariantWrt X ⊥ N :=
  ⟨bot_le, fun x hx _ ↦ by rw [Submodule.mem_bot] at hx ⊢; simp [hx]⟩

/-- Near invariance with respect to $\top$ is exact $X$-invariance. -/
theorem isNearlyInvariantWrt_top_iff (X : E →L[ℂ] E) (M : Submodule ℂ E) :
    IsNearlyInvariantWrt X M ⊤ ↔ M ∈ Module.End.invtSubmodule X.toLinearMap :=
  ⟨fun h _ hx ↦ h.2 _ hx Submodule.mem_top, fun h ↦ ⟨le_top, fun _ hx _ ↦ h hx⟩⟩

/-- Near invariance with respect to $\top$ with defect $m$ is almost invariance with defect $m$. -/
theorem isNearlyInvariantWrtWithDefect_top_iff (X : E →L[ℂ] E) (M : Submodule ℂ E) (m : ℕ) :
    IsNearlyInvariantWrtWithDefect X M ⊤ m ↔ IsAlmostInvariantWithDefect X M m := by
  simp [isNearlyInvariantWrtWithDefect_iff, isAlmostInvariantWithDefect_iff]

/-- When $M \subseteq \mathcal{N}$ and $X(M) \subseteq \mathcal{N}$, almost invariance of $M$
with defect $m$ coincides with near invariance w.r.t. $\mathcal{N}$ with defect $m$. -/
theorem isNearlyInvariantWrtWithDefect_of_isAlmostInvariantWithDefect {X : E →L[ℂ] E}
    {M N : Submodule ℂ E} {m : ℕ} (hMN : M ≤ N) (hXN : ∀ x ∈ M, X x ∈ N) :
    IsAlmostInvariantWithDefect X M m ↔ IsNearlyInvariantWrtWithDefect X M N m := by
  have hmem_iff (F' : Submodule ℂ E) :
      (∀ x ∈ M, X x ∈ M ⊔ F') ↔ (∀ x ∈ M, X x ∈ N → X x ∈ M ⊔ F') :=
    ⟨fun h x hx _ ↦ h x hx, fun h x hx ↦ h x hx (hXN x hx)⟩
  constructor
  · rintro ⟨F, hF, hr, hd, hm, hmin⟩
    exact ⟨hMN, F, hF, hr, hd, (hmem_iff F).mp hm,
      fun F' hF' hd' hm' ↦ hmin F' hF' hd' ((hmem_iff F').mpr hm')⟩
  · rintro ⟨-, F, hF, hr, hd, hm, hmin⟩
    exact ⟨F, hF, hr, hd, (hmem_iff F).mpr hm,
      fun F' hF' hd' hm' ↦ hmin F' hF' hd' ((hmem_iff F').mp hm')⟩

/-- Intersection of nearly $X$-invariant subspaces w.r.t. $\mathcal{N}$. -/
theorem IsNearlyInvariantWrt.inf {X : E →L[ℂ] E} {M₁ M₂ N : Submodule ℂ E}
    (h₁ : IsNearlyInvariantWrt X M₁ N) (h₂ : IsNearlyInvariantWrt X M₂ N) :
    IsNearlyInvariantWrt X (M₁ ⊓ M₂) N :=
  ⟨inf_le_left.trans h₁.1, fun _ hx hxN ↦ ⟨h₁.2 _ hx.1 hxN, h₂.2 _ hx.2 hxN⟩⟩

/-- Nonempty arbitrary intersection of nearly $X$-invariant subspaces w.r.t. $\mathcal{N}$. -/
theorem IsNearlyInvariantWrt.iInf {ι : Sort*} [Nonempty ι] {X : E →L[ℂ] E}
    {M : ι → Submodule ℂ E} {N : Submodule ℂ E} (h : ∀ i, IsNearlyInvariantWrt X (M i) N) :
    IsNearlyInvariantWrt X (⨅ i, M i) N := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨(iInf_le M i₀).trans (h i₀).1, fun x hx hxN ↦ ?_⟩
  rw [Submodule.mem_iInf] at hx ⊢
  exact fun i ↦ (h i).2 x (hx i) hxN

/-- Shrinking $\mathcal{N}$ (while keeping $M \subseteq \mathcal{N}_1$) preserves near
$X$-invariance. -/
theorem IsNearlyInvariantWrt.antitone_right {X : E →L[ℂ] E} {M N₁ N₂ : Submodule ℂ E}
    (hMN₁ : M ≤ N₁) (hN : N₁ ≤ N₂) (h : IsNearlyInvariantWrt X M N₂) :
    IsNearlyInvariantWrt X M N₁ :=
  ⟨hMN₁, fun x hx hxN₁ ↦ h.2 x hx (hN hxN₁)⟩

/-- Shifting by a scalar multiple of the identity preserves near invariance w.r.t. $\mathcal{N}$. -/
theorem isNearlyInvariantWrt_add_smul_id_iff (X : E →L[ℂ] E) (M N : Submodule ℂ E) (c : ℂ) :
    IsNearlyInvariantWrt (c • ContinuousLinearMap.id ℂ E + X) M N ↔ IsNearlyInvariantWrt X M N := by
  refine ⟨fun ⟨hMN, h⟩ ↦ ⟨hMN, fun x hx hxN ↦ ?_⟩, fun ⟨hMN, h⟩ ↦ ⟨hMN, fun x hx hxN ↦ ?_⟩⟩
  · have hsub : (c • ContinuousLinearMap.id ℂ E + X) x - c • x = X x := by simp
    exact hsub ▸ M.sub_mem (h x hx (by simpa using N.add_mem (N.smul_mem c (hMN hx)) hxN))
      (M.smul_mem c hx)
  · have hxN' : X x ∈ N := (add_sub_cancel_left (c • x) (X x)) ▸
      N.sub_mem (by simpa using hxN) (N.smul_mem c (hMN hx))
    simpa using M.add_mem (M.smul_mem c hx) (h x hx hxN')

/-- Subtracting a scalar multiple of the identity preserves near invariance w.r.t. $\mathcal{N}$. -/
theorem isNearlyInvariantWrt_sub_smul_id_iff (X : E →L[ℂ] E) (M N : Submodule ℂ E) (c : ℂ) :
    IsNearlyInvariantWrt (X - c • ContinuousLinearMap.id ℂ E) M N ↔ IsNearlyInvariantWrt X M N := by
  rw [show X - c • ContinuousLinearMap.id ℂ E = (-c) • ContinuousLinearMap.id ℂ E + X by
    ext x; simp [sub_eq_add_neg, add_comm], isNearlyInvariantWrt_add_smul_id_iff]

end NearlyInvariantWrt

section NearlyInvariantWrtHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Compressed-projection characterization of near $X$-invariance w.r.t. a subspace $\mathcal{N}$
admitting an orthogonal projection (in particular, any closed subspace of a Hilbert space). -/
theorem isNearlyInvariantWrt_iff_starProjection (X : E →L[ℂ] E) {M N : Submodule ℂ E}
    [N.HasOrthogonalProjection] :
    IsNearlyInvariantWrt X M N ↔ M ≤ N ∧ ∀ x ∈ M, X x ∈ N → N.starProjection (X x) ∈ M := by
  refine and_congr Iff.rfl ⟨fun h x hx hxN ↦ ?_, fun h x hx hxN ↦ ?_⟩
  · rw [Submodule.starProjection_eq_self_iff.mpr hxN]; exact h x hx hxN
  · rw [← Submodule.starProjection_eq_self_iff.mpr hxN]; exact h x hx hxN

/-- Compressed-projection characterization of near $X$-invariance with defect $m$. -/
theorem isNearlyInvariantWrtWithDefect_iff_starProjection (X : E →L[ℂ] E) {M N : Submodule ℂ E}
    [N.HasOrthogonalProjection] (m : ℕ) :
    IsNearlyInvariantWrtWithDefect X M N m ↔
      M ≤ N ∧ ∃ F : Submodule ℂ E, FiniteDimensional ℂ F ∧ Module.finrank ℂ F = m ∧
        Disjoint M F ∧ (∀ x ∈ M, X x ∈ N → N.starProjection (X x) ∈ M ⊔ F) ∧
        ∀ F' : Submodule ℂ E, FiniteDimensional ℂ F' → Disjoint M F' →
          (∀ x ∈ M, X x ∈ N → N.starProjection (X x) ∈ M ⊔ F') → m ≤ Module.finrank ℂ F' := by
  have hmem_iff (F' : Submodule ℂ E) :
      (∀ x ∈ M, X x ∈ N → X x ∈ M ⊔ F') ↔
        (∀ x ∈ M, X x ∈ N → N.starProjection (X x) ∈ M ⊔ F') :=
    forall₂_congr fun _ _ ↦ forall_congr' fun hxN ↦ by
      rw [Submodule.starProjection_eq_self_iff.mpr hxN]
  simp only [isNearlyInvariantWrtWithDefect_iff, hmem_iff]

/-- Compressed-projection characterization for a `ClosedSubmodule ℂ E` of a Hilbert space. -/
theorem isNearlyInvariantWrt_iff_starProjection_closedSubmodule [CompleteSpace E] (X : E →L[ℂ] E)
    (M : Submodule ℂ E) (N : ClosedSubmodule ℂ E) :
    IsNearlyInvariantWrt X M N ↔
      M ≤ (N : Submodule ℂ E) ∧ ∀ x ∈ M, X x ∈ N → (N : Submodule ℂ E).starProjection (X x) ∈ M :=
  isNearlyInvariantWrt_iff_starProjection X

end NearlyInvariantWrtHilbert

/-! ### 3. $\mathcal{N}$-Stability -/

section SubspaceStableIn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A nonzero submodule $A \subseteq E$ witnesses *$\mathcal{N}$-stability* under $X$ if
$A \ne \bot$, $A \subseteq \mathcal{N}$, and $X(A) \subseteq \mathcal{N}$. -/
def IsSubspaceStableIn (X : E →L[ℂ] E) (A N : Submodule ℂ E) : Prop :=
  A ≠ ⊥ ∧ A ≤ N ∧ ∀ x ∈ A, X x ∈ N

/-- Definitional unfolding of `IsSubspaceStableIn`. -/
theorem isSubspaceStableIn_def (X : E →L[ℂ] E) (A N : Submodule ℂ E) :
    IsSubspaceStableIn X A N = (A ≠ ⊥ ∧ A ≤ N ∧ ∀ x ∈ A, X x ∈ N) :=
  (rfl)

theorem isSubspaceStableIn_iff (X : E →L[ℂ] E) (A N : Submodule ℂ E) :
    IsSubspaceStableIn X A N ↔ A ≠ ⊥ ∧ A ≤ N ∧ ∀ x ∈ A, X x ∈ N :=
  Iff.rfl

/-- The zero subspace never witnesses $\mathcal{N}$-stability. -/
theorem not_isSubspaceStableIn_bot (X : E →L[ℂ] E) (N : Submodule ℂ E) :
    ¬ IsSubspaceStableIn X ⊥ N :=
  fun h ↦ h.1 rfl

/-- Any nonzero $X$-invariant subspace $N$ satisfies `IsSubspaceStableIn X N N`. -/
theorem isSubspaceStableIn_self {X : E →L[ℂ] E} {N : Submodule ℂ E} (hN_ne : N ≠ ⊥)
    (hN_inv : N ∈ Module.End.invtSubmodule X.toLinearMap) : IsSubspaceStableIn X N N :=
  ⟨hN_ne, le_rfl, fun _ hx ↦ hN_inv hx⟩

/-- Enlarging $\mathcal{N}$ preserves `IsSubspaceStableIn X A`. -/
theorem IsSubspaceStableIn.mono_right {X : E →L[ℂ] E} {A N₁ N₂ : Submodule ℂ E}
    (hN : N₁ ≤ N₂) (h : IsSubspaceStableIn X A N₁) : IsSubspaceStableIn X A N₂ :=
  ⟨h.1, h.2.1.trans hN, fun x hx ↦ hN (h.2.2 x hx)⟩

/-- Shrinking $A$ to a nonzero submodule preserves `IsSubspaceStableIn X · N`. -/
theorem IsSubspaceStableIn.of_le_ne_bot {X : E →L[ℂ] E} {A A' N : Submodule ℂ E}
    (hA' : A' ≠ ⊥) (hle : A' ≤ A) (h : IsSubspaceStableIn X A N) : IsSubspaceStableIn X A' N :=
  ⟨hA', hle.trans h.2.1, fun x hx ↦ h.2.2 x (hle hx)⟩

/-- Combining $\mathcal{N}$-stability of $A \subseteq M$ with near $X$-invariance of $M$ w.r.t.
$\mathcal{N}$ yields $X(A) \subseteq M$. -/
theorem IsSubspaceStableIn.apply_mem_of_isNearlyInvariantWrt {X : E →L[ℂ] E}
    {A M N : Submodule ℂ E} (hA : IsSubspaceStableIn X A N) (hM : IsNearlyInvariantWrt X M N)
    (hAM : A ≤ M) : ∀ x ∈ A, X x ∈ M :=
  fun x hx ↦ hM.2 x (hAM hx) (hA.2.2 x hx)

/-- Unconditional commutator invariance: every $x \in \ker T \cap \ker(X T - T X)$ satisfies
$X x \in \ker T$. -/
theorem mem_ker_apply_of_mem_ker_inf_commutator (X T : E →L[ℂ] E) :
    ∀ x ∈ LinearMap.ker (T : E →ₗ[ℂ] E) ⊓ LinearMap.ker (X ∘L T - T ∘L X : E →ₗ[ℂ] E),
      X x ∈ LinearMap.ker (T : E →ₗ[ℂ] E) := by
  rintro x ⟨hxT, hxC⟩
  have hTx : T x = 0 := hxT
  have hCx : X (T x) - T (X x) = 0 := hxC
  change T (X x) = 0
  rw [hTx, map_zero, zero_sub, neg_eq_zero] at hCx; exact hCx

/-- **Commutator $\mathcal{N}$-stability.** If $M = \ker T \cap \ker(X T - T X) \ne \bot$, then
$M$ witnesses $(\ker T)$-stability under $X$. -/
theorem isSubspaceStableIn_ker_commute (X T : E →L[ℂ] E)
    (hM : LinearMap.ker (T : E →ₗ[ℂ] E) ⊓
      LinearMap.ker (X ∘L T - T ∘L X : E →ₗ[ℂ] E) ≠ ⊥) :
    IsSubspaceStableIn X
      (LinearMap.ker (T : E →ₗ[ℂ] E) ⊓ LinearMap.ker (X ∘L T - T ∘L X : E →ₗ[ℂ] E))
      (LinearMap.ker (T : E →ₗ[ℂ] E)) :=
  ⟨hM, inf_le_left, mem_ker_apply_of_mem_ker_inf_commutator X T⟩

/-- When $X$ and $T$ commute and $\ker T \ne \bot$, $\ker T$ witnesses $(\ker T)$-stability
under $X$. -/
theorem isSubspaceStableIn_ker_of_commute {X T : E →L[ℂ] E} (h : Commute X T)
    (hker : LinearMap.ker (T : E →ₗ[ℂ] E) ≠ ⊥) :
    IsSubspaceStableIn X (LinearMap.ker (T : E →ₗ[ℂ] E)) (LinearMap.ker (T : E →ₗ[ℂ] E)) :=
  isSubspaceStableIn_self hker ((isAlmostInvariantWithDefect_zero_iff X _).mp
    (isAlmostInvariantWithDefect_ker_zero_of_commute h))

end SubspaceStableIn

/-! ### 4. Hardy Space Specializations (`TauCeti.HardySpace`) -/

section HardySpaceNearInvariance

/-- The adjoint of `TauCeti.hardyShift` is the Toeplitz operator of `fourierLp ∞ (-1)`. -/
theorem adjoint_hardyShift_eq_toeplitz :
    ContinuousLinearMap.adjoint TauCeti.hardyShift =
      TauCeti.toeplitz (fourierLp (T := 1) ∞ (-1)) := by
  rw [TauCeti.hardyShift_def, ← TauCeti.toeplitz_fourierLp_neg 1]

/-- Left-invertibility of `TauCeti.hardyShift`: $S^* S = I_{H^2}$. -/
theorem adjoint_hardyShift_comp_hardyShift :
    ContinuousLinearMap.adjoint TauCeti.hardyShift ∘L TauCeti.hardyShift =
      ContinuousLinearMap.id ℂ TauCeti.HardySpace :=
  (ContinuousLinearMap.isometry_iff_adjoint_comp_self TauCeti.hardyShift).mp
    TauCeti.isometry_hardyShift

/-- Ambient `L²` formula for `ContinuousLinearMap.adjoint TauCeti.hardyShift`. -/
theorem coe_adjoint_hardyShift_apply (f : TauCeti.HardySpace) :
    ((ContinuousLinearMap.adjoint TauCeti.hardyShift f : TauCeti.HardySpace) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      TauCeti.hardySubmodule.starProjection (fourierLp (T := 1) ∞ (-1) •
        (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
  rw [adjoint_hardyShift_eq_toeplitz, TauCeti.coe_toeplitz_apply]

/-- Multiplying $f \in H^2(\mathbb{T})$ by $\bar{z} = e_{-1}$ lands in $H^2(\mathbb{T})$ iff
$F_f(0) = 0$. -/
theorem fourierLp_neg_one_smul_mem_hardySubmodule_iff (f : TauCeti.HardySpace) :
    (fourierLp (T := 1) ∞ (-1) • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) ∈
        TauCeti.hardySubmodule ↔ f.diskFunction 0 = 0 := by
  rw [TauCeti.mem_hardySubmodule_iff, TauCeti.HardySpace.diskFunction_apply_zero]
  refine ⟨fun h ↦ by simpa using h (-1) (by norm_num), fun h0 n hn ↦ ?_⟩
  rw [TauCeti.fourierCoeff_fourierLp_smul]
  by_cases hneg1 : n = -1
  · subst hneg1; simpa using h0
  · exact TauCeti.HardySpace.fourierCoeff_eq_zero f (by omega)

private lemma multiplicationOperator_fourierLp_neg_one_mem_hardySubmodule_iff
    (f : TauCeti.HardySpace) :
    Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1))
        (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ∈ TauCeti.hardySubmodule ↔
      f.diskFunction 0 = 0 := by
  rw [Lp.multiplicationOperator_apply]; exact fourierLp_neg_one_smul_mem_hardySubmodule_iff f

/-- When $F_f(0) = 0$, the backward shift acts on ambient $L^2(\mathbb{T})$ directly as
multiplication by $e_{-1}$. -/
theorem coe_adjoint_hardyShift_eq_of_diskFunction_zero {f : TauCeti.HardySpace}
    (hf : f.diskFunction 0 = 0) :
    ((ContinuousLinearMap.adjoint TauCeti.hardyShift f : TauCeti.HardySpace) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      fourierLp (T := 1) ∞ (-1) • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  rw [coe_adjoint_hardyShift_apply, Submodule.starProjection_eq_self_iff.mpr
    ((fourierLp_neg_one_smul_mem_hardySubmodule_iff f).mpr hf)]

private lemma star_toCircle_eq_fourier_neg_one (t : UnitAddCircle) :
    starRingEnd ℂ (AddCircle.toCircle t : ℂ) = fourier (T := 1) (-1 : ℤ) t := by
  rw [fourier_apply, neg_one_zsmul, AddCircle.toCircle_neg, Circle.coe_inv]
  exact eq_inv_of_mul_eq_one_left (by simp [Complex.conj_mul', Circle.norm_coe])

private lemma ae_conj_z_mul_eq_iff (f g : TauCeti.HardySpace) :
    (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), starRingEnd ℂ (AddCircle.toCircle t : ℂ) *
        (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
          (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) ↔
      f.diskFunction 0 = 0 ∧ ContinuousLinearMap.adjoint TauCeti.hardyShift f = g := by
  have hL2 :
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), starRingEnd ℂ (AddCircle.toCircle t : ℂ) *
          (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
            (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) ↔
        fourierLp (T := 1) ∞ (-1) • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
          (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
    refine ⟨fun h ↦ Lp.ext ?_, fun h ↦ ?_⟩
    · filter_upwards [TauCeti.coeFn_fourierLp_smul (T := 1) (-1)
        (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))), h] with t ht hm
      rw [ht, ← star_toCircle_eq_fourier_neg_one t, hm]
    · filter_upwards [TauCeti.coeFn_fourierLp_smul (T := 1) (-1)
        (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))] with t ht
      rw [star_toCircle_eq_fourier_neg_one t, ← ht, h]
  rw [hL2]
  refine ⟨fun h ↦ ?_, fun ⟨hf0, h⟩ ↦ h ▸ (coe_adjoint_hardyShift_eq_of_diskFunction_zero hf0).symm⟩
  have hf0 : f.diskFunction 0 = 0 :=
    (fourierLp_neg_one_smul_mem_hardySubmodule_iff f).mp (h ▸ g.2)
  exact ⟨hf0, Subtype.ext <| by rw [coe_adjoint_hardyShift_eq_of_diskFunction_zero hf0, h]⟩

/-- A proper subspace $M \subsetneq H^2(\mathbb{T})$ is *nearly backward-shift invariant* if
$f \in M$ and $F_f(0) = 0$ imply $S^* f \in M$. -/
def IsNearlyBackwardShiftInvariant (M : Submodule ℂ TauCeti.HardySpace) : Prop :=
  M ≠ ⊤ ∧ ∀ f ∈ M, f.diskFunction 0 = 0 → ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ M

/-- Definitional unfolding of `IsNearlyBackwardShiftInvariant`. -/
theorem isNearlyBackwardShiftInvariant_def (M : Submodule ℂ TauCeti.HardySpace) :
    IsNearlyBackwardShiftInvariant M = (M ≠ ⊤ ∧ ∀ f ∈ M, f.diskFunction 0 = 0 →
      ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ M) :=
  (rfl)

theorem isNearlyBackwardShiftInvariant_iff (M : Submodule ℂ TauCeti.HardySpace) :
    IsNearlyBackwardShiftInvariant M ↔ (M ≠ ⊤ ∧ ∀ f ∈ M, f.diskFunction 0 = 0 →
      ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ M) :=
  Iff.rfl

/-- Defect-$m$ version of `IsNearlyBackwardShiftInvariant`. -/
def IsNearlyBackwardShiftInvariantWithDefect (M : Submodule ℂ TauCeti.HardySpace) (m : ℕ) :
    Prop :=
  M ≠ ⊤ ∧ ∃ F : Submodule ℂ TauCeti.HardySpace, FiniteDimensional ℂ F ∧
    Module.finrank ℂ F = m ∧ Disjoint M F ∧ (∀ f ∈ M, f.diskFunction 0 = 0 →
      ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ M ⊔ F) ∧
    ∀ F' : Submodule ℂ TauCeti.HardySpace, FiniteDimensional ℂ F' → Disjoint M F' →
      (∀ f ∈ M, f.diskFunction 0 = 0 →
        ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ M ⊔ F') → m ≤ Module.finrank ℂ F'

/-- Definitional unfolding of `IsNearlyBackwardShiftInvariantWithDefect`. -/
theorem isNearlyBackwardShiftInvariantWithDefect_def (M : Submodule ℂ TauCeti.HardySpace)
    (m : ℕ) :
    IsNearlyBackwardShiftInvariantWithDefect M m =
      (M ≠ ⊤ ∧ ∃ F : Submodule ℂ TauCeti.HardySpace, FiniteDimensional ℂ F ∧
        Module.finrank ℂ F = m ∧ Disjoint M F ∧ (∀ f ∈ M, f.diskFunction 0 = 0 →
          ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ M ⊔ F) ∧
        ∀ F' : Submodule ℂ TauCeti.HardySpace, FiniteDimensional ℂ F' → Disjoint M F' →
          (∀ f ∈ M, f.diskFunction 0 = 0 →
            ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ M ⊔ F') →
          m ≤ Module.finrank ℂ F') :=
  (rfl)

theorem isNearlyBackwardShiftInvariantWithDefect_iff (M : Submodule ℂ TauCeti.HardySpace)
    (m : ℕ) :
    IsNearlyBackwardShiftInvariantWithDefect M m ↔
      M ≠ ⊤ ∧ ∃ F : Submodule ℂ TauCeti.HardySpace, FiniteDimensional ℂ F ∧
        Module.finrank ℂ F = m ∧ Disjoint M F ∧ (∀ f ∈ M, f.diskFunction 0 = 0 →
          ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ M ⊔ F) ∧
        ∀ F' : Submodule ℂ TauCeti.HardySpace, FiniteDimensional ℂ F' → Disjoint M F' →
          (∀ f ∈ M, f.diskFunction 0 = 0 →
            ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ M ⊔ F') →
          m ≤ Module.finrank ℂ F' :=
  Iff.rfl

/-- Near backward-shift invariance with defect $0$ is exact near backward-shift invariance. -/
theorem isNearlyBackwardShiftInvariantWithDefect_zero_iff (M : Submodule ℂ TauCeti.HardySpace) :
    IsNearlyBackwardShiftInvariantWithDefect M 0 ↔ IsNearlyBackwardShiftInvariant M := by
  refine ⟨fun ⟨hM, _, _, hr, _, hm, _⟩ ↦
      ⟨hM, fun f hf hf0 ↦ by simpa [Submodule.finrank_eq_zero.mp hr] using hm f hf hf0⟩,
    fun ⟨hM, hm⟩ ↦ ⟨hM, ⊥, inferInstance, finrank_bot ℂ TauCeti.HardySpace, disjoint_bot_right,
      fun f hf hf0 ↦ by simpa using hm f hf hf0, fun _ _ _ _ ↦ Nat.zero_le _⟩⟩

/-- Uniqueness of the defect for nearly backward-shift invariant subspaces. -/
theorem IsNearlyBackwardShiftInvariantWithDefect.unique {M : Submodule ℂ TauCeti.HardySpace}
    {m₁ m₂ : ℕ} (h₁ : IsNearlyBackwardShiftInvariantWithDefect M m₁)
    (h₂ : IsNearlyBackwardShiftInvariantWithDefect M m₂) : m₁ = m₂ := by
  rcases h₁ with ⟨_, F₁, hF₁, hr₁, hd₁, hm₁, hmin₁⟩
  rcases h₂ with ⟨_, F₂, hF₂, hr₂, hd₂, hm₂, hmin₂⟩
  exact le_antisymm (hr₂ ▸ hmin₁ F₂ hF₂ hd₂ hm₂) (hr₁ ▸ hmin₂ F₁ hF₁ hd₁ hm₁)

/-- A proper subspace $M \subsetneq H^2(\mathbb{T})$ is *nearly $\eta$-multiplier invariant* if
$f \in M$ and $g \in H^2(\mathbb{T})$ with $\eta f = g$ a.e. imply $g \in M$. -/
def IsNearlyMultiplierInvariant (M : Submodule ℂ TauCeti.HardySpace)
    (η : UnitAddCircle → ℂ) : Prop :=
  M ≠ ⊤ ∧ ∀ f ∈ M, ∀ g : TauCeti.HardySpace,
    (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), η t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t
      = (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) → g ∈ M

/-- Definitional unfolding of `IsNearlyMultiplierInvariant`. -/
theorem isNearlyMultiplierInvariant_def (M : Submodule ℂ TauCeti.HardySpace)
    (η : UnitAddCircle → ℂ) :
    IsNearlyMultiplierInvariant M η = (M ≠ ⊤ ∧ ∀ f ∈ M, ∀ g : TauCeti.HardySpace,
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        η t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
          (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) → g ∈ M) :=
  (rfl)

theorem isNearlyMultiplierInvariant_iff (M : Submodule ℂ TauCeti.HardySpace)
    (η : UnitAddCircle → ℂ) :
    IsNearlyMultiplierInvariant M η ↔ (M ≠ ⊤ ∧ ∀ f ∈ M, ∀ g : TauCeti.HardySpace,
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        η t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
          (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) → g ∈ M) :=
  Iff.rfl

/-- Defect-$m$ version of `IsNearlyMultiplierInvariant`. -/
def IsNearlyMultiplierInvariantWithDefect (M : Submodule ℂ TauCeti.HardySpace)
    (η : UnitAddCircle → ℂ) (m : ℕ) : Prop :=
  M ≠ ⊤ ∧ ∃ F : Submodule ℂ TauCeti.HardySpace, FiniteDimensional ℂ F ∧
    Module.finrank ℂ F = m ∧ Disjoint M F ∧ (∀ f ∈ M, ∀ g : TauCeti.HardySpace,
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        η t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
          (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) → g ∈ M ⊔ F) ∧
    ∀ F' : Submodule ℂ TauCeti.HardySpace, FiniteDimensional ℂ F' → Disjoint M F' →
      (∀ f ∈ M, ∀ g : TauCeti.HardySpace,
        (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
          η t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
            (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) → g ∈ M ⊔ F') →
      m ≤ Module.finrank ℂ F'

/-- Definitional unfolding of `IsNearlyMultiplierInvariantWithDefect`. -/
theorem isNearlyMultiplierInvariantWithDefect_def (M : Submodule ℂ TauCeti.HardySpace)
    (η : UnitAddCircle → ℂ) (m : ℕ) :
    IsNearlyMultiplierInvariantWithDefect M η m =
      (M ≠ ⊤ ∧ ∃ F : Submodule ℂ TauCeti.HardySpace, FiniteDimensional ℂ F ∧
        Module.finrank ℂ F = m ∧ Disjoint M F ∧ (∀ f ∈ M, ∀ g : TauCeti.HardySpace,
          (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
            η t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
              (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) → g ∈ M ⊔ F) ∧
        ∀ F' : Submodule ℂ TauCeti.HardySpace, FiniteDimensional ℂ F' → Disjoint M F' →
          (∀ f ∈ M, ∀ g : TauCeti.HardySpace,
            (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
              η t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
                (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) → g ∈ M ⊔ F') →
          m ≤ Module.finrank ℂ F') :=
  (rfl)

theorem isNearlyMultiplierInvariantWithDefect_iff (M : Submodule ℂ TauCeti.HardySpace)
    (η : UnitAddCircle → ℂ) (m : ℕ) :
    IsNearlyMultiplierInvariantWithDefect M η m ↔
      M ≠ ⊤ ∧ ∃ F : Submodule ℂ TauCeti.HardySpace, FiniteDimensional ℂ F ∧
        Module.finrank ℂ F = m ∧ Disjoint M F ∧ (∀ f ∈ M, ∀ g : TauCeti.HardySpace,
          (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
            η t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
              (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) → g ∈ M ⊔ F) ∧
        ∀ F' : Submodule ℂ TauCeti.HardySpace, FiniteDimensional ℂ F' → Disjoint M F' →
          (∀ f ∈ M, ∀ g : TauCeti.HardySpace,
            (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
              η t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
                (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) → g ∈ M ⊔ F') →
          m ≤ Module.finrank ℂ F' :=
  Iff.rfl

/-- Near multiplier invariance with defect $0$ is exact near multiplier invariance. -/
theorem isNearlyMultiplierInvariantWithDefect_zero_iff (M : Submodule ℂ TauCeti.HardySpace)
    (η : UnitAddCircle → ℂ) :
    IsNearlyMultiplierInvariantWithDefect M η 0 ↔ IsNearlyMultiplierInvariant M η := by
  refine ⟨fun ⟨hM, _, _, hr, _, hm, _⟩ ↦
      ⟨hM, fun f hf g hfg ↦ by simpa [Submodule.finrank_eq_zero.mp hr] using hm f hf g hfg⟩,
    fun ⟨hM, hm⟩ ↦ ⟨hM, ⊥, inferInstance, finrank_bot ℂ TauCeti.HardySpace, disjoint_bot_right,
      fun f hf g hfg ↦ by simpa using hm f hf g hfg, fun _ _ _ _ ↦ Nat.zero_le _⟩⟩

/-- Uniqueness of the defect for nearly multiplier-invariant subspaces. -/
theorem IsNearlyMultiplierInvariantWithDefect.unique {M : Submodule ℂ TauCeti.HardySpace}
    {η : UnitAddCircle → ℂ} {m₁ m₂ : ℕ}
    (h₁ : IsNearlyMultiplierInvariantWithDefect M η m₁)
    (h₂ : IsNearlyMultiplierInvariantWithDefect M η m₂) : m₁ = m₂ := by
  rcases h₁ with ⟨_, F₁, hF₁, hr₁, hd₁, hm₁, hmin₁⟩
  rcases h₂ with ⟨_, F₂, hF₂, hr₂, hd₂, hm₂, hmin₂⟩
  exact le_antisymm (hr₂ ▸ hmin₁ F₂ hF₂ hd₂ hm₂) (hr₁ ▸ hmin₂ F₁ hF₁ hd₁ hm₁)

/-- Almost-everywhere equal symbols define the same near multiplier invariance property. -/
theorem isNearlyMultiplierInvariant_congr_ae (M : Submodule ℂ TauCeti.HardySpace)
    {η₁ η₂ : UnitAddCircle → ℂ} (hη : η₁ =ᵐ[AddCircle.haarAddCircle (T := 1)] η₂) :
    IsNearlyMultiplierInvariant M η₁ ↔ IsNearlyMultiplierInvariant M η₂ := by
  have hae (f g : TauCeti.HardySpace) :
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        η₁ t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
          (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) ↔
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        η₂ t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
          (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) :=
    ⟨fun h ↦ by filter_upwards [hη, h] with t ht h1; rwa [← ht],
     fun h ↦ by filter_upwards [hη, h] with t ht h2; rwa [ht]⟩
  simp only [isNearlyMultiplierInvariant_iff, hae]

private lemma forall_ae_conj_z_mul_iff (M K : Submodule ℂ TauCeti.HardySpace) :
    (∀ f ∈ M, f.diskFunction 0 = 0 → ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ K) ↔
      (∀ f ∈ M, ∀ g : TauCeti.HardySpace,
        (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
          starRingEnd ℂ (AddCircle.toCircle t : ℂ) *
              (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
            (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) → g ∈ K) :=
  ⟨fun h f hf g hfg ↦ by obtain ⟨hf0, rfl⟩ := (ae_conj_z_mul_eq_iff f g).mp hfg; exact h f hf hf0,
   fun h f hf hf0 ↦ h f hf _ ((ae_conj_z_mul_eq_iff f _).mpr ⟨hf0, rfl⟩)⟩

/-- Near backward-shift invariance is equivalent to near $\bar{z}$-multiplier invariance. -/
theorem isNearlyBackwardShiftInvariant_iff_isNearlyMultiplierInvariant_conj_z
    (M : Submodule ℂ TauCeti.HardySpace) :
    IsNearlyBackwardShiftInvariant M ↔
      IsNearlyMultiplierInvariant M (fun t : UnitAddCircle ↦
        starRingEnd ℂ (AddCircle.toCircle t : ℂ)) :=
  and_congr Iff.rfl (forall_ae_conj_z_mul_iff M M)

/-- Defect-$m$ equivalence between near backward-shift invariance and near $\bar{z}$-multiplier
invariance. -/
theorem isNearlyBackwardShiftInvariantWithDefect_iff_isNearlyMultiplierInvariantWithDefect_conj_z
    (M : Submodule ℂ TauCeti.HardySpace) (m : ℕ) :
    IsNearlyBackwardShiftInvariantWithDefect M m ↔
      IsNearlyMultiplierInvariantWithDefect M (fun t : UnitAddCircle ↦
        starRingEnd ℂ (AddCircle.toCircle t : ℂ)) m := by
  simp only [isNearlyBackwardShiftInvariantWithDefect_iff,
    isNearlyMultiplierInvariantWithDefect_iff, forall_ae_conj_z_mul_iff]

/-- Near backward-shift invariance of $M \subseteq H^2(\mathbb{T})$ is equivalent to $M \ne \top$
together with near invariance under $M_{e_{-1}}$ w.r.t. `TauCeti.hardySubmodule` in $L^2$. -/
theorem isNearlyBackwardShiftInvariant_iff_isNearlyInvariantWrt
    (M : Submodule ℂ TauCeti.HardySpace) :
    IsNearlyBackwardShiftInvariant M ↔
      M ≠ ⊤ ∧ IsNearlyInvariantWrt
        (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)))
        (M.map TauCeti.hardySubmodule.subtype) TauCeti.hardySubmodule := by
  refine and_congr Iff.rfl ⟨fun h ↦ ⟨by rintro _ ⟨f, -, rfl⟩; exact f.2, ?_⟩, fun h f hf hf0 ↦ ?_⟩
  · rintro _ ⟨f, hf, rfl⟩ hxN
    have hf0 : TauCeti.HardySpace.diskFunction f 0 = 0 :=
      (multiplicationOperator_fourierLp_neg_one_mem_hardySubmodule_iff f).mp hxN
    refine ⟨ContinuousLinearMap.adjoint TauCeti.hardyShift f, h f hf hf0, ?_⟩
    rw [Submodule.coe_subtype, coe_adjoint_hardyShift_eq_of_diskFunction_zero hf0,
      Lp.multiplicationOperator_apply]
  · have hxN : Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1))
        (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ∈ TauCeti.hardySubmodule :=
      (multiplicationOperator_fourierLp_neg_one_mem_hardySubmodule_iff f).mpr hf0
    obtain ⟨g, hgM, hg_eq⟩ := h.2 (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ⟨f, hf, rfl⟩ hxN
    have hEq : g = ContinuousLinearMap.adjoint TauCeti.hardyShift f := Subtype.ext <| by
      rw [Submodule.coe_subtype] at hg_eq
      rw [coe_adjoint_hardyShift_eq_of_diskFunction_zero hf0, ← Lp.multiplicationOperator_apply,
        hg_eq]
    exact hEq ▸ hgM

/-- Defect-$m$ equivalence between near backward-shift invariance in $H^2(\mathbb{T})$ and near
invariance under $M_{e_{-1}}$ w.r.t. `TauCeti.hardySubmodule` in $L^2(\mathbb{T})$. -/
theorem isNearlyBackwardShiftInvariantWithDefect_iff_isNearlyInvariantWrtWithDefect
    (M : Submodule ℂ TauCeti.HardySpace) (m : ℕ) :
    IsNearlyBackwardShiftInvariantWithDefect M m ↔
      M ≠ ⊤ ∧ IsNearlyInvariantWrtWithDefect
        (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)))
        (M.map TauCeti.hardySubmodule.subtype) TauCeti.hardySubmodule m := by
  let X := Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1))
  let M₂ := M.map TauCeti.hardySubmodule.subtype
  have hM₂_le : M₂ ≤ TauCeti.hardySubmodule := by rintro _ ⟨f, _, rfl⟩; exact f.2
  have hlift (F : Submodule ℂ TauCeti.HardySpace) :
      (Disjoint M F ↔ Disjoint M₂ (F.map TauCeti.hardySubmodule.subtype)) ∧
      ((∀ f ∈ M, f.diskFunction 0 = 0 →
          ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ M ⊔ F) ↔
        (∀ x ∈ M₂, X x ∈ TauCeti.hardySubmodule →
          X x ∈ M₂ ⊔ F.map TauCeti.hardySubmodule.subtype)) ∧
      Module.finrank ℂ (F.map TauCeti.hardySubmodule.subtype) = Module.finrank ℂ F := by
    refine ⟨?_, ?_, LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective TauCeti.hardySubmodule.subtype Subtype.coe_injective F).symm⟩
    · rw [disjoint_iff, disjoint_iff, ← Submodule.map_inf TauCeti.hardySubmodule.subtype
        Subtype.coe_injective]
      refine ⟨fun h ↦ by rw [h, Submodule.map_bot], fun h ↦ eq_bot_iff.mpr fun x hx ↦ ?_⟩
      have hmem : (x : Lp ℂ 2 _) ∈ (M ⊓ F).map TauCeti.hardySubmodule.subtype := ⟨x, hx, rfl⟩
      rw [h, Submodule.mem_bot] at hmem; exact Subtype.coe_injective hmem
    · rw [← Submodule.map_sup]
      refine ⟨fun h y hy hxN ↦ by
          rcases hy with ⟨f, hf, rfl⟩
          have hf0 : TauCeti.HardySpace.diskFunction f 0 = 0 :=
            (multiplicationOperator_fourierLp_neg_one_mem_hardySubmodule_iff f).mp hxN
          exact ⟨ContinuousLinearMap.adjoint TauCeti.hardyShift f, h f hf hf0, by
            rw [Submodule.coe_subtype, coe_adjoint_hardyShift_eq_of_diskFunction_zero hf0,
              ← Lp.multiplicationOperator_apply]⟩,
        fun h f hf hf0 ↦ ?_⟩
      have hxN : X (f : Lp ℂ 2 _) ∈ TauCeti.hardySubmodule :=
        (multiplicationOperator_fourierLp_neg_one_mem_hardySubmodule_iff f).mpr hf0
      obtain ⟨g, hg, hgeq⟩ := h (f : Lp ℂ 2 _) ⟨f, hf, rfl⟩ hxN
      exact (Subtype.ext <| by
        rw [Submodule.coe_subtype] at hgeq
        rw [coe_adjoint_hardyShift_eq_of_diskFunction_zero hf0,
          ← Lp.multiplicationOperator_apply, hgeq] :
        g = ContinuousLinearMap.adjoint TauCeti.hardyShift f) ▸ hg
  have hproj (F' : Submodule ℂ (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))
      (hF' : FiniteDimensional ℂ F') (hd' : Disjoint M₂ F')
      (hm' : ∀ x ∈ M₂, X x ∈ TauCeti.hardySubmodule → X x ∈ M₂ ⊔ F') :
      let F₀ := (F' ⊓ TauCeti.hardySubmodule).comap TauCeti.hardySubmodule.subtype
      FiniteDimensional ℂ F₀ ∧ Module.finrank ℂ F₀ ≤ Module.finrank ℂ F' ∧ Disjoint M F₀ ∧
        ∀ f ∈ M, f.diskFunction 0 = 0 →
          ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ M ⊔ F₀ := by
    intro F₀
    have : FiniteDimensional ℂ F' := hF'
    have hF'H_fin : FiniteDimensional ℂ (↥(F' ⊓ TauCeti.hardySubmodule)) :=
      FiniteDimensional.of_injective
        (Submodule.inclusion (inf_le_left : F' ⊓ TauCeti.hardySubmodule ≤ F'))
        (Submodule.inclusion_injective _)
    have hF₀_map : F₀.map TauCeti.hardySubmodule.subtype = F' ⊓ TauCeti.hardySubmodule :=
      Submodule.map_comap_eq_self (by simp)
    have hF₀_fin : FiniteDimensional ℂ F₀ :=
      ((Submodule.equivMapOfInjective TauCeti.hardySubmodule.subtype Subtype.coe_injective F₀).trans
        (LinearEquiv.ofEq _ _ hF₀_map)).symm.finiteDimensional
    refine ⟨hF₀_fin, by rw [← (hlift F₀).2.2, hF₀_map]; exact Submodule.finrank_mono inf_le_left,
      (hlift F₀).1.mpr (by rw [hF₀_map]; exact hd'.mono_right inf_le_left), fun f hf hf0 ↦ ?_⟩
    have hxN : X (f : Lp ℂ 2 _) ∈ TauCeti.hardySubmodule :=
      (multiplicationOperator_fourierLp_neg_one_mem_hardySubmodule_iff f).mpr hf0
    rcases Submodule.mem_sup.mp (hm' (f : Lp ℂ 2 _) ⟨f, hf, rfl⟩ hxN) with ⟨u, huM, v, hvF', huv⟩
    have hvH : v ∈ TauCeti.hardySubmodule := by
      rw [show v = X (f : Lp ℂ 2 _) - u by rw [← huv, add_sub_cancel_left]]
      exact TauCeti.hardySubmodule.sub_mem hxN (hM₂_le huM)
    have hX_mem : X (f : Lp ℂ 2 _) ∈ (M ⊔ F₀).map TauCeti.hardySubmodule.subtype := by
      rw [Submodule.map_sup, ← huv]
      exact Submodule.add_mem _ (Submodule.mem_sup_left huM)
        (Submodule.mem_sup_right (hF₀_map ▸ ⟨hvF', hvH⟩))
    rcases hX_mem with ⟨g, hg, hgeq⟩
    exact (Subtype.ext <| by
      rw [Submodule.coe_subtype] at hgeq
      rw [coe_adjoint_hardyShift_eq_of_diskFunction_zero hf0,
        ← Lp.multiplicationOperator_apply, hgeq] :
      g = ContinuousLinearMap.adjoint TauCeti.hardyShift f) ▸ hg
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨F, hF, hr, hd, hm, hmin⟩
    have : FiniteDimensional ℂ F := hF
    refine ⟨hM₂_le, F.map TauCeti.hardySubmodule.subtype, inferInstance,
      (hlift F).2.2.trans hr, (hlift F).1.mp hd, (hlift F).2.1.mp hm, fun F' hF' hd' hm' ↦ ?_⟩
    obtain ⟨hF₀_fin, hrank₀, hdisj₀, hmem₀⟩ := hproj F' hF' hd' hm'
    exact (hmin _ hF₀_fin hdisj₀ hmem₀).trans hrank₀
  · rintro ⟨-, F', hF', hr', hd', hm', hmin'⟩
    obtain ⟨hF₀_fin, hrank₀, hdisj₀, hmem₀⟩ := hproj F' hF' hd' hm'
    let F₀ := (F' ⊓ TauCeti.hardySubmodule).comap TauCeti.hardySubmodule.subtype
    have hmin_ge : Module.finrank ℂ F' ≤ Module.finrank ℂ F₀ := by
      have : FiniteDimensional ℂ F₀ := hF₀_fin
      have hle := hmin' (F₀.map TauCeti.hardySubmodule.subtype) inferInstance
        ((hlift F₀).1.mp hdisj₀) ((hlift F₀).2.1.mp hmem₀)
      rw [(hlift F₀).2.2, ← hr'] at hle; exact hle
    refine ⟨F₀, hF₀_fin, (le_antisymm hrank₀ hmin_ge).trans hr', hdisj₀, hmem₀,
      fun F hF hd hm ↦ ?_⟩
    have : FiniteDimensional ℂ F := hF
    have hle := hmin' (F.map TauCeti.hardySubmodule.subtype) inferInstance
      ((hlift F).1.mp hd) ((hlift F).2.1.mp hm)
    rw [(hlift F).2.2] at hle; exact hle

/-- The orthogonal complement of the range of any nonzero analytic Toeplitz operator
$T_\theta$ ($\theta \in H^\infty(\mathbb{T})$, $\theta \ne 0$) is nearly backward-shift
invariant. -/
theorem isNearlyBackwardShiftInvariant_orthogonal_range_toeplitz
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ TauCeti.hardyMultiplierAlgebra)
    (hθ_ne : θ ≠ 0) :
    IsNearlyBackwardShiftInvariant (LinearMap.range (TauCeti.toeplitz θ).toLinearMap)ᗮ := by
  refine ⟨fun htop ↦ hθ_ne ?_, fun f hf _ ↦ ?_⟩
  · have hmem : TauCeti.toeplitz θ (TauCeti.hardyBasis 0) ∈
        (LinearMap.range (TauCeti.toeplitz θ).toLinearMap)ᗮ := htop ▸ Submodule.mem_top
    have hT0 : TauCeti.toeplitz θ (TauCeti.hardyBasis 0) = 0 := by
      simpa [inner_self_eq_norm_sq_to_K] using
        (Submodule.mem_orthogonal _ _).mp hmem _ ⟨TauCeti.hardyBasis 0, rfl⟩
    exact TauCeti.eq_of_eqOn_diskFunction_toeplitz hθ (zero_mem _) fun w _ ↦ by simp [hT0]
  · rw [Submodule.mem_orthogonal] at hf ⊢; rintro _ ⟨g, rfl⟩
    have hS : TauCeti.hardyShift (TauCeti.toeplitz θ g) =
        TauCeti.toeplitz θ (TauCeti.hardyShift g) := by
      simpa only [TauCeti.hardyShift_def, mul_apply_eq_comp, comp_apply] using (congrArg
        (fun S : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace ↦ S g)
        ((TauCeti.commute_toeplitz_fourierLp_one_iff θ).mpr hθ).eq).symm
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪TauCeti.hardyShift (TauCeti.toeplitz θ g), f⟫_ℂ = 0
    rw [hS]; exact hf _ ⟨TauCeti.hardyShift g, rfl⟩

end HardySpaceNearInvariance

/-! ### 5. Positive and Negative Witnesses -/

section Witnesses

private lemma hardyBasis_repr_hardyBasis (i k : ℕ) :
    TauCeti.hardyBasis.repr (TauCeti.hardyBasis i) k = if i = k then 1 else 0 := by
  rw [HilbertBasis.repr_self, lp.single_apply]
  by_cases h : i = k
  · subst h; simp
  · rw [Pi.single_eq_of_ne (Ne.symm h), ite_eq_right (fun heq ↦ False.elim (h heq))]

private lemma hardyBasis_repr_add (x y : TauCeti.HardySpace) (k : ℕ) :
    TauCeti.hardyBasis.repr (x + y) k =
      TauCeti.hardyBasis.repr x k + TauCeti.hardyBasis.repr y k := by simp [map_add]

private lemma hardyBasis_repr_smul (c : ℂ) (x : TauCeti.HardySpace) (k : ℕ) :
    TauCeti.hardyBasis.repr (c • x) k = c * TauCeti.hardyBasis.repr x k := by
  simp [map_smul, lp.coeFn_smul]

private lemma hardyBasis_ne_zero (n : ℕ) : TauCeti.hardyBasis n ≠ 0 := fun h ↦ by
  have h1 := TauCeti.hardyBasis.orthonormal.1 n; rw [h, norm_zero] at h1; exact zero_ne_one h1

private lemma diskFunction_hardyBasis_zero (n : ℕ) :
    (TauCeti.hardyBasis n).diskFunction 0 = if n = 0 then 1 else 0 := by
  rw [TauCeti.HardySpace.diskFunction_hardyBasis]; cases n <;> simp

private lemma adjoint_hardyShift_hardyBasis_zero :
    ContinuousLinearMap.adjoint TauCeti.hardyShift (TauCeti.hardyBasis 0) = 0 := by
  apply TauCeti.hardyBasis.repr.injective; ext k
  rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    TauCeti.hardyShift_hardyBasis, ← HilbertBasis.repr_apply_apply, hardyBasis_repr_hardyBasis]
  simp

private lemma adjoint_hardyShift_hardyBasis_succ (j : ℕ) :
    ContinuousLinearMap.adjoint TauCeti.hardyShift (TauCeti.hardyBasis (j + 1)) =
      TauCeti.hardyBasis j := by
  apply TauCeti.hardyBasis.repr.injective; ext k
  rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    TauCeti.hardyShift_hardyBasis, ← HilbertBasis.repr_apply_apply,
    hardyBasis_repr_hardyBasis, hardyBasis_repr_hardyBasis]; simp [Nat.add_right_cancel_iff]

/-- Positive witness: on $\mathbb{C} \times \mathbb{C}$, $\mathbb{C} \cdot (1, 0)$ is almost
invariant under the coordinate swap $(z, w) \mapsto (w, z)$ with defect $1$. -/
theorem witness_isAlmostInvariantWithDefect_swap_fst :
    IsAlmostInvariantWithDefect
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ))
      (Submodule.span ℂ {((1, 0) : ℂ × ℂ)}) 1 := by
  let X : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)
  let M : Submodule ℂ (ℂ × ℂ) := Submodule.span ℂ {((1, 0) : ℂ × ℂ)}
  let F : Submodule ℂ (ℂ × ℂ) := Submodule.span ℂ {((0, 1) : ℂ × ℂ)}
  have hdisj : Disjoint M F := by
    rw [disjoint_iff_inf_le]; rintro ⟨z, w⟩ ⟨hz, hw⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hw
    have hw0 : w = 0 := by simpa using congrArg Prod.snd ha.symm
    have hz0 : z = 0 := by simpa using congrArg Prod.fst hb.symm
    simp [hz0, hw0]
  have hmem : ∀ x ∈ M, X x ∈ M ⊔ F := fun x hx ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [show X (a • ((1, 0) : ℂ × ℂ)) = a • ((0, 1) : ℂ × ℂ) by ext <;> simp [X]]
    exact Submodule.mem_sup_right (F.smul_mem a (Submodule.subset_span (Set.mem_singleton _)))
  refine ⟨F, inferInstance, finrank_span_singleton (by simp : ((0, 1) : ℂ × ℂ) ≠ 0),
    hdisj, hmem, fun F' _ _ hm' ↦ ?_⟩
  by_contra hlt
  have hF'bot : F' = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have h01 : ((0, 1) : ℂ × ℂ) ∈ M := by
    simpa [X, hF'bot] using hm' ((1, 0) : ℂ × ℂ) (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h01
  exact zero_ne_one (by simpa using congrArg Prod.snd hc : (0 : ℂ) = 1)

/-- Positive infinite-dimensional witness: on `TauCeti.HardySpace`, the range of `hardyShift`
is almost invariant under `ContinuousLinearMap.adjoint TauCeti.hardyShift` with exact defect $1$. -/
theorem witness_isAlmostInvariantWithDefect_hardyBackwardShift_range_hardyShift :
    IsAlmostInvariantWithDefect (ContinuousLinearMap.adjoint TauCeti.hardyShift)
      (LinearMap.range TauCeti.hardyShift.toLinearMap) 1 := by
  let S := TauCeti.hardyShift
  let S_adj := ContinuousLinearMap.adjoint S
  let M : Submodule ℂ TauCeti.HardySpace := LinearMap.range S.toLinearMap
  let F : Submodule ℂ TauCeti.HardySpace := ℂ ∙ TauCeti.hardyBasis 0
  have hS_repr0 (g : TauCeti.HardySpace) : TauCeti.hardyBasis.repr (S g) 0 = 0 := by
    rw [TauCeti.hardyBasis_repr, TauCeti.coe_hardyShift_apply, TauCeti.fourierCoeff_fourierLp_smul]
    exact TauCeti.HardySpace.fourierCoeff_eq_zero g (by norm_num)
  have hdisj : Disjoint M F := by
    rw [disjoint_iff_inf_le]; rintro x ⟨⟨g, hg⟩, hxF⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxF
    have h0 := congrArg (fun v : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr v 0) hg
    have hc0 : c = 0 := by simpa [hardyBasis_repr_hardyBasis, hS_repr0 g] using h0.symm
    simp [hc0]
  have hmem : ∀ x ∈ M, S_adj x ∈ M ⊔ F := by
    rintro _ ⟨g, rfl⟩
    have hcomp : S_adj (S g) = g :=
      congrArg (fun T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace ↦ T g)
        adjoint_hardyShift_comp_hardyShift
    change S_adj (S g) ∈ M ⊔ F; rw [hcomp]
    let c : ℂ := TauCeti.hardyBasis.repr g 0
    have h0 : (g - c • TauCeti.hardyBasis 0).diskFunction 0 = 0 := by
      have hg0 : g.diskFunction 0 = c := by
        rw [TauCeti.HardySpace.diskFunction_apply_zero]
        exact (TauCeti.hardyBasis_repr g 0).symm
      rw [sub_eq_add_neg, TauCeti.HardySpace.diskFunction_add _ _ (by norm_num : ‖(0 : ℂ)‖ < 1),
        ← neg_smul, TauCeti.HardySpace.diskFunction_smul, diskFunction_hardyBasis_zero, hg0]
      simp
    obtain ⟨h, hh, -⟩ := TauCeti.exists_unique_hardyShift_sub_smul_eq_of_diskFunction_eq_zero
      _ (Metric.mem_ball_self zero_lt_one) h0
    have hSh : S h = g - c • TauCeti.hardyBasis 0 := by simpa [zero_smul, sub_zero, S] using hh
    rw [← sub_add_cancel g (c • TauCeti.hardyBasis 0), ← hSh]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨h, rfl⟩)
      (Submodule.mem_sup_right (F.smul_mem c (Submodule.subset_span (Set.mem_singleton _))))
  refine ⟨F, inferInstance, finrank_span_singleton (hardyBasis_ne_zero 0), hdisj, hmem,
    fun F' _ _ hm' ↦ ?_⟩
  by_contra hlt
  have hF'bot : F' = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have he0M : TauCeti.hardyBasis 0 ∈ M := by
    have h := hm' (TauCeti.hardyBasis 1) ⟨TauCeti.hardyBasis 0, TauCeti.hardyShift_hardyBasis 0⟩
    rw [hF'bot, sup_bot_eq] at h; exact (adjoint_hardyShift_hardyBasis_succ 0) ▸ h
  rcases he0M with ⟨g, hg⟩
  have h0 := congrArg (fun v : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr v 0) hg
  change TauCeti.hardyBasis.repr (S g) 0 = _ at h0
  rw [hS_repr0 g, hardyBasis_repr_hardyBasis] at h0; simp at h0

/-- Negative infinite-dimensional witness: the span of the even Hardy basis vectors
$\{e_{2k} : k \in \mathbb{N}\}$ is not almost invariant under `TauCeti.hardyShift`. -/
theorem witness_not_isAlmostInvariant_hardyShift_even :
    ¬ IsAlmostInvariant TauCeti.hardyShift
      (Submodule.span ℂ (Set.range fun k : ℕ ↦ TauCeti.hardyBasis (2 * k))) := by
  let M : Submodule ℂ TauCeti.HardySpace :=
    Submodule.span ℂ (Set.range fun k : ℕ ↦ TauCeti.hardyBasis (2 * k))
  rintro ⟨F, hF, -, hmem⟩
  have hpick (k : ℕ) : ∃ m ∈ M, ∃ f ∈ F,
      TauCeti.hardyShift (TauCeti.hardyBasis (2 * k)) = m + f := by
    obtain ⟨m, hm, f, hf, hmf⟩ := Submodule.mem_sup.mp (hmem _ (Submodule.subset_span ⟨k, rfl⟩))
    exact ⟨m, hm, f, hf, hmf.symm⟩
  choose m hmM f hfF hmf using hpick
  have him_orth_aux (j : ℕ) : ∀ x ∈ M, ⟪TauCeti.hardyBasis (2 * j + 1), x⟫_ℂ = 0 := by
    intro x hx; induction hx using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨i, rfl⟩
      exact (orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal _ _).trans
        (ite_eq_right (by omega))
    | zero => simp
    | add _ _ _ _ hx hy => simp [inner_add_right, hx, hy]
    | smul c _ _ hx => simp [inner_smul_right, hx]
  have hf_inner (k j : ℕ) :
      ⟪TauCeti.hardyBasis (2 * j + 1), f k⟫_ℂ = if k = j then 1 else 0 := by
    have heq := congrArg (fun v ↦ ⟪TauCeti.hardyBasis (2 * j + 1), v⟫_ℂ) (hmf k)
    rw [TauCeti.hardyShift_hardyBasis, inner_add_right, him_orth_aux j (m k) (hmM k),
      zero_add] at heq
    rw [← heq]
    refine (orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal _ _).trans ?_
    by_cases hkj : k = j
    · subst hkj; simp
    · rw [ite_eq_right (fun h ↦ False.elim (hkj (by omega))), ite_eq_right hkj]
  have : FiniteDimensional ℂ F := hF
  let φ : (ℕ →₀ ℂ) →ₗ[ℂ] F := Finsupp.linearCombination ℂ fun k : ℕ ↦ (⟨f k, hfF k⟩ : F)
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro c hc; ext j
    have hc0 : (φ c : TauCeti.HardySpace) = 0 := by simpa using congrArg Subtype.val hc
    have hinner := congrArg (fun v ↦ ⟪TauCeti.hardyBasis (2 * j + 1), v⟫_ℂ) hc0
    rw [inner_zero_right] at hinner
    have hsum : (∑ k ∈ c.support, c k * ⟪TauCeti.hardyBasis (2 * j + 1), f k⟫_ℂ) = 0 := by
      simpa only [φ, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
        Submodule.coe_smul_of_tower, inner_sum, inner_smul_right] using hinner
    simp_rw [hf_inner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at hsum
    by_cases hj : j ∈ c.support
    · simpa [hj] using hsum
    · exact Finsupp.notMem_support_iff.mp hj
  have : FiniteDimensional ℂ (ℕ →₀ ℂ) := FiniteDimensional.of_injective φ hφ_inj
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ))
  exact not_finite ℕ

/-- Positive witness for `IsSubspaceStableIn`: on $\mathbb{C} \times \mathbb{C}$, $X(z, w) =
(2z, 3w)$ commutes with $T(z, w) = (0, w)$, so $\ker T$ witnesses $(\ker T)$-stability. -/
theorem witness_isSubspaceStableIn_ker_commute :
    let X : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
      ((2 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod ((3 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)
    let T : ℂ × ℂ →L[ℂ] ℂ × ℂ := (0 : ℂ × ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)
    IsSubspaceStableIn X
      (LinearMap.ker (T : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) ⊓
        LinearMap.ker (X ∘L T - T ∘L X : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ))
      (LinearMap.ker (T : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ)) := by
  intro X T; apply isSubspaceStableIn_ker_commute X T; intro hbot
  have hmem : ((1, 0) : ℂ × ℂ) ∈ LinearMap.ker (T : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) ⊓
      LinearMap.ker (X ∘L T - T ∘L X : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) :=
    ⟨by ext <;> simp [T], by ext <;> simp [X, T]⟩
  rw [hbot, Submodule.mem_bot] at hmem; exact one_ne_zero (congrArg Prod.fst hmem)

/-- Negative witness for `IsSubspaceStableIn`: on $\mathbb{C} \times \mathbb{C}$,
$\mathbb{C} \cdot (1, 0)$ fails self-stability under coordinate swap. -/
theorem witness_not_isSubspaceStableIn_swap_fst :
    ¬ IsSubspaceStableIn
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ))
      (Submodule.span ℂ {((1, 0) : ℂ × ℂ)}) (Submodule.span ℂ {((1, 0) : ℂ × ℂ)}) := by
  intro h
  have h01 : ((0, 1) : ℂ × ℂ) ∈ Submodule.span ℂ {((1, 0) : ℂ × ℂ)} :=
    h.2.2 ((1, 0) : ℂ × ℂ) (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h01
  exact zero_ne_one (by simpa using congrArg Prod.snd hc : (0 : ℂ) = 1)

/-- Positive non-invariant witness in $H^2(\mathbb{T})$:
$\mathrm{span}\{e_0 + 2 e_1, e_1 + 2 e_2\}$ is nearly backward-shift invariant without being
invariant under $S^*$. -/
theorem witness_isNearlyBackwardShiftInvariant_nonInvariant :
    let M : Submodule ℂ TauCeti.HardySpace :=
      Submodule.span ℂ {TauCeti.hardyBasis 0 + (2 : ℂ) • TauCeti.hardyBasis 1,
        TauCeti.hardyBasis 1 + (2 : ℂ) • TauCeti.hardyBasis 2}
    IsNearlyBackwardShiftInvariant M ∧
      ContinuousLinearMap.adjoint TauCeti.hardyShift
        (TauCeti.hardyBasis 0 + (2 : ℂ) • TauCeti.hardyBasis 1) ∉ M := by
  intro M
  let v₀ : TauCeti.HardySpace := TauCeti.hardyBasis 0 + (2 : ℂ) • TauCeti.hardyBasis 1
  let v₁ : TauCeti.HardySpace := TauCeti.hardyBasis 1 + (2 : ℂ) • TauCeti.hardyBasis 2
  have hM_mem (f : TauCeti.HardySpace) : f ∈ M ↔ ∃ a b : ℂ, f = a • v₀ + b • v₁ := by
    rw [Submodule.mem_span_pair]
    exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩⟩
  have hadj_v₀ :
      ContinuousLinearMap.adjoint TauCeti.hardyShift v₀ = (2 : ℂ) • TauCeti.hardyBasis 0 := by
    rw [map_add, map_smul, adjoint_hardyShift_hardyBasis_zero,
      adjoint_hardyShift_hardyBasis_succ 0, zero_add]
  have hadj_v₁ : ContinuousLinearMap.adjoint TauCeti.hardyShift v₁ = v₀ := by
    rw [map_add, map_smul, adjoint_hardyShift_hardyBasis_succ 0,
      adjoint_hardyShift_hardyBasis_succ 1]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro htop
    obtain ⟨a, b, hab⟩ := (hM_mem _).mp (by simp [htop] : TauCeti.hardyBasis 3 ∈ M)
    have h3 := congrArg (fun g : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr g 3) hab
    simp only [v₀, v₁, hardyBasis_repr_add, hardyBasis_repr_smul, hardyBasis_repr_hardyBasis] at h3
    norm_num at h3
  · intro f hf hf0; obtain ⟨a, b, rfl⟩ := (hM_mem f).mp hf
    have ha0 : a = 0 := by
      have hw : ‖(0 : ℂ)‖ < 1 := by norm_num
      have h0 : (a • v₀ + b • v₁).diskFunction 0 = a := by
        rw [TauCeti.HardySpace.diskFunction_add _ _ hw,
          TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_smul]
        simp only [v₀, v₁, TauCeti.HardySpace.diskFunction_add _ _ hw,
          TauCeti.HardySpace.diskFunction_smul, diskFunction_hardyBasis_zero]; norm_num
      simpa [h0] using hf0
    rw [ha0, zero_smul, zero_add, map_smul, hadj_v₁]
    exact M.smul_mem b (Submodule.subset_span (Set.mem_insert _ _))
  · rw [hadj_v₀, hM_mem]; rintro ⟨a, b, hab⟩
    have h2 := congrArg (fun g : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr g 2) hab
    have h1 := congrArg (fun g : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr g 1) hab
    have h0 := congrArg (fun g : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr g 0) hab
    simp only [v₀, v₁, hardyBasis_repr_add, hardyBasis_repr_smul,
      hardyBasis_repr_hardyBasis] at h2 h1 h0
    norm_num at h2 h1 h0; rw [← h0, h2] at h1; norm_num at h1

/-- Positive infinite-dimensional witness in $H^2(\mathbb{T})$: the atomic singular inner model
space $K_{S_1} = (\mathrm{ran}(T_{S_1}))^\perp$ is nearly backward-shift invariant. -/
theorem witness_isNearlyBackwardShiftInvariant_atomicModelSpace :
    IsNearlyBackwardShiftInvariant
      (LinearMap.range (TauCeti.toeplitz (TauCeti.atomicSingularInner 1)).toLinearMap)ᗮ :=
  isNearlyBackwardShiftInvariant_orthogonal_range_toeplitz
    (TauCeti.isInnerMultiplier_atomicSingularInner 1 zero_le_one).mem_hardyMultiplierAlgebra
    fun h0 ↦ by
      have h1 := (TauCeti.isInnerMultiplier_atomicSingularInner 1 zero_le_one).norm_eq_one
      rw [h0, norm_zero] at h1; exact zero_ne_one h1

/-- Negative witness: $\top = H^2(\mathbb{T})$ is not nearly backward-shift invariant. -/
theorem witness_not_isNearlyBackwardShiftInvariant_top :
    ¬ IsNearlyBackwardShiftInvariant (⊤ : Submodule ℂ TauCeti.HardySpace) :=
  fun h ↦ h.1 rfl

/-- Negative witness: $\mathbb{C} \cdot e_1$ is not nearly backward-shift invariant. -/
theorem witness_not_isNearlyBackwardShiftInvariant_span_one :
    ¬ IsNearlyBackwardShiftInvariant (ℂ ∙ TauCeti.hardyBasis 1) := by
  intro h
  have hmem : TauCeti.hardyBasis 0 ∈ (ℂ ∙ TauCeti.hardyBasis 1) := by
    rw [← adjoint_hardyShift_hardyBasis_succ 0]
    exact h.2 _ (Submodule.mem_span_singleton_self _)
      (by rw [diskFunction_hardyBasis_zero]; norm_num)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h0 := congrArg (fun g : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr g 0) hc
  simp only [hardyBasis_repr_smul, hardyBasis_repr_hardyBasis] at h0; norm_num at h0

/-- Defect witness in $H^2(\mathbb{T})$: $\mathrm{span}\{e_0, e_2\}$ is nearly backward-shift
invariant with exact defect $1$. -/
theorem witness_isNearlyBackwardShiftInvariantWithDefect_span_zero_two :
    IsNearlyBackwardShiftInvariantWithDefect
      (Submodule.span ℂ {TauCeti.hardyBasis 0, TauCeti.hardyBasis 2}) 1 := by
  let M : Submodule ℂ TauCeti.HardySpace :=
    Submodule.span ℂ {TauCeti.hardyBasis 0, TauCeti.hardyBasis 2}
  let F : Submodule ℂ TauCeti.HardySpace := ℂ ∙ TauCeti.hardyBasis 1
  refine ⟨fun htop ↦ ?_, F, inferInstance, finrank_span_singleton (hardyBasis_ne_zero 1),
    ?_, ?_, ?_⟩
  · have h3 : TauCeti.hardyBasis 3 ∈ M := by
      change TauCeti.hardyBasis 3 ∈ Submodule.span ℂ _; rw [htop]; exact Submodule.mem_top
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h3
    have h3c := congrArg (fun g : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr g 3) hab
    simp only [hardyBasis_repr_add, hardyBasis_repr_smul, hardyBasis_repr_hardyBasis] at h3c
    norm_num at h3c
  · rw [disjoint_iff_inf_le]; rintro x ⟨hxM, hxF⟩
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hxM
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxF
    have h1 := congrArg (fun g : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr g 1)
      (hc.trans hab.symm)
    simp only [hardyBasis_repr_add, hardyBasis_repr_smul, hardyBasis_repr_hardyBasis] at h1
    have hc0 : c = 0 := by simpa using h1
    rw [← hc, hc0, zero_smul]; exact Submodule.zero_mem _
  · intro f hf hf0; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hf
    have ha0 : a = 0 := by
      have hw : ‖(0 : ℂ)‖ < 1 := by norm_num
      have h0 : (a • TauCeti.hardyBasis 0 + b • TauCeti.hardyBasis 2).diskFunction 0 = a := by
        rw [TauCeti.HardySpace.diskFunction_add _ _ hw,
          TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_smul,
          diskFunction_hardyBasis_zero, diskFunction_hardyBasis_zero]; norm_num
      simpa [h0] using hf0
    rw [ha0, zero_smul, zero_add, map_smul, adjoint_hardyShift_hardyBasis_succ 1]
    exact Submodule.mem_sup_right (F.smul_mem b (Submodule.subset_span (Set.mem_singleton _)))
  · intro F' _ _ hm'; by_contra hlt
    have hF'bot : F' = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have h1 : TauCeti.hardyBasis 1 ∈ M := by
      simpa [hF'bot, adjoint_hardyShift_hardyBasis_succ 1] using hm' (TauCeti.hardyBasis 2)
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (by rw [diskFunction_hardyBasis_zero]; norm_num)
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h1
    have h1c := congrArg (fun g : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr g 1) hab
    simp only [hardyBasis_repr_add, hardyBasis_repr_smul, hardyBasis_repr_hardyBasis] at h1c
    norm_num at h1c

end Witnesses

end ContinuousLinearMap
