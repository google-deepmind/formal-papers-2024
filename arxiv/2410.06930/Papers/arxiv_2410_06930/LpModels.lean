module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrique Vitório,
   "The Spectral Flow of a Restriction to a Subspace and the Maslov Indices in a
   Symplectic Reduction", arXiv:2410.06930 (2026-06-24),
   https://arxiv.org/abs/2410.06930. Original paper copyright (c) 2024-2026
   Henrique Vitório, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2410_06930.Prerequisites.Analysis.Spectral.SpectralFlow.FredholmMaslov
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Infinite-Dimensional `ℓ²(ℕ)` and Symplectic Sequence-Space Witness Models

Constructs the concrete infinite-dimensional separable Hilbert and symplectic Hilbert models on
`ℓ²(ℕ)` and `ℓ²(ℕ) ⊕₂ ℓ²(ℕ)` used to verify joint intended-domain non-vacuity and sharpness for
Theorems 1.1 and 1.2 of Henrique Vitório, *The Spectral Flow of a Restriction to a Subspace and the
Maslov Indices in a Symplectic Reduction* (`arXiv:2410.06930`).

## Main declarations

* `not_finiteDimensional_lp_two`, `lpZeroCoordHyperplane`, `coe_lpZeroCoordHyperplane`,
  `lpIndefiniteFredholmBilin`, `isFredholm_and_isSymm_lpIndefiniteFredholmBilin`:
  infinite-dimensional `ℓ²(ℕ)` hyperplane and indefinite Fredholm symmetric form.
* `lpCrossingSeq`, `lpDiagOp`, `lpCrossingPath`, `lpCrossingPath_apply`,
  `continuous_lpCrossingPath`, `isSelfAdjoint_lpCrossingPath`, `isFredholm_lpCrossingPath`,
  `negInertia_lpCrossingPath_eq_top`, `posInertia_lpCrossingPath_eq_top`,
  `spectralFlow_lpCrossingPath`:
  strongly indefinite crossing paths on `ℓ²(ℕ)` with spectral flow `k`.
* `stdSymplecticForm`, `stdHorizontalLagrangian`, `stdVerticalLagrangian`,
  `isCompl_stdLagrangians`, `lpCrossingLagrangian`, `mem_lpCrossingLagrangian_iff`,
  `continuous_lpCrossingLagrangian`, `maslovIndex_lpCrossingLagrangian`:
  standard symplectic product `ℓ²(ℕ) ⊕₂ ℓ²(ℕ)`, complementary coordinate Lagrangians, and
  Fredholm Lagrangian crossing path with Maslov index `k`.

## Source correspondence

Supports non-vacuity and explicit endpoint computations for `lemmadensity`, `maintheorem`, and
`thmreduction` in `Spectralflow_Maslovreduction.tex`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_06930

open Module Submodule Topology TopologicalSpace Filter ContinuousLinearMap SpectralFlow
open HilbertableLagrangianGrassmannian
open scoped InnerProductSpace ENNReal

section LpHyperplaneWitness

/-- The real sequence space `lp (fun _ : ℕ ↦ ℝ) 2` is genuinely infinite-dimensional. -/
theorem not_finiteDimensional_lp_two : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  let v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have hv_ortho : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun i j ↦ by
    rw [lp.inner_single_left, RCLike.inner_apply, conj_trivial, lp.single_apply, mul_one]
    split_ifs with h
    · subst h; simp
    · simp [Ne.symm h]
  intro _
  let n : ℕ := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + 1
  have hle := (hv_ortho.linearIndependent.comp (Fin.val : Fin n → ℕ)
    Fin.val_injective).fintype_card_le_finrank
  simp [n] at hle

/-- Explicit codimension-`1` closed hyperplane `(ℝ ∙ lp.single 2 0 1)ᗮ` in `ℓ²(ℕ)`. -/
def lpZeroCoordHyperplane : CodimGrassmannian (lp (fun _ : ℕ ↦ ℝ) 2) 1 :=
  (CodimGrassmannian.orthogonalHomeomorph (lp (fun _ : ℕ ↦ ℝ) 2) 1).symm
    (⟨ℝ ∙ (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2), by
      set e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
      have hne : e₀ ≠ 0 := fun h0 ↦ by
        have h1 : e₀ 0 = 1 := by dsimp only [e₀]; rw [lp.single_apply, Pi.single_eq_same]
        have h00 : (0 : lp (fun _ : ℕ ↦ ℝ) 2) 0 = 0 := rfl
        rw [h0, h00] at h1; exact zero_ne_one h1
      rw [← Module.finrank_eq_rank, finrank_span_singleton hne, Nat.cast_one]⟩ :
      DimGrassmannian (lp (fun _ : ℕ ↦ ℝ) 2) 1)

/-- Underlying submodule of `lpZeroCoordHyperplane`. -/
@[simp] theorem coe_lpZeroCoordHyperplane :
    lpZeroCoordHyperplane.1 = (ℝ ∙ (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2))ᗮ :=
  CodimGrassmannian.coe_orthogonalHomeomorph_symm_apply _

/-- Explicit indefinite Fredholm symmetric bilinear form `⟪x, y⟫_ℝ - 2 x₀ y₀` on `ℓ²(ℕ)`. -/
@[expose] def lpIndefiniteFredholmBilin :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) -
    (2 : ℝ) • (ℝ ∙ (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)).starProjection).bilinOfOp

/-- `lpIndefiniteFredholmBilin` is Fredholm, symmetric, indefinite, and splits `ℓ²(ℕ)`
topologically into `lpZeroCoordHyperplane` and its `Q`-orthogonal complement. -/
theorem isFredholm_and_isSymm_lpIndefiniteFredholmBilin :
    lpIndefiniteFredholmBilin.IsFredholm ∧ lpIndefiniteFredholmBilin.toBilinForm.IsSymm ∧
      lpIndefiniteFredholmBilin (lp.single 2 0 (1 : ℝ)) (lp.single 2 0 (1 : ℝ)) = -1 ∧
      lpIndefiniteFredholmBilin (lp.single 2 1 (1 : ℝ)) (lp.single 2 1 (1 : ℝ)) = 1 ∧
      lpZeroCoordHyperplane.1.IsTopCompl
        (lpIndefiniteFredholmBilin.toBilinForm.orthogonal lpZeroCoordHyperplane.1) := by
  set e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  set e₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
  set P := (ℝ ∙ e₀).starProjection
  set A := ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) - (2 : ℝ) • P
  have hAA : A ∘L A = ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hPx : P (P x) = P x :=
      DFunLike.congr_fun (Submodule.isIdempotentElem_starProjection (ℝ ∙ e₀)).eq x
    simp only [A, comp_apply, sub_apply, id_apply, smul_apply, map_sub, map_smul, hPx]
    rw [smul_sub, smul_smul]; norm_num
    have h4 : (4 : ℝ) • P x = (2 : ℝ) • P x + (2 : ℝ) • P x := by rw [← add_smul]; norm_num
    rw [h4]; abel
  have hFred : lpIndefiniteFredholmBilin.IsFredholm := by
    rw [← isFredholm_rieszOp_iff, lpIndefiniteFredholmBilin, rieszOp_bilinOfOp]
    exact (IsInvertible.of_inverse hAA hAA).isFredholm
  have hSymm : lpIndefiniteFredholmBilin.toBilinForm.IsSymm := by
    rw [← isSelfAdjoint_rieszOp_iff, lpIndefiniteFredholmBilin, rieszOp_bilinOfOp]
    exact (IsSelfAdjoint.one _).sub
      (IsSelfAdjoint.smul (by rfl : IsSelfAdjoint (2 : ℝ)) (isSelfAdjoint_starProjection (ℝ ∙ e₀)))
  have h_in (i j : ℕ) : ⟪(lp.single 2 i (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2), lp.single 2 j 1⟫_ℝ =
      if i = j then 1 else 0 := by
    rw [lp.inner_single_left, RCLike.inner_apply, conj_trivial, lp.single_apply, mul_one,
      Pi.single_apply]
  have hPe₀ : P e₀ = e₀ :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self e₀)
  have hPe₁ : P e₁ = 0 := (Submodule.starProjection_apply_eq_zero_iff (ℝ ∙ e₀)).mpr
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by rw [h_in 0 1]; simp))
  have hval₀ : lpIndefiniteFredholmBilin e₀ e₀ = -1 := by
    rw [lpIndefiniteFredholmBilin, bilinOfOp_apply]
    have hAe₀ : A e₀ = -e₀ := by
      simp only [A, sub_apply, id_apply, smul_apply, hPe₀]
      rw [two_smul, sub_add_eq_sub_sub, sub_self, zero_sub]
    rw [hAe₀, inner_neg_left, h_in 0 0]; simp
  have hval₁ : lpIndefiniteFredholmBilin e₁ e₁ = 1 := by
    rw [lpIndefiniteFredholmBilin, bilinOfOp_apply]
    have hAe₁ : A e₁ = e₁ := by simp [A, hPe₁]
    rw [hAe₁, h_in 1 1]; simp
  have hdisj : Disjoint lpZeroCoordHyperplane.1
      (lpIndefiniteFredholmBilin.toBilinForm.orthogonal lpZeroCoordHyperplane.1) := by
    rw [Submodule.disjoint_def]; intro x hxW hxO
    have hPx : P x = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff (ℝ ∙ e₀)).mpr (coe_lpZeroCoordHyperplane ▸ hxW)
    have h0 := hxO x hxW
    rw [toBilinForm_apply, lpIndefiniteFredholmBilin, bilinOfOp_apply] at h0
    have hAx : A x = x := by simp [A, hPx]
    rwa [hAx, inner_self_eq_zero] at h0
  exact ⟨hFred, hSymm, hval₀, hval₁,
    hFred.isTopCompl_orthogonal_of_disjoint (Or.inl hSymm) lpZeroCoordHyperplane.2.1 hdisj⟩

end LpHyperplaneWitness

section LpCrossingWitness

/-- Diagonal sequence on `ℓ²(ℕ)` having `k` eigenvalues equal to `s` on the first `k` coordinates
and alternating eigenvalues `+1, -1` on the infinite tail `n ≥ k`. -/
@[expose] def lpCrossingSeq (k : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  if n < k then s else if Even (n - k) then 1 else -1

/-- Definitional unfolding of `lpCrossingSeq`. -/
theorem lpCrossingSeq_def (k : ℕ) (s : ℝ) (n : ℕ) :
    lpCrossingSeq k s n = if n < k then s else if Even (n - k) then 1 else -1 := rfl

/-- Boundedness in `ℓ^∞(ℕ)` of `lpCrossingSeq k s`. -/
lemma memℓp_lpCrossingSeq (k : ℕ) (s : ℝ) : Memℓp (lpCrossingSeq k s) ⊤ :=
  memℓp_infty ⟨max |s| 1, by rintro _ ⟨n, rfl⟩; dsimp only [lpCrossingSeq]; split_ifs <;> simp⟩

/-- Bounded diagonal operator on `ℓ²(ℕ)` induced by an `ℓ^∞(ℕ)` sequence. -/
@[expose] def lpDiagOp (d : ℕ → ℝ) (hd : Memℓp d ⊤) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM (p := 2) (⟨d, hd⟩ : lp (fun _ : ℕ ↦ ℝ) ⊤)

/-- Strongly indefinite path of self-adjoint Fredholm operators on `lp (fun _ : ℕ ↦ ℝ) 2`
having `k` eigenvalues crossing `0` transversely at `s = 0` and infinite positive and negative
inertia at every `s ∈ ℝ`. -/
@[expose] def lpCrossingPath (k : ℕ) (s : ℝ) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lpDiagOp (lpCrossingSeq k s) (memℓp_lpCrossingSeq k s)

/-- Definitional unfolding of `lpCrossingPath`. -/
theorem lpCrossingPath_def (k : ℕ) (s : ℝ) :
    lpCrossingPath k s = lp.diagonalCLM (p := 2) (⟨lpCrossingSeq k s, memℓp_lpCrossingSeq k s⟩ :
        lp (fun _ : ℕ ↦ ℝ) ⊤) := rfl

/-- Coordinatewise action of `lpCrossingPath`. -/
@[simp, grind =] theorem lpCrossingPath_apply (k : ℕ) (s : ℝ)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    (lpCrossingPath k s x) n = lpCrossingSeq k s n * x n :=
  lp.diagonalCLM_apply (p := 2) _ x n

/-- Continuity of `lpCrossingPath k` in the operator norm. -/
theorem continuous_lpCrossingPath (k : ℕ) : Continuous (lpCrossingPath k) := by
  refine Metric.continuous_iff.mpr fun s₀ ε hε ↦ ⟨ε, hε, fun s hs ↦ ?_⟩
  let d₁ : ℕ → ℝ := fun n ↦ if n < k then 1 else 0
  have hd₁ : Memℓp d₁ ⊤ :=
    memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; dsimp only [d₁]; split_ifs <;> norm_num⟩
  have hsub : lpCrossingPath k s - lpCrossingPath k s₀ = (s - s₀) • lpDiagOp d₁ hd₁ :=
    ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ by
      simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply, lpCrossingPath_apply, smul_apply,
        lp.coeFn_smul, Pi.smul_apply, lpDiagOp, lp.diagonalCLM_apply, lpCrossingSeq, d₁]
      split_ifs <;> ring
  have h1_norm : ‖lpDiagOp d₁ hd₁‖ ≤ 1 := by
    dsimp only [lpDiagOp]; rw [lp.norm_diagonalCLM]
    exact Real.iSup_le (fun n ↦ by change ‖d₁ n‖ ≤ 1; dsimp only [d₁]; split_ifs <;> norm_num)
      zero_le_one
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) h1_norm)
    (by simpa [Real.dist_eq] using hs)

/-- Self-adjointness of `lpCrossingPath k s` for every `s ∈ ℝ`. -/
theorem isSelfAdjoint_lpCrossingPath (k : ℕ) (s : ℝ) : IsSelfAdjoint (lpCrossingPath k s) := by
  rw [isSelfAdjoint_iff', ContinuousLinearMap.ext_iff]; intro x; apply ext_inner_right ℝ; intro y
  rw [adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun n ↦ by
    simp only [lpCrossingPath_apply, RCLike.inner_apply, conj_trivial]; ring

/-- Fredholmness of `lpCrossingPath k s` for every `s ∈ ℝ`. -/
theorem isFredholm_lpCrossingPath (k : ℕ) (s : ℝ) : (lpCrossingPath k s).IsFredholm := by
  let d_inv : ℕ → ℝ := fun n ↦ if n < k then 1 else if Even (n - k) then 1 else -1
  let d_fin : ℕ → ℝ := fun n ↦ if n < k then s - 1 else 0
  have hd_inv : Memℓp d_inv ⊤ :=
    memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; dsimp only [d_inv]; split_ifs <;> norm_num⟩
  have hd_fin : Memℓp d_fin ⊤ := memℓp_infty ⟨|s - 1| + 1, by
    rintro _ ⟨n, rfl⟩; dsimp only [d_fin]
    split_ifs <;> simp [Real.norm_eq_abs]; linarith [abs_nonneg (s - 1)]⟩
  have hdecomp : lpCrossingPath k s = lpDiagOp d_inv hd_inv + lpDiagOp d_fin hd_fin :=
    ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ by
      simp only [add_apply, lp.coeFn_add, Pi.add_apply, lpCrossingPath_apply, lpDiagOp,
        lp.diagonalCLM_apply, lpCrossingSeq, d_inv, d_fin]; split_ifs <;> ring
  have hinv_id (x : lp (fun _ : ℕ ↦ ℝ) 2) : lpDiagOp d_inv hd_inv (lpDiagOp d_inv hd_inv x) = x :=
    lp.ext <| funext fun n ↦ by
      simp only [lpDiagOp, lp.diagonalCLM_apply, d_inv]; split_ifs <;> ring
  have hcomp : IsCompactOperator (lpDiagOp d_fin hd_fin) := by
    refine lp.isCompactOperator_diagonalCLM (p := 2) (⟨d_fin, hd_fin⟩ : lp (fun _ : ℕ ↦ ℝ) ⊤) ?_
    rw [Filter.tendsto_def]; intro U hU; rw [Filter.mem_cofinite]
    refine (Finset.finite_toSet (Finset.range k)).subset fun n hn ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hnk; apply hn; rw [Set.mem_preimage]
    have h0' : ‖(⟨d_fin, hd_fin⟩ : lp (fun _ : ℕ ↦ ℝ) ⊤) n‖ = 0 := by
      change ‖d_fin n‖ = 0; dsimp only [d_fin]; simp [hnk]
    rw [h0']; exact mem_of_mem_nhds hU
  rw [hdecomp]; exact ContinuousLinearMap.IsFredholm.add_of_isCompactOperator
    (ContinuousLinearMap.IsInvertible.isFredholm
      ⟨ContinuousLinearEquiv.equivOfInverse _ _ hinv_id hinv_id, rfl⟩) hcomp

private noncomputable def lpBasisVec (i : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single (p := 2) (E := fun _ : ℕ ↦ ℝ) i (1 : ℝ)

private lemma inner_lpBasisVec_left (i : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪lpBasisVec i, x⟫_ℝ = x i := by
  rw [lp.inner_eq_tsum]
  have hterm (n : ℕ) : ⟪(lpBasisVec i) n, x n⟫_ℝ = if n = i then x i else 0 := by
    dsimp only [lpBasisVec]; simp only [lp.single_apply, RCLike.inner_apply, conj_trivial]
    split_ifs with h <;> simp [h]
  simp_rw [hterm, tsum_ite_eq]

private lemma lpCrossingPath_span_eig (k : ℕ) (s : ℝ) (m : ℕ) (c : ℝ)
    (idx : Fin m → ℕ) (hinj : Function.Injective idx)
    (hseq : ∀ j : Fin m, lpCrossingSeq k s (idx j) = c) :
    ∃ W : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
      FiniteDimensional ℝ W ∧ Module.finrank ℝ W = m ∧ ∀ w ∈ W, lpCrossingPath k s w = c • w := by
  let v : Fin m → lp (fun _ : ℕ ↦ ℝ) 2 := fun j ↦ lpBasisVec (idx j)
  have hv_orth : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun i j ↦ by
    dsimp only [v]; rw [inner_lpBasisVec_left]; dsimp only [lpBasisVec]
    by_cases hij : i = j
    · subst hij; simp [lp.single_apply]
    · simp [lp.single_apply, hij, hinj.ne hij]
  refine ⟨Submodule.span ℝ (Set.range v), FiniteDimensional.span_of_finite ℝ (Set.finite_range v),
    by rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin], fun w hw ↦ ?_⟩
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx; refine lp.ext <| funext fun r ↦ ?_
    simp only [v, lpCrossingPath_apply, lp.coeFn_smul, Pi.smul_apply, lpBasisVec, lp.single_apply,
      Pi.single_apply]; by_cases hr : r = idx j <;> simp [hr, hseq]
  | zero => simp
  | add _ _ _ _ ihx ihy => rw [map_add, ihx, ihy, smul_add]
  | smul _ _ _ ihx => rw [map_smul, ihx, smul_comm]

/-- Infinite negative inertia of `lpCrossingPath k s` for every `s ∈ ℝ`. -/
theorem negInertia_lpCrossingPath_eq_top (k : ℕ) (s : ℝ) :
    (lpCrossingPath k s).negInertia = ⊤ := by
  rw [ENat.eq_top_iff_forall_gt]; intro n
  obtain ⟨W, hfinW, hrankW, hact⟩ := lpCrossingPath_span_eig k s (n + 1) (-1)
    (fun j ↦ k + 2 * j.1 + 1) (fun a b h ↦ Fin.ext (by dsimp at h; omega)) fun j ↦ by
      dsimp only [lpCrossingSeq]
      rw [ite_eq_right_iff.mpr fun h ↦ by omega,
        ite_eq_right_iff.mpr fun h ↦ by rcases h with ⟨t, ht⟩; omega]
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n)) (by
    rw [Nat.succ_eq_add_one, ← hrankW]
    exact le_negInertia_of_isNegDefOn hfinW fun w hw hw0 ↦ by
      rw [innerBilinForm_apply, hact w hw, neg_one_smul, inner_neg_right, neg_lt_zero]
      exact real_inner_self_pos.mpr hw0)

/-- Infinite positive inertia of `lpCrossingPath k s` for every `s ∈ ℝ`. -/
theorem posInertia_lpCrossingPath_eq_top (k : ℕ) (s : ℝ) :
    (lpCrossingPath k s).posInertia = ⊤ := by
  rw [ENat.eq_top_iff_forall_gt]; intro n
  obtain ⟨W, hfinW, hrankW, hact⟩ := lpCrossingPath_span_eig k s (n + 1) 1
    (fun j ↦ k + 2 * j.1) (fun a b h ↦ Fin.ext (by dsimp at h; omega)) fun j ↦ by
      dsimp only [lpCrossingSeq]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]; simp
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n)) (by
    rw [Nat.succ_eq_add_one, ← hrankW]
    exact le_posInertia_of_isPosDefOn hfinW fun w hw hw0 ↦ by
      rw [innerBilinForm_apply, hact w hw, one_smul]; exact real_inner_self_pos.mpr hw0)

/-- On `[-1, 1]`, the strongly indefinite model path `lpCrossingPath k` has spectral flow
equal to `k`. -/
theorem spectralFlow_lpCrossingPath (k : ℕ) :
    ContinuousLinearMap.spectralFlow (lpCrossingPath k) (-1) 1 = (k : ℤ) := by
  let e_coord : Fin k → lp (fun _ : ℕ ↦ ℝ) 2 := fun j ↦ lpBasisVec j.1
  have he_orth : Orthonormal ℝ e_coord := orthonormal_iff_ite.mpr fun i j ↦ by
    dsimp only [e_coord]; rw [inner_lpBasisVec_left]; dsimp only [lpBasisVec]
    by_cases hij : i = j
    · subst hij; simp [lp.single_apply]
    · simp [lp.single_apply, hij, Fin.val_ne_of_ne hij]
  let K_k := Submodule.span ℝ (Set.range e_coord)
  have hfinK : FiniteDimensional ℝ K_k :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range e_coord)
  have : CompleteSpace K_k := FiniteDimensional.completeSpace ℝ K_k
  have hfinrankK : Module.finrank ℝ K_k = k := by
    rw [finrank_span_eq_card he_orth.linearIndependent, Fintype.card_fin]
  have horth_mem (x : lp (fun _ : ℕ ↦ ℝ) 2) : x ∈ K_kᗮ ↔ ∀ n < k, x n = 0 := by
    rw [Submodule.mem_orthogonal]; refine ⟨fun h n hn ↦ ?_, fun h u hu ↦ ?_⟩
    · have h0 := h (e_coord ⟨n, hn⟩) (Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩)
      dsimp only [e_coord] at h0; rwa [inner_lpBasisVec_left] at h0
    · induction hu using Submodule.span_induction with
      | mem y hy => obtain ⟨j, rfl⟩ := hy; rw [inner_lpBasisVec_left]; exact h j.1 j.2
      | zero => exact inner_zero_left _
      | add y z _ _ ihy ihz => rw [inner_add_left, ihy, ihz, add_zero]
      | smul c y _ ihy => rw [inner_smul_left, ihy, mul_zero]
  have hinvK (s : ℝ) : ∀ x ∈ K_k, lpCrossingPath k s x = s • x := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy; refine lp.ext <| funext fun r ↦ ?_
      simp only [e_coord, lpCrossingPath_apply, lp.coeFn_smul, Pi.smul_apply, lpBasisVec,
        lp.single_apply, Pi.single_apply, lpCrossingSeq]
      split_ifs with h1 h2 <;> simp_all
    | zero => simp
    | add _ _ _ _ ihx ihy => rw [map_add, ihx, ihy, smul_add]
    | smul _ _ _ ihx => rw [map_smul, ihx, smul_comm]
  let t : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
  let K_fam : Fin 1 → Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun _ ↦ K_k
  have hPart : IsAdmissibleSchurPartition (lpCrossingPath k) (-1) 1 1 t K_fam := by
    refine ⟨rfl, rfl, fun i ↦ by fin_cases i; dsimp only [t]; norm_num, fun i s _ ↦ ?_⟩
    fin_cases i; refine ⟨hfinK, ?_⟩
    let D := K_kᗮ.orthogonalProjectionOnto ∘L lpCrossingPath k s ∘L K_kᗮ.subtypeL
    have hD_inv : ∀ z : K_kᗮ, D (D z) = z := fun z ↦ by
      have hmem : lpCrossingPath k s z.1 ∈ K_kᗮ := (horth_mem _).mpr fun n hn ↦ by
        rw [lpCrossingPath_apply, (horth_mem z.1).mp z.2 n hn, mul_zero]
      have hinv2 : lpCrossingPath k s (lpCrossingPath k s z.1) = z.1 :=
        lp.ext <| funext fun n ↦ by
          rw [lpCrossingPath_apply, lpCrossingPath_apply]; by_cases hn : n < k
          · simp [(horth_mem z.1).mp z.2 n hn]
          · dsimp only [lpCrossingSeq]; simp only [hn, ↓reduceIte]; split_ifs <;> ring
      apply Subtype.ext
      change (K_kᗮ.orthogonalProjectionOnto (lpCrossingPath k s
        (K_kᗮ.orthogonalProjectionOnto (lpCrossingPath k s z.1))) : lp (fun _ : ℕ ↦ ℝ) 2) = z.1
      simp only [Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.starProjection_eq_self_iff.mpr hmem, hinv2,
        Submodule.starProjection_eq_self_iff.mpr z.2]
    exact ⟨ContinuousLinearEquiv.equivOfInverse D D hD_inv hD_inv, rfl⟩
  rw [spectralFlow_eq_sum_schur (by norm_num) (continuous_lpCrossingPath k).continuousOn
    (fun s _ ↦ ⟨isSelfAdjoint_lpCrossingPath k s, isFredholm_lpCrossingPath k s⟩) hPart]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, t, K_fam,
    Fin.castSucc_zero, Fin.succ_zero_eq_one, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
  have hS_eq (s : ℝ) (hs : s ∈ Set.Icc (-1) 1) :
      schurComplementOp (lpCrossingPath k s) K_k = s • ContinuousLinearMap.id ℝ K_k := by
    obtain ⟨_, hAdmD⟩ := hPart.2.2.2 0 s (by simpa [t] using hs)
    rw [schurComplementOp_eq (lpCrossingPath k s) K_k hAdmD]
    refine ContinuousLinearMap.ext fun w ↦ Subtype.ext ?_
    have hB0 : K_kᗮ.orthogonalProjectionOnto (lpCrossingPath k s w.1) = 0 := by
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal,
        hinvK s w.1 w.2]; exact K_k.smul_mem s w.2
    simp only [sub_apply, comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      smul_apply, ContinuousLinearMap.id_apply, Submodule.coe_smul]
    rw [hB0, map_zero, ZeroMemClass.coe_zero, map_zero, map_zero, sub_zero, hinvK s w.1 w.2,
      Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_eq_self_iff.mpr (K_k.smul_mem s w.2)]
  have hneg_m1 : (schurComplementOp (lpCrossingPath k (-1)) K_k).negInertia.toNat = k := by
    rw [hS_eq (-1) (by norm_num), ← hfinrankK, negInertia_toNat_eq_innerBilinForm_negInertiaIndex]
    refine le_antisymm (LinearMap.BilinForm.negInertiaIndex_le_of_forall_le _
      fun W _ _ _ ↦ Submodule.finrank_le W) ?_
    rw [← finrank_top]; exact LinearMap.BilinForm.finrank_le_negInertiaIndex
      ((((-1 : ℝ) • ContinuousLinearMap.id ℝ K_k).innerBilinForm).negDefDims_bddAbove_of_finite ⊤)
      le_top fun w _ hw0 ↦ by
        rw [innerBilinForm_apply, smul_apply, ContinuousLinearMap.id_apply,
          neg_one_smul, inner_neg_right, neg_lt_zero]; exact real_inner_self_pos.mpr hw0
  have hneg_p1 : (schurComplementOp (lpCrossingPath k 1) K_k).negInertia.toNat = 0 := by
    rw [hS_eq 1 (by norm_num), one_smul, negInertia_toNat_eq_innerBilinForm_negInertiaIndex]
    refine le_antisymm
      (LinearMap.BilinForm.negInertiaIndex_le_of_forall_le _ fun W _ _ hW ↦ ?_) (Nat.zero_le _)
    rw [(Submodule.eq_bot_iff W).mpr fun w hw ↦ by
      by_contra hw0; have hlt := hW w hw hw0
      rw [innerBilinForm_apply, ContinuousLinearMap.id_apply] at hlt
      linarith [real_inner_self_nonneg (x := w)], finrank_bot]
  rw [hneg_m1, hneg_p1]; ring

end LpCrossingWitness

section StdLpSymplecticModel

private theorem isLagrangian_iff_eq_orthogonal_lp {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : TauCeti.SymplecticForm V} {L : Submodule ℝ V} :
    ω.IsLagrangian L ↔ ω.orthogonal L = L :=
  ⟨fun hL ↦ le_antisymm (TauCeti.SymplecticForm.isCoisotropic_iff_le.mp hL.isCoisotropic)
      (TauCeti.SymplecticForm.isIsotropic_iff_le.mp hL.isIsotropic),
   fun h ↦ TauCeti.SymplecticForm.isLagrangian_iff.mpr
      ⟨TauCeti.SymplecticForm.isIsotropic_iff_le.mpr h.symm.le,
       TauCeti.SymplecticForm.isCoisotropic_iff_le.mpr h.le⟩⟩

private abbrev StdLpHilbert :=
  WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2)

private def stdSymplecticSwapCLE : StdLpHilbert ≃L[ℝ] StdLpHilbert :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)).trans
    (({ toFun := fun p ↦ (p.2, -p.1)
        invFun := fun q ↦ (-q.2, q.1)
        left_inv := fun ⟨x₁, x₂⟩ ↦ by simp
        right_inv := fun ⟨y₁, y₂⟩ ↦ by simp
        map_add' := fun _ _ ↦ by simp [add_comm]
        map_smul' := fun _ _ ↦ by simp
        continuous_toFun := continuous_snd.prodMk continuous_fst.neg
        continuous_invFun := continuous_snd.neg.prodMk continuous_fst } :
      (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) ≃L[ℝ]
        (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2)).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)).symm)

private def stdSymplecticBilin : StdLpHilbert →L[ℝ] StdLpHilbert →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟪stdSymplecticSwapCLE x, y⟫_ℝ
          map_add' := fun _ _ ↦ inner_add_right _ _ _
          map_smul' := fun _ _ ↦ inner_smul_right _ _ _ }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [inner_add_left]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [inner_smul_left] }
    ‖(stdSymplecticSwapCLE : StdLpHilbert →L[ℝ] StdLpHilbert)‖ fun x y ↦ by
      change |⟪stdSymplecticSwapCLE x, y⟫_ℝ| ≤ _
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((stdSymplecticSwapCLE : StdLpHilbert →L[ℝ] StdLpHilbert).le_opNorm x) (norm_nonneg y))

private lemma stdSymplecticBilin_apply (x y : StdLpHilbert) :
    stdSymplecticBilin x y = ⟪WithLp.snd x, WithLp.fst y⟫_ℝ - ⟪WithLp.fst x, WithLp.snd y⟫_ℝ := by
  change ⟪stdSymplecticSwapCLE x, y⟫_ℝ = _
  rw [WithLp.prod_inner_apply]
  change ⟪WithLp.snd x, WithLp.fst y⟫_ℝ + ⟪-WithLp.fst x, WithLp.snd y⟫_ℝ = _
  rw [inner_neg_left]; ring

/-- Standard strongly non-degenerate continuous symplectic form
`ω((x₁, x₂), (y₁, y₂)) = ⟪x₂, y₁⟫ - ⟪x₁, y₂⟫` on `ℓ²(ℕ) ⊕₂ ℓ²(ℕ)`. -/
def stdSymplecticForm :
    ContinuousSymplecticForm (WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2)) where
  toContinuousBilin := stdSymplecticBilin
  skew_symm x y := by
    rw [stdSymplecticBilin_apply, stdSymplecticBilin_apply, real_inner_comm (WithLp.snd x),
      real_inner_comm (WithLp.fst x)]
    ring
  isInvertible := by
    let dual := InnerProductSpace.toDual ℝ StdLpHilbert
    let e : StdLpHilbert ≃L[ℝ] StrongDual ℝ StdLpHilbert :=
      stdSymplecticSwapCLE.trans dual.toContinuousLinearEquiv
    refine ⟨e, ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ ?_⟩
    change ⟪stdSymplecticSwapCLE x, y⟫_ℝ = stdSymplecticBilin x y; rfl

/-- Evaluation formula for `stdSymplecticForm`. -/
@[simp] theorem stdSymplecticForm_apply
    (x y : WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2)) :
    stdSymplecticForm x y = ⟪WithLp.snd x, WithLp.fst y⟫_ℝ - ⟪WithLp.fst x, WithLp.snd y⟫_ℝ :=
  stdSymplecticBilin_apply x y

/-- The horizontal Lagrangian subspace `ℓ²(ℕ) × {0}` for `stdSymplecticForm`. -/
@[expose] def stdHorizontalLagrangian : HilbertableLagrangianGrassmannian stdSymplecticForm :=
  ⟨(WithLp.sndL 2 ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)).ker,
   by
     rw [isLagrangian_iff_eq_orthogonal_lp]
     refine Submodule.ext fun x ↦ ?_
     rw [TauCeti.SymplecticForm.mem_orthogonal_iff, LinearMap.mem_ker]
     refine ⟨fun hx ↦ ?_, fun hx y hy ↦ ?_⟩
     · have h0 := hx (WithLp.toLp 2 (WithLp.snd x, (0 : lp (fun _ : ℕ ↦ ℝ) 2)))
         (by rw [LinearMap.mem_ker]; rfl)
       change stdSymplecticBilin (WithLp.toLp 2 (WithLp.snd x, 0)) x = 0 at h0
       simp only [stdSymplecticBilin_apply, WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_left,
         zero_sub, neg_eq_zero] at h0
       exact inner_self_eq_zero.mp h0
     · rw [LinearMap.mem_ker] at hy
       change WithLp.snd x = 0 at hx
       change WithLp.snd y = 0 at hy
       change stdSymplecticBilin y x = 0
       rw [stdSymplecticBilin_apply, hx, hy, inner_zero_left, inner_zero_right, sub_zero]⟩

/-- Underlying submodule of `stdHorizontalLagrangian`. -/
@[simp] theorem stdHorizontalLagrangian_coe :
    stdHorizontalLagrangian.1 =
      (WithLp.sndL 2 ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)).ker := rfl

/-- The vertical Lagrangian subspace `{0} × ℓ²(ℕ)` for `stdSymplecticForm`. -/
@[expose] def stdVerticalLagrangian : HilbertableLagrangianGrassmannian stdSymplecticForm :=
  ⟨(WithLp.fstL 2 ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)).ker,
   by
     rw [isLagrangian_iff_eq_orthogonal_lp]
     refine Submodule.ext fun x ↦ ?_
     rw [TauCeti.SymplecticForm.mem_orthogonal_iff, LinearMap.mem_ker]
     refine ⟨fun hx ↦ ?_, fun hx y hy ↦ ?_⟩
     · have h0 := hx (WithLp.toLp 2 ((0 : lp (fun _ : ℕ ↦ ℝ) 2), WithLp.fst x))
         (by rw [LinearMap.mem_ker]; rfl)
       change stdSymplecticBilin (WithLp.toLp 2 (0, WithLp.fst x)) x = 0 at h0
       simp only [stdSymplecticBilin_apply, WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_left,
         sub_zero] at h0
       exact inner_self_eq_zero.mp h0
     · rw [LinearMap.mem_ker] at hy
       change WithLp.fst x = 0 at hx
       change WithLp.fst y = 0 at hy
       change stdSymplecticBilin y x = 0
       rw [stdSymplecticBilin_apply, hx, hy, inner_zero_left, inner_zero_right, sub_zero]⟩

/-- Underlying submodule of `stdVerticalLagrangian`. -/
@[simp] theorem stdVerticalLagrangian_coe :
    stdVerticalLagrangian.1 =
      (WithLp.fstL 2 ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)).ker := rfl

/-- The horizontal and vertical Lagrangian subspaces `ℓ²(ℕ) × {0}` and `{0} × ℓ²(ℕ)` are
complementary in `ℓ²(ℕ) ⊕₂ ℓ²(ℕ)`. -/
theorem isCompl_stdLagrangians :
    IsCompl stdHorizontalLagrangian.1 stdVerticalLagrangian.1 := by
  refine ⟨Submodule.disjoint_def.mpr fun x hx₀ hx₁ ↦ ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · change x ∈ (WithLp.sndL 2 ℝ _ _).ker at hx₀
    change x ∈ (WithLp.fstL 2 ℝ _ _).ker at hx₁
    rw [LinearMap.mem_ker] at hx₀ hx₁
    exact (WithLp.equiv 2 _).injective (Prod.ext hx₁ hx₀)
  · have hsplit : x = WithLp.toLp 2 (WithLp.fst x, (0 : lp (fun _ : ℕ ↦ ℝ) 2)) +
        WithLp.toLp 2 ((0 : lp (fun _ : ℕ ↦ ℝ) 2), WithLp.snd x) :=
      (WithLp.equiv 2 _).injective (Prod.ext (by simp) (by simp))
    rw [hsplit]
    exact Submodule.add_mem_sup
      (show WithLp.toLp 2 (WithLp.fst x, 0) ∈ stdHorizontalLagrangian.1 from
        LinearMap.mem_ker.mpr rfl)
      (show WithLp.toLp 2 (0, WithLp.snd x) ∈ stdVerticalLagrangian.1 from
        LinearMap.mem_ker.mpr rfl)

private def stdHorIsometry : lp (fun _ : ℕ ↦ ℝ) 2 ≃ₗᵢ[ℝ] stdHorizontalLagrangian.1 where
  toFun u := ⟨WithLp.toLp 2 (u, 0), by rw [stdHorizontalLagrangian_coe, LinearMap.mem_ker]; rfl⟩
  invFun x := WithLp.fst x.1
  left_inv _ := rfl
  right_inv x := Subtype.ext ((WithLp.equiv 2 _).injective
    (Prod.ext rfl (by
      have hx : (x : WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2)) ∈
          stdHorizontalLagrangian.1 := x.2
      change WithLp.snd x.1 = 0 at hx
      exact hx.symm)))
  map_add' _ _ := Subtype.ext ((WithLp.equiv 2 _).injective (Prod.ext rfl (add_zero 0).symm))
  map_smul' _ _ := Subtype.ext ((WithLp.equiv 2 _).injective (Prod.ext rfl (smul_zero _).symm))
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪WithLp.toLp 2 (u, (0 : lp (fun _ : ℕ ↦ ℝ) 2)),
      WithLp.toLp 2 (u, (0 : lp (fun _ : ℕ ↦ ℝ) 2))⟫_ℝ = ⟪u, u⟫_ℝ
    rw [WithLp.prod_inner_apply, inner_zero_left, add_zero]

private def stdVertIsometry : lp (fun _ : ℕ ↦ ℝ) 2 ≃ₗᵢ[ℝ] stdVerticalLagrangian.1 where
  toFun u := ⟨WithLp.toLp 2 (0, u), by rw [stdVerticalLagrangian_coe, LinearMap.mem_ker]; rfl⟩
  invFun x := WithLp.snd x.1
  left_inv _ := rfl
  right_inv x := Subtype.ext ((WithLp.equiv 2 _).injective
    (Prod.ext (by
      have hx : (x : WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2)) ∈
          stdVerticalLagrangian.1 := x.2
      change WithLp.fst x.1 = 0 at hx
      exact hx.symm) rfl))
  map_add' _ _ := Subtype.ext ((WithLp.equiv 2 _).injective (Prod.ext (add_zero 0).symm rfl))
  map_smul' _ _ := Subtype.ext ((WithLp.equiv 2 _).injective (Prod.ext (smul_zero _).symm rfl))
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪WithLp.toLp 2 ((0 : lp (fun _ : ℕ ↦ ℝ) 2), u),
      WithLp.toLp 2 ((0 : lp (fun _ : ℕ ↦ ℝ) 2), u)⟫_ℝ = ⟪u, u⟫_ℝ
    rw [WithLp.prod_inner_apply, inner_zero_left, zero_add]

private def lpCrossingGraphOp (k : ℕ) (s : ℝ) :
    stdHorizontalLagrangian.1 →L[ℝ] stdVerticalLagrangian.1 :=
  stdVertIsometry.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    lpCrossingPath k s ∘L stdHorIsometry.symm.toContinuousLinearEquiv.toContinuousLinearMap

private lemma graphBilin_lpCrossingGraphOp (k : ℕ) (s : ℝ) (u v : lp (fun _ : ℕ ↦ ℝ) 2) :
    bilinOfGraphOp stdHorizontalLagrangian stdVerticalLagrangian (lpCrossingGraphOp k s)
      (stdHorIsometry u) (stdHorIsometry v) = ⟪lpCrossingPath k s u, v⟫_ℝ := by
  rw [bilinOfGraphOp_apply, ← ContinuousSymplecticForm.coe_apply, stdSymplecticForm_apply]
  have h1 : WithLp.snd (lpCrossingGraphOp k s (stdHorIsometry u)).1 = lpCrossingPath k s u := rfl
  have h2 : WithLp.fst (stdHorIsometry v).1 = v := rfl
  have h3 : WithLp.fst (lpCrossingGraphOp k s (stdHorIsometry u)).1 = 0 := rfl
  have h4 : WithLp.snd (stdHorIsometry v).1 = 0 := rfl
  rw [h1, h2, h3, h4, inner_zero_left, sub_zero]

private lemma isSymm_lpCrossingGraphBilin (k : ℕ) (s : ℝ) :
    (bilinOfGraphOp stdHorizontalLagrangian stdVerticalLagrangian
      (lpCrossingGraphOp k s)).toBilinForm.IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨u, rfl⟩ := stdHorIsometry.surjective x
  obtain ⟨v, rfl⟩ := stdHorIsometry.surjective y
  simp only [ContinuousLinearMap.toBilinForm_apply, graphBilin_lpCrossingGraphOp]
  have hSA := isSelfAdjoint_lpCrossingPath k s
  rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, hSA.adjoint_eq]

private lemma lpCrossingLagrangian_mem_chart (k : ℕ) (s : ℝ) :
    IsCompl (CodimGrassmannian.graphSubmodule (lpCrossingGraphOp k s)) stdVerticalLagrangian.1 :=
  isCompl_graphSubmodule isCompl_stdLagrangians (lpCrossingGraphOp k s)

private def lpCrossingLagBase (k : ℕ) (s : ℝ) :
    HilbertableLagrangianGrassmannian stdSymplecticForm :=
  ⟨CodimGrassmannian.graphSubmodule (lpCrossingGraphOp k s),
   (isLagrangian_graphSubmodule_iff isCompl_stdLagrangians (lpCrossingGraphOp k s)).mpr
     (isSymm_lpCrossingGraphBilin k s)⟩

private lemma graphBilinForm_lpCrossingLagBase (k : ℕ) (s : ℝ) :
    graphBilinForm stdHorizontalLagrangian stdVerticalLagrangian (lpCrossingLagBase k s) =
      bilinOfGraphOp stdHorizontalLagrangian stdVerticalLagrangian (lpCrossingGraphOp k s) := by
  ext x y
  dsimp only [lpCrossingLagBase]
  rw [graphBilinForm_apply, bilinOfGraphOp_apply,
    graphOp_graphSubmodule isCompl_stdLagrangians (isSymm_lpCrossingGraphBilin k s)]

/-- Path of Fredholm Lagrangian graphs `s ↦ Γ(lpCrossingPath k s)` in
`FredholmLagrangianGrassmannian stdSymplecticForm stdHorizontalLagrangian` having `k` eigenvalues
crossing `0` at `s = 0`. -/
def lpCrossingLagrangian (k : ℕ) (s : ℝ) :
    FredholmLagrangianGrassmannian stdSymplecticForm stdHorizontalLagrangian :=
  ⟨lpCrossingLagBase k s, by
    rw [FredholmLagrangianGrassmannian.isFredholmPair_iff_isFredholm_graphBilinForm
          isCompl_stdLagrangians (lpCrossingLagrangian_mem_chart k s),
        graphBilinForm_lpCrossingLagBase]
    refine (isFredholm_congrBilin_iff stdHorIsometry.toContinuousLinearEquiv _).mp ?_
    refine (isFredholm_rieszOp_iff _).mp ?_
    have hriesz :
        ((bilinOfGraphOp stdHorizontalLagrangian stdVerticalLagrangian
          (lpCrossingGraphOp k s)).congrBilin stdHorIsometry.toContinuousLinearEquiv).rieszOp =
        lpCrossingPath k s :=
      ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ by
        rw [inner_rieszOp_left]; exact graphBilin_lpCrossingGraphOp k s u v
    rw [hriesz]; exact isFredholm_lpCrossingPath k s⟩

/-- Membership in `lpCrossingLagrangian k s`: `(x₁, x₂)` belongs to the graph
subspace iff `lpCrossingPath k s x₁ = x₂`. -/
@[simp] theorem mem_lpCrossingLagrangian_iff (k : ℕ) (s : ℝ)
    (x : WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2)) :
    x ∈ (lpCrossingLagrangian k s).1.1 ↔ lpCrossingPath k s (WithLp.fst x) = WithLp.snd x := by
  change x ∈ CodimGrassmannian.graphSubmodule (lpCrossingGraphOp k s) ↔ _
  rw [CodimGrassmannian.graphSubmodule_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hu2 : WithLp.snd u.1 = 0 := by have h := u.2; change WithLp.snd u.1 = 0 at h; exact h
    have hT1 : WithLp.fst (lpCrossingGraphOp k s u).1 = 0 := by
      have h := (lpCrossingGraphOp k s u).2
      change WithLp.fst (lpCrossingGraphOp k s u).1 = 0 at h; exact h
    have h1 : WithLp.fst x = stdHorIsometry.symm u := by
      rw [← hu]
      change WithLp.fst u.1 + WithLp.fst (lpCrossingGraphOp k s u).1 = stdHorIsometry.symm u
      rw [hT1, add_zero]; rfl
    have h2 : WithLp.snd x = lpCrossingPath k s (stdHorIsometry.symm u) := by
      rw [← hu]
      change WithLp.snd u.1 + WithLp.snd (lpCrossingGraphOp k s u).1 = _
      rw [hu2, zero_add]; rfl
    rw [h1, h2]
  · intro h
    refine ⟨stdHorIsometry (WithLp.fst x), ?_⟩
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext ?_ ?_
    · change WithLp.fst (stdHorIsometry (WithLp.fst x)).1 +
        WithLp.fst (lpCrossingGraphOp k s (stdHorIsometry (WithLp.fst x))).1 = WithLp.fst x
      change WithLp.fst x + 0 = WithLp.fst x
      rw [add_zero]
    · change WithLp.snd (stdHorIsometry (WithLp.fst x)).1 +
        WithLp.snd (lpCrossingGraphOp k s (stdHorIsometry (WithLp.fst x))).1 = WithLp.snd x
      change 0 + lpCrossingPath k s (WithLp.fst x) = WithLp.snd x
      rw [zero_add, h]

/-- Norm-continuity of `s ↦ lpCrossingLagrangian k s`. -/
theorem continuous_lpCrossingLagrangian (k : ℕ) : Continuous (lpCrossingLagrangian k) := by
  refine Continuous.subtype_mk ?_ _
  let hChart := graphChartHomeomorph stdHorizontalLagrangian stdVerticalLagrangian
    isCompl_stdLagrangians
  let f : ℝ → {B : stdHorizontalLagrangian.1 →L[ℝ] stdHorizontalLagrangian.1 →L[ℝ] ℝ //
      B.toBilinForm.IsSymm} := fun s ↦
    ⟨bilinOfGraphOp stdHorizontalLagrangian stdVerticalLagrangian (lpCrossingGraphOp k s),
     isSymm_lpCrossingGraphBilin k s⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    have h_op : Continuous (lpCrossingGraphOp k) :=
      continuous_const.clm_comp ((continuous_lpCrossingPath k).clm_comp continuous_const)
    exact (bilinOfGraphOp stdHorizontalLagrangian stdVerticalLagrangian).continuous.comp h_op
  have hval : (fun s ↦ lpCrossingLagBase k s) = fun s ↦ (hChart.symm (f s)).1 := by
    funext s
    have h1 : hChart ⟨lpCrossingLagBase k s, lpCrossingLagrangian_mem_chart k s⟩ = f s :=
      Subtype.ext ((graphChartHomeomorph_coe stdHorizontalLagrangian stdVerticalLagrangian
        isCompl_stdLagrangians _).trans (graphBilinForm_lpCrossingLagBase k s))
    exact congrArg Subtype.val ((congrArg hChart.symm h1).symm.trans
      (hChart.symm_apply_apply ⟨lpCrossingLagBase k s, lpCrossingLagrangian_mem_chart k s⟩)).symm
  change Continuous (fun s ↦ lpCrossingLagBase k s)
  rw [hval]; exact continuous_subtype_val.comp (hChart.symm.continuous.comp hf_cont)

/-- The Maslov index of `lpCrossingLagrangian k` relative to `stdHorizontalLagrangian` on
`[-1, 1]` equals `k`. -/
theorem maslovIndex_lpCrossingLagrangian (k : ℕ) :
    maslovIndex stdSymplecticForm stdHorizontalLagrangian (lpCrossingLagrangian k) (-1) 1 =
      (k : ℤ) := by
  have hmem : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      IsCompl (lpCrossingLagrangian k s).1.1 stdVerticalLagrangian.1 :=
    fun s _ ↦ lpCrossingLagrangian_mem_chart k s
  have hcont_Q : ContinuousOn
      (fun s ↦ graphBilinForm stdHorizontalLagrangian stdVerticalLagrangian
        (lpCrossingLagrangian k s).1) (Set.Icc (-1) 1) := by
    let hChart := graphChartHomeomorph stdHorizontalLagrangian stdVerticalLagrangian
      isCompl_stdLagrangians
    let domMap : Set.Icc (-1 : ℝ) 1 → graphChartDomain stdVerticalLagrangian := fun s ↦
      ⟨(lpCrossingLagrangian k s.1).1, hmem s.1 s.2⟩
    have hdom_cont : Continuous domMap :=
      (continuous_subtype_val.comp
        (continuousOn_iff_continuous_domRestrict.mp
          (continuous_lpCrossingLagrangian k).continuousOn)).subtype_mk _
    exact continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_subtype_val.comp (hChart.continuous.comp hdom_cont)).congr fun s ↦
        graphChartHomeomorph_coe stdHorizontalLagrangian stdVerticalLagrangian
          isCompl_stdLagrangians (domMap s))
  have hFred_Q : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (graphBilinForm stdHorizontalLagrangian stdVerticalLagrangian
        (lpCrossingLagrangian k s).1).toBilinForm.IsSymm ∧
      (graphBilinForm stdHorizontalLagrangian stdVerticalLagrangian
        (lpCrossingLagrangian k s).1).IsFredholm := fun s hs ↦
    ⟨isSymm_graphBilinForm isCompl_stdLagrangians (hmem s hs),
     (FredholmLagrangianGrassmannian.isFredholmPair_iff_isFredholm_graphBilinForm
       isCompl_stdLagrangians (hmem s hs)).mp (lpCrossingLagrangian k s).2⟩
  have hriesz_eq (s : ℝ) :
      ((graphBilinForm stdHorizontalLagrangian stdVerticalLagrangian
        (lpCrossingLagrangian k s).1).congrBilin
          stdHorIsometry.toContinuousLinearEquiv).rieszOp =
      lpCrossingPath k s := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    rw [inner_rieszOp_left, congrBilin_apply]
    change graphBilinForm stdHorizontalLagrangian stdVerticalLagrangian
      (lpCrossingLagBase k s) (stdHorIsometry u) (stdHorIsometry v) = _
    rw [graphBilinForm_lpCrossingLagBase, graphBilin_lpCrossingGraphOp]
  rw [maslovIndex_eq_bilinSpectralFlow_of_mem_chart isCompl_stdLagrangians (by norm_num)
        (continuous_lpCrossingLagrangian k).continuousOn hmem,
      bilinSpectralFlow_eq_spectralFlow stdHorIsometry.toContinuousLinearEquiv _ (-1) 1
        (by norm_num) hcont_Q hFred_Q,
      spectralFlow_congr_eqOn fun s _ ↦ hriesz_eq s,
      spectralFlow_lpCrossingPath k]

end StdLpSymplecticModel

end Papers.arxiv_2410_06930

end
