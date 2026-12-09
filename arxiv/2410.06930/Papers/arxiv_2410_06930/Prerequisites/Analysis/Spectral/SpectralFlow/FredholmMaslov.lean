/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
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

public import PaperLib.Analysis.Spectral.SpectralFlow.FredholmPair
public import Papers.arxiv_2410_06930.Prerequisites.Analysis.Spectral.SpectralFlow.SpectralFlowHomotopy

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.MetricSpace.Basic

/-!
# Maslov Index on the Fredholm Lagrangian Grassmannian

Constructs the integer-valued Maslov index `SpectralFlow.maslovIndex` on the Fredholm Lagrangian
Grassmannian `FredholmLagrangianGrassmannian ω L₀` over any real Hilbertable symplectic Banach
space `(E, ω)`, proves chart-change invariance of `ContinuousLinearMap.bilinSpectralFlow` for
graph bilinear forms, and establishes partition independence, local chart representation,
concatenation additivity, fixed-endpoint homotopy invariance, and axiomatic uniqueness
(Eidam--Piccione).

## Main declarations

* `SpectralFlow.IsChartCoveredPartition`, `SpectralFlow.isChartCoveredPartition_def`:
  chart-covered partitions of a closed interval `[a, b]` along a path in
  `FredholmLagrangianGrassmannian ω L₀`.
* `SpectralFlow.maslovIndex`, `SpectralFlow.maslovIndex_eq_zero_of_not`:
  Maslov index defined via local graph-chart bilinear spectral flows (with `0` outside the valid
  domain).
* `SpectralFlow.bilinSpectralFlow_graphBilinForm_eq_of_isCompl`:
  chart-change invariance of local bilinear spectral flow across overlapping Lagrangian graph
  charts.
* `SpectralFlow.maslovIndex_eq_sum_charts`,
  `SpectralFlow.maslovIndex_eq_bilinSpectralFlow_of_mem_chart`,
  `SpectralFlow.maslovIndex_add_adjacent`, `SpectralFlow.maslovIndex_eq_of_homotopy`,
  `SpectralFlow.maslovIndex_unique`:
  partition independence, local chart formula, concatenation additivity, fixed-endpoint homotopy
  invariance, and axiomatic uniqueness.
-/

public section
noncomputable section

open Module Submodule Topology Filter

universe u

namespace SpectralFlow

/-! ### Private Algebraic, Continuity, and Grid-Telescoping Helpers -/

section Helpers

private theorem eq_orthogonal_of_isLagrangian {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : TauCeti.SymplecticForm V} {L : Submodule ℝ V} (hL : ω.IsLagrangian L) :
    ω.orthogonal L = L :=
  le_antisymm (TauCeti.SymplecticForm.isCoisotropic_iff_le.mp hL.isCoisotropic)
    (TauCeti.SymplecticForm.isIsotropic_iff_le.mp hL.isIsotropic)

private theorem isUnit_clm_iff_isInvertible {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (T : H →L[ℝ] H) :
    IsUnit T ↔ T.IsInvertible :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨ContinuousLinearEquiv.unitsEquiv ℝ H u, by ext x; exact DFunLike.congr_fun hu x⟩,
   fun ⟨e, he⟩ ↦ ⟨(ContinuousLinearEquiv.unitsEquiv ℝ H).symm e,
     by ext x; exact DFunLike.congr_fun he x⟩⟩

private theorem continuousAt_inv_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {T₀ : G →L[ℝ] G} (hT₀ : T₀.IsInvertible) :
    ContinuousAt ContinuousLinearMap.inverse T₀ := by
  by_cases hG : Subsingleton G
  · exact (continuous_const (y := (0 : G →L[ℝ] G)).congr
      fun _ ↦ Subsingleton.elim 0 _).continuousAt
  · let _ : Nontrivial G := not_subsingleton_iff_nontrivial.mp hG
    obtain ⟨e, he⟩ := hT₀
    rw [← he, ← ContinuousLinearMap.ringInverse_eq_inverse]
    exact NormedRing.inverse_continuousAt ((ContinuousLinearEquiv.unitsEquiv ℝ G).symm e)

private lemma sum_grid_add_adjacent (g : ℝ → ℝ → ℤ) {a b : ℝ}
    (hadd : ∀ x m y, a ≤ x → x ≤ m → m ≤ y → y ≤ b → g x y = g x m + g m y)
    (hzero : ∀ x ∈ Set.Icc a b, g x x = 0) {u v : ℝ} (hau : a ≤ u) (hvb : v ≤ b)
    (N : ℕ) (z : Fin (N + 1) → ℝ)
    (hz0 : z 0 = u) (hzl : z (Fin.last N) = v) (hz_mono : Monotone z) :
    ∑ i : Fin N, g (z i.castSucc) (z i.succ) = g u v := by
  induction N generalizing v with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    obtain rfl : u = v := hz0.symm.trans (by rw [← hzl]; rfl)
    exact (hzero u ⟨hau, hvb⟩).symm
  | succ N ih =>
    have hmid_le : z (Fin.last N).castSucc ≤ v :=
      hzl ▸ hz_mono (Fin.castSucc_le_succ (Fin.last N))
    rw [Fin.sum_univ_castSucc,
      show ∑ i : Fin N, g (z i.castSucc.castSucc) (z i.castSucc.succ) =
        ∑ i : Fin N, g (z i.castSucc.castSucc) (z i.succ.castSucc) from
        Finset.sum_congr rfl fun i _ ↦ by
          rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl],
      ih (hmid_le.trans hvb) (fun j : Fin (N + 1) ↦ z j.castSucc) hz0 rfl
        (fun _ _ hij ↦ hz_mono hij),
      show z (Fin.last N).succ = v from hzl]
    exact (hadd u (z (Fin.last N).castSucc) v hau (hz0 ▸ hz_mono (Fin.zero_le _))
      hmid_le hvb).symm

private lemma rectangle_grid_telescope (φ_h φ_v : ℝ → ℝ → ℝ → ℤ)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (δ : ℝ) (hδ_pos : 0 < δ)
    (hadd_h : ∀ y ∈ Set.Icc c d, ∀ u m v, a ≤ u → u ≤ m → m ≤ v → v ≤ b →
      φ_h y u v = φ_h y u m + φ_h y m v)
    (hzero_h : ∀ y ∈ Set.Icc c d, ∀ u ∈ Set.Icc a b, φ_h y u u = 0)
    (hadd_v : ∀ x ∈ Set.Icc a b, ∀ u m v, c ≤ u → u ≤ m → m ≤ v → v ≤ d →
      φ_v x u v = φ_v x u m + φ_v x m v)
    (hzero_v : ∀ x ∈ Set.Icc a b, ∀ u ∈ Set.Icc c d, φ_v x u u = 0)
    (hcell : ∀ x₀ x₁ y₀ y₁, a ≤ x₀ → x₀ ≤ x₁ → x₁ ≤ b → c ≤ y₀ → y₀ ≤ y₁ → y₁ ≤ d →
      x₁ - x₀ < δ → y₁ - y₀ < δ →
      φ_h y₀ x₀ x₁ + φ_v x₁ y₀ y₁ - φ_h y₁ x₀ x₁ - φ_v x₀ y₀ y₁ = 0) :
    (φ_h c a b - φ_h d a b) + (φ_v b c d - φ_v a c d) = 0 := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max ((b - a) / δ) ((d - c) / δ) + 1)
  have hM_gt : max ((b - a) / δ) ((d - c) / δ) < (M : ℝ) := lt_trans (lt_add_one _) hM
  have hM_real : (0 : ℝ) < (M : ℝ) :=
    lt_of_le_of_lt (le_max_of_le_left (div_nonneg (sub_nonneg.mpr hab) hδ_pos.le)) hM_gt
  have hstep_x : (b - a) / (M : ℝ) < δ := (div_lt_iff₀ hM_real).mpr
    (((div_lt_iff₀ hδ_pos).mp (lt_of_le_of_lt (le_max_left _ _) hM_gt)).trans_eq (mul_comm _ _))
  have hstep_y : (d - c) / (M : ℝ) < δ := (div_lt_iff₀ hM_real).mpr
    (((div_lt_iff₀ hδ_pos).mp (lt_of_le_of_lt (le_max_right _ _) hM_gt)).trans_eq (mul_comm _ _))
  let x : Fin (M + 1) → ℝ := fun i ↦ a + (i.1 : ℝ) * (b - a) / (M : ℝ)
  let y : Fin (M + 1) → ℝ := fun j ↦ c + (j.1 : ℝ) * (d - c) / (M : ℝ)
  have hx0 : x 0 = a := by simp [x]
  have hy0 : y 0 = c := by simp [y]
  have hxl : x (Fin.last M) = b := by simp only [x, Fin.val_last]; field_simp [hM_real.ne']; ring
  have hyl : y (Fin.last M) = d := by simp only [y, Fin.val_last]; field_simp [hM_real.ne']; ring
  have hx_mono : Monotone x := fun _ _ hij ↦ add_le_add_right
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (sub_nonneg.mpr hab)) (Nat.cast_nonneg M)) a
  have hy_mono : Monotone y := fun _ _ hij ↦ add_le_add_right
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (sub_nonneg.mpr hcd)) (Nat.cast_nonneg M)) c
  have hxi (i : Fin (M + 1)) : x i ∈ Set.Icc a b :=
    ⟨hx0 ▸ hx_mono (Fin.zero_le _), hxl ▸ hx_mono (Fin.le_last _)⟩
  have hyj (j : Fin (M + 1)) : y j ∈ Set.Icc c d :=
    ⟨hy0 ▸ hy_mono (Fin.zero_le _), hyl ▸ hy_mono (Fin.le_last _)⟩
  have hsum_h (j : Fin (M + 1)) :
      ∑ i : Fin M, φ_h (y j) (x i.castSucc) (x i.succ) = φ_h (y j) a b :=
    sum_grid_add_adjacent (φ_h (y j)) (hadd_h (y j) (hyj j)) (hzero_h (y j) (hyj j))
      le_rfl le_rfl M x hx0 hxl hx_mono
  have hsum_v (i : Fin (M + 1)) :
      ∑ j : Fin M, φ_v (x i) (y j.castSucc) (y j.succ) = φ_v (x i) c d :=
    sum_grid_add_adjacent (φ_v (x i)) (hadd_v (x i) (hxi i)) (hzero_v (x i) (hxi i))
      le_rfl le_rfl M y hy0 hyl hy_mono
  have hsum_all :
      (∑ i : Fin M, ∑ j : Fin M,
        (φ_h (y j.castSucc) (x i.castSucc) (x i.succ) -
          φ_h (y j.succ) (x i.castSucc) (x i.succ))) +
      (∑ i : Fin M, ∑ j : Fin M,
        (φ_v (x i.succ) (y j.castSucc) (y j.succ) -
          φ_v (x i.castSucc) (y j.castSucc) (y j.succ))) = 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hc := hcell (x i.castSucc) (x i.succ) (y j.castSucc) (y j.succ)
      (hxi _).1 (hx_mono (Fin.castSucc_le_succ i)) (hxi _).2
      (hyj _).1 (hy_mono (Fin.castSucc_le_succ j)) (hyj _).2
      (by convert hstep_x using 1; dsimp only [x, Fin.val_castSucc, Fin.val_succ]; push_cast; ring)
      (by convert hstep_y using 1; dsimp only [y, Fin.val_castSucc, Fin.val_succ]; push_cast; ring)
    linarith
  have htel_h :
      (∑ i : Fin M, ∑ j : Fin M,
        (φ_h (y j.castSucc) (x i.castSucc) (x i.succ) -
          φ_h (y j.succ) (x i.castSucc) (x i.succ))) =
      φ_h c a b - φ_h d a b := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_sub_distrib, hsum_h j.castSucc, hsum_h j.succ],
      ContinuousLinearMap.fin_sum_sub M (fun j : Fin (M + 1) ↦ φ_h (y j) a b), hy0, hyl]
  have htel_v :
      (∑ i : Fin M, ∑ j : Fin M,
        (φ_v (x i.succ) (y j.castSucc) (y j.succ) -
          φ_v (x i.castSucc) (y j.castSucc) (y j.succ))) =
      φ_v b c d - φ_v a c d := by
    have hneg :
        ∑ i : Fin M, (φ_v (x i.succ) c d - φ_v (x i.castSucc) c d) =
        -(∑ i : Fin M, (φ_v (x i.castSucc) c d - φ_v (x i.succ) c d)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_sub_distrib, hsum_v i.succ, hsum_v i.castSucc],
      hneg, ContinuousLinearMap.fin_sum_sub M (fun i : Fin (M + 1) ↦ φ_v (x i) c d), hx0, hxl]
    ring
  rwa [htel_h, htel_v] at hsum_all

private lemma negInertia_homotopy_eq_of_comp {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] [FiniteDimensional ℝ K]
    {S S' R : K →L[ℝ] K} (hSA : IsSelfAdjoint S) (hSA' : IsSelfAdjoint S')
    (hSR : S' ∘L R = S) (hnorm : ‖ContinuousLinearMap.id ℝ K - R‖ < 1) :
    S'.negInertia.toNat = S.negInertia.toNat := by
  let H_K : ℝ → K →L[ℝ] K := fun τ ↦ (1 - τ) • S' + τ • S
  have hH_factor (τ : ℝ) : H_K τ =
      S' ∘L (ContinuousLinearMap.id ℝ K - τ • (ContinuousLinearMap.id ℝ K - R)) := by
    refine ContinuousLinearMap.ext fun k ↦ ?_
    have h1 : S' (R k) = S k := DFunLike.congr_fun hSR k
    dsimp only [H_K]
    rw [add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
      sub_apply, ContinuousLinearMap.id_apply, smul_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_sub, map_smul, map_sub, h1, sub_smul, one_smul]
    module
  have hH_cont : ContinuousOn H_K (Set.Icc 0 1) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const) |>.continuousOn
  have hH_sa (τ : ℝ) (_ : τ ∈ Set.Icc 0 1) : IsSelfAdjoint (H_K τ) := by
    dsimp only [H_K]
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_add, map_smul, map_smul,
      hSA'.adjoint_eq, hSA.adjoint_eq]
  have hH_null (τ₁ : ℝ) (hτ₁ : τ₁ ∈ Set.Icc 0 1) (τ₂ : ℝ) (hτ₂ : τ₂ ∈ Set.Icc 0 1) :
      Module.finrank ℝ (H_K τ₁).ker = Module.finrank ℝ (H_K τ₂).ker := by
    have hker_eq (τ : ℝ) (hτ : τ ∈ Set.Icc 0 1) :
        Module.finrank ℝ (H_K τ).ker = Module.finrank ℝ S'.ker := by
      let Tτ : K →L[ℝ] K :=
        ContinuousLinearMap.id ℝ K - τ • (ContinuousLinearMap.id ℝ K - R)
      have hlt : ‖τ • (ContinuousLinearMap.id ℝ K - R)‖ < 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hτ.2) hnorm
      have hT_unit : IsUnit Tτ := by
        change IsUnit (1 - τ • (ContinuousLinearMap.id ℝ K - R))
        exact isUnit_one_sub_of_norm_lt_one hlt
      obtain ⟨eτ, heτ⟩ := (isUnit_clm_iff_isInvertible Tτ).mp hT_unit
      have hcomap : (H_K τ).ker = S'.ker.comap (eτ : K →ₗ[ℝ] K) := by
        ext x
        rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.mem_ker,
          ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, hH_factor τ,
          ContinuousLinearMap.comp_apply]
        change S' (Tτ x) = 0 ↔ S' (eτ x) = 0
        rw [← heτ]; rfl
      rw [hcomap, Submodule.comap_equiv_eq_map_symm eτ.toLinearEquiv S'.ker]
      exact (eτ.symm.toLinearEquiv.submoduleMap S'.ker).finrank_eq.symm
    rw [hker_eq τ₁ hτ₁, hker_eq τ₂ hτ₂]
  have hconst := ContinuousLinearMap.negInertia_toNat_const_of_const_nullity
    isPreconnected_Icc hH_cont hH_sa hH_null
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have h0 : H_K 0 = S' := by simp [H_K]
  have h1 : H_K 1 = S := by simp [H_K]
  rwa [h0, h1] at hconst

end Helpers


/-! ## Section 1: Chart-Change Invariance and Maslov Index Characterization -/

section ChartChange
open scoped InnerProductSpace
open ContinuousLinearMap
open HilbertableLagrangianGrassmannian

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [IsHilbertable ℝ E] {ω : ContinuousSymplecticForm E}

private theorem continuousOn_graphBilinForm_of_mem_chart
    {L₀ L₁ : HilbertableLagrangianGrassmannian ω} (hL₁ : IsCompl L₀.1 L₁.1)
    {ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀} {u v : ℝ}
    (hcont : ContinuousOn ℓ (Set.Icc u v))
    (hmem : ∀ s ∈ Set.Icc u v, IsCompl (ℓ s).1.1 L₁.1) :
    ContinuousOn (fun s ↦ graphBilinForm L₀ L₁ (ℓ s).1) (Set.Icc u v) := by
  let hChart := graphChartHomeomorph L₀ L₁ hL₁
  let domMap : Set.Icc u v → graphChartDomain L₁ := fun s ↦ ⟨(ℓ s.1).1, hmem s.1 s.2⟩
  have hdom_cont : Continuous domMap :=
    (continuous_subtype_val.comp (continuousOn_iff_continuous_domRestrict.mp hcont)).subtype_mk _
  exact continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp (hChart.continuous.comp hdom_cont)).congr fun s ↦
      graphChartHomeomorph_coe L₀ L₁ hL₁ (domMap s))

private theorem isSymm_isFredholm_graphBilinForm
    {L₀ L₁ : HilbertableLagrangianGrassmannian ω} (hL₁ : IsCompl L₀.1 L₁.1)
    (L : FredholmLagrangianGrassmannian ω L₀) (hmem : IsCompl L.1.1 L₁.1) :
    (graphBilinForm L₀ L₁ L.1).toBilinForm.IsSymm ∧ (graphBilinForm L₀ L₁ L.1).IsFredholm :=
  ⟨isSymm_graphBilinForm hL₁ hmem,
   (FredholmLagrangianGrassmannian.isFredholmPair_iff_isFredholm_graphBilinForm hL₁ hmem).mp L.2⟩

/-- **Chart-change invariance of local bilinear spectral flow**: if a continuous path in
`FredholmLagrangianGrassmannian ω L₀` lies in `graphChartDomain L₁ ∩ graphChartDomain L₁'` on
`[u, v]`, then `bilinSpectralFlow` in the two charts coincides. -/
theorem bilinSpectralFlow_graphBilinForm_eq_of_isCompl
    {L₀ L₁ L₁' : HilbertableLagrangianGrassmannian ω}
    (hL₁ : IsCompl L₀.1 L₁.1) (hL₁' : IsCompl L₀.1 L₁'.1)
    {ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀} {u v : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn ℓ (Set.Icc u v))
    (hmem : ∀ s ∈ Set.Icc u v, IsCompl (ℓ s).1.1 L₁.1 ∧ IsCompl (ℓ s).1.1 L₁'.1) :
    bilinSpectralFlow (fun s ↦ graphBilinForm L₀ L₁ (ℓ s).1) u v =
      bilinSpectralFlow (fun s ↦ graphBilinForm L₀ L₁' (ℓ s).1) u v := by
  let _ : CompleteSpace L₀.1 := L₀.instIsClosedVal.completeSpace_coe
  let _ : CompleteSpace L₁.1 := L₁.instIsClosedVal.completeSpace_coe
  let _ : CompleteSpace L₁'.1 := L₁'.instIsClosedVal.completeSpace_coe
  let hTop₀ := hL₁.isTopCompl_of_isClosed L₀.instIsClosedVal L₁.instIsClosedVal
  let π₀ : E →L[ℝ] L₀.1 := L₀.1.projectionOntoL L₁.1 hTop₀
  let π₁ : E →L[ℝ] L₁.1 := L₁.1.projectionOntoL L₀.1 hTop₀.symm
  let φ₁ : L₁'.1 →L[ℝ] L₁.1 := π₁ ∘L L₁'.1.subtypeL
  have hφ₁_inj : Function.Injective φ₁ :=
    (injective_iff_map_eq_zero φ₁).mpr fun w' hw' ↦ Subtype.ext <| by
      have hw'L₀ : (w' : E) ∈ L₀.1 := by
        have hdecomp := Submodule.projectionL_add_projectionL_eq_self hTop₀ (w' : E)
        have h1 : (L₁.1.projectionL L₀.1 hTop₀.symm (w' : E) : E) = 0 := congrArg Subtype.val hw'
        rw [h1, add_zero] at hdecomp; rw [← hdecomp]; exact Submodule.projectionL_apply_mem hTop₀ _
      exact hL₁'.disjoint.le_bot ⟨hw'L₀, w'.2⟩
  have hφ₁_surj : Function.Surjective φ₁ := fun w ↦ by
    have hw_top : (w : E) ∈ L₀.1 ⊔ L₁'.1 := by rw [hL₁'.sup_eq_top]; trivial
    obtain ⟨a, ha, w', hw', hsum⟩ := Submodule.mem_sup.mp hw_top
    refine ⟨⟨w', hw'⟩, ?_⟩
    have hp : π₁ (w : E) = π₁ (a + w') := congrArg π₁ hsum.symm
    rw [Submodule.projectionOntoL_apply_left hTop₀.symm w, map_add,
      Submodule.projectionOntoL_apply_right hTop₀.symm ⟨a, ha⟩, zero_add] at hp
    exact hp.symm
  let e₁ : L₁'.1 ≃L[ℝ] L₁.1 := ContinuousLinearEquiv.ofBijective φ₁
    (LinearMap.ker_eq_bot.mpr hφ₁_inj) (LinearMap.range_eq_top.mpr hφ₁_surj)
  let C : L₁.1 →L[ℝ] L₀.1 := π₀ ∘L L₁'.1.subtypeL ∘L e₁.symm.toContinuousLinearMap
  have hdecomp_L₁' (w' : L₁'.1) : (w' : E) = (C (e₁ w') : E) + (e₁ w' : E) := by
    have hd := Submodule.projectionL_add_projectionL_eq_self hTop₀ (w' : E)
    have hC_eq : (C (e₁ w') : E) = (π₀ (w' : E) : E) := by
      change (π₀ ((e₁.symm (e₁ w') : L₁'.1) : E) : E) = _; rw [e₁.symm_apply_apply]
    have he_eq : (e₁ w' : E) = (π₁ (w' : E) : E) := rfl
    rw [hC_eq, he_eq]; exact hd.symm
  let T : ℝ → L₀.1 →L[ℝ] L₁.1 := fun s ↦ graphOp L₀ L₁ (ℓ s).1
  let T' : ℝ → L₀.1 →L[ℝ] L₁'.1 := fun s ↦ graphOp L₀ L₁' (ℓ s).1
  let A : ℝ → L₀.1 →L[ℝ] L₀.1 :=
    fun s ↦ ContinuousLinearMap.id ℝ L₀.1 + C ∘L (e₁ : L₁'.1 →L[ℝ] L₁.1) ∘L T' s
  have hT_comp_A (s : ℝ) (hs : s ∈ Set.Icc u v) :
      T s ∘L A s = (e₁ : L₁'.1 →L[ℝ] L₁.1) ∘L T' s := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hmem_L : (x : E) + (T' s x : E) ∈ (ℓ s).1.1 := by
      rw [← graphSubmodule_graphOp_eq hL₁' (hmem s hs).2]; exact ⟨x, rfl⟩
    have hmem_G : ((A s x : L₀.1) : E) + ((e₁ (T' s x) : L₁.1) : E) ∈
        CodimGrassmannian.graphSubmodule (T s) := by
      rw [graphSubmodule_graphOp_eq hL₁ (hmem s hs).1]
      have hAx : ((A s x : L₀.1) : E) = (x : E) + (C (e₁ (T' s x)) : E) := by
        dsimp only [A]; simp
      have hL_eq : (x : E) + ((C (e₁ (T' s x)) : E) + (e₁ (T' s x) : E)) ∈ (ℓ s).1.1 := by
        rw [← hdecomp_L₁' (T' s x)]; exact hmem_L
      rw [hAx, add_assoc]; exact hL_eq
    obtain ⟨y, hy⟩ := hmem_G
    have hy' : (y : E) + (T s y : E) = (A s x : E) + (e₁ (T' s x) : E) := hy
    have hy0 : y = A s x := Subtype.ext <| sub_eq_zero.mp <| hL₁.disjoint.le_bot
      ⟨L₀.1.sub_mem y.2 (A s x).2, by
        have hsub : (y : E) - (A s x : E) = (e₁ (T' s x) : E) - (T s y : E) := by
          calc (y : E) - (A s x : E)
              = (y : E) + (T s y : E) - (A s x : E) - (T s y : E) := by abel
            _ = (A s x : E) + (e₁ (T' s x) : E) - (A s x : E) - (T s y : E) := by rw [hy']
            _ = (e₁ (T' s x) : E) - (T s y : E) := by abel
        rw [hsub]; exact L₁.1.sub_mem (e₁ (T' s x)).2 (T s y).2⟩
    subst hy0; exact Subtype.ext (add_left_cancel (a := ((A s x : L₀.1) : E)) hy')
  have hA_inv (s : ℝ) (hs : s ∈ Set.Icc u v) : (A s).IsInvertible := by
    let B : L₀.1 →L[ℝ] L₀.1 := ContinuousLinearMap.id ℝ L₀.1 - C ∘L T s
    have hBA : ∀ x : L₀.1, B (A s x) = x := fun x ↦ by
      have h1 : T s (A s x) = e₁ (T' s x) := DFunLike.congr_fun (hT_comp_A s hs) x
      dsimp only [B, A]; simp only [add_apply, sub_apply, ContinuousLinearMap.id_apply, comp_apply]
      change (x + C (e₁ (T' s x))) - C (T s (A s x)) = x
      rw [h1]; abel
    have hAB : ∀ y : L₀.1, A s (B y) = y := fun y ↦ by
      have hmem_G : (y : E) + (T s y : E) ∈ CodimGrassmannian.graphSubmodule (T' s) := by
        rw [graphSubmodule_graphOp_eq hL₁' (hmem s hs).2,
          ← graphSubmodule_graphOp_eq hL₁ (hmem s hs).1]; exact ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := hmem_G
      have hx' : (x : E) + (C (e₁ (T' s x)) : E) + (e₁ (T' s x) : E) = (y : E) + (T s y : E) := by
        have hx0 : (x : E) + (T' s x : E) = (y : E) + (T s y : E) := hx
        rw [hdecomp_L₁' (T' s x), ← add_assoc] at hx0; exact hx0
      have h2 : (e₁ (T' s x) : E) = (T s y : E) := sub_eq_zero.mp <| hL₁.disjoint.le_bot
        ⟨by
          have hdiff :
              (e₁ (T' s x) : E) - (T s y : E) = (y : E) - (x : E) - (C (e₁ (T' s x)) : E) := by
            calc (e₁ (T' s x) : E) - (T s y : E)
              _ = (((x : E) + (C (e₁ (T' s x)) : E)) + (e₁ (T' s x) : E)) -
                    (T s y : E) - (x : E) - (C (e₁ (T' s x)) : E) := by abel
              _ = ((y : E) + (T s y : E)) - (T s y : E) - (x : E) - (C (e₁ (T' s x)) : E) := by
                    rw [hx']
              _ = (y : E) - (x : E) - (C (e₁ (T' s x)) : E) := by abel
          rw [hdiff]; exact L₀.1.sub_mem (L₀.1.sub_mem y.2 x.2) (C _).2,
         L₁.1.sub_mem (e₁ (T' s x)).2 (T s y).2⟩
      have h4 : (x : E) + (C (e₁ (T' s x)) : E) = (y : E) := by
        have hx'' : (x : E) + (C (e₁ (T' s x)) : E) + (T s y : E) = (y : E) + (T s y : E) := by
          rw [← hx', h2]
        exact add_right_cancel hx''
      have hx_y : x = B y := Subtype.ext <| sub_eq_zero.mp <| hL₁.disjoint.le_bot
        ⟨L₀.1.sub_mem x.2 (B y).2, by
          have h3 : (x : E) - (B y : E) = 0 := by
            dsimp only [B]; simp only [sub_apply, ContinuousLinearMap.id_apply, comp_apply,
              Submodule.coe_sub]
            have h2' : e₁ (T' s x) = T s y := Subtype.ext h2
            rw [← h2', ← h4]; abel
          rw [h3]; exact L₁.1.zero_mem⟩
      rw [← hx_y]; refine Subtype.ext ?_
      change (x : E) + (C (e₁ (T' s x)) : E) = (y : E)
      exact h4
    exact ⟨ContinuousLinearEquiv.equivOfInverse (A s) B hBA hAB, by ext; rfl⟩
  have hQ'_eq (s : ℝ) (hs : s ∈ Set.Icc u v) (x y : L₀.1) :
      graphBilinForm L₀ L₁' (ℓ s).1 x y = graphBilinForm L₀ L₁ (ℓ s).1 (A s x) y := by
    have hL₀_orth : ω.toSymplecticForm.orthogonal L₀.1 = L₀.1 := eq_orthogonal_of_isLagrangian L₀.2
    have hω₀ (a b : L₀.1) : ω.toContinuousBilin (a : E) (b : E) = 0 := by
      have hb : (b : E) ∈ ω.toSymplecticForm.orthogonal L₀.1 := by rw [hL₀_orth]; exact b.2
      exact (TauCeti.SymplecticForm.mem_orthogonal_iff.mp hb) (a : E) a.2
    have h1 : T s (A s x) = e₁ (T' s x) := DFunLike.congr_fun (hT_comp_A s hs) x
    rw [graphBilinForm_apply, graphBilinForm_apply]
    change ω.toContinuousBilin (T' s x : E) (y : E) = ω.toContinuousBilin (T s (A s x) : E) (y : E)
    rw [hdecomp_L₁' (T' s x), map_add, add_apply, hω₀ (C (e₁ (T' s x))) y, zero_add, h1]
  let H₀ := HilbertableModel ℝ L₀.1
  let e₀ : H₀ ≃L[ℝ] L₀.1 := (IsHilbertable.modelEquiv ℝ L₀.1).symm
  let L_op : ℝ → H₀ →L[ℝ] H₀ := fun s ↦ ((graphBilinForm L₀ L₁ (ℓ s).1).congrBilin e₀).rieszOp
  let L'_op : ℝ → H₀ →L[ℝ] H₀ := fun s ↦ ((graphBilinForm L₀ L₁' (ℓ s).1).congrBilin e₀).rieszOp
  let M_op : ℝ → H₀ →L[ℝ] H₀ := fun s ↦
    (e₀.symm : L₀.1 →L[ℝ] H₀) ∘L A s ∘L (e₀ : H₀ →L[ℝ] L₀.1)
  have hL'_factor (s : ℝ) (hs : s ∈ Set.Icc u v) : L'_op s = L_op s ∘L M_op s := by
    refine ContinuousLinearMap.ext fun a ↦ ext_inner_right ℝ fun b ↦ ?_
    rw [inner_rieszOp_left, comp_apply, inner_rieszOp_left]
    change graphBilinForm L₀ L₁' (ℓ s).1 (e₀ a) (e₀ b) =
      graphBilinForm L₀ L₁ (ℓ s).1 (e₀ (M_op s a)) (e₀ b)
    have hM : e₀ (M_op s a) = A s (e₀ a) := e₀.apply_symm_apply _
    rw [hM]; exact hQ'_eq s hs (e₀ a) (e₀ b)
  have hcont_Q := continuousOn_graphBilinForm_of_mem_chart hL₁ hcont fun s hs ↦ (hmem s hs).1
  have hcont_Q' := continuousOn_graphBilinForm_of_mem_chart hL₁' hcont fun s hs ↦ (hmem s hs).2
  have hFred_Q (s : ℝ) (hs : s ∈ Set.Icc u v) :=
    isSymm_isFredholm_graphBilinForm hL₁ (ℓ s) (hmem s hs).1
  have hFred_Q' (s : ℝ) (hs : s ∈ Set.Icc u v) :=
    isSymm_isFredholm_graphBilinForm hL₁' (ℓ s) (hmem s hs).2
  rw [bilinSpectralFlow_def, bilinSpectralFlow_def]
  have hcont_L : ContinuousOn L_op (Set.Icc u v) :=
    (rieszCongrBilinCLM e₀).continuous.comp_continuousOn hcont_Q
  have hcont_L' : ContinuousOn L'_op (Set.Icc u v) :=
    (rieszCongrBilinCLM e₀).continuous.comp_continuousOn hcont_Q'
  have hFred_L (s : ℝ) (hs : s ∈ Set.Icc u v) : IsSelfAdjoint (L_op s) ∧ (L_op s).IsFredholm :=
    ⟨(isSelfAdjoint_rieszOp_iff _).mpr
      ((isSymm_toBilinForm_congrBilin_iff e₀ _).mpr (hFred_Q s hs).1),
     (isFredholm_rieszOp_iff _).mpr ((isFredholm_congrBilin_iff e₀ _).mpr (hFred_Q s hs).2)⟩
  have hFred_L' (s : ℝ) (hs : s ∈ Set.Icc u v) : IsSelfAdjoint (L'_op s) ∧ (L'_op s).IsFredholm :=
    ⟨(isSelfAdjoint_rieszOp_iff _).mpr
      ((isSymm_toBilinForm_congrBilin_iff e₀ _).mpr (hFred_Q' s hs).1),
     (isFredholm_rieszOp_iff _).mpr ((isFredholm_congrBilin_iff e₀ _).mpr (hFred_Q' s hs).2)⟩
  have hcont_T' : ContinuousOn T' (Set.Icc u v) := by
    obtain ⟨ePair', hePair'⟩ := isInvertible_pairingCLM hL₁'
    have hT'_eq : T' = fun s ↦ (ePair'.symm : StrongDual ℝ L₀.1 →L[ℝ] L₁'.1) ∘L
        graphBilinForm L₀ L₁' (ℓ s).1 := by
      funext s
      have hform : graphBilinForm L₀ L₁' (ℓ s).1 =
          (ePair' : L₁'.1 →L[ℝ] StrongDual ℝ L₀.1) ∘L T' s := by
        ext x y; rw [comp_apply, graphBilinForm_apply]
        exact (DFunLike.congr_fun (DFunLike.congr_fun hePair' (T' s x)) y).symm
      ext x; rw [comp_apply, hform, comp_apply]
      exact congrArg Subtype.val (ePair'.symm_apply_apply (T' s x)).symm
    rw [hT'_eq]; exact (continuous_const.clm_comp continuous_id).comp_continuousOn hcont_Q'
  have hcont_M : ContinuousOn M_op (Set.Icc u v) :=
    continuous_const.continuousOn.clm_comp ((continuous_const.continuousOn.add
      ((continuous_const.clm_comp (continuous_const.clm_comp continuous_id)).comp_continuousOn
        hcont_T')).clm_comp continuous_const.continuousOn)
  have hInv_M (s : ℝ) (hs : s ∈ Set.Icc u v) : (M_op s).IsInvertible := by
    obtain ⟨eA, heA⟩ := hA_inv s hs
    refine ⟨(e₀.trans (eA : L₀.1 ≃L[ℝ] L₀.1)).trans e₀.symm, ContinuousLinearMap.ext fun a ↦ ?_⟩
    change e₀.symm (eA (e₀ a)) = e₀.symm (A s (e₀ a)); rw [← heA]; rfl
  have hM_ker (s₀ : ℝ) (hs₀ : s₀ ∈ Set.Icc u v) {a : H₀} (ha : a ∈ (L_op s₀).ker) :
      M_op s₀ a = a := by
    have hQa : ∀ b : H₀, graphBilinForm L₀ L₁ (ℓ s₀).1 (e₀ a) (e₀ b) = 0 := fun b ↦ by
      have h1 : ⟪L_op s₀ a, b⟫_ℝ = graphBilinForm L₀ L₁ (ℓ s₀).1 (e₀ a) (e₀ b) :=
        inner_rieszOp_left _ a b
      rw [show L_op s₀ a = 0 from ha, inner_zero_left] at h1; exact h1.symm
    obtain ⟨ePair, hePair⟩ := isInvertible_pairingCLM hL₁
    have hTa : T s₀ (e₀ a) = 0 := ePair.injective <| by
      rw [map_zero]; apply ContinuousLinearMap.ext; intro y
      have h1 : ePair (T s₀ (e₀ a)) y = pairingCLM L₀ L₁ (T s₀ (e₀ a)) y :=
        DFunLike.congr_fun (DFunLike.congr_fun hePair (T s₀ (e₀ a))) y
      rw [h1, pairingCLM_apply, ← graphBilinForm_apply, ← e₀.apply_symm_apply y, hQa (e₀.symm y)]
      rfl
    have hmem_ea : ((e₀ a : L₀.1) : E) ∈ (ℓ s₀).1.1 := by
      have h0 : ((e₀ a : L₀.1) : E) + (T s₀ (e₀ a) : E) ∈ (ℓ s₀).1.1 := by
        rw [← graphSubmodule_graphOp_eq hL₁ (hmem s₀ hs₀).1]; exact ⟨e₀ a, rfl⟩
      rwa [hTa, Submodule.coe_zero, add_zero] at h0
    rw [← graphSubmodule_graphOp_eq hL₁' (hmem s₀ hs₀).2] at hmem_ea
    obtain ⟨z, hz⟩ := hmem_ea
    have hz' : (z : E) + (T' s₀ z : E) = (e₀ a : E) := hz
    have hT'z0 : (T' s₀ z : E) = 0 := hL₁'.disjoint.le_bot
      ⟨by
        have hsub : (T' s₀ z : E) = (e₀ a : E) - (z : E) := eq_sub_of_add_eq' hz'
        rw [hsub]; exact L₀.1.sub_mem (e₀ a).2 z.2, (T' s₀ z).2⟩
    have hz_eq : z = e₀ a := Subtype.ext (by rw [← hz', hT'z0, add_zero])
    have hT'a : T' s₀ (e₀ a) = 0 := Subtype.ext (hz_eq ▸ hT'z0)
    have hAa : A s₀ (e₀ a) = e₀ a := by
      change e₀ a + C (e₁ (T' s₀ (e₀ a))) = e₀ a
      rw [hT'a, map_zero, map_zero, add_zero]
    change e₀.symm (A s₀ (e₀ a)) = a; rw [hAa, e₀.symm_apply_apply]
  have hlocal_eq (p : Set.Icc u v) : ∃ U ∈ 𝓝[Set.Icc u v] p.1,
      let K := (L_op p.1).ker
      ∀ s ∈ U, IsAdmissibleSchurSubspace (L_op s) K ∧ IsAdmissibleSchurSubspace (L'_op s) K ∧
        (schurComplementOp (L'_op s) K).negInertia.toNat =
          (schurComplementOp (L_op s) K).negInertia.toNat := by
    let K := (L_op p.1).ker
    have hAdm_p := isAdmissibleSchurSubspace_ker (hFred_L p.1 p.2).1 (hFred_L p.1 p.2).2
    have hker_eq : (L'_op p.1).ker = K := by
      ext a; simp only [LinearMap.mem_ker, coe_coe, K, hL'_factor p.1 p.2, comp_apply]
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [hM_ker p.1 p.2 (LinearMap.mem_ker.mpr h), h]⟩
      have hMa : M_op p.1 a ∈ K := LinearMap.mem_ker.mpr h
      have hMeq := hM_ker p.1 p.2 hMa
      rwa [(hInv_M p.1 p.2).injective hMeq] at hMa
    have hAdm'_p : IsAdmissibleSchurSubspace (L'_op p.1) K :=
      hker_eq ▸ isAdmissibleSchurSubspace_ker (hFred_L' p.1 p.2).1 (hFred_L' p.1 p.2).2
    let _ : FiniteDimensional ℝ K := hAdm_p.1
    let _ : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
    let D_op : ℝ → Kᗮ →L[ℝ] Kᗮ := fun s ↦ Kᗮ.orthogonalProjectionOnto ∘L L_op s ∘L Kᗮ.subtypeL
    let R_op : ℝ → K →L[ℝ] K := fun s ↦
      K.orthogonalProjectionOnto ∘L (M_op s).inverse ∘L
        (K.subtypeL - Kᗮ.subtypeL ∘L (D_op s).inverse ∘L Kᗮ.orthogonalProjectionOnto ∘L
          L_op s ∘L K.subtypeL)
    have hRp : R_op p.1 = ContinuousLinearMap.id ℝ K := by
      refine ContinuousLinearMap.ext fun k ↦ Subtype.ext ?_
      have hLk : L_op p.1 (k : H₀) = 0 := LinearMap.mem_ker.mp k.2
      have hMk : (M_op p.1).inverse (k : H₀) = (k : H₀) := by
        have h1 : M_op p.1 (k : H₀) = (k : H₀) := hM_ker p.1 p.2 k.2
        conv_lhs => rw [← h1]
        exact (hInv_M p.1 p.2).inverse_apply_self _
      change K.starProjection ((M_op p.1).inverse ((k : H₀) -
        ((D_op p.1).inverse (Kᗮ.orthogonalProjectionOnto (L_op p.1 (k : H₀))) : H₀))) = (k : H₀)
      rw [hLk, map_zero, map_zero, Submodule.coe_zero, sub_zero, hMk,
        Submodule.starProjection_eq_self_iff.mpr k.2]
    have hR_cont : ContinuousWithinAt R_op (Set.Icc u v) p.1 := by
      have hD_cont : ContinuousWithinAt D_op (Set.Icc u v) p.1 :=
        (continuous_const.continuousOn.clm_comp
          (hcont_L.clm_comp continuous_const.continuousOn)) p.1 p.2
      have hDinv_cont :=
        (continuousAt_inv_clm (show (D_op p.1).IsInvertible from hAdm_p.2)).comp_continuousWithinAt
          hD_cont
      have hMinv_cont := (continuousAt_inv_clm (hInv_M p.1 p.2)).comp_continuousWithinAt
        (hcont_M p.1 p.2)
      exact (continuous_const.continuousWithinAt.clm_comp (hMinv_cont.clm_comp
        (continuous_const.continuousWithinAt.sub
          (continuous_const.continuousWithinAt.clm_comp (hDinv_cont.clm_comp
            (continuous_const.continuousWithinAt.clm_comp
              ((hcont_L p.1 p.2).clm_comp continuous_const.continuousWithinAt)))))))
    have hnorm_nhds : {s : ℝ | ‖ContinuousLinearMap.id ℝ K - R_op s‖ < 1} ∈ 𝓝[Set.Icc u v] p.1 := by
      have h0 : ‖ContinuousLinearMap.id ℝ K - R_op p.1‖ < 1 := by
        rw [hRp, sub_self, norm_zero]; norm_num
      exact ((continuous_const.sub continuous_id).norm.continuousAt.comp_continuousWithinAt
        hR_cont) (Iio_mem_nhds h0)
    have hadm1_nhds : {s : ℝ | IsAdmissibleSchurSubspace (L_op s) K} ∈ 𝓝[Set.Icc u v] p.1 :=
      (hcont_L p.1 p.2) ((isOpen_setOf_isAdmissibleSchurSubspace hAdm_p.1).mem_nhds hAdm_p)
    have hadm2_nhds : {s : ℝ | IsAdmissibleSchurSubspace (L'_op s) K} ∈ 𝓝[Set.Icc u v] p.1 :=
      (hcont_L' p.1 p.2) ((isOpen_setOf_isAdmissibleSchurSubspace hAdm'_p.1).mem_nhds hAdm'_p)
    refine ⟨({s | IsAdmissibleSchurSubspace (L_op s) K} ∩
      ({s | IsAdmissibleSchurSubspace (L'_op s) K} ∩
        {s | ‖ContinuousLinearMap.id ℝ K - R_op s‖ < 1})) ∩ Set.Icc u v,
      Filter.inter_mem (Filter.inter_mem hadm1_nhds (Filter.inter_mem hadm2_nhds hnorm_nhds))
        self_mem_nhdsWithin, fun s ⟨⟨hAdm1, hAdm2, hnorm⟩, hsIcc⟩ ↦ ?_⟩
    refine ⟨hAdm1, hAdm2, ?_⟩
    have hSR : schurComplementOp (L'_op s) K ∘L R_op s = schurComplementOp (L_op s) K := by
      refine ContinuousLinearMap.ext fun k ↦ ext_inner_right ℝ fun y ↦ ?_
      let w : Kᗮ := -((D_op s).inverse (Kᗮ.orthogonalProjectionOnto (L_op s (k : H₀))))
      have hw : Kᗮ.orthogonalProjectionOnto (L_op s ((k : H₀) + (w : H₀))) = 0 := by
        rw [map_add, map_add]; change Kᗮ.orthogonalProjectionOnto (L_op s (k : H₀)) + D_op s w = 0
        dsimp only [w]; rw [map_neg, hAdm1.2.self_apply_inverse, add_neg_cancel]
      let z : H₀ := (M_op s).inverse ((k : H₀) + (w : H₀))
      have hRz : (R_op s k : H₀) = K.starProjection z := by
        change K.starProjection ((M_op s).inverse ((k : H₀) -
          ((D_op s).inverse (Kᗮ.orthogonalProjectionOnto (L_op s (k : H₀))) : H₀))) = _
        rw [sub_eq_add_neg]; rfl
      have hz_split : (R_op s k : H₀) + (Kᗮ.starProjection z) = z := by
        rw [hRz]
        exact Submodule.starProjection_add_starProjection_orthogonal (K := K) z
      have hL'z : L'_op s ((R_op s k : H₀) + (Kᗮ.starProjection z)) =
          L_op s ((k : H₀) + (w : H₀)) := by
        rw [hz_split, hL'_factor s hsIcc, comp_apply, (hInv_M s hsIcc).self_apply_inverse]
      have hw' : Kᗮ.orthogonalProjectionOnto (L'_op s ((R_op s k : H₀) + (Kᗮ.starProjection z))) =
          0 := by
        rw [hL'z]; exact hw
      let w_orth : Kᗮ := ⟨Kᗮ.starProjection z, Submodule.starProjection_apply_mem Kᗮ z⟩
      rw [comp_apply,
        schurComplementOp_inner_of_orth_eq_zero hAdm2 (R_op s k) y (w := w_orth) hw',
        schurComplementOp_inner_of_orth_eq_zero hAdm1 k y (w := w) hw, hL'z]
    exact negInertia_homotopy_eq_of_comp
      (isSelfAdjoint_schurComplementOp (hFred_L s hsIcc).1 hAdm1)
      (isSelfAdjoint_schurComplementOp (hFred_L' s hsIcc).1 hAdm2) hSR hnorm
  choose U hU_nhds hU_prop using hlocal_eq
  choose r hr using fun p : Set.Icc u v ↦ Metric.mem_nhdsWithin_iff.mp (hU_nhds p)
  obtain ⟨δ, hδpos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (c := fun p : Set.Icc u v ↦ Metric.ball p.1 (r p)) (fun _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr ⟨y, hy⟩).1⟩)
  obtain ⟨M, hM⟩ := exists_nat_gt ((v - u) / δ)
  let N : ℕ := M + 1; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos M)
  let t : Fin (N + 1) → ℝ := fun j ↦ u + (j.1 : ℝ) / (N : ℝ) * (v - u)
  have htl : t (Fin.last N) = v := by simp only [t, Fin.val_last]; field_simp [hN_pos.ne']; ring
  have ht_mono : ∀ j : Fin N, t j.castSucc ≤ t j.succ := fun j ↦ by
    dsimp only [t]; gcongr; exact Nat.le_succ j.1
  have ht_mem (j : Fin (N + 1)) : t j ∈ Set.Icc u v :=
    ⟨by dsimp only [t]; linarith [mul_nonneg (div_nonneg (Nat.cast_nonneg j.1) hN_pos.le)
          (sub_nonneg.mpr huv)],
     by rw [← htl]; dsimp only [t, Fin.val_last]; gcongr; exact Nat.le_of_lt_succ j.2⟩
  have hstep : (v - u) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]; rw [div_lt_iff₀ hδpos] at hM
    have : (M : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_self M)
    have : 0 ≤ v - u := sub_nonneg.mpr huv; nlinarith
  have hex (j : Fin N) := hδ (t j.castSucc) (ht_mem j.castSucc)
  let idx (j : Fin N) : Set.Icc u v := (hex j).choose
  have hsub_U (j : Fin N) : Set.Icc (t j.castSucc) (t j.succ) ⊆ U (idx j) := fun s hs ↦
    (hr (idx j)).2 ⟨(hex j).choose_spec (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have : t j.succ - t j.castSucc = (v - u) / (N : ℝ) := by
        dsimp only [t, Fin.val_castSucc, Fin.val_succ]; push_cast; ring
      linarith [hs.2]),
      ⟨le_trans (ht_mem j.castSucc).1 hs.1, le_trans hs.2 (ht_mem j.succ).2⟩⟩
  let K_fam : Fin N → Submodule ℝ H₀ := fun j ↦ (L_op (idx j).1).ker
  have hPart1 : IsAdmissibleSchurPartition L_op u v N t K_fam :=
    ⟨by simp [t], htl, ht_mono, fun j s hs ↦ (hU_prop (idx j) s (hsub_U j hs)).1⟩
  have hPart2 : IsAdmissibleSchurPartition L'_op u v N t K_fam :=
    ⟨by simp [t], htl, ht_mono, fun j s hs ↦ (hU_prop (idx j) s (hsub_U j hs)).2.1⟩
  change spectralFlow L_op u v = spectralFlow L'_op u v
  rw [spectralFlow_eq_sum_schur huv hcont_L hFred_L hPart1,
    spectralFlow_eq_sum_schur huv hcont_L' hFred_L' hPart2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h0 := (hU_prop (idx j) (t j.castSucc) (hsub_U j (Set.left_mem_Icc.mpr (ht_mono j)))).2.2
  have h1 := (hU_prop (idx j) (t j.succ) (hsub_U j (Set.right_mem_Icc.mpr (ht_mono j)))).2.2
  dsimp only [K_fam] at h0 h1 ⊢
  rw [h0, h1]

end ChartChange

section MaslovDef
open scoped InnerProductSpace
open ContinuousLinearMap
open HilbertableLagrangianGrassmannian

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [IsHilbertable ℝ E] {ω : ContinuousSymplecticForm E}

/-- A chart-covered partition `(N, t, L₁)` of `[a, b]` for a path `ℓ` in
`FredholmLagrangianGrassmannian ω L₀` subdivides `[a, b]` as `a = t₀ ≤ t₁ ≤ ⋯ ≤ tₙ = b` such that
each `L₁ i` is a Lagrangian complement of `L₀` and `ℓ([tᵢ, tᵢ₊₁]) ⊆ graphChartDomain (L₁ i)`. -/
@[expose] def IsChartCoveredPartition (L₀ : HilbertableLagrangianGrassmannian ω)
    (ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀) (a b : ℝ)
    (N : ℕ) (t : Fin (N + 1) → ℝ) (L₁ : Fin N → HilbertableLagrangianGrassmannian ω) : Prop :=
  t 0 = a ∧ t (Fin.last N) = b ∧ (∀ i : Fin N, t i.castSucc ≤ t i.succ) ∧
    (∀ i : Fin N, IsCompl L₀.1 (L₁ i).1) ∧
    ∀ i : Fin N, ∀ s ∈ Set.Icc (t i.castSucc) (t i.succ), IsCompl (ℓ s).1.1 (L₁ i).1

omit [CompleteSpace E] [IsHilbertable ℝ E] in
/-- Definitional unfolding of `SpectralFlow.IsChartCoveredPartition`. -/
theorem isChartCoveredPartition_def {L₀ : HilbertableLagrangianGrassmannian ω}
    {ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀} {a b : ℝ}
    {N : ℕ} {t : Fin (N + 1) → ℝ} {L₁ : Fin N → HilbertableLagrangianGrassmannian ω} :
    IsChartCoveredPartition L₀ ℓ a b N t L₁ ↔
      t 0 = a ∧ t (Fin.last N) = b ∧ (∀ i : Fin N, t i.castSucc ≤ t i.succ) ∧
        (∀ i : Fin N, IsCompl L₀.1 (L₁ i).1) ∧
        ∀ i : Fin N, ∀ s ∈ Set.Icc (t i.castSucc) (t i.succ), IsCompl (ℓ s).1.1 (L₁ i).1 :=
  Iff.rfl

omit [CompleteSpace E] in
private theorem exists_isChartCoveredPartition
    {L₀ : HilbertableLagrangianGrassmannian ω}
    {ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn ℓ (Set.Icc a b)) :
    ∃ (N : ℕ) (t : Fin (N + 1) → ℝ) (L₁ : Fin N → HilbertableLagrangianGrassmannian ω),
      IsChartCoveredPartition L₀ ℓ a b N t L₁ := by
  let L₁_pt (p : Set.Icc a b) : HilbertableLagrangianGrassmannian ω :=
    Classical.choose (FredholmLagrangianGrassmannian.exists_common_isCompl_lagrangian
      (ℓ p.1).2.1 (ℓ p.1).2.2.1)
  have hL₁_pt (p : Set.Icc a b) :
      IsCompl L₀.1 (L₁_pt p).1 ∧ IsCompl (ℓ p.1).1.1 (L₁_pt p).1 :=
    Classical.choose_spec
      (FredholmLagrangianGrassmannian.exists_common_isCompl_lagrangian
        (ℓ p.1).2.1 (ℓ p.1).2.2.1)
  have hcont_val : ContinuousOn (fun s ↦ (ℓ s).1) (Set.Icc a b) :=
    continuous_subtype_val.comp_continuousOn hcont
  have hnhds (p : Set.Icc a b) :
      (fun s ↦ (ℓ s).1) ⁻¹' {L : HilbertableLagrangianGrassmannian ω | IsCompl L.1 (L₁_pt p).1} ∈
        𝓝[Set.Icc a b] p.1 :=
    (hcont_val p.1 p.2) ((isOpen_graphChartDomain (L₁_pt p)).mem_nhds (hL₁_pt p).2)
  choose r hr using fun p : Set.Icc a b ↦ Metric.mem_nhdsWithin_iff.mp (hnhds p)
  obtain ⟨δ, hδpos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (c := fun p : Set.Icc a b ↦ Metric.ball p.1 (r p)) (fun _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr ⟨y, hy⟩).1⟩)
  obtain ⟨M, hM⟩ := exists_nat_gt ((b - a) / δ)
  let N : ℕ := M + 1; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos M)
  let t : Fin (N + 1) → ℝ := fun j ↦ a + (j.1 : ℝ) / (N : ℝ) * (b - a)
  have htl : t (Fin.last N) = b := by simp only [t, Fin.val_last]; field_simp [hN_pos.ne']; ring
  have ht_mono : ∀ j : Fin N, t j.castSucc ≤ t j.succ := fun j ↦ by
    dsimp only [t]; gcongr; exact Nat.le_succ j.1
  have ht_mem (j : Fin (N + 1)) : t j ∈ Set.Icc a b :=
    ⟨by dsimp only [t]; linarith [mul_nonneg (div_nonneg (Nat.cast_nonneg j.1) hN_pos.le)
          (sub_nonneg.mpr hab)],
     by rw [← htl]; dsimp only [t, Fin.val_last]; gcongr; exact Nat.le_of_lt_succ j.2⟩
  have hstep : (b - a) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]; rw [div_lt_iff₀ hδpos] at hM
    have : (M : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_self M)
    have : 0 ≤ b - a := sub_nonneg.mpr hab; nlinarith
  have hex (j : Fin N) := hleb (t j.castSucc) (ht_mem j.castSucc)
  let idx (j : Fin N) : Set.Icc a b := (hex j).choose
  refine ⟨N, t, fun j ↦ L₁_pt (idx j), by simp [t], htl, ht_mono,
    fun j ↦ (hL₁_pt (idx j)).1, fun j s hs ↦ ?_⟩
  exact ((hr (idx j)).2 ⟨(hex j).choose_spec (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    have : t j.succ - t j.castSucc = (b - a) / (N : ℝ) := by
      dsimp only [t, Fin.val_castSucc, Fin.val_succ]; push_cast; ring
    linarith [hs.2]),
    ⟨le_trans (ht_mem j.castSucc).1 hs.1, le_trans hs.2 (ht_mem j.succ).2⟩⟩ :
    IsCompl (ℓ s).1.1 (L₁_pt (idx j)).1)

/-- The **Maslov index** of a continuous path `ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀` on
`[a, b]` (`a ≤ b`), computed by covering `[a, b]` with graph charts `graphChartDomain (L₁ i)` and
summing `ContinuousLinearMap.bilinSpectralFlow` of the local symmetric graph bilinear forms (and
defined as `0` outside the domain `a ≤ b ∧ ContinuousOn ℓ (Set.Icc a b)`). -/
def maslovIndex (ω : ContinuousSymplecticForm E)
    (L₀ : HilbertableLagrangianGrassmannian ω)
    (ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀) (a b : ℝ) : ℤ := by
  classical
  exact if h : a ≤ b ∧ ContinuousOn ℓ (Set.Icc a b) then
    let hex := exists_isChartCoveredPartition h.1 h.2
    let N := Classical.choose hex
    let t := Classical.choose (Classical.choose_spec hex)
    let L₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    ∑ i : Fin N,
      bilinSpectralFlow (fun s ↦ graphBilinForm L₀ (L₁ i) (ℓ s).1) (t i.castSucc) (t i.succ)
  else 0

/-- Outside the domain `a ≤ b ∧ ContinuousOn ℓ (Set.Icc a b)`, `SpectralFlow.maslovIndex`
evaluates to `0`. -/
theorem maslovIndex_eq_zero_of_not {L₀ : HilbertableLagrangianGrassmannian ω}
    {ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀} {a b : ℝ}
    (h : ¬ (a ≤ b ∧ ContinuousOn ℓ (Set.Icc a b))) :
    maslovIndex ω L₀ ℓ a b = 0 := by
  classical
  rw [maslovIndex, dite_eq_right]
  exact fun h' ↦ False.elim (h h')

private lemma fin_sum_bilin_ico {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [IsHilbertable ℝ F] (Q : ℝ → F →L[ℝ] F →L[ℝ] ℝ)
    {R : ℕ} (v : Fin (R + 1) → ℝ) (hv : Monotone v) (p q : Fin (R + 1)) (hpq : p ≤ q)
    (hcont : ContinuousOn Q (Set.Icc (v p) (v q)))
    (hFred : ∀ s ∈ Set.Icc (v p) (v q), (Q s).toBilinForm.IsSymm ∧ (Q s).IsFredholm) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ p.1 ≤ j.1 ∧ j.1 < q.1),
      bilinSpectralFlow Q (v j.castSucc) (v j.succ) = bilinSpectralFlow Q (v p) (v q) := by
  let m := q.1 - p.1
  let z : Fin (m + 1) → ℝ := fun k ↦ v ⟨p.1 + k.1, by omega⟩
  have hz_mono : Monotone z := fun _ _ h ↦ hv (Fin.mk_le_mk.mpr (by omega))
  have hz0 : z 0 = v p := congrArg v (Fin.ext (by simp))
  have hzl : z (Fin.last m) = v q := congrArg v (Fin.ext (by simp [m]; omega))
  have hsum_z :
      ∑ k : Fin m, bilinSpectralFlow Q (z k.castSucc) (z k.succ) =
        bilinSpectralFlow Q (v p) (v q) :=
    sum_grid_add_adjacent (bilinSpectralFlow Q)
      (fun x c y hpx hxc hcy hyq ↦ by
        have hsub := Set.Icc_subset_Icc hpx hyq
        exact bilinSpectralFlow_add_adjacent hxc hcy (hcont.mono hsub) fun s hs ↦ hFred s (hsub hs))
      (fun x _ ↦ bilinSpectralFlow_const_zero Q x) le_rfl le_rfl m z hz0 hzl hz_mono
  rw [← hsum_z]
  refine (Finset.sum_nbij (fun k : Fin m ↦ (⟨p.1 + k.1, by omega⟩ : Fin R))
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, by
      change p.1 + k.1 < q.1; omega⟩)
    (fun k₁ _ k₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.1 - p.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun k _ ↦ by
      have hcs : z k.castSucc = v (⟨p.1 + k.1, by omega⟩ : Fin R).castSucc :=
        congrArg v (Fin.ext rfl)
      have hsc : z k.succ = v (⟨p.1 + k.1, by omega⟩ : Fin R).succ :=
        congrArg v (Fin.ext (by simp; omega))
      rw [hcs, hsc])).symm

private lemma exists_chart_refine_to_finset
    {L₀ : HilbertableLagrangianGrassmannian ω}
    {ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn ℓ (Set.Icc a b))
    {N : ℕ} {t : Fin (N + 1) → ℝ} {L₁ : Fin N → HilbertableLagrangianGrassmannian ω}
    (hP : IsChartCoveredPartition L₀ ℓ a b N t L₁)
    {S : Finset ℝ} (hsubS : Finset.univ.image t ⊆ S) (hS_Icc : ∀ x ∈ S, x ∈ Set.Icc a b)
    {R : ℕ} (hR : S.card = R + 1) :
    let v : Fin (R + 1) → ℝ := fun j ↦ ((S.orderIsoOfFin hR) j).1
    ∃ L₁' : Fin R → HilbertableLagrangianGrassmannian ω,
      IsChartCoveredPartition L₀ ℓ a b R v L₁' ∧
      ∑ j : Fin R,
        bilinSpectralFlow (fun s ↦ graphBilinForm L₀ (L₁' j) (ℓ s).1) (v j.castSucc) (v j.succ) =
      ∑ i : Fin N,
        bilinSpectralFlow (fun s ↦ graphBilinForm L₀ (L₁ i) (ℓ s).1) (t i.castSucc) (t i.succ) := by
  intro v; let eS := S.orderIsoOfFin hR
  have hv_strict : StrictMono v := fun _ _ h ↦ eS.strictMono h
  let idx (k : Fin (N + 1)) : Fin (R + 1) :=
    eS.symm ⟨t k, hsubS (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩
  have hv_idx (k : Fin (N + 1)) : v (idx k) = t k := congrArg Subtype.val (eS.apply_symm_apply _)
  have hv0 : v 0 = a := le_antisymm
    (by have := hv_strict.monotone (Fin.zero_le (idx 0)); rwa [hv_idx 0, hP.1] at this)
    (hS_Icc (v 0) (eS 0).2).1
  have hvl : v (Fin.last R) = b := le_antisymm (hS_Icc (v (Fin.last R)) (eS (Fin.last R)).2).2
    (by have := hv_strict.monotone (Fin.le_last (idx (Fin.last N))); rwa [hv_idx _, hP.2.1] at this)
  have hidx0 : idx 0 = 0 := hv_strict.injective ((hv_idx 0).trans (hP.1.trans hv0.symm))
  have hidxl : idx (Fin.last N) = Fin.last R :=
    hv_strict.injective ((hv_idx (Fin.last N)).trans (hP.2.1.trans hvl.symm))
  have hN0 : 0 < N :=
    Nat.pos_of_ne_zero fun hN ↦ by subst hN; have := hP.1.symm.trans hP.2.1; linarith
  have hidx_mono : Monotone idx := fun _ _ h ↦
    eS.symm.monotone (Subtype.mk_le_mk.mpr (Fin.monotone_iff_le_succ.mpr hP.2.2.1 h))
  choose pick hpick using fun j : Fin R ↦
    show ∃ i : Fin N, idx i.castSucc ≤ j.castSucc ∧ j.succ ≤ idx i.succ by
      let Aj := Finset.univ.filter (fun i : Fin N ↦ idx i.castSucc ≤ j.castSucc)
      have hAj : Aj.Nonempty := ⟨⟨0, hN0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [show (⟨0, hN0⟩ : Fin N).castSucc = 0 from Fin.ext rfl, hidx0]; exact Fin.zero_le _⟩⟩
      let i := Aj.max' hAj; refine ⟨i, (Finset.mem_filter.mp (Finset.max'_mem Aj hAj)).2, ?_⟩
      by_cases hi1 : i.1 + 1 = N
      · rw [show i.succ = Fin.last N from Fin.ext hi1, hidxl]; exact Fin.le_last _
      · have hnot : ¬(idx (⟨i.1 + 1, by omega⟩ : Fin N).castSucc ≤ j.castSucc) := fun hle ↦
          not_lt_of_ge (Finset.le_max' Aj _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
            (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
        exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (not_le.mp hnot))
  let I (i : Fin N) : Finset (Fin R) :=
    Finset.univ.filter (fun j : Fin R ↦ (idx i.castSucc).1 ≤ j.1 ∧ j.1 < (idx i.succ).1)
  have hpick_eq {i : Fin N} {j : Fin R} (hj : j ∈ I i) : pick j = i := by
    obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2; refine Fin.ext (by_contra fun hne ↦ ?_)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := Fin.le_iff_val_le_val.mp ((hpick j).2.trans
        (hidx_mono (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt) :
          (pick j).succ ≤ i.castSucc)))
      simp only [Fin.val_succ] at h1; omega
    · have h1 := Fin.le_iff_val_le_val.mp ((hidx_mono
        (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hgt) :
          i.succ ≤ (pick j).castSucc)).trans (hpick j).1)
      change (idx i.succ).1 ≤ j.1 at h1; omega
  have hcov : Finset.univ.biUnion I = (Finset.univ : Finset (Fin R)) := by
    ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, I, Finset.mem_filter]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨pick j, (hpick j).1, ?_⟩⟩
    have h1 := (hpick j).2; simp [Fin.le_iff_val_le_val] at h1; omega
  have hsub_i (i : Fin N) : Set.Icc (t i.castSucc) (t i.succ) ⊆ Set.Icc a b :=
    subinterval_subset_Icc hP.1 hP.2.1 hP.2.2.1 i
  refine ⟨fun j ↦ L₁ (pick j), ⟨hv0, hvl, fun j ↦ (hv_strict (Fin.castSucc_lt_succ (i := j))).le,
    fun j ↦ hP.2.2.2.1 (pick j),
    fun j s hs ↦ hP.2.2.2.2 (pick j) s ⟨le_trans (hv_idx _ ▸ hv_strict.monotone (hpick j).1) hs.1,
      le_trans hs.2 (hv_idx _ ▸ hv_strict.monotone (hpick j).2)⟩⟩, ?_⟩
  rw [← hcov, Finset.sum_biUnion fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ absurd ((hpick_eq hj1).symm.trans (hpick_eq hj2)) hne]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm :
      ∑ j ∈ I i,
        bilinSpectralFlow (fun s ↦ graphBilinForm L₀ (L₁ (pick j)) (ℓ s).1)
          (v j.castSucc) (v j.succ) =
      ∑ j ∈ I i,
        bilinSpectralFlow (fun s ↦ graphBilinForm L₀ (L₁ i) (ℓ s).1)
          (v j.castSucc) (v j.succ) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hpick_eq hj]
  dsimp only
  rw [hterm,
    fin_sum_bilin_ico (fun s ↦ graphBilinForm L₀ (L₁ i) (ℓ s).1) v hv_strict.monotone
      (idx i.castSucc) (idx i.succ) (hidx_mono (Fin.castSucc_le_succ i))
      (by
        rw [hv_idx, hv_idx]
        exact continuousOn_graphBilinForm_of_mem_chart
          (hP.2.2.2.1 i) (hcont.mono (hsub_i i)) (hP.2.2.2.2 i))
      (by
        rw [hv_idx, hv_idx]
        exact fun s hs ↦
          isSymm_isFredholm_graphBilinForm (hP.2.2.2.1 i) (ℓ s) (hP.2.2.2.2 i s hs)),
    hv_idx, hv_idx]

/-- **Partition independence of the Maslov index**: for any continuous path `ℓ` on `[a, b]`
(`a ≤ b`) and any chart-covered partition `(N, t, L₁)`, `maslovIndex ω L₀ ℓ a b` equals the sum of
local bilinear spectral flows across the subintervals `[tᵢ, tᵢ₊₁]`. -/
theorem maslovIndex_eq_sum_charts
    {L₀ : HilbertableLagrangianGrassmannian ω}
    {ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn ℓ (Set.Icc a b))
    {N : ℕ} {t : Fin (N + 1) → ℝ} {L₁ : Fin N → HilbertableLagrangianGrassmannian ω}
    (hPart : IsChartCoveredPartition L₀ ℓ a b N t L₁) :
    maslovIndex ω L₀ ℓ a b = ∑ i : Fin N,
      bilinSpectralFlow (fun s ↦ graphBilinForm L₀ (L₁ i) (ℓ s).1) (t i.castSucc) (t i.succ) := by
  classical
  have hcond : a ≤ b ∧ ContinuousOn ℓ (Set.Icc a b) := ⟨hab, hcont⟩
  rw [maslovIndex]
  split_ifs
  set hex := exists_isChartCoveredPartition hcond.1 hcond.2
  set N₀ := Classical.choose hex
  set t₀ := Classical.choose (Classical.choose_spec hex)
  set L₁₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
  have hPart₀ : IsChartCoveredPartition L₀ ℓ a b N₀ t₀ L₁₀ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hzero {M : ℕ} {u : Fin (M + 1) → ℝ} {L₁' : Fin M → HilbertableLagrangianGrassmannian ω}
        (hP : IsChartCoveredPartition L₀ ℓ a a M u L₁') :
        ∑ i : Fin M,
          bilinSpectralFlow (fun s ↦ graphBilinForm L₀ (L₁' i) (ℓ s).1)
            (u i.castSucc) (u i.succ) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have h1 : a ≤ u i.castSucc :=
          hP.1 ▸ Fin.monotone_iff_le_succ.mpr hP.2.2.1 (Fin.zero_le _)
        have h2 : u i.succ ≤ a := hP.2.1 ▸ Fin.monotone_iff_le_succ.mpr hP.2.2.1 (Fin.le_last _)
        rw [le_antisymm (hP.2.2.1 i) (le_trans h2 h1)]
        exact bilinSpectralFlow_const_zero _ _
    rw [hzero hPart₀, hzero hPart]
  · let S : Finset ℝ := Finset.univ.image t₀ ∪ Finset.univ.image t
    have hR : S.card = (S.card - 1) + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr
      ⟨a, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hPart₀.1⟩)⟩)).symm
    have hS_Icc : ∀ x ∈ S, x ∈ Set.Icc a b := fun x hx ↦ by
      rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
        exact ⟨hPart₀.1 ▸ Fin.monotone_iff_le_succ.mpr hPart₀.2.2.1 (Fin.zero_le k),
          hPart₀.2.1 ▸ Fin.monotone_iff_le_succ.mpr hPart₀.2.2.1 (Fin.le_last k)⟩
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
        exact ⟨hPart.1 ▸ Fin.monotone_iff_le_succ.mpr hPart.2.2.1 (Fin.zero_le k),
          hPart.2.1 ▸ Fin.monotone_iff_le_succ.mpr hPart.2.2.1 (Fin.le_last k)⟩
    obtain ⟨L₁', hPR₁, hSum₁⟩ :=
      exists_chart_refine_to_finset hlt hcont hPart₀ Finset.subset_union_left hS_Icc hR
    obtain ⟨L₂', hPR₂, hSum₂⟩ :=
      exists_chart_refine_to_finset hlt hcont hPart Finset.subset_union_right hS_Icc hR
    refine hSum₁.symm.trans ((Finset.sum_congr rfl fun j _ ↦ ?_).trans hSum₂)
    have hsub_j := subinterval_subset_Icc
      (t := fun j ↦ ((S.orderIsoOfFin hR) j).1) hPR₁.1 hPR₁.2.1 hPR₁.2.2.1 j
    exact bilinSpectralFlow_graphBilinForm_eq_of_isCompl (hPR₁.2.2.2.1 j) (hPR₂.2.2.2.1 j)
      (hPR₁.2.2.1 j) (hcont.mono hsub_j) fun s hs ↦ ⟨hPR₁.2.2.2.2 j s hs, hPR₂.2.2.2.2 j s hs⟩

/-- **Local chart formula for the Maslov index**: if `ℓ([a, b]) ⊆ graphChartDomain L₁` for a
single Lagrangian complement `L₁` of `L₀`, then `maslovIndex ω L₀ ℓ a b` equals
`ContinuousLinearMap.bilinSpectralFlow (fun s ↦ graphBilinForm L₀ L₁ (ℓ s).1) a b`. -/
theorem maslovIndex_eq_bilinSpectralFlow_of_mem_chart
    {L₀ L₁ : HilbertableLagrangianGrassmannian ω} (hL₁ : IsCompl L₀.1 L₁.1)
    {ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn ℓ (Set.Icc a b))
    (hmem : ∀ s ∈ Set.Icc a b, IsCompl (ℓ s).1.1 L₁.1) :
    maslovIndex ω L₀ ℓ a b =
      bilinSpectralFlow (fun s ↦ graphBilinForm L₀ L₁ (ℓ s).1) a b := by
  let t : Fin 2 → ℝ := fun i ↦ if i = 0 then a else b
  have hPart : IsChartCoveredPartition L₀ ℓ a b 1 t (fun _ ↦ L₁) :=
    ⟨rfl, rfl, fun i ↦ by fin_cases i; exact hab, fun _ ↦ hL₁,
     fun i s hs ↦ by fin_cases i; simp only [t] at hs; exact hmem s hs⟩
  rw [maslovIndex_eq_sum_charts hab hcont hPart]
  simp [t]

/-- **Concatenation additivity of the Maslov index**: for `a ≤ c ≤ b` and `ℓ` continuous on
`[a, b]`, `maslovIndex ω L₀ ℓ a b = maslovIndex ω L₀ ℓ a c + maslovIndex ω L₀ ℓ c b`. -/
theorem maslovIndex_add_adjacent
    {L₀ : HilbertableLagrangianGrassmannian ω}
    {ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hcont : ContinuousOn ℓ (Set.Icc a b)) :
    maslovIndex ω L₀ ℓ a b = maslovIndex ω L₀ ℓ a c + maslovIndex ω L₀ ℓ c b := by
  have hab := hac.trans hcb
  obtain ⟨N₁, t₁, L₁₁, hP₁⟩ :=
    exists_isChartCoveredPartition hac (hcont.mono (Set.Icc_subset_Icc_right hcb))
  obtain ⟨N₂, t₂, L₁₂, hP₂⟩ :=
    exists_isChartCoveredPartition hcb (hcont.mono (Set.Icc_subset_Icc_left hac))
  let t : Fin (N₁ + N₂ + 1) → ℝ := fun k ↦
    if hk : k.1 < N₁ then t₁ ⟨k.1, Nat.lt_succ_of_lt hk⟩ else t₂ ⟨k.1 - N₁, by omega⟩
  let L₁ : Fin (N₁ + N₂) → HilbertableLagrangianGrassmannian ω := Fin.addCases L₁₁ L₁₂
  have ht_left (i : Fin (N₁ + 1)) : t (Fin.castLE (by omega) i) = t₁ i := by
    dsimp only [t, Fin.castLE]; split_ifs with hi
    · rfl
    · have hiN : i.1 = N₁ := by omega
      simp only [hiN, Nat.sub_self]
      rw [show (⟨0, Nat.zero_lt_succ N₂⟩ : Fin (N₂ + 1)) = 0 from Fin.ext rfl, hP₂.1, ← hP₁.2.1]
      exact congrArg t₁ (Fin.ext (by simp [hiN]))
  have ht_right (j : Fin (N₂ + 1)) : t (Fin.natAdd N₁ j) = t₂ j := by
    dsimp only [t, Fin.natAdd]; have hnot : ¬(N₁ + j.1 < N₁) := by omega
    simp only [hnot, ↓reduceDIte]; exact congrArg t₂ (Fin.ext (by simp))
  have hcs (i : Fin N₁) :
      t (Fin.castAdd N₂ i).castSucc = t₁ i.castSucc ∧ t (Fin.castAdd N₂ i).succ = t₁ i.succ :=
    ⟨ht_left i.castSucc, ht_left i.succ⟩
  have hsc (j : Fin N₂) :
      t (Fin.natAdd N₁ j).castSucc = t₂ j.castSucc ∧ t (Fin.natAdd N₁ j).succ = t₂ j.succ :=
    ⟨by rw [show (Fin.natAdd N₁ j).castSucc = Fin.natAdd N₁ j.castSucc from Fin.ext (by simp),
          ht_right],
     by rw [show (Fin.natAdd N₁ j).succ = Fin.natAdd N₁ j.succ from Fin.ext (by simp; omega),
          ht_right]⟩
  have hPart : IsChartCoveredPartition L₀ ℓ a b (N₁ + N₂) t L₁ :=
    ⟨(ht_left 0).trans hP₁.1,
     (show t (Fin.last (N₁ + N₂)) = t (Fin.natAdd N₁ (Fin.last N₂)) from
       congrArg t (Fin.ext (by simp))).trans ((ht_right (Fin.last N₂)).trans hP₂.2.1),
     Fin.addCases (fun i ↦ by rw [(hcs i).1, (hcs i).2]; exact hP₁.2.2.1 i)
       (fun j ↦ by rw [(hsc j).1, (hsc j).2]; exact hP₂.2.2.1 j),
     Fin.addCases
       (fun i ↦ by dsimp only [L₁]; rw [Fin.addCases_left]; exact hP₁.2.2.2.1 i)
       (fun j ↦ by dsimp only [L₁]; rw [Fin.addCases_right]; exact hP₂.2.2.2.1 j),
     Fin.addCases
       (fun i s hs ↦ by rw [(hcs i).1, (hcs i).2] at hs; simpa [L₁] using hP₁.2.2.2.2 i s hs)
       (fun j s hs ↦ by rw [(hsc j).1, (hsc j).2] at hs; simpa [L₁] using hP₂.2.2.2.2 j s hs)⟩
  rw [maslovIndex_eq_sum_charts hab hcont hPart,
    maslovIndex_eq_sum_charts hac (hcont.mono (Set.Icc_subset_Icc_right hcb)) hP₁,
    maslovIndex_eq_sum_charts hcb (hcont.mono (Set.Icc_subset_Icc_left hac)) hP₂,
    Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [(hcs i).1, (hcs i).2, show L₁ (Fin.castAdd N₂ i) = L₁₁ i from Fin.addCases_left i]
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [(hsc j).1, (hsc j).2, show L₁ (Fin.natAdd N₁ j) = L₁₂ j from Fin.addCases_right j]

/-- The Maslov index of any constant path vanishes. -/
@[simp] theorem maslovIndex_const {L₀ : HilbertableLagrangianGrassmannian ω}
    (L : FredholmLagrangianGrassmannian ω L₀) (a b : ℝ) :
    maslovIndex ω L₀ (fun _ ↦ L) a b = 0 := by
  by_cases hab : a ≤ b
  · obtain ⟨L₁, hL₁₀, hL₁⟩ :=
      FredholmLagrangianGrassmannian.exists_common_isCompl_lagrangian L.2.1 L.2.2.1
    rw [maslovIndex_eq_bilinSpectralFlow_of_mem_chart hL₁₀ hab continuousOn_const fun _ _ ↦ hL₁,
      bilinSpectralFlow_def]
    exact spectralFlow_const _ a b
  · exact maslovIndex_eq_zero_of_not fun h ↦ hab h.1

/-- The Maslov index of a path on a degenerate interval `[a, a]` vanishes. -/
@[simp] theorem maslovIndex_self {L₀ : HilbertableLagrangianGrassmannian ω}
    (ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀) (a : ℝ) :
    maslovIndex ω L₀ ℓ a a = 0 := by
  obtain ⟨L₁, hL₁₀, hL₁⟩ :=
    FredholmLagrangianGrassmannian.exists_common_isCompl_lagrangian (ℓ a).2.1 (ℓ a).2.2.1
  rw [maslovIndex_eq_bilinSpectralFlow_of_mem_chart hL₁₀ le_rfl
        (by rw [Set.Icc_self]; exact continuousOn_singleton (f := ℓ) (a := a))
        (fun s hs ↦ by obtain rfl := Set.mem_singleton_iff.mp (Set.Icc_self a ▸ hs); exact hL₁),
      bilinSpectralFlow_const_zero]

/-- **Fixed-endpoint homotopy invariance of the Maslov index**: if
`H : ℝ × ℝ → FredholmLagrangianGrassmannian ω L₀` is jointly continuous on `[0, 1] × [a, b]` with
fixed endpoints `H (τ, a) = H (0, a)` and `H (τ, b) = H (0, b)` for all `τ ∈ [0, 1]`, then
`maslovIndex ω L₀ (fun s ↦ H (0, s)) a b = maslovIndex ω L₀ (fun s ↦ H (1, s)) a b`. -/
theorem maslovIndex_eq_of_homotopy
    {L₀ : HilbertableLagrangianGrassmannian ω}
    {H : ℝ × ℝ → FredholmLagrangianGrassmannian ω L₀} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn H (Set.Icc 0 1 ×ˢ Set.Icc a b))
    (ha : ∀ τ ∈ Set.Icc (0 : ℝ) 1, H (τ, a) = H (0, a))
    (hb : ∀ τ ∈ Set.Icc (0 : ℝ) 1, H (τ, b) = H (0, b)) :
    maslovIndex ω L₀ (fun s ↦ H (0, s)) a b = maslovIndex ω L₀ (fun s ↦ H (1, s)) a b := by
  let R := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b
  let L₁_pt (p : R) : HilbertableLagrangianGrassmannian ω :=
    Classical.choose (FredholmLagrangianGrassmannian.exists_common_isCompl_lagrangian
      (H p.1).2.1 (H p.1).2.2.1)
  have hL₁_pt (p : R) : IsCompl L₀.1 (L₁_pt p).1 ∧ IsCompl (H p.1).1.1 (L₁_pt p).1 :=
    Classical.choose_spec
      (FredholmLagrangianGrassmannian.exists_common_isCompl_lagrangian
        (H p.1).2.1 (H p.1).2.2.1)
  have hcont_val : ContinuousOn (fun q ↦ (H q).1) R :=
    continuous_subtype_val.comp_continuousOn hcont
  have hnhds (p : R) :
      (fun q ↦ (H q).1) ⁻¹' {L : HilbertableLagrangianGrassmannian ω | IsCompl L.1 (L₁_pt p).1} ∈
        𝓝[R] p.1 :=
    (hcont_val p.1 p.2) ((isOpen_graphChartDomain (L₁_pt p)).mem_nhds (hL₁_pt p).2)
  choose r hr using fun p : R ↦ Metric.mem_nhdsWithin_iff.mp (hnhds p)
  obtain ⟨δ, hδpos, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc.prod isCompact_Icc)
    (c := fun p : R ↦ Metric.ball p.1 (r p)) (fun _ ↦ Metric.isOpen_ball)
    (fun q hq ↦ Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hr ⟨q, hq⟩).1⟩)
  have htel := rectangle_grid_telescope
    (fun τ u v ↦ maslovIndex ω L₀ (fun s ↦ H (τ, s)) u v)
    (fun s u v ↦ maslovIndex ω L₀ (fun τ ↦ H (τ, s)) u v)
    hab zero_le_one δ hδpos
    (fun τ hτ u m v hau hum hmv hvb ↦
      maslovIndex_add_adjacent hum hmv
        ((hcont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨hτ, hs⟩).mono (Set.Icc_subset_Icc hau hvb)))
    (fun τ hτ u hu ↦ by
      rw [← maslovIndex_const (H (τ, u)) u u]
      classical
      have hc : ContinuousOn (fun s ↦ H (τ, s)) (Set.Icc u u) :=
        (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨hτ, hs⟩).mono (Set.Icc_subset_Icc hu.1 hu.2)
      let p₀ : R := ⟨(τ, u), hτ, hu⟩
      rw [maslovIndex_eq_bilinSpectralFlow_of_mem_chart (hL₁_pt p₀).1 le_rfl hc
          (fun s hs ↦ by
            obtain rfl : s = u := Set.mem_singleton_iff.mp (Set.Icc_self u ▸ hs)
            exact (hL₁_pt p₀).2),
        maslovIndex_eq_bilinSpectralFlow_of_mem_chart (hL₁_pt p₀).1 le_rfl
          continuousOn_const (fun _ _ ↦ (hL₁_pt p₀).2),
        bilinSpectralFlow_const_zero, bilinSpectralFlow_const_zero])
    (fun s hs u m v h0u hum hmv hv1 ↦
      maslovIndex_add_adjacent hum hmv
        ((hcont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun τ hτ ↦ ⟨hτ, hs⟩).mono (Set.Icc_subset_Icc h0u hv1)))
    (fun s hs u hu ↦ by
      have hc : ContinuousOn (fun τ ↦ H (τ, s)) (Set.Icc u u) :=
        (hcont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun τ hτ ↦ ⟨hτ, hs⟩).mono (Set.Icc_subset_Icc hu.1 hu.2)
      let p₀ : R := ⟨(u, s), hu, hs⟩
      rw [maslovIndex_eq_bilinSpectralFlow_of_mem_chart (hL₁_pt p₀).1 le_rfl hc
          (fun τ hτ ↦ by
            obtain rfl : τ = u := Set.mem_singleton_iff.mp (Set.Icc_self u ▸ hτ)
            exact (hL₁_pt p₀).2),
        bilinSpectralFlow_const_zero])
    (fun x₀ x₁ y₀ y₁ hax₀ hx₀₁ hx₁b hcy₀ hy₀₁ hy₁d hdx hdy ↦ by
      have hsub_R : Set.Icc y₀ y₁ ×ˢ Set.Icc x₀ x₁ ⊆ R :=
        Set.prod_mono (Set.Icc_subset_Icc hcy₀ hy₁d) (Set.Icc_subset_Icc hax₀ hx₁b)
      obtain ⟨p_idx, hp_ball⟩ := hleb (y₀, x₀)
        (hsub_R ⟨Set.left_mem_Icc.mpr hy₀₁, Set.left_mem_Icc.mpr hx₀₁⟩)
      have hcell_mem : ∀ q ∈ Set.Icc y₀ y₁ ×ˢ Set.Icc x₀ x₁,
          IsCompl (H q).1.1 (L₁_pt p_idx).1 := fun ⟨τ, s⟩ ⟨hτ, hs⟩ ↦
        (hr p_idx).2 ⟨hp_ball (by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr hτ.1), abs_of_nonneg (sub_nonneg.mpr hs.1)]
          exact ⟨lt_of_le_of_lt (sub_le_sub_right hτ.2 _) hdy,
            lt_of_le_of_lt (sub_le_sub_right hs.2 _) hdx⟩), hsub_R ⟨hτ, hs⟩⟩
      let L₁c := L₁_pt p_idx
      have hL₁c : IsCompl L₀.1 L₁c.1 := (hL₁_pt p_idx).1
      rw [maslovIndex_eq_bilinSpectralFlow_of_mem_chart (ℓ := fun s ↦ H (y₀, s)) hL₁c hx₀₁
            ((hcont.comp (continuous_const.prodMk continuous_id).continuousOn
              fun s hs ↦ ⟨Set.Icc_subset_Icc hcy₀ hy₁d (Set.left_mem_Icc.mpr hy₀₁), hs⟩).mono
              (Set.Icc_subset_Icc hax₀ hx₁b))
            (fun s hs ↦ hcell_mem (y₀, s) ⟨Set.left_mem_Icc.mpr hy₀₁, hs⟩),
          maslovIndex_eq_bilinSpectralFlow_of_mem_chart (ℓ := fun τ ↦ H (τ, x₁)) hL₁c hy₀₁
            ((hcont.comp (continuous_id.prodMk continuous_const).continuousOn
              fun τ hτ ↦ ⟨hτ, Set.Icc_subset_Icc hax₀ hx₁b (Set.right_mem_Icc.mpr hx₀₁)⟩).mono
              (Set.Icc_subset_Icc hcy₀ hy₁d))
            (fun τ hτ ↦ hcell_mem (τ, x₁) ⟨hτ, Set.right_mem_Icc.mpr hx₀₁⟩),
          maslovIndex_eq_bilinSpectralFlow_of_mem_chart (ℓ := fun s ↦ H (y₁, s)) hL₁c hx₀₁
            ((hcont.comp (continuous_const.prodMk continuous_id).continuousOn
              fun s hs ↦ ⟨Set.Icc_subset_Icc hcy₀ hy₁d (Set.right_mem_Icc.mpr hy₀₁), hs⟩).mono
              (Set.Icc_subset_Icc hax₀ hx₁b))
            (fun s hs ↦ hcell_mem (y₁, s) ⟨Set.right_mem_Icc.mpr hy₀₁, hs⟩),
          maslovIndex_eq_bilinSpectralFlow_of_mem_chart (ℓ := fun τ ↦ H (τ, x₀)) hL₁c hy₀₁
            ((hcont.comp (continuous_id.prodMk continuous_const).continuousOn
              fun τ hτ ↦ ⟨hτ, Set.Icc_subset_Icc hax₀ hx₁b (Set.left_mem_Icc.mpr hx₀₁)⟩).mono
              (Set.Icc_subset_Icc hcy₀ hy₁d))
            (fun τ hτ ↦ hcell_mem (τ, x₀) ⟨hτ, Set.left_mem_Icc.mpr hx₀₁⟩)]
      let e₀ := (IsHilbertable.modelEquiv ℝ L₀.1).symm
      let F_op : ℝ × ℝ → HilbertableModel ℝ L₀.1 →L[ℝ] HilbertableModel ℝ L₀.1 :=
        fun q ↦ ((graphBilinForm L₀ L₁c (H q).1).congrBilin e₀).rieszOp
      have hcont_cell : ContinuousOn (fun q ↦ graphBilinForm L₀ L₁c (H q).1)
          (Set.Icc y₀ y₁ ×ˢ Set.Icc x₀ x₁) := by
        let domMap : Set.Icc y₀ y₁ ×ˢ Set.Icc x₀ x₁ → graphChartDomain L₁c :=
          fun q ↦ ⟨(H q.1).1, hcell_mem q.1 q.2⟩
        have hdom_cont : Continuous domMap :=
          (continuous_subtype_val.comp
            (continuousOn_iff_continuous_domRestrict.mp (hcont.mono hsub_R))).subtype_mk _
        exact continuousOn_iff_continuous_domRestrict.mpr
          ((continuous_subtype_val.comp
            ((graphChartHomeomorph L₀ L₁c hL₁c).continuous.comp hdom_cont)).congr fun q ↦
            graphChartHomeomorph_coe L₀ L₁c hL₁c (domMap q))
      have hcontF : ContinuousOn F_op (Set.Icc y₀ y₁ ×ˢ Set.Icc x₀ x₁) :=
        (rieszCongrBilinCLM e₀).continuous.comp_continuousOn hcont_cell
      have hFredF : ∀ q ∈ Set.Icc y₀ y₁ ×ˢ Set.Icc x₀ x₁,
          IsSelfAdjoint (F_op q) ∧ (F_op q).IsFredholm := fun q hq ↦ by
        have hSF := isSymm_isFredholm_graphBilinForm hL₁c (H q) (hcell_mem q hq)
        exact ⟨(isSelfAdjoint_rieszOp_iff _).mpr
            ((isSymm_toBilinForm_congrBilin_iff e₀ _).mpr hSF.1),
          (isFredholm_rieszOp_iff _).mpr ((isFredholm_congrBilin_iff e₀ _).mpr hSF.2)⟩
      have hb := spectralFlow_rectangle_boundary hy₀₁ hx₀₁ hcontF hFredF
      rw [bilinSpectralFlow_def, bilinSpectralFlow_def, bilinSpectralFlow_def,
        bilinSpectralFlow_def]
      linarith)
  have hleft : maslovIndex ω L₀ (fun τ ↦ H (τ, a)) 0 1 = 0 := by
    rw [← maslovIndex_const (H (0, a)) 0 1]
    obtain ⟨L₁a, hL₁a₀, hL₁a⟩ :=
      FredholmLagrangianGrassmannian.exists_common_isCompl_lagrangian
        (H (0, a)).2.1 (H (0, a)).2.2.1
    have hc : ContinuousOn (fun τ ↦ H (τ, a)) (Set.Icc 0 1) :=
      hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun τ hτ ↦ ⟨hτ, Set.left_mem_Icc.mpr hab⟩
    rw [maslovIndex_eq_bilinSpectralFlow_of_mem_chart hL₁a₀ zero_le_one hc
          (fun τ hτ ↦ ha τ hτ ▸ hL₁a),
        maslovIndex_eq_bilinSpectralFlow_of_mem_chart hL₁a₀ zero_le_one continuousOn_const
          (fun _ _ ↦ hL₁a),
        bilinSpectralFlow_def, bilinSpectralFlow_def]
    exact spectralFlow_congr_eqOn fun τ hτ ↦ by rw [ha τ hτ]
  have hright : maslovIndex ω L₀ (fun τ ↦ H (τ, b)) 0 1 = 0 := by
    rw [← maslovIndex_const (H (0, b)) 0 1]
    obtain ⟨L₁b, hL₁b₀, hL₁b⟩ :=
      FredholmLagrangianGrassmannian.exists_common_isCompl_lagrangian
        (H (0, b)).2.1 (H (0, b)).2.2.1
    have hc : ContinuousOn (fun τ ↦ H (τ, b)) (Set.Icc 0 1) :=
      hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun τ hτ ↦ ⟨hτ, Set.right_mem_Icc.mpr hab⟩
    rw [maslovIndex_eq_bilinSpectralFlow_of_mem_chart hL₁b₀ zero_le_one hc
          (fun τ hτ ↦ hb τ hτ ▸ hL₁b),
        maslovIndex_eq_bilinSpectralFlow_of_mem_chart hL₁b₀ zero_le_one continuousOn_const
          (fun _ _ ↦ hL₁b),
        bilinSpectralFlow_def, bilinSpectralFlow_def]
    exact spectralFlow_congr_eqOn fun τ hτ ↦ by rw [hb τ hτ]
  rw [hleft, hright] at htel; linarith [htel]

/-- **Uniqueness of the Maslov index**: any functional `μ` on paths in
`FredholmLagrangianGrassmannian ω L₀` that satisfies concatenation additivity and agrees with
`bilinSpectralFlow` in single graph charts coincides with `maslovIndex ω L₀` on all continuous
paths. -/
theorem maslovIndex_unique {L₀ : HilbertableLagrangianGrassmannian ω}
    (μ : (ℝ → FredholmLagrangianGrassmannian ω L₀) → ℝ → ℝ → ℤ)
    (hadd : ∀ (ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀) {a c b : ℝ},
      a ≤ c → c ≤ b → ContinuousOn ℓ (Set.Icc a b) → μ ℓ a b = μ ℓ a c + μ ℓ c b)
    (hchart : ∀ (L₁ : HilbertableLagrangianGrassmannian ω), IsCompl L₀.1 L₁.1 →
      ∀ (ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀) {a b : ℝ},
      a ≤ b → ContinuousOn ℓ (Set.Icc a b) →
      (∀ s ∈ Set.Icc a b, IsCompl (ℓ s).1.1 L₁.1) →
      μ ℓ a b = bilinSpectralFlow (fun s ↦ graphBilinForm L₀ L₁ (ℓ s).1) a b)
    {ℓ : ℝ → FredholmLagrangianGrassmannian ω L₀} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn ℓ (Set.Icc a b)) :
    μ ℓ a b = maslovIndex ω L₀ ℓ a b := by
  obtain ⟨N, t, L₁, hPart⟩ := exists_isChartCoveredPartition hab hcont
  rw [maslovIndex_eq_sum_charts hab hcont hPart]
  have hsub := subinterval_subset_Icc hPart.1 hPart.2.1 hPart.2.2.1
  have hterms :
      ∑ i : Fin N,
        bilinSpectralFlow (fun s ↦ graphBilinForm L₀ (L₁ i) (ℓ s).1) (t i.castSucc) (t i.succ) =
      ∑ i : Fin N, μ ℓ (t i.castSucc) (t i.succ) :=
    Finset.sum_congr rfl fun i _ ↦
      (hchart (L₁ i) (hPart.2.2.2.1 i) ℓ (hPart.2.2.1 i) (hcont.mono (hsub i))
        (hPart.2.2.2.2 i)).symm
  rw [hterms]
  have hzero (u : ℝ) (hu : u ∈ Set.Icc a b) : μ ℓ u u = 0 := by
    have h1 := hadd ℓ le_rfl le_rfl (hcont.mono (Set.Icc_subset_Icc hu.1 hu.2)); linarith
  exact (sum_grid_add_adjacent (μ ℓ)
    (fun x m y hax hxm hmy hyb ↦ hadd ℓ hxm hmy (hcont.mono (Set.Icc_subset_Icc hax hyb)))
    hzero le_rfl le_rfl N t hPart.1 hPart.2.1 (Fin.monotone_iff_le_succ.mpr hPart.2.2.1)).symm

end MaslovDef
end SpectralFlow
