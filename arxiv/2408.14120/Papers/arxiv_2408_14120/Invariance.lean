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

public import Papers.arxiv_2408_14120.IntertwiningKernels
public import Papers.arxiv_2408_14120.TransposedKernels
public import Papers.arxiv_2408_14120.Prerequisites.Analysis.InvariantSubspace.NearInvariance

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Invariance, Almost Invariance, Near Invariance, and Stability of Paired Kernels

Formalizes Section 5 of Câmara–Partington on invariance of $\ker S_{a,b}$ and $\ker \Sigma_{a,b}$
on $L^2(\mathbb{T})$: exact invariance (Proposition 5.1) and model-space invariance (Corollary 5.2);
canonical bridges for almost invariance, near invariance, and $\mathcal{N}$-stability (Definitions
5.3, 5.7–5.11); finite-rank commutator defect bounds (Propositions 5.4–5.5), shift defect $1$ and
errata witness on $(z, 1)$ (Corollary 5.6); stability via Hankel kernels (Proposition 5.12),
nonvanishing evaluations $f_+(0) \ne 0$ and $(z f_-)(\infty) \ne 0$ (Corollary 5.13), and a
non-vacuity witness on $(e_{-2}, 1)$.

## Main declarations

- Exact & model-space invariance (Prop 5.1, Cor 5.2): `ker_pairedOp_mem_invtSubmodule_pairedOp`,
  `ker_transposedPairedOp_mem_invtSubmodule_transposedPairedOp`,
  `orthogonal_range_toeplitz_mem_invtSubmodule_transposedPairedOp`.
- Canonical bridges (Defs 5.3, 5.7–5.11): `isAlmostInvariantWithDefect_orthogonal_iff`,
  `isNearlyMultiplierInvariant_iff_toeplitz`, `isNearlyInvariantWrt_iff_compressed`,
  `diskFunction_zero_iff_mem_ker_hankel`,
  `isNearlyBackwardShiftInvariant_iff_forall_mem_range_hardyShift`.
- Defect bounds, shift defect $1$, and erratum (Props 5.4–5.5, Cor 5.6):
  `ker_isAlmostInvariantWithDefect_le_of_hasFiniteRange_commutator`,
  `ker_pairedOp_almostInvariantWithDefect_le`,
  `ker_transposedPairedOp_almostInvariantWithDefect_le`, `errata_cor_5_6_counterexample`.
- Stability, nonvanishing, and witness (Prop 5.12, Cor 5.13):
  `isSubspaceStableIn_ker_pairedOp_inter_hankel`,
  `isSubspaceStableIn_ker_transposedPairedOp_inter_hankel`,
  `exists_diskFunction_zero_ne_zero_of_ker_pairedOp_ne_bot`,
  `exists_coanalyticEvalInfty_ne_zero_of_ker_pairedOp_ne_bot`,
  `witness_invariance_nontrivial_kernel`.

## Source correspondence

- Câmara–Partington, *Kernels of paired operators and their adjoints*, `arXiv:2408.14120v2`
  (`main.tex`, Sec. 5 `\label{sec:5}`, lines 978–1273):
  Props 5.1, 5.4, 5.5, 5.12; Cors 5.2, 5.6, 5.13; Defs 5.3, 5.7–5.11.

## Formalization Notes

- Corollary 5.6 (`main.tex:1051-1054`) asserts defect $1$ unconditionally, which fails when the
  kernel is trivial (`errata_cor_5_6_counterexample` on $(z, 1)$, defect $0$). Unconditionally
  defect $\le 1$; exact defect $1$ holds when nontrivial with $a \ne b$ and $a \ne 0$ a.e.
  ($M_z$) or $b \ne 0$ a.e. ($M_{\bar z}$), and hence under `IsNondegeneratePair` /
  `IsStandingPair` when nontrivial.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_14120

open Filter MeasureTheory Submodule TauCeti CircleHardy ContinuousLinearMap
open scoped ENNReal ComplexConjugate InnerProductSpace

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT

/-! ### Private Helpers -/

private lemma eq_zero_of_mem_hardy_and_orth {x : L2T} (hx1 : x ∈ hardySubmodule)
    (hx2 : x ∈ hardySubmoduleᗮ) : x = 0 := by
  have hmem : x ∈ hardySubmodule ⊓ hardySubmoduleᗮ := ⟨hx1, hx2⟩
  rwa [hardySubmodule.orthogonal_disjoint.eq_bot, Submodule.mem_bot ℂ] at hmem

private lemma starProjOrth_lpSMul_of_hankel_eq_zero {a : LinfT} {f : L2T}
    (hh : hankel a ⟨hardySubmodule.starProjection f,
      Submodule.starProjection_apply_mem _ f⟩ = 0) :
    hardySubmoduleᗮ.starProjection (a • hardySubmodule.starProjection f) = 0 := by
  let g : HardySpace := ⟨hardySubmodule.starProjection f, Submodule.starProjection_apply_mem _ f⟩
  have hcoe := coe_hankel_apply a g
  rw [hh, ZeroMemClass.coe_zero, eq_comm, sub_eq_zero] at hcoe
  exact Submodule.starProjection_orthogonal_apply_eq_zero (by
    change a • (g : L2T) ∈ hardySubmodule; rw [hcoe]; exact Submodule.starProjection_apply_mem _ _)

private lemma starProj_lpSMul_of_dualHankel_eq_zero {b : LinfT} {f : L2T}
    (hdh : dualHankel b ⟨hardySubmoduleᗮ.starProjection f,
      Submodule.starProjection_apply_mem _ f⟩ = 0) :
    hardySubmodule.starProjection (b • hardySubmoduleᗮ.starProjection f) = 0 := by
  have hcoe := coe_dualHankel_apply b
    ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩
  rw [hdh, ZeroMemClass.coe_zero] at hcoe
  exact hcoe.symm

private lemma starProjOrth_lpSMul_starProj_eq_zero {a : LinfT}
    (ha : a ∈ hardyMultiplierAlgebra) (f : L2T) :
    hardySubmoduleᗮ.starProjection (a • hardySubmodule.starProjection f) = 0 :=
  starProjOrth_lpSMul_of_hankel_eq_zero <| by
    have hh0 : hankel a = 0 :=
      (hankel_eq_zero_iff a).mpr ((mem_hardyMultiplierAlgebra_iff a).mp ha)
    rw [hh0, zero_apply]

private lemma starProj_lpSMul_starProjOrth_eq_zero {b : LinfT}
    (hb : b ∈ coanalyticMultiplierSubalgebra) (f : L2T) :
    hardySubmodule.starProjection (b • hardySubmoduleᗮ.starProjection f) = 0 :=
  starProj_lpSMul_of_dualHankel_eq_zero <| by
    have hdh0 : dualHankel b = 0 := (dualHankel_eq_zero_iff_star_mem_hardyMultiplierAlgebra b).mpr
      ((mem_coanalyticMultiplierSubalgebra_iff_star b).mp hb)
    rw [hdh0, zero_apply]

private lemma range_commutator_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X T : E →L[ℂ] E) :
    LinearMap.range (X ∘L T - T ∘L X : E →ₗ[ℂ] E) =
      LinearMap.range ((T ∘L X - X ∘L T : E →L[ℂ] E) : E →ₗ[ℂ] E) := by
  ext y
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨-x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨-x, ?_⟩⟩ <;>
  · simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
      sub_apply, ContinuousLinearMap.comp_apply, map_neg] at hx ⊢
    rw [← hx]; abel

private lemma hasFiniteRange_commutator_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X T : E →L[ℂ] E} (h : ((T ∘L X - X ∘L T : E →L[ℂ] E) : E →ₗ[ℂ] E).HasFiniteRange) :
    (X ∘L T - T ∘L X : E →ₗ[ℂ] E).HasFiniteRange := by
  change (LinearMap.range (X ∘L T - T ∘L X : E →ₗ[ℂ] E)).FG
  rw [range_commutator_swap]; exact h

private lemma eq_zero_of_lpSMul_eq_zero_of_ae_ne_zero {a : LinfT}
    (ha : ∀ᵐ t ∂μT, a t ≠ 0) {f : L2T} (hf : a • f = 0) : f = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero] at hf ⊢
  filter_upwards [ha, hf, Lp.coeFn_lpSMul (r := 2) a f] with t hat hzt hsm
  rw [hsm, Pi.smul_apply', smul_eq_mul] at hzt
  exact (mul_eq_zero.mp hzt).resolve_left hat

private lemma fourierLp_mul_fourierLp (m n : ℤ) :
    (fourierLp (T := 1) ∞ m * fourierLp (T := 1) ∞ n : LinfT) =
      fourierLp (T := 1) ∞ (m + n) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ m) (fourierLp (T := 1) ∞ n),
    coeFn_fourierLp (T := 1) ∞ m, coeFn_fourierLp (T := 1) ∞ n,
    coeFn_fourierLp (T := 1) ∞ (m + n)] with t hmul hm hn hmn
  rw [hmul, Pi.mul_apply, hm, hn, hmn, fourier_add]

private lemma fourierLp_zero_eq_one : (fourierLp (T := 1) ∞ 0 : LinfT) = 1 := by
  apply Lp.ext
  filter_upwards [coeFn_fourierLp (T := 1) ∞ 0, Lp.coeFn_one (E := ℂ) (μ := μT)] with t h0 h1
  rw [h0, h1, Pi.one_apply, fourier_zero]

private lemma fourier_ne_zero' (n : ℤ) (t : UnitAddCircle) : fourier (T := 1) n t ≠ 0 := by
  intro h0
  have h1 : fourier (T := 1) (-n) t * fourier (T := 1) n t = 1 := by
    rw [← fourier_add, neg_add_cancel, fourier_zero]
  rw [h0, mul_zero] at h1; exact zero_ne_one h1

private lemma ae_ne_fourierLp_of_lt {m n : ℤ} (h : m < n) :
    ∀ᵐ t ∂μT, fourierLp (T := 1) ∞ m t ≠ fourierLp (T := 1) ∞ n t := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n - m)
  have hk0 : k ≠ 0 := by omega
  have hne : (hardyBasis k - hardyBasis 0 : HardySpace) ≠ 0 := fun h0 ↦ hk0 <| by
    have hr := congrArg (fun x : HardySpace ↦ hardyBasis.repr x k) h0
    simp only [map_sub, HilbertBasis.repr_self, lp.coeFn_sub, Pi.sub_apply, lp.single_apply,
      map_zero, lp.coeFn_zero, Pi.zero_apply] at hr
    by_contra hkn; simp [hkn] at hr
  filter_upwards [HardySpace.ae_ne_zero hne,
    Lp.coeFn_sub (hardyBasis k : L2T) (hardyBasis 0 : L2T),
    coeFn_fourierLp (T := 1) 2 (k : ℤ), coeFn_fourierLp (T := 1) 2 0,
    coeFn_fourierLp (T := 1) ∞ m, coeFn_fourierLp (T := 1) ∞ n] with t hnz hsub hkt h0 hm hn
  change (((hardyBasis k - hardyBasis 0 : HardySpace) : L2T) : UnitAddCircle → ℂ) t ≠ 0 at hnz
  rw [Submodule.coe_sub, hsub, Pi.sub_apply] at hnz
  simp only [coe_hardyBasis, coe_fourierBasis, Nat.cast_zero] at hnz
  rw [hkt, h0, fourier_zero] at hnz
  rw [hm, hn]; intro heq; apply hnz
  have hmul := congrArg (fourier (T := 1) (-m) t * ·) heq
  rw [← fourier_add, ← fourier_add, neg_add_cancel, fourier_zero,
    show -m + n = (k : ℤ) by omega] at hmul
  exact sub_eq_zero.mpr hmul.symm

private lemma isNondegeneratePair_fourierLp_one {m : ℤ} (hm : m < 0 ∨ 0 < m) :
    IsNondegeneratePair (fourierLp (T := 1) ∞ m) 1 := by
  have hm_ne : ∀ᵐ t ∂μT, (fourierLp (T := 1) ∞ m : LinfT) t ≠ 0 :=
    (coeFn_fourierLp (T := 1) ∞ m).mono fun t ht ↦ ht ▸ fourier_ne_zero' m t
  have h1_ne : ∀ᵐ t ∂μT, (1 : LinfT) t ≠ 0 :=
    (Lp.coeFn_one (E := ℂ) (μ := μT)).mono fun t ht ↦ by rw [ht, Pi.one_apply]; exact one_ne_zero
  have hlt : ∀ᵐ t ∂μT, fourierLp (T := 1) ∞ m t ≠ fourierLp (T := 1) ∞ 0 t := by
    rcases hm with hm | hm
    · exact ae_ne_fourierLp_of_lt hm
    · exact (ae_ne_fourierLp_of_lt hm).mono fun _ h ↦ h.symm
  have hm1_ae : ∀ᵐ t ∂μT, (fourierLp (T := 1) ∞ m : LinfT) t ≠ (1 : LinfT) t := by
    filter_upwards [hlt, coeFn_fourierLp (T := 1) ∞ 0, Lp.coeFn_one (E := ℂ) (μ := μT)]
      with t ht h0 h1 heq
    rw [h0, fourier_zero] at ht; rw [h1, Pi.one_apply] at heq; exact ht heq
  exact isNondegeneratePair_iff.mpr ⟨isStandingPair_iff.mpr ⟨hm_ne, h1_ne, Or.inr hm1_ae⟩,
    fun heq ↦ by obtain ⟨t, ht⟩ := hm1_ae.exists; exact ht (congrArg (fun x : LinfT ↦ x t) heq)⟩

private lemma basis0_ae_ne_zero (k : ℤ) {u : L2T} (hae : u =ᵐ[μT] fourier (T := 1) k) :
    ∀ᵐ t ∂μT, u t ≠ 0 := hae.mono fun t ht ↦ by rw [ht]; exact fourier_ne_zero' k t

private lemma smul_basis_ne_zero {d : LinfT} (hd : d ≠ 0) {v : L2T}
    (hv_ae : ∀ᵐ t ∂μT, v t ≠ 0) : d • v ≠ 0 := fun h0 ↦ hd <| Lp.ext <| by
  rw [Lp.eq_zero_iff_ae_eq_zero] at h0
  filter_upwards [h0, Lp.coeFn_lpSMul (r := 2) d v, hv_ae, Lp.coeFn_zero ℂ ∞ μT]
    with t hz hsm hne h0inf
  rw [hsm, Pi.smul_apply', smul_eq_mul] at hz; rw [h0inf, Pi.zero_apply]
  exact (mul_eq_zero.mp hz).resolve_right hne

private lemma fourierCoeff_proj_eq (x : L2T) (n : ℤ) :
    (0 ≤ n → fourierCoeff (hardySubmodule.starProjection x : L2T) n =
        fourierCoeff (x : L2T) n) ∧
      (n < 0 → fourierCoeff (hardySubmoduleᗮ.starProjection x : L2T) n =
        fourierCoeff (x : L2T) n) := by
  have hsum : (x : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ (hardySubmodule.starProjection x : L2T) t +
        (hardySubmoduleᗮ.starProjection x : L2T) t :=
    (Lp.coeFn_add (hardySubmodule.starProjection x) (hardySubmoduleᗮ.starProjection x)).mono
      fun t ht ↦ (congrFun (congrArg (fun u : L2T ↦ (u : UnitAddCircle → ℂ))
        (hardySubmodule.starProjection_add_starProjection_orthogonal x).symm) t).trans ht
  have hint : fourierCoeff (x : L2T) n =
      fourierCoeff (hardySubmodule.starProjection x : L2T) n +
        fourierCoeff (hardySubmoduleᗮ.starProjection x : L2T) n := by
    rw [fourierCoeff_congr_ae hsum, fourierCoeff, fourierCoeff, fourierCoeff]
    simp_rw [smul_add]
    exact integral_add (((Lp.memLp _).integrable one_le_two).fourier_smul (-n))
      (((Lp.memLp _).integrable one_le_two).fourier_smul (-n))
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [hint, (mem_hardySubmodule_orthogonal_iff _).mp (Submodule.starProjection_apply_mem _ x) k,
      add_zero]
  · rw [hint, fourierCoeff_hardySubmodule_starProjection,
      ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add]

private lemma fourierCoeff_starProjOrth_neg_one_smul (u : L2T) (n : ℕ) :
    fourierCoeff (hardySubmoduleᗮ.starProjection
      (fourierLp (T := 1) ∞ (n : ℤ) • u) : L2T) (-1) =
      fourierCoeff (u : UnitAddCircle → ℂ) (-1 - (n : ℤ)) := by
  rw [(fourierCoeff_proj_eq _ (-1)).2 (by omega), fourierCoeff_fourierLp_smul]

private lemma fourierCoeff_starProj_zero_neg_smul (u : L2T) (n : ℕ) :
    fourierCoeff (hardySubmodule.starProjection
      (fourierLp (T := 1) ∞ (-(n : ℤ)) • u) : L2T) 0 =
      fourierCoeff (u : UnitAddCircle → ℂ) (n : ℤ) := by
  rw [(fourierCoeff_proj_eq _ 0).1 le_rfl, fourierCoeff_fourierLp_smul, sub_neg_eq_add, zero_add]

private lemma mem_hardySubmodule_of_starProjOrth_neg_one_smul {u : L2T}
    (h : ∀ n : ℕ, fourierCoeff (hardySubmoduleᗮ.starProjection
      (fourierLp (T := 1) ∞ (n : ℤ) • u) : L2T) (-1) = 0) : u ∈ hardySubmodule :=
  (mem_hardySubmodule_iff u).mpr fun k hk ↦ by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -1 - k)
    have h0 := h n
    rwa [fourierCoeff_starProjOrth_neg_one_smul, show (-1 : ℤ) - (n : ℤ) = k by omega] at h0

private lemma mem_orthogonal_of_starProj_zero_neg_smul {u : L2T}
    (h : ∀ n : ℕ, fourierCoeff (hardySubmodule.starProjection
      (fourierLp (T := 1) ∞ (-(n : ℤ)) • u) : L2T) 0 = 0) : u ∈ hardySubmoduleᗮ :=
  (mem_hardySubmodule_orthogonal_iff u).mpr fun n ↦ by
    have h0 := h n; rwa [fourierCoeff_starProj_zero_neg_smul] at h0

private lemma fourierLp_one_pow (n : ℕ) :
    (fourierLp (T := 1) ∞ 1 : LinfT) ^ n = fourierLp (T := 1) ∞ (n : ℤ) := by
  induction n with
  | zero => simpa using fourierLp_zero_eq_one.symm
  | succ k ih => rw [pow_succ, ih, fourierLp_mul_fourierLp, Nat.cast_add, Nat.cast_one]

private lemma fourierLp_neg_one_pow (n : ℕ) :
    (fourierLp (T := 1) ∞ (-1) : LinfT) ^ n = fourierLp (T := 1) ∞ (-(n : ℤ)) := by
  induction n with
  | zero => simpa using fourierLp_zero_eq_one.symm
  | succ k ih =>
    rw [pow_succ, ih, fourierLp_mul_fourierLp, show -(k : ℤ) + (-1) = -((k + 1 : ℕ) : ℤ) by omega]

private lemma mem_ker_of_invtSubmodule_lpSMul_pow {η : LinfT} {M : Submodule ℂ L2T}
    (hinv : M ∈ Module.End.invtSubmodule (Lp.multiplicationOperator (E := ℂ) η).toLinearMap)
    {f : L2T} (hf : f ∈ M) (n : ℕ) : η ^ n • f ∈ M := by
  induction n with
  | zero => rw [pow_zero, one_lpSMul]; exact hf
  | succ k ih =>
    have hmem : (Lp.multiplicationOperator (E := ℂ) η) (η ^ k • f) ∈ M := hinv ih
    rwa [Lp.multiplicationOperator_apply, lpSMul_lpSMul, mul_comm η (η ^ k), ← pow_succ] at hmem

private lemma commutator_lpSMul_eq_zero_of_invt (T : L2T →L[ℂ] L2T) (η : LinfT)
    (hm : LinearMap.ker T.toLinearMap ∈
      Module.End.invtSubmodule (Lp.multiplicationOperator (E := ℂ) η).toLinearMap)
    {g : L2T} (hg : g ∈ LinearMap.ker T.toLinearMap) :
    (T ∘L Lp.multiplicationOperator (E := ℂ) η - Lp.multiplicationOperator (E := ℂ) η ∘L T) g =
      0 := by
  have h1 : T (η • g) = 0 := by
    have hmem : (Lp.multiplicationOperator (E := ℂ) η) g ∈ LinearMap.ker T.toLinearMap := hm hg
    rwa [Lp.multiplicationOperator_apply, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem
  have h2 : T g = 0 := LinearMap.mem_ker.mp hg
  simp only [sub_apply, ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_apply,
    h1, h2, lpSMul_zero, sub_self]

private lemma hankel_eq_zero_of_mem_sup {η : LinfT} {f : L2T}
    (hf : f ∈ (LinearMap.ker (hankel η).toLinearMap).map hardySubmodule.subtypeL.toLinearMap ⊔
      (LinearMap.ker (dualHankel η).toLinearMap).map hardySubmoduleᗮ.subtypeL.toLinearMap) :
    hankel η ⟨hardySubmodule.starProjection f, Submodule.starProjection_apply_mem _ f⟩ = 0 ∧
      dualHankel η
        ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩ = 0 := by
  rcases Submodule.mem_sup.mp hf with ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  simp only [ContinuousLinearMap.coe_coe, Submodule.subtypeL_apply]
  have hxp : hardySubmodule.starProjection ((x : L2T) + (y : L2T)) = (x : L2T) := by
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr x.2,
      starProjection_eq_zero_iff.mpr y.2, add_zero]
  have hyp : hardySubmoduleᗮ.starProjection ((x : L2T) + (y : L2T)) = (y : L2T) := by
    rw [map_add, Submodule.starProjection_orthogonal_apply_eq_zero x.2,
      Submodule.starProjection_eq_self_iff.mpr y.2, zero_add]
  exact ⟨(congrArg (hankel η) (Subtype.ext hxp)).trans hx,
    (congrArg (dualHankel η) (Subtype.ext hyp)).trans hy⟩

private lemma mem_sup_of_hankel_eq_zero {η : LinfT} {f : L2T}
    (hh : hankel η ⟨hardySubmodule.starProjection f, Submodule.starProjection_apply_mem _ f⟩ = 0)
    (hdh : dualHankel η
      ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩ = 0) :
    f ∈ (LinearMap.ker (hankel η).toLinearMap).map hardySubmodule.subtypeL.toLinearMap ⊔
      (LinearMap.ker (dualHankel η).toLinearMap).map hardySubmoduleᗮ.subtypeL.toLinearMap :=
  Submodule.mem_sup.mpr ⟨hardySubmodule.starProjection f,
    ⟨⟨_, Submodule.starProjection_apply_mem _ f⟩, hh, rfl⟩,
    hardySubmoduleᗮ.starProjection f, ⟨⟨_, Submodule.starProjection_apply_mem _ f⟩, hdh, rfl⟩,
    hardySubmodule.starProjection_add_starProjection_orthogonal f⟩

private lemma hardyBasis_zero_ne_zero : (hardyBasis 0 : L2T) ≠ 0 := fun h0 ↦ by
  have h1 := hardyBasis.orthonormal.1 0
  rw [show (hardyBasis 0 : HardySpace) = 0 from Subtype.ext h0, norm_zero] at h1
  exact zero_ne_one h1

private lemma negativeHardyBasis_zero_ne_zero : (negativeHardyBasis 0 : L2T) ≠ 0 := fun h0 ↦ by
  have h1 := negativeHardyBasis.orthonormal.1 0
  rw [show (negativeHardyBasis 0 : ↥hardySubmoduleᗮ) = 0 from Subtype.ext h0, norm_zero] at h1
  exact zero_ne_one h1

private lemma ker_almostInvariantWithDefect_le_one_of_commutator
    {a b : LinfT} (T : L2T →L[ℂ] L2T) (η : LinfT)
    (hself : a = b → T = Lp.multiplicationOperator (E := ℂ) a)
    (hfin : ((T ∘L Lp.multiplicationOperator (E := ℂ) η -
      Lp.multiplicationOperator (E := ℂ) η ∘L T : L2T →L[ℂ] L2T) : L2T →ₗ[ℂ] L2T).HasFiniteRange)
    (hrank : a ≠ b → Module.finrank ℂ (LinearMap.range
      ((T ∘L Lp.multiplicationOperator (E := ℂ) η -
        Lp.multiplicationOperator (E := ℂ) η ∘L T : L2T →L[ℂ] L2T) : L2T →ₗ[ℂ] L2T)) = 1) :
    ∃ m : ℕ, m ≤ 1 ∧ IsAlmostInvariantWithDefect (Lp.multiplicationOperator (E := ℂ) η)
      (LinearMap.ker T.toLinearMap) m := by
  by_cases hab : a = b
  · refine ⟨0, Nat.zero_le 1, hself hab ▸ isAlmostInvariantWithDefect_ker_zero_of_commute ?_⟩
    rw [commute_iff_eq, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    exact ContinuousLinearMap.ext fun f ↦ by
      simp only [ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_apply]
      rw [lpSMul_lpSMul, lpSMul_lpSMul, mul_comm]
  · obtain ⟨m, hm_le, hm⟩ := exists_almostInvariantWithDefect_le_of_hasFiniteRange_commutator
      (Lp.multiplicationOperator (E := ℂ) η) T (hasFiniteRange_commutator_swap hfin)
    rw [range_commutator_swap, hrank hab] at hm_le
    exact ⟨m, hm_le, hm⟩

private lemma ne_of_isStandingPair_ker_pairedOp_ne_bot {a b : LinfT} (h : IsStandingPair a b)
    (hker : LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥) : a ≠ b := fun heq ↦ hker <|
  eq_bot_iff.mpr fun f hf ↦ by
    rw [heq, pairedOp_self, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      Lp.multiplicationOperator_apply] at hf
    exact Submodule.mem_bot ℂ |>.mpr
      (eq_zero_of_lpSMul_eq_zero_of_ae_ne_zero (isStandingPair_iff.mp h).2.1 hf)

/-! ### 1. Exact Invariance and Model-Space Invariance (Proposition 5.1 & Corollary 5.2) -/

section ExactInvariance

/-- Proposition 5.1 (commutation): if $a, \tilde a \in H^\infty(\mathbb{T})$ and
$b, \tilde b \in \overline{H^\infty(\mathbb{T})}$, then $S_{a,b}$ and $S_{\tilde a,\tilde b}$
commute. -/
theorem commute_pairedOp_of_mem
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ hardyMultiplierAlgebra) (ha' : a' ∈ hardyMultiplierAlgebra)
    (hb : b ∈ coanalyticMultiplierSubalgebra) (hb' : b' ∈ coanalyticMultiplierSubalgebra) :
    Commute (pairedOp a b) (pairedOp a' b') := by
  rw [commute_iff_eq, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← sub_eq_zero]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hcomm := congrArg (fun T : L2T →L[ℂ] L2T ↦ T f) (pairedOp_commutator a b a' b')
  simp only [sub_apply, ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_apply,
    starProj_lpSMul_starProjOrth_eq_zero hb', starProjOrth_lpSMul_starProj_eq_zero ha',
    starProj_lpSMul_starProjOrth_eq_zero hb, starProjOrth_lpSMul_starProj_eq_zero ha,
    sub_self, lpSMul_zero] at hcomm
  exact hcomm

/-- Proposition 5.1 (paired part): if $a, \tilde a \in H^\infty(\mathbb{T})$ and
$b, \tilde b \in \overline{H^\infty(\mathbb{T})}$, then $\ker S_{a,b}$ is invariant under
$S_{\tilde a,\tilde b}$. -/
theorem ker_pairedOp_mem_invtSubmodule_pairedOp
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ hardyMultiplierAlgebra) (ha' : a' ∈ hardyMultiplierAlgebra)
    (hb : b ∈ coanalyticMultiplierSubalgebra) (hb' : b' ∈ coanalyticMultiplierSubalgebra) :
    LinearMap.ker (pairedOp a b).toLinearMap ∈
      Module.End.invtSubmodule (pairedOp a' b').toLinearMap :=
  (isAlmostInvariantWithDefect_zero_iff (pairedOp a' b') _).mp
    (isAlmostInvariantWithDefect_ker_zero_of_commute
      (commute_pairedOp_of_mem ha ha' hb hb').symm)

/-- Proposition 5.1 (transposed commutation): if $a, \tilde a \in \overline{H^\infty(\mathbb{T})}$
and $b, \tilde b \in H^\infty(\mathbb{T})$, then $\Sigma_{a,b}$ and $\Sigma_{\tilde a,\tilde b}$
commute. -/
theorem commute_transposedPairedOp_of_mem
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ coanalyticMultiplierSubalgebra) (ha' : a' ∈ coanalyticMultiplierSubalgebra)
    (hb : b ∈ hardyMultiplierAlgebra) (hb' : b' ∈ hardyMultiplierAlgebra) :
    Commute (transposedPairedOp a b) (transposedPairedOp a' b') := by
  rw [commute_iff_eq, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← sub_eq_zero]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hcomm := congrArg (fun T : L2T →L[ℂ] L2T ↦ T f) (transposedPairedOp_commutator a b a' b')
  simp only [sub_apply, ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_apply,
    starProj_lpSMul_starProjOrth_eq_zero ha', starProjOrth_lpSMul_starProj_eq_zero hb',
    starProj_lpSMul_starProjOrth_eq_zero ha, starProjOrth_lpSMul_starProj_eq_zero hb,
    sub_self] at hcomm
  exact hcomm

/-- Proposition 5.1 (transposed part): if $a, \tilde a \in \overline{H^\infty(\mathbb{T})}$ and
$b, \tilde b \in H^\infty(\mathbb{T})$, then $\ker \Sigma_{a,b}$ is invariant under
$\Sigma_{\tilde a,\tilde b}$. -/
theorem ker_transposedPairedOp_mem_invtSubmodule_transposedPairedOp
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ coanalyticMultiplierSubalgebra) (ha' : a' ∈ coanalyticMultiplierSubalgebra)
    (hb : b ∈ hardyMultiplierAlgebra) (hb' : b' ∈ hardyMultiplierAlgebra) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ∈
      Module.End.invtSubmodule (transposedPairedOp a' b').toLinearMap :=
  (isAlmostInvariantWithDefect_zero_iff (transposedPairedOp a' b') _).mp
    (isAlmostInvariantWithDefect_ker_zero_of_commute
      (commute_transposedPairedOp_of_mem ha ha' hb hb').symm)

/-- Generalization of Corollary 5.2 to arbitrary $\theta \in H^\infty(\mathbb{T})$: the orthogonal
complement $(\mathrm{ran}(T_\theta))^\perp$ is invariant under $\Sigma_{\tilde a,\tilde b}$
for all $\tilde a \in \overline{H^\infty(\mathbb{T})}$ and
$\tilde b \in H^\infty(\mathbb{T})$. -/
theorem orthogonal_range_toeplitz_mem_invtSubmodule_transposedPairedOp_of_mem
    {θ a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : θ ∈ hardyMultiplierAlgebra)
    (ha' : a' ∈ coanalyticMultiplierSubalgebra) (hb' : b' ∈ hardyMultiplierAlgebra) :
    ((LinearMap.range (toeplitz θ).toLinearMap)ᗮ).map hardySubmodule.subtype ∈
      Module.End.invtSubmodule (transposedPairedOp a' b').toLinearMap := by
  rw [← ker_transposedPairedOp_star_one_eq_orthogonal_range_toeplitz]
  exact ker_transposedPairedOp_mem_invtSubmodule_transposedPairedOp
    ((mem_coanalyticMultiplierSubalgebra_iff_star (star θ)).mpr (by simpa using hθ)) ha'
    (one_mem hardyMultiplierAlgebra) hb'

/-- Corollary 5.2: model spaces $K_\theta = (\mathrm{ran}(T_\theta))^\perp$ (for $\theta$ inner)
are invariant subspaces for $\Sigma_{\tilde a,\tilde b}$ whenever
$\tilde a \in \overline{H^\infty(\mathbb{T})}$ and $\tilde b \in H^\infty(\mathbb{T})$. -/
theorem orthogonal_range_toeplitz_mem_invtSubmodule_transposedPairedOp
    {θ a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ)
    (ha' : a' ∈ coanalyticMultiplierSubalgebra) (hb' : b' ∈ hardyMultiplierAlgebra) :
    ((LinearMap.range (toeplitz θ).toLinearMap)ᗮ).map hardySubmodule.subtype ∈
      Module.End.invtSubmodule (transposedPairedOp a' b').toLinearMap :=
  orthogonal_range_toeplitz_mem_invtSubmodule_transposedPairedOp_of_mem
    hθ.mem_hardyMultiplierAlgebra ha' hb'

end ExactInvariance

/-! ### 2. Canonical Bridges for Definitions 5.3 and 5.7–5.11 -/

section CanonicalBridges

/-- Hilbert orthogonal characterization of Definition 5.3 (`IsAlmostInvariantWithDefect`): for a
closed subspace $M \subseteq E$ of a complex Hilbert space, almost $X$-invariance with defect $m$
is equivalent to admitting an $m$-dimensional orthogonal defect space $F \subseteq M^\perp$
($M \oplus F$) of minimal dimension among all finite-dimensional subspaces of $M^\perp$. -/
theorem isAlmostInvariantWithDefect_orthogonal_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (X : E →L[ℂ] E) {M : Submodule ℂ E} (hM : IsClosed (M : Set E)) (m : ℕ) :
    IsAlmostInvariantWithDefect X M m ↔
      ∃ F : Submodule ℂ E, FiniteDimensional ℂ F ∧ Module.finrank ℂ F = m ∧ F ≤ Mᗮ ∧
        (∀ x ∈ M, X x ∈ M ⊔ F) ∧
        ∀ F' : Submodule ℂ E, FiniteDimensional ℂ F' → F' ≤ Mᗮ →
          (∀ x ∈ M, X x ∈ M ⊔ F') → m ≤ Module.finrank ℂ F' := by
  have : CompleteSpace M := hM.completeSpace_coe
  constructor
  · intro h
    obtain ⟨F, hF_fin, hF_rank, hF_orth, -, hF_mem⟩ := h.exists_orthogonal hM
    exact ⟨F, hF_fin, hF_rank, hF_orth, hF_mem, fun F' hF' hF'_orth hF'_mem ↦
      h.finrank_le hF' (M.orthogonal_disjoint.mono_right hF'_orth) hF'_mem⟩
  · rintro ⟨F, hF_fin, hF_rank, hF_orth, hF_mem, hF_min⟩
    rw [isAlmostInvariantWithDefect_iff]
    refine ⟨F, hF_fin, hF_rank, M.orthogonal_disjoint.mono_right hF_orth, hF_mem,
      fun F' hF' _ hF'_mem ↦ ?_⟩
    have : FiniteDimensional ℂ F' := hF'
    let F₁ : Submodule ℂ E := F'.map (Mᗮ.starProjection : E →ₗ[ℂ] E)
    have hF₁_orth : F₁ ≤ Mᗮ := by
      rintro _ ⟨y, -, rfl⟩; exact Submodule.starProjection_apply_mem Mᗮ y
    have hF₁_mem : ∀ x ∈ M, X x ∈ M ⊔ F₁ := fun x hx ↦ by
      rcases Submodule.mem_sup.mp (hF'_mem x hx) with ⟨u, huM, v, hvF', huv⟩
      rw [show X x = (u + M.starProjection v) + Mᗮ.starProjection v by
        rw [← huv, add_assoc, Submodule.starProjection_orthogonal_val, add_sub_cancel]]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (M.add_mem huM (Submodule.starProjection_apply_mem M v)))
        (Submodule.mem_sup_right ⟨v, hvF', rfl⟩)
    exact (hF_min F₁ inferInstance hF₁_orth hF₁_mem).trans
      (Submodule.finrank_map_le (Mᗮ.starProjection : E →ₗ[ℂ] E) F')

/-- Bridge for Definition 5.9 (`IsNearlyMultiplierInvariant`): for $\eta \in L^\infty(\mathbb{T})$,
near $\eta$-invariance is equivalent to near $T_\eta$-invariance
($f \in M,\, \eta f \in H^2_+ \implies T_\eta f \in M$). -/
theorem isNearlyMultiplierInvariant_iff_toeplitz
    (M : Submodule ℂ HardySpace) (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsNearlyMultiplierInvariant M η ↔
      M ≠ ⊤ ∧ ∀ f ∈ M,
        η • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ∈ hardySubmodule →
        toeplitz η f ∈ M := by
  rw [isNearlyMultiplierInvariant_iff]
  refine and_congr Iff.rfl ⟨fun h f hf hηf ↦ h f hf (toeplitz η f) ?_, fun h f hf g hfg ↦ ?_⟩
  · have hcoe : (toeplitz η f : L2T) = η • (f : L2T) := by
      rw [coe_toeplitz_apply, Submodule.starProjection_eq_self_iff.mpr hηf]
    exact (Lp.coeFn_lpSMul (r := 2) η (f : L2T)).mono fun t ht ↦ by
      rw [hcoe, ht, Pi.smul_apply', smul_eq_mul]
  · have heq : η • (f : L2T) = (g : L2T) := Lp.ext <| by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) η (f : L2T), hfg] with t h1 h2
      rwa [h1, Pi.smul_apply', smul_eq_mul]
    have htoe : toeplitz η f = g := Subtype.ext <| by
      rw [coe_toeplitz_apply, heq, Submodule.starProjection_eq_self_iff.mpr g.2]
    exact htoe ▸ h f hf (heq ▸ g.2)

/-- Compressed-projection characterization of Definition 5.10 (`IsNearlyInvariantWrt`): for a closed
subspace $\mathcal{N} \subseteq \mathcal{H}$ of a complex Hilbert space, near $X$-invariance w.r.t.
$\mathcal{N}$ is equivalent to $M \subseteq \mathcal{N}$ and
$f \in M,\, X f \in \mathcal{N} \implies P_\mathcal{N} X f \in M$. -/
theorem isNearlyInvariantWrt_iff_compressed
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (X : E →L[ℂ] E) {M N : Submodule ℂ E} (hN : IsClosed (N : Set E)) :
    IsNearlyInvariantWrt X M N ↔
      M ≤ N ∧ ∀ x ∈ M, X x ∈ N → N.starProjection (X x) ∈ M := by
  have : CompleteSpace N := hN.completeSpace_coe
  exact isNearlyInvariantWrt_iff_starProjection X

/-- Equivalence between near $X$-invariance w.r.t. $\mathcal{N}$ and exact $X$-invariance when
$M \subseteq \mathcal{N}$ and $X(M) \subseteq \mathcal{N}$. -/
theorem isNearlyInvariantWrt_iff_of_mapsTo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X : E →L[ℂ] E) {M N : Submodule ℂ E} (hMN : M ≤ N) (hXN : ∀ x ∈ M, X x ∈ N) :
    IsNearlyInvariantWrt X M N ↔ M ∈ Module.End.invtSubmodule X.toLinearMap := by
  rw [isNearlyInvariantWrt_iff]
  exact ⟨fun ⟨_, h⟩ _ hx ↦ h _ hx (hXN _ hx), fun h ↦ ⟨hMN, fun _ hx _ ↦ h hx⟩⟩

/-- Defect-$m$ equivalence between near $X$-invariance w.r.t. $\mathcal{N}$ and almost invariance
when $M \subseteq \mathcal{N}$ and $X(M) \subseteq \mathcal{N}$. -/
theorem isNearlyInvariantWrtWithDefect_iff_of_mapsTo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X : E →L[ℂ] E) {M N : Submodule ℂ E} (hMN : M ≤ N) (hXN : ∀ x ∈ M, X x ∈ N) (m : ℕ) :
    IsNearlyInvariantWrtWithDefect X M N m ↔ IsAlmostInvariantWithDefect X M m :=
  (isNearlyInvariantWrtWithDefect_of_isAlmostInvariantWithDefect hMN hXN).symm

/-- Vanishing at the origin in $H^2_+$ is equivalent to belonging to $\ker H_{\bar z}$. -/
theorem diskFunction_zero_iff_mem_ker_hankel (f : HardySpace) :
    f.diskFunction 0 = 0 ↔
      f ∈ LinearMap.ker (hankel (fourierLp (T := 1) ∞ (-1))).toLinearMap := by
  rw [← fourierLp_neg_one_smul_mem_hardySubmodule_iff,
    ← starProjection_orthogonal_eq_zero_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ← Submodule.coe_eq_zero, coe_hankel_apply]
  have hsub : fourierLp (T := 1) ∞ (-1) • (f : L2T) -
      hardySubmodule.starProjection (fourierLp (T := 1) ∞ (-1) • (f : L2T)) =
      hardySubmoduleᗮ.starProjection (fourierLp (T := 1) ∞ (-1) • (f : L2T)) :=
    sub_eq_of_eq_add' (hardySubmodule.starProjection_add_starProjection_orthogonal _).symm
  rw [hsub]

/-- Vanishing at the origin in $H^2_+$ is equivalent to lying in the range of the forward shift
$S = T_z$. -/
theorem diskFunction_zero_iff_mem_range_hardyShift (f : HardySpace) :
    f.diskFunction 0 = 0 ↔ f ∈ LinearMap.range hardyShift.toLinearMap := by
  constructor
  · intro hf0
    obtain ⟨h, hh, -⟩ := exists_unique_hardyShift_sub_smul_eq_of_diskFunction_eq_zero f
      (Metric.mem_ball_self zero_lt_one) hf0
    rw [zero_smul, sub_zero] at hh
    exact ⟨h, hh⟩
  · rintro ⟨g, hg⟩
    rw [← hg]; change (hardyShift g).diskFunction 0 = 0
    rw [diskFunction_hardyShift g (by norm_num : ‖(0 : ℂ)‖ < 1), zero_mul]

/-- Submodule equality $z H^2_+ = \ker H_{\bar z}$ inside $H^2_+$. -/
theorem range_hardyShift_eq_ker_hankel_neg_one :
    LinearMap.range hardyShift.toLinearMap =
      LinearMap.ker (hankel (fourierLp (T := 1) ∞ (-1))).toLinearMap := by
  ext f
  rw [← diskFunction_zero_iff_mem_range_hardyShift, diskFunction_zero_iff_mem_ker_hankel]

/-- Characterization of $(z f_-)(\infty) = 0$ in $H^2_-$ as membership in $\ker \tilde H_z$. -/
theorem coanalyticEvalInfty_zero_iff_mem_ker_dualHankel (f : ↥hardySubmoduleᗮ) :
    coanalyticEvalInfty f = 0 ↔
      f ∈ LinearMap.ker (dualHankel (fourierLp (T := 1) ∞ 1)).toLinearMap := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← Submodule.coe_eq_zero,
    coe_dualHankel_apply]
  have hf_orth : hardySubmodule.starProjection (fourierLp (T := 1) ∞ 1 • (f : L2T)) =
      coanalyticEvalInfty f • (hardyBasis 0 : L2T) := by
    have h0 : (fourierLp (T := 1) ∞ 1 • (f : L2T) -
        coanalyticEvalInfty f • (hardyBasis 0 : L2T)) ∈ hardySubmoduleᗮ := by
      rw [mem_hardySubmodule_orthogonal_iff]; intro n
      rw [fourierCoeff_congr_ae (Lp.coeFn_sub _ _)]
      have hsub : fourierCoeff
          (((fourierLp (T := 1) ∞ 1 • (f : L2T) : L2T) : UnitAddCircle → ℂ) -
            ((coanalyticEvalInfty f • (hardyBasis 0 : L2T) : L2T) : UnitAddCircle → ℂ))
          (n : ℤ) =
          fourierCoeff ((fourierLp (T := 1) ∞ 1 • (f : L2T) : L2T) : UnitAddCircle → ℂ) n -
          fourierCoeff ((coanalyticEvalInfty f • (hardyBasis 0 : L2T) : L2T) :
            UnitAddCircle → ℂ) n := by
        rw [fourierCoeff, fourierCoeff, fourierCoeff]; simp_rw [Pi.sub_apply, smul_sub]
        exact integral_sub (((Lp.memLp _).integrable one_le_two).fourier_smul _)
          (((Lp.memLp _).integrable one_le_two).fourier_smul _)
      have hsc : fourierCoeff ((coanalyticEvalInfty f • (hardyBasis 0 : L2T) : L2T) :
            UnitAddCircle → ℂ) n =
          coanalyticEvalInfty f * fourierCoeff (hardyBasis 0 : L2T) n := by
        rw [fourierCoeff_congr_ae (Lp.coeFn_smul _ _), fourierCoeff, fourierCoeff]
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]; exact integral_const_mul _ _
      rw [hsub, fourierCoeff_fourierLp_smul, hsc, coanalyticEvalInfty_eq_fourierCoeff,
        show (hardyBasis 0 : L2T) = fourierLp (T := 1) 2 0 by
          simp [coe_hardyBasis, coe_fourierBasis],
        fourierCoeff_fourierLp]
      cases n with
      | zero => simp
      | succ k =>
        have hk := (mem_hardySubmodule_orthogonal_iff (f : L2T)).mp f.2 k
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero, sub_zero,
          show ((k + 1 : ℕ) : ℤ) - 1 = k by omega, hk]
    have hp := starProjection_eq_zero_iff.mpr h0
    rw [map_sub, sub_eq_zero] at hp
    rw [hp, Submodule.starProjection_eq_self_iff.mpr (hardySubmodule.smul_mem _ (hardyBasis 0).2)]
  rw [hf_orth]
  exact ⟨fun h ↦ by rw [h, zero_smul],
    fun h ↦ (smul_eq_zero.mp h).resolve_right hardyBasis_zero_ne_zero⟩

/-- Bridge for Definition 5.11: near backward-shift invariance of $M \subseteq H^2_+$ is
equivalent to $M \ne H^2_+$ together with $S^*(M \cap z H^2_+) \subseteq M$. -/
theorem isNearlyBackwardShiftInvariant_iff_forall_mem_range_hardyShift
    (M : Submodule ℂ HardySpace) :
    IsNearlyBackwardShiftInvariant M ↔
      M ≠ ⊤ ∧ ∀ f ∈ M ⊓ LinearMap.range hardyShift.toLinearMap,
        ContinuousLinearMap.adjoint hardyShift f ∈ M := by
  rw [isNearlyBackwardShiftInvariant_iff]
  refine and_congr Iff.rfl ⟨fun h f ⟨hfM, hfR⟩ ↦
      h f hfM ((diskFunction_zero_iff_mem_range_hardyShift f).mpr hfR),
    fun h f hfM hf0 ↦ h f ⟨hfM, (diskFunction_zero_iff_mem_range_hardyShift f).mp hf0⟩⟩

/-- When $M \cap z H^2_+ \ne \{0\}$, near backward-shift invariance implies that
$M \cap z H^2_+$ is $M$-stable for $S^*$ (`IsSubspaceStableIn`). -/
theorem isSubspaceStableIn_range_hardyShift_of_isNearlyBackwardShiftInvariant
    {M : Submodule ℂ HardySpace} (hM : IsNearlyBackwardShiftInvariant M)
    (hne : M ⊓ LinearMap.range hardyShift.toLinearMap ≠ ⊥) :
    IsSubspaceStableIn (ContinuousLinearMap.adjoint hardyShift)
      (M ⊓ LinearMap.range hardyShift.toLinearMap) M :=
  (isSubspaceStableIn_iff _ _ _).mpr ⟨hne, inf_le_left,
    ((isNearlyBackwardShiftInvariant_iff_forall_mem_range_hardyShift M).mp hM).2⟩

/-- When $M \ne H^2_+$ and $M \cap z H^2_+ \ne \{0\}$, near backward-shift invariance is
equivalent to $M$-stability of $M \cap z H^2_+$ for $S^*$. -/
theorem isNearlyBackwardShiftInvariant_iff_isSubspaceStableIn_of_ne_bot
    {M : Submodule ℂ HardySpace} (hM : M ≠ ⊤)
    (hne : M ⊓ LinearMap.range hardyShift.toLinearMap ≠ ⊥) :
    IsNearlyBackwardShiftInvariant M ↔
      IsSubspaceStableIn (ContinuousLinearMap.adjoint hardyShift)
        (M ⊓ LinearMap.range hardyShift.toLinearMap) M :=
  ⟨fun h ↦ isSubspaceStableIn_range_hardyShift_of_isNearlyBackwardShiftInvariant h hne,
    fun h ↦ (isNearlyBackwardShiftInvariant_iff_forall_mem_range_hardyShift M).mpr
      ⟨hM, ((isSubspaceStableIn_iff _ _ _).mp h).2.2⟩⟩

/-- For any nonzero $M \subseteq H^2_+$, $M$-stability of $M$ under $S^*$ is equivalent to exact
$S^*$-invariance of $M$. -/
theorem isSubspaceStableIn_self_iff_adjoint_hardyShift
    {M : Submodule ℂ HardySpace} (hM : M ≠ ⊥) :
    IsSubspaceStableIn (ContinuousLinearMap.adjoint hardyShift) M M ↔
      M ∈ Module.End.invtSubmodule (ContinuousLinearMap.adjoint hardyShift).toLinearMap :=
  ⟨fun h _ hx ↦ ((isSubspaceStableIn_iff _ _ _).mp h).2.2 _ hx,
    fun h ↦ isSubspaceStableIn_self hM h⟩

/-- Every Toeplitz kernel $\ker T_g$ with $g \ne 0$ is nearly backward-shift invariant. -/
theorem isNearlyBackwardShiftInvariant_ker_toeplitz
    {g : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hg : g ≠ 0) :
    IsNearlyBackwardShiftInvariant (LinearMap.ker (toeplitz g).toLinearMap) := by
  refine (isNearlyBackwardShiftInvariant_iff _).mpr ⟨fun htop ↦ hg ?_, fun f hf hf0 ↦ ?_⟩
  · have hT : toeplitz g = 0 := ContinuousLinearMap.ext fun x ↦
      LinearMap.mem_ker.mp (by rw [htop]; exact Submodule.mem_top)
    exact toeplitz_injective (hT.trans (map_zero toeplitz).symm)
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, toeplitz_apply_eq_zero_iff] at hf ⊢
    rw [coe_adjoint_hardyShift_eq_of_diskFunction_zero hf0, lpSMul_lpSMul,
      mul_comm g (fourierLp (T := 1) ∞ (-1)), ← lpSMul_lpSMul]
    rw [mem_hardySubmodule_orthogonal_iff]; intro n
    rw [fourierCoeff_fourierLp_smul]
    exact (mem_hardySubmodule_orthogonal_iff _).mp hf (n + 1)

/-- When $\ker T_g \cap \ker H_{\bar z} \ne \{0\}$, $\ker T_g \cap \ker H_{\bar z}$ is
$(\ker T_g)$-stable for $S^*$. -/
theorem isSubspaceStableIn_ker_toeplitz_inter_hankel_neg_one
    {g : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hg : g ≠ 0)
    (hne : LinearMap.ker (toeplitz g).toLinearMap ⊓
      LinearMap.ker (hankel (fourierLp (T := 1) ∞ (-1))).toLinearMap ≠ ⊥) :
    IsSubspaceStableIn (ContinuousLinearMap.adjoint hardyShift)
      (LinearMap.ker (toeplitz g).toLinearMap ⊓
        LinearMap.ker (hankel (fourierLp (T := 1) ∞ (-1))).toLinearMap)
      (LinearMap.ker (toeplitz g).toLinearMap) := by
  rw [← range_hardyShift_eq_ker_hankel_neg_one] at hne ⊢
  exact isSubspaceStableIn_range_hardyShift_of_isNearlyBackwardShiftInvariant
    (isNearlyBackwardShiftInvariant_ker_toeplitz hg) hne

end CanonicalBridges

/-! ### 3. Finite-Rank Commutator Defect Bounds and Shift Defect 1 (Props 5.4–5.5 & Cor 5.6) -/

section AlmostInvariantDefect

/-- Proposition 5.4: on a complex Hilbert space $E$, if $X T - T X$
has finite range with rank $r = \dim \mathrm{ran}(X T - T X)$, then $\ker T$ is almost invariant
for $X$ with minimal defect $m \le r$, realized by an orthogonal subspace
$F \subseteq (\ker T)^\perp$ of dimension $m$. -/
theorem ker_isAlmostInvariantWithDefect_le_of_hasFiniteRange_commutator
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (X T : E →L[ℂ] E) (hcomm : (X ∘L T - T ∘L X : E →ₗ[ℂ] E).HasFiniteRange) :
    ∃ (m : ℕ) (F : Submodule ℂ E),
      m ≤ Module.finrank ℂ (LinearMap.range (X ∘L T - T ∘L X : E →ₗ[ℂ] E)) ∧
      IsAlmostInvariantWithDefect X (LinearMap.ker (T : E →ₗ[ℂ] E)) m ∧
      FiniteDimensional ℂ F ∧ Module.finrank ℂ F = m ∧
      F ≤ (LinearMap.ker (T : E →ₗ[ℂ] E))ᗮ ∧
      Disjoint (LinearMap.ker (T : E →ₗ[ℂ] E)) F ∧
      ∀ f ∈ LinearMap.ker (T : E →ₗ[ℂ] E), X f ∈ LinearMap.ker (T : E →ₗ[ℂ] E) ⊔ F :=
  exists_orthogonal_almostInvariantWithDefect_le_of_hasFiniteRange_commutator X T hcomm

/-- Proposition 5.5 (paired part): if $a, \tilde a \in H^\infty + \mathcal{R}$ and
$b, \tilde b \in \overline{H^\infty} + \mathcal{R}$, then $\ker S_{a,b}$ is almost invariant
for $S_{\tilde a,\tilde b}$ with defect $m \le \mathrm{rank}[S_{a,b}, S_{\tilde a,\tilde b}]$. -/
theorem ker_pairedOp_almostInvariantWithDefect_le
    {a b a' b' ha ha' hb hb' ra ra' rb rb' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hha : ha ∈ hardyMultiplierAlgebra) (hha' : ha' ∈ hardyMultiplierAlgebra)
    (hhb : hb ∈ coanalyticMultiplierSubalgebra) (hhb' : hb' ∈ coanalyticMultiplierSubalgebra)
    (hra : ra ∈ circleRationalSubalgebra) (hra' : ra' ∈ circleRationalSubalgebra)
    (hrb : rb ∈ circleRationalSubalgebra) (hrb' : rb' ∈ circleRationalSubalgebra)
    (ha_eq : a = ha + ra) (ha'_eq : a' = ha' + ra')
    (hb_eq : b = hb + rb) (hb'_eq : b' = hb' + rb') :
    ∃ m : ℕ,
      m ≤ Module.finrank ℂ (LinearMap.range
        (pairedOp a b ∘L pairedOp a' b' - pairedOp a' b' ∘L pairedOp a b).toLinearMap) ∧
      IsAlmostInvariantWithDefect (pairedOp a' b')
        (LinearMap.ker (pairedOp a b).toLinearMap) m := by
  obtain ⟨m, hm_le, hm⟩ := exists_almostInvariantWithDefect_le_of_hasFiniteRange_commutator
    (pairedOp a' b') (pairedOp a b) (hasFiniteRange_commutator_swap
      (hasFiniteRange_pairedOp_commutator hha hha' hhb hhb' hra hra' hrb hrb'
        ha_eq ha'_eq hb_eq hb'_eq))
  rw [range_commutator_swap] at hm_le
  exact ⟨m, hm_le, hm⟩

/-- Proposition 5.5 (transposed part): if $a, \tilde a \in \overline{H^\infty} + \mathcal{R}$ and
$b, \tilde b \in H^\infty + \mathcal{R}$, then $\ker \Sigma_{a,b}$ is almost invariant for
$\Sigma_{\tilde a,\tilde b}$ with defect
$m \le \mathrm{rank}[\Sigma_{a,b}, \Sigma_{\tilde a,\tilde b}]$. -/
theorem ker_transposedPairedOp_almostInvariantWithDefect_le
    {a b a' b' ha ha' hb hb' ra ra' rb rb' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hha : ha ∈ coanalyticMultiplierSubalgebra) (hha' : ha' ∈ coanalyticMultiplierSubalgebra)
    (hhb : hb ∈ hardyMultiplierAlgebra) (hhb' : hb' ∈ hardyMultiplierAlgebra)
    (hra : ra ∈ circleRationalSubalgebra) (hra' : ra' ∈ circleRationalSubalgebra)
    (hrb : rb ∈ circleRationalSubalgebra) (hrb' : rb' ∈ circleRationalSubalgebra)
    (ha_eq : a = ha + ra) (ha'_eq : a' = ha' + ra')
    (hb_eq : b = hb + rb) (hb'_eq : b' = hb' + rb') :
    ∃ m : ℕ,
      m ≤ Module.finrank ℂ (LinearMap.range
        (transposedPairedOp a b ∘L transposedPairedOp a' b' -
          transposedPairedOp a' b' ∘L transposedPairedOp a b).toLinearMap) ∧
      IsAlmostInvariantWithDefect (transposedPairedOp a' b')
        (LinearMap.ker (transposedPairedOp a b).toLinearMap) m := by
  obtain ⟨m, hm_le, hm⟩ := exists_almostInvariantWithDefect_le_of_hasFiniteRange_commutator
    (transposedPairedOp a' b') (transposedPairedOp a b) (hasFiniteRange_commutator_swap
      (hasFiniteRange_transposedPairedOp_commutator hha hha' hhb hhb' hra hra' hrb hrb'
        ha_eq ha'_eq hb_eq hb'_eq))
  rw [range_commutator_swap] at hm_le
  exact ⟨m, hm_le, hm⟩

/-- Corollary 5.6 (unconditional bound for $\ker S_{a,b}$ and $M_z$): $\ker S_{a,b}$ is almost
invariant under $M_z$ with defect $m \le 1$. -/
theorem ker_pairedOp_almostInvariantWithDefect_le_one_fourierLp_one
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ∃ m : ℕ, m ≤ 1 ∧
      IsAlmostInvariantWithDefect (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1))
        (LinearMap.ker (pairedOp a b).toLinearMap) m :=
  ker_almostInvariantWithDefect_le_one_of_commutator (pairedOp a b) (fourierLp (T := 1) ∞ 1)
    (fun h ↦ by rw [h, pairedOp_self])
    (hasFiniteRange_pairedOp_commutator_rational a b (fourierLp_mem_circleRationalSubalgebra 1))
    (fun h ↦ finrank_range_pairedOp_commutator_fourierLp_one h)

/-- Corollary 5.6 (unconditional bound for $\ker S_{a,b}$ and $M_{\bar z}$): $\ker S_{a,b}$ is
almost invariant under $M_{\bar z}$ with defect $m \le 1$. -/
theorem ker_pairedOp_almostInvariantWithDefect_le_one_fourierLp_neg_one
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ∃ m : ℕ, m ≤ 1 ∧
      IsAlmostInvariantWithDefect
        (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)))
        (LinearMap.ker (pairedOp a b).toLinearMap) m :=
  ker_almostInvariantWithDefect_le_one_of_commutator (pairedOp a b) (fourierLp (T := 1) ∞ (-1))
    (fun h ↦ by rw [h, pairedOp_self])
    (hasFiniteRange_pairedOp_commutator_rational a b (fourierLp_mem_circleRationalSubalgebra (-1)))
    (fun h ↦ finrank_range_pairedOp_commutator_fourierLp_neg_one h)

/-- Corollary 5.6 (unconditional bound for $\ker \Sigma_{a,b}$ and $M_z$): $\ker \Sigma_{a,b}$
is almost invariant under $M_z$ with defect $m \le 1$. -/
theorem ker_transposedPairedOp_almostInvariantWithDefect_le_one_fourierLp_one
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ∃ m : ℕ, m ≤ 1 ∧
      IsAlmostInvariantWithDefect (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1))
        (LinearMap.ker (transposedPairedOp a b).toLinearMap) m :=
  ker_almostInvariantWithDefect_le_one_of_commutator (transposedPairedOp a b)
    (fourierLp (T := 1) ∞ 1) (fun h ↦ by rw [h, transposedPairedOp_self])
    (hasFiniteRange_transposedPairedOp_commutator_rational a b
      (fourierLp_mem_circleRationalSubalgebra 1))
    (fun h ↦ finrank_range_transposedPairedOp_commutator_fourierLp_one h)

/-- Corollary 5.6 (unconditional bound for $\ker \Sigma_{a,b}$ and $M_{\bar z}$):
$\ker \Sigma_{a,b}$ is almost invariant under $M_{\bar z}$ with defect $m \le 1$. -/
theorem ker_transposedPairedOp_almostInvariantWithDefect_le_one_fourierLp_neg_one
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ∃ m : ℕ, m ≤ 1 ∧
      IsAlmostInvariantWithDefect
        (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)))
        (LinearMap.ker (transposedPairedOp a b).toLinearMap) m :=
  ker_almostInvariantWithDefect_le_one_of_commutator (transposedPairedOp a b)
    (fourierLp (T := 1) ∞ (-1)) (fun h ↦ by rw [h, transposedPairedOp_self])
    (hasFiniteRange_transposedPairedOp_commutator_rational a b
      (fourierLp_mem_circleRationalSubalgebra (-1)))
    (fun h ↦ finrank_range_transposedPairedOp_commutator_fourierLp_neg_one h)

/-- Corollary 5.6 (exact defect $1$ for $\ker S_{a,b}$ and $M_z$): if $a \ne 0$ a.e., $a \ne b$,
and $\ker S_{a,b} \ne \{0\}$, then $\ker S_{a,b}$ is almost invariant under $M_z$ with exact
defect $1$. -/
theorem ker_pairedOp_almostInvariantWithDefect_one_fourierLp_one
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0) (hab : a ≠ b)
    (hker : LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥) :
    IsAlmostInvariantWithDefect (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1))
      (LinearMap.ker (pairedOp a b).toLinearMap) 1 := by
  obtain ⟨m, hm_le, hm⟩ := ker_pairedOp_almostInvariantWithDefect_le_one_fourierLp_one a b
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le with rfl | rfl
  · exfalso; rw [isAlmostInvariantWithDefect_zero_iff] at hm
    obtain ⟨f, hf_ker, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hnz : (a - b) • (hardyBasis 0 : L2T) ≠ 0 := smul_basis_ne_zero (sub_ne_zero.mpr hab)
      (basis0_ae_ne_zero 0 <| by
        simp only [coe_hardyBasis, coe_fourierBasis, Nat.cast_zero]; exact coeFn_fourierLp 2 0)
    have hf_hardy : f ∈ hardySubmodule :=
      mem_hardySubmodule_of_starProjOrth_neg_one_smul fun n ↦ by
        have hc := commutator_lpSMul_eq_zero_of_invt (pairedOp a b) _ hm
          (fourierLp_one_pow n ▸ mem_ker_of_invtSubmodule_lpSMul_pow hm hf_ker n)
        rw [pairedOp_commutator_fourierLp_one_apply] at hc
        have hc0 := (smul_eq_zero.mp hc).resolve_right hnz
        rwa [coanalyticEvalInfty_eq_fourierCoeff] at hc0
    have hf_ker' := mem_ker_pairedOp_iff.mp hf_ker
    rw [Submodule.starProjection_eq_self_iff.mpr hf_hardy,
      Submodule.starProjection_orthogonal_apply_eq_zero hf_hardy, lpSMul_zero,
      add_zero] at hf_ker'
    exact hf_ne (eq_zero_of_lpSMul_eq_zero_of_ae_ne_zero ha hf_ker')
  · exact hm

/-- Corollary 5.6 (exact defect $1$ for $\ker S_{a,b}$ and $M_{\bar z}$): if $b \ne 0$ a.e.,
$a \ne b$, and $\ker S_{a,b} \ne \{0\}$, then $\ker S_{a,b}$ is almost invariant under $M_{\bar z}$
with exact defect $1$. -/
theorem ker_pairedOp_almostInvariantWithDefect_one_fourierLp_neg_one
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) (hab : a ≠ b)
    (hker : LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥) :
    IsAlmostInvariantWithDefect
      (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)))
      (LinearMap.ker (pairedOp a b).toLinearMap) 1 := by
  obtain ⟨m, hm_le, hm⟩ := ker_pairedOp_almostInvariantWithDefect_le_one_fourierLp_neg_one a b
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le with rfl | rfl
  · exfalso; rw [isAlmostInvariantWithDefect_zero_iff] at hm
    obtain ⟨f, hf_ker, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hnz : (b - a) • (negativeHardyBasis 0 : L2T) ≠ 0 :=
      smul_basis_ne_zero (sub_ne_zero.mpr hab.symm) (basis0_ae_ne_zero (-1) (by
        simp only [coe_negativeHardyBasis, coe_fourierBasis, Nat.cast_zero, neg_zero, zero_sub]
        exact coeFn_fourierLp 2 (-1)))
    have hf_orth : f ∈ hardySubmoduleᗮ := mem_orthogonal_of_starProj_zero_neg_smul fun n ↦ by
      have hc := commutator_lpSMul_eq_zero_of_invt (pairedOp a b) _ hm
        (fourierLp_neg_one_pow n ▸ mem_ker_of_invtSubmodule_lpSMul_pow hm hf_ker n)
      rw [pairedOp_commutator_fourierLp_neg_one_apply] at hc
      have hc0 := (smul_eq_zero.mp hc).resolve_right hnz
      rwa [HardySpace.diskFunction_apply_zero] at hc0
    have hf_ker' := mem_ker_pairedOp_iff.mp hf_ker
    rw [starProjection_eq_zero_iff.mpr hf_orth, lpSMul_zero, zero_add,
      Submodule.starProjection_eq_self_iff.mpr hf_orth] at hf_ker'
    exact hf_ne (eq_zero_of_lpSMul_eq_zero_of_ae_ne_zero hb hf_ker')
  · exact hm

/-- Corollary 5.6 (exact defect $1$ for $\ker \Sigma_{a,b}$ and $M_z$): if $a \ne 0$ a.e. and
$\ker \Sigma_{a,b} \ne \{0\}$, then $\ker \Sigma_{a,b}$ is almost invariant under $M_z$ with exact
defect $1$. -/
theorem ker_transposedPairedOp_almostInvariantWithDefect_one_fourierLp_one
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    IsAlmostInvariantWithDefect (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1))
      (LinearMap.ker (transposedPairedOp a b).toLinearMap) 1 := by
  obtain ⟨m, hm_le, hm⟩ := ker_transposedPairedOp_almostInvariantWithDefect_le_one_fourierLp_one a b
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le with rfl | rfl
  · exfalso; rw [isAlmostInvariantWithDefect_zero_iff] at hm
    obtain ⟨f, hf_ker, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hsub : (a - b) • f ∈ hardySubmodule :=
      mem_hardySubmodule_of_starProjOrth_neg_one_smul fun n ↦ by
        have hc := commutator_lpSMul_eq_zero_of_invt (transposedPairedOp a b) _ hm
          (fourierLp_one_pow n ▸ mem_ker_of_invtSubmodule_lpSMul_pow hm hf_ker n)
        rw [transposedPairedOp_commutator_fourierLp_one_apply] at hc
        have hc0 := (smul_eq_zero.mp hc).resolve_right hardyBasis_zero_ne_zero
        rw [coanalyticEvalInfty_eq_fourierCoeff] at hc0
        rwa [lpSMul_lpSMul, mul_comm (a - b) (fourierLp (T := 1) ∞ (n : ℤ)),
          ← lpSMul_lpSMul] at hc0
    obtain ⟨hp, hq⟩ := mem_ker_transposedPairedOp_iff.mp hf_ker
    have ha_hardy : a • f ∈ hardySubmodule :=
      (by rw [sub_lpSMul, sub_add_cancel] : (a - b) • f + b • f = a • f) ▸
        hardySubmodule.add_mem hsub (starProjection_orthogonal_eq_zero_iff.mp hq)
    exact hf_ne (eq_zero_of_lpSMul_eq_zero_of_ae_ne_zero ha
      (eq_zero_of_mem_hardy_and_orth ha_hardy (starProjection_eq_zero_iff.mp hp)))
  · exact hm

/-- Corollary 5.6 (exact defect $1$ for $\ker \Sigma_{a,b}$ and $M_{\bar z}$): if $b \ne 0$ a.e.
and $\ker \Sigma_{a,b} \ne \{0\}$, then $\ker \Sigma_{a,b}$ is almost invariant under
$M_{\bar z}$ with exact defect $1$. -/
theorem ker_transposedPairedOp_almostInvariantWithDefect_one_fourierLp_neg_one
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    IsAlmostInvariantWithDefect
      (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)))
      (LinearMap.ker (transposedPairedOp a b).toLinearMap) 1 := by
  obtain ⟨m, hm_le, hm⟩ :=
    ker_transposedPairedOp_almostInvariantWithDefect_le_one_fourierLp_neg_one a b
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le with rfl | rfl
  · exfalso; rw [isAlmostInvariantWithDefect_zero_iff] at hm
    obtain ⟨f, hf_ker, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hsub : (a - b) • f ∈ hardySubmoduleᗮ :=
      mem_orthogonal_of_starProj_zero_neg_smul fun n ↦ by
        have hc := commutator_lpSMul_eq_zero_of_invt (transposedPairedOp a b) _ hm
          (fourierLp_neg_one_pow n ▸ mem_ker_of_invtSubmodule_lpSMul_pow hm hf_ker n)
        rw [transposedPairedOp_commutator_fourierLp_neg_one_apply] at hc
        have hc0 := neg_eq_zero.mp ((smul_eq_zero.mp hc).resolve_right
          negativeHardyBasis_zero_ne_zero)
        rw [HardySpace.diskFunction_apply_zero] at hc0
        rwa [lpSMul_lpSMul, mul_comm (a - b) (fourierLp (T := 1) ∞ (-(n : ℤ))),
          ← lpSMul_lpSMul] at hc0
    obtain ⟨hp, hq⟩ := mem_ker_transposedPairedOp_iff.mp hf_ker
    have hb_orth : b • f ∈ hardySubmoduleᗮ :=
      (by rw [sub_lpSMul, sub_sub_cancel] : a • f - (a - b) • f = b • f) ▸
        hardySubmoduleᗮ.sub_mem (starProjection_eq_zero_iff.mp hp) hsub
    exact hf_ne (eq_zero_of_lpSMul_eq_zero_of_ae_ne_zero hb
      (eq_zero_of_mem_hardy_and_orth (starProjection_orthogonal_eq_zero_iff.mp hq) hb_orth))
  · exact hm

/-- Under `IsStandingPair a b` and $\ker S_{a,b} \ne \{0\}$, $\ker S_{a,b}$ is almost invariant
under $M_z$ with exact defect $1$. -/
theorem ker_pairedOp_almostInvariantWithDefect_one_fourierLp_one_of_isStandingPair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsStandingPair a b)
    (hker : LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥) :
    IsAlmostInvariantWithDefect (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1))
      (LinearMap.ker (pairedOp a b).toLinearMap) 1 :=
  ker_pairedOp_almostInvariantWithDefect_one_fourierLp_one (isStandingPair_iff.mp h).1
    (ne_of_isStandingPair_ker_pairedOp_ne_bot h hker) hker

/-- Under `IsStandingPair a b` and $\ker S_{a,b} \ne \{0\}$, $\ker S_{a,b}$ is almost invariant
under $M_{\bar z}$ with exact defect $1$. -/
theorem ker_pairedOp_almostInvariantWithDefect_one_fourierLp_neg_one_of_isStandingPair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsStandingPair a b)
    (hker : LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥) :
    IsAlmostInvariantWithDefect
      (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)))
      (LinearMap.ker (pairedOp a b).toLinearMap) 1 :=
  ker_pairedOp_almostInvariantWithDefect_one_fourierLp_neg_one (isStandingPair_iff.mp h).2.1
    (ne_of_isStandingPair_ker_pairedOp_ne_bot h hker) hker

/-- Specialization of `ker_pairedOp_almostInvariantWithDefect_one_fourierLp_one` to
`IsNondegeneratePair`. -/
theorem ker_pairedOp_almostInvariantWithDefect_one_fourierLp_one_of_isNondegeneratePair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsNondegeneratePair a b)
    (hker : LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥) :
    IsAlmostInvariantWithDefect (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1))
      (LinearMap.ker (pairedOp a b).toLinearMap) 1 :=
  ker_pairedOp_almostInvariantWithDefect_one_fourierLp_one_of_isStandingPair
    (isNondegeneratePair_iff.mp h).1 hker

/-- Specialization of `ker_pairedOp_almostInvariantWithDefect_one_fourierLp_neg_one` to
`IsNondegeneratePair`. -/
theorem ker_pairedOp_almostInvariantWithDefect_one_fourierLp_neg_one_of_isNondegeneratePair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsNondegeneratePair a b)
    (hker : LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥) :
    IsAlmostInvariantWithDefect
      (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)))
      (LinearMap.ker (pairedOp a b).toLinearMap) 1 :=
  ker_pairedOp_almostInvariantWithDefect_one_fourierLp_neg_one_of_isStandingPair
    (isNondegeneratePair_iff.mp h).1 hker

/-- Under `IsStandingPair a b` and $\ker \Sigma_{a,b} \ne \{0\}$, $\ker \Sigma_{a,b}$ is almost
invariant under $M_z$ with exact defect $1$. -/
theorem ker_transposedPairedOp_almostInvariantWithDefect_one_fourierLp_one_of_isStandingPair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsStandingPair a b)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    IsAlmostInvariantWithDefect (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1))
      (LinearMap.ker (transposedPairedOp a b).toLinearMap) 1 :=
  ker_transposedPairedOp_almostInvariantWithDefect_one_fourierLp_one
    (isStandingPair_iff.mp h).1 hker

/-- Under `IsStandingPair a b` and $\ker \Sigma_{a,b} \ne \{0\}$, $\ker \Sigma_{a,b}$ is almost
invariant under $M_{\bar z}$ with exact defect $1$. -/
theorem ker_transposedPairedOp_almostInvariantWithDefect_one_fourierLp_neg_one_of_isStandingPair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsStandingPair a b)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    IsAlmostInvariantWithDefect
      (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)))
      (LinearMap.ker (transposedPairedOp a b).toLinearMap) 1 :=
  ker_transposedPairedOp_almostInvariantWithDefect_one_fourierLp_neg_one
    (isStandingPair_iff.mp h).2.1 hker

/-- Specialization of `ker_transposedPairedOp_almostInvariantWithDefect_one_fourierLp_one` to
`IsNondegeneratePair`. -/
theorem ker_transposedPairedOp_almostInvariantWithDefect_one_fourierLp_one_of_isNondegeneratePair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsNondegeneratePair a b)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    IsAlmostInvariantWithDefect (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1))
      (LinearMap.ker (transposedPairedOp a b).toLinearMap) 1 :=
  ker_transposedPairedOp_almostInvariantWithDefect_one_fourierLp_one_of_isStandingPair
    (isNondegeneratePair_iff.mp h).1 hker

/-- Specialization of `ker_transposedPairedOp_almostInvariantWithDefect_one_fourierLp_neg_one` to
`IsNondegeneratePair`. -/
theorem
    ker_transposedPairedOp_almostInvariantWithDefect_one_fourierLp_neg_one_of_isNondegeneratePair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsNondegeneratePair a b)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    IsAlmostInvariantWithDefect
      (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)))
      (LinearMap.ker (transposedPairedOp a b).toLinearMap) 1 :=
  ker_transposedPairedOp_almostInvariantWithDefect_one_fourierLp_neg_one_of_isStandingPair
    (isNondegeneratePair_iff.mp h).1 hker

/-- Errata counterexample for Corollary 5.6 (`main.tex:1051-1054`): for the nondegenerate pair
$(a, b) = (z, 1)$, both $\ker S_{a,b} = \{0\}$ and $\ker \Sigma_{a,b} = \{0\}$, so their minimal
almost-invariance defects under $M_z$ and $M_{\bar z}$ are $0$, not $1$. -/
theorem errata_cor_5_6_counterexample :
    let a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := fourierLp (T := 1) ∞ 1
    let b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := 1
    let Mz := Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1)
    let Mzbar := Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1))
    IsNondegeneratePair a b ∧
      LinearMap.ker (pairedOp a b).toLinearMap = ⊥ ∧
      LinearMap.ker (transposedPairedOp a b).toLinearMap = ⊥ ∧
      IsAlmostInvariantWithDefect Mz (LinearMap.ker (pairedOp a b).toLinearMap) 0 ∧
      IsAlmostInvariantWithDefect Mzbar (LinearMap.ker (pairedOp a b).toLinearMap) 0 ∧
      IsAlmostInvariantWithDefect Mz (LinearMap.ker (transposedPairedOp a b).toLinearMap) 0 ∧
      IsAlmostInvariantWithDefect Mzbar (LinearMap.ker (transposedPairedOp a b).toLinearMap) 0 ∧
      ¬ IsAlmostInvariantWithDefect Mz (LinearMap.ker (pairedOp a b).toLinearMap) 1 ∧
      ¬ IsAlmostInvariantWithDefect Mzbar (LinearMap.ker (pairedOp a b).toLinearMap) 1 ∧
      ¬ IsAlmostInvariantWithDefect Mz (LinearMap.ker (transposedPairedOp a b).toLinearMap) 1 ∧
      ¬ IsAlmostInvariantWithDefect Mzbar (LinearMap.ker (transposedPairedOp a b).toLinearMap) 1 :=
  by
    intro a b Mz Mzbar
    have hnd : IsNondegeneratePair a b := isNondegeneratePair_fourierLp_one (Or.inr zero_lt_one)
    have ha_ne : ∀ᵐ t ∂μT, a t ≠ 0 := (isStandingPair_iff.mp (isNondegeneratePair_iff.mp hnd).1).1
    have hker_p : LinearMap.ker (pairedOp a b).toLinearMap = ⊥ := by
      rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_bot ℂ]
      have hker := mem_ker_pairedOp_iff.mp hf
      rw [show b = 1 from rfl, one_lpSMul] at hker
      have hzp : a • hardySubmodule.starProjection f ∈ hardySubmodule := by
        have hcoe := coe_hardyShift_apply
          ⟨hardySubmodule.starProjection f, Submodule.starProjection_apply_mem _ f⟩
        change (hardyShift _ : L2T) = a • hardySubmodule.starProjection f at hcoe
        rw [← hcoe]; exact (hardyShift _).2
      have hp0 := eq_zero_of_mem_hardy_and_orth hzp ((eq_neg_of_add_eq_zero_left hker).symm ▸
        hardySubmoduleᗮ.neg_mem (Submodule.starProjection_apply_mem _ f))
      have hp' := eq_zero_of_lpSMul_eq_zero_of_ae_ne_zero ha_ne hp0
      have hq' : hardySubmoduleᗮ.starProjection f = 0 := by rwa [hp0, zero_add] at hker
      rw [← hardySubmodule.starProjection_add_starProjection_orthogonal f, hp', hq', add_zero]
    have hker_t : LinearMap.ker (transposedPairedOp a b).toLinearMap = ⊥ := by
      rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_bot ℂ]
      obtain ⟨hp, hq⟩ := mem_ker_transposedPairedOp_iff.mp hf
      rw [show b = 1 from rfl, one_lpSMul, starProjection_orthogonal_eq_zero_iff] at hq
      have hzf : a • f ∈ hardySubmodule := by
        have hcoe := coe_hardyShift_apply ⟨f, hq⟩
        change (hardyShift ⟨f, hq⟩ : L2T) = a • f at hcoe
        rw [← hcoe]; exact (hardyShift ⟨f, hq⟩).2
      rw [Submodule.starProjection_eq_self_iff.mpr hzf] at hp
      exact eq_zero_of_lpSMul_eq_zero_of_ae_ne_zero ha_ne hp
    have hbot : ∀ {K : Submodule ℂ L2T}, K = ⊥ → ∀ X,
        IsAlmostInvariantWithDefect X K 0 ∧ ¬ IsAlmostInvariantWithDefect X K 1 :=
      fun hK X ↦ let h0 := hK ▸ isAlmostInvariantWithDefect_bot X
        ⟨h0, fun h1 ↦ Nat.zero_ne_one (h0.unique h1)⟩
    exact ⟨hnd, hker_p, hker_t, (hbot hker_p Mz).1, (hbot hker_p Mzbar).1, (hbot hker_t Mz).1,
      (hbot hker_t Mzbar).1, (hbot hker_p Mz).2, (hbot hker_p Mzbar).2, (hbot hker_t Mz).2,
      (hbot hker_t Mzbar).2⟩

end AlmostInvariantDefect

/-! ### 4. $\mathcal{N}$-Stability and Nonvanishing Evaluations (Prop 5.12 & Cor 5.13) -/

section StabilityAndNonvanishing

/-- Proposition 5.12 (i) (elementwise form): for all $a, b, \eta \in L^\infty(\mathbb{T})$,
if $f \in \ker S_{a,b}$, $H_\eta f_+ = 0$, and $\tilde H_\eta f_- = 0$, then
$\eta f \in \ker S_{a,b}$. -/
theorem mem_ker_pairedOp_smul_of_mem_ker_hankel
    (a b η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (hf : f ∈ LinearMap.ker (pairedOp a b).toLinearMap)
    (hh : hankel η ⟨hardySubmodule.starProjection f, Submodule.starProjection_apply_mem _ f⟩ = 0)
    (hdh : dualHankel η
      ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩ = 0) :
    η • f ∈ LinearMap.ker (pairedOp a b).toLinearMap := by
  have hcomm := congrArg (fun T : L2T →L[ℂ] L2T ↦ T f) (pairedOp_commutator a b η η)
  simp only [pairedOp_self, sub_self, Lp.multiplicationOperator_zero, ContinuousLinearMap.zero_comp,
    sub_zero, sub_apply, ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_apply,
    starProj_lpSMul_of_dualHankel_eq_zero hdh, starProjOrth_lpSMul_of_hankel_eq_zero hh,
    lpSMul_zero, sub_eq_zero] at hcomm
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf ⊢; rw [hcomm, hf, lpSMul_zero]

/-- Proposition 5.12 (i) (stability form): whenever
$A := \ker S_{a,b} \cap (\ker H_\eta \oplus \ker \tilde H_\eta) \ne \{0\}$, $A$ is
$(\ker S_{a,b})$-stable for $M_\eta$. -/
theorem isSubspaceStableIn_ker_pairedOp_inter_hankel
    (a b η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hne : LinearMap.ker (pairedOp a b).toLinearMap ⊓
      ((LinearMap.ker (hankel η).toLinearMap).map hardySubmodule.subtypeL.toLinearMap ⊔
        (LinearMap.ker (dualHankel η).toLinearMap).map hardySubmoduleᗮ.subtypeL.toLinearMap) ≠
        ⊥) :
    IsSubspaceStableIn (Lp.multiplicationOperator (E := ℂ) η)
      (LinearMap.ker (pairedOp a b).toLinearMap ⊓
        ((LinearMap.ker (hankel η).toLinearMap).map hardySubmodule.subtypeL.toLinearMap ⊔
          (LinearMap.ker (dualHankel η).toLinearMap).map hardySubmoduleᗮ.subtypeL.toLinearMap))
      (LinearMap.ker (pairedOp a b).toLinearMap) := by
  refine (isSubspaceStableIn_iff _ _ _).mpr ⟨hne, inf_le_left, fun f ⟨hf_ker, hf_sup⟩ ↦ ?_⟩
  obtain ⟨hh, hdh⟩ := hankel_eq_zero_of_mem_sup hf_sup
  rw [Lp.multiplicationOperator_apply]
  exact mem_ker_pairedOp_smul_of_mem_ker_hankel a b η hf_ker hh hdh

/-- When $a - b \ne 0$ a.e., $\ker S_{a,b} \cap (\ker H_\eta \oplus \ker \tilde H_\eta)$
coincides with $\ker S_{a,b} \cap \ker [M_\eta, S_{a,b}]$. -/
theorem ker_pairedOp_inter_hankel_eq_ker_inf_commutator
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)
    (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    LinearMap.ker (pairedOp a b).toLinearMap ⊓
      ((LinearMap.ker (hankel η).toLinearMap).map hardySubmodule.subtypeL.toLinearMap ⊔
        (LinearMap.ker (dualHankel η).toLinearMap).map hardySubmoduleᗮ.subtypeL.toLinearMap) =
      LinearMap.ker (pairedOp a b).toLinearMap ⊓
        LinearMap.ker (Lp.multiplicationOperator (E := ℂ) η ∘L pairedOp a b -
          pairedOp a b ∘L Lp.multiplicationOperator (E := ℂ) η).toLinearMap := by
  rw [← ker_pairedOp_commutator_eq_sup hab η]
  congr 1; ext f
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, sub_eq_zero]
  exact eq_comm

/-- When $a - b \ne 0$ a.e. and
$\ker S_{a,b} \cap (\ker H_\eta \oplus \ker \tilde H_\eta) \ne \{0\}$,
commutator stability (`isSubspaceStableIn_ker_commute`) specializes to Proposition 5.12 (i). -/
theorem isSubspaceStableIn_ker_pairedOp_commute_of_ae_ne
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)
    (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hne : LinearMap.ker (pairedOp a b).toLinearMap ⊓
      ((LinearMap.ker (hankel η).toLinearMap).map hardySubmodule.subtypeL.toLinearMap ⊔
        (LinearMap.ker (dualHankel η).toLinearMap).map hardySubmoduleᗮ.subtypeL.toLinearMap) ≠
        ⊥) :
    IsSubspaceStableIn (Lp.multiplicationOperator (E := ℂ) η)
      (LinearMap.ker (pairedOp a b).toLinearMap ⊓
        LinearMap.ker (Lp.multiplicationOperator (E := ℂ) η ∘L pairedOp a b -
          pairedOp a b ∘L Lp.multiplicationOperator (E := ℂ) η).toLinearMap)
      (LinearMap.ker (pairedOp a b).toLinearMap) := by
  apply isSubspaceStableIn_ker_commute
  rw [← ContinuousLinearMap.toLinearMap_sub]
  rwa [← ker_pairedOp_inter_hankel_eq_ker_inf_commutator hab η]

/-- Proposition 5.12 (ii) (elementwise form): for all $a, b, \eta \in L^\infty(\mathbb{T})$,
if $f \in \ker \Sigma_{a,b}$ and $(a - b) f \in \ker H_\eta \oplus \ker \tilde H_\eta$, then
$\eta f \in \ker \Sigma_{a,b}$. -/
theorem mem_ker_transposedPairedOp_smul_of_sub_smul_mem
    (a b η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (hf : f ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap)
    (hsub : (a - b) • f ∈
      (LinearMap.ker (hankel η).toLinearMap).map hardySubmodule.subtypeL.toLinearMap ⊔
        (LinearMap.ker (dualHankel η).toLinearMap).map hardySubmoduleᗮ.subtypeL.toLinearMap) :
    η • f ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap := by
  obtain ⟨hh, hdh⟩ := hankel_eq_zero_of_mem_sup hsub
  have hcomm := congrArg (fun T : L2T →L[ℂ] L2T ↦ T f) (transposedPairedOp_commutator a b η η)
  simp only [transposedPairedOp_self, sub_self, Lp.multiplicationOperator_zero,
    ContinuousLinearMap.comp_zero, sub_zero, sub_apply, ContinuousLinearMap.comp_apply,
    Lp.multiplicationOperator_apply, starProj_lpSMul_of_dualHankel_eq_zero hdh,
    starProjOrth_lpSMul_of_hankel_eq_zero hh, sub_eq_zero] at hcomm
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf ⊢; rw [hcomm, hf, lpSMul_zero]

/-- Proposition 5.12 (ii) (stability form): whenever
$A := \{f \in \ker \Sigma_{a,b} : (a - b) f \in \ker H_\eta \oplus \ker \tilde H_\eta\} \ne \{0\}$,
$A$ is $(\ker \Sigma_{a,b})$-stable for $M_\eta$. -/
theorem isSubspaceStableIn_ker_transposedPairedOp_inter_hankel
    (a b η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hne : LinearMap.ker (transposedPairedOp a b).toLinearMap ⊓
      (((LinearMap.ker (hankel η).toLinearMap).map hardySubmodule.subtypeL.toLinearMap ⊔
          (LinearMap.ker (dualHankel η).toLinearMap).map hardySubmoduleᗮ.subtypeL.toLinearMap).comap
        (Lp.multiplicationOperator (E := ℂ) (a - b)).toLinearMap) ≠ ⊥) :
    IsSubspaceStableIn (Lp.multiplicationOperator (E := ℂ) η)
      (LinearMap.ker (transposedPairedOp a b).toLinearMap ⊓
        (((LinearMap.ker (hankel η).toLinearMap).map hardySubmodule.subtypeL.toLinearMap ⊔
            (LinearMap.ker (dualHankel η).toLinearMap).map
              hardySubmoduleᗮ.subtypeL.toLinearMap).comap
          (Lp.multiplicationOperator (E := ℂ) (a - b)).toLinearMap))
      (LinearMap.ker (transposedPairedOp a b).toLinearMap) := by
  refine (isSubspaceStableIn_iff _ _ _).mpr ⟨hne, inf_le_left, fun f ⟨hf_ker, hf_comap⟩ ↦ ?_⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    Lp.multiplicationOperator_apply] at hf_comap
  rw [Lp.multiplicationOperator_apply]
  exact mem_ker_transposedPairedOp_smul_of_sub_smul_mem a b η hf_ker hf_comap

/-- When $a - b \ne 0$ a.e., the transposed stability subspace coincides with
$\ker \Sigma_{a,b} \cap \ker [M_\eta, \Sigma_{a,b}]$. -/
theorem ker_transposedPairedOp_inter_hankel_eq_ker_inf_commutator
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)
    (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ⊓
      (((LinearMap.ker (hankel η).toLinearMap).map hardySubmodule.subtypeL.toLinearMap ⊔
          (LinearMap.ker (dualHankel η).toLinearMap).map hardySubmoduleᗮ.subtypeL.toLinearMap).comap
        (Lp.multiplicationOperator (E := ℂ) (a - b)).toLinearMap) =
      LinearMap.ker (transposedPairedOp a b).toLinearMap ⊓
        LinearMap.ker (Lp.multiplicationOperator (E := ℂ) η ∘L transposedPairedOp a b -
          transposedPairedOp a b ∘L Lp.multiplicationOperator (E := ℂ) η).toLinearMap := by
  rw [← ker_transposedPairedOp_commutator_eq_comap hab η]
  congr 1; ext f
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, sub_eq_zero]
  exact eq_comm

/-- When $a - b \ne 0$ a.e. and the transposed stability subspace is nonzero, commutator stability
(`isSubspaceStableIn_ker_commute`) specializes directly to Proposition 5.12 (ii). -/
theorem isSubspaceStableIn_ker_transposedPairedOp_commute_of_ae_ne
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)
    (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hne : LinearMap.ker (transposedPairedOp a b).toLinearMap ⊓
      (((LinearMap.ker (hankel η).toLinearMap).map hardySubmodule.subtypeL.toLinearMap ⊔
          (LinearMap.ker (dualHankel η).toLinearMap).map hardySubmoduleᗮ.subtypeL.toLinearMap).comap
        (Lp.multiplicationOperator (E := ℂ) (a - b)).toLinearMap) ≠ ⊥) :
    IsSubspaceStableIn (Lp.multiplicationOperator (E := ℂ) η)
      (LinearMap.ker (transposedPairedOp a b).toLinearMap ⊓
        LinearMap.ker (Lp.multiplicationOperator (E := ℂ) η ∘L transposedPairedOp a b -
          transposedPairedOp a b ∘L Lp.multiplicationOperator (E := ℂ) η).toLinearMap)
      (LinearMap.ker (transposedPairedOp a b).toLinearMap) := by
  apply isSubspaceStableIn_ker_commute
  rw [← ContinuousLinearMap.toLinearMap_sub]
  rwa [← ker_transposedPairedOp_inter_hankel_eq_ker_inf_commutator hab η]

/-- Corollary 5.13 (i), invariance step: if $f \in \ker S_{a,b}$ and $f_+ \in \ker H_{\bar z}$,
then $\bar z f \in \ker S_{a,b}$. -/
theorem fourierLp_neg_one_smul_mem_ker_pairedOp
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (hf : f ∈ LinearMap.ker (pairedOp a b).toLinearMap)
    (hh : ⟨hardySubmodule.starProjection f, Submodule.starProjection_apply_mem _ f⟩ ∈
      LinearMap.ker (hankel (fourierLp (T := 1) ∞ (-1))).toLinearMap) :
    fourierLp (T := 1) ∞ (-1) • f ∈ LinearMap.ker (pairedOp a b).toLinearMap := by
  have hdh0 : dualHankel (fourierLp (T := 1) ∞ (-1)) = 0 :=
    (dualHankel_eq_zero_iff_star_mem_hardyMultiplierAlgebra _).mpr
      ((mem_coanalyticMultiplierSubalgebra_iff_star _).mp
        ((fourierLp_mem_coanalyticMultiplierSubalgebra_iff (-1)).mpr (by omega)))
  exact mem_ker_pairedOp_smul_of_mem_ker_hankel a b (fourierLp (T := 1) ∞ (-1)) hf
    (LinearMap.mem_ker.mp hh) (by rw [hdh0, zero_apply])

/-- Corollary 5.13 (i), nonvanishing evaluation at $0$: when $b \ne 0$ a.e. and
$\ker S_{a,b} \ne \{0\}$, there exists $f \in \ker S_{a,b}$ with $f_+(0) \ne 0$. -/
theorem exists_diskFunction_zero_ne_zero_of_ker_pairedOp_ne_bot
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hker : LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥) :
    ∃ f ∈ LinearMap.ker (pairedOp a b).toLinearMap,
      HardySpace.diskFunction ⟨hardySubmodule.starProjection f,
        Submodule.starProjection_apply_mem _ f⟩ 0 ≠ 0 := by
  by_contra h; push Not at h
  obtain ⟨f, hf_ker, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hshift_ker : ∀ n : ℕ, fourierLp (T := 1) ∞ (-(n : ℤ)) • f ∈
      LinearMap.ker (pairedOp a b).toLinearMap := by
    intro n; induction n with
    | zero => rw [Nat.cast_zero, neg_zero, fourierLp_zero_eq_one, one_lpSMul]; exact hf_ker
    | succ k ih =>
      have hsm := fourierLp_neg_one_smul_mem_ker_pairedOp a b ih
        ((diskFunction_zero_iff_mem_ker_hankel _).mp (h _ ih))
      rwa [lpSMul_lpSMul, fourierLp_mul_fourierLp,
        show (-1 : ℤ) + -(k : ℤ) = -((k + 1 : ℕ) : ℤ) by omega] at hsm
  have hf_orth : f ∈ hardySubmoduleᗮ := mem_orthogonal_of_starProj_zero_neg_smul fun n ↦ by
    simpa only [HardySpace.diskFunction_apply_zero] using h _ (hshift_ker n)
  have hf_ker' := mem_ker_pairedOp_iff.mp hf_ker
  rw [starProjection_eq_zero_iff.mpr hf_orth, lpSMul_zero, zero_add,
    Submodule.starProjection_eq_self_iff.mpr hf_orth] at hf_ker'
  exact hf_ne (eq_zero_of_lpSMul_eq_zero_of_ae_ne_zero hb hf_ker')

/-- Specialization of Corollary 5.13 (i) to standing symbol pairs: every nonzero paired kernel
under `IsStandingPair a b` contains $f$ with $f_+(0) \ne 0$. -/
theorem exists_diskFunction_zero_ne_zero_of_ker_pairedOp_ne_bot_of_isStandingPair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsStandingPair a b)
    (hker : LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥) :
    ∃ f ∈ LinearMap.ker (pairedOp a b).toLinearMap,
      HardySpace.diskFunction ⟨hardySubmodule.starProjection f,
        Submodule.starProjection_apply_mem _ f⟩ 0 ≠ 0 :=
  exists_diskFunction_zero_ne_zero_of_ker_pairedOp_ne_bot (isStandingPair_iff.mp h).2.1 hker

/-- Corollary 5.13 (ii), invariance step: if $f \in \ker S_{a,b}$ and $f_- \in \ker \tilde H_z$,
then $z f \in \ker S_{a,b}$. -/
theorem fourierLp_one_smul_mem_ker_pairedOp
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (hf : f ∈ LinearMap.ker (pairedOp a b).toLinearMap)
    (hdh : ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩ ∈
      LinearMap.ker (dualHankel (fourierLp (T := 1) ∞ 1)).toLinearMap) :
    fourierLp (T := 1) ∞ 1 • f ∈ LinearMap.ker (pairedOp a b).toLinearMap := by
  have hh0 : hankel (fourierLp (T := 1) ∞ 1) = 0 :=
    (hankel_eq_zero_iff _).mpr ((mem_hardyMultiplierAlgebra_iff _).mp
      ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one))
  exact mem_ker_pairedOp_smul_of_mem_ker_hankel a b (fourierLp (T := 1) ∞ 1) hf
    (by rw [hh0, zero_apply]) (LinearMap.mem_ker.mp hdh)

/-- Corollary 5.13 (ii), nonvanishing evaluation at $\infty$: when $a \ne 0$ a.e. and
$\ker S_{a,b} \ne \{0\}$, there exists $f \in \ker S_{a,b}$ with $(z f_-)(\infty) \ne 0$. -/
theorem exists_coanalyticEvalInfty_ne_zero_of_ker_pairedOp_ne_bot
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hker : LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥) :
    ∃ f ∈ LinearMap.ker (pairedOp a b).toLinearMap,
      coanalyticEvalInfty
        ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩ ≠ 0 := by
  by_contra h; push Not at h
  obtain ⟨f, hf_ker, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hshift_ker : ∀ n : ℕ, fourierLp (T := 1) ∞ (n : ℤ) • f ∈
      LinearMap.ker (pairedOp a b).toLinearMap := by
    intro n; induction n with
    | zero => rw [Nat.cast_zero, fourierLp_zero_eq_one, one_lpSMul]; exact hf_ker
    | succ k ih =>
      have hsm := fourierLp_one_smul_mem_ker_pairedOp a b ih
        ((coanalyticEvalInfty_zero_iff_mem_ker_dualHankel _).mp (h _ ih))
      rwa [lpSMul_lpSMul, fourierLp_mul_fourierLp,
        show (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) by omega] at hsm
  have hf_hardy : f ∈ hardySubmodule := mem_hardySubmodule_of_starProjOrth_neg_one_smul fun n ↦ by
    simpa only [coanalyticEvalInfty_eq_fourierCoeff] using h _ (hshift_ker n)
  have hf_ker' := mem_ker_pairedOp_iff.mp hf_ker
  rw [Submodule.starProjection_eq_self_iff.mpr hf_hardy,
    Submodule.starProjection_orthogonal_apply_eq_zero hf_hardy, lpSMul_zero, add_zero] at hf_ker'
  exact hf_ne (eq_zero_of_lpSMul_eq_zero_of_ae_ne_zero ha hf_ker')

/-- Specialization of Corollary 5.13 (ii) to standing symbol pairs: every nonzero paired kernel
under `IsStandingPair a b` contains $f$ with $(z f_-)(\infty) \ne 0$. -/
theorem exists_coanalyticEvalInfty_ne_zero_of_ker_pairedOp_ne_bot_of_isStandingPair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsStandingPair a b)
    (hker : LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥) :
    ∃ f ∈ LinearMap.ker (pairedOp a b).toLinearMap,
      coanalyticEvalInfty
        ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩ ≠ 0 :=
  exists_coanalyticEvalInfty_ne_zero_of_ker_pairedOp_ne_bot (isStandingPair_iff.mp h).1 hker

/-- Non-vacuity witness for Section 5: on the nondegenerate pair $(a, b) = (e_{-2}, 1)$, both
$\ker S_{a,b}$ (containing $e_0 - e_{-2}$ and $e_1 - e_{-1}$) and $\ker \Sigma_{a,b}$
(containing $e_0$) are nontrivial, Corollary 5.6 holds with exact defect $1$ for both $M_z$ and
$M_{\bar z}$ on both kernels, Proposition 5.12 (i) stability holds non-vacuously for
$\eta = e_{-1}$ via $e_1 - e_{-1}$, and Corollary 5.13 holds with explicit witnesses. -/
theorem witness_invariance_nontrivial_kernel :
    let a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := fourierLp (T := 1) ∞ (-2)
    let b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := 1
    let η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := fourierLp (T := 1) ∞ (-1)
    let v₁ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
      (hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) -
        (negativeHardyBasis 1 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
    let v₂ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
      (hardyBasis 1 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) -
        (negativeHardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
    let w : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
      (hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
    IsNondegeneratePair a b ∧
      v₁ ∈ LinearMap.ker (pairedOp a b).toLinearMap ∧
      v₂ ∈ LinearMap.ker (pairedOp a b).toLinearMap ∧
      w ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap ∧
      LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥ ∧
      LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥ ∧
      IsAlmostInvariantWithDefect (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1))
        (LinearMap.ker (pairedOp a b).toLinearMap) 1 ∧
      IsAlmostInvariantWithDefect (Lp.multiplicationOperator (E := ℂ) η)
        (LinearMap.ker (pairedOp a b).toLinearMap) 1 ∧
      IsAlmostInvariantWithDefect (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1))
        (LinearMap.ker (transposedPairedOp a b).toLinearMap) 1 ∧
      IsAlmostInvariantWithDefect (Lp.multiplicationOperator (E := ℂ) η)
        (LinearMap.ker (transposedPairedOp a b).toLinearMap) 1 ∧
      IsSubspaceStableIn (Lp.multiplicationOperator (E := ℂ) η)
        (LinearMap.ker (pairedOp a b).toLinearMap ⊓
          ((LinearMap.ker (hankel η).toLinearMap).map hardySubmodule.subtypeL.toLinearMap ⊔
            (LinearMap.ker (dualHankel η).toLinearMap).map
              hardySubmoduleᗮ.subtypeL.toLinearMap))
        (LinearMap.ker (pairedOp a b).toLinearMap) ∧
      HardySpace.diskFunction ⟨hardySubmodule.starProjection v₁,
        Submodule.starProjection_apply_mem _ v₁⟩ 0 ≠ 0 ∧
      coanalyticEvalInfty
        ⟨hardySubmoduleᗮ.starProjection v₂, Submodule.starProjection_apply_mem _ v₂⟩ ≠ 0 := by
  intro a b η v₁ v₂ w
  have hnd : IsNondegeneratePair a b := isNondegeneratePair_fourierLp_one (Or.inl (by omega))
  have hproj : ∀ {x y : L2T}, x ∈ hardySubmodule → y ∈ hardySubmoduleᗮ →
      hardySubmodule.starProjection (x - y) = x ∧ hardySubmoduleᗮ.starProjection (x - y) = -y :=
    fun hx hy ↦ ⟨by rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hx,
        starProjection_eq_zero_iff.mpr hy, sub_zero],
      by rw [map_sub, Submodule.starProjection_orthogonal_apply_eq_zero hx,
        Submodule.starProjection_eq_self_iff.mpr hy, zero_sub]⟩
  obtain ⟨hv₁_p, hv₁_q⟩ := hproj (hardyBasis 0).2 (negativeHardyBasis 1).2
  obtain ⟨hv₂_p, hv₂_q⟩ := hproj (hardyBasis 1).2 (negativeHardyBasis 0).2
  have hsmul : ∀ (m n : ℕ), (-2 : ℤ) + (m : ℤ) = -(n : ℤ) - 1 →
      a • (hardyBasis m : L2T) = (negativeHardyBasis n : L2T) := fun m n hk ↦ by
    rw [coe_hardyBasis, coe_negativeHardyBasis]
    exact (fourierLp_smul_fourierBasis (-2) (m : ℤ)).trans (by rw [hk])
  have hv₁_ker : v₁ ∈ LinearMap.ker (pairedOp a b).toLinearMap := by
    rw [mem_ker_pairedOp_iff, show v₁ = (hardyBasis 0 : L2T) - (negativeHardyBasis 1 : L2T)
      from rfl, hv₁_p, hv₁_q, lpSMul_neg, show b = 1 from rfl, one_lpSMul,
      hsmul 0 1 (by omega), add_neg_cancel]
  have hv₂_ker : v₂ ∈ LinearMap.ker (pairedOp a b).toLinearMap := by
    rw [mem_ker_pairedOp_iff, show v₂ = (hardyBasis 1 : L2T) - (negativeHardyBasis 0 : L2T)
      from rfl, hv₂_p, hv₂_q, lpSMul_neg, show b = 1 from rfl, one_lpSMul,
      hsmul 1 0 (by omega), add_neg_cancel]
  have hw_ker : w ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap := by
    rw [mem_ker_transposedPairedOp_iff, show b = 1 from rfl, one_lpSMul]
    exact ⟨starProjection_eq_zero_iff.mpr (by
        rw [show a • (w : L2T) = (negativeHardyBasis 1 : L2T) from hsmul 0 1 (by omega)]
        exact (negativeHardyBasis 1).2),
      Submodule.starProjection_orthogonal_apply_eq_zero (hardyBasis 0).2⟩
  have hhb_ne : ∀ k : ℕ, (hardyBasis k : L2T) ≠ 0 := fun k h0 ↦ by
    have h1 := hardyBasis.orthonormal.1 k
    rw [show (hardyBasis k : HardySpace) = 0 from Subtype.ext h0, norm_zero] at h1
    exact zero_ne_one h1
  have hv_ne : ∀ {v : L2T} {k : ℕ}, hardySubmodule.starProjection v = (hardyBasis k : L2T) →
      v ≠ 0 := fun hp h0 ↦ hhb_ne _ (by rw [← hp, h0, map_zero])
  have hker_p_ne : LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥ := fun hbot ↦
    hv_ne hv₁_p (by rwa [hbot, Submodule.mem_bot ℂ] at hv₁_ker)
  have hker_t_ne : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥ := fun hbot ↦
    hhb_ne 0 (by change w = 0; rwa [hbot, Submodule.mem_bot ℂ] at hw_ker)
  have hstab_ne : LinearMap.ker (pairedOp a b).toLinearMap ⊓
      ((LinearMap.ker (hankel η).toLinearMap).map hardySubmodule.subtypeL.toLinearMap ⊔
        (LinearMap.ker (dualHankel η).toLinearMap).map hardySubmoduleᗮ.subtypeL.toLinearMap) ≠
      ⊥ := fun hbot ↦ by
    have hh : hankel η ⟨hardySubmodule.starProjection v₂,
        Submodule.starProjection_apply_mem _ v₂⟩ = 0 := by
      change (hankel η).toLinearMap _ = 0
      rw [← LinearMap.mem_ker, ← diskFunction_zero_iff_mem_ker_hankel,
        show (⟨hardySubmodule.starProjection v₂,
          Submodule.starProjection_apply_mem _ v₂⟩ : HardySpace) = hardyBasis 1
          from Subtype.ext hv₂_p, HardySpace.diskFunction_hardyBasis]
      norm_num
    have hdh0 : dualHankel η = 0 :=
      (dualHankel_eq_zero_iff_star_mem_hardyMultiplierAlgebra _).mpr
        ((mem_coanalyticMultiplierSubalgebra_iff_star _).mp
          ((fourierLp_mem_coanalyticMultiplierSubalgebra_iff (-1)).mpr (by omega)))
    have hv₂_mem : v₂ ∈ LinearMap.ker (pairedOp a b).toLinearMap ⊓
        ((LinearMap.ker (hankel η).toLinearMap).map hardySubmodule.subtypeL.toLinearMap ⊔
          (LinearMap.ker (dualHankel η).toLinearMap).map hardySubmoduleᗮ.subtypeL.toLinearMap) :=
      ⟨hv₂_ker, mem_sup_of_hankel_eq_zero hh (by rw [hdh0, zero_apply])⟩
    rw [hbot, Submodule.mem_bot ℂ] at hv₂_mem
    exact hv_ne hv₂_p hv₂_mem
  have hv₁_disk : HardySpace.diskFunction ⟨hardySubmodule.starProjection v₁,
      Submodule.starProjection_apply_mem _ v₁⟩ 0 ≠ 0 := by
    rw [show (⟨hardySubmodule.starProjection v₁,
      Submodule.starProjection_apply_mem _ v₁⟩ : HardySpace) = hardyBasis 0
      from Subtype.ext hv₁_p, HardySpace.diskFunction_hardyBasis, pow_zero]
    exact one_ne_zero
  have hv₂_eval : coanalyticEvalInfty
      ⟨hardySubmoduleᗮ.starProjection v₂, Submodule.starProjection_apply_mem _ v₂⟩ ≠ 0 := by
    rw [coanalyticEvalInfty_eq_fourierCoeff]
    change fourierCoeff (hardySubmoduleᗮ.starProjection v₂ : L2T) (-1) ≠ 0
    rw [show v₂ = (hardyBasis 1 : L2T) - (negativeHardyBasis 0 : L2T) from rfl, hv₂_q,
      coe_negativeHardyBasis, Nat.cast_zero, neg_zero, zero_sub, fourierCoeff_congr_ae (by
        filter_upwards [Lp.coeFn_neg (fourierBasis (T := 1) (-1 : ℤ)),
          coeFn_fourierLp (T := 1) 2 (-1)] with t hneg h2
        rw [hneg, Pi.neg_apply, coe_fourierBasis, h2]),
      show fourierCoeff (fun t ↦ -fourier (T := 1) (-1 : ℤ) t) (-1) =
        -(fourierCoeff (fourier (T := 1) (-1 : ℤ)) (-1)) by
          rw [fourierCoeff, fourierCoeff]; simp_rw [smul_neg]; exact integral_neg _,
      fourierCoeff_fourier]
    norm_num
  exact ⟨hnd, hv₁_ker, hv₂_ker, hw_ker, hker_p_ne, hker_t_ne,
    ker_pairedOp_almostInvariantWithDefect_one_fourierLp_one_of_isNondegeneratePair hnd hker_p_ne,
    ker_pairedOp_almostInvariantWithDefect_one_fourierLp_neg_one_of_isNondegeneratePair
      hnd hker_p_ne,
    ker_transposedPairedOp_almostInvariantWithDefect_one_fourierLp_one_of_isNondegeneratePair
      hnd hker_t_ne,
    ker_transposedPairedOp_almostInvariantWithDefect_one_fourierLp_neg_one_of_isNondegeneratePair
      hnd hker_t_ne,
    isSubspaceStableIn_ker_pairedOp_inter_hankel a b η hstab_ne, hv₁_disk, hv₂_eval⟩

end StabilityAndNonvanishing

end Papers.arxiv_2408_14120
