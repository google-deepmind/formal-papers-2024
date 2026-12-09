module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasmi Ayoub, Azroul El Houssine, Shimi
   Mohammed, "On a novel fractional Caputo-derivative Orlicz space", arXiv:2408.01842v1,
   https://arxiv.org/abs/2408.01842. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01842.CaputoOrliczSpace
public import Papers.arxiv_2408_01842.HolderCompactness

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Embeddings of the Homogeneous Caputo-Derivative Orlicz Space $\mathcal{O}_0^{\alpha,G}$

This module formalizes Propositions 3.3, 3.4, and 3.5 of Kasmi, Azroul, and Shimi
(`arXiv:2408.01842v1`) on the homogeneous zero-trace subspace
`CaputoOrliczZeroSpace α T hT G` ($\mathcal{O}_0^{\alpha,G}(\Lambda, \mathbb{R})$), together with
the full-space fractional integral representation and supercritical injectivity of
`CaputoOrliczSpace.val`:
1. **Proposition 3.3**: fractional integral representation
   `v = \mathbf{I}_{0^+}^\alpha ({}^C\mathfrak{D}_{0^+}^\alpha v)` a.e. on `(0, T]`, existence of a
   Hölder-continuous representative in `C([0, T], ℝ)` vanishing at `0` and `T`, and the continuous
   embedding $\mathcal{O}_0^{\alpha,G} \hookrightarrow C([0, T], \mathbb{R})$.
2. **Proposition 3.4 (eqs. `(3.15)`–`(3.17)`)**: Poincaré-type $L^G$ estimate on
   `CaputoOrliczZeroSpace`, pointwise and $L^\infty$ bounds, and equivalence of the seminorm
   `[v]_O = ‖{}^C D_{0^+}^α v‖_G` with the ambient norm on $\mathcal{O}_0^{\alpha,G}$.
3. **Proposition 3.5**: compact embedding
   $\mathcal{O}_0^{\alpha,G} \hookrightarrow C([0, T], \mathbb{R})$.
4. **Right-continuous Section 2.1 generator corollaries**: direct instantiations of Propositions
   3.1 and 3.3–3.5 for any increasing right-continuous `g` (`IsRightContNFunctionDeriv g`)
   satisfying `(2.7)`.
5. **Full-space representation and supercritical injectivity**: every `v : CaputoOrliczSpace α T G`
   satisfies `v.val = c + I_{0^+}^α v.caputoDeriv` a.e. on `(0, T]`, and in the supercritical
   regime `1 < α * gMin` the projection `CaputoOrliczSpace.val` is injective.

## Main declarations
- `Papers.arxiv_2408_01842.caputoZero_val_eq_rlIntegralLeftOrlicz`: representation
  `CaputoOrliczSpace.val v.1 = rlIntegralLeftOrlicz hα0 hT G (CaputoOrliczSpace.caputoDeriv v.1)`
  for all `v : CaputoOrliczZeroSpace α T hT G` (Proposition 3.3).
- `Papers.arxiv_2408_01842.caputoZeroContRep`, `caputoZeroContRep_zero`, and
  `caputoZeroContRep_T`: continuous representative on `[0, T]` with zero boundary values.
- `Papers.arxiv_2408_01842.norm_caputoZero_val_le`, `abs_caputoZeroContRep_le`, and
  `caputoSemiNorm_equiv_norm`: Poincaré, $L^\infty$, and equivalent-norm bounds (Proposition 3.4).
- `Papers.arxiv_2408_01842.caputoZeroToContinuous` and
  `Papers.arxiv_2408_01842.isCompact_closure_image_ball_caputoZeroToContinuous`: compact linear
  embedding $\mathcal{O}_0^{\alpha,G} \hookrightarrow C([0, T], \mathbb{R})$ (Proposition 3.5).
- `Papers.arxiv_2408_01842.caputoOrliczSpace_val_ae_eq_const_add_rlIntegralLeft` and
  `Papers.arxiv_2408_01842.caputoOrliczSpace_val_injective`: full-space representation and
  injectivity of `CaputoOrliczSpace.val` under `1 < α * gMin`.

## Source correspondence
- `main.tex` (`sec3`, lines 327–520): Propositions 3.1, 3.3, 3.4, and 3.5, and equations
  `(3.5)`–`(3.6)`, `(3.15)`–`(3.17)`.

## Formalization notes
- All results in this module assume only `IsNFunction G` and `HasScalingBounds G gMin gMax`
  (equivalent to `(2.7)` for any right-continuous Section 2.1 generator `g`), without requiring
  continuity of `g`.
- See `HolderCompactness.lean` and `README.md#formalization-notes` for equation `(3.13)` (`main.tex`
  line 409) and the condition `1 < α * gMin` used for the continuous embedding into $C([0, T])$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_01842

section ContinuousProjections

/-- Continuous linear projection `v ↦ v.val` from `CaputoOrliczSpace α T G` to
`OrliczSpace ℝ G (intervalMeasure T)`. -/
noncomputable def caputoValCLM (α T : ℝ) (G : ℝ → ℝ) [Fact (IsNFunction G)] :
    CaputoOrliczSpace α T G →L[ℝ] OrliczSpace ℝ G (intervalMeasure T) :=
  LinearMap.mkContinuous
    { toFun := CaputoOrliczSpace.val
      map_add' := CaputoOrliczSpace.val_add
      map_smul' := fun c v ↦ by simp }
    1
    (fun v ↦ by
      rw [one_mul]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖CaputoOrliczSpace.val v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [CaputoOrliczSpace.norm_sq_eq]
        nlinarith [sq_nonneg ‖CaputoOrliczSpace.caputoDeriv v‖]
      nlinarith [norm_nonneg (CaputoOrliczSpace.val v), norm_nonneg v])

/-- Continuous linear projection `v ↦ v.caputoDeriv` from `CaputoOrliczSpace α T G` to
`OrliczSpace ℝ G (intervalMeasure T)`. -/
noncomputable def caputoDerivCLM (α T : ℝ) (G : ℝ → ℝ) [Fact (IsNFunction G)] :
    CaputoOrliczSpace α T G →L[ℝ] OrliczSpace ℝ G (intervalMeasure T) :=
  LinearMap.mkContinuous
    { toFun := CaputoOrliczSpace.caputoDeriv
      map_add' := CaputoOrliczSpace.caputoDeriv_add
      map_smul' := fun c v ↦ by simp }
    1
    (fun v ↦ by
      rw [one_mul]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖CaputoOrliczSpace.caputoDeriv v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [CaputoOrliczSpace.norm_sq_eq]
        nlinarith [sq_nonneg ‖CaputoOrliczSpace.val v‖]
      nlinarith [norm_nonneg (CaputoOrliczSpace.caputoDeriv v), norm_nonneg v])

@[simp] theorem caputoValCLM_apply (α T : ℝ) (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) :
    caputoValCLM α T G v = CaputoOrliczSpace.val v := by
  simp [caputoValCLM]

@[simp] theorem caputoDerivCLM_apply (α T : ℝ) (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) :
    caputoDerivCLM α T G v = CaputoOrliczSpace.caputoDeriv v := by
  simp [caputoDerivCLM]

end ContinuousProjections

section HomogeneousRepresentation

private lemma rlIntegralLeft_congr_ae {α T x : ℝ} (hxT : x ≤ T)
    {f g : ℝ → ℝ} (hfg : f =ᵐ[intervalMeasure T] g) :
    rlIntegralLeft α 0 f x = rlIntegralLeft α 0 g x := by
  rw [rlIntegralLeft_def, rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_def,
    MeasureTheory.riemannLiouvilleIntegral_def]
  refine integral_congr_ae ?_
  have hsub : f =ᵐ[volume.restrict (Ioo 0 x)] g := by
    rw [intervalMeasure_def] at hfg
    exact ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hxT)) hfg
  filter_upwards [hsub] with t ht
  rw [ht]

/-- **Proposition 3.3 of `main.tex` — fractional integral representation on
$\mathcal{O}_0^{\alpha,G}$**: every `v ∈ CaputoOrliczZeroSpace α T hT G` satisfies
`v.val = rlIntegralLeftOrlicz hα0 hT G v.caputoDeriv`. -/
theorem caputoZero_val_eq_rlIntegralLeftOrlicz {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    CaputoOrliczSpace.val v.1 =
      rlIntegralLeftOrlicz hα0 hT G (CaputoOrliczSpace.caputoDeriv v.1) := by
  let diffMap : CaputoOrliczSpace α T G →L[ℝ] OrliczSpace ℝ G (intervalMeasure T) :=
    caputoValCLM α T G - (rlIntegralLeftOrlicz hα0 hT G).comp (caputoDerivCLM α T G)
  have hker_closed : IsClosed (LinearMap.ker diffMap.toLinearMap : Set (CaputoOrliczSpace α T G)) :=
    isClosed_singleton.preimage diffMap.continuous
  have hsub : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G ≤
      LinearMap.ker diffMap.toLinearMap := by
    refine caputoOrliczZeroSpace_le_of_test_subset hker_closed ?_
    intro φ hφ_cd hφ_supp hφ_sub
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    dsimp [diffMap]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, caputoValCLM_apply,
      caputoDerivCLM_apply, rlIntegralLeftOrlicz_apply, sub_eq_zero]
    apply OrliczSpace.ext
    have hφ0 : φ 0 = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm ↦ lt_irrefl (0 : ℝ) (hφ_sub hm).1)
    have hval_ae := caputoTestElement_val_ae_eq hα0 hα1 hT G φ hφ_cd hφ_supp hφ_sub
    have hder_ae := caputoTestElement_caputoDeriv_ae_eq hα0 hα1 hT G φ hφ_cd hφ_supp hφ_sub
    have hrl_toOrlicz := OrliczSpace.coeFn_toOrliczSpace
      (memOrlicz_rlIntegralLeft hα0 hT
        (CaputoOrliczSpace.caputoDeriv (caputoTestElement hα0 hα1 hT G φ hφ_cd hφ_supp hφ_sub))).1
    refine hval_ae.trans (EventuallyEq.trans ?_ hrl_toOrlicz.symm)
    change φ =ᵐ[volume.restrict (Ioc 0 T)] _
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun x hx ↦ ?_
    have hinv := rlIntegralLeft_caputoDerivLeft hα0 hα1 (hφ_cd.of_le (by simp)).contDiffOn
      (Ioc_subset_Icc_self hx)
    rw [hφ0, sub_zero] at hinv
    rw [← hinv]
    exact rlIntegralLeft_congr_ae hx.2 hder_ae.symm
  have hv_ker := hsub v.2
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv_ker
  dsimp [diffMap] at hv_ker
  exact sub_eq_zero.mp hv_ker

/-- Almost-everywhere evaluation of `v.val` as the left-sided Riemann–Liouville fractional
integral of `v.caputoDeriv` for `v ∈ CaputoOrliczZeroSpace` (`main.tex` Proposition 3.3). -/
theorem caputoZero_val_ae_eq_rlIntegralLeft {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    (CaputoOrliczSpace.val v.1 : ℝ → ℝ) =ᵐ[intervalMeasure T]
      rlIntegralLeft α 0 (CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) := by
  rw [caputoZero_val_eq_rlIntegralLeftOrlicz hα0 hα1 hT G v]
  exact coeFn_rlIntegralLeftOrlicz hα0 hT G (CaputoOrliczSpace.caputoDeriv v.1)

/-- The canonical continuous representative on `[0, T]` of an element
`v ∈ CaputoOrliczZeroSpace α T hT G` under `HasScalingBounds G gMin gMax` and `1 < α * gMin`
(`main.tex` Proposition 3.3). -/
noncomputable def caputoZeroContRep {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin)
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    C(Icc (0 : ℝ) T, ℝ) :=
  rlIntegralLeftCont hα0 hα1 hT G hsc hgMin1 hgMinMax hαg
    (CaputoOrliczSpace.caputoDeriv v.1)

/-- Left endpoint boundary condition `v(0) = 0` for `caputoZeroContRep` (`main.tex` line 298). -/
@[simp] theorem caputoZeroContRep_zero {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin)
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg v
      ⟨0, ⟨le_rfl, hT.le⟩⟩ = 0 := by
  simp [caputoZeroContRep]

/-- Right endpoint boundary condition `v(T) = 0` for `caputoZeroContRep`
(`main.tex` line 298). -/
@[simp] theorem caputoZeroContRep_T {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin)
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg v
      ⟨T, ⟨hT.le, le_rfl⟩⟩ = 0 := by
  let xT : Icc (0 : ℝ) T := ⟨T, ⟨hT.le, le_rfl⟩⟩
  let evalT : CaputoOrliczSpace α T G →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ xT).comp
      ((rlIntegralLeftCont hα0 hα1 hT G hsc hgMin1 hgMinMax hαg).comp
        (caputoDerivCLM α T G))
  have hker_closed : IsClosed (LinearMap.ker evalT.toLinearMap : Set (CaputoOrliczSpace α T G)) :=
    isClosed_singleton.preimage evalT.continuous
  have hsub : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G ≤
      LinearMap.ker evalT.toLinearMap := by
    refine caputoOrliczZeroSpace_le_of_test_subset hker_closed ?_
    intro φ hφ_cd hφ_supp hφ_sub
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    dsimp [evalT, xT]
    simp only [ContinuousMap.evalCLM_apply, caputoDerivCLM_apply, rlIntegralLeftCont_apply]
    have hφ0 : φ 0 = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm ↦ lt_irrefl (0 : ℝ) (hφ_sub hm).1)
    have hφT : φ T = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm ↦ lt_irrefl T (hφ_sub hm).2)
    have hder_ae := caputoTestElement_caputoDeriv_ae_eq hα0 hα1 hT G φ hφ_cd hφ_supp hφ_sub
    have hinv := rlIntegralLeft_caputoDerivLeft hα0 hα1 (hφ_cd.of_le (by simp)).contDiffOn
      (show T ∈ Icc (0 : ℝ) T from ⟨hT.le, le_rfl⟩)
    rw [hφT, hφ0, sub_self] at hinv
    conv_rhs => rw [← hinv]
    exact rlIntegralLeft_congr_ae le_rfl hder_ae
  have hv_ker := hsub v.2
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv_ker
  exact hv_ker

/-- Almost-everywhere agreement of `v.val` with its continuous representative
`caputoZeroContRep` on `(0, T]` (`main.tex` Proposition 3.3). -/
theorem caputoZeroContRep_ae_eq {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin)
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    ∀ᵐ x ∂(intervalMeasure T), ∃ hx : x ∈ Icc (0 : ℝ) T,
      (CaputoOrliczSpace.val v.1 : ℝ → ℝ) x =
        caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg v ⟨x, hx⟩ := by
  have hmem : ∀ᵐ x ∂(intervalMeasure T), x ∈ Ioc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [hmem, caputoZero_val_ae_eq_rlIntegralLeft hα0 hα1 hT G v] with x hx hval
  refine ⟨Ioc_subset_Icc_self hx, ?_⟩
  rw [hval, caputoZeroContRep, rlIntegralLeftCont_apply]

end HomogeneousRepresentation

section HomogeneousBoundsAndCompactness

/-- **Proposition 3.4 (eq. `(3.15)`) of `main.tex` — Poincaré-type Orlicz norm bound**:
for every `v ∈ CaputoOrliczZeroSpace α T hT G`,
`‖CaputoOrliczSpace.val v.1‖ ≤ (T ^ α / Real.Gamma (α + 1)) * caputoSemiNorm v.1`. -/
theorem norm_caputoZero_val_le {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    ‖CaputoOrliczSpace.val v.1‖ ≤ T ^ α / Real.Gamma (α + 1) * caputoSemiNorm v.1 := by
  rw [caputoZero_val_eq_rlIntegralLeftOrlicz hα0 hα1 hT G v, caputoSemiNorm_def]
  exact norm_rlIntegralLeftOrlicz_le hα0 hT G (CaputoOrliczSpace.caputoDeriv v.1)

/-- **Proposition 3.4 (eq. `(3.16)`) of `main.tex` — pointwise bound on
$\mathcal{O}_0^{\alpha,G}$**:
`|caputoZeroContRep ... v x| ≤`
`supBoundConst α T G gMin * x.1 ^ (α - 1 / gMin) * caputoSemiNorm v.1`. -/
theorem abs_caputoZeroContRep_le {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin)
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G)
    (x : Icc (0 : ℝ) T) :
    |caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg v x| ≤
      supBoundConst α T G gMin * x.1 ^ (α - 1 / gMin) * caputoSemiNorm v.1 := by
  rw [caputoZeroContRep, rlIntegralLeftCont_apply, caputoSemiNorm_def]
  exact abs_rlIntegralLeft_le hα0 hα1 hT hsc hgMin1 hgMinMax hαg
    (CaputoOrliczSpace.caputoDeriv v.1) x.2

/-- **Proposition 3.4 (eq. `(3.16)`) of `main.tex` — $L^\infty$ bound on
$\mathcal{O}_0^{\alpha,G}$**:
`‖caputoZeroContRep ... v‖ ≤`
`supBoundConst α T G gMin * T ^ (α - 1 / gMin) * caputoSemiNorm v.1`. -/
theorem norm_caputoZeroContRep_le {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin)
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    ‖caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg v‖ ≤
      supBoundConst α T G gMin * T ^ (α - 1 / gMin) * caputoSemiNorm v.1 := by
  rw [caputoZeroContRep, caputoSemiNorm_def]
  exact norm_rlIntegralLeftCont_le hα0 hα1 hT G hsc hgMin1 hgMinMax hαg
    (CaputoOrliczSpace.caputoDeriv v.1)

/-- **Proposition 3.4 (eq. `(3.17)`) of `main.tex` — norm equivalence on
$\mathcal{O}_0^{\alpha,G}$**: `[v]_O = ‖{}^C D_{0^+}^α v‖_G` is bi-Lipschitz equivalent to both
the ambient $\ell^2$ norm `‖v.1‖` and the paper's sum norm `caputoAddNorm v.1`. -/
theorem caputoSemiNorm_equiv_norm {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    caputoSemiNorm v.1 ≤ ‖v.1‖ ∧
      ‖v.1‖ ≤ Real.sqrt ((T ^ α / Real.Gamma (α + 1)) ^ 2 + 1) * caputoSemiNorm v.1 ∧
      caputoAddNorm v.1 ≤ (T ^ α / Real.Gamma (α + 1) + 1) * caputoSemiNorm v.1 := by
  have hpoinc := norm_caputoZero_val_le hα0 hα1 hT G v
  have hsemi0 := caputoSemiNorm_nonneg v.1
  have hlo : caputoSemiNorm v.1 ≤ ‖v.1‖ := by
    have hsq : (caputoSemiNorm v.1) ^ 2 ≤ ‖v.1‖ ^ 2 := by
      rw [caputoSemiNorm_def, CaputoOrliczSpace.norm_sq_eq]
      nlinarith [sq_nonneg ‖CaputoOrliczSpace.val v.1‖]
    nlinarith [norm_nonneg v.1]
  have hC_pos : 0 < T ^ α / Real.Gamma (α + 1) :=
    div_pos (Real.rpow_pos_of_pos hT α) (Real.Gamma_pos_of_pos (by linarith))
  have hrad_pos : 0 < (T ^ α / Real.Gamma (α + 1)) ^ 2 + 1 := by positivity
  have hhi : ‖v.1‖ ≤ Real.sqrt ((T ^ α / Real.Gamma (α + 1)) ^ 2 + 1) * caputoSemiNorm v.1 := by
    have hsq : ‖v.1‖ ^ 2 ≤
        (Real.sqrt ((T ^ α / Real.Gamma (α + 1)) ^ 2 + 1) * caputoSemiNorm v.1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad_pos.le, CaputoOrliczSpace.norm_sq_eq, ← caputoSemiNorm_def]
      have hval_sq : ‖CaputoOrliczSpace.val v.1‖ ^ 2 ≤
          ((T ^ α / Real.Gamma (α + 1)) * caputoSemiNorm v.1) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_pos.le hsemi0)).2 hpoinc
      nlinarith
    have hrhs0 : 0 ≤ Real.sqrt ((T ^ α / Real.Gamma (α + 1)) ^ 2 + 1) * caputoSemiNorm v.1 :=
      mul_nonneg (Real.sqrt_nonneg _) hsemi0
    nlinarith [norm_nonneg v.1]
  have hadd : caputoAddNorm v.1 ≤ (T ^ α / Real.Gamma (α + 1) + 1) * caputoSemiNorm v.1 := by
    rw [caputoAddNorm_def, ← caputoSemiNorm_def]
    linarith
  exact ⟨hlo, hhi, hadd⟩

/-- Vanishing of `caputoSemiNorm v.1` characterizes the zero element of
`CaputoOrliczZeroSpace α T hT G`. -/
theorem caputoZero_eq_zero_of_caputoSemiNorm_eq_zero {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (G : ℝ → ℝ) [Fact (IsNFunction G)]
    {v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G}
    (hv : caputoSemiNorm v.1 = 0) : v = 0 := by
  have hnorm_le := (caputoSemiNorm_equiv_norm hα0 hα1 hT G v).2.1
  rw [hv, mul_zero] at hnorm_le
  exact Subtype.ext (norm_le_zero_iff.1 hnorm_le)

/-- The continuous linear embedding $\mathcal{O}_0^{\alpha,G} \hookrightarrow C([0, T], \mathbb{R})$
(`main.tex` Propositions 3.3–3.5). Holds for any $N$-function `G` satisfying
`HasScalingBounds G gMin gMax` with `1 < gMin ≤ gMax` and `1 < α * gMin`. -/
noncomputable def caputoZeroToContinuous {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) :
    CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G →L[ℝ] C(Icc (0 : ℝ) T, ℝ) :=
  (rlIntegralLeftCont hα0 hα1 hT G hsc hgMin1 hgMinMax hαg).comp
    ((caputoDerivCLM α T G).comp
      (CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G).subtypeL)

@[simp] theorem caputoZeroToContinuous_apply {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (G : ℝ → ℝ) [Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin)
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    caputoZeroToContinuous hα0 hα1 hT G hsc hgMin1 hgMinMax hαg v =
      caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg v := by
  simp [caputoZeroToContinuous, caputoZeroContRep]

/-- **Proposition 3.5 of `main.tex` — compact embedding $\mathcal{O}_0^{\alpha,G} \hookrightarrow
C([0, T], \mathbb{R})$**: for every `R : ℝ`, the image of `Metric.closedBall 0 R` in
`CaputoOrliczZeroSpace` has compact closure in `C(Icc (0 : ℝ) T, ℝ)`. Holds for any $N$-function
`G` satisfying `HasScalingBounds G gMin gMax` with `1 < gMin ≤ gMax` and `1 < α * gMin`. -/
theorem isCompact_closure_image_ball_caputoZeroToContinuous {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (G : ℝ → ℝ) [Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (R : ℝ) :
    IsCompact (closure
      (caputoZeroToContinuous hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ''
        Metric.closedBall 0 R)) := by
  have hsub : caputoZeroToContinuous hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ''
      Metric.closedBall 0 R ⊆
      rlIntegralLeftCont hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ''
        Metric.closedBall 0 R := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨CaputoOrliczSpace.caputoDeriv v.1, ?_, by simp [caputoZeroToContinuous]⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
    rw [← caputoSemiNorm_def]
    exact (caputoSemiNorm_equiv_norm hα0 hα1 hT G v).1.trans hv
  exact (isCompact_closure_image_ball_rlIntegralLeftCont hα0 hα1 hT G
    hsc hgMin1 hgMinMax hαg R).of_isClosed_subset isClosed_closure
    (closure_mono hsub)

end HomogeneousBoundsAndCompactness

section RightContDerivCorollaries

/-- **Proposition 3.1 (eq. `(3.5)`) of `main.tex`** stated directly for any Section 2.1
increasing right-continuous generator `g` satisfying `(2.7)`. -/
theorem caputoZeroModular_bounds_of_one_lt_of_rightContDeriv {α T gMin gMax : ℝ}
    {g G : ℝ → ℝ} [Fact (IsNFunction G)] (hg : IsRightContNFunctionDeriv g)
    (hG_eq : G = nFunctionOfRightContDeriv g) (hg_min : 1 < gMin) (hg_le : gMin ≤ gMax)
    (hsim : ∀ s > 0, gMin * G s ≤ s * g s ∧ s * g s ≤ gMax * G s)
    (v : CaputoOrliczSpace α T G) (hv : 1 < caputoSemiNorm v) :
    (caputoSemiNorm v) ^ gMin ≤ caputoZeroModular v ∧
      caputoZeroModular v ≤ (caputoSemiNorm v) ^ gMax :=
  caputoZeroModular_bounds_of_one_lt hg_min hg_le
    (hG_eq ▸ hg.hasScalingBounds (by linarith) hg_le (hG_eq ▸ hsim)) v hv

/-- **Proposition 3.1 (eq. `(3.6)`) of `main.tex`** stated directly for any Section 2.1
increasing right-continuous generator `g` satisfying `(2.7)`. -/
theorem caputoZeroModular_bounds_of_lt_one_of_rightContDeriv {α T gMin gMax : ℝ}
    {g G : ℝ → ℝ} [Fact (IsNFunction G)] (hg : IsRightContNFunctionDeriv g)
    (hG_eq : G = nFunctionOfRightContDeriv g) (hg_min : 1 < gMin) (hg_le : gMin ≤ gMax)
    (hsim : ∀ s > 0, gMin * G s ≤ s * g s ∧ s * g s ≤ gMax * G s)
    (v : CaputoOrliczSpace α T G) (hv1 : caputoSemiNorm v < 1) :
    (caputoSemiNorm v) ^ gMax ≤ caputoZeroModular v ∧
      caputoZeroModular v ≤ (caputoSemiNorm v) ^ gMin :=
  caputoZeroModular_bounds_of_lt_one hg_min hg_le
    (hG_eq ▸ hg.hasScalingBounds (by linarith) hg_le (hG_eq ▸ hsim)) v hv1

/-- **Proposition 3.3 of `main.tex`** stated directly for any Section 2.1 increasing
right-continuous generator `g` satisfying `(2.7)`. -/
theorem abs_rlIntegralLeft_sub_le_of_rightContDeriv {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) {g G : ℝ → ℝ} [Fact (IsNFunction G)] (hg : IsRightContNFunctionDeriv g)
    (hG_eq : G = nFunctionOfRightContDeriv g) {gMin gMax : ℝ} (hgMin1 : 1 < gMin)
    (hgMinMax : gMin ≤ gMax) (hsim : ∀ s > 0, gMin * G s ≤ s * g s ∧ s * g s ≤ gMax * G s)
    (hαg : 1 < α * gMin) (w : OrliczSpace ℝ G (intervalMeasure T))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) T) (ht₂ : t₂ ∈ Icc (0 : ℝ) T) :
    |rlIntegralLeft α 0 (w : ℝ → ℝ) t₂ - rlIntegralLeft α 0 (w : ℝ → ℝ) t₁| ≤
      holderContinuityConst α T G gMin * ‖w‖ * |t₂ - t₁| ^ (α - 1 / gMin) :=
  abs_rlIntegralLeft_sub_le hα0 hα1 hT
    (hG_eq ▸ hg.hasScalingBounds (by linarith) hgMinMax (hG_eq ▸ hsim))
    hgMin1 hgMinMax hαg w ht₁ ht₂

/-- **Proposition 3.4 (eq. `(3.16)`) of `main.tex`** stated directly for any Section 2.1 increasing
right-continuous generator `g` satisfying `(2.7)`. -/
theorem abs_caputoZeroContRep_le_of_rightContDeriv {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) {g : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (hg : IsRightContNFunctionDeriv g) (hG_eq : G = nFunctionOfRightContDeriv g)
    {gMin gMax : ℝ} (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hsim : ∀ s > 0, gMin * G s ≤ s * g s ∧ s * g s ≤ gMax * G s) (hαg : 1 < α * gMin)
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) (x : Icc (0 : ℝ) T) :
    |caputoZeroContRep hα0 hα1 hT G
      (hG_eq ▸ hg.hasScalingBounds (by linarith) hgMinMax (hG_eq ▸ hsim))
      hgMin1 hgMinMax hαg v x| ≤
      supBoundConst α T G gMin * x.1 ^ (α - 1 / gMin) * caputoSemiNorm v.1 :=
  abs_caputoZeroContRep_le hα0 hα1 hT G
    (hG_eq ▸ hg.hasScalingBounds (by linarith) hgMinMax (hG_eq ▸ hsim))
    hgMin1 hgMinMax hαg v x

/-- **Proposition 3.5 of `main.tex`** stated directly for any Section 2.1 increasing
right-continuous generator `g` satisfying `(2.7)`. -/
theorem isCompact_closure_image_ball_caputoZeroToContinuous_of_rightContDeriv {α T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) {g : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)]
    (hg : IsRightContNFunctionDeriv g) (hG_eq : G = nFunctionOfRightContDeriv g)
    {gMin gMax : ℝ} (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hsim : ∀ s > 0, gMin * G s ≤ s * g s ∧ s * g s ≤ gMax * G s) (hαg : 1 < α * gMin)
    (R : ℝ) :
    IsCompact (closure
      (caputoZeroToContinuous hα0 hα1 hT G
        (hG_eq ▸ hg.hasScalingBounds (by linarith) hgMinMax (hG_eq ▸ hsim))
        hgMin1 hgMinMax hαg '' Metric.closedBall 0 R)) :=
  isCompact_closure_image_ball_caputoZeroToContinuous hα0 hα1 hT G
    (hG_eq ▸ hg.hasScalingBounds (by linarith) hgMinMax (hG_eq ▸ hsim))
    hgMin1 hgMinMax hαg R

end RightContDerivCorollaries

section FullSpaceRepresentationAndInjectivity

private lemma exists_test_preimage_caputoDerivRight {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_sub : tsupport ψ ⊆ Ioo 0 T) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ 1 φ (Icc 0 T) ∧ φ T = 0 ∧
      (∀ x ∈ Icc 0 T, φ x = rlIntegralRight α T ψ x) ∧
      (∀ x ∈ Icc 0 T, caputoDerivRight α T φ x = ψ x) := by
  let f : ℝ → ℝ := fun u ↦ ψ (T - u)
  have hf_cd : ContDiff ℝ 1 f :=
    (hψ_cd.of_le (WithTop.coe_le_coe.2 le_top)).comp (contDiff_const.sub contDiff_id)
  have hf0 : f 0 = 0 := by
    dsimp [f]; rw [sub_zero]
    exact image_eq_zero_of_notMem_tsupport (fun hm ↦ lt_irrefl T (hψ_sub hm).2)
  have hdf_cont : Continuous (deriv f) := hf_cd.continuous_deriv le_rfl
  let g : ℝ → ℝ := riemannLiouvilleIntegral α 0 (deriv f)
  let gExt : ℝ → ℝ := fun t ↦ g (min t (T + 1))
  have hgExt_cont : Continuous gExt := by
    have h1 : ContinuousOn gExt (Iic (0 : ℝ)) :=
      continuousOn_const.congr fun y hy ↦
        riemannLiouvilleIntegral_of_le ((min_le_left y (T + 1)).trans hy) (deriv f)
    have h2 : ContinuousOn gExt (Ici (0 : ℝ)) :=
      (continuousOn_riemannLiouvilleIntegral hα0 (by linarith : (0 : ℝ) ≤ T + 1)
        hdf_cont.continuousOn).comp
        (continuous_id.min continuous_const).continuousOn
        fun y hy ↦ ⟨le_min hy (by linarith), min_le_right y (T + 1)⟩
    rw [← continuousOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ici 0 by ext x; simp]
    exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici
  let Φ : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, gExt t
  have hΦ_deriv : ∀ y : ℝ, HasDerivAt Φ (gExt y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 0 y)
      hgExt_cont.stronglyMeasurable.stronglyMeasurableAtFilter hgExt_cont.continuousAt
  have hΦ_cd : ContDiffOn ℝ 1 Φ (Icc 0 T) := by
    have hcd : ContDiff ℝ 1 Φ := contDiff_one_iff_deriv.2
      ⟨fun y ↦ (hΦ_deriv y).differentiableAt,
       by simpa only [funext fun y ↦ (hΦ_deriv y).deriv] using hgExt_cont⟩
    exact hcd.contDiffOn
  have hgExt_eq : ∀ y ∈ Icc (0 : ℝ) T, gExt y = g y := fun y hy ↦ by
    dsimp [gExt]; rw [min_eq_left (by linarith [hy.2])]
  have hf_eq_I1 : ∀ s ∈ Icc (0 : ℝ) T, f s = riemannLiouvilleIntegral 1 0 (deriv f) s := by
    intro s hs
    rw [riemannLiouvilleIntegral_one]
    have hint : ∫ t in (0 : ℝ)..s, deriv f t = f s - f 0 :=
      intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hf_cd.differentiable one_ne_zero x)
        (hdf_cont.intervalIntegrable 0 s)
    rw [hf0, sub_zero, intervalIntegral.integral_of_le hs.1,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hint
    exact hint.symm
  have hΦ_eq_rl : ∀ y ∈ Icc (0 : ℝ) T, Φ y = riemannLiouvilleIntegral α 0 f y := by
    intro y hy
    have h1 : riemannLiouvilleIntegral α 0 f y =
        riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral 1 0 (deriv f)) y :=
      riemannLiouvilleIntegral_congr fun t ht ↦ hf_eq_I1 t ⟨ht.1.le, ht.2.le.trans hy.2⟩
    have h2 := riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 zero_lt_one
      hdf_cont.continuousOn hy
    have h3 := riemannLiouvilleIntegral_riemannLiouvilleIntegral zero_lt_one hα0
      hdf_cont.continuousOn hy
    rw [h1, h2, add_comm α 1, ← h3, riemannLiouvilleIntegral_one]
    dsimp [Φ]
    rw [intervalIntegral.integral_of_le hy.1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      hgExt_eq t ⟨ht.1.le, ht.2.le.trans hy.2⟩
  have hcap_Φ : ∀ y ∈ Icc (0 : ℝ) T, caputoDeriv α 0 Φ y = f y := by
    intro y hy
    rw [caputoDeriv_def]
    have hcongr : riemannLiouvilleIntegral (1 - α) 0 (deriv Φ) y =
        riemannLiouvilleIntegral (1 - α) 0 g y := by
      refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
      rw [(hΦ_deriv t).deriv, hgExt_eq t ⟨ht.1.le, ht.2.le.trans hy.2⟩]
    rw [hcongr]
    have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral (by linarith : 0 < 1 - α)
      hα0 hdf_cont.continuousOn hy
    rw [show (1 - α) + α = 1 by ring] at hsemi
    rw [hsemi, ← hf_eq_I1 y hy]
  let φ : ℝ → ℝ := fun x ↦ Φ (T - x)
  refine ⟨φ, hΦ_cd.comp (contDiff_const.sub contDiff_id).contDiffOn
    (fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩), ?_, ?_, ?_⟩
  · dsimp [φ, Φ]; rw [sub_self, intervalIntegral.integral_same]
  · intro x hx
    dsimp [φ]
    rw [hΦ_eq_rl (T - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      rlIntegralRight_def, riemannLiouvilleIntegralRight_eq_left_comp_sub α 0 T ψ x, zero_add]
  · intro x hx
    have hrefl : caputoDerivRight α T φ x = caputoDeriv α 0 Φ (T - x) := by
      rw [caputoDerivRight_def, caputoDerivRightOrder_eq_left_comp_sub 1 α 0 T φ x,
        caputoDerivOrder_one, zero_add]
      refine congrArg (fun h ↦ caputoDeriv α 0 h (T - x)) ?_
      ext u; dsimp [φ]; ring_nf
    rw [hrefl, hcap_Φ (T - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
    dsimp [f]; ring_nf

private lemma integral_mul_rlIntegralRight_eq {α T : ℝ} (hα0 : 0 < α) (hT : 0 < T)
    {G : ℝ → ℝ} [Fact (IsNFunction G)] (w : OrliczSpace ℝ G (intervalMeasure T))
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    ∫ t in Ioc 0 T, (w : ℝ → ℝ) t * rlIntegralRight α T ψ t =
      ∫ x in Ioc 0 T, rlIntegralLeft α 0 (w : ℝ → ℝ) x * ψ x := by
  obtain ⟨M, hM⟩ := hψ_supp.exists_bound_of_continuous hψ_cont
  have hM0 : 0 ≤ M := (abs_nonneg (ψ 0)).trans (by simpa [Real.norm_eq_abs] using hM 0)
  have hGamma : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hGamma1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  let μ₀ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hw_int : IntegrableOn (w : ℝ → ℝ) (Ioo 0 T) volume := by
    have h := OrliczSpace.integrableOn_of_measure_ne_top (s := Ioc 0 T) w measurableSet_Ioc
      (by rw [intervalMeasure_def, Measure.restrict_apply' measurableSet_Ioc]; simp)
    have h1 : IntegrableOn (w : ℝ → ℝ) (Ioc 0 T) (volume.restrict (Ioc 0 T)) := by
      convert h using 1; exact intervalMeasure_def T
    have h2 : IntegrableOn (w : ℝ → ℝ) (Ioc 0 T) volume := by
      simpa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc] using h1
    exact h2.mono_set Ioo_subset_Ioc_self
  let K : ℝ → ℝ → ℝ := fun t x ↦
    if t < x then ((x - t) ^ (α - 1) / Real.Gamma α) * (w : ℝ → ℝ) t * ψ x else 0
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ₀.prod μ₀) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ (α - 1) / Real.Gamma α) :=
      ((measurable_snd.sub measurable_fst).pow_const _).div_const _
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (w : ℝ → ℝ) p.1) (μ₀.prod μ₀) :=
      ((OrliczSpace.stronglyMeasurable w).aestronglyMeasurable.comp_fst)
    have h3 : Measurable (fun p : ℝ × ℝ ↦ ψ p.2) := hψ_cont.measurable.comp measurable_snd
    have hprod : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ ((p.2 - p.1) ^ (α - 1) / Real.Gamma α) * (w : ℝ → ℝ) p.1 * ψ p.2)
        (μ₀.prod μ₀) :=
      (h1.aestronglyMeasurable.mul h2).mul h3.aestronglyMeasurable
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := isOpen_lt continuous_fst continuous_snd
      |>.measurableSet
    exact (hprod.indicator hset).congr (Eventually.of_forall fun p ↦ by
      dsimp [K, Function.uncurry]
      by_cases h : p.1 < p.2 <;> simp [h])
  have hint_prod : Integrable (Function.uncurry K) (μ₀.prod μ₀) := by
    refine ⟨hK_meas, ?_⟩
    rw [← hasFiniteIntegral_norm_iff,
      hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ norm_nonneg _),
      lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal ‖Function.uncurry K p‖)
        (ENNReal.measurable_ofReal.comp_aemeasurable hK_meas.norm.aemeasurable)]
    have hinner : ∀ t ∈ Ioo 0 T,
        ∫⁻ x, ENNReal.ofReal ‖Function.uncurry K (t, x)‖ ∂μ₀ ≤
          ENNReal.ofReal (|(w : ℝ → ℝ) t| * M * (T ^ α / Real.Gamma (α + 1))) := by
      intro t ht
      have hk_int : IntegrableOn (fun x ↦ (x - t) ^ (α - 1) / Real.Gamma α) (Ioo t T) volume := by
        have hc := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) hα0
          (continuousOn_const (c := (1 : ℝ)) (s := Icc 0 (T - t)))
        have hr := (MeasureTheory.riemannLiouvilleIntegrableRight_iff_left_comp_sub
          α 0 T (fun _ ↦ (1 : ℝ)) t).2 (by simpa using hc)
        rw [MeasureTheory.riemannLiouvilleIntegrableRight_iff] at hr
        simpa [smul_eq_mul] using hr
      have hk_val : ∫ x in Ioo t T, (x - t) ^ (α - 1) / Real.Gamma α =
          (T - t) ^ α / Real.Gamma (α + 1) := by
        have h1 := MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub
          α 0 T (fun _ ↦ (1 : ℝ)) t
        rw [MeasureTheory.riemannLiouvilleIntegralRight_def, zero_add,
          MeasureTheory.riemannLiouvilleIntegral_const hα0 (sub_nonneg.2 ht.2.le) (1 : ℝ)] at h1
        simpa [smul_eq_mul] using h1
      have hsub : Ioo t T ⊆ Ioo 0 T := fun x hx ↦ ⟨ht.1.trans hx.1, hx.2⟩
      have hdom : IntegrableOn
          (fun x ↦ |(w : ℝ → ℝ) t| * M *
            (Ioo t T).indicator (fun y ↦ (y - t) ^ (α - 1) / Real.Gamma α) x) (Ioo 0 T) volume :=
        (((integrable_indicator_iff measurableSet_Ioo).2 hk_int).const_mul
          (|(w : ℝ → ℝ) t| * M)).integrableOn
      have hle_lint : ∫⁻ x in Ioo 0 T, ENNReal.ofReal ‖Function.uncurry K (t, x)‖ ≤
          ∫⁻ x in Ioo 0 T, ENNReal.ofReal (|(w : ℝ → ℝ) t| * M *
            (Ioo t T).indicator (fun y ↦ (y - t) ^ (α - 1) / Real.Gamma α) x) := by
        refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
        dsimp [K, Function.uncurry]
        split_ifs with htx
        · have hmem : x ∈ Ioo t T := ⟨htx, hx.2⟩
          rw [indicator_of_mem hmem, abs_mul, abs_mul, abs_div,
            abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.2 htx.le) _), abs_of_pos hGamma]
          have hψx : |ψ x| ≤ M := by simpa [Real.norm_eq_abs] using hM x
          calc (x - t) ^ (α - 1) / Real.Gamma α * |(w : ℝ → ℝ) t| * |ψ x|
              ≤ (x - t) ^ (α - 1) / Real.Gamma α * |(w : ℝ → ℝ) t| * M := by gcongr
            _ = |(w : ℝ → ℝ) t| * M * ((x - t) ^ (α - 1) / Real.Gamma α) := by ring
        · rw [abs_zero]
          exact mul_nonneg (mul_nonneg (abs_nonneg _) hM0)
            (indicator_nonneg (fun y (hy : y ∈ Ioo t T) ↦
              div_nonneg (Real.rpow_nonneg (sub_nonneg.2 hy.1.le) _) hGamma.le) x)
      refine hle_lint.trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hdom (ae_restrict_of_forall_mem measurableSet_Ioo
        fun x _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) hM0)
          (indicator_nonneg (fun y (hy : y ∈ Ioo t T) ↦
            div_nonneg (Real.rpow_nonneg (sub_nonneg.2 hy.1.le) _) hGamma.le) x))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_const_mul, setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 hsub,
        hk_val]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (sub_nonneg.2 ht.2.le) (by linarith [ht.1]) hα0.le) hGamma1.le)
        (mul_nonneg (abs_nonneg _) hM0)
    have houter : IntegrableOn
        (fun t ↦ |(w : ℝ → ℝ) t| * M * (T ^ α / Real.Gamma (α + 1))) (Ioo 0 T) volume := by
      simpa [IntegrableOn, Real.norm_eq_abs, mul_assoc] using
        (hw_int.norm.mul_const (M * (T ^ α / Real.Gamma (α + 1))))
    calc ∫⁻ t, ∫⁻ x, ENNReal.ofReal ‖Function.uncurry K (t, x)‖ ∂μ₀ ∂μ₀
        ≤ ∫⁻ t in Ioo 0 T,
            ENNReal.ofReal (|(w : ℝ → ℝ) t| * M * (T ^ α / Real.Gamma (α + 1))) :=
          setLIntegral_mono' measurableSet_Ioo hinner
      _ < ∞ := by
          rw [← ofReal_integral_eq_lintegral_ofReal houter (ae_restrict_of_forall_mem
            measurableSet_Ioo fun t _ ↦ by positivity)]
          exact ENNReal.ofReal_lt_top
  have hfub := MeasureTheory.integral_integral_swap hint_prod
  have hlhs : ∫ t in Ioc 0 T, (w : ℝ → ℝ) t * rlIntegralRight α T ψ t =
      ∫ t in Ioo 0 T, ∫ x in Ioo 0 T, K t x := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [rlIntegralRight_def, MeasureTheory.riemannLiouvilleIntegralRight_def, ← integral_const_mul]
    have hsub : Ioo t T ⊆ Ioo 0 T := fun x hx ↦ ⟨ht.1.trans hx.1, hx.2⟩
    conv_lhs => rw [← inter_eq_right.2 hsub, ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    by_cases htx : t < x
    · have hmem : x ∈ Ioo t T := ⟨htx, hx.2⟩
      simp only [K, htx, hmem, ↓reduceIte, indicator_of_mem, smul_eq_mul]; ring
    · have hnmem : x ∉ Ioo t T := fun hm ↦ htx hm.1
      simp [K, htx, hnmem]
  have hrhs : ∫ x in Ioc 0 T, rlIntegralLeft α 0 (w : ℝ → ℝ) x * ψ x =
      ∫ x in Ioo 0 T, ∫ t in Ioo 0 T, K t x := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_def, ← integral_mul_const]
    have hsub : Ioo 0 x ⊆ Ioo 0 T := fun t ht ↦ ⟨ht.1, ht.2.trans hx.2⟩
    conv_lhs => rw [← inter_eq_right.2 hsub, ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    by_cases htx : t < x
    · have hmem : t ∈ Ioo 0 x := ⟨ht.1, htx⟩
      simp only [K, htx, hmem, ↓reduceIte, indicator_of_mem, smul_eq_mul]
    · have hnmem : t ∉ Ioo 0 x := fun hm ↦ htx hm.2
      simp [K, htx, hnmem]
  rw [hlhs, hrhs]
  exact hfub

/-- **Full-space fractional integral representation**: every element `v : CaputoOrliczSpace α T G`
(`0 < α < 1`, `0 < T`) admits an initial trace `c : ℝ` such that
`HasWeakCaputoDerivWithInit α T c v.val v.caputoDeriv` and
`v.val x = c + rlIntegralLeft α 0 v.caputoDeriv x` for almost every `x ∈ (0, T]`. -/
theorem caputoOrliczSpace_val_ae_eq_const_add_rlIntegralLeft {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) {G : ℝ → ℝ} [Fact (IsNFunction G)] (v : CaputoOrliczSpace α T G) :
    ∃ c : ℝ, HasWeakCaputoDerivWithInit α T c (CaputoOrliczSpace.val v)
        (CaputoOrliczSpace.caputoDeriv v) ∧
      (CaputoOrliczSpace.val v : ℝ → ℝ) =ᵐ[intervalMeasure T]
        fun x ↦ c + rlIntegralLeft α 0 (CaputoOrliczSpace.caputoDeriv v : ℝ → ℝ) x := by
  obtain ⟨c, hc⟩ := hasWeakCaputoDeriv_iff.1 (CaputoOrliczSpace.hasWeakCaputoDeriv hα0 hα1 v)
  refine ⟨c, hc, ?_⟩
  let u := CaputoOrliczSpace.val v
  let w := CaputoOrliczSpace.caputoDeriv v
  let Iw := rlIntegralLeftOrlicz hα0 hT G w
  have hIw_ae : (Iw : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] rlIntegralLeft α 0 (w : ℝ → ℝ) := by
    have h := coeFn_rlIntegralLeftOrlicz hα0 hT G w
    convert h using 1; exact congrArg ae (intervalMeasure_def T).symm
  have hint_orlicz : ∀ z : OrliczSpace ℝ G (intervalMeasure T),
      IntegrableOn (z : ℝ → ℝ) (Ioc 0 T) volume := fun z ↦ by
    have h := OrliczSpace.integrableOn_of_measure_ne_top (s := Ioc 0 T) z measurableSet_Ioc
      (by rw [intervalMeasure_def, Measure.restrict_apply' measurableSet_Ioc]; simp)
    have h1 : IntegrableOn (z : ℝ → ℝ) (Ioc 0 T) (volume.restrict (Ioc 0 T)) := by
      convert h using 1; exact intervalMeasure_def T
    rwa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc, inter_self] at h1
  let f : ℝ → ℝ := fun x ↦ (u : ℝ → ℝ) x - c - rlIntegralLeft α 0 (w : ℝ → ℝ) x
  have hf_int : IntegrableOn f (Ioc 0 T) volume := by
    have h1 : IntegrableOn (fun x ↦ (u : ℝ → ℝ) x - c) (Ioc 0 T) volume :=
      (hint_orlicz u).sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    have h2 : IntegrableOn (rlIntegralLeft α 0 (w : ℝ → ℝ)) (Ioc 0 T) volume :=
      Integrable.congr (hint_orlicz Iw) hIw_ae
    exact h1.sub h2
  have hae_ioo : ∀ᵐ x ∂volume, x ∈ Ioo 0 T → f x = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf_int.mono_set Ioo_subset_Ioc_self).locallyIntegrableOn
      fun ψ hψ_cd hψ_supp hψ_sub ↦ ?_
    obtain ⟨φ, hφ_cd, hφT, hφ_eq, hcap_eq⟩ :=
      exists_test_preimage_caputoDerivRight hα0 hα1 hT hψ_cd hψ_sub
    have hweak := (hasWeakCaputoDerivWithInit_iff.1 hc) φ hφ_cd hφT
    have hlhs_w : ∫ t in Ioc 0 T, ((u : ℝ → ℝ) t - c) * caputoDerivRight α T φ t =
        ∫ t in Ioc 0 T, ((u : ℝ → ℝ) t - c) * ψ t :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [hcap_eq t (Ioc_subset_Icc_self ht)]
    have hrhs_w : ∫ t in Ioc 0 T, (w : ℝ → ℝ) t * φ t =
        ∫ t in Ioc 0 T, (w : ℝ → ℝ) t * rlIntegralRight α T ψ t :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [hφ_eq t (Ioc_subset_Icc_self ht)]
    have hfub := integral_mul_rlIntegralRight_eq hα0 hT w hψ_cd.continuous hψ_supp
    have hpair_eq : ∫ x in Ioc 0 T, ((u : ℝ → ℝ) x - c) * ψ x =
        ∫ x in Ioc 0 T, rlIntegralLeft α 0 (w : ℝ → ℝ) x * ψ x := by
      rw [← hlhs_w, hweak, hrhs_w, hfub]
    obtain ⟨M, hM⟩ := hψ_supp.exists_bound_of_continuous hψ_cd.continuous
    have hint_mul : ∀ g : ℝ → ℝ, IntegrableOn g (Ioc 0 T) volume →
        IntegrableOn (fun x ↦ g x * ψ x) (Ioc 0 T) volume := fun g hg ↦
      (hg.norm.const_mul (max M 0)).mono'
        (hg.aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((show |ψ x| ≤ M by simpa [Real.norm_eq_abs] using hM x).trans (le_max_left _ _))
            (abs_nonneg _))
    have hzero_compl : ∫ x in (Ioc 0 T)ᶜ, ψ x • f x = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hnt : x ∉ tsupport ψ := fun hm ↦ hx (Ioo_subset_Ioc_self (hψ_sub hm))
      rw [image_eq_zero_of_notMem_tsupport hnt, zero_smul]
    have hint_all : Integrable (fun x ↦ ψ x • f x) volume := by
      rw [← integrableOn_univ, ← union_compl_self (Ioc 0 T)]
      refine IntegrableOn.union ?_ ?_
      · simpa [smul_eq_mul, mul_comm] using hint_mul f hf_int
      · exact integrableOn_zero.congr_fun (fun x hx ↦ by
          have hnt : x ∉ tsupport ψ := fun hm ↦ hx (Ioo_subset_Ioc_self (hψ_sub hm))
          rw [image_eq_zero_of_notMem_tsupport hnt, zero_smul]) measurableSet_Ioc.compl
    rw [← integral_add_compl measurableSet_Ioc hint_all, hzero_compl, add_zero]
    have h1 : IntegrableOn (fun x ↦ ((u : ℝ → ℝ) x - c) * ψ x) (Ioc 0 T) volume :=
      hint_mul (fun x ↦ (u : ℝ → ℝ) x - c)
        ((hint_orlicz u).sub (integrableOn_const (hs := measure_Ioc_lt_top.ne)))
    have h2 : IntegrableOn (fun x ↦ rlIntegralLeft α 0 (w : ℝ → ℝ) x * ψ x) (Ioc 0 T) volume :=
      hint_mul (rlIntegralLeft α 0 (w : ℝ → ℝ)) (Integrable.congr (hint_orlicz Iw) hIw_ae)
    have hsub_eq : ∫ x in Ioc 0 T, ψ x • f x =
        (∫ x in Ioc 0 T, ((u : ℝ → ℝ) x - c) * ψ x) -
          ∫ x in Ioc 0 T, rlIntegralLeft α 0 (w : ℝ → ℝ) x * ψ x := by
      rw [← integral_sub h1 h2]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      dsimp [f]; ring
    rw [hsub_eq, hpair_eq, sub_self]
  have hae : ae (intervalMeasure T) = ae (volume.restrict (Ioc 0 T)) :=
    congrArg ae (intervalMeasure_def T)
  change ∀ᶠ x in ae (intervalMeasure T),
    (u : ℝ → ℝ) x = c + rlIntegralLeft α 0 (w : ℝ → ℝ) x
  rw [hae, ae_restrict_iff' measurableSet_Ioc]
  have hioo_ae : ∀ᵐ x ∂volume, x ∈ Ioc 0 T → x ∈ Ioo 0 T := by
    filter_upwards [Ioo_ae_eq_Ioc] with x hx hmem; exact hx.mpr hmem
  filter_upwards [hae_ioo, hioo_ae] with x hx1 hx2 hmem
  linarith [hx1 (hx2 hmem)]

/-- **Supercritical injectivity of `CaputoOrliczSpace.val`**: when `0 < α < 1`, `0 < T`,
`HasScalingBounds G gMin gMax` with `1 < gMin ≤ gMax`, and `1 < α * gMin`, the projection
`CaputoOrliczSpace.val : CaputoOrliczSpace α T G → OrliczSpace ℝ G (intervalMeasure T)` is
injective, so every element of `CaputoOrliczSpace α T G` is uniquely determined by its underlying
`L^G` function (and has a unique initial trace `c`). -/
theorem caputoOrliczSpace_val_injective {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {G : ℝ → ℝ} [Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) :
    Function.Injective (CaputoOrliczSpace.val (α := α) (T := T) (G := G)) := by
  intro v₁ v₂ hval
  set d : CaputoOrliczSpace α T G := v₁ - v₂
  have hd_val : CaputoOrliczSpace.val d = 0 := by
    change CaputoOrliczSpace.val (v₁ - v₂) = 0
    rw [CaputoOrliczSpace.val_sub, hval, sub_self]
  obtain ⟨c, hc_init, hae⟩ :=
    caputoOrliczSpace_val_ae_eq_const_add_rlIntegralLeft hα0 hα1 hT d
  let gCont : C(Icc (0 : ℝ) T, ℝ) :=
    ContinuousMap.const (Icc (0 : ℝ) T) c +
      rlIntegralLeftCont hα0 hα1 hT G hsc hgMin1 hgMinMax hαg (CaputoOrliczSpace.caputoDeriv d)
  have hg_ae_zero : ∀ᵐ x ∂volume, x ∈ Ioo 0 T →
      c + rlIntegralLeft α 0 (CaputoOrliczSpace.caputoDeriv d : ℝ → ℝ) x = 0 := by
    have h0 : (CaputoOrliczSpace.val d : ℝ → ℝ) =ᵐ[intervalMeasure T] 0 := by
      rw [hd_val]; exact OrliczSpace.coeFn_zero
    have heq' : (fun x ↦ c + rlIntegralLeft α 0 (CaputoOrliczSpace.caputoDeriv d : ℝ → ℝ) x) =ᵐ[
        volume.restrict (Ioc 0 T)] 0 := by
      convert hae.symm.trans h0 using 1; exact congrArg ae (intervalMeasure_def T).symm
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at heq'
    filter_upwards [heq'] with x hx hmem
    exact hx (Ioo_subset_Ioc_self hmem)
  have hg_zero_Ioo : ∀ x, ∀ hx : x ∈ Ioo (0 : ℝ) T, gCont ⟨x, Ioo_subset_Icc_self hx⟩ = 0 := by
    intro x hx
    by_contra hne
    have hopen : IsOpen {y : Icc (0 : ℝ) T | gCont y ≠ 0} :=
      isOpen_ne_fun gCont.continuous continuous_const
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨δ, hδ_pos, hball⟩ := hopen ⟨x, Ioo_subset_Icc_self hx⟩ hne
    let r := min (δ / 2) (min x (T - x))
    have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (lt_min hx.1 (sub_pos.2 hx.2))
    have hsub_ioo : Ioo (x - r) (x + r) ⊆ Ioo 0 T := fun y hy ↦
      ⟨by linarith [hy.1, min_le_right (δ / 2) (min x (T - x)), min_le_left x (T - x)],
       by linarith [hy.2, min_le_right (δ / 2) (min x (T - x)), min_le_right x (T - x)]⟩
    have hpos_meas : 0 < volume (Ioo (x - r) (x + r)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith)
    have hzero_on : ∀ᵐ y ∂(volume.restrict (Ioo (x - r) (x + r))), False := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hg_ae_zero] with y hy hmem
      have hy_ioo := hsub_ioo hmem
      have hdist : dist (⟨y, Ioo_subset_Icc_self hy_ioo⟩ : Icc (0 : ℝ) T)
          ⟨x, Ioo_subset_Icc_self hx⟩ < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        have hr_le : r ≤ δ / 2 := min_le_left _ _
        exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hne_y : gCont ⟨y, Ioo_subset_Icc_self hy_ioo⟩ ≠ 0 := hball hdist
      have heq_y : gCont ⟨y, Ioo_subset_Icc_self hy_ioo⟩ =
          c + rlIntegralLeft α 0 (CaputoOrliczSpace.caputoDeriv d : ℝ → ℝ) y := by
        simp [gCont]
      exact hne_y (heq_y.trans (hy hy_ioo))
    have hmeas_zero : volume (Ioo (x - r) (x + r)) = 0 := by
      rw [← Measure.restrict_apply_univ (s := Ioo (x - r) (x + r))]
      exact measure_mono_null (fun _ _ ↦ id) (ae_iff.1 hzero_on)
    exact hpos_meas.ne' hmeas_zero
  have hc0 : c = 0 := by
    have hseq : Tendsto (fun n : ℕ ↦ (⟨T / (n + 2 : ℝ),
        ⟨by positivity, div_le_self hT.le (by linarith)⟩⟩ : Icc (0 : ℝ) T))
        atTop (𝓝 ⟨0, ⟨le_rfl, hT.le⟩⟩) := by
      rw [tendsto_subtype_rng]
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.div_atTop h1
    have hlim1 : Tendsto (fun n : ℕ ↦ gCont ⟨T / (n + 2 : ℝ),
        ⟨by positivity, div_le_self hT.le (by linarith)⟩⟩) atTop (𝓝 (gCont ⟨0, ⟨le_rfl, hT.le⟩⟩)) :=
      gCont.continuous.continuousAt.tendsto.comp hseq
    have hlim2 : Tendsto (fun n : ℕ ↦ gCont ⟨T / (n + 2 : ℝ),
        ⟨by positivity, div_le_self hT.le (by linarith)⟩⟩) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr fun n ↦ (hg_zero_Ioo (T / (n + 2 : ℝ)) ?_).symm
      exact ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by nlinarith)⟩
    have h0 := tendsto_nhds_unique hlim1 hlim2
    simpa [gCont] using h0
  rw [hc0, hd_val] at hc_init
  have hd_der : CaputoOrliczSpace.caputoDeriv d = 0 :=
    HasWeakCaputoDerivWithInit.unique hc_init HasWeakCaputoDerivWithInit.zero
  have hd_zero : d = 0 := by
    apply CaputoOrliczSpace.ext
    · simpa using hd_val
    · simpa using hd_der
  exact sub_eq_zero.1 hd_zero

end FullSpaceRepresentationAndInjectivity

end Papers.arxiv_2408_01842
