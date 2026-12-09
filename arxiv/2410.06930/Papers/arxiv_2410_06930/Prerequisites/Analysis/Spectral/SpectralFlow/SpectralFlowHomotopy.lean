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

public import PaperLib.Analysis.Spectral.SpectralFlow.Hilbertable
public import PaperLib.Analysis.Spectral.SpectralFlow.FiniteDimInertia
public import Papers.arxiv_2410_06930.Prerequisites.Analysis.Spectral.SpectralFlow.SchurSpectralFlow
public import PaperLib.Analysis.Spectral.HilbertInertia
public import PaperLib.Analysis.Spectral.VariationalInertia
public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Fredholm.SmallPerturbation

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.Fredholm.Prod
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Homotopy, Congruence, and Direct-Sum Properties of Schur Spectral Flow

Develops the Morse-index difference formula on essentially positive paths, vanishing on invertible
and constant-nullity paths, concatenation additivity, orientation reversal, direct-sum additivity,
two-parameter rectangle homotopy invariance, congruence invariance, compact-endpoint perturbation
invariance, and inner-product independence of `ContinuousLinearMap.bilinSpectralFlow`.

## Main declarations

* `ContinuousLinearMap.rieszCongrBilinCLM`: continuous Riesz representation of pullback
  bilinear forms along an equivalence `H ≃L[ℝ] E`.
* `ContinuousLinearMap.spectralFlow_eq_negInertia_sub`,
  `ContinuousLinearMap.spectralFlow_eq_zero_of_isInvertible`,
  `ContinuousLinearMap.spectralFlow_eq_zero_of_const_nullity`:
  essentially positive Morse-index difference and vanishing on invertible/constant-nullity paths.
* `ContinuousLinearMap.spectralFlow_add_adjacent`, `ContinuousLinearMap.spectralFlow_rev`,
  `ContinuousLinearMap.spectralFlow_congr_eqOn`, `ContinuousLinearMap.spectralFlow_const`,
  `ContinuousLinearMap.spectralFlow_const_zero`:
  path concatenation additivity, orientation reversal, congruence on intervals, and constant paths.
* `ContinuousLinearMap.spectralFlow_prod`: additivity under orthogonal direct sums.
* `ContinuousLinearMap.spectralFlow_rectangle_boundary`,
  `ContinuousLinearMap.spectralFlow_eq_of_homotopy`:
  boundary vanishing on rectangles and fixed-endpoint homotopy invariance.
* `ContinuousLinearMap.spectralFlow_congr`,
  `ContinuousLinearMap.bilinSpectralFlow_eq_spectralFlow`,
  `ContinuousLinearMap.bilinSpectralFlow_add_adjacent`,
  `ContinuousLinearMap.bilinSpectralFlow_const_zero`,
  `ContinuousLinearMap.spectralFlow_add_compact_of_eq_endpoints`:
  congruence invariance, Hilbertable inner-product independence, and compact-endpoint stability.
-/

@[expose] public section
noncomputable section

open Module Submodule Topology Filter SpectralFlow
open LinearMap (BilinForm)

namespace ContinuousLinearMap

section RieszCongr
open scoped InnerProductSpace

/-- Continuous linear map sending a continuous bilinear form `B : E →L[ℝ] E →L[ℝ] ℝ` to the
Riesz operator `(B.congrBilin e).rieszOp : H →L[ℝ] H` along `e : H ≃L[ℝ] E`. -/
def rieszCongrBilinCLM {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (e : H ≃L[ℝ] E) :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (H →L[ℝ] H) :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ (B.congrBilin e).rieszOp
      map_add' := fun B₁ B₂ ↦ ContinuousLinearMap.ext fun a ↦ ext_inner_right ℝ fun b ↦ by
        rw [inner_rieszOp_left, add_apply, inner_add_left, inner_rieszOp_left, inner_rieszOp_left]
        simp [congrBilin_apply]
      map_smul' := fun c B ↦ ContinuousLinearMap.ext fun a ↦ ext_inner_right ℝ fun b ↦ by
        rw [inner_rieszOp_left, smul_apply, inner_smul_left, inner_rieszOp_left]
        simp [congrBilin_apply] }
    (‖(e : H →L[ℝ] E)‖ ^ 2) fun B ↦
      opNorm_le_bound _ (by positivity) fun a ↦ by
        set w := (B.congrBilin e).rieszOp a
        change ‖w‖ ≤ ‖(e : H →L[ℝ] E)‖ ^ 2 * ‖B‖ * ‖a‖
        by_cases hw : w = 0
        · rw [hw, norm_zero]; positivity
        · have hsq : ‖w‖ ^ 2 ≤ ‖(e : H →L[ℝ] E)‖ ^ 2 * ‖B‖ * ‖a‖ * ‖w‖ := by
            rw [← real_inner_self_eq_norm_sq, inner_rieszOp_left, congrBilin_apply]
            calc B (e a) (e w)
                ≤ ‖B (e a) (e w)‖ := Real.le_norm_self _
              _ ≤ ‖B‖ * ‖e a‖ * ‖e w‖ :=
                  (ContinuousLinearMap.le_opNorm (B (e a)) _).trans
                    ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm B _)
                      (norm_nonneg _)).trans_eq (by ring))
              _ ≤ ‖B‖ * (‖(e : H →L[ℝ] E)‖ * ‖a‖) * (‖(e : H →L[ℝ] E)‖ * ‖w‖) := by
                  gcongr <;> exact ContinuousLinearMap.le_opNorm (e : H →L[ℝ] E) _
              _ = ‖(e : H →L[ℝ] E)‖ ^ 2 * ‖B‖ * ‖a‖ * ‖w‖ := by ring
          have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
          nlinarith [sq ‖w‖]

/-- Definitional unfolding of `ContinuousLinearMap.rieszCongrBilinCLM`. -/
theorem rieszCongrBilinCLM_def {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (e : H ≃L[ℝ] E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    rieszCongrBilinCLM e B = (B.congrBilin e).rieszOp := rfl

/-- Evaluation formula for `ContinuousLinearMap.rieszCongrBilinCLM`. -/
@[simp, grind =] theorem rieszCongrBilinCLM_apply {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : H ≃L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    rieszCongrBilinCLM e B = (B.congrBilin e).rieszOp := rfl

end RieszCongr

section SpectralFlowHomotopy

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma abs_inner_apply_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : E →L[ℝ] E) (u : E) : |⟪u, S u⟫_ℝ| ≤ ‖S‖ * ‖u‖ ^ 2 :=
  (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (S.le_opNorm u) (norm_nonneg _)).trans_eq (by ring))

private lemma negInertia_eventually_eq_of_isInvertible {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] {T₀ : G →L[ℝ] G}
    (hSA : IsSelfAdjoint T₀) (hInv : T₀.IsInvertible) :
    ∀ᶠ T : G →L[ℝ] G in 𝓝 T₀, T.negInertia = T₀.negInertia := by
  obtain ⟨e₀, rfl⟩ := hInv
  have h0 : (0 : ℝ) ∉ spectrum ℝ (e₀ : G →L[ℝ] G) :=
    (spectrum.zero_notMem_iff ℝ).mpr ((ContinuousLinearEquiv.unitsEquiv ℝ G).symm e₀).isUnit
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.mem_nhds_iff.mp ((spectrum.isClosed (e₀ : G →L[ℝ] G)).isOpen_compl.mem_nhds h0)
  have hspec_abs : ∀ x ∈ spectrum ℝ (e₀ : G →L[ℝ] G), δ ≤ |x| := fun x hx ↦
    not_lt.mp fun hlt ↦ hδ (by simpa [Real.dist_eq] using hlt) hx
  let T₀ : G →L[ℝ] G := e₀
  have : IsSelfAdjoint T₀ := hSA
  let χp : ℝ → ℝ := fun x ↦ if 0 < x then 1 else 0
  let χm : ℝ → ℝ := fun x ↦ if x < 0 then 1 else 0
  have hχ_cont (χ : ℝ → ℝ) (c₁ c₂ : ℝ) (h1 : ∀ x, 0 < x → χ x = c₁) (h2 : ∀ x, x < 0 → χ x = c₂) :
      ContinuousOn χ (spectrum ℝ T₀) :=
    (ContinuousOn.union_of_isOpen (continuousOn_const.congr fun x hx ↦ h1 x hx)
      (continuousOn_const.congr fun x hx ↦ h2 x hx) isOpen_Ioi isOpen_Iio).mono fun x hx ↦ by
      rcases lt_or_gt_of_ne (show x ≠ 0 from fun h ↦ h0 (h ▸ hx)) with h | h
      exacts [Or.inr h, Or.inl h]
  have hχp_cont : ContinuousOn χp (spectrum ℝ T₀) := hχ_cont χp 1 0
    (fun _ h ↦ ite_eq_left_iff.mpr fun hn ↦ (hn h).elim)
    (fun _ h ↦ ite_eq_right_iff.mpr fun hp ↦ (not_lt_of_gt h hp).elim)
  have hχm_cont : ContinuousOn χm (spectrum ℝ T₀) := hχ_cont χm 0 1
    (fun _ h ↦ ite_eq_right_iff.mpr fun hn ↦ (not_lt_of_gt h hn).elim)
    (fun _ h ↦ ite_eq_left_iff.mpr fun hp ↦ (hp h).elim)
  let Pp : G →L[ℝ] G := cfc χp T₀; let Pm : G →L[ℝ] G := cfc χm T₀
  have hsum1 : Pp + Pm = 1 := by
    rw [← cfc_add (a := T₀) χp χm hχp_cont hχm_cont, ← cfc_one (R := ℝ) T₀]
    refine cfc_congr fun x hx ↦ ?_
    rcases lt_or_gt_of_ne (show x ≠ 0 from fun h ↦ h0 (h ▸ hx)) with h | h <;>
      simp [χp, χm, h, not_lt_of_gt h]
  have hPm_idem : Pm * Pm = Pm := by
    rw [← cfc_mul (a := T₀) χm χm hχm_cont hχm_cont]
    exact cfc_congr fun x _ ↦ by dsimp only [Pi.mul_apply, χm]; split_ifs <;> simp
  have hproj_bound (χ : ℝ → ℝ) (hχ : ContinuousOn χ (spectrum ℝ T₀)) (sgn : ℝ)
      (hidem : ∀ x, χ x * χ x = χ x)
      (hspec_le : ∀ x ∈ spectrum ℝ T₀, δ * χ x ≤ sgn * x * χ x) (v : G) :
      δ * ⟪cfc χ T₀ v, cfc χ T₀ v⟫_ℝ ≤ sgn * ⟪cfc χ T₀ v, T₀ (cfc χ T₀ v)⟫_ℝ := by
    let P := cfc χ T₀; have hP_sa : IsSelfAdjoint P := cfc_predicate χ T₀
    have hP_idem : P * P = P := by
      rw [← cfc_mul (a := T₀) χ χ hχ hχ]; exact cfc_congr fun x _ ↦ hidem x
    have hle : δ • P ≤ (sgn • T₀) * P := by
      rw [← cfc_const_mul (a := T₀) δ χ hχ,
        ← show cfc (fun x ↦ sgn * id x * χ x) T₀ = (sgn • T₀) * P by
          rw [cfc_mul (a := T₀) (fun x ↦ sgn * id x) χ (continuousOn_const.mul continuousOn_id) hχ,
            cfc_const_mul (a := T₀) sgn id continuousOn_id, cfc_id ℝ T₀]]
      exact cfc_mono hspec_le (continuousOn_const.mul hχ)
        ((continuousOn_const.mul continuousOn_id).mul hχ)
    have hpos := (nonneg_iff_isPositive.mp (sub_nonneg.mpr hle)).re_inner_nonneg_left v
    simp only [RCLike.re_to_real, sub_apply, smul_apply, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, sub_nonneg] at hpos
    have hlhs : ⟪P v, v⟫_ℝ = ⟪P v, P v⟫_ℝ := by
      rw [← adjoint_inner_left P, hP_sa.adjoint_eq]
      exact congrArg (⟪·, v⟫_ℝ) (DFunLike.congr_fun hP_idem v).symm
    have hcomm : P * T₀ = T₀ * P := by
      rw [← cfc_id ℝ T₀, ← cfc_mul (a := T₀) χ id hχ continuousOn_id,
        ← cfc_mul (a := T₀) id χ continuousOn_id hχ]
      exact cfc_congr fun x _ ↦ mul_comm (χ x) x
    have hrhs : ⟪((sgn • T₀) * P) v, v⟫_ℝ = sgn * ⟪P v, T₀ (P v)⟫_ℝ := by
      change ⟪sgn • T₀ (P v), v⟫_ℝ = sgn * ⟪P v, T₀ (P v)⟫_ℝ; rw [real_inner_smul_left]; congr 1
      calc ⟪T₀ (P v), v⟫_ℝ = ⟪(T₀ * P) (P v), v⟫_ℝ :=
            congrArg (⟪T₀ ·, v⟫_ℝ) (DFunLike.congr_fun hP_idem.symm v)
        _ = ⟪(P * T₀) (P v), v⟫_ℝ := by rw [hcomm]
        _ = ⟪P.adjoint (T₀ (P v)), v⟫_ℝ := by rw [hP_sa.adjoint_eq]; rfl
        _ = ⟪P v, T₀ (P v)⟫_ℝ := (adjoint_inner_left P _ _).trans (real_inner_comm _ _)
    rwa [hlhs, hrhs] at hpos
  have hPp_bound (v : G) : δ * ⟪Pp v, Pp v⟫_ℝ ≤ ⟪Pp v, T₀ (Pp v)⟫_ℝ := by
    simpa [Pp] using hproj_bound χp hχp_cont 1 (fun x ↦ by dsimp only [χp]; split_ifs <;> simp)
      (fun x hx ↦ by
        have habs := hspec_abs x hx; dsimp only [χp]
        split_ifs with h
        · rw [abs_of_pos h] at habs; linarith
        · simp) v
  have hPm_bound (v : G) : δ * ⟪Pm v, Pm v⟫_ℝ ≤ -⟪Pm v, T₀ (Pm v)⟫_ℝ := by
    simpa [Pm] using hproj_bound χm hχm_cont (-1) (fun x ↦ by dsimp only [χm]; split_ifs <;> simp)
      (fun x hx ↦ by
        have habs := hspec_abs x hx; dsimp only [χm]
        split_ifs with h
        · rw [abs_of_neg h] at habs; linarith
        · simp) v
  let S_inf : ℕ∞ := ⨆ (W : Submodule ℝ G) (_ : FiniteDimensional ℝ W) (_ : ∀ w ∈ W, Pm w = w),
      (Module.finrank ℝ W : ℕ∞)
  have hsub_inner (A B : G →L[ℝ] G) (u : G) : ⟪u, A u⟫_ℝ = ⟪u, B u⟫_ℝ + ⟪u, (A - B) u⟫_ℝ := by
    rw [← inner_add_right, sub_apply, add_sub_cancel]
  have hball_eq (T : G →L[ℝ] G) (hT : ‖T - T₀‖ < δ / 2) : T.negInertia = S_inf := by
    refine le_antisymm ?_ ?_
    · rw [negInertia_le_iff]; intro V hfinV hNegV
      have hinj : Function.Injective (Pm.toLinearMap.domRestrict V) :=
        (injective_iff_map_eq_zero _).mpr fun v hv ↦ by
          by_contra hvne; have hv0 : v.1 ≠ 0 := fun h ↦ hvne (Subtype.ext h)
          have hPpv : Pp v.1 = v.1 := by
            have h1 : (Pp + Pm) v.1 = v.1 := by rw [hsum1, one_apply_eq_self]
            rwa [add_apply, show Pm v.1 = 0 from hv, add_zero] at h1
          have hposP := hPp_bound v.1; rw [hPpv, real_inner_self_eq_norm_sq] at hposP
          have := neg_le_of_abs_le (abs_inner_apply_le (T - T₀) v.1)
          have := sq_pos_of_pos (norm_pos_iff.mpr hv0); have hlt := hNegV v.1 v.2 hv0
          rw [innerBilinForm_apply, hsub_inner T T₀] at hlt; nlinarith
      rw [show Module.finrank ℝ V = Module.finrank ℝ ↥(V.map Pm.toLinearMap) by
        rw [← show LinearMap.range (Pm.toLinearMap.domRestrict V) = V.map Pm.toLinearMap by
          ext x; simp]
        exact (LinearMap.finrank_range_of_inj hinj).symm]
      exact le_iSup_of_le (V.map Pm.toLinearMap) <| le_iSup_of_le (Module.Finite.map V _) <|
        le_iSup_of_le (by rintro _ ⟨v, _, rfl⟩; change (Pm * Pm) v = Pm v; rw [hPm_idem]) le_rfl
    · refine iSup₂_le fun W hfinW ↦ iSup_le fun hPmW ↦ le_negInertia_of_isNegDefOn hfinW
        fun w hw hwne ↦ ?_
      have hnegM := hPm_bound w; rw [hPmW w hw, real_inner_self_eq_norm_sq] at hnegM
      have := le_of_abs_le (abs_inner_apply_le (T - T₀) w)
      have := sq_pos_of_pos (norm_pos_iff.mpr hwne)
      rw [innerBilinForm_apply, hsub_inner T T₀]; nlinarith
  filter_upwards [Metric.ball_mem_nhds T₀ (half_pos hδpos)] with T hT
  rw [hball_eq T (by simpa [dist_eq_norm] using hT), hball_eq T₀ (by simpa using half_pos hδpos)]

private lemma negInertia_const_on_isPreconnected_isInvertible {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] {s : Set ℝ} (hs : IsPreconnected s)
    {A : ℝ → G →L[ℝ] G} (hcont : ContinuousOn A s)
    (hSA : ∀ t ∈ s, IsSelfAdjoint (A t)) (hInv : ∀ t ∈ s, (A t).IsInvertible)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) : (A t₁).negInertia = (A t₂).negInertia := by
  let _ : TopologicalSpace ℕ∞ := ⊥; have : DiscreteTopology ℕ∞ := ⟨rfl⟩
  exact hs.constant (f := fun t ↦ (A t).negInertia)
    (fun t₀ ht₀ ↦ tendsto_const_nhds.congr' (EventuallyEq.symm ((hcont t₀ ht₀).eventually
      (negInertia_eventually_eq_of_isInvertible (hSA t₀ ht₀) (hInv t₀ ht₀))))) ht₁ ht₂

/-- On an essentially positive path (`negInertia ≠ ⊤` pointwise), spectral flow equals the
difference of the total negative inertia indices at the endpoints. -/
theorem spectralFlow_eq_negInertia_sub {L : ℝ → H →L[ℝ] H} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn L (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L s) ∧ (L s).IsFredholm ∧ (L s).negInertia ≠ ⊤) :
    spectralFlow L a b = ((L a).negInertia.toNat : ℤ) - ((L b).negInertia.toNat : ℤ) := by
  obtain ⟨N, t, K, hPart⟩ := exists_isAdmissibleSchurPartition hab hcont
    (fun s hs ↦ ⟨(hFred s hs).1, (hFred s hs).2.1⟩)
  rw [spectralFlow_eq_sum_schur hab hcont (fun s hs ↦ ⟨(hFred s hs).1, (hFred s hs).2.1⟩) hPart]
  have hstep (i : Fin N) :
      (((schurComplementOp (L (t i.castSucc)) (K i)).negInertia.toNat : ℤ) -
        ((schurComplementOp (L (t i.succ)) (K i)).negInertia.toNat : ℤ)) =
      ((L (t i.castSucc)).negInertia.toNat : ℤ) - ((L (t i.succ)).negInertia.toNat : ℤ) := by
    have : FiniteDimensional ℝ (K i) := (hPart.2.2.2 i _ (Set.left_mem_Icc.mpr (hPart.2.2.1 i))).1
    have : CompleteSpace (K i) := FiniteDimensional.completeSpace ℝ (K i)
    have hsub_i := subinterval_subset_Icc hPart.1 hPart.2.1 hPart.2.2.1 i
    have hD_eq := negInertia_const_on_isPreconnected_isInvertible
      (s := Set.Icc (t i.castSucc) (t i.succ)) isPreconnected_Icc
      (continuous_const.continuousOn.clm_comp
        ((hcont.mono hsub_i).clm_comp continuous_const.continuousOn))
      (fun s hs ↦ isSelfAdjoint_compress (hFred s (hsub_i hs)).1 (K i)ᗮ)
      (fun s hs ↦ (hPart.2.2.2 i s hs).2)
      (Set.left_mem_Icc.mpr (hPart.2.2.1 i)) (Set.right_mem_Icc.mpr (hPart.2.2.1 i))
    have hadd (s : ℝ) (hs : s ∈ Set.Icc (t i.castSucc) (t i.succ)) :
        (L s).negInertia.toNat = (schurComplementOp (L s) (K i)).negInertia.toNat +
          ((K i)ᗮ.orthogonalProjectionOnto ∘L L s ∘L (K i)ᗮ.subtypeL).negInertia.toNat := by
      have heq := negInertia_eq_add_schurComplementOp (hFred s (hsub_i hs)).1 (hPart.2.2.2 i s hs)
      have hfin := WithTop.add_ne_top.mp (heq ▸ (hFred s (hsub_i hs)).2.2)
      rw [heq, ENat.toNat_add hfin.1 hfin.2]
    have h1 := hadd (t i.castSucc) (Set.left_mem_Icc.mpr (hPart.2.2.1 i))
    have h2 := hadd (t i.succ) (Set.right_mem_Icc.mpr (hPart.2.2.1 i)); rw [hD_eq] at h1; omega
  rw [Finset.sum_congr rfl fun i _ ↦ hstep i,
    fin_sum_sub N (fun j : Fin (N + 1) ↦ ((L (t j)).negInertia.toNat : ℤ)), hPart.1, hPart.2.1]

/-- Spectral flow vanishes along a path of self-adjoint Fredholm operators with constant kernel
dimension. -/
theorem spectralFlow_eq_zero_of_const_nullity {L : ℝ → H →L[ℝ] H} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn L (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L s) ∧ (L s).IsFredholm)
    (hker : ∀ s₁ ∈ Set.Icc a b, ∀ s₂ ∈ Set.Icc a b,
      Module.finrank ℝ (L s₁).ker = Module.finrank ℝ (L s₂).ker) :
    spectralFlow L a b = 0 := by
  obtain ⟨N, t, K, hPart⟩ := exists_isAdmissibleSchurPartition hab hcont hFred
  rw [spectralFlow_eq_sum_schur hab hcont hFred hPart]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have : FiniteDimensional ℝ (K i) := (hPart.2.2.2 i _ (Set.left_mem_Icc.mpr (hPart.2.2.1 i))).1
  have : CompleteSpace (K i) := FiniteDimensional.completeSpace ℝ (K i)
  have hsub_i := subinterval_subset_Icc hPart.1 hPart.2.1 hPart.2.2.1 i
  have hconst := negInertia_toNat_const_of_const_nullity isPreconnected_Icc
    (fun s hs ↦ (continuousAt_schurComplementOp (hPart.2.2.2 i s hs)).comp_continuousWithinAt
        ((hcont.mono hsub_i) s hs))
    (fun s hs ↦ isSelfAdjoint_schurComplementOp (hFred s (hsub_i hs)).1 (hPart.2.2.2 i s hs))
    (fun s₁ hs₁ s₂ hs₂ ↦ by
      dsimp only [Function.comp_apply]
      rw [(kerSchurComplementEquiv (L s₁) (K i) (hPart.2.2.2 i s₁ hs₁)).finrank_eq,
        (kerSchurComplementEquiv (L s₂) (K i) (hPart.2.2.2 i s₂ hs₂)).finrank_eq]
      exact hker s₁ (hsub_i hs₁) s₂ (hsub_i hs₂))
    (Set.left_mem_Icc.mpr (hPart.2.2.1 i)) (Set.right_mem_Icc.mpr (hPart.2.2.1 i))
  dsimp only [Function.comp_apply] at hconst; omega

/-- Spectral flow vanishes along a path of invertible self-adjoint Fredholm operators. -/
theorem spectralFlow_eq_zero_of_isInvertible {L : ℝ → H →L[ℝ] H} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn L (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L s) ∧ (L s).IsFredholm)
    (hInv : ∀ s ∈ Set.Icc a b, (L s).IsInvertible) :
    spectralFlow L a b = 0 :=
  spectralFlow_eq_zero_of_const_nullity hab hcont hFred fun s₁ hs₁ s₂ hs₂ ↦ by
    have h0 (s : ℝ) (hs : s ∈ Set.Icc a b) : (L s).ker = ⊥ := by
      obtain ⟨e, he⟩ := hInv s hs
      exact (Submodule.eq_bot_iff _).mpr fun x hx ↦
        e.injective (by rw [map_zero]; change (e : H →L[ℝ] H) x = 0; rw [he]; exact hx)
    rw [h0 s₁ hs₁, h0 s₂ hs₂]

/-- Additivity of spectral flow under concatenation of adjacent intervals `[a, c]` and `[c, b]`. -/
theorem spectralFlow_add_adjacent {L : ℝ → H →L[ℝ] H} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hcont : ContinuousOn L (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L s) ∧ (L s).IsFredholm) :
    spectralFlow L a b = spectralFlow L a c + spectralFlow L c b := by
  have hab := hac.trans hcb; have hFred1 := fun s hs ↦ hFred s (Set.Icc_subset_Icc_right hcb hs)
  have hFred2 := fun s hs ↦ hFred s (Set.Icc_subset_Icc_left hac hs)
  obtain ⟨N₁, t₁, K₁, hP₁⟩ :=
    exists_isAdmissibleSchurPartition hac (hcont.mono (Set.Icc_subset_Icc_right hcb)) hFred1
  obtain ⟨N₂, t₂, K₂, hP₂⟩ :=
    exists_isAdmissibleSchurPartition hcb (hcont.mono (Set.Icc_subset_Icc_left hac)) hFred2
  let t : Fin (N₁ + N₂ + 1) → ℝ := fun k ↦
    if hk : k.1 < N₁ then t₁ ⟨k.1, Nat.lt_succ_of_lt hk⟩ else t₂ ⟨k.1 - N₁, by omega⟩
  let K : Fin (N₁ + N₂) → Submodule ℝ H := Fin.addCases K₁ K₂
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
  have hPart : IsAdmissibleSchurPartition L a b (N₁ + N₂) t K := ⟨(ht_left 0).trans hP₁.1,
     (show t (Fin.last (N₁ + N₂)) = t (Fin.natAdd N₁ (Fin.last N₂)) from
       congrArg t (Fin.ext (by simp))).trans ((ht_right (Fin.last N₂)).trans hP₂.2.1),
     Fin.addCases (fun i ↦ by rw [(hcs i).1, (hcs i).2]; exact hP₁.2.2.1 i)
       (fun j ↦ by rw [(hsc j).1, (hsc j).2]; exact hP₂.2.2.1 j),
     Fin.addCases
       (fun i s hs ↦ by rw [(hcs i).1, (hcs i).2] at hs; simpa [K] using hP₁.2.2.2 i s hs)
       (fun j s hs ↦ by rw [(hsc j).1, (hsc j).2] at hs; simpa [K] using hP₂.2.2.2 j s hs)⟩
  rw [spectralFlow_eq_sum_schur hab hcont hFred hPart,
    spectralFlow_eq_sum_schur hac (hcont.mono (Set.Icc_subset_Icc_right hcb)) hFred1 hP₁,
    spectralFlow_eq_sum_schur hcb (hcont.mono (Set.Icc_subset_Icc_left hac)) hFred2 hP₂,
    Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [(hcs i).1, (hcs i).2, show K (Fin.castAdd N₂ i) = K₁ i from Fin.addCases_left i]
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [(hsc j).1, (hsc j).2, show K (Fin.natAdd N₁ j) = K₂ j from Fin.addCases_right j]

/-- Orientation reversal negates the spectral flow. -/
theorem spectralFlow_rev {L : ℝ → H →L[ℝ] H} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn L (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L s) ∧ (L s).IsFredholm) :
    spectralFlow (fun s ↦ L (a + b - s)) a b = -spectralFlow L a b := by
  obtain ⟨N, t, K, hPart⟩ := exists_isAdmissibleSchurPartition hab hcont hFred
  have hrev_map : Set.MapsTo (fun s ↦ a + b - s) (Set.Icc a b) (Set.Icc a b) :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hPart_rev : IsAdmissibleSchurPartition (fun s ↦ L (a + b - s)) a b N
      (fun i ↦ a + b - t i.rev) (fun i ↦ K i.rev) :=
    ⟨by simp [hPart.2.1], by simp [hPart.1],
     fun i ↦ by dsimp only; rw [Fin.rev_succ, Fin.rev_castSucc]; linarith [hPart.2.2.1 i.rev],
     fun i s hs ↦ by
       dsimp only at hs; rw [Fin.rev_succ, Fin.rev_castSucc] at hs
       exact hPart.2.2.2 i.rev (a + b - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
  have hcont_rev : ContinuousOn (fun s ↦ L (a + b - s)) (Set.Icc a b) :=
    hcont.comp ((continuousOn_const (c := a + b)).sub continuousOn_id) hrev_map
  rw [spectralFlow_eq_sum_schur hab hcont_rev
        (fun s hs ↦ hFred (a + b - s) (hrev_map hs)) hPart_rev,
    spectralFlow_eq_sum_schur hab hcont hFred hPart,
    ← Equiv.sum_comp Fin.revPerm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.revPerm_apply, sub_sub_cancel, sub_sub_cancel,
    show i.rev.castSucc.rev = i.succ by rw [Fin.rev_castSucc, Fin.rev_rev],
    show i.rev.succ.rev = i.castSucc by rw [Fin.rev_succ, Fin.rev_rev], Fin.rev_rev]; ring

/-- Spectral flow depends only on the values of the path on `[a, b]`. -/
theorem spectralFlow_congr_eqOn {L₁ L₂ : ℝ → H →L[ℝ] H} {a b : ℝ}
    (heq : Set.EqOn L₁ L₂ (Set.Icc a b)) : spectralFlow L₁ a b = spectralFlow L₂ a b := by
  by_cases h1 : a ≤ b ∧ ContinuousOn L₁ (Set.Icc a b) ∧
      ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L₁ s) ∧ (L₁ s).IsFredholm
  · obtain ⟨hab, hcont1, hFred1⟩ := h1
    obtain ⟨N, t, K, hPart⟩ := exists_isAdmissibleSchurPartition hab hcont1 hFred1
    have hsub := subinterval_subset_Icc hPart.1 hPart.2.1 hPart.2.2.1
    rw [spectralFlow_eq_sum_schur hab hcont1 hFred1 hPart,
      spectralFlow_eq_sum_schur hab (hcont1.congr heq.symm) (fun s hs ↦ heq hs ▸ hFred1 s hs)
        ⟨hPart.1, hPart.2.1, hPart.2.2.1, fun i s hs ↦ heq (hsub i hs) ▸ hPart.2.2.2 i s hs⟩]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [heq (hsub i (Set.left_mem_Icc.mpr (hPart.2.2.1 i))),
        heq (hsub i (Set.right_mem_Icc.mpr (hPart.2.2.1 i)))]
  · have h2 : ¬ (a ≤ b ∧ ContinuousOn L₂ (Set.Icc a b) ∧
        ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L₂ s) ∧ (L₂ s).IsFredholm) := fun h ↦
      h1 ⟨h.1, h.2.1.congr heq, fun s hs ↦ (heq hs).symm ▸ h.2.2 s hs⟩
    rw [spectralFlow_eq_zero_of_not h1, spectralFlow_eq_zero_of_not h2]

/-- Spectral flow along a constant operator path vanishes on `[a, b]`. -/
theorem spectralFlow_const (T : H →L[ℝ] H) (a b : ℝ) : spectralFlow (fun _ ↦ T) a b = 0 := by
  by_cases h : a ≤ b ∧ ContinuousOn (fun _ : ℝ ↦ T) (Set.Icc a b) ∧
      ∀ s ∈ Set.Icc a b, IsSelfAdjoint T ∧ T.IsFredholm
  · obtain ⟨hab, hcont, hFred⟩ := h
    obtain ⟨N, t, K, hPart⟩ := exists_isAdmissibleSchurPartition hab hcont hFred
    rw [spectralFlow_eq_sum_schur hab hcont hFred hPart]
    exact Finset.sum_eq_zero fun i _ ↦ sub_self _
  · exact spectralFlow_eq_zero_of_not h

private def prodSubmoduleEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K₁ : Submodule ℝ H₁) (K₂ : Submodule ℝ H₂) :
    WithLp 2 (K₁ × K₂) ≃ₗᵢ[ℝ]
      Submodule.map (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toLinearMap
        (K₁.prod K₂) where
  toFun u := ⟨WithLp.toLp 2 ((u.ofLp.1 : H₁), (u.ofLp.2 : H₂)),
    Submodule.mem_map.mpr ⟨((u.ofLp.1 : H₁), (u.ofLp.2 : H₂)), ⟨u.ofLp.1.2, u.ofLp.2.2⟩, rfl⟩⟩
  invFun w := WithLp.toLp 2
    (⟨w.1.ofLp.1, by
      obtain ⟨⟨x₁, _⟩, ⟨h1, _⟩, heq⟩ := Submodule.mem_map.mp w.2
      exact (congrArg (fun z : WithLp 2 (H₁ × H₂) ↦ z.ofLp.1) heq) ▸ h1⟩,
     ⟨w.1.ofLp.2, by
      obtain ⟨⟨_, x₂⟩, ⟨_, h2⟩, heq⟩ := Submodule.mem_map.mp w.2
      exact (congrArg (fun z : WithLp 2 (H₁ × H₂) ↦ z.ofLp.2) heq) ▸ h2⟩)
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪WithLp.toLp 2 ((u.ofLp.1 : H₁), (u.ofLp.2 : H₂)),
      WithLp.toLp 2 ((u.ofLp.1 : H₁), (u.ofLp.2 : H₂))⟫_ℝ = ⟪u, u⟫_ℝ
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]; rfl

private lemma mem_prodSubmodule_orthogonal_fst {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K₁ : Submodule ℝ H₁) (K₂ : Submodule ℝ H₂)
    {w : WithLp 2 (H₁ × H₂)}
    (hw : w ∈ (Submodule.map (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toLinearMap
      (K₁.prod K₂))ᗮ) :
    w.ofLp.1 ∈ K₁ᗮ ∧ w.ofLp.2 ∈ K₂ᗮ := by
  have hw2 := (Submodule.mem_orthogonal _ w).mp hw
  refine ⟨(Submodule.mem_orthogonal K₁ _).mpr fun x₁ hx₁ ↦ ?_,
    (Submodule.mem_orthogonal K₂ _).mpr fun x₂ hx₂ ↦ ?_⟩
  · have h0 :=
      hw2 (WithLp.toLp 2 (x₁, 0)) (Submodule.mem_map.mpr ⟨(x₁, 0), ⟨hx₁, K₂.zero_mem⟩, rfl⟩)
    rw [WithLp.prod_inner_apply, inner_zero_left, add_zero] at h0; exact h0
  · have h0 :=
      hw2 (WithLp.toLp 2 (0, x₂)) (Submodule.mem_map.mpr ⟨(0, x₂), ⟨K₁.zero_mem, hx₂⟩, rfl⟩)
    rw [WithLp.prod_inner_apply, inner_zero_left, zero_add] at h0; exact h0

private def prodOrthogonalEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K₁ : Submodule ℝ H₁) (K₂ : Submodule ℝ H₂) :
    WithLp 2 (K₁ᗮ × K₂ᗮ) ≃ₗᵢ[ℝ]
      (Submodule.map (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toLinearMap
        (K₁.prod K₂))ᗮ where
  toFun u := ⟨WithLp.toLp 2 ((u.ofLp.1 : H₁), (u.ofLp.2 : H₂)), by
    rw [Submodule.mem_orthogonal]; rintro w ⟨⟨x₁, x₂⟩, ⟨hx1, hx2⟩, rfl⟩
    change ⟪WithLp.toLp 2 (x₁, x₂), WithLp.toLp 2 ((u.ofLp.1 : H₁), (u.ofLp.2 : H₂))⟫_ℝ = 0
    rw [WithLp.prod_inner_apply, Submodule.inner_right_of_mem_orthogonal hx1 u.ofLp.1.2,
      Submodule.inner_right_of_mem_orthogonal hx2 u.ofLp.2.2, add_zero]⟩
  invFun w := WithLp.toLp 2
    (⟨w.1.ofLp.1, (mem_prodSubmodule_orthogonal_fst K₁ K₂ w.2).1⟩,
     ⟨w.1.ofLp.2, (mem_prodSubmodule_orthogonal_fst K₁ K₂ w.2).2⟩)
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪WithLp.toLp 2 ((u.ofLp.1 : H₁), (u.ofLp.2 : H₂)),
      WithLp.toLp 2 ((u.ofLp.1 : H₁), (u.ofLp.2 : H₂))⟫_ℝ = ⟪u, u⟫_ℝ
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]; rfl

private lemma prodOrthogonalEquiv_conj_compress {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A₁ : H₁ →L[ℝ] H₁) (A₂ : H₂ →L[ℝ] H₂) (K₁ : Submodule ℝ H₁) (K₂ : Submodule ℝ H₂)
    [FiniteDimensional ℝ K₁] [FiniteDimensional ℝ K₂] :
    let K_P := Submodule.map
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toLinearMap (K₁.prod K₂)
    have : FiniteDimensional ℝ K_P := (prodSubmoduleEquiv K₁ K₂).toLinearEquiv.finiteDimensional
    let eO := (prodOrthogonalEquiv K₁ K₂).toContinuousLinearEquiv
    (eO.symm : K_Pᗮ →L[ℝ] WithLp 2 (K₁ᗮ × K₂ᗮ)) ∘L
      (K_Pᗮ.orthogonalProjectionOnto ∘L prodOp A₁ A₂ ∘L K_Pᗮ.subtypeL) ∘L
      (eO : WithLp 2 (K₁ᗮ × K₂ᗮ) →L[ℝ] K_Pᗮ) =
    prodOp (K₁ᗮ.orthogonalProjectionOnto ∘L A₁ ∘L K₁ᗮ.subtypeL)
      (K₂ᗮ.orthogonalProjectionOnto ∘L A₂ ∘L K₂ᗮ.subtypeL) := by
  intro K_P _
  have : FiniteDimensional ℝ K_P := (prodSubmoduleEquiv K₁ K₂).toLinearEquiv.finiteDimensional
  have : CompleteSpace K₁ := FiniteDimensional.completeSpace ℝ K₁
  have : CompleteSpace K₂ := FiniteDimensional.completeSpace ℝ K₂
  have : CompleteSpace K_P := FiniteDimensional.completeSpace ℝ K_P
  refine conj_isometry_eq_of_inner (prodOrthogonalEquiv K₁ K₂) _ _ fun u v ↦ ?_
  simp only [comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
  rw [orthProj_inner_subtype]
  change ⟪WithLp.toLp 2 (A₁ u.ofLp.1, A₂ u.ofLp.2),
    WithLp.toLp 2 ((v.ofLp.1 : H₁), (v.ofLp.2 : H₂))⟫_ℝ = _
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [prodOp_apply, WithLp.ofLp_toLp, comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, orthProj_inner_subtype]; rfl

/-- Additivity of spectral flow under direct sum (`ContinuousLinearMap.prodOp`) on
`WithLp 2 (H₁ × H₂)`. -/
theorem spectralFlow_prod {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {L₁ : ℝ → H₁ →L[ℝ] H₁} {L₂ : ℝ → H₂ →L[ℝ] H₂} {a b : ℝ} (hab : a ≤ b)
    (hcont₁ : ContinuousOn L₁ (Set.Icc a b)) (hcont₂ : ContinuousOn L₂ (Set.Icc a b))
    (hFred₁ : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L₁ s) ∧ (L₁ s).IsFredholm)
    (hFred₂ : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L₂ s) ∧ (L₂ s).IsFredholm) :
    spectralFlow (fun s ↦ prodOp (L₁ s) (L₂ s)) a b =
      spectralFlow L₁ a b + spectralFlow L₂ a b := by
  let eProd := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
  have hcontP : ContinuousOn (fun s ↦ prodOp (L₁ s) (L₂ s)) (Set.Icc a b) := by
    have h1 : ContinuousOn (fun s ↦ (eProd.symm : H₁ × H₂ →L[ℝ] WithLp 2 (H₁ × H₂)) ∘L
        ContinuousLinearMap.inl ℝ H₁ H₂ ∘L L₁ s ∘L WithLp.fstL 2 ℝ H₁ H₂) (Set.Icc a b) :=
      continuous_const.continuousOn.clm_comp
        (continuous_const.continuousOn.clm_comp (hcont₁.clm_comp continuous_const.continuousOn))
    have h2 : ContinuousOn (fun s ↦ (eProd.symm : H₁ × H₂ →L[ℝ] WithLp 2 (H₁ × H₂)) ∘L
        ContinuousLinearMap.inr ℝ H₁ H₂ ∘L L₂ s ∘L WithLp.sndL 2 ℝ H₁ H₂) (Set.Icc a b) :=
      continuous_const.continuousOn.clm_comp
        (continuous_const.continuousOn.clm_comp (hcont₂.clm_comp continuous_const.continuousOn))
    exact (h1.add h2).congr fun s _ ↦ ContinuousLinearMap.ext fun x ↦ eProd.injective
      (Prod.ext (by simp [eProd, prodOp_apply]) (by simp [eProd, prodOp_apply]))
  have hFredP : ∀ s ∈ Set.Icc a b,
      IsSelfAdjoint (prodOp (L₁ s) (L₂ s)) ∧ (prodOp (L₁ s) (L₂ s)).IsFredholm :=
    fun s hs ↦ ⟨isSelfAdjoint_prodOp (hFred₁ s hs).1 (hFred₂ s hs).1,
      (isFredholm_equiv_comp (f' := eProd.symm)).mpr
        (((hFred₁ s hs).2.prodMap (hFred₂ s hs).2).comp_equiv eProd)⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [spectralFlow_congr_eqOn (L₂ := fun _ ↦ prodOp (L₁ a) (L₂ a))
          fun s hs ↦ by obtain rfl := le_antisymm hs.1 hs.2; rfl,
      spectralFlow_congr_eqOn (L₁ := L₁) (L₂ := fun _ ↦ L₁ a)
        fun s hs ↦ by obtain rfl := le_antisymm hs.1 hs.2; rfl,
      spectralFlow_congr_eqOn (L₁ := L₂) (L₂ := fun _ ↦ L₂ a)
        fun s hs ↦ by obtain rfl := le_antisymm hs.1 hs.2; rfl,
      spectralFlow_const, spectralFlow_const, spectralFlow_const, add_zero]
  · obtain ⟨N₁, t₁, K₁, hP₁⟩ := exists_isAdmissibleSchurPartition hab hcont₁ hFred₁
    obtain ⟨N₂, t₂, K₂, hP₂⟩ := exists_isAdmissibleSchurPartition hab hcont₂ hFred₂
    let S : Finset ℝ := Finset.univ.image t₁ ∪ Finset.univ.image t₂
    have hR : S.card = (S.card - 1) + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr
      ⟨a, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hP₁.1⟩)⟩)).symm
    have hS_Icc : ∀ x ∈ S, x ∈ Set.Icc a b := by
      intro x hx; rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
        exact ⟨hP₁.1 ▸ Fin.monotone_iff_le_succ.mpr hP₁.2.2.1 (Fin.zero_le k),
          hP₁.2.1 ▸ Fin.monotone_iff_le_succ.mpr hP₁.2.2.1 (Fin.le_last k)⟩
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
        exact ⟨hP₂.1 ▸ Fin.monotone_iff_le_succ.mpr hP₂.2.2.1 (Fin.zero_le k),
          hP₂.2.1 ▸ Fin.monotone_iff_le_succ.mpr hP₂.2.2.1 (Fin.le_last k)⟩
    let v : Fin ((S.card - 1) + 1) → ℝ := fun j ↦ ((S.orderIsoOfFin hR) j).1
    obtain ⟨L₁', hPR₁, hSum₁⟩ := exists_refine_to_finset hlt hP₁ Finset.subset_union_left hS_Icc hR
    obtain ⟨L₂', hPR₂, hSum₂⟩ := exists_refine_to_finset hlt hP₂ Finset.subset_union_right hS_Icc hR
    let K_prod (i : Fin (S.card - 1)) : Submodule ℝ (WithLp 2 (H₁ × H₂)) :=
      Submodule.map eProd.symm.toLinearMap ((L₁' i).prod (L₂' i))
    have hstep (i : Fin (S.card - 1)) :
        (∀ s ∈ Set.Icc (v i.castSucc) (v i.succ),
          IsAdmissibleSchurSubspace (prodOp (L₁ s) (L₂ s)) (K_prod i)) ∧
        ∀ s ∈ Set.Icc (v i.castSucc) (v i.succ),
          ((schurComplementOp (prodOp (L₁ s) (L₂ s)) (K_prod i)).negInertia.toNat : ℤ) =
          ((schurComplementOp (L₁ s) (L₁' i)).negInertia.toNat : ℤ) +
          ((schurComplementOp (L₂ s) (L₂' i)).negInertia.toNat : ℤ) := by
      have hi_l := Set.left_mem_Icc.mpr (hPR₁.2.2.1 i)
      have : FiniteDimensional ℝ (L₁' i) := (hPR₁.2.2.2 i _ hi_l).1
      have : FiniteDimensional ℝ (L₂' i) := (hPR₂.2.2.2 i _ hi_l).1
      have : CompleteSpace (L₁' i) := FiniteDimensional.completeSpace ℝ (L₁' i)
      have : CompleteSpace (L₂' i) := FiniteDimensional.completeSpace ℝ (L₂' i)
      let eK := (prodSubmoduleEquiv (L₁' i) (L₂' i)).toContinuousLinearEquiv
      let eO := (prodOrthogonalEquiv (L₁' i) (L₂' i)).toContinuousLinearEquiv
      have hfin_prod : FiniteDimensional ℝ (K_prod i) :=
        (prodSubmoduleEquiv (L₁' i) (L₂' i)).toLinearEquiv.finiteDimensional
      have : CompleteSpace (K_prod i) := FiniteDimensional.completeSpace ℝ (K_prod i)
      have hAdm_i : ∀ s ∈ Set.Icc (v i.castSucc) (v i.succ),
          IsAdmissibleSchurSubspace (prodOp (L₁ s) (L₂ s)) (K_prod i) := fun s hs ↦
        ⟨hfin_prod, isInvertible_conj_cle eO
          (prodOrthogonalEquiv_conj_compress (L₁ s) (L₂ s) (L₁' i) (L₂' i))
          (isInvertible_prodOp (hPR₁.2.2.2 i s hs).2 (hPR₂.2.2.2 i s hs).2)⟩
      refine ⟨hAdm_i, fun s hs ↦ ?_⟩
      let S₁ := schurComplementOp (L₁ s) (L₁' i); let S₂ := schurComplementOp (L₂ s) (L₂' i)
      let D₁ := (L₁' i)ᗮ.orthogonalProjectionOnto ∘L L₁ s ∘L (L₁' i)ᗮ.subtypeL
      let D₂ := (L₂' i)ᗮ.orthogonalProjectionOnto ∘L L₂ s ∘L (L₂' i)ᗮ.subtypeL
      obtain ⟨eD₁, heD₁⟩ := (hPR₁.2.2.2 i s hs).2; obtain ⟨eD₂, heD₂⟩ := (hPR₂.2.2.2 i s hs).2
      have hS_conj :
          ContinuousLinearMap.adjoint (eK : WithLp 2 (L₁' i × L₂' i) →L[ℝ] K_prod i) ∘L
          schurComplementOp (prodOp (L₁ s) (L₂ s)) (K_prod i) ∘L
          (eK : WithLp 2 (L₁' i × L₂' i) →L[ℝ] K_prod i) = prodOp S₁ S₂ := by
        refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
        rw [comp_apply, comp_apply, adjoint_inner_left]
        let w₁ := -(D₁.inverse ((L₁' i)ᗮ.orthogonalProjectionOnto (L₁ s u.ofLp.1)))
        let w₂ := -(D₂.inverse ((L₂' i)ᗮ.orthogonalProjectionOnto (L₂ s u.ofLp.2)))
        have hw₁ : (L₁' i)ᗮ.orthogonalProjectionOnto (L₁ s ((u.ofLp.1 : H₁) + (w₁ : H₁))) = 0 := by
          rw [map_add, map_add]
          change (L₁' i)ᗮ.orthogonalProjectionOnto (L₁ s u.ofLp.1) + D₁ w₁ = 0
          dsimp only [w₁]; rw [map_neg, inverse_of_equiv_eq heD₁]; dsimp only [D₁]; rw [← heD₁]
          simp
        have hw₂ : (L₂' i)ᗮ.orthogonalProjectionOnto (L₂ s ((u.ofLp.2 : H₂) + (w₂ : H₂))) = 0 := by
          rw [map_add, map_add]
          change (L₂' i)ᗮ.orthogonalProjectionOnto (L₂ s u.ofLp.2) + D₂ w₂ = 0
          dsimp only [w₂]; rw [map_neg, inverse_of_equiv_eq heD₂]; dsimp only [D₂]; rw [← heD₂]
          simp
        have hwP : (K_prod i)ᗮ.orthogonalProjectionOnto
            (prodOp (L₁ s) (L₂ s) ((eK u : WithLp 2 (H₁ × H₂)) +
              (eO (WithLp.toLp 2 (w₁, w₂)) : WithLp 2 (H₁ × H₂)))) = 0 := by
          apply ext_inner_right ℝ; intro z; obtain ⟨y, rfl⟩ := eO.surjective z
          rw [orthProj_inner_subtype, inner_zero_left]
          change ⟪WithLp.toLp 2 (L₁ s ((u.ofLp.1 : H₁) + (w₁ : H₁)),
            L₂ s ((u.ofLp.2 : H₂) + (w₂ : H₂))),
            WithLp.toLp 2 ((y.ofLp.1 : H₁), (y.ofLp.2 : H₂))⟫_ℝ = 0
          rw [WithLp.prod_inner_apply]
          rw [← orthProj_inner_subtype, ← orthProj_inner_subtype, hw₁, hw₂]; simp
        rw [schurComplementOp_inner_of_orth_eq_zero (hAdm_i s hs)
          ((eK : WithLp 2 (↥(L₁' i) × ↥(L₂' i)) →L[ℝ] ↥(K_prod i)) u)
          ((eK : WithLp 2 (↥(L₁' i) × ↥(L₂' i)) →L[ℝ] ↥(K_prod i)) v) hwP]
        have hR_prod : ⟪prodOp S₁ S₂ u, v⟫_ℝ =
            ⟪S₁ u.ofLp.1, v.ofLp.1⟫_ℝ + ⟪S₂ u.ofLp.2, v.ofLp.2⟫_ℝ :=
          WithLp.prod_inner_apply _ _
        rw [hR_prod]
        dsimp only [S₁, S₂]
        rw [schurComplementOp_inner_of_orth_eq_zero (hPR₁.2.2.2 i s hs) u.ofLp.1 v.ofLp.1 hw₁,
          schurComplementOp_inner_of_orth_eq_zero (hPR₂.2.2.2 i s hs) u.ofLp.2 v.ofLp.2 hw₂]
        change ⟪WithLp.toLp 2 (L₁ s ((u.ofLp.1 : H₁) + (w₁ : H₁)),
            L₂ s ((u.ofLp.2 : H₂) + (w₂ : H₂))),
            WithLp.toLp 2 ((v.ofLp.1 : H₁), (v.ofLp.2 : H₂))⟫_ℝ = _
        exact WithLp.prod_inner_apply _ _
      have hneg_eq :
          (schurComplementOp (prodOp (L₁ s) (L₂ s)) (K_prod i)).negInertia =
            S₁.negInertia + S₂.negInertia := by
        rw [← negInertia_adjoint_comp_eq _ eK, hS_conj, negInertia_prodOp]
      rw [hneg_eq, ENat.toNat_add (finite_negInertia_of_finDim _) (finite_negInertia_of_finDim _),
        Nat.cast_add]
    rw [spectralFlow_eq_sum_schur hab hcontP hFredP
      ⟨hPR₁.1, hPR₁.2.1, hPR₁.2.2.1, fun i s hs ↦ (hstep i).1 s hs⟩]
    have hsumP : schurDiffSum (fun s ↦ prodOp (L₁ s) (L₂ s)) (S.card - 1) v K_prod =
        schurDiffSum L₁ (S.card - 1) v L₁' + schurDiffSum L₂ (S.card - 1) v L₂' := by
      rw [schurDiffSum_def, schurDiffSum_def, schurDiffSum_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h0 := (hstep i).2 (v i.castSucc) (Set.left_mem_Icc.mpr (hPR₁.2.2.1 i))
      have h1 := (hstep i).2 (v i.succ) (Set.right_mem_Icc.mpr (hPR₁.2.2.1 i)); omega
    change schurDiffSum (fun s ↦ prodOp (L₁ s) (L₂ s)) (S.card - 1) v K_prod =
      spectralFlow L₁ a b + spectralFlow L₂ a b
    rw [hsumP, hSum₁, hSum₂, spectralFlow_eq_sum_schur hab hcont₁ hFred₁ hP₁,
      spectralFlow_eq_sum_schur hab hcont₂ hFred₂ hP₂]; rfl

private lemma spectralFlow_rectangle_cell {F : ℝ × ℝ → H →L[ℝ] H} {x₀ x₁ y₀ y₁ : ℝ}
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (hcont : ContinuousOn F (Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁))
    (hFred : ∀ p ∈ Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁, IsSelfAdjoint (F p) ∧ (F p).IsFredholm)
    {K : Submodule ℝ H}
    (hAdm : ∀ p ∈ Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁, IsAdmissibleSchurSubspace (F p) K) :
    spectralFlow (fun s ↦ F (s, y₀)) x₀ x₁ + spectralFlow (fun τ ↦ F (x₁, τ)) y₀ y₁ -
      spectralFlow (fun s ↦ F (s, y₁)) x₀ x₁ - spectralFlow (fun τ ↦ F (x₀, τ)) y₀ y₁ = 0 := by
  let tx : Fin 2 → ℝ := fun i ↦ if i = 0 then x₀ else x₁
  let ty : Fin 2 → ℝ := fun i ↦ if i = 0 then y₀ else y₁
  let K₁ : Fin 1 → Submodule ℝ H := fun _ ↦ K; have hPart_h (y : ℝ) (hy_mem : y ∈ Set.Icc y₀ y₁) :
      IsAdmissibleSchurPartition (fun s ↦ F (s, y)) x₀ x₁ 1 tx K₁ :=
    ⟨rfl, rfl, fun i ↦ by fin_cases i; exact hx,
     fun i s hs ↦ by fin_cases i; simp only [tx] at hs; exact hAdm (s, y) ⟨hs, hy_mem⟩⟩
  have hPart_v (x : ℝ) (hx_mem : x ∈ Set.Icc x₀ x₁) :
      IsAdmissibleSchurPartition (fun τ ↦ F (x, τ)) y₀ y₁ 1 ty K₁ :=
    ⟨rfl, rfl, fun i ↦ by fin_cases i; exact hy,
     fun i τ hτ ↦ by fin_cases i; simp only [ty] at hτ; exact hAdm (x, τ) ⟨hx_mem, hτ⟩⟩
  rw [spectralFlow_eq_sum_schur (L := fun s ↦ F (s, y₀)) hx
        (hcont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs ↦ ⟨hs, Set.left_mem_Icc.mpr hy⟩)
        (fun s hs ↦ hFred (s, y₀) ⟨hs, Set.left_mem_Icc.mpr hy⟩)
        (hPart_h y₀ (Set.left_mem_Icc.mpr hy)),
      spectralFlow_eq_sum_schur (L := fun τ ↦ F (x₁, τ)) hy
        (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun τ hτ ↦ ⟨Set.right_mem_Icc.mpr hx, hτ⟩)
        (fun τ hτ ↦ hFred (x₁, τ) ⟨Set.right_mem_Icc.mpr hx, hτ⟩)
        (hPart_v x₁ (Set.right_mem_Icc.mpr hx)),
      spectralFlow_eq_sum_schur (L := fun s ↦ F (s, y₁)) hx
        (hcont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs ↦ ⟨hs, Set.right_mem_Icc.mpr hy⟩)
        (fun s hs ↦ hFred (s, y₁) ⟨hs, Set.right_mem_Icc.mpr hy⟩)
        (hPart_h y₁ (Set.right_mem_Icc.mpr hy)),
      spectralFlow_eq_sum_schur (L := fun τ ↦ F (x₀, τ)) hy
        (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun τ hτ ↦ ⟨Set.left_mem_Icc.mpr hx, hτ⟩)
        (fun τ hτ ↦ hFred (x₀, τ) ⟨Set.left_mem_Icc.mpr hx, hτ⟩)
        (hPart_v x₀ (Set.left_mem_Icc.mpr hx))]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, tx, ty, K₁,
    Fin.castSucc_zero, Fin.succ_zero_eq_one, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
  ring

private lemma sum_spectralFlow_grid {g : ℝ → H →L[ℝ] H} {a b : ℝ} (M : ℕ)
    (x : Fin (M + 1) → ℝ) (hx0 : x 0 = a) (hxl : x (Fin.last M) = b) (hx_mono : Monotone x)
    (hcont : ContinuousOn g (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (g s) ∧ (g s).IsFredholm) :
    ∑ i : Fin M, spectralFlow g (x i.castSucc) (x i.succ) = spectralFlow g a b := by
  induction M generalizing b with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hab : a = b := hx0.symm.trans (by rw [← hxl]; rfl); subst hab
    rw [spectralFlow_congr_eqOn (L₂ := fun _ ↦ g a)
      fun s hs ↦ by obtain rfl := le_antisymm hs.1 hs.2; rfl, spectralFlow_const]
  | succ M ih =>
    have hsub : Set.Icc a (x (Fin.last M).castSucc) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc_right (hxl ▸ hx_mono (Fin.le_last _))
    rw [Fin.sum_univ_castSucc,
      show ∑ i : Fin M, spectralFlow g (x i.castSucc.castSucc) (x i.castSucc.succ) =
        ∑ i : Fin M, spectralFlow g (x i.castSucc.castSucc) (x i.succ.castSucc) from
        Finset.sum_congr rfl fun i _ ↦ by
          rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl],
      ih (fun j : Fin (M + 1) ↦ x j.castSucc) hx0 rfl (fun _ _ hij ↦ hx_mono hij)
        (hcont.mono hsub) (fun s hs ↦ hFred s (hsub hs)),
      show x (Fin.last M).succ = b from hxl]
    exact (spectralFlow_add_adjacent (hx0 ▸ hx_mono (Fin.zero_le _))
      (hxl ▸ hx_mono (Fin.castSucc_le_succ (Fin.last M))) hcont hFred).symm

/-- Boundary vanishing of spectral flow for a continuous 2-parameter family of self-adjoint
Fredholm operators on a rectangle `[a, b] × [c, d]`. -/
theorem spectralFlow_rectangle_boundary {F : ℝ × ℝ → H →L[ℝ] H} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hcont : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d))
    (hFred : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc c d, IsSelfAdjoint (F p) ∧ (F p).IsFredholm) :
    spectralFlow (fun s ↦ F (s, c)) a b + spectralFlow (fun τ ↦ F (b, τ)) c d -
      spectralFlow (fun s ↦ F (s, d)) a b - spectralFlow (fun τ ↦ F (a, τ)) c d = 0 := by
  let R := Set.Icc a b ×ˢ Set.Icc c d
  choose r hr using fun p : R ↦ Metric.mem_nhdsWithin_iff.mp
    (hcont p.1 p.2 ((isOpen_setOf_isAdmissibleSchurSubspace (hFred p.1 p.2).2.finite_ker).mem_nhds
      (isAdmissibleSchurSubspace_ker (hFred p.1 p.2).1 (hFred p.1 p.2).2)))
  have hr_pos (p : R) : 0 < r p := (hr p).1
  have hr_sub (p : R) : Metric.ball p.1 (r p) ∩ R ⊆
      F ⁻¹' {T : H →L[ℝ] H | IsAdmissibleSchurSubspace T (F p.1).ker} := (hr p).2
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc.prod isCompact_Icc)
    (c := fun p : R ↦ Metric.ball p.1 (r p)) (fun _ ↦ Metric.isOpen_ball)
    (fun q hq ↦ Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hr_pos ⟨q, hq⟩)⟩)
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
  have hxi_mem (i : Fin (M + 1)) : x i ∈ Set.Icc a b :=
    ⟨hx0 ▸ hx_mono (Fin.zero_le _), hxl ▸ hx_mono (Fin.le_last _)⟩
  have hyj_mem (j : Fin (M + 1)) : y j ∈ Set.Icc c d :=
    ⟨hy0 ▸ hy_mono (Fin.zero_le _), hyl ▸ hy_mono (Fin.le_last _)⟩
  have hsum_h (j : Fin (M + 1)) :
      ∑ i : Fin M, spectralFlow (fun s ↦ F (s, y j)) (x i.castSucc) (x i.succ) =
        spectralFlow (fun s ↦ F (s, y j)) a b :=
    sum_spectralFlow_grid M x hx0 hxl hx_mono
      (hcont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, hyj_mem j⟩)
      fun s hs ↦ hFred (s, y j) ⟨hs, hyj_mem j⟩
  have hsum_v (i : Fin (M + 1)) :
      ∑ j : Fin M, spectralFlow (fun τ ↦ F (x i, τ)) (y j.castSucc) (y j.succ) =
        spectralFlow (fun τ ↦ F (x i, τ)) c d :=
    sum_spectralFlow_grid M y hy0 hyl hy_mono
      (hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun τ hτ ↦ ⟨hxi_mem i, hτ⟩)
      fun τ hτ ↦ hFred (x i, τ) ⟨hxi_mem i, hτ⟩
  have htel_h : ∑ i : Fin M, ∑ j : Fin M,
      (spectralFlow (fun s ↦ F (s, y j.castSucc)) (x i.castSucc) (x i.succ) -
       spectralFlow (fun s ↦ F (s, y j.succ)) (x i.castSucc) (x i.succ)) =
      spectralFlow (fun s ↦ F (s, c)) a b - spectralFlow (fun s ↦ F (s, d)) a b := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_sub_distrib, hsum_h j.castSucc, hsum_h j.succ],
      fin_sum_sub M (fun j : Fin (M + 1) ↦ spectralFlow (fun s ↦ F (s, y j)) a b), hy0, hyl]
  have htel_v : ∑ i : Fin M, ∑ j : Fin M,
      (spectralFlow (fun τ ↦ F (x i.succ, τ)) (y j.castSucc) (y j.succ) -
       spectralFlow (fun τ ↦ F (x i.castSucc, τ)) (y j.castSucc) (y j.succ)) =
      spectralFlow (fun τ ↦ F (b, τ)) c d - spectralFlow (fun τ ↦ F (a, τ)) c d := by
    have hneg :
        ∑ i : Fin M, (spectralFlow (fun τ ↦ F (x i.succ, τ)) c d -
          spectralFlow (fun τ ↦ F (x i.castSucc, τ)) c d) =
        -(∑ i : Fin M, (spectralFlow (fun τ ↦ F (x i.castSucc, τ)) c d -
          spectralFlow (fun τ ↦ F (x i.succ, τ)) c d)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_sub_distrib, hsum_v i.succ, hsum_v i.castSucc],
      hneg, fin_sum_sub M (fun i : Fin (M + 1) ↦ spectralFlow (fun τ ↦ F (x i, τ)) c d), hx0, hxl]
    ring
  have hsum_all :
      (∑ i : Fin M, ∑ j : Fin M,
        (spectralFlow (fun s ↦ F (s, y j.castSucc)) (x i.castSucc) (x i.succ) -
         spectralFlow (fun s ↦ F (s, y j.succ)) (x i.castSucc) (x i.succ))) +
      (∑ i : Fin M, ∑ j : Fin M,
        (spectralFlow (fun τ ↦ F (x i.succ, τ)) (y j.castSucc) (y j.succ) -
         spectralFlow (fun τ ↦ F (x i.castSucc, τ)) (y j.castSucc) (y j.succ))) = 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hxi := hx_mono (Fin.castSucc_le_succ i); have hyj := hy_mono (Fin.castSucc_le_succ j)
    have hsub_R : Set.Icc (x i.castSucc) (x i.succ) ×ˢ Set.Icc (y j.castSucc) (y j.succ) ⊆ R :=
      Set.prod_mono (Set.Icc_subset_Icc (hxi_mem _).1 (hxi_mem _).2)
        (Set.Icc_subset_Icc (hyj_mem _).1 (hyj_mem _).2)
    obtain ⟨p_idx, hp_ball⟩ := hleb (x i.castSucc, y j.castSucc)
      (hsub_R ⟨Set.left_mem_Icc.mpr hxi, Set.left_mem_Icc.mpr hyj⟩)
    have hc := spectralFlow_rectangle_cell hxi hyj (hcont.mono hsub_R)
      (fun p hp ↦ hFred p (hsub_R hp)) fun ⟨s, τ⟩ ⟨hs, hτ⟩ ↦ hr_sub p_idx ⟨hp_ball (by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr hτ.1)]
          refine ⟨lt_of_le_of_lt (sub_le_sub_right hs.2 _) ?_,
            lt_of_le_of_lt (sub_le_sub_right hτ.2 _) ?_⟩
          · rw [show x i.succ - x i.castSucc = (b - a) / (M : ℝ) by
              dsimp only [x, Fin.val_castSucc, Fin.val_succ]; push_cast; ring]
            exact hstep_x
          · rw [show y j.succ - y j.castSucc = (d - c) / (M : ℝ) by
              dsimp only [y, Fin.val_castSucc, Fin.val_succ]; push_cast; ring]
            exact hstep_y), hsub_R ⟨hs, hτ⟩⟩
    linarith
  rw [htel_h, htel_v] at hsum_all; linarith

/-- Fixed-endpoint homotopy invariance of spectral flow. -/
theorem spectralFlow_eq_of_homotopy {L₀ L₁ : ℝ → H →L[ℝ] H} {a b : ℝ} (hab : a ≤ b)
    {F : ℝ × ℝ → H →L[ℝ] H} (hcont : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc 0 1))
    (hFred : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc 0 1, IsSelfAdjoint (F p) ∧ (F p).IsFredholm)
    (h0 : ∀ s ∈ Set.Icc a b, F (s, 0) = L₀ s) (h1 : ∀ s ∈ Set.Icc a b, F (s, 1) = L₁ s)
    (ha : ∀ τ ∈ Set.Icc 0 1, F (a, τ) = L₀ a) (hb : ∀ τ ∈ Set.Icc 0 1, F (b, τ) = L₀ b) :
    spectralFlow L₀ a b = spectralFlow L₁ a b := by
  have hbnd := spectralFlow_rectangle_boundary hab zero_le_one hcont hFred
  rw [spectralFlow_congr_eqOn h0, spectralFlow_congr_eqOn h1, spectralFlow_congr_eqOn ha,
    spectralFlow_congr_eqOn hb, spectralFlow_const, spectralFlow_const] at hbnd; linarith

private def adjointCLE {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (e : E₁ ≃L[ℝ] E₂) : E₂ ≃L[ℝ] E₁ :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.adjoint (e : E₁ →L[ℝ] E₂))
    (ContinuousLinearMap.adjoint (e.symm : E₂ →L[ℝ] E₁))
    (fun y ↦ ext_inner_right ℝ fun z ↦ by
      rw [adjoint_inner_left, adjoint_inner_left]; simp [e.apply_symm_apply])
    (fun x ↦ ext_inner_right ℝ fun z ↦ by
      rw [adjoint_inner_left, adjoint_inner_left]; simp [e.symm_apply_apply])

private lemma spectralFlow_congr_const {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    {L : ℝ → H →L[ℝ] H} (e : H₁ ≃L[ℝ] H) {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn L (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L s) ∧ (L s).IsFredholm) :
    spectralFlow (fun s ↦ ContinuousLinearMap.adjoint (e : H₁ →L[ℝ] H) ∘L L s ∘L
      (e : H₁ →L[ℝ] H)) a b = spectralFlow L a b := by
  let eAdj : H ≃L[ℝ] H₁ := adjointCLE e
  let L' : ℝ → H₁ →L[ℝ] H₁ := fun s ↦ (eAdj : H →L[ℝ] H₁) ∘L L s ∘L (e : H₁ →L[ℝ] H)
  have hcont' : ContinuousOn L' (Set.Icc a b) :=
    continuous_const.continuousOn.clm_comp (hcont.clm_comp continuous_const.continuousOn)
  have hFred' : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L' s) ∧ (L' s).IsFredholm := fun s hs ↦
    ⟨by rw [isSelfAdjoint_iff']; change (ContinuousLinearMap.adjoint (e : H₁ →L[ℝ] H) ∘L
          L s ∘L (e : H₁ →L[ℝ] H)).adjoint = _
        rw [adjoint_comp, adjoint_comp, comp_assoc, (hFred s hs).1.adjoint_eq,
          adjoint_adjoint]; rfl,
     (isFredholm_equiv_comp (f' := eAdj)).mpr ((hFred s hs).2.comp_equiv e)⟩
  obtain ⟨N, t, K, hPart⟩ := exists_isAdmissibleSchurPartition hab hcont hFred
  let U (i : Fin N) : Submodule ℝ H₁ := (K i).map (eAdj : H →ₗ[ℝ] H₁)
  have hU_mem (i : Fin N) (u : H₁) : u ∈ U i ↔ (eAdj.symm u : H) ∈ K i := by
    simp only [U, Submodule.mem_map, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
    exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ (eAdj.symm_apply_apply x).symm ▸ hx,
      fun hu ↦ ⟨eAdj.symm u, hu, eAdj.apply_symm_apply u⟩⟩
  have hU_orth (i : Fin N) (y : H₁) : y ∈ (U i)ᗮ ↔ (e y : H) ∈ (K i)ᗮ := by
    rw [Submodule.mem_orthogonal, Submodule.mem_orthogonal]
    refine ⟨fun h x hx ↦ ?_, fun h u hu ↦ ?_⟩
    · have h0 := h (eAdj x) ((hU_mem i _).mpr ((eAdj.symm_apply_apply x).symm ▸ hx))
      change ⟪ContinuousLinearMap.adjoint (e : H₁ →L[ℝ] H) x, y⟫_ℝ = 0 at h0
      rwa [adjoint_inner_left] at h0
    · have h0 := h (eAdj.symm u) ((hU_mem i u).mp hu)
      have hu_eq : ContinuousLinearMap.adjoint (e : H₁ →L[ℝ] H) (eAdj.symm u) = u :=
        eAdj.apply_symm_apply u
      rwa [← hu_eq, adjoint_inner_left]
  have hstep (i : Fin N) :
      (∀ s ∈ Set.Icc (t i.castSucc) (t i.succ), IsAdmissibleSchurSubspace (L' s) (U i)) ∧
      ∀ s ∈ Set.Icc (t i.castSucc) (t i.succ), (schurComplementOp (L' s) (U i)).negInertia =
        (schurComplementOp (L s) (K i)).negInertia := by
    have : FiniteDimensional ℝ (K i) := (hPart.2.2.2 i _ (Set.left_mem_Icc.mpr (hPart.2.2.1 i))).1
    have : CompleteSpace (K i) := FiniteDimensional.completeSpace ℝ (K i)
    let φK : K i ≃L[ℝ] U i := (eAdj.toLinearEquiv.submoduleMap (K i)).toContinuousLinearEquiv
    have : FiniteDimensional ℝ (U i) := φK.toLinearEquiv.finiteDimensional
    have : CompleteSpace (U i) := FiniteDimensional.completeSpace ℝ (U i)
    let φO : (U i)ᗮ ≃L[ℝ] (K i)ᗮ :=
      { toFun := fun y ↦ ⟨e y.1, (hU_orth i y.1).mp y.2⟩
        invFun := fun z ↦ ⟨e.symm z.1, (hU_orth i (e.symm z.1)).mpr (by simp [z.2])⟩
        left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
        continuous_toFun := continuous_induced_rng.mpr (e.continuous.comp continuous_subtype_val)
        continuous_invFun :=
          continuous_induced_rng.mpr (e.symm.continuous.comp continuous_subtype_val) }
    let φOadj : (K i)ᗮ ≃L[ℝ] (U i)ᗮ := adjointCLE φO
    have hDU_conj (s : ℝ) :
        (U i)ᗮ.orthogonalProjectionOnto ∘L L' s ∘L (U i)ᗮ.subtypeL =
        (φOadj : (K i)ᗮ →L[ℝ] (U i)ᗮ) ∘L
          ((K i)ᗮ.orthogonalProjectionOnto ∘L L s ∘L (K i)ᗮ.subtypeL) ∘L
          (φO : (U i)ᗮ →L[ℝ] (K i)ᗮ) := by
      refine ContinuousLinearMap.ext fun y ↦ ext_inner_right ℝ fun z ↦ ?_
      change ⟪(U i)ᗮ.orthogonalProjectionOnto (L' s y.1), z⟫_ℝ =
        ⟪ContinuousLinearMap.adjoint (φO : (U i)ᗮ →L[ℝ] (K i)ᗮ)
          ((K i)ᗮ.orthogonalProjectionOnto (L s (φO y).1)), z⟫_ℝ
      rw [adjoint_inner_left, orthProj_inner_subtype, orthProj_inner_subtype]
      exact adjoint_inner_left (e : H₁ →L[ℝ] H) z.1 (L s (e y.1))
    have hAdm_i : ∀ s ∈ Set.Icc (t i.castSucc) (t i.succ),
        IsAdmissibleSchurSubspace (L' s) (U i) := fun s hs ↦
      ⟨inferInstance, by
        rw [hDU_conj s]; exact (isInvertible_equiv_comp (e := φOadj)).mpr
          ((isInvertible_comp_equiv (e := φO)).mpr (hPart.2.2.2 i s hs).2)⟩
    let M₀ : K i →L[ℝ] K i :=
      (K i).orthogonalProjectionOnto ∘L (e : H₁ →L[ℝ] H) ∘L (eAdj : H →L[ℝ] H₁) ∘L (K i).subtypeL
    have hM₀_inj : Function.Injective M₀.toLinearMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
      have h0 : ⟪eAdj x.1, eAdj x.1⟫_ℝ = 0 := by
        have hM : ⟪(K i).orthogonalProjectionOnto (e (eAdj x.1)), x⟫_ℝ = 0 := by
          have hx0 : (M₀ : K i →ₗ[ℝ] K i) x = 0 := LinearMap.mem_ker.mp hx
          change ⟪(M₀ : K i →ₗ[ℝ] K i) x, x⟫_ℝ = 0; rw [hx0, inner_zero_left]
        rw [orthProj_inner_subtype] at hM; change ⟪(e : H₁ →L[ℝ] H) (eAdj x.1), x.1⟫_ℝ = 0 at hM
        rw [← adjoint_inner_right] at hM; exact hM
      exact Subtype.ext
        (eAdj.injective (by rw [inner_self_eq_zero.mp h0]; exact (map_zero eAdj).symm))
    let eM₀ : K i ≃L[ℝ] K i :=
      (LinearEquiv.ofInjectiveEndo M₀.toLinearMap hM₀_inj).toContinuousLinearEquiv
    let R₀ : K i →L[ℝ] (K i)ᗮ :=
      (K i)ᗮ.orthogonalProjectionOnto ∘L (e : H₁ →L[ℝ] H) ∘L (eAdj : H →L[ℝ] H₁) ∘L (K i).subtypeL
    have he_split (x : K i) : (e (eAdj x.1) : H) = (M₀ x : H) + (R₀ x : H) :=
      (orthProj_add_orth_coe (K i) (e (eAdj x.1))).symm
    refine ⟨hAdm_i, fun s hs ↦ ?_⟩
    let D_Ks := (K i)ᗮ.orthogonalProjectionOnto ∘L L s ∘L (K i)ᗮ.subtypeL
    let D_Us := (U i)ᗮ.orthogonalProjectionOnto ∘L L' s ∘L (U i)ᗮ.subtypeL
    obtain ⟨eDK, heDK⟩ := (hPart.2.2.2 i s hs).2; let ψ_tot : U i ≃L[ℝ] K i := φK.symm.trans eM₀
    have hS_conj : schurComplementOp (L' s) (U i) =
        ContinuousLinearMap.adjoint (ψ_tot : U i →L[ℝ] K i) ∘L
          schurComplementOp (L s) (K i) ∘L (ψ_tot : U i →L[ℝ] K i) := by
      refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
      obtain ⟨x, rfl⟩ := φK.surjective u; obtain ⟨y, rfl⟩ := φK.surjective v
      let wK := -(D_Ks.inverse ((K i)ᗮ.orthogonalProjectionOnto (L s (M₀ x).1)))
      have hwK : (K i)ᗮ.orthogonalProjectionOnto (L s ((M₀ x : H) + (wK : H))) = 0 := by
        rw [map_add, map_add]; change (K i)ᗮ.orthogonalProjectionOnto (L s (M₀ x).1) + D_Ks wK = 0
        dsimp only [wK]; rw [map_neg, inverse_of_equiv_eq heDK]; dsimp only [D_Ks]; rw [← heDK]
        simp
      let wU : (U i)ᗮ := φO.symm (wK - R₀ x)
      have he_vec : e ((φK x : H₁) + (wU : H₁)) = (M₀ x : H) + (wK : H) := by
        have hwU : (φO wU : H) = (wK : H) - (R₀ x : H) :=
          congrArg Subtype.val (φO.apply_symm_apply _)
        rw [map_add]; change e (eAdj x.1) + (φO wU : H) = _; rw [he_split x, hwU]; abel
      have hwU0 : (U i)ᗮ.orthogonalProjectionOnto (L' s ((φK x : H₁) + (wU : H₁))) = 0 := by
        apply ext_inner_right ℝ; intro z; rw [orthProj_inner_subtype, inner_zero_left]
        change ⟪ContinuousLinearMap.adjoint (e : H₁ →L[ℝ] H)
          (L s (e ((φK x : H₁) + (wU : H₁)))), z.1⟫_ℝ = 0
        rw [adjoint_inner_left, he_vec]; change ⟪L s ((M₀ x : H) + (wK : H)), (φO z : H)⟫_ℝ = 0
        rw [real_inner_comm, ← inner_orthProj_eq, hwK, inner_zero_right]
      have hψx : ψ_tot (φK x) = M₀ x := by
        change eM₀ (φK.symm (φK x)) = M₀ x; rw [φK.symm_apply_apply]; rfl
      have hψy : (ψ_tot : U i →L[ℝ] K i) (φK y) = M₀ y := by
        change eM₀ (φK.symm (φK y)) = M₀ y; rw [φK.symm_apply_apply]; rfl
      change ⟪schurComplementOp (L' s) (U i) (φK x), φK y⟫_ℝ =
        ⟪ContinuousLinearMap.adjoint (ψ_tot : U i →L[ℝ] K i)
          (schurComplementOp (L s) (K i) (ψ_tot (φK x))), φK y⟫_ℝ
      rw [adjoint_inner_left, schurComplementOp_inner_of_orth_eq_zero (hAdm_i s hs) _ _ hwU0,
        hψx, hψy, schurComplementOp_inner_of_orth_eq_zero (hPart.2.2.2 i s hs) _ _ hwK]
      have he_split_y : (e : H₁ →L[ℝ] H) (eAdj y.1) = (M₀ y : H) + (R₀ y : H) := he_split y
      change ⟪ContinuousLinearMap.adjoint (e : H₁ →L[ℝ] H)
        (L s (e ((φK x : H₁) + (wU : H₁)))), eAdj y.1⟫_ℝ = _
      have hR0 : ⟪L s ((M₀ x : H) + (wK : H)), (R₀ y : H)⟫_ℝ = 0 := by
        rw [← orthProj_inner_subtype, hwK, inner_zero_left]
      rw [adjoint_inner_left, he_vec, he_split_y, inner_add_right, hR0, add_zero]
    rw [hS_conj, negInertia_adjoint_comp_eq _ ψ_tot]
  have hPart' : IsAdmissibleSchurPartition L' a b N t U :=
    ⟨hPart.1, hPart.2.1, hPart.2.2.1, fun i s hs ↦ (hstep i).1 s hs⟩
  change spectralFlow L' a b = spectralFlow L a b
  rw [spectralFlow_eq_sum_schur hab hcont' hFred' hPart',
    spectralFlow_eq_sum_schur hab hcont hFred hPart]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [(hstep i).2 _ (Set.left_mem_Icc.mpr (hPart.2.2.1 i)),
      (hstep i).2 _ (Set.right_mem_Icc.mpr (hPart.2.2.1 i))]

/-- Invariance of spectral flow under continuous congruence `s ↦ (M s)† ∘L L s ∘L M s` by
invertible bounded linear operators `M s : H₁ →L[ℝ] H`. -/
theorem spectralFlow_congr {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    {L : ℝ → H →L[ℝ] H} {M : ℝ → H₁ →L[ℝ] H} {a b : ℝ} (hab : a ≤ b)
    (hcontL : ContinuousOn L (Set.Icc a b))
    (hFredL : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L s) ∧ (L s).IsFredholm)
    (hcontM : ContinuousOn M (Set.Icc a b))
    (hInvM : ∀ s ∈ Set.Icc a b, (M s).IsInvertible) :
    spectralFlow (fun s ↦ ContinuousLinearMap.adjoint (M s) ∘L L s ∘L M s) a b =
      spectralFlow L a b := by
  let F : ℝ × ℝ → H₁ →L[ℝ] H₁ := fun p ↦
    ContinuousLinearMap.adjoint (M (a + p.2 * (p.1 - a))) ∘L L p.1 ∘L M (a + p.2 * (p.1 - a))
  have hmap : Set.MapsTo (fun p : ℝ × ℝ ↦ a + p.2 * (p.1 - a))
      (Set.Icc a b ×ˢ Set.Icc 0 1) (Set.Icc a b) := fun ⟨s, τ⟩ ⟨hs, hτ⟩ ↦
    ⟨by nlinarith [hs.1, hτ.1], by nlinarith [hs.1, hs.2, hτ.1, hτ.2]⟩
  have hM_hom : ContinuousOn (fun p : ℝ × ℝ ↦ M (a + p.2 * (p.1 - a)))
      (Set.Icc a b ×ˢ Set.Icc 0 1) :=
    hcontM.comp
      (continuous_const.add (continuous_snd.mul (continuous_fst.sub continuous_const))).continuousOn
      hmap
  have hAdj_hom : ContinuousOn (fun p : ℝ × ℝ ↦
      ContinuousLinearMap.adjoint (M (a + p.2 * (p.1 - a))))
      (Set.Icc a b ×ˢ Set.Icc 0 1) :=
    (ContinuousLinearMap.adjoint : (H₁ →L[ℝ] H) ≃ₗᵢ[ℝ] (H →L[ℝ] H₁)).continuous.comp_continuousOn
      hM_hom
  have hF_cont : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc 0 1) :=
    hAdj_hom.clm_comp ((hcontL.comp continuous_fst.continuousOn
      fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc a b ×ˢ Set.Icc 0 1) ↦ hp.1).clm_comp hM_hom)
  have hF_Fred : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc 0 1, IsSelfAdjoint (F p) ∧ (F p).IsFredholm := by
    intro p hp; obtain ⟨e, he⟩ := hInvM _ (hmap hp)
    refine ⟨by dsimp only [F]; rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, comp_assoc,
        (hFredL p.1 hp.1).1.adjoint_eq, adjoint_adjoint],
      by dsimp only [F]; rw [← he]; exact (ContinuousLinearMap.IsInvertible.isFredholm
          ⟨adjointCLE e, rfl⟩).comp (((hFredL p.1 hp.1).2).comp_equiv e)⟩
  have hbnd := spectralFlow_rectangle_boundary hab zero_le_one hF_cont hF_Fred
  have hbot : spectralFlow (fun s ↦ F (s, 0)) a b = spectralFlow L a b := by
    obtain ⟨ea, hea⟩ := hInvM a (Set.left_mem_Icc.mpr hab)
    rw [spectralFlow_congr_eqOn (L₂ := fun s ↦ ContinuousLinearMap.adjoint (ea : H₁ →L[ℝ] H) ∘L
          L s ∘L (ea : H₁ →L[ℝ] H)) fun s _ ↦ by simp [F, hea]]
    exact spectralFlow_congr_const ea hab hcontL hFredL
  have htop : spectralFlow (fun s ↦ F (s, 1)) a b =
      spectralFlow (fun s ↦ ContinuousLinearMap.adjoint (M s) ∘L L s ∘L M s) a b :=
    spectralFlow_congr_eqOn fun s _ ↦ by simp [F]
  have hleft : spectralFlow (fun τ ↦ F (a, τ)) 0 1 = 0 := by
    rw [spectralFlow_congr_eqOn (L₂ := fun _ ↦ F (a, 0)) fun τ _ ↦ by simp [F], spectralFlow_const]
  have hright : spectralFlow (fun τ ↦ F (b, τ)) 0 1 = 0 := by
    refine spectralFlow_eq_zero_of_const_nullity zero_le_one
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨Set.right_mem_Icc.mpr hab, hτ⟩)
      (fun τ hτ ↦ hF_Fred (b, τ) ⟨Set.right_mem_Icc.mpr hab, hτ⟩) fun τ₁ hτ₁ τ₂ hτ₂ ↦ ?_
    have hfin_eq (τ : ℝ) (hτ : τ ∈ Set.Icc 0 1) :
        Module.finrank ℝ (F (b, τ)).ker = Module.finrank ℝ (L b).ker := by
      obtain ⟨eτ, heτ⟩ := hInvM (a + τ * (b - a))
        ⟨by nlinarith [hab, hτ.1], by nlinarith [hab, hτ.1, hτ.2]⟩
      have hker_eq : (F (b, τ)).ker = (L b).ker.comap (eτ : H₁ →ₗ[ℝ] H) := by
        ext x; simp only [F, LinearMap.mem_ker, Submodule.mem_comap, coe_coe, comp_apply,
          LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, ← heτ]
        refine ⟨fun h ↦ ext_inner_right ℝ fun y ↦ ?_, fun h ↦ by
          change ContinuousLinearMap.adjoint (eτ : H₁ →L[ℝ] H) (L b (eτ x)) = 0; rw [h, map_zero]⟩
        rw [inner_zero_left]; have h0 : ⟪ContinuousLinearMap.adjoint (eτ : H₁ →L[ℝ] H)
            (L b ((eτ : H₁ →L[ℝ] H) x)), eτ.symm y⟫_ℝ = 0 := by rw [h, inner_zero_left]
        rw [adjoint_inner_left] at h0
        change ⟪L b (eτ x), eτ (eτ.symm y)⟫_ℝ = 0 at h0; rwa [eτ.apply_symm_apply] at h0
      rw [hker_eq, Submodule.comap_equiv_eq_map_symm eτ.toLinearEquiv (L b).ker]
      exact ((eτ.symm.toLinearEquiv.submoduleMap (L b).ker).finrank_eq).symm
    rw [hfin_eq τ₁ hτ₁, hfin_eq τ₂ hτ₂]
  rw [hbot, htop, hleft, hright] at hbnd; linarith

/-- Independence of `ContinuousLinearMap.bilinSpectralFlow` from the choice of compatible Hilbert
space structure `e : H' ≃L[ℝ] E`. -/
theorem bilinSpectralFlow_eq_spectralFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsHilbertable ℝ E] {H' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    (e : H' ≃L[ℝ] E) (Q : ℝ → E →L[ℝ] E →L[ℝ] ℝ) (a b : ℝ) (hab : a ≤ b)
    (hcont : ContinuousOn Q (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, (Q s).toBilinForm.IsSymm ∧ (Q s).IsFredholm) :
    bilinSpectralFlow Q a b = spectralFlow (fun s ↦ ((Q s).congrBilin e).rieszOp) a b := by
  let e₀ : E ≃L[ℝ] HilbertableModel ℝ E := IsHilbertable.modelEquiv ℝ E
  let φ : H' ≃L[ℝ] HilbertableModel ℝ E := e.trans e₀; have hriesz_eq (s : ℝ) :
      ((Q s).congrBilin e).rieszOp =
      ContinuousLinearMap.adjoint (φ : H' →L[ℝ] HilbertableModel ℝ E) ∘L
        ((Q s).congrBilin e₀.symm).rieszOp ∘L (φ : H' →L[ℝ] HilbertableModel ℝ E) := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    rw [inner_rieszOp_left, comp_apply, comp_apply, adjoint_inner_left, inner_rieszOp_left,
      congrBilin_apply, congrBilin_apply]
    change ((Q s) (e u)) (e v) = ((Q s) (e₀.symm (φ u))) (e₀.symm (φ v))
    dsimp only [φ]; simp [ContinuousLinearEquiv.trans_apply]
  have hcont₀ : ContinuousOn (fun s ↦ ((Q s).congrBilin e₀.symm).rieszOp) (Set.Icc a b) :=
    (rieszCongrBilinCLM e₀.symm).continuous.comp_continuousOn hcont
  have hFred₀ : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (((Q s).congrBilin e₀.symm).rieszOp) ∧
        (((Q s).congrBilin e₀.symm).rieszOp).IsFredholm := fun s hs ↦
    ⟨(isSelfAdjoint_rieszOp_iff _).mpr ((isSymm_toBilinForm_congrBilin_iff _ _).mpr (hFred s hs).1),
     (isFredholm_rieszOp_iff _).mpr ((isFredholm_congrBilin_iff _ _).mpr (hFred s hs).2)⟩
  rw [bilinSpectralFlow_def, spectralFlow_congr_eqOn (fun s _ ↦ hriesz_eq s),
    spectralFlow_congr_const φ hab hcont₀ hFred₀]

/-- Invariance of spectral flow under a continuous family of self-adjoint compact perturbations
with matching endpoints (in particular, when the perturbation vanishes at both endpoints). -/
theorem spectralFlow_add_compact_of_eq_endpoints {L K : ℝ → H →L[ℝ] H} {a b : ℝ} (hab : a ≤ b)
    (hcontL : ContinuousOn L (Set.Icc a b))
    (hFredL : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L s) ∧ (L s).IsFredholm)
    (hcontK : ContinuousOn K (Set.Icc a b))
    (hK : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (K s) ∧ IsCompactOperator (K s))
    (hend : (L a = L b ∧ K a = K b) ∨ (K a = 0 ∧ K b = 0)) :
    spectralFlow (fun s ↦ L s + K s) a b = spectralFlow L a b := by
  let F : ℝ × ℝ → H →L[ℝ] H := fun p ↦ L p.1 + p.2 • K p.1
  have hcontF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc 0 1) :=
    (hcontL.comp continuous_fst.continuousOn
      (fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc a b ×ˢ Set.Icc 0 1) ↦ hp.1)).add
      (continuous_snd.continuousOn.smul (hcontK.comp continuous_fst.continuousOn
          (fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc a b ×ˢ Set.Icc 0 1) ↦ hp.1)))
  have hFredF : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc 0 1, IsSelfAdjoint (F p) ∧ (F p).IsFredholm :=
    fun p hp ↦ ⟨by dsimp only [F]; rw [isSelfAdjoint_iff', map_add, map_smul,
          (hFredL p.1 hp.1).1.adjoint_eq, (hK p.1 hp.1).1.adjoint_eq],
       ContinuousLinearMap.IsFredholm.add_of_isCompactOperator
          (hFredL p.1 hp.1).2 ((hK p.1 hp.1).2.smul p.2)⟩
  have hbnd := spectralFlow_rectangle_boundary hab zero_le_one hcontF hFredF
  have hbot : spectralFlow (fun s ↦ F (s, 0)) a b = spectralFlow L a b :=
    spectralFlow_congr_eqOn fun s _ ↦ by simp [F]
  have htop : spectralFlow (fun s ↦ F (s, 1)) a b = spectralFlow (fun s ↦ L s + K s) a b :=
    spectralFlow_congr_eqOn fun s _ ↦ by simp [F]
  rw [hbot, htop] at hbnd
  rcases hend with ⟨hLab, hKab⟩ | ⟨hKa, hKb⟩
  · have hside := spectralFlow_congr_eqOn (L₁ := fun τ ↦ F (b, τ)) (L₂ := fun τ ↦ F (a, τ))
      (a := 0) (b := 1) fun τ _ ↦ by simp [F, hLab, hKab]
    linarith
  · have hleft : spectralFlow (fun τ ↦ F (a, τ)) 0 1 = 0 := by
      rw [spectralFlow_congr_eqOn (L₂ := fun _ ↦ L a) fun τ _ ↦ by simp [F, hKa],
        spectralFlow_const]
    have hright : spectralFlow (fun τ ↦ F (b, τ)) 0 1 = 0 := by
      rw [spectralFlow_congr_eqOn (L₂ := fun _ ↦ L b) fun τ _ ↦ by simp [F, hKb],
        spectralFlow_const]
    linarith

/-- Spectral flow on a degenerate interval `[u, u]` vanishes. -/
theorem spectralFlow_const_zero (L : ℝ → H →L[ℝ] H) (u : ℝ) : spectralFlow L u u = 0 :=
  (spectralFlow_congr_eqOn (L₂ := fun _ ↦ L u) fun s hs ↦ by
    obtain rfl : s = u := Set.mem_singleton_iff.mp (Set.Icc_self u ▸ hs); rfl).trans
    (spectralFlow_const (L u) u u)

end SpectralFlowHomotopy

section BilinSpectralFlowProps

open scoped InnerProductSpace

/-- Additivity of bilinear spectral flow under concatenation of adjacent intervals. -/
theorem bilinSpectralFlow_add_adjacent {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [IsHilbertable ℝ F] {Q : ℝ → F →L[ℝ] F →L[ℝ] ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hcont : ContinuousOn Q (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, (Q s).toBilinForm.IsSymm ∧ (Q s).IsFredholm) :
    bilinSpectralFlow Q a b = bilinSpectralFlow Q a c + bilinSpectralFlow Q c b := by
  let e₀ := (IsHilbertable.modelEquiv ℝ F).symm
  rw [bilinSpectralFlow_def, bilinSpectralFlow_def, bilinSpectralFlow_def]
  exact spectralFlow_add_adjacent hac hcb
    ((rieszCongrBilinCLM e₀).continuous.comp_continuousOn hcont)
    fun s hs ↦ ⟨(isSelfAdjoint_rieszOp_iff _).mpr
        ((isSymm_toBilinForm_congrBilin_iff e₀ _).mpr (hFred s hs).1),
      (isFredholm_rieszOp_iff _).mpr ((isFredholm_congrBilin_iff e₀ _).mpr (hFred s hs).2)⟩

/-- Bilinear spectral flow on a degenerate interval `[u, u]` vanishes. -/
theorem bilinSpectralFlow_const_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [IsHilbertable ℝ F] (Q : ℝ → F →L[ℝ] F →L[ℝ] ℝ) (u : ℝ) :
    bilinSpectralFlow Q u u = 0 := by
  rw [bilinSpectralFlow_def]
  exact spectralFlow_const_zero _ u

end BilinSpectralFlowProps

end ContinuousLinearMap

