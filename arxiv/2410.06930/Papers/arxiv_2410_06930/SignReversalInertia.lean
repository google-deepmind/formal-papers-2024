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

public import Papers.arxiv_2410_06930.Prerequisites.Analysis.Spectral.SpectralFlow.SpectralFlowHomotopy

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Spectral-Projection Splitting, Sign Reversal, and Finite-Inertia Propagation

Establishes continuous-functional-calculus spectral projections (`cfc_pos_neg_projections`), the
sign-reversal spectral-flow identity (`spectralFlow_add_neg`), and propagation of finite negative
inertia along continuous paths of self-adjoint Fredholm operators
(`negInertia_ne_top_forall_of_exists`), supporting Section 3.1 of Henrique Vitório,
*The Spectral Flow of a Restriction to a Subspace and the Maslov Indices in a Symplectic Reduction*
(`arXiv:2410.06930`).

## Main declarations

* `cfc_pos_neg_projections`: positive and negative spectral projections for an invertible bounded
  self-adjoint operator.
* `spectralFlow_add_neg`:
  `spectralFlow L a b + spectralFlow (-L) a b = dim ker (L b) - dim ker (L a)`.
* `negInertia_ne_top_forall_of_exists`: finiteness of negative inertia is invariant along continuous
  paths of self-adjoint Fredholm operators.

## Source correspondence

Supports the essentially positive and essentially negative cases of Theorem 1.1 (`maintheorem`,
`eq2`) in `Spectralflow_Maslovreduction.tex` (`sectionproof`).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2410_06930

open Module Submodule Topology TopologicalSpace Filter ContinuousLinearMap SpectralFlow
open LinearMap (BilinForm)
open scoped InnerProductSpace ENNReal

section SignReversalAndInertia

private lemma abs_inner_apply_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : E →L[ℝ] E) (u : E) : |⟪u, S u⟫_ℝ| ≤ ‖S‖ * ‖u‖ ^ 2 :=
  (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (S.le_opNorm u) (norm_nonneg _)).trans_eq (by ring))

/-- Positive and negative spectral projections `Pp, Pm` for an invertible self-adjoint operator
`T₀` with spectral gap `δ > 0`. -/
lemma cfc_pos_neg_projections {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] {T₀ : G →L[ℝ] G} (hSA : IsSelfAdjoint T₀) (hInv : T₀.IsInvertible) :
    ∃ (δ : ℝ) (Pp Pm : G →L[ℝ] G), 0 < δ ∧ Pp + Pm = 1 ∧ Pm * Pm = Pm ∧
      (∀ v : G, δ * ⟪Pp v, Pp v⟫_ℝ ≤ ⟪Pp v, T₀ (Pp v)⟫_ℝ) ∧
      (∀ v : G, δ * ⟪Pm v, Pm v⟫_ℝ ≤ -⟪Pm v, T₀ (Pm v)⟫_ℝ) := by
  obtain ⟨e₀, rfl⟩ := hInv
  let A₀ : G →L[ℝ] G := e₀
  have : IsSelfAdjoint A₀ := hSA
  have h0 : (0 : ℝ) ∉ spectrum ℝ A₀ :=
    (spectrum.zero_notMem_iff ℝ).mpr ((ContinuousLinearEquiv.unitsEquiv ℝ G).symm e₀).isUnit
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.mem_nhds_iff.mp ((spectrum.isClosed A₀).isOpen_compl.mem_nhds h0)
  have hspec_abs : ∀ x ∈ spectrum ℝ A₀, δ ≤ |x| := fun x hx ↦
    not_lt.mp fun hlt ↦ hδ (by simpa [Real.dist_eq] using hlt) hx
  let χp : ℝ → ℝ := fun x ↦ if 0 < x then 1 else 0
  let χm : ℝ → ℝ := fun x ↦ if x < 0 then 1 else 0
  let Pp : G →L[ℝ] G := cfc χp A₀
  let Pm : G →L[ℝ] G := cfc χm A₀
  have hχ_cont (χ : ℝ → ℝ) (c₁ c₂ : ℝ) (h1 : ∀ x, 0 < x → χ x = c₁)
      (h2 : ∀ x, x < 0 → χ x = c₂) : ContinuousOn χ (spectrum ℝ A₀) :=
    (ContinuousOn.union_of_isOpen (continuousOn_const.congr fun x hx ↦ h1 x hx)
      (continuousOn_const.congr fun x hx ↦ h2 x hx) isOpen_Ioi isOpen_Iio).mono fun x hx ↦ by
      rcases lt_or_gt_of_ne (show x ≠ 0 from fun h ↦ h0 (h ▸ hx)) with h | h
      exacts [Or.inr h, Or.inl h]
  have hχp_cont : ContinuousOn χp (spectrum ℝ A₀) := hχ_cont χp 1 0
    (fun _ h ↦ ite_eq_left_iff.mpr fun hn ↦ (hn h).elim)
    (fun _ h ↦ ite_eq_right_iff.mpr fun hp ↦ (not_lt_of_gt h hp).elim)
  have hχm_cont : ContinuousOn χm (spectrum ℝ A₀) := hχ_cont χm 0 1
    (fun _ h ↦ ite_eq_right_iff.mpr fun hn ↦ (not_lt_of_gt h hn).elim)
    (fun _ h ↦ ite_eq_left_iff.mpr fun hp ↦ (hp h).elim)
  have hsum1 : Pp + Pm = 1 := by
    rw [← cfc_add (a := A₀) χp χm hχp_cont hχm_cont, ← cfc_one (R := ℝ) A₀]
    refine cfc_congr fun x hx ↦ ?_
    rcases lt_or_gt_of_ne (show x ≠ 0 from fun h ↦ h0 (h ▸ hx)) with h | h <;>
      simp [χp, χm, h, not_lt_of_gt h]
  have hPm_idem : Pm * Pm = Pm := by
    rw [← cfc_mul (a := A₀) χm χm hχm_cont hχm_cont]
    exact cfc_congr fun x _ ↦ by dsimp only [Pi.mul_apply, χm]; split_ifs <;> simp
  have hproj_bound (χ : ℝ → ℝ) (hχ : ContinuousOn χ (spectrum ℝ A₀)) (sgn : ℝ)
      (hidem : ∀ x, χ x * χ x = χ x)
      (hspec_le : ∀ x ∈ spectrum ℝ A₀, δ * χ x ≤ sgn * x * χ x) (v : G) :
      δ * ⟪cfc χ A₀ v, cfc χ A₀ v⟫_ℝ ≤ sgn * ⟪cfc χ A₀ v, A₀ (cfc χ A₀ v)⟫_ℝ := by
    let P := cfc χ A₀; have hP_sa : IsSelfAdjoint P := cfc_predicate χ A₀
    have hP_idem : P * P = P := by
      rw [← cfc_mul (a := A₀) χ χ hχ hχ]; exact cfc_congr fun x _ ↦ hidem x
    have hle : δ • P ≤ (sgn • A₀) * P := by
      rw [← cfc_const_mul (a := A₀) δ χ hχ,
        ← show cfc (fun x ↦ sgn * id x * χ x) A₀ = (sgn • A₀) * P by
          rw [cfc_mul (a := A₀) (fun x ↦ sgn * id x) χ (continuousOn_const.mul continuousOn_id) hχ,
            cfc_const_mul (a := A₀) sgn id continuousOn_id, cfc_id ℝ A₀]]
      exact cfc_mono hspec_le (continuousOn_const.mul hχ)
        ((continuousOn_const.mul continuousOn_id).mul hχ)
    have hpos := (nonneg_iff_isPositive.mp (sub_nonneg.mpr hle)).re_inner_nonneg_left v
    simp only [RCLike.re_to_real, sub_apply, smul_apply, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, sub_nonneg] at hpos
    have hlhs : ⟪P v, v⟫_ℝ = ⟪P v, P v⟫_ℝ := by
      rw [← adjoint_inner_left P, hP_sa.adjoint_eq]
      exact congrArg (⟪·, v⟫_ℝ) (DFunLike.congr_fun hP_idem v).symm
    have hcomm : P * A₀ = A₀ * P := by
      rw [← cfc_id ℝ A₀, ← cfc_mul (a := A₀) χ id hχ continuousOn_id,
        ← cfc_mul (a := A₀) id χ continuousOn_id hχ]
      exact cfc_congr fun x _ ↦ mul_comm (χ x) x
    have hrhs : ⟪((sgn • A₀) * P) v, v⟫_ℝ = sgn * ⟪P v, A₀ (P v)⟫_ℝ := by
      change ⟪sgn • A₀ (P v), v⟫_ℝ = sgn * ⟪P v, A₀ (P v)⟫_ℝ
      rw [real_inner_smul_left]; congr 1
      calc ⟪A₀ (P v), v⟫_ℝ = ⟪(A₀ * P) (P v), v⟫_ℝ :=
            congrArg (⟪A₀ ·, v⟫_ℝ) (DFunLike.congr_fun hP_idem.symm v)
        _ = ⟪(P * A₀) (P v), v⟫_ℝ := by rw [hcomm]
        _ = ⟪P.adjoint (A₀ (P v)), v⟫_ℝ := by rw [hP_sa.adjoint_eq]; rfl
        _ = ⟪P v, A₀ (P v)⟫_ℝ := (adjoint_inner_left P _ _).trans (real_inner_comm _ _)
    rwa [hlhs, hrhs] at hpos
  refine ⟨δ, Pp, Pm, hδpos, hsum1, hPm_idem, fun v ↦ ?_, fun v ↦ ?_⟩
  · have hb := hproj_bound χp hχp_cont 1 (fun x ↦ by dsimp only [χp]; split_ifs <;> simp)
      (fun x hx ↦ by
        have habs := hspec_abs x hx; dsimp only [χp]
        split_ifs with h
        · rw [abs_of_pos h] at habs; linarith
        · simp) v
    rw [one_mul] at hb
    exact hb
  · have hb := hproj_bound χm hχm_cont (-1) (fun x ↦ by dsimp only [χm]; split_ifs <;> simp)
      (fun x hx ↦ by
        have habs := hspec_abs x hx; dsimp only [χm]
        split_ifs with h
        · rw [abs_of_neg h] at habs; linarith
        · simp) v
    rw [neg_one_mul] at hb
    exact hb

private lemma negInertia_const_on_Icc_isInvertible {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] {a b : ℝ} (hab : a ≤ b)
    {A : ℝ → G →L[ℝ] G} (hcont : ContinuousOn A (Set.Icc a b))
    (hSA : ∀ t ∈ Set.Icc a b, IsSelfAdjoint (A t))
    (hInv : ∀ t ∈ Set.Icc a b, (A t).IsInvertible)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) :
    (A t₁).negInertia = (A t₂).negInertia := by
  have hloc (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc a b) :
      ∀ᶠ t in 𝓝[Set.Icc a b] t₀, (A t).negInertia = (A t₀).negInertia := by
    obtain ⟨δ, Pp, Pm, hδpos, hsum1, hPm_idem, hPp_bound, hPm_bound⟩ :=
      cfc_pos_neg_projections (hSA t₀ ht₀) (hInv t₀ ht₀)
    let S_inf : ℕ∞ :=
      ⨆ (W : Submodule ℝ G) (_ : FiniteDimensional ℝ W) (_ : ∀ w ∈ W, Pm w = w),
        (Module.finrank ℝ W : ℕ∞)
    have hball_eq (T : G →L[ℝ] G) (hT : ‖T - A t₀‖ < δ / 2) : T.negInertia = S_inf := by
      refine le_antisymm ?_ ?_
      · rw [negInertia_le_iff]; intro V hfinV hNegV
        have hinj : Function.Injective (Pm.toLinearMap.domRestrict V) :=
          (injective_iff_map_eq_zero _).mpr fun v hv ↦ by
            by_contra hvne; have hv0 : v.1 ≠ 0 := fun h ↦ hvne (Subtype.ext h)
            have hPpv : Pp v.1 = v.1 := by
              have h1 : (Pp + Pm) v.1 = v.1 := by rw [hsum1]; simp
              rwa [add_apply, show Pm v.1 = 0 from hv, add_zero] at h1
            have hposP := hPp_bound v.1; rw [hPpv, real_inner_self_eq_norm_sq] at hposP
            have := neg_le_of_abs_le (abs_inner_apply_le (T - A t₀) v.1)
            have := sq_pos_of_pos (norm_pos_iff.mpr hv0); have hlt := hNegV v.1 v.2 hv0
            rw [innerBilinForm_apply, show T v.1 = A t₀ v.1 + (T - A t₀) v.1 by simp,
              inner_add_right] at hlt
            nlinarith
        rw [show Module.finrank ℝ V = Module.finrank ℝ ↥(V.map Pm.toLinearMap) by
          rw [← show LinearMap.range (Pm.toLinearMap.domRestrict V) = V.map Pm.toLinearMap by
            ext x; simp]
          exact (LinearMap.finrank_range_of_inj hinj).symm]
        exact le_iSup_of_le (V.map Pm.toLinearMap) <| le_iSup_of_le (Module.Finite.map V _) <|
          le_iSup_of_le (by rintro _ ⟨v, _, rfl⟩; change (Pm * Pm) v = Pm v; rw [hPm_idem]) le_rfl
      · refine iSup₂_le fun W hfinW ↦ iSup_le fun hPmW ↦ le_negInertia_of_isNegDefOn hfinW
          fun w hw hwne ↦ ?_
        have hnegM := hPm_bound w; rw [hPmW w hw, real_inner_self_eq_norm_sq] at hnegM
        have := le_of_abs_le (abs_inner_apply_le (T - A t₀) w)
        have := sq_pos_of_pos (norm_pos_iff.mpr hwne)
        rw [innerBilinForm_apply, show T w = A t₀ w + (T - A t₀) w by simp, inner_add_right]
        nlinarith
    filter_upwards [(hcont t₀ ht₀).eventually (Metric.ball_mem_nhds (A t₀) (half_pos hδpos))]
      with t ht
    rw [hball_eq (A t) (by simpa [dist_eq_norm] using ht),
      hball_eq (A t₀) (by simpa using half_pos hδpos)]
  have hconst_a (t : ℝ) (ht : t ∈ Set.Icc a b) : (A t).negInertia = (A a).negInertia := by
    let S : Set ℝ := {x ∈ Set.Icc a b | (A x).negInertia = (A a).negInertia}
    have hSa : a ∈ S := ⟨Set.left_mem_Icc.mpr hab, rfl⟩
    let M : ℝ := sSup S
    have hS_bdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
    have hM_mem : M ∈ Set.Icc a b :=
      ⟨le_csSup hS_bdd hSa, csSup_le ⟨a, hSa⟩ fun _ hx ↦ hx.1.2⟩
    have hM_eq : (A M).negInertia = (A a).negInertia := by
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hloc M hM_mem)
      obtain ⟨x, hxS, hx_lt⟩ := exists_lt_of_lt_csSup ⟨a, hSa⟩ (sub_lt_self M hr)
      have hx_ball : x ∈ Metric.ball M r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith [le_csSup hS_bdd hxS]⟩
      exact (hball ⟨hx_ball, hxS.1⟩).symm.trans hxS.2
    have hM_eq_b : M = b := by
      by_contra hne
      have hMb : M < b := lt_of_le_of_ne hM_mem.2 hne
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hloc M hM_mem)
      let x₀ := min b (M + r / 2)
      have hx₀_gt : M < x₀ := lt_min hMb (by linarith)
      have hx₀_ball : x₀ ∈ Metric.ball M r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith [min_le_right b (M + r / 2)]⟩
      have hx₀_mem : x₀ ∈ S :=
        ⟨⟨hM_mem.1.trans hx₀_gt.le, min_le_left _ _⟩,
          (hball ⟨hx₀_ball, ⟨hM_mem.1.trans hx₀_gt.le, min_le_left _ _⟩⟩).trans hM_eq⟩
      exact not_lt_of_ge (le_csSup hS_bdd hx₀_mem) hx₀_gt
    by_cases htb : t = b
    · subst htb; rwa [← hM_eq_b]
    · have ht_lt : t < M := hM_eq_b ▸ lt_of_le_of_ne ht.2 htb
      let T : Set ℝ := {x ∈ Set.Icc a M | (A x).negInertia ≠ (A a).negInertia}
      by_contra hne_t
      have hT_ne : T.Nonempty := ⟨t, ⟨ht.1, ht_lt.le⟩, hne_t⟩
      let m := sInf T
      have hT_bdd : BddBelow T := ⟨a, fun _ hx ↦ hx.1.1⟩
      have hm_mem : m ∈ Set.Icc a b :=
        ⟨le_csInf hT_ne fun _ hx ↦ hx.1.1,
         (csInf_le hT_bdd ⟨⟨ht.1, ht_lt.le⟩, hne_t⟩).trans ht_lt.le |>.trans hM_mem.2⟩
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hloc m hm_mem)
      obtain ⟨y, hyT, hy_lt⟩ := exists_lt_of_csInf_lt hT_ne (lt_add_of_pos_right m (half_pos hr))
      have hm_ne : (A m).negInertia ≠ (A a).negInertia := by
        have hy_ball : y ∈ Metric.ball m r := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [csInf_le hT_bdd hyT], by linarith⟩
        exact fun h ↦ hyT.2 ((hball ⟨hy_ball, hyT.1.1, hyT.1.2.trans hM_mem.2⟩).trans h)
      have hma : a < m := lt_of_le_of_ne hm_mem.1 fun h ↦ hm_ne (by rw [← h])
      let z := max a (m - r / 2)
      have hz_lt : z < m := max_lt hma (by linarith)
      have hz_ball : z ∈ Metric.ball m r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right a (m - r / 2)], by linarith⟩
      have hz_eq : (A z).negInertia = (A m).negInertia :=
        hball ⟨hz_ball, ⟨le_max_left _ _, hz_lt.le.trans hm_mem.2⟩⟩
      have hz_not_T : z ∉ T := fun hzT ↦ not_lt_of_ge (csInf_le hT_bdd hzT) hz_lt
      have hz_eq_a : (A z).negInertia = (A a).negInertia := by
        by_contra hne_z
        exact hz_not_T ⟨⟨le_max_left _ _, hz_lt.le.trans (csInf_le hT_bdd
          ⟨⟨ht.1, ht_lt.le⟩, hne_t⟩ |>.trans ht_lt.le)⟩, hne_z⟩
      exact hm_ne (hz_eq.symm.trans hz_eq_a)
  exact (hconst_a t₁ ht₁).trans (hconst_a t₂ ht₂).symm

/-- Sign-reversal sum identity for spectral flow:
`spectralFlow L a b + spectralFlow (-L) a b = dim ker (L b) - dim ker (L a)`. -/
theorem spectralFlow_add_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {L : ℝ → H →L[ℝ] H} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn L (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L s) ∧ (L s).IsFredholm) :
    ContinuousLinearMap.spectralFlow L a b + ContinuousLinearMap.spectralFlow (-L) a b =
      (Module.finrank ℝ (L b).ker : ℤ) - (Module.finrank ℝ (L a).ker : ℤ) := by
  obtain ⟨N, t, K, hPart⟩ := exists_isAdmissibleSchurPartition hab hcont hFred
  have hPartNeg : IsAdmissibleSchurPartition (-L) a b N t K := by
    refine ⟨hPart.1, hPart.2.1, hPart.2.2.1, fun i s hs ↦ ?_⟩
    obtain ⟨hfin, ⟨eD, heD⟩⟩ := hPart.2.2.2 i s hs
    refine ⟨hfin, ⟨ContinuousLinearEquiv.equivOfInverse
      (-(eD : (K i)ᗮ →L[ℝ] (K i)ᗮ)) (-(eD.symm : (K i)ᗮ →L[ℝ] (K i)ᗮ))
      (fun z ↦ by simp) (fun z ↦ by simp), ContinuousLinearMap.ext fun z ↦ ?_⟩⟩
    have hz := DFunLike.congr_fun heD z
    simp only [Pi.neg_apply, comp_apply, map_neg, neg_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype] at hz ⊢
    exact congrArg Neg.neg hz
  have hFredNeg : ∀ s ∈ Set.Icc a b, IsSelfAdjoint ((-L) s) ∧ ((-L) s).IsFredholm := fun s hs ↦
    ⟨(hFred s hs).1.neg, (hFred s hs).2.neg⟩
  rw [spectralFlow_eq_sum_schur hab hcont hFred hPart,
    spectralFlow_eq_sum_schur hab hcont.neg hFredNeg hPartNeg, ← Finset.sum_add_distrib]
  have hstep (i : Fin N) :
      (((schurComplementOp (L (t i.castSucc)) (K i)).negInertia.toNat : ℤ) -
          ((schurComplementOp (L (t i.succ)) (K i)).negInertia.toNat : ℤ)) +
        (((schurComplementOp ((-L) (t i.castSucc)) (K i)).negInertia.toNat : ℤ) -
          ((schurComplementOp ((-L) (t i.succ)) (K i)).negInertia.toNat : ℤ)) =
        (Module.finrank ℝ (L (t i.succ)).ker : ℤ) -
          (Module.finrank ℝ (L (t i.castSucc)).ker : ℤ) := by
    have : FiniteDimensional ℝ (K i) :=
      (hPart.2.2.2 i _ (Set.left_mem_Icc.mpr (hPart.2.2.1 i))).1
    have : CompleteSpace (K i) := FiniteDimensional.completeSpace ℝ (K i)
    have hsub := subinterval_subset_Icc hPart.1 hPart.2.1 hPart.2.2.1 i
    have hsum (s : ℝ) (hs : s ∈ Set.Icc (t i.castSucc) (t i.succ)) :
        ((schurComplementOp (L s) (K i)).negInertia.toNat : ℤ) +
          ((schurComplementOp ((-L) s) (K i)).negInertia.toNat : ℤ) +
          (Module.finrank ℝ (L s).ker : ℤ) = (Module.finrank ℝ (K i) : ℤ) := by
      let S := schurComplementOp (L s) (K i)
      have hSA : IsSelfAdjoint S :=
        isSelfAdjoint_schurComplementOp (hFred s (hsub hs)).1 (hPart.2.2.2 i s hs)
      have hNegS : schurComplementOp ((-L) s) (K i) = -S := by
        refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
        obtain ⟨eD, heD⟩ := (hPart.2.2.2 i s hs).2
        let D := (K i)ᗮ.orthogonalProjectionOnto ∘L L s ∘L (K i)ᗮ.subtypeL
        let w := -(D.inverse ((K i)ᗮ.orthogonalProjectionOnto (L s u.1)))
        have hw : (K i)ᗮ.orthogonalProjectionOnto (L s ((u : H) + (w : H))) = 0 := by
          rw [map_add, map_add]
          change (K i)ᗮ.orthogonalProjectionOnto (L s u.1) + D w = 0
          dsimp only [w]; rw [map_neg, inverse_of_equiv_eq heD]; dsimp only [D]; rw [← heD]; simp
        have hwNeg : (K i)ᗮ.orthogonalProjectionOnto ((-L) s ((u : H) + (w : H))) = 0 := by
          simp only [Pi.neg_apply, neg_apply, map_neg, hw, neg_zero]
        rw [schurComplementOp_inner_of_orth_eq_zero (hPartNeg.2.2.2 i s hs) u v hwNeg,
          neg_apply, inner_neg_left,
          schurComplementOp_inner_of_orth_eq_zero (hPart.2.2.2 i s hs) u v hw,
          Pi.neg_apply, neg_apply, inner_neg_left]
      have hid := LinearMap.BilinForm.negInertiaIndex_add_neg_add_finrank_ker
        (isSymm_innerBilinForm_of_isSelfAdjoint hSA)
      have h1 : S.negInertia.toNat = S.innerBilinForm.negInertiaIndex ⊤ :=
        negInertia_toNat_eq_innerBilinForm_negInertiaIndex S
      have h2 : (-S).negInertia.toNat = (-S.innerBilinForm).negInertiaIndex ⊤ := by
        rw [negInertia_toNat_eq_innerBilinForm_negInertiaIndex, innerBilinForm_neg]
      have h3 : Module.finrank ℝ (LinearMap.ker S.innerBilinForm) = Module.finrank ℝ (L s).ker := by
        have hkerS : LinearMap.ker S.innerBilinForm = S.ker := by
          ext x; simp only [LinearMap.mem_ker, coe_coe]
          have hSymm := isSymm_innerBilinForm_of_isSelfAdjoint hSA
          refine ⟨fun h ↦ ext_inner_left ℝ fun y ↦ ?_, fun h ↦ LinearMap.ext fun y ↦ ?_⟩
          · rw [inner_zero_right, ← innerBilinForm_apply S y x, hSymm.eq y x, h,
              LinearMap.zero_apply]
          · rw [LinearMap.zero_apply, hSymm.eq x y, innerBilinForm_apply, h, inner_zero_right]
        rw [hkerS, (kerSchurComplementEquiv (L s) (K i) (hPart.2.2.2 i s hs)).finrank_eq]
      rw [hNegS, h1, h2, ← h3]; exact_mod_cast hid
    have ha := hsum (t i.castSucc) (Set.left_mem_Icc.mpr (hPart.2.2.1 i))
    have hb := hsum (t i.succ) (Set.right_mem_Icc.mpr (hPart.2.2.1 i))
    linarith only [ha, hb]
  rw [Finset.sum_congr rfl fun i _ ↦ hstep i]
  have hneg : ∑ i : Fin N,
      ((Module.finrank ℝ (L (t i.succ)).ker : ℤ) -
        (Module.finrank ℝ (L (t i.castSucc)).ker : ℤ)) =
      -(∑ i : Fin N,
        ((Module.finrank ℝ (L (t i.castSucc)).ker : ℤ) -
          (Module.finrank ℝ (L (t i.succ)).ker : ℤ))) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hneg, ContinuousLinearMap.fin_sum_sub N
      (fun j : Fin (N + 1) ↦ (Module.finrank ℝ (L (t j)).ker : ℤ)), hPart.1, hPart.2.1]
  ring

/-- Along a continuous path of self-adjoint Fredholm operators on `[a, b]`, if `(L s₀).negInertia`
is finite at one point `s₀ ∈ [a, b]`, then it is finite everywhere on `[a, b]`. -/
lemma negInertia_ne_top_forall_of_exists {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : ℝ → H →L[ℝ] H} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn L (Set.Icc a b))
    (hFred : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (L s) ∧ (L s).IsFredholm)
    (hex : ∃ s₀ ∈ Set.Icc a b, (L s₀).negInertia ≠ ⊤) :
    ∀ s ∈ Set.Icc a b, (L s).negInertia ≠ ⊤ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · obtain ⟨s₀, hs₀, hne₀⟩ := hex; intro s hs
    have h1 : s₀ = a := le_antisymm hs₀.2 hs₀.1
    have h2 : s = a := le_antisymm hs.2 hs.1
    rwa [h2, ← h1]
  obtain ⟨N, t, K, hPart⟩ := exists_isAdmissibleSchurPartition hab hcont hFred
  have hstep (i : Fin N) :
      (∃ s ∈ Set.Icc (t i.castSucc) (t i.succ), (L s).negInertia ≠ ⊤) ↔
        ∀ s ∈ Set.Icc (t i.castSucc) (t i.succ), (L s).negInertia ≠ ⊤ := by
    have : FiniteDimensional ℝ (K i) :=
      (hPart.2.2.2 i _ (Set.left_mem_Icc.mpr (hPart.2.2.1 i))).1
    have : CompleteSpace (K i) := FiniteDimensional.completeSpace ℝ (K i)
    have hsub := subinterval_subset_Icc hPart.1 hPart.2.1 hPart.2.2.1 i
    have hD_const : ∀ s₁ ∈ Set.Icc (t i.castSucc) (t i.succ),
        ∀ s₂ ∈ Set.Icc (t i.castSucc) (t i.succ),
        ((K i)ᗮ.orthogonalProjectionOnto ∘L L s₁ ∘L (K i)ᗮ.subtypeL).negInertia =
          ((K i)ᗮ.orthogonalProjectionOnto ∘L L s₂ ∘L (K i)ᗮ.subtypeL).negInertia :=
      fun s₁ hs₁ s₂ hs₂ ↦ negInertia_const_on_Icc_isInvertible (hPart.2.2.1 i)
        (continuous_const.continuousOn.clm_comp
          ((hcont.mono hsub).clm_comp continuous_const.continuousOn))
        (fun s hs ↦ isSelfAdjoint_compress (hFred s (hsub hs)).1 (K i)ᗮ)
        (fun s hs ↦ (hPart.2.2.2 i s hs).2) hs₁ hs₂
    refine ⟨fun ⟨s₁, hs₁, hne₁⟩ s₂ hs₂ ↦ ?_, fun hall ↦ ⟨t i.castSucc,
      Set.left_mem_Icc.mpr (hPart.2.2.1 i), hall _ (Set.left_mem_Icc.mpr (hPart.2.2.1 i))⟩⟩
    have heq₁ := negInertia_eq_add_schurComplementOp (hFred s₁ (hsub hs₁)).1 (hPart.2.2.2 i s₁ hs₁)
    have heq₂ := negInertia_eq_add_schurComplementOp (hFred s₂ (hsub hs₂)).1 (hPart.2.2.2 i s₂ hs₂)
    rw [heq₁] at hne₁
    rw [heq₂]
    exact WithTop.add_ne_top.mpr
      ⟨finite_negInertia_of_finDim _, hD_const s₁ hs₁ s₂ hs₂ ▸ (WithTop.add_ne_top.mp hne₁).2⟩
  have hcover (M : ℕ) (b' : ℝ) (hlt' : a < b') (t' : Fin (M + 1) → ℝ)
      (h0' : t' 0 = a) (hlast' : t' (Fin.last M) = b')
      (hmono' : ∀ i : Fin M, t' i.castSucc ≤ t' i.succ) (s : ℝ) (hs : s ∈ Set.Icc a b') :
      ∃ i : Fin M, s ∈ Set.Icc (t' i.castSucc) (t' i.succ) := by
    induction M generalizing b' with
    | zero => exact absurd (h0'.symm.trans hlast') hlt'.ne
    | succ n ih =>
      by_cases hle : s ≤ t' (Fin.last n).castSucc
      · by_cases hlt_mid : a < t' (Fin.last n).castSucc
        · obtain ⟨j, hj⟩ := ih (t' (Fin.last n).castSucc) hlt_mid
            (fun k : Fin (n + 1) ↦ t' k.castSucc) h0' rfl (fun k ↦ hmono' k.castSucc) ⟨hs.1, hle⟩
          exact ⟨Fin.castSucc j, hj⟩
        · have heq_a : t' (Fin.last n).castSucc = a :=
            le_antisymm (not_lt.mp hlt_mid)
              (h0' ▸ Fin.monotone_iff_le_succ.mpr hmono' (Fin.zero_le _))
          have hs_eq : s = a := le_antisymm (heq_a ▸ hle) hs.1
          refine ⟨⟨0, Nat.zero_lt_succ n⟩, ?_, ?_⟩
          · rw [hs_eq]; exact le_of_eq
              (by rw [show (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).castSucc = 0 from Fin.ext rfl,
                h0'])
          · rw [hs_eq]; exact h0' ▸ hmono' ⟨0, Nat.zero_lt_succ n⟩
      · push Not at hle
        exact ⟨Fin.last n, ⟨hle.le, hlast' ▸ hs.2⟩⟩
  have hleft_iff (k : ℕ) (hk : k < N) :
      (L (t ⟨k, by omega⟩)).negInertia ≠ ⊤ ↔ (L a).negInertia ≠ ⊤ := by
    induction k with
    | zero =>
      have ht0 : t ⟨0, by omega⟩ = a := hPart.1
      rw [ht0]
    | succ m ih =>
      have hm : m < N := by omega
      have h1 : (L (t ⟨m + 1, by omega⟩)).negInertia ≠ ⊤ ↔
          (L (t ⟨m, by omega⟩)).negInertia ≠ ⊤ := by
        have h_l : (L (t (⟨m, hm⟩ : Fin N).castSucc)).negInertia ≠ ⊤ ↔
            ∃ s ∈ Set.Icc (t (⟨m, hm⟩ : Fin N).castSucc) (t (⟨m, hm⟩ : Fin N).succ),
              (L s).negInertia ≠ ⊤ :=
          ⟨fun h ↦ ⟨_, Set.left_mem_Icc.mpr (hPart.2.2.1 ⟨m, hm⟩), h⟩,
           fun hex' ↦ (hstep ⟨m, hm⟩).mp hex' _ (Set.left_mem_Icc.mpr (hPart.2.2.1 ⟨m, hm⟩))⟩
        have h_r : (L (t (⟨m, hm⟩ : Fin N).succ)).negInertia ≠ ⊤ ↔
            ∃ s ∈ Set.Icc (t (⟨m, hm⟩ : Fin N).castSucc) (t (⟨m, hm⟩ : Fin N).succ),
              (L s).negInertia ≠ ⊤ :=
          ⟨fun h ↦ ⟨_, Set.right_mem_Icc.mpr (hPart.2.2.1 ⟨m, hm⟩), h⟩,
           fun hex' ↦ (hstep ⟨m, hm⟩).mp hex' _ (Set.right_mem_Icc.mpr (hPart.2.2.1 ⟨m, hm⟩))⟩
        exact h_r.trans h_l.symm
      exact h1.trans (ih hm)
  obtain ⟨s₀, hs₀, hne₀⟩ := hex
  obtain ⟨i₀, hi₀⟩ := hcover N b hlt t hPart.1 hPart.2.1 hPart.2.2.1 s₀ hs₀
  have ha_ne : (L a).negInertia ≠ ⊤ := (hleft_iff i₀.1 i₀.2).mp
    ((hstep i₀).mp ⟨s₀, hi₀, hne₀⟩ _ (Set.left_mem_Icc.mpr (hPart.2.2.1 i₀)))
  intro s hs
  obtain ⟨i, hi⟩ := hcover N b hlt t hPart.1 hPart.2.1 hPart.2.2.1 s hs
  exact (hstep i).mp ⟨_, Set.left_mem_Icc.mpr (hPart.2.2.1 i), (hleft_iff i.1 i.2).mpr ha_ne⟩ s hi

end SignReversalAndInertia

end Papers.arxiv_2410_06930

end
