module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Barski, Rafał Łochowski, "Affine
   term structure models driven by independent L\'evy processes", arXiv:2402.07503,
   https://arxiv.org/abs/2402.07503. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.AffineTermStructure.Riccati
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Laplace
import TauCeti.MeasureTheory.Measure.Tight.Basic

/-!
# Generalized Riccati Equations and Stationary Limit Laws for Conservative CBI Processes

This module formalizes,
proving **unconditionally under standard Lean axioms** both Lemma
`\ref{lem:ats-stationary-riccati-decay}` and the complete Keller-Ressel & Mijatović (2012)
stationary limit theorem (`\label{thm:ats-stationary-keller-ressel-mijatovic}`) for conservative CBI
processes:

1. **Subcritical Riccati decay and change of variables**: for any admissible `P : CBIParams` with
   $\mathcal{R}_P < 0$ on $(0, \infty)$ and any nonnegative global forward ODE solution $\psi$ of
   $\psi' = \mathcal{R}_P(\psi)$, $\psi(0) = u \ge 0$:
   * if $u = 0$, $\psi \equiv 0$ on $[0, \infty)$;
   * if $u > 0$, $\psi(t) > 0$ and $\psi'(t) < 0$ for all $t \ge 0$, $\psi$ is strictly decreasing
     on $[0, \infty)$, and $\lim_{t \to \infty} \psi(t) = 0$;
   * finite-horizon substitution $\int_0^T \mathcal{F}_P(\psi(s))\,\mathrm{d}s =
     \int_{\psi(T)}^u \frac{\mathcal{F}_P(\lambda)}{-\mathcal{R}_P(\lambda)}\,\mathrm{d}\lambda$ and
     monotone improper-integral identity in $\mathbb{R}_{\ge 0}^\infty$ on $(0, \infty) / (0, u]$.
2. **Keller-Ressel & Mijatović Stationary Limit Theorem** (`keller_ressel_mijatovic_stationary_iff`
   and `keller_ressel_mijatovic_laplace_eq`): since `exists_unique_riccati_psi_pos` and
   `exists_unique_riccati_psi` hold unconditionally under standard Lean axioms for any
   `IsConservativeCBIFamily` (whose parameter tuple satisfies `params.IsConservative`), under
   non-trivial immigration ($\exists \lambda_0 > 0,\,\mathcal{F}_P(\lambda_0) > 0$), weak
   convergence of all transition laws $(P_x) \circ R_t^{-1}$ ($x \ge 0$) as $t \to \infty$ to a
   Borel probability measure $\nu_\infty$ on $[0, \infty)$ is equivalent to
   $\mathcal{R}_P(\lambda) < 0$ for all $\lambda > 0$ together with
   $\int_0^1 \frac{\mathcal{F}_P(\lambda)}{|\mathcal{R}_P(\lambda)|}\,\mathrm{d}\lambda <
   \infty$, and the limit law $\nu_\infty$ has Laplace transform
   $\int e^{-u y}\,\nu_\infty(\mathrm{d}y) =
   \exp(\int_0^u \frac{\mathcal{F}_P(\lambda)}{\mathcal{R}_P(\lambda)}\,\mathrm{d}\lambda)$ for all
   $u \ge 0$.

## Main declarations

* `ProbabilityTheory.riccati_eq_zero_of_init_zero`,
  `ProbabilityTheory.riccati_pos_strictAnti_tendsto_zero`,
  `ProbabilityTheory.riccati_integral_immigration_eq_sub`,
  `ProbabilityTheory.riccati_lintegral_immigration_eq`.
* `ProbabilityTheory.marginalProbMeasure`,
  `ProbabilityTheory.keller_ressel_mijatovic_stationary_iff`,
  `ProbabilityTheory.keller_ressel_mijatovic_laplace_eq`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Subcritical Riccati Decay and Change-of-Variables Formula -/

section SubcriticalRiccati

/-- If $\mathcal{R}_P(\lambda) < 0$ for all $\lambda > 0$, any nonnegative global forward ODE
solution of $\psi' = \mathcal{R}_P(\psi)$ with $\psi(0) = 0$ vanishes identically on $[0, \infty)$.
-/
theorem riccati_eq_zero_of_init_zero (P : CBIParams)
    (hsub : ∀ ⦃lam : ℝ⦄, 0 < lam → P.branchingMechanism lam < 0)
    {ψ : ℝ → ℝ} (hψ : ODE.IsGlobalODESolutionIci (fun _ y ↦ P.branchingMechanism y) 0 ψ)
    (hψ_nn : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ ψ t) :
    EqOn ψ 0 (Ici 0) := by
  have hnonpos : ∀ t : ℝ, 0 ≤ t → P.branchingMechanism (ψ t) ≤ 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le (hψ_nn ht) with h0 | hpos
    · simp [← h0]
    · exact (hsub hpos).le
  have hanti : AntitoneOn ψ (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hψ.continuousOn ?_ ?_
    · intro t ht
      have ht0 : 0 < t := by simpa [interior_Ici] using ht
      exact (hψ.hasDerivAt ht0).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 < t := by simpa [interior_Ici] using ht
      rw [(hψ.hasDerivAt ht0).deriv]
      exact hnonpos t ht0.le
  intro t ht
  exact le_antisymm ((hanti (mem_Ici.mpr le_rfl) ht ht).trans_eq hψ.apply_zero) (hψ_nn ht)

/-- For $\mathcal{R}_P < 0$ on $(0, \infty)$ and $u > 0$, any nonnegative global forward ODE
solution $\psi$ of $\psi' = \mathcal{R}_P(\psi)$, $\psi(0) = u$, satisfies $\psi(t) > 0$,
$\psi'(t) < 0$, strict decrease on $[0, \infty)$, and $\lim_{t \to \infty} \psi(t) = 0$. -/
theorem riccati_pos_strictAnti_tendsto_zero (P : CBIParams)
    (hsub : ∀ ⦃lam : ℝ⦄, 0 < lam → P.branchingMechanism lam < 0)
    {u : ℝ} (hu : 0 < u) {ψ : ℝ → ℝ}
    (hψ : ODE.IsGlobalODESolutionIci (fun _ y ↦ P.branchingMechanism y) u ψ)
    (hψ_nn : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ ψ t) :
    (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 < ψ t) ∧
    StrictAntiOn ψ (Ici 0) ∧
    Tendsto ψ atTop (𝓝 0) := by
  have hnonpos : ∀ t : ℝ, 0 ≤ t → P.branchingMechanism (ψ t) ≤ 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le (hψ_nn ht) with h0 | hpos
    · simp [← h0]
    · exact (hsub hpos).le
  have hanti : AntitoneOn ψ (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hψ.continuousOn ?_ ?_
    · intro t ht
      have ht0 : 0 < t := by simpa [interior_Ici] using ht
      exact (hψ.hasDerivAt ht0).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 < t := by simpa [interior_Ici] using ht
      rw [(hψ.hasDerivAt ht0).deriv]
      exact hnonpos t ht0.le
  have hψ_le_u : ∀ t : ℝ, 0 ≤ t → ψ t ≤ u := fun t ht ↦
    (hanti (mem_Ici.mpr le_rfl) ht ht).trans_eq hψ.apply_zero
  obtain ⟨K, _, hK_bd⟩ := P.branchingMechanism_ge_neg_linear_on_Icc hu.le
  have hpos : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 < ψ t := by
    intro t ht
    let g : ℝ → ℝ := fun s ↦ Real.exp (K * s) * ψ s
    have hg_cont : ContinuousOn g (Ici 0) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        hψ.continuousOn
    have hg_deriv : ∀ s : ℝ, 0 < s →
        HasDerivAt g (Real.exp (K * s) * (P.branchingMechanism (ψ s) + K * ψ s)) s := fun s hs ↦ by
      have he : HasDerivAt (fun r : ℝ ↦ Real.exp (K * r)) (K * Real.exp (K * s)) s :=
        (((hasDerivAt_id' s).const_mul K).exp).congr_deriv (by ring)
      exact (he.mul (hψ.hasDerivAt hs)).congr_deriv (by ring)
    have hg_mono : MonotoneOn g (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont ?_ ?_
      · intro s hs
        have hs0 : 0 < s := by simpa [interior_Ici] using hs
        exact (hg_deriv s hs0).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs0 : 0 < s := by simpa [interior_Ici] using hs
        rw [(hg_deriv s hs0).deriv]
        refine mul_nonneg (Real.exp_pos _).le ?_
        have hbd := hK_bd (ψ s) ⟨hψ_nn hs0.le, hψ_le_u s hs0.le⟩
        linarith
    have h0t := hg_mono (mem_Ici.mpr le_rfl) ht ht
    dsimp only [g] at h0t
    rw [mul_zero, Real.exp_zero, one_mul, hψ.apply_zero] at h0t
    have hprod_pos : 0 < Real.exp (K * t) * ψ t := hu.trans_le h0t
    exact pos_of_mul_pos_right hprod_pos (Real.exp_pos _).le
  have hstrict : StrictAntiOn ψ (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hψ.continuousOn fun t ht ↦ ?_
    have ht0 : 0 < t := by simpa [interior_Ici] using ht
    rw [(hψ.hasDerivAt ht0).deriv]
    exact hsub (hpos ht0.le)
  have htend : Tendsto ψ atTop (𝓝 0) := by
    let ψ_nn : ℝ≥0 → ℝ := fun t ↦ ψ (t : ℝ)
    have h_anti_nn : Antitone ψ_nn := fun a b hab ↦
      hanti a.coe_nonneg b.coe_nonneg (NNReal.coe_le_coe.mpr hab)
    have hbdd_nn : BddBelow (range ψ_nn) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hψ_nn t.coe_nonneg⟩
    let L : ℝ := ⨅ t : ℝ≥0, ψ_nn t
    have htend_nn : Tendsto ψ_nn atTop (𝓝 L) := tendsto_atTop_ciInf h_anti_nn hbdd_nn
    have htend_real : Tendsto ψ atTop (𝓝 L) := by
      rw [Metric.tendsto_atTop] at htend_nn ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := htend_nn ε hε
      refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
      have ht0 : 0 ≤ t := N.coe_nonneg.trans ht
      have hNle : N ≤ t.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht0]; exact ht
      simpa [ψ_nn, Real.coe_toNNReal t ht0] using hN t.toNNReal hNle
    have hL_nn : 0 ≤ L := le_ciInf fun t ↦ hψ_nn t.coe_nonneg
    suffices hL0 : L = 0 by rwa [hL0] at htend_real
    by_contra hL_ne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL_ne)
    have hRL_neg : P.branchingMechanism L < 0 := hsub hL_pos
    let δ : ℝ := -P.branchingMechanism L / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hcont_L : ContinuousWithinAt P.branchingMechanism (Ici 0) L :=
      P.continuousOn_branchingMechanism L hL_pos.le
    have hR_lim : Tendsto (fun t : ℝ ↦ P.branchingMechanism (ψ t)) atTop
        (𝓝 (P.branchingMechanism L)) :=
      hcont_L.tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨htend_real, (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hψ_nn ht⟩)
    have hev : ∀ᶠ t : ℝ in atTop, P.branchingMechanism (ψ t) ≤ -δ :=
      hR_lim.eventually (Iic_mem_nhds (by dsimp [δ]; linarith))
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hev.and (eventually_gt_atTop (0 : ℝ)))
    let T₁ : ℝ := T₀ + (u + 1) / δ
    have hdiv_pos : 0 < (u + 1) / δ := div_pos (by linarith) hδ_pos
    have hT₀_pos : 0 < T₀ := (hT₀ T₀ le_rfl).2
    have hftc : ∫ s in T₀..T₁, P.branchingMechanism (ψ s) = ψ T₁ - ψ T₀ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := ψ)
        (fun s hs ↦ ?_) ?_
      · rw [uIcc_of_le (by dsimp [T₁]; linarith)] at hs
        exact hψ.hasDerivAt (lt_of_lt_of_le hT₀_pos hs.1)
      · refine (P.continuousOn_branchingMechanism.comp hψ.continuousOn
          (fun s hs ↦ hψ_nn hs)).mono ?_ |>.intervalIntegrable
        rw [uIcc_of_le (by dsimp [T₁]; linarith)]
        exact fun s hs ↦ le_trans hT₀_pos.le hs.1
    have hint_ub : ∫ s in T₀..T₁, P.branchingMechanism (ψ s) ≤ -(u + 1) := by
      have hconst_int : ∫ _ in T₀..T₁, (-δ) = -(u + 1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        dsimp only [T₁]
        have : T₀ + (u + 1) / δ - T₀ = (u + 1) / δ := by ring
        rw [this]
        field_simp [hδ_pos.ne']
      rw [← hconst_int]
      refine intervalIntegral.integral_mono_on (by dsimp [T₁]; linarith) ?_
        intervalIntegrable_const fun s hs ↦ (hT₀ s hs.1).1
      refine (P.continuousOn_branchingMechanism.comp hψ.continuousOn
        (fun s hs ↦ hψ_nn hs)).mono ?_ |>.intervalIntegrable
      rw [uIcc_of_le (by dsimp [T₁]; linarith)]
      exact fun s hs ↦ le_trans hT₀_pos.le hs.1
    have hψT₀_le : ψ T₀ ≤ u := hψ_le_u T₀ hT₀_pos.le
    have hψT₁_nn : 0 ≤ ψ T₁ := hψ_nn (by dsimp [T₁]; linarith)
    linarith
  exact ⟨hpos, hstrict, htend⟩

/-- Finite-horizon change of variables for subcritical CBI Riccati solutions ($u > 0$, $T \ge 0$):
$\int_0^T \mathcal{F}_P(\psi(s))\,\mathrm{d}s =
\int_{\psi(T)}^u \frac{\mathcal{F}_P(\lambda)}{-\mathcal{R}_P(\lambda)}\,\mathrm{d}\lambda$. -/
theorem riccati_integral_immigration_eq_sub (P : CBIParams)
    (hsub : ∀ ⦃lam : ℝ⦄, 0 < lam → P.branchingMechanism lam < 0)
    {u : ℝ} (hu : 0 < u) {ψ : ℝ → ℝ}
    (hψ : ODE.IsGlobalODESolutionIci (fun _ y ↦ P.branchingMechanism y) u ψ)
    (hψ_nn : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ ψ t)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, P.immigrationMechanism (ψ s) =
      ∫ lam in ψ T..u, P.immigrationMechanism lam / (-P.branchingMechanism lam) := by
  obtain ⟨hpos, hstrict, _⟩ := riccati_pos_strictAnti_tendsto_zero P hsub hu hψ hψ_nn
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp [hψ.apply_zero]
  · let q : ℝ → ℝ := fun lam ↦ P.immigrationMechanism lam / (-P.branchingMechanism lam)
    have hψ_im : ψ '' uIcc 0 T ⊆ Icc (ψ T) u := by
      rw [uIcc_of_le hT]
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨(hstrict.antitoneOn hs.1 hT hs.2),
        (hstrict.antitoneOn le_rfl hs.1 hs.1).trans_eq hψ.apply_zero⟩
    have hq_Icc : ContinuousOn q (Icc (ψ T) u) :=
      (P.continuousOn_immigrationMechanism.mono
          (fun z (hz : z ∈ Icc (ψ T) u) ↦ (hpos hT).le.trans hz.1)).div
        (P.continuousOn_branchingMechanism.neg.mono
          (fun z (hz : z ∈ Icc (ψ T) u) ↦ (hpos hT).le.trans hz.1))
        fun z hz ↦ neg_ne_zero.mpr (hsub (lt_of_lt_of_le (hpos hT) hz.1)).ne
    have hq_cont : ContinuousOn q (ψ '' uIcc 0 T) := hq_Icc.mono hψ_im
    have hψ_cont : ContinuousOn ψ (uIcc 0 T) := by
      rw [uIcc_of_le hT]; exact hψ.continuousOn_Icc T
    have hψ'_cont : ContinuousOn (fun s ↦ P.branchingMechanism (ψ s)) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact P.continuousOn_branchingMechanism.comp hψ.continuousOn
        (fun s hs ↦ hψ_nn hs) |>.mono Icc_subset_Ici_self
    have hsubst := intervalIntegral.integral_comp_mul_deriv'' (a := 0) (b := T)
      hψ_cont
      (fun s hs ↦ by
        rw [min_eq_left hT, max_eq_right hT] at hs
        exact (hψ.hasDerivAt hs.1).hasDerivWithinAt)
      hψ'_cont hq_cont
    rw [hψ.apply_zero, intervalIntegral.integral_symm (ψ T) u] at hsubst
    have hsubst_neg : ∫ lam in ψ T..u, q lam =
        -(∫ x in (0 : ℝ)..T, (q ∘ ψ) x * P.branchingMechanism (ψ x)) := by linarith
    change ∫ s in (0 : ℝ)..T, P.immigrationMechanism (ψ s) = ∫ lam in ψ T..u, q lam
    rw [hsubst_neg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hT] at hs
    have hne : P.branchingMechanism (ψ s) ≠ 0 := (hsub (hpos hs.1)).ne
    dsimp only [Function.comp_apply, q]
    field_simp [hne]

/-- Monotone improper-integral identity in $\mathbb{R}_{\ge 0}^\infty$ ($u > 0$):
$\int_{(0, \infty)} \mathcal{F}_P(\psi(s))\,\mathrm{d}s =
\int_{(0, u]} \frac{\mathcal{F}_P(\lambda)}{-\mathcal{R}_P(\lambda)}\,\mathrm{d}\lambda$. -/
theorem riccati_lintegral_immigration_eq (P : CBIParams)
    (hsub : ∀ ⦃lam : ℝ⦄, 0 < lam → P.branchingMechanism lam < 0)
    {u : ℝ} (hu : 0 < u) {ψ : ℝ → ℝ}
    (hψ : ODE.IsGlobalODESolutionIci (fun _ y ↦ P.branchingMechanism y) u ψ)
    (hψ_nn : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ ψ t) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (P.immigrationMechanism (ψ s)) =
      ∫⁻ lam in Ioc 0 u,
        ENNReal.ofReal (P.immigrationMechanism lam / (-P.branchingMechanism lam)) := by
  obtain ⟨hpos, hstrict, htend⟩ := riccati_pos_strictAnti_tendsto_zero P hsub hu hψ hψ_nn
  have hlhs_mct : Tendsto (fun n : ℕ ↦
      ∫⁻ s in Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (P.immigrationMechanism (ψ s)))
      atTop (𝓝 (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (P.immigrationMechanism (ψ s)))) := by
    have hunion : (⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ)) = Ioi 0 := by
      ext s; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      exact ⟨fun ⟨n, hs0, _⟩ ↦ hs0, fun hs0 ↦
        let ⟨n, hn⟩ := exists_nat_ge s
        ⟨n, hs0, hn⟩⟩
    have hmono_s : Monotone (fun n : ℕ ↦ Ioc (0 : ℝ) (n : ℝ)) :=
      fun _ _ hij ↦ Ioc_subset_Ioc_right (Nat.cast_le.mpr hij)
    rw [← hunion, setLIntegral_iUnion_of_directed _ hmono_s.directed_le]
    exact tendsto_atTop_iSup fun i j hij ↦ lintegral_mono_set (hmono_s hij)
  have hrhs_mct : Tendsto (fun n : ℕ ↦
      ∫⁻ lam in Ioc (ψ (n : ℝ)) u,
        ENNReal.ofReal (P.immigrationMechanism lam / (-P.branchingMechanism lam)))
      atTop (𝓝 (∫⁻ lam in Ioc 0 u,
        ENNReal.ofReal (P.immigrationMechanism lam / (-P.branchingMechanism lam)))) := by
    have hunion : (⋃ n : ℕ, Ioc (ψ (n : ℝ)) u) = Ioc 0 u := by
      ext lam; simp only [mem_iUnion, mem_Ioc]
      refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨(hpos (Nat.cast_nonneg n)).trans h1, h2⟩, fun ⟨hl0, hlu⟩ ↦ ?_⟩
      obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hl0))
      have hN_nn : (N : ℝ) ≤ (⌈max (N : ℝ) 0⌉₊ : ℝ) :=
        (le_max_left _ _).trans (Nat.le_ceil _)
      exact ⟨⌈max (N : ℝ) 0⌉₊, hN _ hN_nn, hlu⟩
    have hmono_r : Monotone (fun n : ℕ ↦ Ioc (ψ (n : ℝ)) u) :=
      fun i j hij ↦ Ioc_subset_Ioc_left
        (hstrict.antitoneOn (Nat.cast_nonneg i) (Nat.cast_nonneg j) (Nat.cast_le.mpr hij))
    rw [← hunion, setLIntegral_iUnion_of_directed _ hmono_r.directed_le]
    exact tendsto_atTop_iSup fun i j hij ↦ lintegral_mono_set (hmono_r hij)
  refine tendsto_nhds_unique hlhs_mct (hrhs_mct.congr fun n ↦ ?_)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hψn_le : ψ (n : ℝ) ≤ u :=
    (hstrict.antitoneOn le_rfl hn hn).trans_eq hψ.apply_zero
  have hlhs_fin : ∫⁻ s in Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (P.immigrationMechanism (ψ s)) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..(n : ℝ), P.immigrationMechanism (ψ s)) := by
    rw [intervalIntegral.integral_of_le hn]
    have hcont_on : ContinuousOn (fun s ↦ P.immigrationMechanism (ψ s)) (Icc 0 (n : ℝ)) :=
      (P.continuousOn_immigrationMechanism.comp hψ.continuousOn fun r hr ↦ hψ_nn hr).mono
        Icc_subset_Ici_self
    have hint_on : IntegrableOn (fun s ↦ P.immigrationMechanism (ψ s)) (Ioc 0 (n : ℝ)) :=
      hcont_on.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact (ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        P.immigrationMechanism_nonneg (hψ_nn hs.1.le))).symm
  have hrhs_fin : ∫⁻ lam in Ioc (ψ (n : ℝ)) u,
        ENNReal.ofReal (P.immigrationMechanism lam / (-P.branchingMechanism lam)) =
      ENNReal.ofReal
        (∫ lam in ψ (n : ℝ)..u, P.immigrationMechanism lam / (-P.branchingMechanism lam)) := by
    rw [intervalIntegral.integral_of_le hψn_le]
    have hpos_n : 0 < ψ (n : ℝ) := hpos hn
    have hcont_q : ContinuousOn (fun lam ↦ P.immigrationMechanism lam / (-P.branchingMechanism lam))
        (Icc (ψ (n : ℝ)) u) :=
      (P.continuousOn_immigrationMechanism.mono
          (fun z (hz : z ∈ Icc (ψ (n : ℝ)) u) ↦ hpos_n.le.trans hz.1)).div
        (P.continuousOn_branchingMechanism.neg.mono
          (fun z (hz : z ∈ Icc (ψ (n : ℝ)) u) ↦ hpos_n.le.trans hz.1))
        fun z hz ↦ neg_ne_zero.mpr (hsub (lt_of_lt_of_le hpos_n hz.1)).ne
    have hint_q : IntegrableOn (fun lam ↦ P.immigrationMechanism lam / (-P.branchingMechanism lam))
        (Ioc (ψ (n : ℝ)) u) := hcont_q.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact (ofReal_integral_eq_lintegral_ofReal hint_q
      (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦
        div_nonneg (P.immigrationMechanism_nonneg (hpos_n.trans hz.1).le)
          (neg_pos.mpr (hsub (hpos_n.trans hz.1))).le)).symm
  rw [hlhs_fin, hrhs_fin, riccati_integral_immigration_eq_sub P hsub hu hψ hψ_nn hn]

end SubcriticalRiccati

/-! ### 3. Keller-Ressel & Mijatović Stationary Limit Theorem -/

section StationaryLimitLaw

/-- Marginal probability measure $(P_x) \circ R_t^{-1} \in \mathcal{P}(\mathbb{R})$ of a
nonnegative càdlàg Markov family at initial state $x \ge 0$ and time $t \ge 0$. -/
def marginalProbMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R) {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) :
    ProbabilityMeasure ℝ :=
  ⟨(P x).map (R t), by
    let : IsProbabilityMeasure (P x) := hM.isProbabilityMeasure hx
    exact (Measure.isProbabilityMeasure_map_iff
      (((hM.stronglyAdapted t).mono (ℱ.le t)).measurable.aemeasurable)).mpr inferInstance⟩

@[simp, grind =]
lemma coe_marginalProbMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R) {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) :
    (marginalProbMeasure hM hx t : Measure ℝ) = (P x).map (R t) := rfl

private lemma marginalProbMeasure_Iio_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R) {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) :
    ((P x).map (R t)) (Iio 0) = 0 := by
  rw [Measure.map_apply (((hM.stronglyAdapted t).mono (ℱ.le t)).measurable) measurableSet_Iio]
  refine measure_mono_null (fun ω (hω : R t ω < 0) ↦ ?_) (ae_iff.mp (hM.ae_nonneg hx))
  simp only [mem_ofPred_eq, not_forall, not_le]
  exact ⟨t, hω⟩

private lemma map_toNNReal_toReal_eq_self_of_Iio_zero {μ : Measure ℝ} (h0 : μ (Iio 0) = 0) :
    (μ.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = μ := by
  rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
  refine (Measure.map_congr ?_).trans Measure.map_id
  have hs : MeasurableSet {a : ℝ | ¬ ((a.toNNReal : ℝ≥0) : ℝ) = a} :=
    (measurableSet_eq_fun
      (NNReal.continuous_coe.comp continuous_real_toNNReal).measurable measurable_id).compl
  change ∀ᵐ a ∂μ, ((a.toNNReal : ℝ≥0) : ℝ) = a
  rw [ae_iff]
  refine measure_mono_null (fun y hy ↦ ?_) h0
  by_contra hy_nn
  exact hy (Real.coe_toNNReal y (not_lt.mp hy_nn))

private lemma laplaceTransform_map_toNNReal_of_Iio_zero {μ : Measure ℝ} (h0 : μ (Iio 0) = 0)
    {u : ℝ} :
    TauCeti.laplaceTransform (μ.map Real.toNNReal) u = ∫ y, Real.exp (-u * y) ∂μ := by
  rw [TauCeti.laplaceTransform_apply,
    integral_map continuous_real_toNNReal.measurable.aemeasurable (by fun_prop)]
  refine integral_congr_ae ?_
  have hnn : ∀ᵐ y ∂μ, 0 ≤ y := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) h0
    exact lt_of_not_ge hy
  filter_upwards [hnn] with y hy
  rw [Real.coe_toNNReal y hy, neg_mul]

/-- Continuous-time Laplace-transform weak convergence criterion on $[0, \infty)$: if probability
measures $(\mu_t)_{t \ge 0}$ and $\mu$ on $\mathbb{R}$ are concentrated on $[0, \infty)$ and
$\int e^{-u y}\,\mu_t(\mathrm{d}y) \to \int e^{-u y}\,\mu(\mathrm{d}y)$ as $t \to \infty$ for every
$u \ge 0$, then $\mu_t \Rightarrow \mu$ in `ProbabilityMeasure ℝ` as $t \to \infty$. -/
private lemma tendsto_probabilityMeasure_atTop_of_tendsto_laplace
    {μp : ℝ≥0 → ProbabilityMeasure ℝ} {νp : ProbabilityMeasure ℝ}
    (hsupp_t : ∀ t, (μp t : Measure ℝ) (Iio 0) = 0) (hsupp : (νp : Measure ℝ) (Iio 0) = 0)
    (hlap : ∀ u : ℝ, 0 ≤ u →
      Tendsto (fun t : ℝ≥0 ↦ ∫ y, Real.exp (-u * y) ∂(μp t : Measure ℝ)) atTop
        (𝓝 (∫ y, Real.exp (-u * y) ∂(νp : Measure ℝ)))) :
    Tendsto μp atTop (𝓝 νp) := by
  rw [tendsto_iff_seq_tendsto]
  intro ts hts
  let σ : ℕ → Measure ℝ≥0 := fun n ↦ ((μp (ts n) : Measure ℝ)).map Real.toNNReal
  let ρ : Measure ℝ≥0 := (νp : Measure ℝ).map Real.toNNReal
  have hσ_prob : ∀ n, IsProbabilityMeasure (σ n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff
      continuous_real_toNNReal.measurable.aemeasurable).mpr (μp (ts n)).2
  have hρ_prob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff
      continuous_real_toNNReal.measurable.aemeasurable).mpr νp.2
  have hlap_nn : ∀ s : ℝ, 0 ≤ s →
      Tendsto (fun n ↦ TauCeti.laplaceTransform (σ n) s) atTop
        (𝓝 (TauCeti.laplaceTransform ρ s)) := fun s hs ↦ by
    simp only [σ, ρ, laplaceTransform_map_toNNReal_of_Iio_zero (hsupp_t _),
      laplaceTransform_map_toNNReal_of_Iio_zero hsupp]
    exact (hlap s hs).comp hts
  have htight : IsTightMeasureSet (Set.range σ) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hε_top : ε = ∞
    · exact ⟨∅, isCompact_empty, fun _ _ ↦ hε_top ▸ le_top⟩
    set δ : ℝ := min (ε.toReal / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos (ENNReal.toReal_pos hε.ne' hε_top)) zero_lt_one
    have hδ_le : ENNReal.ofReal δ ≤ ε :=
      (ENNReal.ofReal_le_ofReal
        ((min_le_left _ _).trans (half_le_self ENNReal.toReal_nonneg))).trans
          (by rw [ENNReal.ofReal_toReal hε_top])
    have hc_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hcont0 : Tendsto (TauCeti.laplaceTransform ρ) (𝓝[≥] 0) (𝓝 1) := by
      let : IsProbabilityMeasure ρ := hρ_prob
      have hc := (TauCeti.continuousOn_Ici_laplaceTransform ρ).continuousWithinAt
        (mem_Ici.mpr le_rfl)
      simpa [TauCeti.laplaceTransform_zero] using hc.tendsto
    obtain ⟨s₀, hs₀_pos, hs₀_gap⟩ :
        ∃ s₀ : ℝ, 0 < s₀ ∧ 1 - TauCeti.laplaceTransform ρ s₀ < δ * (1 - Real.exp (-1)) / 2 := by
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hcont0 (Ioi_mem_nhds
        (show 1 - δ * (1 - Real.exp (-1)) / 2 < 1 by linarith [mul_pos hδ_pos hc_pos])))
      have hgt : 1 - δ * (1 - Real.exp (-1)) / 2 < TauCeti.laplaceTransform ρ (r / 2) :=
        hr_sub ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]
                   exact half_lt_self hr_pos, (half_pos hr_pos).le⟩
      exact ⟨r / 2, half_pos hr_pos, by linarith⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (show ∀ᶠ n in atTop,
        1 - TauCeti.laplaceTransform (σ n) s₀ < δ * (1 - Real.exp (-1)) by
      filter_upwards [(hlap_nn s₀ hs₀_pos.le).eventually (Ioi_mem_nhds
        (show 1 - δ * (1 - Real.exp (-1)) < TauCeti.laplaceTransform ρ s₀ by
          linarith [mul_pos hδ_pos hc_pos]))] with n hn using by linarith)
    obtain ⟨K, hK_comp, hK_tail⟩ :=
      let _ : ∀ n : {n : ℕ // n < N}, IsProbabilityMeasure (σ n) := fun n ↦ hσ_prob n
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (TauCeti.isTightMeasureSet_range_of_finite fun n : {n : ℕ // n < N} ↦ σ n) ε hε
    have hR_pos : 0 < s₀⁻¹ := inv_pos.mpr hs₀_pos
    refine ⟨K ∪ Metric.closedBall (0 : ℝ≥0) s₀⁻¹,
      hK_comp.union (isCompact_closedBall 0 s₀⁻¹), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n < N
    · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans
        (hK_tail (σ n) ⟨⟨n, hn⟩, rfl⟩)
    · let : IsProbabilityMeasure (σ n) := hσ_prob n
      have hmarkov :=
        TauCeti.measure_compl_closedBall_le_sub_laplaceTransform_div (σ n) hs₀_pos hR_pos
      rw [show (σ n).real univ = 1 by simp [probReal_univ], mul_inv_cancel₀ hs₀_pos.ne'] at hmarkov
      exact (measure_mono (compl_subset_compl.mpr subset_union_right)).trans
        (hmarkov.trans ((ENNReal.ofReal_le_ofReal
          ((div_le_iff₀ hc_pos).mpr (hN n (not_lt.mp hn)).le)).trans hδ_le))
  let σp : ℕ → ProbabilityMeasure ℝ≥0 := fun n ↦ ⟨σ n, hσ_prob n⟩
  let ρp : ProbabilityMeasure ℝ≥0 := ⟨ρ, hρ_prob⟩
  have hcompact : IsCompact (closure (Set.range σp)) :=
    isCompact_closure_of_isTightMeasureSet
      (htight.subset (by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩))
  have htend_nn : Tendsto σp atTop (𝓝 ρp) := by
    refine hcompact.le_nhds_of_unique_clusterPt
      (Filter.mem_map.mpr (Eventually.of_forall fun n ↦ subset_closure (mem_range_self n))) ?_
    intro q _ hcluster
    obtain ⟨U, hUle, hUtend⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
    have hlap_q : ∀ s : ℝ, 0 ≤ s →
        TauCeti.laplaceTransform (q : Measure ℝ≥0) s = TauCeti.laplaceTransform ρ s := by
      intro s hs
      let g : ℝ≥0 →ᵇ ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨fun x : ℝ≥0 ↦ Real.exp (-(s * (x : ℝ))), by fun_prop⟩ 1 fun x y ↦ by
            have hb : ∀ z : ℝ≥0, Real.exp (-(s * (z : ℝ))) ∈ Icc (0 : ℝ) 1 := fun z ↦
              ⟨(Real.exp_pos _).le,
                Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs z.coe_nonneg))⟩
            simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
            exact ⟨by linarith [(hb x).1, (hb y).2], by linarith [(hb x).2, (hb y).1]⟩
      have h1 : Tendsto (fun n ↦ TauCeti.laplaceTransform (σ n) s) (U : Filter ℕ)
          (𝓝 (TauCeti.laplaceTransform (q : Measure ℝ≥0) s)) := by
        simpa [σp, g, TauCeti.laplaceTransform_apply] using
          (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hUtend) g
      exact tendsto_nhds_unique h1 ((hlap_nn s hs).mono_left hUle)
    let : IsProbabilityMeasure ρ := hρ_prob
    exact ProbabilityMeasure.toMeasure_injective
      ((TauCeti.representsLaplace_iff.mpr ⟨inferInstance, fun s hs ↦ (hlap_q s hs).symm⟩).unique
        (TauCeti.representsLaplace_iff.mpr ⟨inferInstance, fun _ _ ↦ rfl⟩))
  have hpush := ((ProbabilityMeasure.continuous_map NNReal.continuous_coe).tendsto ρp).comp htend_nn
  rw [(ProbabilityMeasure.toMeasure_injective (map_toNNReal_toReal_eq_self_of_Iio_zero hsupp) :
      ρp.map ((↑) : ℝ≥0 → ℝ) = νp)] at hpush
  refine hpush.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  exact map_toNNReal_toReal_eq_self_of_Iio_zero (hsupp_t (ts n))

/-- Bounded continuous clamped exponential test function $y \mapsto \exp(-u \max(y, 0))$ on
$\mathbb{R}$ for $u \ge 0$. -/
private def bcfExpNegMax {u : ℝ} (hu : 0 ≤ u) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y : ℝ ↦ Real.exp (-u * max y 0), by fun_prop⟩ 1 fun x y ↦ by
      have hb : ∀ z : ℝ, Real.exp (-u * max z 0) ∈ Icc (0 : ℝ) 1 := fun z ↦
        ⟨(Real.exp_pos _).le,
          Real.exp_le_one_iff.mpr (by nlinarith [le_max_right z 0])⟩
      simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
      exact ⟨by linarith [(hb x).1, (hb y).2], by linarith [(hb x).2, (hb y).1]⟩

private lemma integral_bcfExpNegMax_eq_of_Iio_zero {μ : Measure ℝ} (h0 : μ (Iio 0) = 0)
    {u : ℝ} (hu : 0 ≤ u) :
    ∫ y, bcfExpNegMax hu y ∂μ = ∫ y, Real.exp (-u * y) ∂μ := by
  refine integral_congr_ae ?_
  have hnn : ∀ᵐ y ∂μ, 0 ≤ y := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) h0
    exact lt_of_not_ge hy
  filter_upwards [hnn] with y hy
  simp [bcfExpNegMax, max_eq_left hy]

/-- **Keller-Ressel & Mijatović Stationary Limit Theorem (Equivalence)**:
for a conservative CBI family $((\mathcal{F}_t), P, R)$ with parameters `params` (which
unconditionally admits unique nonnegative global forward Riccati solutions $\psi(\cdot, u)$ for all
$u \ge 0$ under standard Lean axioms) and satisfying $\mathcal{F}_P(\lambda_0) > 0$ for some
$\lambda_0 > 0$, existence of a stationary weak limit law $\nu_\infty$ on $[0, \infty)$ for all
initial states $x \ge 0$ is equivalent to $\mathcal{R}_P(\lambda) < 0$ for all $\lambda > 0$ and
$\int_{(0, 1]} \frac{\mathcal{F}_P(\lambda)}{|\mathcal{R}_P(\lambda)|}\,\mathrm{d}\lambda < \infty$.
-/
theorem keller_ressel_mijatovic_stationary_iff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {params : CBIParams}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hCBI : IsConservativeCBIFamily params ℱ P R)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hF_pos₀ : 0 < params.immigrationMechanism lam₀) :
    (∃ ν_inf : ProbabilityMeasure ℝ, (ν_inf : Measure ℝ) (Iio 0) = 0 ∧
      ∀ (x : ℝ) (hx : 0 ≤ x),
        Tendsto (marginalProbMeasure hCBI.markov hx) atTop (𝓝 ν_inf)) ↔
    ((∀ ⦃lam : ℝ⦄, 0 < lam → params.branchingMechanism lam < 0) ∧
      IntegrableOn
        (fun lam : ℝ ↦ params.immigrationMechanism lam / |params.branchingMechanism lam|)
        (Ioc 0 1) volume) := by
  have _ : ∀ ⦃lam : ℝ⦄, 0 < lam → 0 < params.immigrationMechanism lam :=
    fun lam hl ↦ params.immigrationMechanism_pos_of_exists_pos hlam₀ hF_pos₀ hl
  have hricc : ∀ ⦃u : ℝ⦄, 0 ≤ u → ∃ ψ : ℝ → ℝ,
      ODE.IsGlobalODESolutionIci (fun _ y ↦ params.branchingMechanism y) u ψ ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ ψ t := fun u hu ↦ by
    obtain ⟨ψ, _, hψ_ode, hψ_nn, _⟩ :=
      exists_unique_riccati_psi params hCBI.isConservative hu
    exact ⟨ψ, hψ_ode, hψ_nn⟩
  have hlap_id : ∀ {u : ℝ} (hu : 0 ≤ u) {ψ : ℝ → ℝ}
      (hψ : ODE.IsGlobalODESolutionIci (fun _ y ↦ params.branchingMechanism y) u ψ)
      (hψ_nn : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ ψ t) {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0),
      ∫ y, Real.exp (-u * y) ∂((P x).map (R t)) =
        Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (ψ s)) -
          ψ (t : ℝ) * x) := by
    intro u hu ψ hψ hψ_nn x hx t
    rw [integral_map (((hCBI.markov.stronglyAdapted t).mono (ℱ.le t)).measurable.aemeasurable)]
    · have hl := hCBI.laplacePricing le_rfl hu (fun s ↦ ψ s)
        (by simpa only [zero_add] using hψ) hψ_nn hx t
      simpa only [zero_mul, neg_zero, zero_sub, neg_mul] using hl
    · have hsm : StronglyMeasurable (fun y : ℝ ↦ bcfExpNegMax hu y) :=
        (bcfExpNegMax hu).continuous.stronglyMeasurable
      refine hsm.aestronglyMeasurable.congr ?_
      have hnn : ∀ᵐ y ∂((P x).map (R t)), 0 ≤ y := by
        rw [ae_iff]
        refine measure_mono_null (fun y hy ↦ ?_)
          (marginalProbMeasure_Iio_zero hCBI.markov hx t)
        exact lt_of_not_ge hy
      filter_upwards [hnn] with y hy
      simp [bcfExpNegMax, max_eq_left hy, neg_mul]
  constructor
  · -- Direction (i) ⇒ (ii)
    rintro ⟨ν_inf, hν_supp, hν_tend⟩
    let : IsProbabilityMeasure (ν_inf : Measure ℝ) := ν_inf.2
    let L : ℝ → ℝ := fun u ↦ ∫ y, Real.exp (-u * y) ∂(ν_inf : Measure ℝ)
    have hL_pos : ∀ {u : ℝ}, 0 ≤ u → 0 < L u := fun {u} hu ↦ by
      have heq : L u = ∫ y, bcfExpNegMax hu y ∂(ν_inf : Measure ℝ) :=
        (integral_bcfExpNegMax_eq_of_Iio_zero hν_supp hu).symm
      rw [heq]
      by_contra hle
      have hnn : 0 ≤ ∫ y, bcfExpNegMax hu y ∂(ν_inf : Measure ℝ) :=
        integral_nonneg fun y ↦ (Real.exp_pos _).le
      have hzero : ∫ y, bcfExpNegMax hu y ∂(ν_inf : Measure ℝ) = 0 :=
        le_antisymm (not_lt.mp hle) hnn
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun y ↦ (Real.exp_pos _).le)
        ((bcfExpNegMax hu).integrable (μ := (ν_inf : Measure ℝ)))).mp hzero
      obtain ⟨y, hy⟩ := hae0.exists
      exact (Real.exp_pos _).ne' hy
    have hψ_to_zero : ∀ {u : ℝ} (hu : 0 ≤ u) {ψ : ℝ → ℝ}
        (hψ : ODE.IsGlobalODESolutionIci (fun _ y ↦ params.branchingMechanism y) u ψ)
        (hψ_nn : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ ψ t),
        Tendsto (fun t : ℝ≥0 ↦ ψ (t : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (ψ s))
          atTop (𝓝 (-Real.log (L u))) := by
      intro u hu ψ hψ hψ_nn
      have hconv_x : ∀ (x : ℝ) (hx : 0 ≤ x),
          Tendsto (fun t : ℝ≥0 ↦
            Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (ψ s)) -
              ψ (t : ℝ) * x)) atTop (𝓝 (L u)) := fun x hx ↦ by
        have hw := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
          (hν_tend x hx)) (bcfExpNegMax hu)
        have hl : L u = ∫ y, bcfExpNegMax hu y ∂(ν_inf : Measure ℝ) :=
          (integral_bcfExpNegMax_eq_of_Iio_zero hν_supp hu).symm
        rw [hl]
        refine hw.congr' (Eventually.of_forall fun t ↦ ?_)
        change ∫ y, bcfExpNegMax hu y ∂((P x).map (R t)) = _
        rw [integral_bcfExpNegMax_eq_of_Iio_zero (marginalProbMeasure_Iio_zero hCBI.markov hx t) hu,
          hlap_id hu hψ hψ_nn hx t]
      have h0 := hconv_x 0 le_rfl
      have h1 := hconv_x 1 zero_le_one
      simp only [mul_zero, sub_zero, mul_one] at h0 h1
      have hquot : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-ψ (t : ℝ))) atTop (𝓝 1) := by
        have hdiv := h1.div h0 (hL_pos hu).ne'
        rw [div_self (hL_pos hu).ne'] at hdiv
        refine hdiv.congr fun t ↦ ?_
        dsimp only [Pi.div_apply]
        rw [sub_eq_add_neg, Real.exp_add, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
      have hψ0 : Tendsto (fun t : ℝ≥0 ↦ ψ (t : ℝ)) atTop (𝓝 0) := by
        have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
        rw [Real.log_one] at hlog
        simpa [Function.comp_def] using hlog.neg
      have hint_lim : Tendsto (fun t : ℝ≥0 ↦
          ∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (ψ s))
          atTop (𝓝 (-Real.log (L u))) := by
        have hlog := (Real.continuousAt_log (hL_pos hu).ne').tendsto.comp h0
        simpa [Function.comp_def] using hlog.neg
      exact ⟨hψ0, hint_lim⟩
    have hsub : ∀ ⦃lam : ℝ⦄, 0 < lam → params.branchingMechanism lam < 0 := by
      intro u₀ hu₀
      by_contra hge
      have hRu₀ : 0 ≤ params.branchingMechanism u₀ := not_lt.mp hge
      have hR_nn_Icc : ∀ lam ∈ Icc 0 u₀, 0 ≤ params.branchingMechanism lam :=
        fun lam ⟨hl0, hlu₀⟩ ↦ by
          rcases eq_or_lt_of_le hl0 with rfl | hlp
          · simp
          · let θ : ℝ := lam / u₀
            have hθ0 : 0 ≤ θ := div_nonneg hl0 hu₀.le
            have hθ1 : θ ≤ 1 := (div_le_one hu₀).mpr hlu₀
            have hc := params.concaveOn_branchingMechanism.2 (mem_Ici.mpr le_rfl)
              (mem_Ici.mpr hu₀.le) (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
            simp only [smul_eq_mul, mul_zero, zero_add, params.branchingMechanism_zero] at hc
            rw [div_mul_cancel₀ lam hu₀.ne'] at hc
            exact (mul_nonneg hθ0 hRu₀).trans hc
      by_cases hex_zero : ∃ u₁ ∈ Ioc 0 u₀, params.branchingMechanism u₁ = 0
      · obtain ⟨u₁, ⟨hu₁_pos, _⟩, hRu₁⟩ := hex_zero
        obtain ⟨ψ₁, hψ₁_ode, hψ₁_nn⟩ := hricc hu₁_pos.le
        have hψ₁_lim := (hψ_to_zero hu₁_pos.le hψ₁_ode hψ₁_nn).1
        let a : ℝ := u₁ / 2
        let b : ℝ := 2 * u₁
        have ha_pos : 0 < a := half_pos hu₁_pos
        have hab : a ≤ b := by dsimp [a, b]; linarith
        obtain ⟨L_lip, hL_nn, hlip⟩ := params.lipschitzOn_branchingMechanism_Icc ha_pos hab
        let f_clamp : ℝ → ℝ := fun y ↦ params.branchingMechanism (max a (min b y))
        have hf_lip : ∀ t ∈ Ici (0 : ℝ), ∀ y₁ y₂ : ℝ, |f_clamp y₁ - f_clamp y₂| ≤
            L_lip * |y₁ - y₂| := fun _ _ y₁ y₂ ↦ by
          have hm1 : max a (min b y₁) ∈ Icc a b :=
            ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
          have hm2 : max a (min b y₂) ∈ Icc a b :=
            ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
          refine (hlip _ hm1 _ hm2).trans (mul_le_mul_of_nonneg_left ?_ hL_nn)
          have hclamp_lip : ∀ c z₁ z₂ : ℝ, |min c z₁ - min c z₂| ≤ |z₁ - z₂| ∧
              |max c z₁ - max c z₂| ≤ |z₁ - z₂| := fun c z₁ z₂ ↦ by
            constructor <;> (
              rcases le_total c z₁ with h1 | h1 <;> rcases le_total c z₂ with h2 | h2 <;>
                simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2,
                  sub_self, abs_zero, abs_nonneg] <;>
                rw [abs_le] <;>
                exact ⟨by linarith [le_abs_self (z₁ - z₂), neg_le_abs (z₁ - z₂)],
                  by linarith [le_abs_self (z₁ - z₂), neg_le_abs (z₁ - z₂)]⟩)
          exact (hclamp_lip a (min b y₁) (min b y₂)).2.trans (hclamp_lip b y₁ y₂).1
        have h_all : ∀ t ≥ (0 : ℝ), ψ₁ t = u₁ := by
          by_contra hnot
          push Not at hnot
          obtain ⟨t_bad, ht_bad_nn, ht_bad_ne⟩ := hnot
          let B_bad : Set ℝ := {t : ℝ | 0 ≤ t ∧ ψ₁ t ≠ u₁}
          let t₀ : ℝ := sInf B_bad
          have hB_bdd : BddBelow B_bad := ⟨0, fun t ht ↦ ht.1⟩
          have hB_ne : B_bad.Nonempty := ⟨t_bad, ht_bad_nn, ht_bad_ne⟩
          have ht₀_nn : 0 ≤ t₀ := le_csInf hB_ne fun t ht ↦ ht.1
          have ht₀_val : ψ₁ t₀ = u₁ := by
            by_contra hne₀
            have ht₀_pos : 0 < t₀ :=
              lt_of_le_of_ne ht₀_nn (fun h0 ↦ hne₀ (h0 ▸ hψ₁_ode.apply_zero))
            have hcont_t₀ : ContinuousAt ψ₁ t₀ :=
              hψ₁_ode.continuousOn.continuousAt (Ici_mem_nhds ht₀_pos)
            have hev_ne := hcont_t₀.eventually_ne hne₀
            obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hev_ne
            let s_prev : ℝ := max (t₀ - r / 2) 0
            have hs_lt : s_prev < t₀ := max_lt (by linarith) ht₀_pos
            have hs_mem : s_prev ∈ B_bad := ⟨le_max_right _ _, hr_sub (by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
              dsimp [s_prev]; linarith [le_max_left (t₀ - r / 2) 0])⟩
            exact not_lt_of_ge (csInf_le hB_bdd hs_mem) hs_lt
          have hcont_w : ContinuousWithinAt ψ₁ (Ici 0) t₀ := hψ₁_ode.continuousOn t₀ ht₀_nn
          have hIoo : Ioo a b ∈ 𝓝 u₁ :=
            Ioo_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
          rw [← ht₀_val] at hIoo
          obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hcont_w hIoo)
          let K_nn : ℝ≥0 := ⟨L_lip, hL_nn⟩
          have hK_lip : ∀ s ∈ Ico t₀ (t₀ + δ / 2), LipschitzOnWith K_nn (fun y ↦ f_clamp y) univ :=
            fun _ _ ↦ LipschitzOnWith.of_dist_le_mul fun y₁ _ y₂ _ ↦ by
              rw [Real.dist_eq, Real.dist_eq]
              change |f_clamp y₁ - f_clamp y₂| ≤ L_lip * |y₁ - y₂|
              exact hf_lip 0 le_rfl y₁ y₂
          have hψ_in_ab : ∀ s ∈ Icc t₀ (t₀ + δ / 2), ψ₁ s ∈ Icc a b := fun s hs ↦ by
            have hmem : s ∈ Metric.ball t₀ δ ∩ Ici 0 :=
              ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
                  linarith [hs.2], ht₀_nn.trans hs.1⟩
            exact Ioo_subset_Icc_self (hδ_sub hmem)
          have hdist := _root_.dist_le_of_trajectories_ODE_of_mem
            (v := fun _ y ↦ f_clamp y) (δ := 0) hK_lip
            (hψ₁_ode.continuousOn.mono fun s (hs : s ∈ Icc t₀ (t₀ + δ / 2)) ↦ ht₀_nn.trans hs.1)
            (fun s hs ↦ by
              have hclamp_eq : f_clamp (ψ₁ s) = params.branchingMechanism (ψ₁ s) := by
                have hab_s := hψ_in_ab s (Ico_subset_Icc_self hs)
                simp [f_clamp, min_eq_right hab_s.2, max_eq_right hab_s.1]
              rw [hclamp_eq]
              exact hψ₁_ode.hasDerivWithinAt_Ici (ht₀_nn.trans hs.1))
            (fun _ _ ↦ trivial)
            continuousOn_const
            (fun s _ ↦ by
              have hclamp_u₁ : f_clamp u₁ = 0 := by
                have hu₁_ab : u₁ ∈ Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
                simp [f_clamp, min_eq_right hu₁_ab.2, max_eq_right hu₁_ab.1, hRu₁]
              rw [hclamp_u₁]; exact hasDerivWithinAt_const s (Ici s) u₁)
            (fun _ _ ↦ trivial)
            (by simp [ht₀_val])
          have hlb_new : ∀ t ∈ B_bad, t₀ + δ / 2 ≤ t := by
            intro t ⟨ht_nn, ht_ne⟩
            by_contra hlt
            push Not at hlt
            rcases lt_or_ge t t₀ with htt₀ | htt₀
            · exact not_lt_of_ge (csInf_le hB_bdd ⟨ht_nn, ht_ne⟩) htt₀
            · have hd0 := hdist t ⟨htt₀, hlt.le⟩
              simp only [zero_mul, dist_le_zero] at hd0
              exact ht_ne hd0
          have hle_csInf := le_csInf hB_ne hlb_new
          linarith
        have hconst_lim : Tendsto (fun t : ℝ≥0 ↦ ψ₁ (t : ℝ)) atTop (𝓝 u₁) :=
          tendsto_const_nhds.congr fun t ↦ (h_all (t : ℝ) t.coe_nonneg).symm
        exact hu₁_pos.ne' (tendsto_nhds_unique hconst_lim hψ₁_lim)
      · push Not at hex_zero
        have hR_pos_Ioc : ∀ lam ∈ Ioc 0 u₀, 0 < params.branchingMechanism lam := fun lam hl ↦
          lt_of_le_of_ne (hR_nn_Icc lam (Ioc_subset_Icc_self hl)) (Ne.symm (hex_zero lam hl))
        obtain ⟨ψ₀, hψ₀_ode, hψ₀_nn⟩ := hricc hu₀.le
        have hψ₀_lim := (hψ_to_zero hu₀.le hψ₀_ode hψ₀_nn).1
        have h_ge_u₀ : ∀ t ≥ (0 : ℝ), u₀ ≤ ψ₀ t := by
          intro t ht
          by_contra hlt
          push Not at hlt
          let A_ge : Set ℝ := {s : ℝ | s ∈ Icc 0 t ∧ u₀ ≤ ψ₀ s}
          have hA_ne : A_ge.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hψ₀_ode.apply_zero.ge⟩
          have hA_bdd : BddAbove A_ge := ⟨t, fun s hs ↦ hs.1.2⟩
          let s₀ : ℝ := sSup A_ge
          have hs₀_mem : s₀ ∈ Icc 0 t :=
            ⟨le_csSup hA_bdd ⟨⟨le_rfl, ht⟩, hψ₀_ode.apply_zero.ge⟩,
              csSup_le hA_ne fun s hs ↦ hs.1.2⟩
          have hψ_s₀ : ψ₀ s₀ ≥ u₀ := by
            let ψ_ext : ℝ → ℝ := fun r ↦ ψ₀ (max r 0)
            have hψ_ext_cont : Continuous ψ_ext :=
              hψ₀_ode.continuousOn.comp_continuous (continuous_id.max continuous_const)
                fun r ↦ le_max_right r 0
            have hA_eq : A_ge = Icc 0 t ∩ ψ_ext ⁻¹' Ici u₀ := by
              ext r; simp only [A_ge, mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage,
                mem_Ici, ψ_ext]
              exact ⟨fun ⟨hr, hge_r⟩ ↦ ⟨hr, by rwa [max_eq_left hr.1]⟩,
                fun ⟨hr, hge_r⟩ ↦ ⟨hr, by rwa [max_eq_left hr.1] at hge_r⟩⟩
            have hclosed : IsClosed A_ge := by
              rw [hA_eq]
              exact isClosed_Icc.inter (isClosed_Ici.preimage hψ_ext_cont)
            exact (hclosed.csSup_mem hA_ne hA_bdd).2
          have hs₀_lt_t : s₀ < t := lt_of_le_of_ne hs₀_mem.2 (fun heq ↦ by linarith [heq ▸ hψ_s₀])
          have hψ_s₀_eq : ψ₀ s₀ = u₀ := by
            refine le_antisymm ?_ hψ_s₀
            by_contra hgt
            push Not at hgt
            have hcont_s₀ : ContinuousWithinAt ψ₀ (Icc 0 t) s₀ :=
              (hψ₀_ode.continuousOn_Icc t) s₀ hs₀_mem
            obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
              (hcont_s₀ (Ioi_mem_nhds hgt))
            let s₁ : ℝ := min t (s₀ + δ / 2)
            have hs₀_lt_s₁ : s₀ < s₁ := lt_min hs₀_lt_t (by linarith)
            have hs₁_A : s₁ ∈ A_ge := ⟨⟨hs₀_mem.1.trans hs₀_lt_s₁.le, min_le_left _ _⟩,
              (hδ_sub ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs₀_lt_s₁)]
                          linarith [min_le_right t (s₀ + δ / 2)],
                ⟨hs₀_mem.1.trans hs₀_lt_s₁.le, min_le_left _ _⟩⟩).le⟩
            exact not_lt_of_ge (le_csSup hA_bdd hs₁_A) hs₀_lt_s₁
          have hRu₀_pos : 0 < params.branchingMechanism u₀ :=
            hR_pos_Ioc u₀ ⟨hu₀, le_rfl⟩
          have hd_right : HasDerivWithinAt ψ₀ (params.branchingMechanism u₀) (Ioi s₀) s₀ := by
            rw [← hψ_s₀_eq]
            exact (hψ₀_ode.hasDerivWithinAt_Ici hs₀_mem.1).mono Ioi_subset_Ici_self
          have hslope : Tendsto (slope ψ₀ s₀) (𝓝[>] s₀) (𝓝 (params.branchingMechanism u₀)) :=
            (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s₀)).mp hd_right
          have hev_pos := hslope.eventually (Ioi_mem_nhds hRu₀_pos)
          obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev_pos
          let s₂ : ℝ := min t (s₀ + η / 2)
          have hs₀_lt_s₂ : s₀ < s₂ := lt_min hs₀_lt_t (by linarith)
          have hsl_pos : 0 < slope ψ₀ s₀ s₂ := hη_sub
            ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs₀_lt_s₂)]
                linarith [min_le_right t (s₀ + η / 2)], hs₀_lt_s₂⟩
          rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hs₀_lt_s₂), hψ_s₀_eq,
            sub_pos] at hsl_pos
          have hs₂_A : s₂ ∈ A_ge :=
            ⟨⟨hs₀_mem.1.trans hs₀_lt_s₂.le, min_le_left _ _⟩, hsl_pos.le⟩
          exact not_lt_of_ge (le_csSup hA_bdd hs₂_A) hs₀_lt_s₂
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hψ₀_lim.eventually (Iio_mem_nhds hu₀))
        exact not_lt_of_ge (h_ge_u₀ (N : ℝ) N.coe_nonneg) (hN N le_rfl)
    refine ⟨hsub, ?_⟩
    obtain ⟨ψ₁, hψ₁_ode, hψ₁_nn⟩ := hricc zero_le_one
    obtain ⟨_, hint₁_lim⟩ := hψ_to_zero zero_le_one hψ₁_ode hψ₁_nn
    have hl_eq := riccati_lintegral_immigration_eq params hsub zero_lt_one hψ₁_ode hψ₁_nn
    have hl_fin : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (params.immigrationMechanism (ψ₁ s)) < ∞ := by
      have hunion : (⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ)) = Ioi 0 := by
        ext s; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
        exact ⟨fun ⟨n, hs0, _⟩ ↦ hs0, fun hs0 ↦
          let ⟨n, hn⟩ := exists_nat_ge s
          ⟨n, hs0, hn⟩⟩
      have hmono_s : Monotone (fun n : ℕ ↦ Ioc (0 : ℝ) (n : ℝ)) :=
        fun _ _ hij ↦ Ioc_subset_Ioc_right (Nat.cast_le.mpr hij)
      have hmct : Tendsto (fun n : ℕ ↦
          ∫⁻ s in Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (params.immigrationMechanism (ψ₁ s)))
          atTop (𝓝 (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (params.immigrationMechanism (ψ₁ s)))) := by
        rw [← hunion, setLIntegral_iUnion_of_directed _ hmono_s.directed_le]
        exact tendsto_atTop_iSup fun i j hij ↦ lintegral_mono_set (hmono_s hij)
      have hconv_n : Tendsto (fun n : ℕ ↦
          ENNReal.ofReal (∫ s in (0 : ℝ)..(n : ℝ), params.immigrationMechanism (ψ₁ s)))
          atTop (𝓝 (ENNReal.ofReal (-Real.log (L 1)))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (hint₁_lim.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0)))
      have heq_n : (fun n : ℕ ↦
          ∫⁻ s in Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (params.immigrationMechanism (ψ₁ s))) =
          fun n : ℕ ↦ ENNReal.ofReal (∫ s in (0 : ℝ)..(n : ℝ),
            params.immigrationMechanism (ψ₁ s)) := funext fun n ↦ by
        rw [intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
        have hcont_on : ContinuousOn (fun s ↦ params.immigrationMechanism (ψ₁ s))
            (Icc 0 (n : ℝ)) :=
          (params.continuousOn_immigrationMechanism.comp hψ₁_ode.continuousOn
            fun r hr ↦ hψ₁_nn hr).mono Icc_subset_Ici_self
        exact (ofReal_integral_eq_lintegral_ofReal
          (hcont_on.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
            params.immigrationMechanism_nonneg (hψ₁_nn hs.1.le))).symm
      rw [heq_n] at hmct
      rw [tendsto_nhds_unique hmct hconv_n]
      exact ENNReal.ofReal_lt_top
    rw [hl_eq] at hl_fin
    have hcont_q : ContinuousOn
        (fun lam : ℝ ↦ params.immigrationMechanism lam / |params.branchingMechanism lam|)
        (Ioc 0 1) :=
      (params.continuousOn_immigrationMechanism.mono
          fun z (hz : z ∈ Ioc 0 1) ↦ hz.1.le).div
        (params.continuousOn_branchingMechanism.abs.mono
          fun z (hz : z ∈ Ioc 0 1) ↦ hz.1.le)
        fun z hz ↦ abs_ne_zero.mpr (hsub hz.1).ne
    refine ⟨hcont_q.aestronglyMeasurable measurableSet_Ioc, ?_⟩
    rw [HasFiniteIntegral]
    refine (setLIntegral_congr_fun measurableSet_Ioc fun lam hl ↦ ?_).trans_lt hl_fin
    have hneg : params.branchingMechanism lam < 0 := hsub hl.1
    rw [abs_of_neg hneg,
      Real.eNorm_eq_ofReal (div_nonneg (params.immigrationMechanism_nonneg hl.1.le)
        (neg_pos.mpr hneg).le)]
  · -- Direction (ii) ⇒ (i)
    rintro ⟨hsub, hint_01⟩
    let q : ℝ → ℝ := fun lam ↦ params.immigrationMechanism lam / (-params.branchingMechanism lam)
    have hq_int : ∀ u ≥ (0 : ℝ), IntegrableOn q (Ioc 0 u) volume := by
      intro u hu
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · simp
      · have hint_neg : IntegrableOn q (Ioc 0 1) volume := by
          refine hint_01.congr_fun (fun lam hl ↦ ?_) measurableSet_Ioc
          dsimp only [q]; rw [abs_of_neg (hsub hl.1)]
        rcases le_or_gt u 1 with hu1 | hu1
        · exact hint_neg.mono_set (Ioc_subset_Ioc_right hu1)
        · have hcont_1u : ContinuousOn q (Icc 1 u) :=
            (params.continuousOn_immigrationMechanism.mono
                fun z (hz : z ∈ Icc 1 u) ↦ zero_le_one.trans hz.1).div
              (params.continuousOn_branchingMechanism.neg.mono
                fun z (hz : z ∈ Icc 1 u) ↦ zero_le_one.trans hz.1)
              fun z hz ↦ neg_ne_zero.mpr (hsub (zero_lt_one.trans_le hz.1)).ne
          have hunion : Ioc 0 u = Ioc 0 1 ∪ Ioc 1 u :=
            (Ioc_union_Ioc_eq_Ioc zero_le_one hu1.le).symm
          rw [hunion]
          exact hint_neg.union (hcont_1u.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    let L_lim : ℝ → ℝ := fun u ↦ if 0 ≤ u then Real.exp (-(∫ lam in Ioc 0 u, q lam)) else 1
    have hL0 : L_lim 0 = 1 := by simp [L_lim]
    have hlap_conv : ∀ {x : ℝ} (hx : 0 ≤ x) {u : ℝ} (hu : 0 ≤ u),
        Tendsto (fun t : ℝ≥0 ↦ ∫ y, Real.exp (-u * y) ∂((P x).map (R t))) atTop (𝓝 (L_lim u)) := by
      intro x hx u hu
      obtain ⟨ψ, hψ_ode, hψ_nn⟩ := hricc hu
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · have hzero := riccati_eq_zero_of_init_zero params hsub hψ_ode hψ_nn
        rw [hL0]
        refine tendsto_const_nhds.congr fun t ↦ ?_
        have hzero_t : ψ (t : ℝ) = 0 := hzero t.coe_nonneg
        rw [hlap_id le_rfl hψ_ode hψ_nn hx t, hzero_t]
        have hint0 : ∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (ψ s) = 0 := by
          refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans
            intervalIntegral.integral_zero
          rw [uIcc_of_le t.coe_nonneg] at hs
          have hzs : ψ s = 0 := hzero hs.1
          rw [hzs, params.immigrationMechanism_zero]
        simp [hint0]
      · obtain ⟨hpos, _, htend0⟩ := riccati_pos_strictAnti_tendsto_zero params hsub hu_pos
          hψ_ode hψ_nn
        have hψ_nn_lim : Tendsto (fun t : ℝ≥0 ↦ ψ (t : ℝ)) atTop (𝓝 0) :=
          htend0.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
        have hint_lim : Tendsto (fun t : ℝ≥0 ↦
            ∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (ψ s))
            atTop (𝓝 (∫ lam in Ioc 0 u, q lam)) := by
          have hrew : ∀ t : ℝ≥0,
              ∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (ψ s) =
                ∫ lam in Ioc 0 u, (Ioc (ψ (t : ℝ)) u).indicator q lam := fun t ↦ by
            have hψt_le : ψ (t : ℝ) ≤ u := by
              have h := riccati_pos_strictAnti_tendsto_zero params hsub hu_pos hψ_ode hψ_nn
              exact (h.2.1.antitoneOn le_rfl t.coe_nonneg t.coe_nonneg).trans_eq hψ_ode.apply_zero
            rw [riccati_integral_immigration_eq_sub params hsub hu_pos hψ_ode hψ_nn t.coe_nonneg,
              intervalIntegral.integral_of_le hψt_le]
            symm
            rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
              inter_eq_self_of_subset_left (Ioc_subset_Ioc_left (hpos t.coe_nonneg).le)]
          simp_rw [hrew]
          rw [tendsto_iff_seq_tendsto]
          intro ts hts
          refine tendsto_integral_of_dominated_convergence (bound := q)
            (fun n ↦ (hq_int u hu_pos.le).aestronglyMeasurable.indicator measurableSet_Ioc)
            (hq_int u hu_pos.le)
            (fun n ↦ by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hl
              have hq_nn : 0 ≤ q lam := div_nonneg (params.immigrationMechanism_nonneg hl.1.le)
                (neg_pos.mpr (hsub hl.1)).le
              by_cases hm : lam ∈ Ioc (ψ (ts n : ℝ)) u
              · simp [hm, Real.norm_of_nonneg hq_nn]
              · simp [hm, hq_nn])
            (by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hl
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [(hψ_nn_lim.comp hts).eventually (Iio_mem_nhds hl.1)] with n hn
              have hm : lam ∈ Ioc (ψ (ts n : ℝ)) u := ⟨hn, hl.2⟩
              simp [hm])
        simp only [L_lim, hu, ↓reduceIte]
        have hexp_lim : Tendsto (fun t : ℝ≥0 ↦
            Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (ψ s)) -
              ψ (t : ℝ) * x))
            atTop (𝓝 (Real.exp (-(∫ lam in Ioc 0 u, q lam)))) := by
          have hlin : Tendsto (fun t : ℝ≥0 ↦
              -(∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (ψ s)) - ψ (t : ℝ) * x)
              atTop (𝓝 (-(∫ lam in Ioc 0 u, q lam) - 0 * x)) :=
            hint_lim.neg.sub (hψ_nn_lim.mul_const x)
          rw [zero_mul, sub_zero] at hlin
          exact Real.continuous_exp.continuousAt.tendsto.comp hlin
        exact hexp_lim.congr fun t ↦ (hlap_id hu hψ_ode hψ_nn hx t).symm
    have hL_dcm : TauCeti.IsDifferenceCompletelyMonotone L_lim := by
      let F_n : ℕ → ℝ → ℝ := fun n u ↦
        TauCeti.laplaceTransform (((P 0).map (R (n : ℝ≥0))).map Real.toNNReal) u
      have hFn_dcm : ∀ n : ℕ, TauCeti.IsDifferenceCompletelyMonotone (F_n n) := fun n ↦ by
        let : IsProbabilityMeasure (P 0) := hCBI.markov.isProbabilityMeasure le_rfl
        let : IsProbabilityMeasure ((P 0).map (R (n : ℝ≥0))) :=
          (Measure.isProbabilityMeasure_map_iff
            (((hCBI.markov.stronglyAdapted _).mono (ℱ.le _)).measurable.aemeasurable)).mpr
            inferInstance
        let : IsProbabilityMeasure (((P 0).map (R (n : ℝ≥0))).map Real.toNNReal) :=
          (Measure.isProbabilityMeasure_map_iff
            continuous_real_toNNReal.measurable.aemeasurable).mpr inferInstance
        exact TauCeti.isDifferenceCompletelyMonotone_laplaceTransform _
      exact TauCeti.isDifferenceCompletelyMonotone_of_tendsto (L := atTop)
        (Eventually.of_forall hFn_dcm) fun u hu ↦ by
          simp only [F_n,
            laplaceTransform_map_toNNReal_of_Iio_zero
              (marginalProbMeasure_Iio_zero hCBI.markov le_rfl _)]
          exact (hlap_conv le_rfl hu).comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))
    have hL_cont0 : ContinuousWithinAt L_lim (Ici 0) 0 := by
      rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
      intro us hus_lim
      rw [tendsto_nhdsWithin_iff] at hus_lim
      rcases hus_lim with ⟨hus_lim, hus_ev⟩
      have hint_zero : Tendsto (fun n ↦ ∫ lam in Ioc 0 (us n), q lam) atTop (𝓝 0) := by
        have hrew : ∀ᶠ n in atTop, ∫ lam in Ioc 0 (us n), q lam =
            ∫ lam in Ioc 0 1, (Ioc 0 (us n)).indicator q lam := by
          filter_upwards [hus_lim.eventually (Iio_mem_nhds zero_lt_one)] with n hn
          symm
          rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hn.le)]
        refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
        have hlim := tendsto_integral_of_dominated_convergence
          (F := fun n lam ↦ (Ioc 0 (us n)).indicator q lam)
          (f := fun _ ↦ (0 : ℝ)) (bound := q)
          (fun _ ↦ (hq_int 1 zero_le_one).aestronglyMeasurable.indicator measurableSet_Ioc)
          (hq_int 1 zero_le_one)
          (fun n ↦ by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hl
            have hq_nn : 0 ≤ q lam := div_nonneg (params.immigrationMechanism_nonneg hl.1.le)
              (neg_pos.mpr (hsub hl.1)).le
            by_cases hm : lam ∈ Ioc 0 (us n)
            · simp [hm, Real.norm_of_nonneg hq_nn]
            · simp [hm, hq_nn])
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hl
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hus_lim.eventually (Iio_mem_nhds hl.1)] with n hn
            have hm : lam ∉ Ioc 0 (us n) := fun h ↦ not_lt_of_ge h.2 hn
            simp [hm])
        rwa [integral_zero] at hlim
      rw [hL0]
      have hexp0 : Tendsto (fun n ↦ Real.exp (-(∫ lam in Ioc 0 (us n), q lam))) atTop (𝓝 1) := by
        simpa [Function.comp_def] using
          Real.continuous_exp.continuousAt.tendsto.comp hint_zero.neg
      refine hexp0.congr' ?_
      filter_upwards [hus_ev] with n hn
      simp [L_lim, mem_Ici.mp hn]
    obtain ⟨ρ₀, hρ₀_rep⟩ :=
      TauCeti.exists_representsLaplace_of_isDifferenceCompletelyMonotone_of_continuousWithinAt
        hL_dcm hL_cont0
    let : IsFiniteMeasure ρ₀ := hρ₀_rep.isFiniteMeasure
    have hρ₀_prob : IsProbabilityMeasure ρ₀ := by
      refine ⟨?_⟩
      have hm := hρ₀_rep.apply_zero
      rw [hL0, Measure.real_def] at hm
      exact (ENNReal.toReal_eq_one_iff _).mp hm.symm
    let ν_raw : Measure ℝ := ρ₀.map ((↑) : ℝ≥0 → ℝ)
    have hν_prob : IsProbabilityMeasure ν_raw :=
      (Measure.isProbabilityMeasure_map_iff
        NNReal.continuous_coe.measurable.aemeasurable).mpr inferInstance
    have hν_supp : ν_raw (Iio 0) = 0 := by
      rw [Measure.map_apply NNReal.continuous_coe.measurable measurableSet_Iio]
      have hempty : ((↑) : ℝ≥0 → ℝ) ⁻¹' Iio 0 = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun z hz ↦ not_lt_of_ge z.coe_nonneg hz
      rw [hempty, measure_empty]
    have hν_lap : ∀ {u : ℝ}, 0 ≤ u → ∫ y, Real.exp (-u * y) ∂ν_raw = L_lim u := by
      intro u hu
      rw [hρ₀_rep.eq_laplaceTransform hu, TauCeti.laplaceTransform_apply,
        integral_map NNReal.continuous_coe.measurable.aemeasurable (by fun_prop)]
      simp_rw [neg_mul]
    let ν_inf_p : ProbabilityMeasure ℝ := ⟨ν_raw, hν_prob⟩
    refine ⟨ν_inf_p, hν_supp, fun x hx ↦ ?_⟩
    refine tendsto_probabilityMeasure_atTop_of_tendsto_laplace
      (fun t ↦ marginalProbMeasure_Iio_zero hCBI.markov hx t) hν_supp fun u hu ↦ ?_
    change Tendsto (fun t : ℝ≥0 ↦ ∫ y, Real.exp (-u * y) ∂((P x).map (R t)))
      atTop (𝓝 (∫ y, Real.exp (-u * y) ∂ν_raw))
    rw [hν_lap hu]
    exact hlap_conv hx hu

/-- **Keller-Ressel & Mijatović Stationary Laplace Transform Formula**:
under the equivalent conditions of `keller_ressel_mijatovic_stationary_iff`, the stationary limit
law $\nu_\infty$ satisfies $\int_{(0, u]} \frac{\mathcal{F}(\lambda)}{-\mathcal{R}(\lambda)}\,
\mathrm{d}\lambda < \infty$ and
$\int e^{-u y}\,\nu_\infty(\mathrm{d}y) =
\exp\bigl(\int_0^u \frac{\mathcal{F}(\lambda)}{\mathcal{R}(\lambda)}\,\mathrm{d}\lambda\bigr)$
for every $u \ge 0$. -/
theorem keller_ressel_mijatovic_laplace_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {params : CBIParams}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hCBI : IsConservativeCBIFamily params ℱ P R)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hF_pos₀ : 0 < params.immigrationMechanism lam₀)
    {ν_inf : ProbabilityMeasure ℝ} (hν_supp : (ν_inf : Measure ℝ) (Iio 0) = 0)
    (hν_tend : ∀ (x : ℝ) (hx : 0 ≤ x),
      Tendsto (marginalProbMeasure hCBI.markov hx) atTop (𝓝 ν_inf))
    {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn
      (fun lam : ℝ ↦ params.immigrationMechanism lam / (-params.branchingMechanism lam))
      (Ioc 0 u) volume ∧
    ∫ y, Real.exp (-u * y) ∂(ν_inf : Measure ℝ) =
      Real.exp (∫ lam in (0 : ℝ)..u,
        params.immigrationMechanism lam / params.branchingMechanism lam) := by
  obtain ⟨hsub, hint_01⟩ :=
    (keller_ressel_mijatovic_stationary_iff hCBI hlam₀ hF_pos₀).mp ⟨ν_inf, hν_supp, hν_tend⟩
  let q : ℝ → ℝ := fun lam ↦ params.immigrationMechanism lam / (-params.branchingMechanism lam)
  have hq_int : IntegrableOn q (Ioc 0 u) volume := by
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp
    · have hint_neg : IntegrableOn q (Ioc 0 1) volume := by
        refine hint_01.congr_fun (fun lam hl ↦ ?_) measurableSet_Ioc
        dsimp only [q]; rw [abs_of_neg (hsub hl.1)]
      rcases le_or_gt u 1 with hu1 | hu1
      · exact hint_neg.mono_set (Ioc_subset_Ioc_right hu1)
      · have hcont_1u : ContinuousOn q (Icc 1 u) :=
          (params.continuousOn_immigrationMechanism.mono
              fun z (hz : z ∈ Icc 1 u) ↦ zero_le_one.trans hz.1).div
            (params.continuousOn_branchingMechanism.neg.mono
              fun z (hz : z ∈ Icc 1 u) ↦ zero_le_one.trans hz.1)
            fun z hz ↦ neg_ne_zero.mpr (hsub (zero_lt_one.trans_le hz.1)).ne
        rw [(Ioc_union_Ioc_eq_Ioc zero_le_one hu1.le).symm]
        exact hint_neg.union (hcont_1u.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  refine ⟨hq_int, ?_⟩
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · obtain ⟨ψ, _, hψ_ode, hψ_pos, _⟩ := exists_unique_riccati_psi_pos params hu_pos
    have hψ_nn : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ ψ t := fun _ ht ↦ (hψ_pos ht).le
    obtain ⟨hpos, _, htend0⟩ := riccati_pos_strictAnti_tendsto_zero params hsub hu_pos hψ_ode hψ_nn
    have hw := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (hν_tend 0 le_rfl)) (bcfExpNegMax hu)
    have hlhs_lim : Tendsto (fun t : ℝ≥0 ↦ ∫ y, Real.exp (-u * y) ∂((P 0).map (R t)))
        atTop (𝓝 (∫ y, Real.exp (-u * y) ∂(ν_inf : Measure ℝ))) := by
      rw [← integral_bcfExpNegMax_eq_of_Iio_zero hν_supp hu]
      refine hw.congr fun t ↦ ?_
      exact integral_bcfExpNegMax_eq_of_Iio_zero
        (marginalProbMeasure_Iio_zero hCBI.markov le_rfl t) hu
    have hψ_nn_lim : Tendsto (fun t : ℝ≥0 ↦ ψ (t : ℝ)) atTop (𝓝 0) :=
      htend0.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    have hint_lim : Tendsto (fun t : ℝ≥0 ↦
        ∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (ψ s))
        atTop (𝓝 (∫ lam in Ioc 0 u, q lam)) := by
      have hrew : ∀ t : ℝ≥0,
          ∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (ψ s) =
            ∫ lam in Ioc 0 u, (Ioc (ψ (t : ℝ)) u).indicator q lam := fun t ↦ by
        have hψt_le : ψ (t : ℝ) ≤ u := by
          have h := riccati_pos_strictAnti_tendsto_zero params hsub hu_pos hψ_ode hψ_nn
          exact (h.2.1.antitoneOn le_rfl t.coe_nonneg t.coe_nonneg).trans_eq hψ_ode.apply_zero
        rw [riccati_integral_immigration_eq_sub params hsub hu_pos hψ_ode hψ_nn t.coe_nonneg,
          intervalIntegral.integral_of_le hψt_le]
        symm
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_self_of_subset_left (Ioc_subset_Ioc_left (hpos t.coe_nonneg).le)]
      simp_rw [hrew]
      rw [tendsto_iff_seq_tendsto]
      intro ts hts
      refine tendsto_integral_of_dominated_convergence (bound := q)
        (fun _ ↦ hq_int.aestronglyMeasurable.indicator measurableSet_Ioc) hq_int
        (fun n ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hl
          have hq_nn : 0 ≤ q lam := div_nonneg (params.immigrationMechanism_nonneg hl.1.le)
            (neg_pos.mpr (hsub hl.1)).le
          by_cases hm : lam ∈ Ioc (ψ (ts n : ℝ)) u
          · simp [hm, Real.norm_of_nonneg hq_nn]
          · simp [hm, hq_nn])
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hl
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [(hψ_nn_lim.comp hts).eventually (Iio_mem_nhds hl.1)] with n hn
          have hm : lam ∈ Ioc (ψ (ts n : ℝ)) u := ⟨hn, hl.2⟩
          simp [hm])
    have hrhs_lim : Tendsto (fun t : ℝ≥0 ↦ ∫ y, Real.exp (-u * y) ∂((P 0).map (R t)))
        atTop (𝓝 (Real.exp (-(∫ lam in Ioc 0 u, q lam)))) := by
      refine (Real.continuous_exp.continuousAt.tendsto.comp hint_lim.neg).congr fun t ↦ ?_
      dsimp only [Function.comp_apply]
      rw [integral_map (((hCBI.markov.stronglyAdapted t).mono (ℱ.le t)).measurable.aemeasurable)]
      · have hl := hCBI.laplacePricing le_rfl hu (fun s ↦ ψ s)
          (by simpa only [zero_add] using hψ_ode) hψ_nn le_rfl t
        simpa only [zero_mul, neg_zero, zero_sub, mul_zero, sub_zero, neg_mul] using hl.symm
      · refine (bcfExpNegMax hu).continuous.stronglyMeasurable.aestronglyMeasurable.congr ?_
        have hnn : ∀ᵐ y ∂((P 0).map (R t)), 0 ≤ y := by
          rw [ae_iff]
          refine measure_mono_null (fun y hy ↦ ?_)
            (marginalProbMeasure_Iio_zero hCBI.markov le_rfl t)
          exact lt_of_not_ge hy
        filter_upwards [hnn] with y hy
        simp [bcfExpNegMax, max_eq_left hy, neg_mul]
    rw [tendsto_nhds_unique hlhs_lim hrhs_lim, intervalIntegral.integral_of_le hu]
    congr 1
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun lam _ ↦ ?_
    dsimp only [q]; ring

end StationaryLimitLaw

end ProbabilityTheory

