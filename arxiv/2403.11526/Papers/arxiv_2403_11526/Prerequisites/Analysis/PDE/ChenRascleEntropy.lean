module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "On the continuum limit of the Follow-the-Leader model and its stability",
   arXiv:2403.11526, https://arxiv.org/abs/2403.11526, DOI:
   https://doi.org/10.3934/dcds.2024132. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. -/

public import PaperLib.Analysis.PDE.KruzkovWellPosedness
public import PaperLib.Analysis.PDE.ScalarFluxNonlinearity

import PaperLib.Analysis.PDE.ScalarConservation.KineticTransportTrace
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Chen–Rascle–Panov Strong Initial-Trace Theorem and Uniqueness

Proves the Chen–Rascle (2000) and Panov (2005) strong initial-trace theorem
(`ScalarConservation.chen_rascle_panov_strong_trace_boundary_entropy`) for one-dimensional scalar
conservation laws $\partial_t u + \partial_x (f(u)) = 0$ with genuinely nonlinear locally Lipschitz
flux $f : \mathbb{R} \to \mathbb{R}$ and bounded initial datum $u_0 \in L^\infty(\mathbb{R})$,
derives uniqueness, existence-uniqueness, and compact-range localization corollaries, and proves the
converse direction and a hypothesis-sharpness counterexample.

## Main results

* `ScalarConservation.chen_rascle_panov_strong_trace_boundary_entropy`: Chen–Rascle–Panov strong
  initial-trace theorem upgrading a distributional weak Cauchy solution satisfying the interior 1D
  Kružkov entropy inequalities under genuine nonlinearity to a global boundary Kružkov entropy
  solution.
* `ScalarConservation.chen_rascle_panov_uniqueness_ae`: almost-everywhere uniqueness of weak Cauchy
  interior-entropy solutions against boundary Kružkov entropy solutions.
* `ScalarConservation.existsUnique_weakCauchy_of_genuinelyNonlinear`: global existence and
  almost-everywhere uniqueness in the Chen–Rascle weak-interior-entropy class.
* `ScalarConservation.isBoundaryEntropySolution_of_genuinelyNonlinearOn_Icc`: localized
  Chen–Rascle–Panov criterion for solutions valued almost everywhere in a compact interval $[a, b]$.
* `ScalarConservation.weakCauchy_and_interiorEntropy_of_isBoundaryEntropySolution`: converse
  implication proved without genuine nonlinearity.
* `exists_genuinelyNonlinear_satisfiesKruzkovEntropy1DOn_not_isBoundaryEntropySolution`:
  sharpness witness showing interior Kružkov entropy alone does not fix the initial trace.

## References

* Gui-Qiang Chen and Michel Rascle (2000), *Initial layers and uniqueness of weak entropy solutions
  to hyperbolic conservation laws*, Arch. Ration. Mech. Anal. **153**(3), 205–220, Theorem 1.1.
* Evgeny Yu. Panov (2005), *Existence of strong traces for generalized solutions of multidimensional
  scalar conservation laws*, J. Hyperbolic Differ. Equ. **2**(4), 885–908, Theorem 1.2.
-/

public section

noncomputable section

namespace ScalarConservation

open Set MeasureTheory
open scoped ContDiff NNReal ENNReal

/-! ### Section 1: The Chen–Rascle–Panov Strong Initial-Trace Theorem -/

/-- **Chen–Rascle–Panov strong initial-trace theorem**
(Gui-Qiang Chen and Michel Rascle, *Arch. Ration. Mech. Anal.* **153**(3):205–220, 2000, Theorem
1.1; Evgeny Yu. Panov, *J. Hyperbolic Differ. Equ.* **2**(4):885–908, 2005, Theorem 1.2):
for a locally Lipschitz genuinely nonlinear scalar flux $f : \mathbb{R} \to \mathbb{R}$ and initial
datum $u_0 \in L^\infty(\mathbb{R})$, every bounded distributional weak Cauchy solution $u$ of
$\partial_t u + \partial_x (f(u)) = 0$, $u(0, \cdot) = u_0$, that satisfies the interior 1D Kružkov
entropy inequalities on $(0, \infty) \times \mathbb{R}$ admits a strong $L^1_{\mathrm{loc}}$ trace
at $t = 0^+$ equal to $u_0$ and is therefore a global boundary Kružkov entropy solution. -/
theorem chen_rascle_panov_strong_trace_boundary_entropy
    {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f) (hf_gn : GenuinelyNonlinear f)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) {u : ℝ → ℝ → ℝ}
    (hu_weak : IsWeakCauchySolution f u₀ u)
    (hu_ent : TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Ioi (0 : ℝ) ×ˢ univ) f
      (Function.uncurry u)) :
    IsBoundaryEntropySolution f u₀ u :=
  PaperLib.ScalarConservation.isBoundaryEntropySolution_of_isWeakCauchy_interiorEntropy
    hf_lip hf_gn hu₀ hu_weak hu_ent

/-! ### Section 2: Uniqueness, Well-Posedness, and Compact-Range Localization -/

/-- Almost-everywhere uniqueness on $(0, \infty) \times \mathbb{R}$ of any weak Cauchy solution
satisfying the interior 1D Kružkov entropy inequalities against any global boundary Kružkov entropy
solution sharing the same initial datum $u_0 \in L^\infty(\mathbb{R})$ when $f$ is locally Lipschitz
and genuinely nonlinear. -/
theorem chen_rascle_panov_uniqueness_ae
    {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f) (hf_gn : GenuinelyNonlinear f)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) {u v : ℝ → ℝ → ℝ}
    (hu_weak : IsWeakCauchySolution f u₀ u)
    (hu_ent : TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Ioi (0 : ℝ) ×ˢ univ) f
      (Function.uncurry u))
    (hv : IsBoundaryEntropySolution f u₀ v) :
    Function.uncurry u =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)] Function.uncurry v :=
  boundaryEntropy_uniqueness_ae hf_lip hu₀
    (chen_rascle_panov_strong_trace_boundary_entropy hf_lip hf_gn hu₀ hu_weak hu_ent) hv

/-- Global existence and almost-everywhere uniqueness in the Chen–Rascle weak-interior-entropy class
for a locally Lipschitz genuinely nonlinear flux $f$ and bounded initial datum $u_0 \in
L^\infty(\mathbb{R})$. -/
theorem existsUnique_weakCauchy_of_genuinelyNonlinear
    {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f) (hf_gn : GenuinelyNonlinear f)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) :
    ∃ u : ℝ → ℝ → ℝ,
      IsBoundaryEntropySolution f u₀ u ∧
      IsWeakCauchySolution f u₀ u ∧
      TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Ioi (0 : ℝ) ×ˢ univ) f (Function.uncurry u) ∧
      ∀ v : ℝ → ℝ → ℝ,
        IsWeakCauchySolution f u₀ v →
        TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Ioi (0 : ℝ) ×ˢ univ) f (Function.uncurry v) →
        Function.uncurry v =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)] Function.uncurry u := by
  obtain ⟨u, hu, _, _⟩ := exists_isBoundaryEntropySolution_of_locallyLipschitz hf_lip hu₀
  refine ⟨u, hu, hu.isWeakCauchySolution hf_lip.continuous hu₀, hu.satisfiesKruzkovEntropy1DOn,
    fun v hv_weak hv_ent ↦ chen_rascle_panov_uniqueness_ae hf_lip hf_gn hu₀ hv_weak hv_ent hu⟩

/-- **Localized Chen–Rascle–Panov criterion** on a compact state interval $[a, b]$ ($a \le b$): if
$f$ is $K$-Lipschitz and genuinely nonlinear on $[a, b]$, and $u_0 \in L^\infty(\mathbb{R})$ and $u$
take values almost everywhere in $[a, b]$, then any weak Cauchy solution $u$ satisfying the interior
1D Kružkov entropy inequalities for $f$ is a global boundary Kružkov entropy solution for $f$. -/
theorem isBoundaryEntropySolution_of_genuinelyNonlinearOn_Icc
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} {K : ℝ≥0}
    (hf_lip : LipschitzOnWith K f (Icc a b)) (hf_gn : GenuinelyNonlinearOn (Icc a b) f)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) (hu₀_mem : ∀ᵐ x ∂volume, u₀ x ∈ Icc a b)
    {u : ℝ → ℝ → ℝ}
    (hu_mem : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), u p.1 p.2 ∈ Icc a b)
    (hu_weak : IsWeakCauchySolution f u₀ u)
    (hu_ent : TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Ioi (0 : ℝ) ×ˢ univ) f
      (Function.uncurry u)) :
    IsBoundaryEntropySolution f u₀ u := by
  let g := quadConcaveExt f a b
  have hg_eq : EqOn f g (Icc a b) := (quadConcaveExt_eqOn f a b).symm
  have hg_lip : LocallyLipschitz g := quadConcaveExt_locallyLipschitz hab hf_lip
  have hg_gn : GenuinelyNonlinear g := quadConcaveExt_genuinelyNonlinear hab hf_gn
  have hu_weak_g : IsWeakCauchySolution g u₀ u :=
    (isWeakCauchySolution_congr_flux_of_ae_mem_Icc hg_eq hu_mem).mp hu_weak
  have hu_ent_g : TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Ioi (0 : ℝ) ×ˢ univ) g
      (Function.uncurry u) :=
    (satisfiesKruzkovEntropy1DOn_congr_flux_of_ae_mem_Icc (isOpen_Ioi.prod isOpen_univ) hg_eq
      hu_mem).mp hu_ent
  have hbd_g : IsBoundaryEntropySolution g u₀ u :=
    chen_rascle_panov_strong_trace_boundary_entropy hg_lip hg_gn hu₀ hu_weak_g hu_ent_g
  exact (isBoundaryEntropySolution_congr_flux_of_ae_mem_Icc hab hf_lip.continuousOn hg_eq hu_mem
    hu₀_mem).mpr hbd_g

/-! ### Section 3: Converse Direction and Hypothesis-Sharpness Counterexample -/

/-- **Converse direction** (without genuine nonlinearity): for any continuous scalar flux $f$ and
bounded initial datum $u_0 \in L^\infty(\mathbb{R})$, every global boundary Kružkov entropy
solution is both a distributional weak Cauchy solution and an interior 1D Kružkov entropy solution
on $(0, \infty) \times \mathbb{R}$. -/
theorem weakCauchy_and_interiorEntropy_of_isBoundaryEntropySolution
    {f : ℝ → ℝ} (hf : Continuous f) {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) {u : ℝ → ℝ → ℝ}
    (hu : IsBoundaryEntropySolution f u₀ u) :
    IsWeakCauchySolution f u₀ u ∧
      TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Ioi (0 : ℝ) ×ˢ univ) f (Function.uncurry u) :=
  ⟨hu.isWeakCauchySolution hf hu₀, hu.satisfiesKruzkovEntropy1DOn⟩

/-- **Hypothesis-sharpness counterexample**: dropping the weak Cauchy boundary condition
`IsWeakCauchySolution f u₀ u` invalidates `chen_rascle_panov_strong_trace_boundary_entropy` even
for the smooth genuinely nonlinear Burgers flux $f(r) = r^2$, $u_0 \equiv 0$, and $u \equiv 1$. -/
theorem exists_genuinelyNonlinear_satisfiesKruzkovEntropy1DOn_not_isBoundaryEntropySolution :
    ∃ (f : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      LocallyLipschitz f ∧ GenuinelyNonlinear f ∧ MemLp u₀ ∞ volume ∧
        TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Ioi (0 : ℝ) ×ˢ univ) f (Function.uncurry u) ∧
        ¬ IsBoundaryEntropySolution f u₀ u ∧ ¬ IsWeakCauchySolution f u₀ u := by
  let f : ℝ → ℝ := fun r ↦ r ^ 2
  let u₀ : ℝ → ℝ := fun _ ↦ 0
  let u : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hf_cd : ContDiff ℝ 1 f := (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2
  have hf_lip : LocallyLipschitz f := hf_cd.locallyLipschitz
  have hu₀ : MemLp u₀ ∞ volume := memLp_top_of_bound aestronglyMeasurable_const 0
    (Filter.Eventually.of_forall fun _ ↦ by simp [u₀])
  have hent : TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Ioi (0 : ℝ) ×ˢ univ) f
      (Function.uncurry u) :=
    (isBoundaryEntropySolution_const f 1).satisfiesKruzkovEntropy1DOn
  have hnot_weak : ¬ IsWeakCauchySolution f u₀ u := by
    intro hwk
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, by norm_num⟩
    let φ : ℝ × ℝ → ℝ := fun p ↦ b p.1 * b p.2
    have hφ : IsSpacetimeTest φ := isSpacetimeTest_iff.mpr
      ⟨(b.contDiff.comp contDiff_fst).mul (b.contDiff.comp contDiff_snd),
        HasCompactSupport.of_support_subset_isCompact
          (b.hasCompactSupport.isCompact.prod b.hasCompactSupport.isCompact) fun p hp ↦
          ⟨subset_tsupport b fun h0 ↦ hp (by simp [φ, h0]),
            subset_tsupport b fun h0 ↦ hp (by simp [φ, h0])⟩⟩
    have hw0 := hwk.weak_eq hφ
    have hw1 := (isWeakCauchySolution_const f 1).weak_eq hφ
    simp only [u₀, u, zero_mul, one_mul, integral_zero, add_zero] at hw0 hw1
    have hint_b : Integrable (fun x : ℝ ↦ (b : ℝ → ℝ) x) volume :=
      (b.contDiff (n := 1)).continuous.integrable_of_hasCompactSupport b.hasCompactSupport
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    have hφ0 : (∫ x : ℝ, φ (0, x)) = ∫ x : ℝ, (b : ℝ → ℝ) x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [φ, hb0]
    rw [hw0, zero_add, hφ0] at hw1
    have hge : (2 : ℝ) ≤ ∫ x : ℝ, (b : ℝ → ℝ) x := by
      calc (2 : ℝ) = ∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ) := by
            rw [setIntegral_const, Real.volume_real_Icc]; norm_num
        _ = ∫ x in Icc (-1 : ℝ) 1, (b : ℝ → ℝ) x :=
            setIntegral_congr_fun measurableSet_Icc fun x hx ↦
              (b.one_of_mem_closedBall (by
                rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
                exact abs_le.mpr hx)).symm
        _ ≤ ∫ x : ℝ, (b : ℝ → ℝ) x :=
            setIntegral_le_integral hint_b (Filter.Eventually.of_forall fun x ↦ b.nonneg)
    linarith
  have hnot_bdry : ¬ IsBoundaryEntropySolution f u₀ u :=
    fun hbd ↦ hnot_weak (hbd.isWeakCauchySolution (continuous_pow 2) hu₀)
  exact ⟨f, u₀, u, hf_lip, genuinelyNonlinear_sq, hu₀, hent, hnot_bdry, hnot_weak⟩

end ScalarConservation
