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
public import Papers.arxiv_2408_01842.Embeddings
public import Papers.arxiv_2408_01842.DerivNemytskii
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Variational Formulation and $C^1$ Regularity for the Fractional Boundary Value Problem

This module formalizes the variational setup and Lemma 4.1 of Section 4 (`sec4`) of Kasmi,
Azroul, and Shimi (`arXiv:2408.01842v1`) for the fractional boundary value problem $(\mathcal{P})$:
$$
\begin{cases}
{}^C\mathfrak{D}_{T^-}^\alpha \bigl(g({}^C\mathfrak{D}_{0^+}^\alpha v(t))\bigr) = a(t, v(t))
  & \text{in } \Lambda = [0, T], \\
v(0) = v(T) = 0,
\end{cases}
$$
on the homogeneous Caputo-derivative Orlicz space
$\mathcal{O}_0^{\alpha, G}(\Lambda, \mathbb{R})$.

## Main declarations
- `Papers.«arxiv-2408.01842».potentialOfRHS`: primitive $A(t, x) = \int_0^x a(t, \xi)\,d\xi$.
- `Papers.«arxiv-2408.01842».HasAmbrosettiRabinowitzRHS`: Ambrosetti–Rabinowitz condition $(a_2)$.
- `Papers.«arxiv-2408.01842».IsWeakSolution`: weak formulation (equation `(4.1)`).
- `Papers.«arxiv-2408.01842».energyFunctional`: Euler–Lagrange action functional $\mathcal{J}$
  (equation `(4.2)`).
- `Papers.«arxiv-2408.01842».energyFDeriv`,
  `Papers.«arxiv-2408.01842».hasFDerivAt_energyFunctional`,
  `Papers.«arxiv-2408.01842».contDiff_one_energyFunctional`, and
  `Papers.«arxiv-2408.01842».fderiv_energyFunctional_apply`: Fréchet differentiability and $C^1$
  regularity of $\mathcal{J}$ (Lemma 4.1).
- `Papers.«arxiv-2408.01842».isWeakSolution_iff_fderiv_eq_zero`: equivalence between weak
  solutions to $(\mathcal{P})$ and critical points of $\mathcal{J}$.

## Source correspondence
- `main.tex` (`sec4`, lines 521–596): problem $(\mathcal{P})$,
  hypotheses $(a_1)$–$(a_2)$, equations `(4.1)`–`(4.2)`, and Lemma 4.1.

## Formalization notes
- `main.tex` lines 100–107 assume only right-continuity of $g$, whereas Lemma 4.1
  ($\mathcal{J} \in C^1$, proved via `continuous_derivNemytskiiOrlicz`) requires continuous $g$
  (`IsNFunctionDensity ϕ` enforces `ContinuousOn ϕ (Ioi 0)`). See `ModularNormAndErrata.lean`
  (`not_continuous_jump_nemytskii`) and `README.md#formalization-notes` (and
  `MountainPassExistence.lean` for §4).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2408_01842

section ProblemDefinitions

/-- The primitive potential $A(t, x) = \int_0^x a(t, \xi)\,d\xi$ associated with the right-hand
side $a : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ (`main.tex` eq. `(4.2)`). -/
noncomputable def potentialOfRHS (a : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x, a t ξ

theorem potentialOfRHS_def (a : ℝ → ℝ → ℝ) (t x : ℝ) :
    potentialOfRHS a t x = ∫ ξ in (0 : ℝ)..x, a t ξ := by
  unfold potentialOfRHS
  rfl

@[simp] theorem potentialOfRHS_zero (a : ℝ → ℝ → ℝ) (t : ℝ) :
    potentialOfRHS a t 0 = 0 := by
  simp [potentialOfRHS_def]

/-- Fundamental theorem of calculus in the second variable for `potentialOfRHS`. -/
theorem hasDerivAt_potentialOfRHS {T : ℝ} {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : ℝ) :
    HasDerivAt (fun y ↦ potentialOfRHS a t y) (a t x) x := by
  have hcont_t : Continuous (a t) := by
    rw [← continuousOn_univ]
    exact ha.comp (continuousOn_const.prodMk continuousOn_id) fun y _ ↦ ⟨ht, trivial⟩
  simpa [potentialOfRHS_def] using
    intervalIntegral.integral_hasDerivAt_right (hcont_t.intervalIntegrable 0 x)
      (hcont_t.stronglyMeasurableAtFilter _ _) hcont_t.continuousAt

/-- Joint continuity of `potentialOfRHS a` on `[0, T] × ℝ` when `a` is continuous on
`[0, T] × ℝ`. -/
theorem continuousOn_potentialOfRHS {T : ℝ} {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ)) :
    ContinuousOn (Function.uncurry (potentialOfRHS a)) (Icc (0 : ℝ) T ×ˢ univ) := by
  by_cases hT : 0 ≤ T
  · let aExt : ℝ → ℝ → ℝ := fun t x ↦ a (projIcc 0 T hT t) x
    have haExt_cont : Continuous (Function.uncurry aExt) :=
      ha.comp_continuous
        (((continuous_projIcc (a := 0) (b := T) (h := hT)).subtype_val.comp
          continuous_fst).prodMk continuous_snd)
        fun p ↦ ⟨(projIcc 0 T hT p.1).2, trivial⟩
    have hcont_ext : Continuous (Function.uncurry (potentialOfRHS aExt)) := by
      have heq : Function.uncurry (potentialOfRHS aExt) =
          fun p : ℝ × ℝ ↦ p.2 * ∫ s in (0 : ℝ)..1, aExt p.1 (s * p.2) := by
        ext ⟨t, x⟩
        simp only [Function.uncurry_apply_pair, potentialOfRHS_def]
        rcases eq_or_ne x 0 with rfl | hx
        · simp
        · have hcont : Continuous (aExt t) :=
            haExt_cont.comp (continuous_const.prodMk continuous_id)
          have hsub := intervalIntegral.integral_comp_mul_right (fun y ↦ aExt t y) hx
            (a := 0) (b := 1)
          simp only [zero_mul, one_mul, smul_eq_mul] at hsub
          rw [hsub, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
      rw [heq]
      refine continuous_snd.mul ?_
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : ℝ × ℝ) (s : ℝ) ↦ aExt p.1 (s * p.2)) ?_ 0 1
      exact haExt_cont.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.mul (continuous_snd.comp continuous_fst)))
    refine hcont_ext.continuousOn.congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ ?_
    simp only [Function.uncurry_apply_pair, potentialOfRHS_def, aExt]
    congr 1; ext ξ
    rw [congrArg Subtype.val (projIcc_of_mem hT ht)]
  · push Not at hT
    rw [Icc_eq_empty_of_lt hT, empty_prod]
    exact continuousOn_empty _

/-- **Ambrosetti–Rabinowitz condition `(a_2)` (`main.tex` line 533)**: there exists a constant
$\mu > 0$ (required to satisfy $\mu > k$ in Theorem 4.1) such that
$0 < \mu A(t, v) \le v a(t, v)$ for all $t \in [0, T]$ and $v \ne 0$. -/
def HasAmbrosettiRabinowitzRHS (a : ℝ → ℝ → ℝ) (T μ : ℝ) : Prop :=
  0 < μ ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ v : ℝ, v ≠ 0 →
    0 < μ * potentialOfRHS a t v ∧ μ * potentialOfRHS a t v ≤ v * a t v

theorem hasAmbrosettiRabinowitzRHS_def (a : ℝ → ℝ → ℝ) (T μ : ℝ) :
    HasAmbrosettiRabinowitzRHS a T μ =
      (0 < μ ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ v : ℝ, v ≠ 0 →
        0 < μ * potentialOfRHS a t v ∧ μ * potentialOfRHS a t v ≤ v * a t v) := by
  unfold HasAmbrosettiRabinowitzRHS
  rfl

/-- **Weak solution to problem `(\mathcal{P})` (`main.tex` eq. `(4.1)`, lines 536–540)**:
an element $v \in \mathcal{O}_0^{\alpha, G}(\Lambda, \mathbb{R})$ satisfies
$\int_0^T g({}^C\mathfrak{D}_{0^+}^\alpha v(t))\,{}^C\mathfrak{D}_{0^+}^\alpha \psi(t)\,dt =
\int_0^T a(t, v(t))\psi(t)\,dt$ for every test function $\psi \in \mathcal{O}_0^{\alpha, G}$. -/
def IsWeakSolution {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (a : ℝ → ℝ → ℝ)
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) : Prop :=
  ∀ ψ : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G,
    ∫ t in Ioc 0 T,
        oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
          (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t =
      ∫ t in Ioc 0 T,
        a t (caputoZeroContRep hα0 hα1 hT G
            (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax)
            hgMin1 hgMinMax hαg v (projIcc 0 T hT.le t)) *
          caputoZeroContRep hα0 hα1 hT G
            (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax)
            hgMin1 hgMinMax hαg ψ (projIcc 0 T hT.le t)

/-- **Energy functional $\mathcal{J} : \mathcal{O}_0^{\alpha, G} \to \mathbb{R}$ (`main.tex`
eq. `(4.2)`)**:
$\mathcal{J}(v) = \int_0^T G({}^C\mathfrak{D}_{0^+}^\alpha v(t))\,dt - \int_0^T A(t, v(t))\,dt$. -/
noncomputable def energyFunctional {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (a : ℝ → ℝ → ℝ)
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) : ℝ :=
  caputoZeroModular v.1 -
    ∫ t in Ioc 0 T,
      potentialOfRHS a t (caputoZeroContRep hα0 hα1 hT G
        (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax)
        hgMin1 hgMinMax hαg v (projIcc 0 T hT.le t))

theorem energyFunctional_def {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (a : ℝ → ℝ → ℝ)
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a v =
      caputoZeroModular v.1 -
        ∫ t in Ioc 0 T,
          potentialOfRHS a t (caputoZeroContRep hα0 hα1 hT G
            (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax)
            hgMin1 hgMinMax hαg v (projIcc 0 T hT.le t)) := by
  unfold energyFunctional
  rfl

@[simp] theorem energyFunctional_zero {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (a : ℝ → ℝ → ℝ) :
    energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a 0 = 0 := by
  have hG : IsNFunction G := Fact.out
  have hsc := hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax
  have hmod0 : caputoZeroModular (0 : CaputoOrliczSpace α T G) = 0 := by
    rw [caputoZeroModular_def]
    have h0 : ((CaputoOrliczSpace.caputoDeriv (0 : CaputoOrliczSpace α T G) : ℝ → ℝ)) =ᵐ[
        volume.restrict (Ioc 0 T)] 0 := by
      have : CaputoOrliczSpace.caputoDeriv (0 : CaputoOrliczSpace α T G) = 0 := by simp
      rw [this]
      exact OrliczSpace.coeFn_zero
    calc ∫ t in Ioc 0 T, G |(CaputoOrliczSpace.caputoDeriv (0 : CaputoOrliczSpace α T G) : ℝ → ℝ) t|
        = ∫ _ in Ioc 0 T, G |(0 : ℝ → ℝ) _| := by
          refine integral_congr_ae ?_
          filter_upwards [h0] with t ht
          rw [ht]
      _ = 0 := by simp [hG.map_zero]
  have hrep0 : ∀ t : ℝ,
      caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg 0
        (projIcc 0 T hT.le t) = 0 := by
    intro t
    have hmap : caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg 0 = 0 := by
      rw [← caputoZeroToContinuous_apply, map_zero]
    rw [hmap]
    rfl
  unfold energyFunctional
  rw [Submodule.coe_zero, hmod0]
  simp [hrep0]

end ProblemDefinitions

section FrechetDifferentiability

private noncomputable def energyFDerivFun {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (a : ℝ → ℝ → ℝ)
    (v ψ : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) : ℝ :=
  (∫ t in Ioc 0 T,
      oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
        (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t) -
    (∫ t in Ioc 0 T,
      a t (caputoZeroContRep hα0 hα1 hT G
          (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax)
          hgMin1 hgMinMax hαg v (projIcc 0 T hT.le t)) *
        caputoZeroContRep hα0 hα1 hT G
          (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax)
          hgMin1 hgMinMax hαg ψ (projIcc 0 T hT.le t))

private lemma integrable_rhs_mul_rep {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    (v ψ : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    IntegrableOn (fun t ↦
      a t (caputoZeroContRep hα0 hα1 hT G
          (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax)
          hgMin1 hgMinMax hαg v (projIcc 0 T hT.le t)) *
        caputoZeroContRep hα0 hα1 hT G
          (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax)
          hgMin1 hgMinMax hαg ψ (projIcc 0 T hT.le t))
      (Ioc 0 T) volume := by
  have hsc := hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax
  have hcont_v : Continuous (fun t : ℝ ↦
      caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg v
        (projIcc 0 T hT.le t)) :=
    (caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg v).continuous.comp
      continuous_projIcc
  have hcont_ψ : Continuous (fun t : ℝ ↦
      caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ψ
        (projIcc 0 T hT.le t)) :=
    (caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ψ).continuous.comp
      continuous_projIcc
  have hcont_prod : ContinuousOn (fun t ↦
      a t (caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg v
        (projIcc 0 T hT.le t)) *
        caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ψ
          (projIcc 0 T hT.le t)) (Icc 0 T) :=
    (ha.comp (continuousOn_id.prodMk hcont_v.continuousOn) fun t ht ↦ ⟨ht, trivial⟩).mul
      hcont_ψ.continuousOn
  exact hcont_prod.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma energyFDerivFun_add {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    (v ψ₁ ψ₂ : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    energyFDerivFun hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a v (ψ₁ + ψ₂) =
      energyFDerivFun hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a v ψ₁ +
        energyFDerivFun hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a v ψ₂ := by
  have hsc := hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax
  dsimp only [energyFDerivFun]
  have h1 : (fun t ↦ oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
        (CaputoOrliczSpace.caputoDeriv (ψ₁ + ψ₂).1 : ℝ → ℝ) t) =ᵐ[volume.restrict (Ioc 0 T)]
      fun t ↦
        oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
          (CaputoOrliczSpace.caputoDeriv ψ₁.1 : ℝ → ℝ) t +
        oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
          (CaputoOrliczSpace.caputoDeriv ψ₂.1 : ℝ → ℝ) t := by
    have hsum : (CaputoOrliczSpace.caputoDeriv (ψ₁ + ψ₂).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)]
        (CaputoOrliczSpace.caputoDeriv ψ₁.1 : ℝ → ℝ) +
          (CaputoOrliczSpace.caputoDeriv ψ₂.1 : ℝ → ℝ) := by
      rw [Submodule.coe_add, CaputoOrliczSpace.caputoDeriv_add]
      exact OrliczSpace.coeFn_add _ _
    filter_upwards [hsum] with t ht
    rw [ht, Pi.add_apply, mul_add]
  have h2 : ∀ t : ℝ,
      a t (caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg v
        (projIcc 0 T hT.le t)) *
        caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg (ψ₁ + ψ₂)
          (projIcc 0 T hT.le t) =
      a t (caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg v
        (projIcc 0 T hT.le t)) *
        caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ψ₁
          (projIcc 0 T hT.le t) +
      a t (caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg v
        (projIcc 0 T hT.le t)) *
        caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ψ₂
          (projIcc 0 T hT.le t) := by
    intro t
    have hlin : caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg (ψ₁ + ψ₂) =
        caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ψ₁ +
          caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ψ₂ := by
      simp only [← caputoZeroToContinuous_apply, map_add]
    rw [hlin, ContinuousMap.add_apply, mul_add]
  rw [integral_congr_ae h1,
    integral_add (integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax _ _)
      (integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax _ _)]
  simp_rw [h2]
  rw [integral_add (integrable_rhs_mul_rep hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha v ψ₁)
    (integrable_rhs_mul_rep hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha v ψ₂)]
  ring

private lemma energyFDerivFun_smul {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) (a : ℝ → ℝ → ℝ) (c : ℝ)
    (v ψ : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    energyFDerivFun hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a v (c • ψ) =
      c * energyFDerivFun hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a v ψ := by
  have hsc := hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax
  dsimp only [energyFDerivFun]
  have h1 : (fun t ↦ oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
        (CaputoOrliczSpace.caputoDeriv (c • ψ).1 : ℝ → ℝ) t) =ᵐ[volume.restrict (Ioc 0 T)]
      fun t ↦ c * (oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
        (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t) := by
    have hsm : (CaputoOrliczSpace.caputoDeriv (c • ψ).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)]
        c • (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) := by
      rw [Submodule.coe_smul, CaputoOrliczSpace.caputoDeriv_smul]
      exact OrliczSpace.coeFn_smul c _
    filter_upwards [hsm] with t ht
    rw [ht, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : ∀ t : ℝ,
      a t (caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg v
        (projIcc 0 T hT.le t)) *
        caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg (c • ψ)
          (projIcc 0 T hT.le t) =
      c * (a t (caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg v
        (projIcc 0 T hT.le t)) *
        caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ψ
          (projIcc 0 T hT.le t)) := by
    intro t
    have hlin : caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg (c • ψ) =
        c • caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ψ := by
      simp only [← caputoZeroToContinuous_apply, map_smul]
    rw [hlin, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [integral_congr_ae h1, integral_const_mul]
  simp_rw [h2, integral_const_mul]
  ring

private lemma exists_bound_energyFDerivFun {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    ∃ C : ℝ, ∀ ψ : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G,
      |energyFDerivFun hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a v ψ| ≤ C * ‖ψ‖ := by
  have hsc := hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax
  let gV := derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax (CaputoOrliczSpace.caputoDeriv v.1)
  let repV := caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg v
  have hcont_a : ContinuousOn (fun t : ℝ ↦ a t (repV (projIcc 0 T hT.le t))) (Icc 0 T) :=
    ha.comp (continuousOn_id.prodMk (repV.continuous.comp continuous_projIcc).continuousOn)
      fun t ht ↦ ⟨ht, trivial⟩
  obtain ⟨M_a, hM_a⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_a
  let C_inf : ℝ := max 0 (supBoundConst α T G gMin * T ^ (α - 1 / gMin))
  refine ⟨2 * ‖gV‖ + T * max 0 M_a * C_inf, fun ψ ↦ ?_⟩
  dsimp only [energyFDerivFun]
  have hterm1 :
      |∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
            (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t| ≤
        2 * ‖gV‖ * ‖ψ‖ := by
    have heq : ∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
            (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t =
        ∫ t, inner ℝ ((CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t) ((gV : ℝ → ℝ) t)
          ∂(intervalMeasure T) := by
      change ∫ t in Ioc 0 T, _ = ∫ t in Ioc 0 T, _
      refine integral_congr_ae ?_
      have hae : (gV : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)]
          fun t ↦ oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) := by
        have h := derivNemytskiiOrlicz_ae_eq hϕ hG_eq hsim hgMin1 hgMinMax
          (CaputoOrliczSpace.caputoDeriv v.1)
        change (gV : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] _ at h
        exact h
      filter_upwards [hae] with t ht
      rw [ht]
      simp only [RCLike.inner_apply, conj_trivial]
    rw [heq]
    have hhold := OrliczSpace.abs_integral_inner_le (CaputoOrliczSpace.caputoDeriv ψ.1) gV
    have hnorm_le : ‖CaputoOrliczSpace.caputoDeriv ψ.1‖ ≤ ‖ψ‖ := by
      rw [← caputoSemiNorm_def]
      exact (caputoSemiNorm_equiv_norm hα0 hα1 hT G ψ).1
    calc |∫ t, inner ℝ ((CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t) ((gV : ℝ → ℝ) t)
            ∂(intervalMeasure T)|
        ≤ 2 * ‖CaputoOrliczSpace.caputoDeriv ψ.1‖ * ‖gV‖ := hhold
      _ ≤ 2 * ‖ψ‖ * ‖gV‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnorm_le zero_le_two) (norm_nonneg _)
      _ = 2 * ‖gV‖ * ‖ψ‖ := by ring
  have hterm2 :
      |∫ t in Ioc 0 T,
          a t (repV (projIcc 0 T hT.le t)) *
            caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ψ
              (projIcc 0 T hT.le t)| ≤
        T * max 0 M_a * C_inf * ‖ψ‖ := by
    have hrep_le : ∀ t ∈ Ioc 0 T,
        |caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ψ
          (projIcc 0 T hT.le t)| ≤ C_inf * ‖ψ‖ := by
      intro t _
      have h1 := ContinuousMap.norm_coe_le_norm
        (caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ψ)
        (projIcc 0 T hT.le t)
      rw [Real.norm_eq_abs] at h1
      have h2 := (norm_caputoZeroContRep_le hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ψ).trans
        (mul_le_mul_of_nonneg_right (le_max_right 0 _) (caputoSemiNorm_nonneg ψ.1))
      have h3 : caputoSemiNorm ψ.1 ≤ ‖ψ‖ := (caputoSemiNorm_equiv_norm hα0 hα1 hT G ψ).1
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (le_max_left 0 _)))
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono_int : ∫ t in Ioc 0 T,
          ‖a t (repV (projIcc 0 T hT.le t)) *
            caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ψ
              (projIcc 0 T hT.le t)‖ ≤
        ∫ _ in Ioc 0 T, max 0 M_a * (C_inf * ‖ψ‖) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrableOn_const (C := max 0 M_a * (C_inf * ‖ψ‖)) (hs := measure_Ioc_lt_top.ne)) ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ((hM_a t (Ioc_subset_Icc_self ht)).trans (le_max_right 0 M_a))
        (hrep_le t ht) (abs_nonneg _) (le_max_left 0 M_a)
    refine hmono_int.trans ?_
    simp only [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal hT.le, smul_eq_mul]
    exact le_of_eq (by ring)
  calc |(∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
            (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t) -
        (∫ t in Ioc 0 T,
          a t (repV (projIcc 0 T hT.le t)) *
            caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ψ
              (projIcc 0 T hT.le t))|
      ≤ |∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
            (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t| +
        |∫ t in Ioc 0 T,
          a t (repV (projIcc 0 T hT.le t)) *
            caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ψ
              (projIcc 0 T hT.le t)| := abs_sub _ _
    _ ≤ 2 * ‖gV‖ * ‖ψ‖ + T * max 0 M_a * C_inf * ‖ψ‖ := add_le_add hterm1 hterm2
    _ = (2 * ‖gV‖ + T * max 0 M_a * C_inf) * ‖ψ‖ := by ring

/-- Candidate Fréchet derivative of `energyFunctional` at `v` (`main.tex` Lemma 4.1). -/
noncomputable def energyFDeriv {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := energyFDerivFun hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a v
      map_add' := energyFDerivFun_add hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha v
      map_smul' := fun c ψ ↦ by
        simpa using energyFDerivFun_smul hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a c v ψ }
    (Classical.choose (exists_bound_energyFDerivFun hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax
      hαg ha v))
    (fun ψ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact Classical.choose_spec
        (exists_bound_energyFDerivFun hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha v) ψ)

@[simp] theorem energyFDeriv_apply {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    (v ψ : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    energyFDeriv hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha v ψ =
      (∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
            (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t) -
        (∫ t in Ioc 0 T,
          a t (caputoZeroContRep hα0 hα1 hT G
              (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax)
              hgMin1 hgMinMax hαg v (projIcc 0 T hT.le t)) *
            caputoZeroContRep hα0 hα1 hT G
              (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax)
              hgMin1 hgMinMax hαg ψ (projIcc 0 T hT.le t)) := by
  unfold energyFDeriv
  simp [energyFDerivFun]

private lemma hasFDerivAt_energyFunctional_mod_rem {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (v u : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) {ε δ₁ : ℝ} (hε : 0 < ε)
    (hδ₁ : ∀ ⦃x : OrliczSpace ℝ G (intervalMeasure T)⦄,
      dist x (CaputoOrliczSpace.caputoDeriv v.1) < δ₁ →
        dist (derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax x)
          (derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax
            (CaputoOrliczSpace.caputoDeriv v.1)) < ε / 8)
    (hu_lt_δ₁ : ‖u - v‖ < δ₁) :
    |caputoZeroModular u.1 - caputoZeroModular v.1 -
        ∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
            (CaputoOrliczSpace.caputoDeriv (u - v).1 : ℝ → ℝ) t| ≤
      (ε / 4) * ‖u - v‖ := by
  have hG : IsNFunction G := Fact.out
  have hΔ2_G : SatisfiesDelta2 (toYoungFunction G) :=
    (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax).satisfiesDelta2 hG hgMinMax
  let h := u - v
  have hu_eq : u = v + h := (add_sub_cancel v u).symm
  let wV := CaputoOrliczSpace.caputoDeriv v.1
  let wH := CaputoOrliczSpace.caputoDeriv h.1
  let wU := CaputoOrliczSpace.caputoDeriv u.1
  have hwU_ae : (wU : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)]
      (wV : ℝ → ℝ) + (wH : ℝ → ℝ) := by
    have h1 : wU = wV + wH := by
      dsimp only [wU, wV, wH]
      rw [hu_eq, Submodule.coe_add, CaputoOrliczSpace.caputoDeriv_add]
    rw [h1]
    exact OrliczSpace.coeFn_add wV wH
  have hmod_U : caputoZeroModular u.1 =
      ∫ t in Ioc 0 T, G ((wV : ℝ → ℝ) t + (wH : ℝ → ℝ) t) := by
    rw [caputoZeroModular_def]
    refine integral_congr_ae ?_
    filter_upwards [hwU_ae] with t ht
    change G |(wU : ℝ → ℝ) t| = G ((wV : ℝ → ℝ) t + (wH : ℝ → ℝ) t)
    rw [ht, Pi.add_apply, hG.abs]
  have hmod_V : caputoZeroModular v.1 = ∫ t in Ioc 0 T, G ((wV : ℝ → ℝ) t) := by
    rw [caputoZeroModular_def]
    refine integral_congr_ae ?_
    refine Eventually.of_forall fun t ↦ ?_
    change G |(wV : ℝ → ℝ) t| = G ((wV : ℝ → ℝ) t)
    rw [hG.abs]
  have hint1 : IntegrableOn (fun t ↦ G ((wV : ℝ → ℝ) t + (wH : ℝ → ℝ) t)) (Ioc 0 T) volume := by
    have hm := integrable_nFunction_of_orlicz hΔ2_G (wV + wH)
    change Integrable (fun t ↦ G ‖((wV + wH : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) t‖)
      (volume.restrict (Ioc 0 T)) at hm
    refine hm.congr ?_
    have h2 : ((wV + wH : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioc 0 T)] (wV : ℝ → ℝ) + (wH : ℝ → ℝ) :=
      OrliczSpace.coeFn_add wV wH
    filter_upwards [h2] with t ht
    rw [Real.norm_eq_abs, hG.abs, ht, Pi.add_apply]
  have hint2 : IntegrableOn (fun t ↦ G ((wV : ℝ → ℝ) t)) (Ioc 0 T) volume := by
    have hm := integrable_nFunction_of_orlicz hΔ2_G wV
    change Integrable (fun t ↦ G ‖(wV : ℝ → ℝ) t‖) (volume.restrict (Ioc 0 T)) at hm
    refine hm.congr ?_
    refine Eventually.of_forall fun t ↦ ?_
    dsimp only
    rw [Real.norm_eq_abs, hG.abs]
  have heq_sub :
      (∫ t in Ioc 0 T, G ((wV : ℝ → ℝ) t + (wH : ℝ → ℝ) t)) -
        (∫ t in Ioc 0 T, G ((wV : ℝ → ℝ) t)) -
        (∫ t in Ioc 0 T, oddNFunctionDeriv ϕ ((wV : ℝ → ℝ) t) * (wH : ℝ → ℝ) t) =
      ∫ t in Ioc 0 T,
        (G ((wV : ℝ → ℝ) t + (wH : ℝ → ℝ) t) - G ((wV : ℝ → ℝ) t) -
          oddNFunctionDeriv ϕ ((wV : ℝ → ℝ) t) * (wH : ℝ → ℝ) t) := by
    rw [← integral_sub hint1 hint2]
    exact (integral_sub (hint1.sub hint2)
      (integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax wV wH)).symm
  rw [hmod_U, hmod_V]
  change |((∫ t in Ioc 0 T, G ((wV : ℝ → ℝ) t + (wH : ℝ → ℝ) t)) -
        (∫ t in Ioc 0 T, G ((wV : ℝ → ℝ) t))) -
      (∫ t in Ioc 0 T, oddNFunctionDeriv ϕ ((wV : ℝ → ℝ) t) * (wH : ℝ → ℝ) t)| ≤ (ε / 4) * ‖h‖
  rw [heq_sub]
  let gDiff := derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax (wV + wH) -
    derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax wV
  have hgDiff_norm : ‖gDiff‖ < ε / 8 := by
    have hwH_lt : dist (wV + wH) wV < δ₁ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      have hle : ‖wH‖ ≤ ‖h‖ := by
        dsimp only [wH]; rw [← caputoSemiNorm_def]
        exact (caputoSemiNorm_equiv_norm hα0 hα1 hT G h).1
      exact hle.trans_lt hu_lt_δ₁
    simpa [gDiff, dist_eq_norm] using hδ₁ hwH_lt
  have hgDiff_ae : (gDiff : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)]
      fun t ↦ oddNFunctionDeriv ϕ ((wV : ℝ → ℝ) t + (wH : ℝ → ℝ) t) -
        oddNFunctionDeriv ϕ ((wV : ℝ → ℝ) t) := by
    have h1 : (gDiff : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)]
        (derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax (wV + wH) : ℝ → ℝ) -
          (derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax wV : ℝ → ℝ) :=
      OrliczSpace.coeFn_sub _ _
    have h2 : (derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax (wV + wH) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioc 0 T)]
        fun t ↦ oddNFunctionDeriv ϕ (((wV + wH : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) t) :=
      derivNemytskiiOrlicz_ae_eq hϕ hG_eq hsim hgMin1 hgMinMax (wV + wH)
    have h3 : (derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax wV : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioc 0 T)]
        fun t ↦ oddNFunctionDeriv ϕ ((wV : ℝ → ℝ) t) :=
      derivNemytskiiOrlicz_ae_eq hϕ hG_eq hsim hgMin1 hgMinMax wV
    have h4 : ((wV + wH : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioc 0 T)] (wV : ℝ → ℝ) + (wH : ℝ → ℝ) :=
      OrliczSpace.coeFn_add wV wH
    filter_upwards [h1, h2, h3, h4] with t ht1 ht2 ht3 ht4
    rw [ht1, Pi.sub_apply, ht2, ht3, ht4, Pi.add_apply]
  have h_ae_bound :
      (fun t ↦ ‖G ((wV : ℝ → ℝ) t + (wH : ℝ → ℝ) t) - G ((wV : ℝ → ℝ) t) -
        oddNFunctionDeriv ϕ ((wV : ℝ → ℝ) t) * (wH : ℝ → ℝ) t‖) ≤ᵐ[volume.restrict (Ioc 0 T)]
      fun t ↦ |(gDiff : ℝ → ℝ) t| * |(wH : ℝ → ℝ) t| := by
    filter_upwards [hgDiff_ae] with t ht
    rw [Real.norm_eq_abs, ht]
    have hsub := nFunction_sub_sub_deriv_abs_le hϕ ((wV : ℝ → ℝ) t) ((wH : ℝ → ℝ) t)
    rwa [← hG_eq] at hsub
  have hint_gDiff : IntegrableOn (fun t ↦ |(gDiff : ℝ → ℝ) t| * |(wH : ℝ → ℝ) t|)
      (Ioc 0 T) volume := by
    have hm := (OrliczSpace.integrable_inner wH gDiff).norm
    change Integrable (fun t ↦ ‖inner ℝ ((wH : ℝ → ℝ) t) ((gDiff : ℝ → ℝ) t)‖)
      (volume.restrict (Ioc 0 T)) at hm
    refine hm.congr ?_
    refine Eventually.of_forall fun t ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, abs_mul]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    hint_gDiff h_ae_bound).trans ?_
  have hh_abs_mem : MemOrlicz (toYoungFunction G) (fun t ↦ |(wH : ℝ → ℝ) t|) (intervalMeasure T) :=
    memOrlicz_iff.2 ⟨(OrliczSpace.stronglyMeasurable wH).norm.aestronglyMeasurable, by
      have hc : eLuxemburgNorm (toYoungFunction G) (fun t ↦ |(wH : ℝ → ℝ) t|)
          (intervalMeasure T) =
          eLuxemburgNorm (toYoungFunction G) wH (intervalMeasure T) :=
        eLuxemburgNorm_congr_nnnorm_ae (Eventually.of_forall fun t ↦ by simp)
      rw [hc]; exact OrliczSpace.eLuxemburgNorm_lt_top wH⟩
  have hg_abs_mem : MemOrlicz (toYoungFunction (nComplement G))
      (fun t ↦ |(gDiff : ℝ → ℝ) t|) (intervalMeasure T) :=
    memOrlicz_iff.2 ⟨(OrliczSpace.stronglyMeasurable gDiff).norm.aestronglyMeasurable, by
      have hc : eLuxemburgNorm (toYoungFunction (nComplement G))
          (fun t ↦ |(gDiff : ℝ → ℝ) t|) (intervalMeasure T) =
          eLuxemburgNorm (toYoungFunction (nComplement G)) gDiff (intervalMeasure T) :=
        eLuxemburgNorm_congr_nnnorm_ae (Eventually.of_forall fun t ↦ by simp)
      rw [hc]; exact OrliczSpace.eLuxemburgNorm_lt_top gDiff⟩
  let absWH := hh_abs_mem.toOrliczSpace (fun t ↦ |(wH : ℝ → ℝ) t|)
  let absGDiff := hg_abs_mem.toOrliczSpace (fun t ↦ |(gDiff : ℝ → ℝ) t|)
  have hnorm_absWH : ‖absWH‖ = ‖wH‖ := by
    dsimp only [absWH]
    have hc := eLuxemburgNorm_congr_nnnorm_ae (Φ := toYoungFunction G) (μ := intervalMeasure T)
      (f := fun t ↦ |(wH : ℝ → ℝ) t|) (g := wH) (Eventually.of_forall fun t ↦ by simp)
    rw [OrliczSpace.norm_toOrliczSpace, OrliczSpace.norm_def, luxemburgNorm_def, luxemburgNorm_def,
      hc]
  have hnorm_absGDiff : ‖absGDiff‖ = ‖gDiff‖ := by
    dsimp only [absGDiff]
    have hc := eLuxemburgNorm_congr_nnnorm_ae (Φ := toYoungFunction (nComplement G))
      (μ := intervalMeasure T) (f := fun t ↦ |(gDiff : ℝ → ℝ) t|) (g := gDiff)
      (Eventually.of_forall fun t ↦ by simp)
    rw [OrliczSpace.norm_toOrliczSpace, OrliczSpace.norm_def, luxemburgNorm_def, luxemburgNorm_def,
      hc]
  have hh_in := OrliczSpace.abs_integral_inner_le absWH absGDiff
  have hint_eq : ∫ t in Ioc 0 T, |(gDiff : ℝ → ℝ) t| * |(wH : ℝ → ℝ) t| =
      ∫ t, inner ℝ ((absWH : ℝ → ℝ) t) ((absGDiff : ℝ → ℝ) t) ∂(intervalMeasure T) := by
    change ∫ t in Ioc 0 T, _ = ∫ t in Ioc 0 T, _
    refine integral_congr_ae ?_
    filter_upwards [OrliczSpace.coeFn_toOrliczSpace hh_abs_mem,
      OrliczSpace.coeFn_toOrliczSpace hg_abs_mem] with t ht1 ht2
    dsimp only [absWH, absGDiff]
    simp only [RCLike.inner_apply, conj_trivial, ht1, ht2]
  have hint_le : ∫ t in Ioc 0 T, |(gDiff : ℝ → ℝ) t| * |(wH : ℝ → ℝ) t| ≤ 2 * ‖gDiff‖ * ‖wH‖ := by
    rw [hint_eq]
    calc ∫ t, inner ℝ ((absWH : ℝ → ℝ) t) ((absGDiff : ℝ → ℝ) t) ∂(intervalMeasure T)
        ≤ |∫ t, inner ℝ ((absWH : ℝ → ℝ) t) ((absGDiff : ℝ → ℝ) t) ∂(intervalMeasure T)| :=
          le_abs_self _
      _ ≤ 2 * ‖absWH‖ * ‖absGDiff‖ := hh_in
      _ = 2 * ‖gDiff‖ * ‖wH‖ := by rw [hnorm_absWH, hnorm_absGDiff]; ring
  have hwH_le : ‖wH‖ ≤ ‖h‖ := by
    dsimp only [wH]; rw [← caputoSemiNorm_def]
    exact (caputoSemiNorm_equiv_norm hα0 hα1 hT G h).1
  calc ∫ t in Ioc 0 T, |(gDiff : ℝ → ℝ) t| * |(wH : ℝ → ℝ) t|
      ≤ 2 * ‖gDiff‖ * ‖wH‖ := hint_le
    _ ≤ 2 * (ε / 8) * ‖h‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hgDiff_norm.le zero_le_two)
          hwH_le (norm_nonneg _) (by positivity)
    _ = (ε / 4) * ‖h‖ := by ring

private lemma potentialOfRHS_taylor_bound {T : ℝ} {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x₀ dx δ : ℝ)
    (hosc : ∀ s ∈ Ioc (0 : ℝ) 1, |a t (x₀ + s * dx) - a t x₀| ≤ δ) :
    |potentialOfRHS a t (x₀ + dx) - potentialOfRHS a t x₀ - a t x₀ * dx| ≤ δ * |dx| := by
  have hcont_t : Continuous (a t) := by
    rw [← continuousOn_univ]
    exact ha.comp (continuousOn_const.prodMk continuousOn_id) fun y _ ↦ ⟨ht, trivial⟩
  have hcont_s : Continuous (fun s : ℝ ↦ a t (x₀ + s * dx) * dx) :=
    (hcont_t.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
      continuous_const
  have hftc_a : potentialOfRHS a t (x₀ + dx) - potentialOfRHS a t x₀ =
      ∫ s in (0 : ℝ)..1, a t (x₀ + s * dx) * dx := by
    have hder : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ potentialOfRHS a t (x₀ + s * dx)) (a t (x₀ + s * dx) * dx) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ ↦ x₀ + s * dx) dx s := by
        simpa using ((hasDerivAt_id s).mul_const dx).const_add x₀
      exact (hasDerivAt_potentialOfRHS ha ht (x₀ + s * dx)).comp s h1
    have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (hcont_s.intervalIntegrable 0 1)
    have heq1 : x₀ + 1 * dx = x₀ + dx := by ring
    have heq0 : x₀ + 0 * dx = x₀ := by ring
    rw [heq1, heq0] at hftc0
    exact hftc0.symm
  have hconst_a : a t x₀ * dx = ∫ _ in (0 : ℝ)..1, a t x₀ * dx := by simp
  rw [hftc_a, hconst_a,
    ← intervalIntegral.integral_sub (hcont_s.intervalIntegrable 0 1) intervalIntegrable_const,
    intervalIntegral.integral_of_le zero_le_one, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hbound_s : ∫ s in Ioc (0 : ℝ) 1, ‖a t (x₀ + s * dx) * dx - a t x₀ * dx‖ ≤
      ∫ _ in Ioc (0 : ℝ) 1, δ * |dx| := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrableOn_const (C := δ * |dx|) (hs := measure_Ioc_lt_top.ne)) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hosc s hs) (abs_nonneg _)
  refine hbound_s.trans ?_
  simp

private lemma hasFDerivAt_energyFunctional_pot_rem {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    (toC : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G →L[ℝ] C(Icc (0 : ℝ) T, ℝ))
    (htoC : toC = caputoZeroToContinuous hα0 hα1 hT G
      (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax) hgMin1 hgMinMax hαg)
    (v u : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) {ε η : ℝ} (hε : 0 < ε)
    (hη : ∀ x ∈ Icc (0 : ℝ) T ×ˢ
      Icc (-(‖toC v‖ + max 0 (supBoundConst α T G gMin * T ^ (α - 1 / gMin)) + 1))
        (‖toC v‖ + max 0 (supBoundConst α T G gMin * T ^ (α - 1 / gMin)) + 1),
      ∀ y ∈ Icc (0 : ℝ) T ×ˢ
        Icc (-(‖toC v‖ + max 0 (supBoundConst α T G gMin * T ^ (α - 1 / gMin)) + 1))
          (‖toC v‖ + max 0 (supBoundConst α T G gMin * T ^ (α - 1 / gMin)) + 1),
        dist x y < η →
          dist (Function.uncurry a x) (Function.uncurry a y) <
            ε / (4 * (T * max 0 (supBoundConst α T G gMin * T ^ (α - 1 / gMin)) + 1)))
    (hu_lt_one : ‖u - v‖ < 1)
    (hu_lt_η : ‖u - v‖ < η / (max 0 (supBoundConst α T G gMin * T ^ (α - 1 / gMin)) + 1)) :
    |(∫ t in Ioc 0 T, potentialOfRHS a t (toC u (projIcc 0 T hT.le t))) -
      (∫ t in Ioc 0 T, potentialOfRHS a t (toC v (projIcc 0 T hT.le t))) -
      (∫ t in Ioc 0 T, a t (toC v (projIcc 0 T hT.le t)) *
        toC (u - v) (projIcc 0 T hT.le t))| ≤
      (ε / 4) * ‖u - v‖ := by
  have hsc := hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax
  let h := u - v
  let repV : C(Icc (0 : ℝ) T, ℝ) := toC v
  let repH : C(Icc (0 : ℝ) T, ℝ) := toC h
  let C_inf : ℝ := max 0 (supBoundConst α T G gMin * T ^ (α - 1 / gMin))
  have hC_inf_nn : 0 ≤ C_inf := le_max_left 0 _
  let M_box : ℝ := ‖repV‖ + C_inf + 1
  have hrepU : toC u = repV + repH := by
    dsimp only [repV, repH, h]
    rw [map_sub, add_sub_cancel]
  have hrepH_norm : ‖repH‖ ≤ C_inf * ‖h‖ := by
    have h1 : ‖repH‖ ≤ supBoundConst α T G gMin * T ^ (α - 1 / gMin) * caputoSemiNorm h.1 := by
      have h0 := norm_caputoZeroContRep_le hα0 hα1 hT G hsc hgMin1 hgMinMax hαg h
      rwa [← caputoZeroToContinuous_apply, ← htoC] at h0
    exact (h1.trans (mul_le_mul_of_nonneg_right (le_max_right 0 _)
      (caputoSemiNorm_nonneg h.1))).trans
      (mul_le_mul_of_nonneg_left (caputoSemiNorm_equiv_norm hα0 hα1 hT G h).1 hC_inf_nn)
  have hcont_pot : ∀ w : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G,
      IntegrableOn (fun t ↦ potentialOfRHS a t (toC w (projIcc 0 T hT.le t)))
        (Ioc 0 T) volume := fun w ↦
    ((continuousOn_potentialOfRHS ha).comp
      (continuousOn_id.prodMk ((toC w).continuous.comp continuous_projIcc).continuousOn)
      fun t ht ↦ ⟨ht, trivial⟩).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_rhs_h : IntegrableOn
      (fun t ↦ a t (repV (projIcc 0 T hT.le t)) * toC h (projIcc 0 T hT.le t))
      (Ioc 0 T) volume := by
    have h0 := integrable_rhs_mul_rep hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha v h
    simp_rw [← caputoZeroToContinuous_apply (hsc := hsc), ← htoC] at h0
    exact h0
  have hsub1 : (∫ t in Ioc 0 T, potentialOfRHS a t (toC u (projIcc 0 T hT.le t))) -
      (∫ t in Ioc 0 T, potentialOfRHS a t (repV (projIcc 0 T hT.le t))) =
      ∫ t in Ioc 0 T, (potentialOfRHS a t (toC u (projIcc 0 T hT.le t)) -
        potentialOfRHS a t (repV (projIcc 0 T hT.le t))) :=
    (integral_sub (hcont_pot u) (hcont_pot v)).symm
  have hsub2 : (∫ t in Ioc 0 T, (potentialOfRHS a t (toC u (projIcc 0 T hT.le t)) -
        potentialOfRHS a t (repV (projIcc 0 T hT.le t)))) -
      (∫ t in Ioc 0 T, a t (repV (projIcc 0 T hT.le t)) * toC h (projIcc 0 T hT.le t)) =
      ∫ t in Ioc 0 T, (potentialOfRHS a t (toC u (projIcc 0 T hT.le t)) -
        potentialOfRHS a t (repV (projIcc 0 T hT.le t)) -
        a t (repV (projIcc 0 T hT.le t)) * toC h (projIcc 0 T hT.le t)) :=
    (integral_sub ((hcont_pot u).sub (hcont_pot v)) hint_rhs_h).symm
  rw [hsub1, hsub2, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt_pot : ∀ t ∈ Ioc 0 T,
      ‖potentialOfRHS a t (toC u (projIcc 0 T hT.le t)) -
          potentialOfRHS a t (repV (projIcc 0 T hT.le t)) -
          a t (repV (projIcc 0 T hT.le t)) * repH (projIcc 0 T hT.le t)‖ ≤
        (ε / (4 * (T * C_inf + 1))) * (C_inf * ‖h‖) := by
    intro t ht
    rw [hrepU, ContinuousMap.add_apply, Real.norm_eq_abs]
    have hx₀_le : |repV (projIcc 0 T hT.le t)| ≤ ‖repV‖ := by
      simpa [Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm repV (projIcc 0 T hT.le t)
    have hdx_le : |repH (projIcc 0 T hT.le t)| ≤ C_inf * ‖h‖ := by
      have h1 : |repH (projIcc 0 T hT.le t)| ≤ ‖repH‖ := by
        simpa [Real.norm_eq_abs] using
          ContinuousMap.norm_coe_le_norm repH (projIcc 0 T hT.le t)
      exact h1.trans hrepH_norm
    have hdx_lt_η : |repH (projIcc 0 T hT.le t)| < η := by
      have h1 : C_inf * ‖h‖ < η := by
        have hmul : C_inf * ‖h‖ ≤ ‖h‖ * (C_inf + 1) := by
          have : C_inf * ‖h‖ ≤ (C_inf + 1) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          linarith [show (C_inf + 1) * ‖h‖ = ‖h‖ * (C_inf + 1) by ring]
        exact hmul.trans_lt ((lt_div_iff₀ (by linarith : 0 < C_inf + 1)).1 hu_lt_η)
      exact hdx_le.trans_lt h1
    have hdx_le_C : |repH (projIcc 0 T hT.le t)| ≤ C_inf :=
      hdx_le.trans (mul_le_of_le_one_right hC_inf_nn hu_lt_one.le)
    refine (potentialOfRHS_taylor_bound ha (Ioc_subset_Icc_self ht) (repV (projIcc 0 T hT.le t))
      (repH (projIcc 0 T hT.le t)) (ε / (4 * (T * C_inf + 1))) fun s hs ↦ ?_).trans
      (mul_le_mul_of_nonneg_left hdx_le (by positivity))
    have hpt1 : (t, repV (projIcc 0 T hT.le t) + s * repH (projIcc 0 T hT.le t)) ∈
        Icc (0 : ℝ) T ×ˢ Icc (-M_box) M_box := by
      refine ⟨Ioc_subset_Icc_self ht, abs_le.1 ?_⟩
      calc |repV (projIcc 0 T hT.le t) + s * repH (projIcc 0 T hT.le t)|
          ≤ |repV (projIcc 0 T hT.le t)| + |s * repH (projIcc 0 T hT.le t)| := abs_add_le _ _
        _ = |repV (projIcc 0 T hT.le t)| + |s| * |repH (projIcc 0 T hT.le t)| := by rw [abs_mul]
        _ ≤ ‖repV‖ + 1 * C_inf := by
            gcongr
            rw [abs_of_pos hs.1]; exact hs.2
        _ ≤ M_box := by dsimp only [M_box]; linarith
    have hpt2 : (t, repV (projIcc 0 T hT.le t)) ∈ Icc (0 : ℝ) T ×ˢ Icc (-M_box) M_box :=
      ⟨Ioc_subset_Icc_self ht, abs_le.1 (hx₀_le.trans (by dsimp only [M_box]; linarith))⟩
    have hdist : dist (t, repV (projIcc 0 T hT.le t) + s * repH (projIcc 0 T hT.le t))
        (t, repV (projIcc 0 T hT.le t)) < η := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
        add_sub_cancel_left, abs_mul]
      have hs_le1 : |s| ≤ 1 := by rw [abs_of_pos hs.1]; exact hs.2
      exact (mul_le_of_le_one_left (abs_nonneg _) hs_le1).trans_lt hdx_lt_η
    dsimp only [C_inf]
    simpa [Real.dist_eq] using (hη _ hpt1 _ hpt2 hdist).le
  have hmono_pot : ∫ t in Ioc 0 T,
        ‖potentialOfRHS a t (toC u (projIcc 0 T hT.le t)) -
            potentialOfRHS a t (repV (projIcc 0 T hT.le t)) -
            a t (repV (projIcc 0 T hT.le t)) * toC h (projIcc 0 T hT.le t)‖ ≤
      ∫ _ in Ioc 0 T, (ε / (4 * (T * C_inf + 1))) * (C_inf * ‖h‖) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrableOn_const (C := (ε / (4 * (T * C_inf + 1))) * (C_inf * ‖h‖))
        (hs := measure_Ioc_lt_top.ne)) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall hpt_pot
  refine hmono_pot.trans ?_
  have hconst_int : (∫ _ in Ioc 0 T, (ε / (4 * (T * C_inf + 1))) * (C_inf * ‖h‖)) =
      T * ((ε / (4 * (T * C_inf + 1))) * (C_inf * ‖h‖)) := by
    rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal hT.le, smul_eq_mul]
  rw [hconst_int]
  have hfrac : (T * C_inf) / (T * C_inf + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  calc T * (ε / (4 * (T * C_inf + 1)) * (C_inf * ‖h‖))
      = (ε / 4) * ((T * C_inf) / (T * C_inf + 1)) * ‖h‖ := by
        field_simp [show T * C_inf + 1 ≠ 0 by positivity]
    _ ≤ (ε / 4) * 1 * ‖h‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac (by positivity))
          (norm_nonneg _)
    _ = (ε / 4) * ‖h‖ := by ring

/-- **Lemma 4.1 (`main.tex` lines 546–596) — Fréchet differentiability of $\mathcal{J}$**:
`energyFunctional` has continuous linear Fréchet derivative `energyFDeriv` at every
$v \in \mathcal{O}_0^{\alpha, G}$. -/
theorem hasFDerivAt_energyFunctional {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    HasFDerivAt
      (energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a)
      (energyFDeriv hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha v) v := by
  have hsc := hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax
  let J := energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a
  let dJ := energyFDeriv hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha v
  let toC := caputoZeroToContinuous hα0 hα1 hT G hsc hgMin1 hgMinMax hαg
  have htoC_eq : ∀ u : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G,
      caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg u = toC u := fun u ↦
    (caputoZeroToContinuous_apply hα0 hα1 hT G hsc hgMin1 hgMinMax hαg u).symm
  rw [hasFDerivAt_iff_tendsto (𝕜 := ℝ), Metric.tendsto_nhds]
  intro ε hε
  let repV : C(Icc (0 : ℝ) T, ℝ) := toC v
  let C_inf : ℝ := max 0 (supBoundConst α T G gMin * T ^ (α - 1 / gMin))
  have hnem_cont := (continuous_derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax).continuousAt
    (x := CaputoOrliczSpace.caputoDeriv v.1)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhds_nhds.1 hnem_cont (ε / 8) (by linarith)
  let M_box : ℝ := ‖repV‖ + C_inf + 1
  have hunif : UniformContinuousOn (Function.uncurry a)
      (Icc (0 : ℝ) T ×ˢ Icc (-M_box) M_box) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (ha.mono (Set.prod_mono_right (subset_univ _)))
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.1 hunif
    (ε / (4 * (T * C_inf + 1))) (by positivity)
  let δ : ℝ := min 1 (min δ₁ (η / (C_inf + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ₁_pos (div_pos hη_pos (by positivity)))
  filter_upwards [Metric.ball_mem_nhds v hδ_pos] with u hu
  rw [Metric.mem_ball, dist_eq_norm] at hu
  let h := u - v
  have hh_lt_one : ‖h‖ < 1 := hu.trans_le (min_le_left _ _)
  have hh_lt_δ₁ : ‖h‖ < δ₁ := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_lt_η : ‖h‖ < η / (C_inf + 1) :=
    hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  simp only [Real.dist_eq, sub_zero, Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (abs_nonneg _))]
  change ‖u - v‖⁻¹ * |J u - J v - dJ (u - v)| < ε
  have hmod_rem := hasFDerivAt_energyFunctional_mod_rem hα0 hα1 hT G hϕ hG_eq hsim hgMin1
    hgMinMax v u hε hδ₁ hh_lt_δ₁
  have hpot_rem := hasFDerivAt_energyFunctional_pot_rem hα0 hα1 hT G hϕ hG_eq hsim hgMin1
    hgMinMax hαg ha toC rfl v u hε hη hh_lt_one hh_lt_η
  have hdJ_val : J u - J v - dJ (u - v) =
      (caputoZeroModular u.1 - caputoZeroModular v.1 -
          ∫ t in Ioc 0 T,
            oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
              (CaputoOrliczSpace.caputoDeriv h.1 : ℝ → ℝ) t) -
        ((∫ t in Ioc 0 T, potentialOfRHS a t (toC u (projIcc 0 T hT.le t))) -
          (∫ t in Ioc 0 T, potentialOfRHS a t (repV (projIcc 0 T hT.le t))) -
          (∫ t in Ioc 0 T, a t (repV (projIcc 0 T hT.le t)) *
            toC h (projIcc 0 T hT.le t))) := by
    dsimp only [J, dJ, h, repV]
    rw [energyFunctional_def, energyFunctional_def, energyFDeriv_apply]
    simp_rw [htoC_eq]
    ring
  rw [hdJ_val]
  have hnum_le :
      |(caputoZeroModular u.1 - caputoZeroModular v.1 -
            ∫ t in Ioc 0 T,
              oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
                (CaputoOrliczSpace.caputoDeriv h.1 : ℝ → ℝ) t) -
          ((∫ t in Ioc 0 T, potentialOfRHS a t (toC u (projIcc 0 T hT.le t))) -
            (∫ t in Ioc 0 T, potentialOfRHS a t (repV (projIcc 0 T hT.le t))) -
            (∫ t in Ioc 0 T, a t (repV (projIcc 0 T hT.le t)) *
              toC h (projIcc 0 T hT.le t)))| ≤ (ε / 2) * ‖h‖ :=
    calc _ ≤ |caputoZeroModular u.1 - caputoZeroModular v.1 -
              ∫ t in Ioc 0 T,
                oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
                  (CaputoOrliczSpace.caputoDeriv h.1 : ℝ → ℝ) t| +
            |(∫ t in Ioc 0 T, potentialOfRHS a t (toC u (projIcc 0 T hT.le t))) -
              (∫ t in Ioc 0 T, potentialOfRHS a t (repV (projIcc 0 T hT.le t))) -
              (∫ t in Ioc 0 T, a t (repV (projIcc 0 T hT.le t)) *
                toC h (projIcc 0 T hT.le t))| := abs_sub _ _
      _ ≤ (ε / 4) * ‖h‖ + (ε / 4) * ‖h‖ := add_le_add hmod_rem hpot_rem
      _ = (ε / 2) * ‖h‖ := by ring
  rcases eq_or_lt_of_le (norm_nonneg (u - v)) with h0 | hpos
  · rw [← h0]; simpa using hε
  · have hmul_le : ‖u - v‖⁻¹ * |_| ≤ ‖u - v‖⁻¹ * ((ε / 2) * ‖h‖) :=
      mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.2 hpos.le)
    have hinv_eq : ‖u - v‖⁻¹ * ((ε / 2) * ‖h‖) = ε / 2 := by
      dsimp only [h]
      rw [mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]
    exact hmul_le.trans_lt (by linarith)

/-- Continuity of `energyFDeriv` in the operator norm (`main.tex` Lemma 4.1). -/
theorem continuous_energyFDeriv {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ)) :
    Continuous (energyFDeriv hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha) := by
  have hsc := hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax
  refine continuous_iff_continuousAt.2 fun v ↦ ?_
  refine (Metric.continuousAt_iff
    (α := CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G)
    (β := CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G →L[ℝ] ℝ)).2 fun ε hε ↦ ?_
  let repV := caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg v
  let C_inf : ℝ := max 0 (supBoundConst α T G gMin * T ^ (α - 1 / gMin))
  have hC_inf_nn : 0 ≤ C_inf := le_max_left 0 _
  have hnem_cont := (continuous_derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax).continuousAt
    (x := CaputoOrliczSpace.caputoDeriv v.1)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhds_nhds.1 hnem_cont (ε / 8) (by linarith)
  let M_box : ℝ := ‖repV‖ + C_inf + 1
  have hunif : UniformContinuousOn (Function.uncurry a)
      (Icc (0 : ℝ) T ×ˢ Icc (-M_box) M_box) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (ha.mono (Set.prod_mono_right (subset_univ _)))
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.1 hunif
    (ε / (4 * (T * C_inf + 1))) (by positivity)
  let δ : ℝ := min 1 (min δ₁ (η / (C_inf + 1)))
  refine ⟨δ, lt_min zero_lt_one (lt_min hδ₁_pos (div_pos hη_pos (by positivity))), fun {u} hu ↦ ?_⟩
  have hu_lt_one : dist u v < 1 := hu.trans_le (min_le_left _ _)
  have hu_lt_δ₁ : dist u v < δ₁ := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu_lt_η : dist u v < η / (C_inf + 1) :=
    hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [dist_eq_norm] at hu_lt_one hu_lt_δ₁ hu_lt_η ⊢
  refine (ContinuousLinearMap.opNorm_le_bound (M := ε / 4 + ε / 4)
      (energyFDeriv hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha u -
        energyFDeriv hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha v)
      (by positivity) fun ψ ↦ ?_).trans_lt (by linarith)
  rw [sub_apply, energyFDeriv_apply, energyFDeriv_apply, Real.norm_eq_abs]
  let gU := derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax (CaputoOrliczSpace.caputoDeriv u.1)
  let gV := derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax (CaputoOrliczSpace.caputoDeriv v.1)
  let repU := caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg u
  let repΨ := caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ψ
  have hgUV_lt : ‖gU - gV‖ < ε / 8 := by
    have hderiv_dist : dist (CaputoOrliczSpace.caputoDeriv u.1)
        (CaputoOrliczSpace.caputoDeriv v.1) < δ₁ := by
      rw [dist_eq_norm, ← CaputoOrliczSpace.caputoDeriv_sub, ← Submodule.coe_sub,
        ← caputoSemiNorm_def]
      exact (caputoSemiNorm_equiv_norm hα0 hα1 hT G (u - v)).1.trans_lt hu_lt_δ₁
    simpa [gU, gV, dist_eq_norm] using hδ₁ hderiv_dist
  have hrepUV_norm : ‖repU - repV‖ ≤ C_inf * ‖u - v‖ := by
    have heq : repU - repV =
        caputoZeroContRep hα0 hα1 hT G hsc hgMin1 hgMinMax hαg (u - v) := by
      simp only [repU, repV, ← caputoZeroToContinuous_apply, map_sub]
    rw [heq]
    have h1 := (norm_caputoZeroContRep_le hα0 hα1 hT G hsc hgMin1 hgMinMax hαg
      (u - v)).trans (mul_le_mul_of_nonneg_right (le_max_right 0 _) (caputoSemiNorm_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_left (caputoSemiNorm_equiv_norm hα0 hα1 hT G (u - v)).1
      hC_inf_nn)
  have hrepΨ_norm : ‖repΨ‖ ≤ C_inf * ‖ψ‖ :=
    ((norm_caputoZeroContRep_le hα0 hα1 hT G hsc hgMin1 hgMinMax hαg ψ).trans
      (mul_le_mul_of_nonneg_right (le_max_right 0 _) (caputoSemiNorm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (caputoSemiNorm_equiv_norm hα0 hα1 hT G ψ).1 hC_inf_nn)
  have ht1 :
      |(∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv u.1 : ℝ → ℝ) t) *
            (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t) -
        (∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
            (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t)| ≤
        (ε / 4) * ‖ψ‖ := by
    rw [← integral_sub (integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax _ _)
      (integrable_deriv_mul_caputoDeriv hϕ hG_eq hsim hgMin1 hgMinMax _ _)]
    have heq : ∫ t in Ioc 0 T,
          (oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv u.1 : ℝ → ℝ) t) *
            (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t -
          oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
            (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t) =
        ∫ t, inner ℝ ((CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t)
          (((gU - gV : OrliczSpace ℝ (nComplement G) (intervalMeasure T)) : ℝ → ℝ) t)
          ∂(intervalMeasure T) := by
      change ∫ t in Ioc 0 T, _ = ∫ t in Ioc 0 T, _
      refine integral_congr_ae ?_
      have h1 : ((gU - gV : OrliczSpace ℝ (nComplement G) (intervalMeasure T)) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioc 0 T)] (gU : ℝ → ℝ) - (gV : ℝ → ℝ) :=
        OrliczSpace.coeFn_sub gU gV
      have h2 : (gU : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)]
          fun t ↦ oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv u.1 : ℝ → ℝ) t) :=
        derivNemytskiiOrlicz_ae_eq hϕ hG_eq hsim hgMin1 hgMinMax (CaputoOrliczSpace.caputoDeriv u.1)
      have h3 : (gV : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)]
          fun t ↦ oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) :=
        derivNemytskiiOrlicz_ae_eq hϕ hG_eq hsim hgMin1 hgMinMax (CaputoOrliczSpace.caputoDeriv v.1)
      filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
      simp only [RCLike.inner_apply, conj_trivial, ht1, Pi.sub_apply, ht2, ht3]
      ring
    rw [heq]
    have hhold := OrliczSpace.abs_integral_inner_le (CaputoOrliczSpace.caputoDeriv ψ.1) (gU - gV)
    have hψ_le : ‖CaputoOrliczSpace.caputoDeriv ψ.1‖ ≤ ‖ψ‖ := by
      rw [← caputoSemiNorm_def]; exact (caputoSemiNorm_equiv_norm hα0 hα1 hT G ψ).1
    calc |∫ t, inner ℝ ((CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t)
            (((gU - gV : OrliczSpace ℝ (nComplement G) (intervalMeasure T)) : ℝ → ℝ) t)
            ∂(intervalMeasure T)|
        ≤ 2 * ‖CaputoOrliczSpace.caputoDeriv ψ.1‖ * ‖gU - gV‖ := hhold
      _ ≤ 2 * ‖ψ‖ * (ε / 8) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hψ_le zero_le_two)
            hgUV_lt.le (norm_nonneg _) (by positivity)
      _ = (ε / 4) * ‖ψ‖ := by ring
  have ht2 :
      |(∫ t in Ioc 0 T, a t (repU (projIcc 0 T hT.le t)) * repΨ (projIcc 0 T hT.le t)) -
        (∫ t in Ioc 0 T, a t (repV (projIcc 0 T hT.le t)) * repΨ (projIcc 0 T hT.le t))| ≤
        (ε / 4) * ‖ψ‖ := by
    rw [← integral_sub
      (integrable_rhs_mul_rep hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha u ψ)
      (integrable_rhs_mul_rep hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha v ψ),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ t ∈ Ioc 0 T,
        ‖a t (repU (projIcc 0 T hT.le t)) * repΨ (projIcc 0 T hT.le t) -
            a t (repV (projIcc 0 T hT.le t)) * repΨ (projIcc 0 T hT.le t)‖ ≤
          (ε / (4 * (T * C_inf + 1))) * (C_inf * ‖ψ‖) := by
      intro t ht
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      have hψ0 : |repΨ (projIcc 0 T hT.le t)| ≤ ‖repΨ‖ := by
        simpa [Real.norm_eq_abs] using
          ContinuousMap.norm_coe_le_norm repΨ (projIcc 0 T hT.le t)
      have hψ_pt : |repΨ (projIcc 0 T hT.le t)| ≤ C_inf * ‖ψ‖ := hψ0.trans hrepΨ_norm
      refine mul_le_mul ?_ hψ_pt (abs_nonneg _) (by positivity)
      have hdiff_le :
          |repU (projIcc 0 T hT.le t) - repV (projIcc 0 T hT.le t)| ≤ C_inf * ‖u - v‖ := by
        have h1 : |(repU - repV) (projIcc 0 T hT.le t)| ≤ ‖repU - repV‖ := by
          simpa [Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm (repU - repV) (projIcc 0 T hT.le t)
        exact h1.trans hrepUV_norm
      have hpt1 : (t, repU (projIcc 0 T hT.le t)) ∈ Icc (0 : ℝ) T ×ˢ Icc (-M_box) M_box := by
        refine ⟨Ioc_subset_Icc_self ht, abs_le.1 ?_⟩
        have hv_le : |repV (projIcc 0 T hT.le t)| ≤ ‖repV‖ := by
          simpa [Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm repV (projIcc 0 T hT.le t)
        have htri : |repU (projIcc 0 T hT.le t)| ≤
            |repU (projIcc 0 T hT.le t) - repV (projIcc 0 T hT.le t)| +
              |repV (projIcc 0 T hT.le t)| := by
          simpa using abs_add_le (repU (projIcc 0 T hT.le t) - repV (projIcc 0 T hT.le t))
            (repV (projIcc 0 T hT.le t))
        have h1 : C_inf * ‖u - v‖ ≤ C_inf := mul_le_of_le_one_right hC_inf_nn hu_lt_one.le
        dsimp only [M_box]; linarith
      have hpt2 : (t, repV (projIcc 0 T hT.le t)) ∈ Icc (0 : ℝ) T ×ˢ Icc (-M_box) M_box := by
        refine ⟨Ioc_subset_Icc_self ht, abs_le.1 ?_⟩
        have hv_le : |repV (projIcc 0 T hT.le t)| ≤ ‖repV‖ := by
          simpa [Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm repV (projIcc 0 T hT.le t)
        dsimp only [M_box]; linarith
      have hdist : dist (t, repU (projIcc 0 T hT.le t)) (t, repV (projIcc 0 T hT.le t)) < η := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
        have h1 : C_inf * ‖u - v‖ < η := by
          have hmul : C_inf * ‖u - v‖ ≤ ‖u - v‖ * (C_inf + 1) := by
            have : C_inf * ‖u - v‖ ≤ (C_inf + 1) * ‖u - v‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            linarith [show (C_inf + 1) * ‖u - v‖ = ‖u - v‖ * (C_inf + 1) by ring]
          exact hmul.trans_lt ((lt_div_iff₀ (by linarith : 0 < C_inf + 1)).1 hu_lt_η)
        exact hdiff_le.trans_lt h1
      simpa [Real.dist_eq] using (hη _ hpt1 _ hpt2 hdist).le
    have hmono_t2 : ∫ t in Ioc 0 T,
          ‖a t (repU (projIcc 0 T hT.le t)) * repΨ (projIcc 0 T hT.le t) -
              a t (repV (projIcc 0 T hT.le t)) * repΨ (projIcc 0 T hT.le t)‖ ≤
        ∫ _ in Ioc 0 T, (ε / (4 * (T * C_inf + 1))) * (C_inf * ‖ψ‖) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrableOn_const (C := (ε / (4 * (T * C_inf + 1))) * (C_inf * ‖ψ‖))
          (hs := measure_Ioc_lt_top.ne)) ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall hpt
    refine hmono_t2.trans ?_
    have hconst_int : (∫ _ in Ioc 0 T, (ε / (4 * (T * C_inf + 1))) * (C_inf * ‖ψ‖)) =
        T * ((ε / (4 * (T * C_inf + 1))) * (C_inf * ‖ψ‖)) := by
      rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
        sub_zero, ENNReal.toReal_ofReal hT.le, smul_eq_mul]
    rw [hconst_int]
    have hfrac : (T * C_inf) / (T * C_inf + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc T * (ε / (4 * (T * C_inf + 1)) * (C_inf * ‖ψ‖))
        = (ε / 4) * ((T * C_inf) / (T * C_inf + 1)) * ‖ψ‖ := by
          field_simp [show T * C_inf + 1 ≠ 0 by positivity]
      _ ≤ (ε / 4) * 1 * ‖ψ‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac (by positivity))
            (norm_nonneg _)
      _ = (ε / 4) * ‖ψ‖ := by ring
  have hrearr :
      ((∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv u.1 : ℝ → ℝ) t) *
            (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t) -
        (∫ t in Ioc 0 T, a t (repU (projIcc 0 T hT.le t)) * repΨ (projIcc 0 T hT.le t))) -
      ((∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
            (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t) -
        (∫ t in Ioc 0 T, a t (repV (projIcc 0 T hT.le t)) * repΨ (projIcc 0 T hT.le t))) =
      ((∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv u.1 : ℝ → ℝ) t) *
            (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t) -
        (∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
            (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t)) -
      ((∫ t in Ioc 0 T, a t (repU (projIcc 0 T hT.le t)) * repΨ (projIcc 0 T hT.le t)) -
        (∫ t in Ioc 0 T, a t (repV (projIcc 0 T hT.le t)) * repΨ (projIcc 0 T hT.le t))) := by ring
  rw [hrearr]
  calc |((∫ t in Ioc 0 T,
            oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv u.1 : ℝ → ℝ) t) *
              (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t) -
          (∫ t in Ioc 0 T,
            oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
              (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t)) -
        ((∫ t in Ioc 0 T, a t (repU (projIcc 0 T hT.le t)) * repΨ (projIcc 0 T hT.le t)) -
          (∫ t in Ioc 0 T, a t (repV (projIcc 0 T hT.le t)) * repΨ (projIcc 0 T hT.le t)))|
      ≤ |(∫ t in Ioc 0 T,
            oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv u.1 : ℝ → ℝ) t) *
              (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t) -
          (∫ t in Ioc 0 T,
            oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
              (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t)| +
        |(∫ t in Ioc 0 T, a t (repU (projIcc 0 T hT.le t)) * repΨ (projIcc 0 T hT.le t)) -
          (∫ t in Ioc 0 T, a t (repV (projIcc 0 T hT.le t)) * repΨ (projIcc 0 T hT.le t))| :=
        abs_sub _ _
    _ ≤ ε / 4 * ‖ψ‖ + ε / 4 * ‖ψ‖ := add_le_add ht1 ht2
    _ = (ε / 4 + ε / 4) * ‖ψ‖ := by ring

/-- **Lemma 4.1 (`main.tex` lines 546–596) — $C^1$ regularity of $\mathcal{J}$**:
`energyFunctional` belongs to $C^1(\mathcal{O}_0^{\alpha, G}, \mathbb{R})$ with
`fderiv ℝ (energyFunctional ...) v = energyFDeriv ... v`. -/
theorem contDiff_one_energyFunctional {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ)) :
    ContDiff ℝ 1 (energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun v ↦ (hasFDerivAt_energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha
    v).differentiableAt, ?_⟩
  have heq : fderiv ℝ (energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a) =
      energyFDeriv hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha := by
    ext v ψ
    exact DFunLike.congr_fun
      (hasFDerivAt_energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha v).fderiv ψ
  rw [heq]
  exact continuous_energyFDeriv hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha

@[simp] theorem fderiv_energyFunctional_apply {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    (v ψ : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    fderiv ℝ (energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a) v ψ =
      (∫ t in Ioc 0 T,
          oddNFunctionDeriv ϕ ((CaputoOrliczSpace.caputoDeriv v.1 : ℝ → ℝ) t) *
            (CaputoOrliczSpace.caputoDeriv ψ.1 : ℝ → ℝ) t) -
        (∫ t in Ioc 0 T,
          a t (caputoZeroContRep hα0 hα1 hT G
              (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax)
              hgMin1 hgMinMax hαg v (projIcc 0 T hT.le t)) *
            caputoZeroContRep hα0 hα1 hT G
              (hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax)
              hgMin1 hgMinMax hαg ψ (projIcc 0 T hT.le t)) := by
  rw [(hasFDerivAt_energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha v).fderiv,
    energyFDeriv_apply]

/-- Critical points of `energyFunctional` are precisely weak solutions to `(\mathcal{P})`
(`main.tex` line 596). -/
theorem isWeakSolution_iff_fderiv_eq_zero {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {ϕ : ℝ → ℝ} (G : ℝ → ℝ) [Fact (IsNFunction G)] (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin) {a : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Icc (0 : ℝ) T ×ˢ univ))
    (v : CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G) :
    IsWeakSolution hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a v ↔
      fderiv ℝ (energyFunctional hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg a) v = 0 := by
  rw [ContinuousLinearMap.ext_iff]
  refine ⟨fun h ψ ↦ ?_, fun h ψ ↦ ?_⟩
  · rw [zero_apply,
      fderiv_energyFunctional_apply hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha v ψ,
      sub_eq_zero]
    exact h ψ
  · have h0 := h ψ
    rw [zero_apply,
      fderiv_energyFunctional_apply hα0 hα1 hT G hϕ hG_eq hsim hgMin1 hgMinMax hαg ha v ψ,
      sub_eq_zero] at h0
    exact h0

end FrechetDifferentiability

end Papers.arxiv_2408_01842
