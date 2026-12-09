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

public import Papers.arxiv_2408_01842.Embeddings
public import Papers.arxiv_2408_01842.DerivNemytskii

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Topology.Sequences

/-!
# Modular Norm Equivalence, Sequential Compactness, and Section 3–4 Errata

Formalizes Section 3 (`sec3`) and Section 4 (`sec4`) errata of Kasmi, Azroul, and Shimi
(`arXiv:2408.01842v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Modular norm `caputoModularNorm`, bi-Lipschitz equivalence with `caputoAddNorm` and `‖·‖`, and
  counterexample to `(3.4) = (3.2)` (`not_caputoModularNorm_eq_caputoAddNorm`).
- Remark 3.1 / Proposition 3.2 errata (`not_isNFunction_exp`,
  `exists_const_caputoOrliczSpace_ne_zero`, `caputoZeroModular_bounds_of_lt_one'`).
- Proposition 3.3 counterexample (`not_prop33_modular_exponent_bound`), `1 < α * gMin` necessity
  (`exists_memOrlicz_rlIntegralLeft_unbounded_of_mul_lt_one`), and sequential compactness
  (`exists_subseq_tendsto_continuous_of_bdd`).
- Section 2.1 / Section 4 right-continuous density counterexamples
  (`not_continuous_jump_nemytskii`, `not_differentiableAt_jump_modular`).

## Source correspondence
- `main.tex` (`sec2` lines 100–107; `sec3` lines 265–520; `sec4`
  lines 546–600).

## Formalization notes
- `main.tex:281`: `G(x) = e^x` is not an $N$-function (`not_isNFunction_exp`); Remark 3.1
  constants lie in `CaputoOrliczSpace` with weak Caputo derivative `0`
  (`exists_const_caputoOrliczSpace_ne_zero`) and outside `CaputoOrliczZeroSpace` when nonzero.
- `main.tex:293-295`: `(3.4)` is bi-Lipschitz equivalent to `(3.2)`, not equal.
- `main.tex:414-437`: Proposition 3.3 fails when $T^\alpha > \Gamma(\alpha + 1)$.
- `main.tex:100-107, 546-600`: Section 2.1 requires only increasing right-continuous $g$, whereas
  Section 4 (`continuous_derivNemytskiiOrlicz` and Lemma 4.1 $\mathcal{J} \in C^1$) requires
  continuous $g$ (`IsNFunctionDensity ϕ` enforces `ContinuousOn ϕ (Ioi 0)`). For the jump density
  $g(s) = s$ on $[0, 1)$ and $g(s) = 2s^3$ on $[1, \infty)$ satisfying `(2.3)`, `(2.7)`, `(2.8)`,
  Nemytskii continuity `L^G → L^{\overline{G}}` and Fréchet differentiability of the Orlicz
  modular both fail (`not_continuous_jump_nemytskii`, `not_differentiableAt_jump_modular`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_01842

section ModularNormEquivalence

/-- Nonnegativity of `caputoModular v`. -/
theorem caputoModular_nonneg {α T : ℝ} {G : ℝ → ℝ} [hG : Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) : 0 ≤ caputoModular v :=
  (caputoModular_def v).symm ▸ integral_nonneg fun _ ↦
    add_nonneg (hG.out.nonneg _) (hG.out.nonneg _)

/-- The full convex modular norm `inf {γ > 0 : caputoModular (γ⁻¹ • v) ≤ 1}` on
`CaputoOrliczSpace α T G`. -/
noncomputable def caputoModularNorm {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) : ℝ :=
  sInf {γ : ℝ | 0 < γ ∧ caputoModular (γ⁻¹ • v) ≤ 1}

/-- Definitional unfolding of `caputoModularNorm`. -/
theorem caputoModularNorm_def {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (v : CaputoOrliczSpace α T G) :
    caputoModularNorm v = sInf {γ : ℝ | 0 < γ ∧ caputoModular (γ⁻¹ • v) ≤ 1} := by
  rw [caputoModularNorm]

private lemma ae_Ioc_of_ae_intervalMeasure {T : ℝ} {p : ℝ → Prop}
    (h : ∀ᵐ x ∂(intervalMeasure T), p x) : ∀ᵐ x ∂(volume.restrict (Ioc 0 T)), p x :=
  intervalMeasure_def T ▸ h

private lemma integrableOn_nFunction_div {T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (hΔ2 : SatisfiesDelta2 (toYoungFunction G)) (w : OrliczSpace ℝ G (intervalMeasure T))
    {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun x ↦ G (|(w : ℝ → ℝ) x| / γ)) (Ioc 0 T) volume := by
  have hint : IntegrableOn (fun x ↦ G ‖((γ⁻¹ • w : OrliczSpace ℝ G (intervalMeasure T)) :
      ℝ → ℝ) x‖) (Ioc 0 T) volume := by
    rw [IntegrableOn, ← intervalMeasure_def T]; exact integrable_nFunction_of_orlicz hΔ2 (γ⁻¹ • w)
  refine hint.congr ((ae_Ioc_of_ae_intervalMeasure (OrliczSpace.coeFn_smul γ⁻¹ w)).mono
    fun x hx ↦ ?_)
  dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.2 hγ), mul_comm, ← div_eq_mul_inv]

private lemma orlicz_norm_le_iff_integral_nFunction_div_le_one {T : ℝ} {G : ℝ → ℝ}
    [hG : Fact (IsNFunction G)] (hΔ2 : SatisfiesDelta2 (toYoungFunction G))
    (w : OrliczSpace ℝ G (intervalMeasure T)) {γ : ℝ} (hγ : 0 < γ) :
    ‖w‖ ≤ γ ↔ ∫ x in Ioc 0 T, G (|(w : ℝ → ℝ) x| / γ) ≤ 1 := by
  let γnn : ℝ≥0 := ⟨γ, hγ.le⟩
  have hnorm_iff : ‖w‖ ≤ γ ↔ eLuxemburgNorm (toYoungFunction G) w (intervalMeasure T) ≤ γnn := by
    rw [OrliczSpace.norm_def, luxemburgNorm_def]
    have h := ENNReal.toReal_le_toReal (OrliczSpace.eLuxemburgNorm_ne_top w)
      (ENNReal.coe_ne_top (r := γnn))
    rwa [ENNReal.coe_toReal] at h
  rw [hnorm_iff, eLuxemburgNorm_le_coe_iff hG.out.isYoungFunction
    (OrliczSpace.aestronglyMeasurable w) (show (0 : ℝ≥0) < γnn from hγ)]
  have hcongr : (fun x ↦ toYoungFunction G (‖(w : ℝ → ℝ) x‖₊ / γnn)) =
      fun x ↦ ENNReal.ofReal (G (|(w : ℝ → ℝ) x| / γ)) := by
    ext x; rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs]; rfl
  have hl_eq : ∫⁻ x, ENNReal.ofReal (G (|(w : ℝ → ℝ) x| / γ)) ∂(intervalMeasure T) =
      ENNReal.ofReal (∫ x in Ioc 0 T, G (|(w : ℝ → ℝ) x| / γ)) := by
    rw [congrArg (fun μ ↦ ∫⁻ x, ENNReal.ofReal (G (|(w : ℝ → ℝ) x| / γ)) ∂μ)
        (intervalMeasure_def T),
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_nFunction_div hΔ2 w hγ)
        (Eventually.of_forall fun _ ↦ hG.out.nonneg _)]
  rw [hcongr, hl_eq, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one]

private lemma caputoModular_smul_inv {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (hΔ2 : SatisfiesDelta2 (toYoungFunction G)) (v : CaputoOrliczSpace α T G)
    {γ : ℝ} (hγ : 0 < γ) :
    caputoModular (γ⁻¹ • v) =
      (∫ x in Ioc 0 T, G (|(CaputoOrliczSpace.val v : ℝ → ℝ) x| / γ)) +
        (∫ x in Ioc 0 T, G (|(CaputoOrliczSpace.caputoDeriv v : ℝ → ℝ) x| / γ)) := by
  let val := CaputoOrliczSpace.val v; let cd := CaputoOrliczSpace.caputoDeriv v
  rw [caputoModular_def, CaputoOrliczSpace.val_smul, CaputoOrliczSpace.caputoDeriv_smul]
  have hae : (fun x ↦ G |((γ⁻¹ • val : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) x| +
      G |((γ⁻¹ • cd : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) x|) =ᵐ[
      volume.restrict (Ioc 0 T)]
      fun x ↦ G (|(val : ℝ → ℝ) x| / γ) + G (|(cd : ℝ → ℝ) x| / γ) := by
    filter_upwards [ae_Ioc_of_ae_intervalMeasure (OrliczSpace.coeFn_smul γ⁻¹ val),
      ae_Ioc_of_ae_intervalMeasure (OrliczSpace.coeFn_smul γ⁻¹ cd)] with x hx1 hx2
    rw [hx1, hx2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
      abs_of_pos (inv_pos.2 hγ), mul_comm γ⁻¹, mul_comm γ⁻¹, ← div_eq_mul_inv, ← div_eq_mul_inv]
  rw [integral_congr_ae hae, integral_add (integrableOn_nFunction_div hΔ2 _ hγ)
    (integrableOn_nFunction_div hΔ2 _ hγ)]

private lemma integral_nFunction_div_sum_le {T : ℝ} {G : ℝ → ℝ} [hG : Fact (IsNFunction G)]
    (hΔ2 : SatisfiesDelta2 (toYoungFunction G)) (w : OrliczSpace ℝ G (intervalMeasure T))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : ‖w‖ ≤ a) :
    ∫ x in Ioc 0 T, G (|(w : ℝ → ℝ) x| / (a + b)) ≤ a / (a + b) := by
  have hab : 0 < a + b := add_pos ha hb
  have hconv : ∀ x, G (|(w : ℝ → ℝ) x| / (a + b)) ≤ (a / (a + b)) * G (|(w : ℝ → ℝ) x| / a) :=
    fun x ↦ by
      have hsplit : |(w : ℝ → ℝ) x| / (a + b) =
          (a / (a + b)) * (|(w : ℝ → ℝ) x| / a) + (b / (a + b)) * 0 := by
        field_simp [ha.ne', hab.ne']; ring
      have hc := hG.out.convexOn.2 (mem_univ (|(w : ℝ → ℝ) x| / a)) (mem_univ (0 : ℝ))
        (div_nonneg ha.le hab.le) (div_nonneg hb.le hab.le) (by field_simp [hab.ne'])
      simp only [smul_eq_mul, hG.out.map_zero] at hc; rw [← hsplit] at hc; linarith
  have hm := integral_mono (integrableOn_nFunction_div hΔ2 w hab)
    ((integrableOn_nFunction_div hΔ2 w ha).const_mul _) hconv
  rw [integral_const_mul] at hm
  exact hm.trans ((mul_le_mul_of_nonneg_left ((orlicz_norm_le_iff_integral_nFunction_div_le_one
    hΔ2 w ha).1 hw) (div_nonneg ha.le hab.le)).trans_eq (mul_one _))

private lemma caputoModular_add_le_one {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (hΔ2 : SatisfiesDelta2 (toYoungFunction G)) (v : CaputoOrliczSpace α T G)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hv₁ : ‖CaputoOrliczSpace.val v‖ ≤ γ₁) (hv₂ : ‖CaputoOrliczSpace.caputoDeriv v‖ ≤ γ₂) :
    caputoModular ((γ₁ + γ₂)⁻¹ • v) ≤ 1 := by
  have hγ : 0 < γ₁ + γ₂ := add_pos hγ₁ hγ₂
  rw [caputoModular_smul_inv hΔ2 v hγ]
  have h1 := integral_nFunction_div_sum_le hΔ2 (CaputoOrliczSpace.val v) hγ₁ hγ₂ hv₁
  have h2 := integral_nFunction_div_sum_le hΔ2 (CaputoOrliczSpace.caputoDeriv v) hγ₂ hγ₁ hv₂
  rw [add_comm γ₂ γ₁] at h2
  linarith [show γ₁ / (γ₁ + γ₂) + γ₂ / (γ₁ + γ₂) = 1 by field_simp [hγ.ne']]

/-- **Bi-Lipschitz equivalence between `caputoModularNorm` and `caputoAddNorm`**: under global
$\Delta_2$, `(1 / 2) * caputoAddNorm v ≤ caputoModularNorm v ≤ caputoAddNorm v`. -/
theorem caputoModularNorm_equiv_caputoAddNorm {α T : ℝ} {G : ℝ → ℝ} [hG : Fact (IsNFunction G)]
    (hΔ2 : SatisfiesDelta2 (toYoungFunction G)) (v : CaputoOrliczSpace α T G) :
    (1 / 2 : ℝ) * caputoAddNorm v ≤ caputoModularNorm v ∧
      caputoModularNorm v ≤ caputoAddNorm v := by
  let val := CaputoOrliczSpace.val v; let cd := CaputoOrliczSpace.caputoDeriv v
  let S : Set ℝ := {γ : ℝ | 0 < γ ∧ caputoModular (γ⁻¹ • v) ≤ 1}
  have hS_ne : S.Nonempty := ⟨(‖val‖ + 1) + (‖cd‖ + 1), by positivity,
    caputoModular_add_le_one hΔ2 v (by positivity) (by positivity) (by linarith) (by linarith)⟩
  rw [caputoModularNorm_def]
  refine ⟨le_csInf hS_ne fun γ hγ ↦ ?_, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  · have hmod := hγ.2; rw [caputoModular_smul_inv hΔ2 v hγ.1] at hmod
    let hnn (w : OrliczSpace ℝ G (intervalMeasure T)) :
        0 ≤ ∫ x in Ioc 0 T, G (|(w : ℝ → ℝ) x| / γ) := integral_nonneg fun _ ↦ hG.out.nonneg _
    have hv1 := (orlicz_norm_le_iff_integral_nFunction_div_le_one hΔ2 val hγ.1).2
      (by linarith [hnn cd])
    have hv2 := (orlicz_norm_le_iff_integral_nFunction_div_le_one hΔ2 cd hγ.1).2
      (by linarith [hnn val])
    rw [caputoAddNorm_def]; linarith
  · have hle := csInf_le (⟨0, fun _ h ↦ h.1.le⟩ : BddBelow S)
      (⟨by positivity, caputoModular_add_le_one hΔ2 v (by positivity : 0 < ‖val‖ + ε / 2)
        (by positivity : 0 < ‖cd‖ + ε / 2) (by linarith) (by linarith)⟩ :
        (‖val‖ + ε / 2) + (‖cd‖ + ε / 2) ∈ S)
    rw [caputoAddNorm_def]; linarith

/-- **Bi-Lipschitz equivalence between `caputoModularNorm` and the ambient $\ell^2$ norm**: under
global $\Delta_2$, `(1 / 2) * ‖v‖ ≤ caputoModularNorm v ≤ √2 * ‖v‖`. -/
theorem caputoModularNorm_equiv_norm {α T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (hΔ2 : SatisfiesDelta2 (toYoungFunction G)) (v : CaputoOrliczSpace α T G) :
    (1 / 2 : ℝ) * ‖v‖ ≤ caputoModularNorm v ∧ caputoModularNorm v ≤ Real.sqrt 2 * ‖v‖ :=
  let heq := caputoModularNorm_equiv_caputoAddNorm hΔ2 v
  ⟨by linarith [heq.1, norm_le_caputoAddNorm v],
    heq.2.trans (caputoAddNorm_le_sqrt_two_mul_norm v)⟩

private noncomputable def quadNFunction : ℝ → ℝ := fun t : ℝ ↦ |t| ^ (2 : ℝ) / 2

private lemma isNFunction_quadNFunction : IsNFunction quadNFunction :=
  isNFunction_rpow_div one_lt_two

private lemma quadNFunction_apply (t : ℝ) : quadNFunction t = t ^ 2 / 2 := by
  dsimp [quadNFunction]; rw [Real.rpow_two, sq_abs]

private lemma satisfiesDelta2_quadNFunction :
    SatisfiesDelta2 (toYoungFunction quadNFunction) := by
  rw [satisfiesDelta2_toYoungFunction_iff isNFunction_quadNFunction]
  exact ⟨4, by norm_num, fun t ↦ by simp only [quadNFunction_apply]; ring_nf; exact le_rfl⟩

private lemma convexOn_quadNFunction_sqrt :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun s : ℝ ↦ quadNFunction (Real.sqrt s)) := by
  have heq : EqOn (fun s : ℝ ↦ quadNFunction (Real.sqrt s)) (fun s : ℝ ↦ s / 2) (Ici (0 : ℝ)) :=
    fun s hs ↦ by dsimp only; rw [quadNFunction_apply, Real.sq_sqrt hs]
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [heq hx, heq hy, heq (convex_Ici (0 : ℝ) hx hy ha hb hab)]; simp only [smul_eq_mul]; linarith

private lemma orlicz_norm_sq_eq_quad {T : ℝ} {G : ℝ → ℝ} [Fact (IsNFunction G)]
    (hG : G = quadNFunction) (w : OrliczSpace ℝ G (intervalMeasure T)) :
    ‖w‖ ^ 2 = ∫ x in Ioc 0 T, quadNFunction |(w : ℝ → ℝ) x| := by
  subst hG; set I : ℝ := ∫ x in Ioc 0 T, quadNFunction |(w : ℝ → ℝ) x|
  have hiff : ∀ γ : ℝ, 0 < γ → (‖w‖ ≤ γ ↔ Real.sqrt I ≤ γ) := fun γ hγ ↦ by
    rw [orlicz_norm_le_iff_integral_nFunction_div_le_one satisfiesDelta2_quadNFunction w hγ]
    have hsc : (fun x ↦ quadNFunction (|(w : ℝ → ℝ) x| / γ)) =
        fun x ↦ (γ ^ 2)⁻¹ * quadNFunction |(w : ℝ → ℝ) x| := by
      ext x; simp only [quadNFunction_apply]; field_simp [hγ.ne']
    rw [hsc, integral_const_mul, ← div_eq_inv_mul, div_le_one (sq_pos_of_pos hγ)]
    exact ⟨fun h ↦ Real.sqrt_le_iff.2 ⟨hγ.le, h⟩, fun h ↦ (Real.sqrt_le_iff.1 h).2⟩
  rw [le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ (hiff _ (by positivity)).2 (by linarith))
    (le_of_forall_pos_le_add fun ε hε ↦ (hiff _ (by positivity)).1 (by linarith)),
    Real.sq_sqrt (integral_nonneg fun _ ↦ isNFunction_quadNFunction.nonneg _)]

/-- Concrete witness on `CaputoOrliczZeroSpace (1 / 2) 1` with `G(t) = t^2 / 2` where
`caputoModularNorm` is strictly smaller than `caputoAddNorm`. -/
theorem exists_caputoModularNorm_lt_caputoAddNorm :
    ∃ (G : ℝ → ℝ) (hG : Fact (IsNFunction G)),
      SatisfiesDelta2 (toYoungFunction G) ∧
        ConvexOn ℝ (Ici (0 : ℝ)) (fun s : ℝ ↦ G (Real.sqrt s)) ∧
        ∃ v : CaputoOrliczZeroSpace (1 / 2 : ℝ) 1
            (hα0 := by norm_num) (hα1 := by norm_num) (by norm_num) G,
          @caputoModularNorm (1 / 2) 1 G hG v.1 < @caputoAddNorm (1 / 2) 1 G hG v.1 := by
  have hF : Fact (IsNFunction quadNFunction) := ⟨isNFunction_quadNFunction⟩
  refine ⟨quadNFunction, hF, satisfiesDelta2_quadNFunction, convexOn_quadNFunction_sqrt, ?_⟩
  obtain ⟨v, hv_ne0⟩ := @exists_ne _ (nontrivial_caputoOrliczZeroSpace
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) quadNFunction) 0
  have hder_pos : 0 < ‖CaputoOrliczSpace.caputoDeriv v.1‖ := lt_of_le_of_ne (norm_nonneg _)
    (Ne.symm fun h0 ↦ hv_ne0 (caputoZero_eq_zero_of_caputoSemiNorm_eq_zero (by norm_num)
      (by norm_num) (by norm_num) quadNFunction (by rw [caputoSemiNorm_def, h0])))
  have hval_pos : 0 < ‖CaputoOrliczSpace.val v.1‖ := lt_of_le_of_ne (norm_nonneg _)
    (Ne.symm fun h0 ↦ by
      have hw := CaputoOrliczZeroSpace.hasWeakCaputoDerivWithInit_zero v
      rw [norm_eq_zero.1 h0] at hw
      have hz := HasWeakCaputoDerivWithInit.unique hw HasWeakCaputoDerivWithInit.zero
      rw [hz, norm_zero] at hder_pos; exact lt_irrefl 0 hder_pos)
  have hmod_eq : ∀ γ : ℝ, 0 < γ → caputoModular (γ⁻¹ • v.1) = ‖v.1‖ ^ 2 / γ ^ 2 := fun γ hγ ↦ by
    rw [caputoModular_smul_inv satisfiesDelta2_quadNFunction v.1 hγ]
    have hsc : ∀ w : OrliczSpace ℝ quadNFunction (intervalMeasure 1),
        (fun x ↦ quadNFunction (|(w : ℝ → ℝ) x| / γ)) =
          fun x ↦ (γ ^ 2)⁻¹ * quadNFunction |(w : ℝ → ℝ) x| := fun w ↦ by
      ext x; simp only [quadNFunction_apply]; field_simp [hγ.ne']
    rw [hsc _, hsc _, integral_const_mul, integral_const_mul,
      ← orlicz_norm_sq_eq_quad rfl (CaputoOrliczSpace.val v.1),
      ← orlicz_norm_sq_eq_quad rfl (CaputoOrliczSpace.caputoDeriv v.1),
      ← mul_add, ← CaputoOrliczSpace.norm_sq_eq v.1, inv_mul_eq_div]
  have hmod_le : caputoModularNorm v.1 ≤ ‖v.1‖ := by
    rw [caputoModularNorm_def]
    refine le_of_forall_pos_le_add fun ε hε ↦ csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨by positivity, ?_⟩
    rw [hmod_eq _ (by positivity), div_le_one (sq_pos_of_pos (by positivity))]
    nlinarith [norm_nonneg v.1]
  refine ⟨v, lt_of_le_of_lt hmod_le ?_⟩; rw [caputoAddNorm_def]
  nlinarith [norm_nonneg v.1, norm_nonneg (CaputoOrliczSpace.val v.1),
    norm_nonneg (CaputoOrliczSpace.caputoDeriv v.1),
    CaputoOrliczSpace.norm_sq_eq v.1, mul_pos hval_pos hder_pos]

/-- Disproof of literal equality between the modular norm `caputoModularNorm` and the sum norm
`caputoAddNorm`, even under global $\Delta_2$ and convexity of `s ↦ G (Real.sqrt s)`. -/
theorem not_caputoModularNorm_eq_caputoAddNorm :
    ¬ (∀ (α T : ℝ), 0 < α → α < 1 → 0 < T → ∀ (G : ℝ → ℝ) [Fact (IsNFunction G)],
      SatisfiesDelta2 (toYoungFunction G) →
      ConvexOn ℝ (Ici (0 : ℝ)) (fun s : ℝ ↦ G (Real.sqrt s)) →
      ∀ (v : CaputoOrliczSpace α T G), caputoModularNorm v = caputoAddNorm v) := by
  intro H; obtain ⟨G, _, hΔ2, hconv, v, hlt⟩ := exists_caputoModularNorm_lt_caputoAddNorm
  exact hlt.ne (H (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) G hΔ2 hconv v.1)

end ModularNormEquivalence

section Remark31AndProp32Errata

/-- `Real.exp` is not an $N$-function since `Real.exp 0 = 1 ≠ 0`. -/
theorem not_isNFunction_exp : ¬ IsNFunction Real.exp := fun h ↦
  one_ne_zero (Real.exp_zero.symm.trans h.map_zero)

/-- For `0 < α < 1`, `0 < T`, and `C ≠ 0`, the constant element `caputoOrliczConst α T G C` does
not lie in `CaputoOrliczZeroSpace α T hT G`, since its initial trace is `C ≠ 0`. -/
theorem caputoOrliczConst_notMem_caputoOrliczZeroSpace {α T C : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hC : C ≠ 0) (G : ℝ → ℝ) [Fact (IsNFunction G)] :
    caputoOrliczConst α T G C ∉
      CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G := by
  intro hmem
  have ht0 := caputoInitTrace_caputoZeroSpace_eq_zero hα0 hα1 hT G
    ⟨caputoOrliczConst α T G C, hmem⟩
  have htc : caputoInitTrace hα0 hα1 hT G (caputoOrliczConst α T G C).1 = C :=
    caputoInitTrace_eq_of_hasWeakCaputoDerivWithInit hα0 hα1 hT G
      (by
        have h := caputoOrliczConst_hasWeakCaputoDerivWithInit (T := T) hα0 hα1 G C
        rwa [CaputoOrliczSpace.val_def, CaputoOrliczSpace.caputoDeriv_def] at h)
  exact hC (htc.symm.trans ht0)

/-- For `0 < α < 1`, `0 < T`, and `C ≠ 0`, `caputoOrliczConst α T G C ≠ 0`. -/
theorem caputoOrliczConst_ne_zero {α T C : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (hC : C ≠ 0) (G : ℝ → ℝ) [Fact (IsNFunction G)] :
    caputoOrliczConst α T G C ≠ 0 := fun h0 ↦
  caputoOrliczConst_notMem_caputoOrliczZeroSpace hα0 hα1 hT hC G (h0 ▸ Submodule.zero_mem _)

/-- **Remark 3.1 of `main.tex` for arbitrary constant functions**: for any genuine $N$-function
`G`, `0 < α < 1`, `0 < T`, and `C ≠ 0`, the constant function `C` yields a nonzero element
`v ∈ CaputoOrliczSpace α T G` with weak Caputo derivative `0` (and lying outside the zero-trace
subspace `CaputoOrliczZeroSpace`). -/
theorem exists_const_caputoOrliczSpace_ne_zero {α T C : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (hC : C ≠ 0) (G : ℝ → ℝ) [Fact (IsNFunction G)] :
    ∃ v : CaputoOrliczSpace α T G, v ≠ 0 ∧
      (CaputoOrliczSpace.val v : ℝ → ℝ) =ᵐ[intervalMeasure T] (fun _ ↦ C) ∧
      CaputoOrliczSpace.caputoDeriv v = 0 ∧
      HasWeakCaputoDeriv α T (CaputoOrliczSpace.val v) 0 ∧
      v ∉ CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G :=
  ⟨caputoOrliczConst α T G C,
    caputoOrliczConst_ne_zero hα0 hα1 hT hC G,
    caputoOrliczConst_val_ae_eq hα0 hα1 G C,
    caputoOrliczConst_caputoDeriv α T G C,
    hasWeakCaputoDeriv_iff.2 ⟨C, by
      simpa only [caputoOrliczConst_caputoDeriv] using
        caputoOrliczConst_hasWeakCaputoDerivWithInit (T := T) hα0 hα1 G C⟩,
    caputoOrliczConst_notMem_caputoOrliczZeroSpace hα0 hα1 hT hC G⟩

/-- Two-sided modular-seminorm bounds for `caputoSemiNorm v < 1` without requiring strict
positivity `0 < caputoSemiNorm v`. -/
theorem caputoZeroModular_bounds_of_lt_one' {α T gMin gMax : ℝ}
    {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ) [Fact (IsNFunction (nFunctionOfDensity ϕ))]
    (hg_min : 1 < gMin) (hg_le : gMin ≤ gMax)
    (hsim : HasSimonenkoBounds ϕ (nFunctionOfDensity ϕ) gMin gMax)
    (v : CaputoOrliczSpace α T (nFunctionOfDensity ϕ)) (hv1 : caputoSemiNorm v < 1) :
    (caputoSemiNorm v) ^ gMax ≤ caputoZeroModular v ∧
      caputoZeroModular v ≤ (caputoSemiNorm v) ^ gMin := by
  rcases eq_or_lt_of_le (caputoSemiNorm_nonneg v) with hv0 | hv0
  · rw [← hv0, Real.zero_rpow (by linarith : gMax ≠ 0), Real.zero_rpow (by linarith : gMin ≠ 0)]
    have hder0 : CaputoOrliczSpace.caputoDeriv v = 0 := by
      rw [← norm_eq_zero, ← caputoSemiNorm_def, ← hv0]
    have hae : (fun x ↦ nFunctionOfDensity ϕ |(CaputoOrliczSpace.caputoDeriv v : ℝ → ℝ) x|) =ᵐ[
        volume.restrict (Ioc 0 T)] fun _ ↦ (0 : ℝ) := hder0 ▸
      (ae_Ioc_of_ae_intervalMeasure OrliczSpace.coeFn_zero).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.zero_apply, abs_zero, nFunctionOfDensity_zero]
    rw [caputoZeroModular_def, integral_congr_ae hae, integral_zero]; exact ⟨le_rfl, le_rfl⟩
  · exact caputoZeroModular_bounds_of_lt_one hg_min hg_le
      (hϕ.hasScalingBounds (by linarith) hg_le hsim) v hv1

end Remark31AndProp32Errata

section QuadraticDensityCounterexamples

private noncomputable def quadDensity (a b c : ℝ) (s : ℝ) : ℝ := a + b * s + c * s ^ 2

private lemma isNFunctionDensity_quadDensity {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) :
    IsNFunctionDensity (quadDensity a b c) := by
  have hqc : Continuous (quadDensity a b c) := (continuous_const.add (continuous_const.mul
    continuous_id)).add (continuous_const.mul (continuous_id.pow 2))
  refine isNFunctionDensity_iff.2 ⟨hqc.continuousOn,
    fun t ht ↦ by dsimp [quadDensity]; nlinarith [ht], fun x hx y _ hxy ↦ ?_, ?_, ?_⟩
  · have hx0 : 0 < x := mem_Ioi.1 hx
    have h2 : x ^ 2 ≤ y ^ 2 := by nlinarith
    have h3 : x ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hx0.le hxy 3
    dsimp [quadDensity]; nlinarith
  · have hcont : Continuous (fun t : ℝ ↦ t * quadDensity a b c t) := continuous_id.mul hqc
    simpa [quadDensity] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · exact tendsto_atTop_mono' atTop ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ by
      have h1 : b ≤ a + b * t + c * t ^ 2 := by nlinarith [sq_nonneg t]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ t)
      dsimp [quadDensity]; linarith) (tendsto_id.const_mul_atTop hb)

private lemma nFunctionOfDensity_quadDensity (a b c t : ℝ) :
    nFunctionOfDensity (quadDensity a b c) t =
      a * |t| ^ 2 / 2 + b * |t| ^ 3 / 3 + c * |t| ^ 4 / 4 := by
  rw [nFunctionOfDensity_def]
  have heq : (fun s : ℝ ↦ s * quadDensity a b c s) =
      fun s ↦ a * s ^ 1 + (b * s ^ 2 + c * s ^ 3) := by ext s; dsimp [quadDensity]; ring
  rw [heq, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num; ring

private lemma convexOn_quadDensity_sqrt {a b c : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ConvexOn ℝ (Ici (0 : ℝ))
      (fun s : ℝ ↦ nFunctionOfDensity (quadDensity a b c) (Real.sqrt s)) := by
  have heq : ∀ s ∈ Ici (0 : ℝ), nFunctionOfDensity (quadDensity a b c) (Real.sqrt s) =
      (a / 2) * s + ((b / 3) * s ^ (3 / 2 : ℝ) + (c / 4) * s ^ 2) := fun s hs ↦ by
    rw [nFunctionOfDensity_quadDensity, abs_of_nonneg (Real.sqrt_nonneg s),
      show (Real.sqrt s) ^ 4 = ((Real.sqrt s) ^ 2) ^ 2 by ring, Real.sq_sqrt hs,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hs]; norm_num; ring
  have h1 : ConvexOn ℝ (Ici (0 : ℝ)) (fun s : ℝ ↦ (a / 2) * s) :=
    ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  have hconv := h1.add (((convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)).smul
    (by positivity : 0 ≤ b / 3)).add ((convexOn_pow 2).smul (by positivity : 0 ≤ c / 4)))
  refine ⟨convex_Ici 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hmem : u * x + v * y ∈ Ici (0 : ℝ) := convex_Ici (0 : ℝ) hx hy hu hv huv
  have h2 := hconv.2 hx hy hu hv huv; simp only [Pi.add_apply, smul_eq_mul] at h2 ⊢
  rwa [← heq x hx, ← heq y hy, ← heq _ hmem] at h2

private lemma hasSimonenkoBounds_prop33 :
    HasSimonenkoBounds (quadDensity 0 1 1) (nFunctionOfDensity (quadDensity 0 1 1)) 3 4 := by
  rw [hasSimonenkoBounds_iff]; intro t ht
  rw [nFunctionOfDensity_quadDensity, abs_of_pos ht]; dsimp [quadDensity]
  split_ands <;> nlinarith [sq_nonneg t, pow_pos ht 3]

private lemma hasSimonenkoBounds_prop34 :
    HasSimonenkoBounds (quadDensity 1 1 0) (nFunctionOfDensity (quadDensity 1 1 0)) 2 3 := by
  rw [hasSimonenkoBounds_iff]; intro t ht
  rw [nFunctionOfDensity_quadDensity, abs_of_pos ht]; dsimp [quadDensity]
  split_ands <;> nlinarith [sq_nonneg t]

/-- Explicit counterexample witness to the nonlinear modular-exponent norm bound at
`α = 1 / 2`, `T = 2 ^ 36`, `ϕ(s) = s + s ^ 2` (`gMin = 3`, `gMax = 4`), and `v ≡ 1`. -/
theorem exists_prop33_modular_exponent_counterexample :
    ∃ (α T : ℝ) (hα0 : 0 < α) (_ : α < 1) (hT : 0 < T)
      (ϕ G : ℝ → ℝ) (_ : Fact (IsNFunction G)) (gMin gMax : ℝ),
      IsNFunctionDensity ϕ ∧ G = nFunctionOfDensity ϕ ∧
        HasSimonenkoBounds ϕ G gMin gMax ∧ 1 < gMin ∧ gMin < gMax ∧
        SatisfiesDelta2 (toYoungFunction G) ∧
        ConvexOn ℝ (Ici (0 : ℝ)) (fun s : ℝ ↦ G (Real.sqrt s)) ∧
        ∃ v : OrliczSpace ℝ G (intervalMeasure T),
          1 < ‖v‖ ∧ 1 < ‖rlIntegralLeftOrlicz hα0 hT G v‖ ∧
            (T ^ α / Real.Gamma (α + 1)) ^ (1 / gMin) * ‖v‖ ^ (gMax / gMin) <
              ‖rlIntegralLeftOrlicz hα0 hT G v‖ := by
  let α : ℝ := 1 / 2; let T : ℝ := (2 : ℝ) ^ 36
  let ϕ : ℝ → ℝ := quadDensity 0 1 1; let G : ℝ → ℝ := nFunctionOfDensity ϕ
  have ⟨hα0, hT⟩ : 0 < α ∧ 0 < T := ⟨by norm_num, by positivity⟩
  have hϕ : IsNFunctionDensity ϕ := isNFunctionDensity_quadDensity le_rfl one_pos zero_le_one
  have hG : Fact (IsNFunction G) := ⟨hϕ.isNFunction⟩
  have hΔ2 : SatisfiesDelta2 (toYoungFunction G) :=
    (hϕ.hasScalingBounds (by norm_num) (by norm_num) hasSimonenkoBounds_prop33).satisfiesDelta2
      hϕ.isNFunction (by norm_num)
  let v : OrliczSpace ℝ G (intervalMeasure T) :=
    (memOrlicz_const T (G := G) 1).toOrliczSpace (fun _ ↦ 1)
  have hae_v := ae_Ioc_of_ae_intervalMeasure
    (OrliczSpace.coeFn_toOrliczSpace (memOrlicz_const T (G := G) 1))
  have hint_const : ∀ c : ℝ, 0 < c →
      ∫ x in Ioc 0 T, G (|(v : ℝ → ℝ) x| / c) = T * (c⁻¹ ^ 3 / 3 + c⁻¹ ^ 4 / 4) := fun c hc ↦ by
    have hae_g : (fun x ↦ G (|(v : ℝ → ℝ) x| / c)) =ᵐ[volume.restrict (Ioc 0 T)]
        fun _ ↦ G c⁻¹ := hae_v.mono fun x hx ↦ by dsimp only; rw [hx, abs_one, one_div]
    rw [integral_congr_ae hae_g, integral_const, Measure.real_def, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le, smul_eq_mul]
    dsimp [G, ϕ]; rw [nFunctionOfDensity_quadDensity, abs_of_pos (inv_pos.2 hc)]; ring
  have hv_gt_one : 1 < ‖v‖ := by
    by_contra hle; push Not at hle
    have hint := (orlicz_norm_le_iff_integral_nFunction_div_le_one hΔ2 v one_pos).1 hle
    rw [hint_const 1 one_pos] at hint; norm_num [T] at hint
  have hv_le_pow12 : ‖v‖ ≤ (2 : ℝ) ^ 12 :=
    (orlicz_norm_le_iff_integral_nFunction_div_le_one hΔ2 v (by positivity)).2
      (by rw [hint_const ((2 : ℝ) ^ 12) (by positivity)]; norm_num [T])
  have ⟨hGamma_lt_one, hGamma_gt_half⟩ : Real.Gamma (α + 1) < 1 ∧ 1 / 2 < Real.Gamma (α + 1) := by
    rw [show Real.Gamma (α + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi by
      dsimp [α]; rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]]
    constructor <;> nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.pi_lt_four, Real.pi_gt_three,
      Real.sqrt_nonneg Real.pi]
  have hGamma_pos : 0 < Real.Gamma (α + 1) := (by norm_num : (0 : ℝ) < 1 / 2).trans hGamma_gt_half
  let w : OrliczSpace ℝ G (intervalMeasure T) := rlIntegralLeftOrlicz hα0 hT G v
  have hw_gt_pow25 : (2 : ℝ) ^ 25 < ‖w‖ := by
    by_contra hle; push Not at hle
    have hint := (orlicz_norm_le_iff_integral_nFunction_div_le_one hΔ2 w (by positivity)).1 hle
    have hae_w := ae_Ioc_of_ae_intervalMeasure (coeFn_rlIntegralLeftOrlicz hα0 hT G v)
    have hrl_eval : ∀ x ∈ Ioc 0 T,
        rlIntegralLeft α 0 (v : ℝ → ℝ) x = x ^ α / Real.Gamma (α + 1) := fun x hx ↦ by
      rw [rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_def]
      have hae_int := (ae_restrict_of_ae_restrict_of_subset
        (show Ioo 0 x ⊆ Ioc 0 T from fun t ht ↦ ⟨ht.1, ht.2.le.trans hx.2⟩) hae_v).mono
        fun t ht ↦ show ((x - t) ^ (α - 1) / Real.Gamma α) • (v : ℝ → ℝ) t =
          ((x - t) ^ (α - 1) / Real.Gamma α) • (1 : ℝ) by rw [ht]
      have hc := MeasureTheory.riemannLiouvilleIntegral_const hα0 hx.1.le (1 : ℝ)
      rw [MeasureTheory.riemannLiouvilleIntegral_def, sub_zero] at hc
      rw [integral_congr_ae hae_int]; simpa only [smul_eq_mul, mul_one] using hc
    have hint_full := integrableOn_nFunction_div hΔ2 w (by positivity : (0 : ℝ) < (2 : ℝ) ^ 25)
    have hsub : Ioc (T / 4) T ⊆ Ioc 0 T := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
    have hint_sub := (setIntegral_mono_set hint_full (ae_restrict_of_forall_mem measurableSet_Ioc
      fun _ _ ↦ hϕ.isNFunction.nonneg _) (Eventually.of_forall hsub)).trans hint
    let r : ℝ := (2 : ℝ) ^ (-8 : ℤ)
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hpt : ∀ᵐ x ∂(volume.restrict (Ioc (T / 4) T)),
        r ^ 3 / 3 ≤ G (|(w : ℝ → ℝ) x| / (2 : ℝ) ^ 25) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset hsub hae_w] with x hx hwx
      rw [hwx, hrl_eval x (hsub hx)]
      have hxα_ge : (2 : ℝ) ^ 17 ≤ x ^ α := by
        have hr := Real.rpow_le_rpow (by positivity) (show ((2 : ℝ) ^ 17) ^ 2 ≤ x by
          dsimp [T] at hx; norm_num at hx ⊢; linarith [hx.1]) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)] at hr; simpa [α] using hr
      have hdiv_ge : r ≤ |x ^ α / Real.Gamma (α + 1)| / (2 : ℝ) ^ 25 := by
        rw [show r = (2 : ℝ) ^ 17 / (2 : ℝ) ^ 25 by dsimp [r]; norm_num,
          abs_of_nonneg (div_nonneg (Real.rpow_nonneg (hsub hx).1.le _) hGamma_pos.le)]
        exact div_le_div_of_nonneg_right
          (hxα_ge.trans (le_div_self (by positivity) hGamma_pos hGamma_lt_one.le)) (by positivity)
      have hG_lo : r ^ 3 / 3 ≤ G r := by
        dsimp [G, ϕ]; rw [nFunctionOfDensity_quadDensity, abs_of_pos hr_pos]
        linarith [show (0 : ℝ) ≤ r ^ 4 / 4 by positivity]
      exact hG_lo.trans (hϕ.isNFunction.strictMonoOn_Ici.monotoneOn hr_pos.le
        (div_nonneg (abs_nonneg _) (by positivity)) hdiv_ge)
    have hc : (3 * (2 : ℝ) ^ 34) * (r ^ 3 / 3) = ∫ _ in Ioc (T / 4) T, r ^ 3 / 3 := by
      rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by dsimp [T]; linarith), smul_eq_mul]; norm_num [T]
    have hlow_sub := hc ▸ integral_mono_ae (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hint_full.mono_set hsub) hpt
    linarith [show (1 : ℝ) < (3 * (2 : ℝ) ^ 34) * (r ^ 3 / 3) by dsimp [r]; norm_num]
  have hTα : T ^ α = (2 : ℝ) ^ 18 := by
    rw [show T = ((2 : ℝ) ^ 18) ^ 2 by dsimp [T]; norm_num,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num [α]
  have hfirst : (T ^ α / Real.Gamma (α + 1)) ^ (1 / (3 : ℝ)) < (2 : ℝ) ^ 7 := by
    have hlt1 : T ^ α / Real.Gamma (α + 1) < (2 : ℝ) ^ 21 := by
      rw [hTα]; have := div_lt_div_of_pos_left (by positivity : (0 : ℝ) < (2 : ℝ) ^ 18)
        (by norm_num : (0 : ℝ) < 1 / 2) hGamma_gt_half
      linarith [show (2 : ℝ) ^ 18 / (1 / 2 : ℝ) < (2 : ℝ) ^ 21 by norm_num]
    exact (Real.rpow_lt_rpow (by positivity) hlt1 (by norm_num : (0 : ℝ) < 1 / 3)).trans_eq (by
      rw [show (2 : ℝ) ^ 21 = ((2 : ℝ) ^ 7) ^ 3 by norm_num,
        ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num)
  have hsecond : ‖v‖ ^ ((4 : ℝ) / 3) ≤ (2 : ℝ) ^ 16 :=
    (Real.rpow_le_rpow (norm_nonneg v) hv_le_pow12 (by norm_num : (0 : ℝ) ≤ 4 / 3)).trans_eq (by
      rw [show (2 : ℝ) ^ 12 = ((2 : ℝ) ^ 4) ^ 3 by norm_num,
        ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num)
  have hrhs_lt :
      (T ^ α / Real.Gamma (α + 1)) ^ (1 / (3 : ℝ)) * ‖v‖ ^ ((4 : ℝ) / 3) < (2 : ℝ) ^ 25 :=
    ((mul_le_mul_of_nonneg_left hsecond (by positivity)).trans_lt
      (mul_lt_mul_of_pos_right hfirst (by positivity))).trans (by norm_num)
  exact ⟨α, T, hα0, by norm_num, hT, ϕ, G, hG, 3, 4, hϕ, rfl, hasSimonenkoBounds_prop33,
    by norm_num, by norm_num, hΔ2, convexOn_quadDensity_sqrt le_rfl one_pos.le zero_le_one,
    v, hv_gt_one, lt_trans (by norm_num) hw_gt_pow25, hrhs_lt.trans hw_gt_pow25⟩

/-- Disproof of the nonlinear modular-exponent norm bound on `rlIntegralLeftOrlicz` when
`T ^ α > Real.Gamma (α + 1)`, even under strict Simonenko bounds, global $\Delta_2$, and
convexity of `s ↦ G (Real.sqrt s)`. -/
theorem not_prop33_modular_exponent_bound :
    ¬ (∀ (α T : ℝ) (hα0 : 0 < α) (_ : α < 1) (hT : 0 < T)
      (ϕ G : ℝ → ℝ) [Fact (IsNFunction G)],
      IsNFunctionDensity ϕ → G = nFunctionOfDensity ϕ →
      ∀ (gMin gMax : ℝ), HasSimonenkoBounds ϕ G gMin gMax → 1 < gMin → gMin < gMax →
      SatisfiesDelta2 (toYoungFunction G) →
      ConvexOn ℝ (Ici (0 : ℝ)) (fun s : ℝ ↦ G (Real.sqrt s)) →
      ∀ (v : OrliczSpace ℝ G (intervalMeasure T)),
        1 < ‖v‖ → 1 < ‖rlIntegralLeftOrlicz hα0 hT G v‖ →
        ‖rlIntegralLeftOrlicz hα0 hT G v‖ ≤
          (T ^ α / Real.Gamma (α + 1)) ^ (1 / gMin) * ‖v‖ ^ (gMax / gMin)) := by
  intro H
  obtain ⟨α, T, hα0, hα1, hT, ϕ, G, _, gMin, gMax, hϕ, hG_eq, hsim, hg1, hg2, hΔ2, hconv, v, hv1,
    hw1, hlt⟩ := exists_prop33_modular_exponent_counterexample
  exact hlt.not_ge (H α T hα0 hα1 hT ϕ G hϕ hG_eq gMin gMax hsim hg1 hg2 hΔ2 hconv v hv1 hw1)

private noncomputable def prop34Witness (t : ℝ) : ℝ :=
  if t ∈ Ioo (0 : ℝ) 1 then (1 - t) ^ (-(1 / 4 : ℝ)) else 0

private lemma prop34Witness_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    prop34Witness t = (1 - t) ^ (-(1 / 4 : ℝ)) := by
  dsimp [prop34Witness]; exact ite_eq_left_iff.2 fun h ↦ absurd ht h

private lemma measurable_prop34Witness : Measurable prop34Witness :=
  Measurable.ite measurableSet_Ioo ((measurable_const.sub measurable_id).pow_const _)
    measurable_const

private lemma memOrlicz_prop34Witness :
    MemOrlicz (toYoungFunction (nFunctionOfDensity (quadDensity 1 1 0)))
      prop34Witness (intervalMeasure 1) := by
  have hϕ := isNFunctionDensity_quadDensity zero_le_one one_pos le_rfl
  have hΔ2 : SatisfiesDelta2 (toYoungFunction (nFunctionOfDensity (quadDensity 1 1 0))) :=
    (hϕ.hasScalingBounds (by norm_num) (by norm_num) hasSimonenkoBounds_prop34).satisfiesDelta2
      hϕ.isNFunction (by norm_num)
  have hr_int : ∀ (β c : ℝ), 0 < β →
      IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (β - 1) * c) (Ioo 0 1) volume := fun β c hβ ↦ by
    have hc := (MeasureTheory.riemannLiouvilleIntegrable_iff (E := ℝ)).1
      (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (α := β) (a := 0) (x := 1)
        hβ (continuousOn_const (c := (1 : ℝ)) (s := Icc 0 1)))
    exact (hc.const_mul (Real.Gamma β * c)).congr (ae_restrict_of_forall_mem measurableSet_Ioo
      fun t _ ↦ by simp only [smul_eq_mul]; field_simp [(Real.Gamma_pos_of_pos hβ).ne'])
  have hsum : IntegrableOn (fun t ↦ nFunctionOfDensity (quadDensity 1 1 0) (prop34Witness t))
      (Ioo 0 1) volume :=
    ((hr_int (1 / 2) (1 / 2) (by norm_num)).add (hr_int (1 / 4) (1 / 3) (by norm_num))).congr_fun
      (fun t ht ↦ by
        rw [prop34Witness_eq ht, nFunctionOfDensity_quadDensity,
          abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.2 ht.2.le) _), ← Real.rpow_natCast _ 2,
          ← Real.rpow_natCast _ 3, ← Real.rpow_mul (sub_nonneg.2 ht.2.le),
          ← Real.rpow_mul (sub_nonneg.2 ht.2.le)]
        norm_num; ring) measurableSet_Ioo
  exact (memOrlicz_iff_integrable_nFunction hϕ.isNFunction hΔ2
    measurable_prop34Witness.aestronglyMeasurable).2 ((by
      rw [intervalMeasure_def]; exact hsum.congr_set_ae Ioo_ae_eq_Ioc.symm :
      Integrable _ (intervalMeasure 1)).congr (Eventually.of_forall fun t ↦ by
      dsimp only; rw [Real.norm_eq_abs, hϕ.isNFunction.abs]))

private lemma rlIntegralLeft_prop34Witness_lower {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (Real.Gamma (1 / 4))⁻¹ * (-Real.log (1 - x)) ≤ rlIntegralLeft (1 / 4) 0 prop34Witness x := by
  have hGamma_pos : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  rw [rlIntegralLeft_def, MeasureTheory.riemannLiouvilleIntegral_def]
  have hint_ivl : IntervalIntegrable (fun t : ℝ ↦ (1 - t)⁻¹) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).2 (((ContinuousOn.inv₀
      (continuousOn_const.sub continuousOn_id) fun t ht ↦ by
        dsimp only [Pi.sub_apply, id_eq]; linarith [ht.2, hx.2]).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self)
  have hinv_val : ∫ t in Ioo 0 x, (Real.Gamma (1 / 4))⁻¹ * (1 - t)⁻¹ =
      (Real.Gamma (1 / 4))⁻¹ * (-Real.log (1 - x)) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ by
          rw [uIcc_of_le hx.1.le] at ht; simpa [div_eq_mul_inv] using
            (((hasDerivAt_id t).const_sub 1).log (by linarith [ht.2, hx.2] : 1 - t ≠ 0)).fun_neg)
        hint_ivl]
    simp
  have hrl_int : IntegrableOn (fun t ↦ ((x - t) ^ ((1 / 4 : ℝ) - 1) / Real.Gamma (1 / 4)) •
      prop34Witness t) (Ioo 0 x) volume := by
    have hc := (MeasureTheory.riemannLiouvilleIntegrable_iff (E := ℝ)).1
      (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (α := 1 / 4) (a := 0)
        (x := x) (by norm_num)
        (continuousOn_const (c := (1 - x) ^ (-(1 / 4 : ℝ))) (s := Icc 0 x)))
    refine hc.mono' (((((measurable_const.sub measurable_id).pow_const _).div_const _).smul
      measurable_prop34Witness).aestronglyMeasurable) (ae_restrict_of_forall_mem measurableSet_Ioo
        fun t ht ↦ ?_)
    have hmem : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.2 ht.2.le) _), abs_of_pos hGamma_pos,
      prop34Witness_eq hmem, abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.2 hmem.2.le) _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith [hx.2])
      (by linarith [ht.2]) (by norm_num))
      (div_nonneg (Real.rpow_nonneg (sub_nonneg.2 ht.2.le) _) hGamma_pos.le)
  have hpt : ∀ t ∈ Ioo 0 x, (Real.Gamma (1 / 4))⁻¹ * (1 - t)⁻¹ ≤
      ((x - t) ^ ((1 / 4 : ℝ) - 1) / Real.Gamma (1 / 4)) • prop34Witness t := fun t ht ↦ by
    have hmem : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
    have hrpow_ge : (1 - t) ^ (-(3 / 4 : ℝ)) ≤ (x - t) ^ ((1 / 4 : ℝ) - 1) := by
      rw [show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.2]) (by linarith [hx.2]) (by norm_num)
    have hprod : (1 - t)⁻¹ = (1 - t) ^ (-(3 / 4 : ℝ)) * (1 - t) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add (by linarith [hmem.2]),
        show -(3 / 4 : ℝ) + -(1 / 4 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [smul_eq_mul, prop34Witness_eq hmem, hprod]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow_ge
      (Real.rpow_nonneg (sub_nonneg.2 hmem.2.le) _)) (inv_nonneg.2 hGamma_pos.le)).trans_eq
      (by ring)
  rw [← hinv_val]
  exact integral_mono_ae (((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).1
    hint_ivl).const_mul _) hrl_int (ae_restrict_of_forall_mem measurableSet_Ioo hpt)

/-- **Necessity of `1 < α * gMin`**: when `α * gMin < 1` (here `α = 1 / 4`, `gMin = 2`,
`gMax = 3`, `T = 1`, `ϕ(s) = 1 + s`), there exists `w ∈ L^G(0, 1)` whose left-sided
Riemann–Liouville integral `rlIntegralLeft α 0 w` is unbounded near `1` and hence disagrees on a
positive-measure set with every continuous function on `[0, 1]`. -/
theorem exists_memOrlicz_rlIntegralLeft_unbounded_of_mul_lt_one :
    ∃ (α T : ℝ) (_ : 0 < α) (_ : α < 1) (hT : 0 < T)
      (ϕ G : ℝ → ℝ) (_ : Fact (IsNFunction G)) (gMin gMax : ℝ),
      IsNFunctionDensity ϕ ∧ G = nFunctionOfDensity ϕ ∧
        HasSimonenkoBounds ϕ G gMin gMax ∧ 1 < gMin ∧ gMin < gMax ∧
        SatisfiesDelta2 (toYoungFunction G) ∧
        ConvexOn ℝ (Ici (0 : ℝ)) (fun s : ℝ ↦ G (Real.sqrt s)) ∧
        α * gMin < 1 ∧
        ∃ w : ℝ → ℝ, MemOrlicz (toYoungFunction G) w (intervalMeasure T) ∧
          ∀ f : C(Icc (0 : ℝ) T, ℝ),
            ¬ ((fun x ↦ rlIntegralLeft α 0 w x) =ᵐ[intervalMeasure T]
              fun x ↦ f (projIcc 0 T hT.le x)) := by
  let ϕ : ℝ → ℝ := quadDensity 1 1 0; let G : ℝ → ℝ := nFunctionOfDensity ϕ
  have hϕ := isNFunctionDensity_quadDensity zero_le_one one_pos le_rfl
  have hΔ2 : SatisfiesDelta2 (toYoungFunction G) :=
    (hϕ.hasScalingBounds (by norm_num) (by norm_num) hasSimonenkoBounds_prop34).satisfiesDelta2
      hϕ.isNFunction (by norm_num)
  refine ⟨1 / 4, 1, by norm_num, by norm_num, by norm_num, ϕ, G, ⟨hϕ.isNFunction⟩, 2, 3, hϕ, rfl,
    hasSimonenkoBounds_prop34, by norm_num, by norm_num, hΔ2,
    convexOn_quadDensity_sqrt zero_le_one one_pos.le le_rfl, by norm_num,
    prop34Witness, memOrlicz_prop34Witness, fun f hae ↦ ?_⟩
  have hGamma_pos : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  let M : ℝ := (‖f‖ + 1) * Real.Gamma (1 / 4); let a : ℝ := 1 - Real.exp (-M)
  have hM_pos : 0 < M := mul_pos (by linarith [norm_nonneg f]) hGamma_pos
  have ha0 : 0 < a := by have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hM_pos); dsimp [a]; linarith
  have hpos_meas : 0 < (intervalMeasure 1) (Ioo a 1) := by
    rw [intervalMeasure_def, Measure.restrict_apply' measurableSet_Ioc,
      inter_eq_left.2 (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_left ha0.le)), Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (by dsimp [a]; linarith [Real.exp_pos (-M)])
  have hdisj : ∀ x ∈ Ioo a 1,
      rlIntegralLeft (1 / 4) 0 prop34Witness x ≠ f (projIcc 0 1 zero_le_one x) := fun x hx ↦ by
    have hlog_lt : Real.log (1 - x) < -M := by
      simpa using Real.log_lt_log (by linarith [hx.2] : 0 < 1 - x)
        (by dsimp [a] at hx; linarith [hx.1] : 1 - x < Real.exp (-M))
    have hgt1 : ‖f‖ + 1 < (Real.Gamma (1 / 4))⁻¹ * (-Real.log (1 - x)) :=
      (show ‖f‖ + 1 = (Real.Gamma (1 / 4))⁻¹ * M by
        dsimp [M]; field_simp [hGamma_pos.ne']).trans_lt
        (mul_lt_mul_of_pos_left (by linarith) (inv_pos.2 hGamma_pos))
    have hgt_rl := hgt1.trans_le (rlIntegralLeft_prop34Witness_lower ⟨lt_trans ha0 hx.1, hx.2⟩)
    linarith [(le_abs_self _).trans (ContinuousMap.norm_coe_le_norm f
      (projIcc 0 1 zero_le_one x))]
  rw [EventuallyEq, ae_iff] at hae
  exact hpos_meas.ne' (measure_mono_null (fun x hx ↦ hdisj x hx) hae)

/-- **Sequential compactness of the homogeneous Caputo-derivative Orlicz space**: every
norm-bounded sequence in `CaputoOrliczZeroSpace α T hT G` admits a subsequence whose continuous
representative under `caputoZeroToContinuous` converges uniformly in `C(Icc 0 T, ℝ)`. -/
theorem exists_subseq_tendsto_continuous_of_bdd {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (G : ℝ → ℝ) [Fact (IsNFunction G)] {gMin gMax : ℝ}
    (hsc : HasScalingBounds G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax)
    (hαg : 1 < α * gMin)
    (u : ℕ → CaputoOrliczZeroSpace α T (hα0 := hα0) (hα1 := hα1) hT G)
    (hu : ∃ R : ℝ, ∀ n : ℕ, ‖u n‖ ≤ R) :
    ∃ (f : C(Icc (0 : ℝ) T, ℝ)) (σ : ℕ → ℕ), StrictMono σ ∧ Tendsto (fun n ↦
      caputoZeroToContinuous hα0 hα1 hT G hsc hgMin1 hgMinMax hαg (u (σ n)))
      atTop (𝓝 f) := by
  obtain ⟨R, hR⟩ := hu
  obtain ⟨f, _, σ, hσ, hlim⟩ :=
    (isCompact_closure_image_ball_caputoZeroToContinuous hα0 hα1 hT G
      hsc hgMin1 hgMinMax hαg R).tendsto_subseq fun n ↦ subset_closure
        ⟨u n, by rw [Metric.mem_closedBall, dist_zero_right]; exact hR n, rfl⟩
  exact ⟨f, σ, hσ, hlim⟩

end QuadraticDensityCounterexamples

section JumpDensityCounterexample

/-- Increasing, right-continuous Section 2.1 density $g(s) = s$ on $(-\infty, 1)$ and
$g(s) = 2 s^3$ on $[1, \infty)$, discontinuous at $s = 1$. -/
noncomputable def jumpDensity (s : ℝ) : ℝ :=
  if s < 1 then s else 2 * s ^ 3

lemma jumpDensity_def (s : ℝ) : jumpDensity s = if s < 1 then s else 2 * s ^ 3 := by
  rw [jumpDensity]

/-- Odd extension of `jumpDensity` to $\mathbb{R}$. -/
noncomputable def jumpOdd (t : ℝ) : ℝ :=
  if 0 ≤ t then jumpDensity t else -jumpDensity (-t)

lemma jumpOdd_def (t : ℝ) : jumpOdd t = if 0 ≤ t then jumpDensity t else -jumpDensity (-t) := by
  rw [jumpOdd]

/-- Primitive $N$-function $G(t) = \int_0^{|t|} \mathrm{jumpDensity}(s)\,ds =
\max(|t|^2 / 2, |t|^4 / 2)$. -/
noncomputable def jumpNFunction (t : ℝ) : ℝ :=
  max (|t| ^ 2 / 2) (|t| ^ 4 / 2)

lemma jumpNFunction_def (t : ℝ) : jumpNFunction t = max (|t| ^ 2 / 2) (|t| ^ 4 / 2) := by
  rw [jumpNFunction]

theorem jumpDensity_zero : jumpDensity 0 = 0 := by
  simp [jumpDensity_def]

theorem jumpDensity_pos {s : ℝ} (hs : 0 < s) : 0 < jumpDensity s := by
  rw [jumpDensity_def]
  split_ifs with h1
  · exact hs
  · positivity

theorem monotoneOn_jumpDensity : MonotoneOn jumpDensity (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [jumpDensity_def, jumpDensity_def]
  by_cases hx1 : x < 1 <;> by_cases hy1 : y < 1 <;> simp only [hx1, hy1, ↓reduceIte]
  · exact hxy
  · have hy_ge1 : (1 : ℝ) ≤ y := not_lt.1 hy1
    have hx_nn : 0 ≤ x := mem_Ici.1 hx
    nlinarith [sq_nonneg y]
  · exact absurd (hxy.trans_lt hy1) hx1
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mem_Ici.1 hx) hxy 3) zero_le_two

theorem continuousWithinAt_jumpDensity_Ici {s : ℝ} (_ : 0 ≤ s) :
    ContinuousWithinAt jumpDensity (Ici s) s := by
  by_cases hs1 : s < 1
  · have hmem : Iio (1 : ℝ) ∩ Ici s ∈ 𝓝[≥] s :=
      inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hs1)) self_mem_nhdsWithin
    refine continuousWithinAt_id.congr_of_eventuallyEq
      (Filter.eventually_iff_exists_mem.2 ⟨_, hmem, fun t ht ↦ ?_⟩) ?_
    · have ht1 : t < 1 := mem_Iio.1 ht.1
      simp only [jumpDensity_def, ht1, ↓reduceIte, id_eq]
    · simp only [jumpDensity_def, hs1, ↓reduceIte, id_eq]
  · have hge1 : 1 ≤ s := not_lt.1 hs1
    have hcont2 : Continuous (fun t : ℝ ↦ (2 : ℝ) * t ^ 3) :=
      continuous_const.mul (continuous_id.pow 3)
    refine hcont2.continuousWithinAt.congr (fun t ht ↦ ?_) ?_
    · simp only [jumpDensity_def, not_lt.2 (hge1.trans (mem_Ici.1 ht)), ↓reduceIte]
    · simp only [jumpDensity_def, hs1, ↓reduceIte]

theorem tendsto_jumpDensity_atTop : Tendsto jumpDensity atTop atTop := by
  refine tendsto_atTop_mono' atTop ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_) tendsto_id
  simp only [jumpDensity_def, not_lt.2 ht, ↓reduceIte, id_eq]
  nlinarith [sq_nonneg t]

private lemma jumpNFunction_eq_sq_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    jumpNFunction t = |t| ^ 2 / 2 := by
  rw [jumpNFunction_def, max_eq_left]
  have h4 : |t| ^ 4 ≤ |t| ^ 2 := by
    have hsq : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
    nlinarith [sq_nonneg |t|]
  linarith

private lemma jumpNFunction_eq_pow4_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) :
    jumpNFunction t = |t| ^ 4 / 2 := by
  rw [jumpNFunction_def, max_eq_right]
  have h2 : |t| ^ 2 ≤ |t| ^ 4 := by
    have h1 : 1 ≤ |t| ^ 2 := by nlinarith
    nlinarith [sq_nonneg |t|]
  linarith

theorem isNFunction_jumpNFunction : IsNFunction jumpNFunction := by
  rw [isNFunction_iff]
  have hconv2 : ConvexOn ℝ univ (fun t : ℝ ↦ |t| ^ 2 / 2) := by
    have h := (isNFunction_rpow_div (by norm_num : (1 : ℝ) < 2)).convexOn
    convert h using 1; ext t; rw [Real.rpow_two]
  have hconv4 : ConvexOn ℝ univ (fun t : ℝ ↦ |t| ^ 4 / 2) := by
    have h := (isNFunction_rpow_div (by norm_num : (1 : ℝ) < 4)).convexOn.smul
      (by norm_num : (0 : ℝ) ≤ 2)
    convert h using 1; ext t; simp only [smul_eq_mul]
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  refine ⟨fun t ↦ by simp [jumpNFunction_def, abs_neg], ?_, fun t ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ?_,
      ?_⟩
  · have heq : jumpNFunction = (fun t ↦ |t| ^ 2 / 2) ⊔ fun t ↦ |t| ^ 4 / 2 :=
      funext jumpNFunction_def
    rw [heq]; exact hconv2.sup hconv4
  · have h2 : |t| ^ 2 / 2 ≤ 0 := h ▸ le_max_left _ _
    have hsq : |t| ^ 2 ≤ 0 := by linarith
    exact abs_eq_zero.1 (by nlinarith [abs_nonneg t])
  · subst h; simp [jumpNFunction_def]
  · have hsub : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
    have hten : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    refine hten.congr' (Filter.eventually_iff_exists_mem.2 ⟨_, hsub, fun t ht ↦ ?_⟩)
    dsimp only
    rw [jumpNFunction_eq_sq_of_abs_le_one (by rw [abs_of_pos ht.1]; exact ht.2.le),
      abs_of_pos ht.1]
    field_simp [ht.1.ne']
  · have hten : Tendsto (fun t : ℝ ↦ t / 2) atTop atTop :=
      tendsto_id.atTop_div_const zero_lt_two
    refine tendsto_atTop_mono' atTop ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_) hten
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hle : t ^ 2 / 2 ≤ jumpNFunction t := by
      rw [jumpNFunction_def, abs_of_pos ht0]; exact le_max_left _ _
    calc t / 2 ≤ t ^ 2 / (2 * t) := by
          rw [div_le_div_iff₀ zero_lt_two (by positivity)]; nlinarith
      _ = (t ^ 2 / 2) / t := by ring
      _ ≤ jumpNFunction t / t := div_le_div_of_nonneg_right hle ht0.le

theorem intervalIntegral_jumpDensity (t : ℝ) :
    ∫ s in (0 : ℝ)..|t|, jumpDensity s = jumpNFunction t := by
  have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := ae_iff.2 (by simp)
  by_cases ht1 : |t| ≤ 1
  · have hae : ∀ᵐ s ∂volume, s ∈ uIoc 0 |t| → s = jumpDensity s := by
      filter_upwards [hne1] with s hs1 hsm
      rw [uIoc_of_le (abs_nonneg t)] at hsm
      have hs_lt : s < 1 := lt_of_le_of_ne (hsm.2.trans ht1) hs1
      simp only [jumpDensity_def, hs_lt, ↓reduceIte]
    rw [← intervalIntegral.integral_congr_ae hae, integral_id, zero_pow two_ne_zero, sub_zero,
      jumpNFunction_eq_sq_of_abs_le_one ht1]
  · have ht_gt : 1 < |t| := lt_of_not_ge ht1
    have hae1 : ∀ᵐ s ∂volume, s ∈ uIoc 0 (1 : ℝ) → s = jumpDensity s := by
      filter_upwards [hne1] with s hs1 hsm
      rw [uIoc_of_le zero_le_one] at hsm
      have hs_lt : s < 1 := lt_of_le_of_ne hsm.2 hs1
      simp only [jumpDensity_def, hs_lt, ↓reduceIte]
    have hae2 : ∀ᵐ s ∂volume, s ∈ uIoc (1 : ℝ) |t| → 2 * s ^ 3 = jumpDensity s := by
      refine Eventually.of_forall fun s hsm ↦ ?_
      rw [uIoc_of_le ht_gt.le] at hsm
      simp only [jumpDensity_def, not_lt.2 hsm.1.le, ↓reduceIte]
    have hint1 : IntervalIntegrable jumpDensity volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have hcont : ContinuousOn (fun s : ℝ ↦ s) (Icc 0 1) := continuous_id.continuousOn
      refine (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hae1] with s hs hsm
      exact hs (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hsm)
    have hint2 : IntervalIntegrable jumpDensity volume 1 |t| := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_gt.le]
      have hcont2 : ContinuousOn (fun s : ℝ ↦ (2 : ℝ) * s ^ 3) (Icc 1 |t|) :=
        (continuous_const.mul (continuous_id.pow 3)).continuousOn
      refine (hcont2.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hae2] with s hs hsm
      exact hs (uIoc_of_le ht_gt.le ▸ hsm)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      ← intervalIntegral.integral_congr_ae hae1, ← intervalIntegral.integral_congr_ae hae2,
      integral_id, intervalIntegral.integral_const_mul, integral_pow,
      jumpNFunction_eq_pow4_of_one_le_abs ht_gt.le]
    norm_num
    ring

theorem satisfiesDelta2_jumpNFunction :
    SatisfiesDelta2 (toYoungFunction jumpNFunction) := by
  rw [satisfiesDelta2_toYoungFunction_iff isNFunction_jumpNFunction]
  refine ⟨16, by norm_num, fun t ↦ ?_⟩
  rw [jumpNFunction_def, jumpNFunction_def, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have h1 : (2 * |t|) ^ 2 / 2 ≤ 16 * max (|t| ^ 2 / 2) (|t| ^ 4 / 2) :=
    (show (2 * |t|) ^ 2 / 2 ≤ 16 * (|t| ^ 2 / 2) by nlinarith [sq_nonneg |t|]).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  have h2 : (2 * |t|) ^ 4 / 2 ≤ 16 * max (|t| ^ 2 / 2) (|t| ^ 4 / 2) :=
    (show (2 * |t|) ^ 4 / 2 = 16 * (|t| ^ 4 / 2) by ring).le.trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  exact max_le h1 h2

theorem convexOn_jumpNFunction_sqrt :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun s : ℝ ↦ jumpNFunction (Real.sqrt s)) := by
  have heq : ∀ s : ℝ, s ∈ Ici (0 : ℝ) →
      jumpNFunction (Real.sqrt s) = max (s / 2) (s ^ 2 / 2) := fun s hs ↦ by
    rw [jumpNFunction_def, abs_of_nonneg (Real.sqrt_nonneg s),
      show (Real.sqrt s) ^ 4 = ((Real.sqrt s) ^ 2) ^ 2 by ring, Real.sq_sqrt hs]
  have h1 : ConvexOn ℝ (Ici (0 : ℝ)) (fun s : ℝ ↦ s / 2) :=
    ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  have h2 : ConvexOn ℝ (Ici (0 : ℝ)) (fun s : ℝ ↦ s ^ 2 / 2) := by
    have h := (convexOn_pow 2).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    convert h using 1; ext s; simp [smul_eq_mul]; ring
  have hmax := h1.sup h2
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : max ((a * x + b * y) / 2) ((a * x + b * y) ^ 2 / 2) ≤
      a * max (x / 2) (x ^ 2 / 2) + b * max (y / 2) (y ^ 2 / 2) :=
    hmax.2 hx hy ha hb hab
  have hmem : a * x + b * y ∈ Ici (0 : ℝ) := convex_Ici 0 hx hy ha hb hab
  simp only [smul_eq_mul]
  rw [heq x hx, heq y hy, heq (a * x + b * y) hmem]
  exact hxy

theorem simonenko_bounds_jumpDensity {t : ℝ} (ht : 0 < t) :
    2 * jumpNFunction t ≤ t * jumpDensity t ∧ t * jumpDensity t ≤ 4 * jumpNFunction t := by
  rw [jumpDensity_def]
  by_cases ht1 : t < 1 <;> simp only [ht1, ↓reduceIte]
  · rw [jumpNFunction_eq_sq_of_abs_le_one (by rw [abs_of_pos ht]; exact ht1.le), abs_of_pos ht]
    constructor <;> nlinarith [sq_nonneg t]
  · rw [jumpNFunction_eq_pow4_of_one_le_abs (by rw [abs_of_pos ht]; exact not_lt.1 ht1),
      abs_of_pos ht]
    constructor <;> nlinarith [pow_nonneg ht.le 4]

theorem hasSimonenkoBounds_jumpDensity :
    HasSimonenkoBounds (fun s ↦ jumpDensity s / s) jumpNFunction 2 4 := by
  rw [hasSimonenkoBounds_iff]
  intro t ht
  have heq : (jumpDensity t / t) * t ^ 2 = t * jumpDensity t := by
    field_simp [ht.ne']
  rw [heq]
  exact simonenko_bounds_jumpDensity ht

private lemma four_mul_jumpNFunction_le (u : ℝ) : 4 * jumpNFunction u ≤ jumpNFunction (2 * u) := by
  rw [jumpNFunction_def, jumpNFunction_def, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have h1 : 4 * (|u| ^ 2 / 2) ≤ max ((2 * |u|) ^ 2 / 2) ((2 * |u|) ^ 4 / 2) :=
    (show 4 * (|u| ^ 2 / 2) = (2 * |u|) ^ 2 / 2 by ring).le.trans (le_max_left _ _)
  have h2 : 4 * (|u| ^ 4 / 2) ≤ max ((2 * |u|) ^ 2 / 2) ((2 * |u|) ^ 4 / 2) :=
    (show 4 * (|u| ^ 4 / 2) ≤ (2 * |u|) ^ 4 / 2 by nlinarith [pow_nonneg (abs_nonneg u) 4]).trans
      (le_max_right _ _)
  rw [mul_max_of_nonneg _ _ zero_le_four]
  exact max_le h1 h2

private lemma satisfiesDelta2_nComplement_jumpNFunction :
    SatisfiesDelta2 (toYoungFunction (nComplement jumpNFunction)) := by
  have hNc := isNFunction_jumpNFunction.nComplement
  rw [satisfiesDelta2_toYoungFunction_iff hNc]
  refine ⟨4, by norm_num, fun s ↦ ?_⟩
  rw [nComplement_def]
  refine csSup_le ⟨0, 0, le_rfl, by simp [isNFunction_jumpNFunction.map_zero]⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have hhalf : 0 ≤ t / 2 := div_nonneg ht zero_le_two
  have h4 := four_mul_jumpNFunction_le (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h4
  have hsub := isNFunction_jumpNFunction.sub_le_nComplement hhalf s
  have hrew : t * |2 * s| - jumpNFunction t ≤ 4 * ((t / 2) * |s| - jumpNFunction (t / 2)) := by
    rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    linarith
  exact hrew.trans (mul_le_mul_of_nonneg_left hsub zero_le_four)

private lemma monotone_jumpOdd : Monotone jumpOdd := by
  intro x y hxy
  rw [jumpOdd_def, jumpOdd_def]
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> simp only [hx, hy, ↓reduceIte]
  · exact monotoneOn_jumpDensity hx hy hxy
  · linarith
  · have hx_nn : 0 ≤ -x := neg_nonneg.2 (not_le.1 hx).le
    have h1 : 0 ≤ jumpDensity (-x) := jumpDensity_zero ▸
      monotoneOn_jumpDensity le_rfl hx_nn hx_nn
    have h2 : 0 ≤ jumpDensity y := jumpDensity_zero ▸
      monotoneOn_jumpDensity le_rfl hy hy
    linarith
  · have hx_nn : 0 ≤ -x := neg_nonneg.2 (not_le.1 hx).le
    have hy_nn : 0 ≤ -y := neg_nonneg.2 (not_le.1 hy).le
    exact neg_le_neg (monotoneOn_jumpDensity hy_nn hx_nn (neg_le_neg hxy))

private lemma nComplement_abs_jumpOdd_le (s : ℝ) :
    nComplement jumpNFunction |jumpOdd s| ≤ 3 * jumpNFunction s := by
  have hodd_abs : |jumpOdd s| = jumpDensity |s| := by
    rw [jumpOdd_def]
    by_cases hs : 0 ≤ s <;> simp only [hs, ↓reduceIte]
    · rw [abs_of_nonneg hs, abs_of_nonneg (jumpDensity_zero ▸
        monotoneOn_jumpDensity le_rfl hs hs)]
    · have hneg : 0 ≤ -s := neg_nonneg.2 (not_le.1 hs).le
      rw [abs_of_nonpos (not_le.1 hs).le, abs_neg, abs_of_nonneg (jumpDensity_zero ▸
        monotoneOn_jumpDensity le_rfl hneg hneg)]
  rw [hodd_abs, nComplement_def]
  refine csSup_le ⟨0, 0, le_rfl, by simp [isNFunction_jumpNFunction.map_zero]⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  rw [abs_of_nonneg (jumpDensity_zero ▸ monotoneOn_jumpDensity le_rfl (abs_nonneg s)
    (abs_nonneg s))]
  set a : ℝ := |s|
  have ha : 0 ≤ a := abs_nonneg s
  by_cases ha1 : a < 1
  · simp only [jumpDensity_def, ha1, ↓reduceIte]
    rw [jumpNFunction_eq_sq_of_abs_le_one (t := s) (by simpa [a] using ha1.le)]
    have hr2 : r ^ 2 / 2 ≤ jumpNFunction r := by
      rw [jumpNFunction_def, abs_of_nonneg hr]; exact le_max_left _ _
    have hsq : r * a - r ^ 2 / 2 ≤ a ^ 2 / 2 := by nlinarith [sq_nonneg (r - a)]
    have ha2 : 0 ≤ a ^ 2 / 2 := by positivity
    change r * a - jumpNFunction r ≤ 3 * (a ^ 2 / 2)
    linarith
  · have ha_ge : 1 ≤ a := not_lt.1 ha1
    simp only [jumpDensity_def, ha1, ↓reduceIte]
    rw [jumpNFunction_eq_pow4_of_one_le_abs (t := s) (by simpa [a] using ha_ge)]
    have hr4 : r ^ 4 / 2 ≤ jumpNFunction r := by
      rw [jumpNFunction_def, abs_of_nonneg hr]; exact le_max_right _ _
    have hpoly : r ^ 4 / 2 + 3 * (a ^ 4 / 2) - r * (2 * a ^ 3) =
        (r - a) ^ 2 * (r ^ 2 + 2 * r * a + 3 * a ^ 2) / 2 := by ring
    have hnn : 0 ≤ (r - a) ^ 2 * (r ^ 2 + 2 * r * a + 3 * a ^ 2) / 2 := by positivity
    change r * (2 * a ^ 3) - jumpNFunction r ≤ 3 * (a ^ 4 / 2)
    linarith

private lemma memOrlicz_jumpOdd {G : ℝ → ℝ} [hG : Fact (IsNFunction G)] (hGeq : G = jumpNFunction)
    (u : OrliczSpace ℝ G (intervalMeasure 1)) :
    @MemOrlicz ℝ ℝ _ _ (toYoungFunction (nComplement jumpNFunction))
      (fun t ↦ jumpOdd ((u : ℝ → ℝ) t)) (intervalMeasure 1) := by
  subst hGeq
  have hNc : IsNFunction (nComplement jumpNFunction) := isNFunction_jumpNFunction.nComplement
  have hg_meas : AEStronglyMeasurable (fun t ↦ jumpOdd ((u : ℝ → ℝ) t)) (intervalMeasure 1) :=
    (monotone_jumpOdd.measurable.comp
      (OrliczSpace.stronglyMeasurable u).measurable).aestronglyMeasurable
  have hint_G := integrable_nFunction_of_orlicz satisfiesDelta2_jumpNFunction u
  have hint_c : Integrable (fun t ↦ nComplement jumpNFunction ‖jumpOdd ((u : ℝ → ℝ) t)‖)
      (intervalMeasure 1) := by
    refine Integrable.mono' (hint_G.const_mul 3)
      (hNc.continuous.comp_aestronglyMeasurable hg_meas.norm) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hNc.nonneg _), Real.norm_eq_abs, Real.norm_eq_abs,
      hG.out.abs]
    exact nComplement_abs_jumpOdd_le ((u : ℝ → ℝ) t)
  exact (memOrlicz_iff_integrable_nFunction hNc satisfiesDelta2_nComplement_jumpNFunction
    hg_meas).2 hint_c

/-- **Counterexample to Section 2.1 vs. Section 4 continuity assumption (`main.tex` lines 100–107
and 546–596)**: there exists an increasing, right-continuous density $g$ (`jumpDensity`) satisfying
all Section 2.1 axioms, global $\Delta_2$, strict Simonenko bounds $1 < 2 < 4$, and convexity of
$s \mapsto G(\sqrt{s})$, together with $w_k \to e$ in $L^G(0, 1)$ whose Nemytskii images
$g(w_k) \not\to g(e)$ in $L^{\overline{G}}(0, 1)$ (`1 / 2 < ‖N e - N (w k)‖` for all `k`). -/
theorem not_continuous_jump_nemytskii :
    ¬ (∀ (g : ℝ → ℝ) (G : ℝ → ℝ) [Fact (IsNFunction G)],
        g 0 = 0 → (∀ s > 0, 0 < g s) → MonotoneOn g (Ici 0) →
        (∀ s ≥ 0, ContinuousWithinAt g (Ici s) s) → Tendsto g atTop atTop →
        (∀ t, ∫ s in (0 : ℝ)..|t|, g s = G t) →
        SatisfiesDelta2 (toYoungFunction G) →
        ConvexOn ℝ (Ici (0 : ℝ)) (fun s ↦ G (Real.sqrt s)) →
        ∀ ℓ m : ℝ, 1 < ℓ → ℓ < m →
        (∀ t > 0, ℓ * G t ≤ t * g t ∧ t * g t ≤ m * G t) →
        ∀ (N : OrliczSpace ℝ G (intervalMeasure 1) →
          OrliczSpace ℝ (nComplement G) (intervalMeasure 1)),
          (∀ w, (N w : ℝ → ℝ) =ᵐ[intervalMeasure 1]
            fun t ↦ if 0 ≤ (w : ℝ → ℝ) t then g ((w : ℝ → ℝ) t) else -g (-(w : ℝ → ℝ) t)) →
          Continuous N) := by
  intro H
  have hG : Fact (IsNFunction jumpNFunction) := ⟨isNFunction_jumpNFunction⟩
  have hNc : Fact (IsNFunction (nComplement jumpNFunction)) :=
    ⟨isNFunction_jumpNFunction.nComplement⟩
  let e : OrliczSpace ℝ jumpNFunction (intervalMeasure 1) :=
    (memOrlicz_const 1 (G := jumpNFunction) 1).toOrliczSpace (fun _ ↦ 1)
  have hae_e : (e : ℝ → ℝ) =ᵐ[intervalMeasure 1] fun _ ↦ (1 : ℝ) :=
    OrliczSpace.coeFn_toOrliczSpace _
  let w : ℕ → OrliczSpace ℝ jumpNFunction (intervalMeasure 1) :=
    fun k ↦ (1 - 1 / ((k : ℝ) + 2)) • e
  have hw_lim : Tendsto w atTop (𝓝 e) := by
    have hcoeff : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have ht : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden
      simpa using tendsto_const_nhds.sub ht
    simpa [w] using (hcoeff.smul tendsto_const_nhds :
      Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) • e) atTop (𝓝 ((1 : ℝ) • e)))
  let N : OrliczSpace ℝ jumpNFunction (intervalMeasure 1) →
      OrliczSpace ℝ (nComplement jumpNFunction) (intervalMeasure 1) :=
    fun u ↦ (memOrlicz_jumpOdd rfl u).toOrliczSpace (fun t ↦ jumpOdd ((u : ℝ → ℝ) t))
  have hN_cont : Continuous N :=
    H jumpDensity jumpNFunction jumpDensity_zero (fun _ ↦ jumpDensity_pos)
      monotoneOn_jumpDensity (fun _ ↦ continuousWithinAt_jumpDensity_Ici)
      tendsto_jumpDensity_atTop intervalIntegral_jumpDensity satisfiesDelta2_jumpNFunction
      convexOn_jumpNFunction_sqrt 2 4 (by norm_num) (by norm_num)
      (fun _ ↦ simonenko_bounds_jumpDensity) N fun u ↦
        (OrliczSpace.coeFn_toOrliczSpace (memOrlicz_jumpOdd rfl u)).trans
          (Eventually.of_forall fun _ ↦ rfl)
  have hN_lim : Tendsto (fun k : ℕ ↦ N (w k)) atTop (𝓝 (N e)) :=
    (hN_cont.tendsto e).comp hw_lim
  have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖N e - N (w k)‖) atTop (𝓝 0) := by
    have hdist := tendsto_iff_dist_tendsto_zero.1 hN_lim
    refine hdist.congr fun k ↦ ?_
    rw [dist_eq_norm, norm_sub_rev]
  have hlow : ∀ k : ℕ, (1 / 2 : ℝ) < ‖N e - N (w k)‖ := by
    intro k
    by_contra hle
    push Not at hle
    let c : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    have hc_pos : (0 : ℝ≥0) < c := by change (0 : ℝ) < 1 / 2; norm_num
    have he_le : eLuxemburgNorm (toYoungFunction (nComplement jumpNFunction))
        (N e - N (w k)) (intervalMeasure 1) ≤ (c : ℝ≥0∞) := by
      have h1 := ENNReal.ofReal_le_ofReal hle
      rw [OrliczSpace.norm_def, luxemburgNorm_def,
        ENNReal.ofReal_toReal (OrliczSpace.eLuxemburgNorm_ne_top _)] at h1
      refine h1.trans_eq ?_
      change ENNReal.ofReal (c : ℝ) = (c : ℝ≥0∞)
      exact ENNReal.ofReal_coe_nnreal
    have hint_le : ∫⁻ x, toYoungFunction (nComplement jumpNFunction)
        (‖((N e - N (w k) : OrliczSpace ℝ (nComplement jumpNFunction)
          (intervalMeasure 1)) : ℝ → ℝ) x‖₊ / c) ∂(intervalMeasure 1) ≤ 1 :=
      (eLuxemburgNorm_le_coe_iff hNc.out.isYoungFunction
        (OrliczSpace.aestronglyMeasurable _) hc_pos).1 he_le
    have hae_wk : (w k : ℝ → ℝ) =ᵐ[intervalMeasure 1] fun _ ↦ (1 - 1 / ((k : ℝ) + 2) : ℝ) :=
      (OrliczSpace.coeFn_smul _ e).trans (hae_e.mono fun t ht ↦ by simp [ht])
    have hk_ge : (0 : ℝ) ≤ 1 - 1 / ((k : ℝ) + 2) := by
      have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have hk_lt : 1 - 1 / ((k : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    have hae_diff : ((N e - N (w k) : OrliczSpace ℝ (nComplement jumpNFunction)
        (intervalMeasure 1)) : ℝ → ℝ) =ᵐ[intervalMeasure 1]
        fun _ ↦ (1 + 1 / ((k : ℝ) + 2) : ℝ) := by
      filter_upwards [OrliczSpace.coeFn_sub (N e) (N (w k)),
        OrliczSpace.coeFn_toOrliczSpace (memOrlicz_jumpOdd rfl e),
        OrliczSpace.coeFn_toOrliczSpace (memOrlicz_jumpOdd rfl (w k)), hae_e, hae_wk] with
        x hxsub hxe hxw he_x hw_x
      rw [hxsub, Pi.sub_apply, hxe, hxw, he_x, hw_x, jumpOdd_def, jumpOdd_def]
      simp only [zero_le_one, hk_ge, ↓reduceIte, jumpDensity_def, lt_irrefl, hk_lt]
      ring
    have hae_pt : ∀ᵐ x ∂(intervalMeasure 1), ENNReal.ofReal (3 / 2 : ℝ) ≤
        toYoungFunction (nComplement jumpNFunction)
          (‖((N e - N (w k) : OrliczSpace ℝ (nComplement jumpNFunction)
            (intervalMeasure 1)) : ℝ → ℝ) x‖₊ / c) := by
      filter_upwards [hae_diff] with x hx
      rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, hx]
      refine ENNReal.ofReal_le_ofReal ?_
      have hge2 : (2 : ℝ) ≤ |1 + 1 / ((k : ℝ) + 2)| / (c : ℝ) := by
        have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        rw [abs_of_pos (by linarith)]
        change 2 ≤ (1 + 1 / ((k : ℝ) + 2)) / (1 / 2)
        linarith
      have hnc2 := isNFunction_jumpNFunction.sub_le_nComplement zero_le_one
        (|1 + 1 / ((k : ℝ) + 2)| / (c : ℝ))
      rw [one_mul, abs_div, abs_abs, abs_of_pos (NNReal.coe_pos.2 hc_pos),
        jumpNFunction_eq_sq_of_abs_le_one (by norm_num)] at hnc2
      linarith
    have hlow_int : ENNReal.ofReal (3 / 2 : ℝ) ≤
        ∫⁻ x, toYoungFunction (nComplement jumpNFunction)
          (‖((N e - N (w k) : OrliczSpace ℝ (nComplement jumpNFunction)
            (intervalMeasure 1)) : ℝ → ℝ) x‖₊ / c) ∂(intervalMeasure 1) := by
      have hmeas1 : (intervalMeasure 1) (univ : Set ℝ) = 1 := by
        rw [intervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
          ENNReal.ofReal_one]
      calc ENNReal.ofReal (3 / 2 : ℝ)
          = ∫⁻ _ : ℝ, ENNReal.ofReal (3 / 2 : ℝ) ∂(intervalMeasure 1) := by
            rw [lintegral_const, hmeas1, mul_one]
        _ ≤ _ := lintegral_mono_ae hae_pt
    have hcontr : ENNReal.ofReal (3 / 2 : ℝ) ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one]; exact hlow_int.trans hint_le
    rw [ENNReal.ofReal_le_ofReal_iff zero_le_one] at hcontr
    linarith
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hnorm_lim (1 / 2) (by norm_num)
  have h1 := hN₀ N₀ le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
  linarith [hlow N₀]

/-- **Non-differentiability of the Orlicz modular for the jump density `jumpDensity`**: on
`OrliczSpace ℝ jumpNFunction (intervalMeasure 1)`, the convex modular
`u ↦ ∫ t in Ioc 0 1, jumpNFunction |(u : ℝ → ℝ) t|` fails `DifferentiableAt ℝ _ e` at `e ≡ 1`
(left directional derivative `1` vs. right directional derivative `2`). -/
theorem not_differentiableAt_jump_modular :
    ¬ (∀ (g : ℝ → ℝ) (G : ℝ → ℝ) [Fact (IsNFunction G)],
        g 0 = 0 → (∀ s > 0, 0 < g s) → MonotoneOn g (Ici 0) →
        (∀ s ≥ 0, ContinuousWithinAt g (Ici s) s) → Tendsto g atTop atTop →
        (∀ t, ∫ s in (0 : ℝ)..|t|, g s = G t) →
        SatisfiesDelta2 (toYoungFunction G) →
        ConvexOn ℝ (Ici (0 : ℝ)) (fun s ↦ G (Real.sqrt s)) →
        ∀ ℓ m : ℝ, 1 < ℓ → ℓ < m →
        (∀ t > 0, ℓ * G t ≤ t * g t ∧ t * g t ≤ m * G t) →
        ∀ u : OrliczSpace ℝ G (intervalMeasure 1),
          DifferentiableAt ℝ (fun v : OrliczSpace ℝ G (intervalMeasure 1) ↦
            ∫ t in Ioc 0 1, G |(v : ℝ → ℝ) t|) u) := by
  intro H
  have hG : Fact (IsNFunction jumpNFunction) := ⟨isNFunction_jumpNFunction⟩
  let e : OrliczSpace ℝ jumpNFunction (intervalMeasure 1) :=
    (memOrlicz_const 1 (G := jumpNFunction) 1).toOrliczSpace (fun _ ↦ 1)
  have hae_e : (e : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 1)] fun _ ↦ (1 : ℝ) :=
    ae_Ioc_of_ae_intervalMeasure (OrliczSpace.coeFn_toOrliczSpace _)
  let M : OrliczSpace ℝ jumpNFunction (intervalMeasure 1) → ℝ :=
    fun v ↦ ∫ t in Ioc 0 1, jumpNFunction |(v : ℝ → ℝ) t|
  have hdiff : DifferentiableAt ℝ M e :=
    H jumpDensity jumpNFunction jumpDensity_zero (fun _ ↦ jumpDensity_pos)
      monotoneOn_jumpDensity (fun _ ↦ continuousWithinAt_jumpDensity_Ici)
      tendsto_jumpDensity_atTop intervalIntegral_jumpDensity satisfiesDelta2_jumpNFunction
      convexOn_jumpNFunction_sqrt 2 4 (by norm_num) (by norm_num)
      (fun _ ↦ simonenko_bounds_jumpDensity) e
  let γ : ℝ → OrliczSpace ℝ jumpNFunction (intervalMeasure 1) := fun s ↦ (1 + s) • e
  have hγ_deriv : HasDerivAt γ e 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 + s) • e) ((1 : ℝ) • e) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const e
    rwa [one_smul] at h1
  have hγ0 : γ 0 = e := by simp [γ]
  have hMγ : HasDerivAt (fun s ↦ M (γ s)) (fderiv ℝ M e e) 0 := by
    have hcomp := hdiff.hasFDerivAt
    rw [← hγ0] at hcomp
    have hres := hcomp.comp_hasDerivAt 0 hγ_deriv
    rwa [hγ0] at hres
  have hmeas_one : (volume.restrict (Ioc (0 : ℝ) 1)) (univ : Set ℝ) = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
  have hval : ∀ s : ℝ, -(1 : ℝ) ≤ s → M (γ s) = jumpNFunction (1 + s) := by
    intro s hs
    have hae_s : (fun t ↦ jumpNFunction |((γ s : OrliczSpace ℝ jumpNFunction
        (intervalMeasure 1)) : ℝ → ℝ) t|) =ᵐ[volume.restrict (Ioc 0 1)]
        fun _ ↦ jumpNFunction (1 + s) := by
      have hsm := ae_Ioc_of_ae_intervalMeasure (OrliczSpace.coeFn_smul (1 + s) e)
      filter_upwards [hsm, hae_e] with t hst het
      rw [hst, Pi.smul_apply, smul_eq_mul, het, mul_one, abs_of_nonneg (by linarith)]
    dsimp [M]; rw [integral_congr_ae hae_s, integral_const, Measure.real_def, hmeas_one,
      ENNReal.toReal_one, one_smul]
  have hleft : HasDerivWithinAt (fun s : ℝ ↦ M (γ s)) 1 (Iic 0) 0 := by
    have hd : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2 / 2) 1 0 := by
      have h := (((hasDerivAt_id' (0 : ℝ)).const_add 1).pow 2).div_const 2
      convert h using 1; norm_num
    have hmem : Ioc (-1 / 2 : ℝ) 0 ∈ 𝓝[≤] (0 : ℝ) :=
      inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))) self_mem_nhdsWithin
    refine (hd.hasDerivWithinAt).congr_of_eventuallyEq
      (Filter.eventually_iff_exists_mem.2 ⟨_, hmem, fun s hs ↦ ?_⟩) ?_
    · dsimp only
      rw [hval s (by linarith [hs.1]),
        jumpNFunction_eq_sq_of_abs_le_one (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩),
        abs_of_nonneg (by linarith [hs.1])]
    · rw [hval 0 (by norm_num), add_zero, jumpNFunction_eq_sq_of_abs_le_one (by norm_num), abs_one]
  have hright : HasDerivWithinAt (fun s : ℝ ↦ M (γ s)) 2 (Ici 0) 0 := by
    have hd : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 4 / 2) 2 0 := by
      have h := (((hasDerivAt_id' (0 : ℝ)).const_add 1).pow 4).div_const 2
      convert h using 1; norm_num
    refine (hd.hasDerivWithinAt).congr (fun s hs ↦ ?_) ?_
    · have hs0 : 0 ≤ s := mem_Ici.1 hs
      have hs1 : 1 ≤ |1 + s| := by rw [abs_of_nonneg (by linarith)]; linarith
      rw [hval s (by linarith), jumpNFunction_eq_pow4_of_one_le_abs hs1,
        abs_of_nonneg (by linarith)]
    · rw [hval 0 (by norm_num), add_zero, jumpNFunction_eq_pow4_of_one_le_abs (by norm_num),
        abs_one]
  have h1 : fderiv ℝ M e e = 1 :=
    (uniqueDiffWithinAt_Iic 0).eq_deriv _ hMγ.hasDerivWithinAt hleft
  have h2 : fderiv ℝ M e e = 2 :=
    (uniqueDiffWithinAt_Ici 0).eq_deriv _ hMγ.hasDerivWithinAt hright
  linarith

end JumpDensityCounterexample

end Papers.arxiv_2408_01842
