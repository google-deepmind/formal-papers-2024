module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan He, Charalambos D. Charalambous,
   Photios A. Stavrou, "A New Finite-Horizon Dynamic Programming Analysis of Nonanticipative
   Rate-Distortion Function for Markov Sources", arXiv:2411.11698 (v1),
   https://arxiv.org/abs/2411.11698. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11698.AlternatingMinimization

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stagewise Dual Multipliers and Finite-Step Stopping Bounds (Theorem 6)

Formalization of the primal stagewise rate-distortion cost-to-go problem, dual multiplier lower
bounds, the marginal multiplier $c_t[y_{t-1}](y_t)$, upper and lower stopping bounds (Theorem 6,
`\eqref{CostToGo-upper-bound}`,
`\eqref{CostToGo-lower-bound}`, `\eqref{distortion-point-s}`), sign repair of the bound gap
$T_{L_t} - T_{U_t} \ge 0$, and finite-step tolerance termination of the stagewise alternating
minimization iteration in Algorithm 1 from `arXiv:2411.11698v1`,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_11698.stageRateDistortion`: primal distortion-constrained stagewise
  rate-distortion cost-to-go $R_t(D)$.
- `Papers.arxiv_2411_11698.IsDualMultiplier`,
  `Papers.arxiv_2411_11698.dualMultiplier_le_dpCostToGo`,
  `Papers.arxiv_2411_11698.dualMultiplier_le_stageRateDistortion`,
  `Papers.arxiv_2411_11698.dualMultiplier_attained_at_fixedPoint`: Blahut–Arimoto dual
  multiplier feasibility and weak/strong duality bounds.
- `Papers.arxiv_2411_11698.amMarginalMultiplier`,
  `Papers.arxiv_2411_11698.stoppingUpperTerm`, `Papers.arxiv_2411_11698.stoppingLowerTerm`,
  `Papers.arxiv_2411_11698.stoppingGap`: marginal multiplier $c_t[y_{t-1}](y_t)$, upper and
  lower bound terms $T_{U_t}, T_{L_t}$, and corrected gap $T_{L_t} - T_{U_t} \ge 0$.
- `Papers.arxiv_2411_11698.stageAMRate_optimalTestChannel_eq`,
  `Papers.arxiv_2411_11698.stoppingLowerBound_le_stageRateDistortion`,
  `Papers.arxiv_2411_11698.stoppingBounds_at_optimalDistortion`,
  `Papers.arxiv_2411_11698.stoppingGap_nonneg`,
  `Papers.arxiv_2411_11698.stoppingUpperTerm_sub_stoppingLowerTerm_nonpos`,
  `Papers.arxiv_2411_11698.stoppingGap_eq_zero_iff`,
  `Papers.arxiv_2411_11698.tendsto_stoppingGap_zero`,
  `Papers.arxiv_2411_11698.exists_stoppingGap_le`,
  `Papers.arxiv_2411_11698.stageRateDistortion_eq_dpCostToGo_at_fixedPoint`: Theorem 6 upper and
  lower bounds on $R_t(D_{s_t}[y_{t-1}, P_t^o])$, gap nonnegativity, convergence $T_{L_t} -
  T_{U_t} \to 0$, and finite-step tolerance termination.

## Source correspondence

In `main.tex` (`arXiv:2411.11698v1`):
- `\label{theorem:stopping-criterion}`, `\eqref{CostToGo-upper-bound}`,
  `\eqref{CostToGo-lower-bound}`, `\eqref{distortion-point-s}`: `stageRateDistortion`,
  `amMarginalMultiplier`, `stoppingUpperTerm`, `stoppingLowerTerm`, `stoppingGap`,
  `stageAMRate_optimalTestChannel_eq`, `stoppingLowerBound_le_stageRateDistortion`,
  `stoppingBounds_at_optimalDistortion`, `stoppingUpperTerm_le_stoppingLowerTerm`,
  `stoppingGap_nonneg`, `stoppingGap_eq_zero_iff`, `stoppingGap_eq_zero_iff_of_ne_zero`.
- `\label{algo:DP-backward}` (line 478) and lines 461–465:
  `stoppingUpperTerm_sub_stoppingLowerTerm_nonpos`, `tendsto_stoppingGap_zero`,
  `exists_stoppingGap_le`.

## Formalization notes

See `Papers/arxiv_2411_11698/README.md` (`## Formalization Notes`, `main.tex` lines 461–465 and
line 478, Algorithm 1): the source defines the stagewise stopping difference as $T_{U_t} - T_{L_t}$
and loops `while` $T_{U_t} - T_{L_t} > \epsilon$. Because $T_{U_t} \le T_{L_t}$ identically
(`stoppingUpperTerm_le_stoppingLowerTerm`), $T_{U_t} - T_{L_t} \le 0$ always
(`stoppingUpperTerm_sub_stoppingLowerTerm_nonpos`); the true upper-minus-lower bound gap is
`stoppingGap` $T_{L_t} - T_{U_t} \ge 0$ (`stoppingGap_nonneg`), which converges to `0` along any
full-support AM sequence (`tendsto_stoppingGap_zero`) and terminates below any tolerance `ε > 0`
in finitely many steps (`exists_stoppingGap_le`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open InformationTheory ProbabilityTheory Set Filter

namespace Papers.arxiv_2411_11698

private lemma channelOutputPMF_ne_zero_of_mul_sc {α β : Type*}
    (p : PMF α) (W : DiscreteChannel α β) (x : α) {y : β}
    (h : (p x).toReal * (W x y).toReal ≠ 0) :
    channelOutputPMF p W y ≠ 0 := by
  have hpx : p x ≠ 0 := fun hp0 ↦ h (by simp [hp0])
  have hwy : W x y ≠ 0 := fun hw0 ↦ h (by simp [hw0])
  rw [channelOutputPMF_def, PMF.bind_apply, ne_eq, tsum_eq_zero_iff]
  push Not
  exact ⟨x, mul_ne_zero hpx hwy⟩

private lemma tendsto_sum_finset_sc {ι : Type*} (s : Finset ι) {f : ℕ → ι → ℝ} {g : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (fun k ↦ f k i) atTop (nhds (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f k i) atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma boltzmannPartition_eq_sc {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (Y t.succ)]
    (s : ℝ) (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) (xNext : X t.succ) :
    boltzmannPartition ρ t s costToGoNext q xNext =
      ∑ yNext : Y t.succ, (q yNext).toReal * boltzmannKernel ρ t s costToGoNext xNext yNext :=
  rfl

private lemma finset_sup'_tendsto {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ℕ → ι → ℝ} {g : ι → ℝ}
    (hconv : ∀ i ∈ s, Filter.Tendsto (fun k ↦ f k i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun k ↦ s.sup' hs (f k)) Filter.atTop (nhds (s.sup' hs g)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hex : ∀ T : Finset ι, T ⊆ s →
      ∃ N : ℕ, ∀ i ∈ T, ∀ k ≥ N, dist (f k i) (g i) < ε := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨0, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
    | @insert a T ha ih =>
      intro hsub
      obtain ⟨N₁, hN₁⟩ := ih (Finset.Subset.trans (Finset.subset_insert a T) hsub)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1
        (hconv a (hsub (Finset.mem_insert_self a T))) ε hε
      refine ⟨max N₁ N₂, fun i hi k hk ↦ ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hiT
      · exact hN₂ k (le_trans (le_max_right N₁ N₂) hk)
      · exact hN₁ i hiT k (le_trans (le_max_left N₁ N₂) hk)
  obtain ⟨N, hN⟩ := hex s Finset.Subset.rfl
  refine ⟨N, fun k hk ↦ ?_⟩
  have hlt1 : s.sup' hs (f k) < s.sup' hs g + ε := by
    rw [Finset.sup'_lt_iff]
    intro i hi
    have hd := abs_lt.1 (by simpa only [Real.dist_eq] using hN i hi k hk)
    linarith [Finset.le_sup' g hi]
  have hlt2 : s.sup' hs g < s.sup' hs (f k) + ε := by
    rw [Finset.sup'_lt_iff]
    intro i hi
    have hd := abs_lt.1 (by simpa only [Real.dist_eq] using hN i hi k hk)
    linarith [Finset.le_sup' (f k) hi]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### 1. Stagewise Rate-Distortion Cost-to-Go and Dual Multipliers -/

section StageRateDistortionAndDual

variable {n : ℕ} {X Y : Fin (n + 1) → Type*}

/-- Primal stagewise rate-distortion cost-to-go $R_t(D)$ at stage $t$, distortion threshold
`D_stage`, belief `belief`, and continuation cost-to-go `costToGoNext`:
$\inf \{ \mathbb{I}_t[y_{t-1}, P_t^o, W] : D_t[y_{t-1}, P_t^o, W] \le D \}$. -/
def stageRateDistortion (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (costToGoNext : Y t.succ → ℝ) (D_stage : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ W : DiscreteChannel (X t.succ) (Y t.succ),
    beliefCondDistortion src ρ t belief W ≤ D_stage ∧
      v = stageAMRate src t belief costToGoNext W }

/-- Definitional unfolding of `stageRateDistortion`. -/
lemma stageRateDistortion_def (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (costToGoNext : Y t.succ → ℝ) (D_stage : ℝ) :
    stageRateDistortion src ρ t belief costToGoNext D_stage =
      sInf { v : ℝ | ∃ W : DiscreteChannel (X t.succ) (Y t.succ),
        beliefCondDistortion src ρ t belief W ≤ D_stage ∧
          v = stageAMRate src t belief costToGoNext W } := rfl

/-- The feasible stagewise rate-plus-cost set defining `stageRateDistortion` is bounded below. -/
theorem bddBelow_stageRateDistortion_set (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (costToGoNext : Y t.succ → ℝ) (D_stage : ℝ) :
    BddBelow { v : ℝ | ∃ W : DiscreteChannel (X t.succ) (Y t.succ),
      beliefCondDistortion src ρ t belief W ≤ D_stage ∧
        v = stageAMRate src t belief costToGoNext W } := by
  refine ⟨-(∑ xNext : X t.succ, ∑ yNext : Y t.succ, |costToGoNext yNext|), ?_⟩
  rintro _ ⟨W, _, rfl⟩
  rw [stageAMRate_def]
  have hmi : 0 ≤ beliefCondMutualInfo src t belief W := beliefCondMutualInfo_nonneg src t belief W
  have hterm : ∀ xNext : X t.succ, ∀ yNext : Y t.succ,
      -|costToGoNext yNext| ≤
        (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
          costToGoNext yNext := fun xNext yNext ↦ by
    have hpx : (beliefPredictedInput src t belief xNext).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        (PMF.coe_le_one (beliefPredictedInput src t belief) xNext)
    have hwy : (W xNext yNext).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (W xNext) yNext)
    have hpw_nn : 0 ≤ (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hpw_le :
        (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal ≤ 1 := by
      nlinarith [ENNReal.toReal_nonneg (a := beliefPredictedInput src t belief xNext),
        ENNReal.toReal_nonneg (a := W xNext yNext)]
    calc -|costToGoNext yNext| = 1 * -|costToGoNext yNext| := (one_mul _).symm
      _ ≤ ((beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal) *
            -|costToGoNext yNext| := by nlinarith [abs_nonneg (costToGoNext yNext)]
      _ ≤ (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
            costToGoNext yNext :=
          mul_le_mul_of_nonneg_left (neg_abs_le (costToGoNext yNext)) hpw_nn
  have hsum : -(∑ xNext : X t.succ, ∑ yNext : Y t.succ, |costToGoNext yNext|) ≤
      ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
        (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
          costToGoNext yNext := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun xNext _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun yNext _ ↦ hterm xNext yNext
  linarith

/-- Any distortion-feasible test channel `W` upper-bounds `stageRateDistortion`. -/
theorem stageRateDistortion_le_stageAMRate (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (costToGoNext : Y t.succ → ℝ) {D_stage : ℝ}
    {W : DiscreteChannel (X t.succ) (Y t.succ)}
    (hfeas : beliefCondDistortion src ρ t belief W ≤ D_stage) :
    stageRateDistortion src ρ t belief costToGoNext D_stage ≤
      stageAMRate src t belief costToGoNext W :=
  csInf_le (bddBelow_stageRateDistortion_set src ρ t belief costToGoNext D_stage)
    ⟨W, hfeas, rfl⟩

/-- Lagrangian weak duality: for `s ≤ 0` and nonempty feasible channel set, `dpCostToGo`
lower-bounds `stageRateDistortion`. -/
theorem dpCostToGo_le_stageRateDistortion (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) {s D_stage : ℝ} (hs : s ≤ 0) (costToGoNext : Y t.succ → ℝ)
    (hnonempty : { W : DiscreteChannel (X t.succ) (Y t.succ) |
      beliefCondDistortion src ρ t belief W ≤ D_stage }.Nonempty) :
    dpCostToGo src ρ t belief s D_stage costToGoNext ≤
      stageRateDistortion src ρ t belief costToGoNext D_stage := by
  obtain ⟨W₀, hW₀⟩ := hnonempty
  rw [stageRateDistortion_def]
  refine le_csInf ⟨stageAMRate src t belief costToGoNext W₀, W₀, hW₀, rfl⟩ ?_
  rintro _ ⟨W, hfeas, rfl⟩
  have h1 := dpCostToGo_le_stageLagrangian src ρ t belief s D_stage costToGoNext W
  have h2 := stageLagrangian_le_of_feasible src ρ t belief hs costToGoNext hfeas
  rw [stageAMRate_def]
  exact h1.trans h2

/-- Dual multiplier feasibility set $\Lambda_{s_t}$:
$\lambda(x_t) \ge 0$ for all $x_t$ and
$\sum_{x_t} P_t^{\mathrm{M}o}(x_t \mid y_{t-1}) \lambda(x_t) A_t(x_t, y_t, s_t) \le 1$ for all
$y_t$. -/
def IsDualMultiplier (src : MarkovSource n X) (t : Fin n) [Fintype (X t.succ)]
    (belief : PMF (X t.castSucc)) (ρ : DistortionFamily n X Y)
    (s : ℝ) (costToGoNext : Y t.succ → ℝ) (lam : X t.succ → ℝ) : Prop :=
  (∀ xNext : X t.succ, 0 ≤ lam xNext) ∧
    ∀ yNext : Y t.succ,
      ∑ xNext : X t.succ,
        (beliefPredictedInput src t belief xNext).toReal * lam xNext *
          boltzmannKernel ρ t s costToGoNext xNext yNext ≤ 1

/-- Equivalence characterization of `IsDualMultiplier`. -/
@[simp] theorem isDualMultiplier_iff (src : MarkovSource n X) (t : Fin n) [Fintype (X t.succ)]
    (belief : PMF (X t.castSucc)) (ρ : DistortionFamily n X Y)
    (s : ℝ) (costToGoNext : Y t.succ → ℝ) (lam : X t.succ → ℝ) :
    IsDualMultiplier src t belief ρ s costToGoNext lam ↔
      (∀ xNext : X t.succ, 0 ≤ lam xNext) ∧
        ∀ yNext : Y t.succ,
          ∑ xNext : X t.succ,
            (beliefPredictedInput src t belief xNext).toReal * lam xNext *
              boltzmannKernel ρ t s costToGoNext xNext yNext ≤ 1 := Iff.rfl

/-- Dual multiplier weak duality against `stageLagrangian`. -/
theorem dualMultiplier_le_stageLagrangian (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ) (costToGoNext : Y t.succ → ℝ)
    {lam : X t.succ → ℝ} (hlam : IsDualMultiplier src t belief ρ s costToGoNext lam)
    (hpos : ∀ xNext : X t.succ, beliefPredictedInput src t belief xNext ≠ 0 → 0 < lam xNext)
    (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    s * D_stage +
        ∑ xNext : X t.succ,
          (beliefPredictedInput src t belief xNext).toReal * Real.log (lam xNext) ≤
      stageLagrangian src ρ t belief s D_stage costToGoNext W := by
  let p := beliefPredictedInput src t belief
  let qW := optimalOutputDist src t belief W
  have hlam_sum : ∑ xNext : X t.succ, (p xNext).toReal * Real.log (lam xNext) =
      ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
        (p xNext).toReal * (W xNext yNext).toReal * Real.log (lam xNext) := by
    refine Finset.sum_congr rfl fun xNext _ ↦ ?_
    calc (p xNext).toReal * Real.log (lam xNext)
        = (p xNext).toReal * ((∑ yNext : Y t.succ, (W xNext yNext).toReal) *
            Real.log (lam xNext)) := by rw [(W xNext).sum_toReal_eq_one, one_mul]
      _ = ∑ yNext : Y t.succ,
            (p xNext).toReal * (W xNext yNext).toReal * Real.log (lam xNext) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun yNext _ ↦ by ring
  have hpoint :
      ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
        (p xNext).toReal * (W xNext yNext).toReal *
          (Real.log ((W xNext yNext).toReal / (qW yNext).toReal) -
            s * ρ t.succ xNext yNext + costToGoNext yNext - Real.log (lam xNext)) ≥
      ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
        ((p xNext).toReal * (W xNext yNext).toReal -
          (qW yNext).toReal * (p xNext).toReal * lam xNext *
            boltzmannKernel ρ t s costToGoNext xNext yNext) := by
    refine Finset.sum_le_sum fun xNext _ ↦ Finset.sum_le_sum fun yNext _ ↦ ?_
    by_cases hpw : (p xNext).toReal * (W xNext yNext).toReal = 0
    · rcases mul_eq_zero.mp hpw with hp0 | hw0
      · simp [hp0]
      · simp only [hw0, mul_zero, zero_mul, zero_sub, Left.neg_nonpos_iff]
        exact mul_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (hlam.1 xNext)) (boltzmannKernel_pos ρ t s costToGoNext xNext yNext).le
    · have hpx0 : p xNext ≠ 0 := fun hp0 ↦ hpw (by simp [hp0])
      have hwy0 : W xNext yNext ≠ 0 := fun hw0 ↦ hpw (by simp [hw0])
      have hp_pos : 0 < (p xNext).toReal := ENNReal.toReal_pos hpx0 (p.apply_ne_top xNext)
      have hw_pos : 0 < (W xNext yNext).toReal :=
        ENNReal.toReal_pos hwy0 ((W xNext).apply_ne_top yNext)
      have hq_ne0 : qW yNext ≠ 0 := channelOutputPMF_ne_zero_of_mul_sc p W xNext hpw
      have hq_pos : 0 < (qW yNext).toReal := ENNReal.toReal_pos hq_ne0 (qW.apply_ne_top yNext)
      have hlam_pos : 0 < lam xNext := hpos xNext hpx0
      have hA_pos : 0 < boltzmannKernel ρ t s costToGoNext xNext yNext :=
        boltzmannKernel_pos ρ t s costToGoNext xNext yNext
      have hlog := Real.log_le_sub_one_of_pos
        (div_pos (mul_pos (mul_pos hq_pos hlam_pos) hA_pos) hw_pos)
      have hlog_eq :
          Real.log ((qW yNext).toReal * lam xNext *
              boltzmannKernel ρ t s costToGoNext xNext yNext / (W xNext yNext).toReal) =
            -(Real.log ((W xNext yNext).toReal / (qW yNext).toReal) -
              s * ρ t.succ xNext yNext + costToGoNext yNext - Real.log (lam xNext)) := by
        rw [Real.log_div (mul_pos (mul_pos hq_pos hlam_pos) hA_pos).ne' hw_pos.ne',
          Real.log_mul (mul_pos hq_pos hlam_pos).ne' hA_pos.ne',
          Real.log_mul hq_pos.ne' hlam_pos.ne',
          Real.log_div hw_pos.ne' hq_pos.ne', boltzmannKernel_def, Real.log_exp]
        ring
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left (neg_le.1 hlog) (mul_pos hp_pos hw_pos).le
      have hsimp : (p xNext).toReal * (W xNext yNext).toReal *
          (1 - (qW yNext).toReal * lam xNext *
            boltzmannKernel ρ t s costToGoNext xNext yNext / (W xNext yNext).toReal) =
          (p xNext).toReal * (W xNext yNext).toReal -
            (qW yNext).toReal * (p xNext).toReal * lam xNext *
              boltzmannKernel ρ t s costToGoNext xNext yNext := by
        field_simp [hw_pos.ne']
      linarith
  have hsum1 : ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
      (p xNext).toReal * (W xNext yNext).toReal = 1 := by
    simp_rw [← Finset.mul_sum, (W _).sum_toReal_eq_one, mul_one, p.sum_toReal_eq_one]
  have hsum2 : ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
      (qW yNext).toReal * (p xNext).toReal * lam xNext *
        boltzmannKernel ρ t s costToGoNext xNext yNext ≤ 1 := by
    rw [Finset.sum_comm]
    calc ∑ yNext : Y t.succ, ∑ xNext : X t.succ,
          (qW yNext).toReal * (p xNext).toReal * lam xNext *
            boltzmannKernel ρ t s costToGoNext xNext yNext
        = ∑ yNext : Y t.succ, (qW yNext).toReal *
            ∑ xNext : X t.succ,
              (p xNext).toReal * lam xNext *
                boltzmannKernel ρ t s costToGoNext xNext yNext := by
          refine Finset.sum_congr rfl fun yNext _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun xNext _ ↦ by ring
      _ ≤ ∑ yNext : Y t.succ, (qW yNext).toReal * 1 := by
          refine Finset.sum_le_sum fun yNext _ ↦
            mul_le_mul_of_nonneg_left (hlam.2 yNext) ENNReal.toReal_nonneg
      _ = 1 := by simp only [mul_one]; exact qW.sum_toReal_eq_one
  simp_rw [Finset.sum_sub_distrib] at hpoint
  have hdiff_nn : 0 ≤ ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
      (p xNext).toReal * (W xNext yNext).toReal *
        (Real.log ((W xNext yNext).toReal / (qW yNext).toReal) -
          s * ρ t.succ xNext yNext + costToGoNext yNext - Real.log (lam xNext)) := by
    linarith
  have hexpand :
      stageLagrangian src ρ t belief s D_stage costToGoNext W -
        (s * D_stage + ∑ xNext : X t.succ, (p xNext).toReal * Real.log (lam xNext)) =
      ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
        (p xNext).toReal * (W xNext yNext).toReal *
          (Real.log ((W xNext yNext).toReal / (qW yNext).toReal) -
            s * ρ t.succ xNext yNext + costToGoNext yNext - Real.log (lam xNext)) := by
    have hlag_def : stageLagrangian src ρ t belief s D_stage costToGoNext W =
        beliefCondMutualInfo src t belief W -
          s * (beliefCondDistortion src ρ t belief W - D_stage) +
          ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
            (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
              costToGoNext yNext := rfl
    rw [hlam_sum, hlag_def, beliefCondMutualInfo_def, stageMutualInfoNats_eq_sum,
      beliefCondDistortion_def]
    have hs_sum : s * ((∑ xNext : X t.succ, ∑ yNext : Y t.succ,
          (p xNext).toReal * (W xNext yNext).toReal * ρ t.succ xNext yNext) - D_stage) =
        (∑ xNext : X t.succ, ∑ yNext : Y t.succ,
          (p xNext).toReal * (W xNext yNext).toReal * (s * ρ t.succ xNext yNext)) -
          s * D_stage := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun xNext _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun yNext _ ↦ by ring
    have hcancel : ∀ A B C D E : ℝ, A + C - B + D - C - E = A - B + D - E :=
      fun _ _ _ _ _ ↦ by ring
    rw [hs_sum, sub_sub_eq_add_sub, sub_add_eq_sub_sub, hcancel,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun xNext _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun yNext _ ↦ by
      dsimp only [qW, optimalOutputDist_def, p]
      ring
  linarith

/-- Dual multiplier weak duality against `dpCostToGo`. -/
theorem dualMultiplier_le_dpCostToGo (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ) (costToGoNext : Y t.succ → ℝ)
    {lam : X t.succ → ℝ} (hlam : IsDualMultiplier src t belief ρ s costToGoNext lam)
    (hpos : ∀ xNext : X t.succ, beliefPredictedInput src t belief xNext ≠ 0 → 0 < lam xNext) :
    s * D_stage +
        ∑ xNext : X t.succ,
          (beliefPredictedInput src t belief xNext).toReal * Real.log (lam xNext) ≤
      dpCostToGo src ρ t belief s D_stage costToGoNext := by
  refine le_csInf ⟨_, ⟨fun _ ↦ PMF.uniformFintype (Y t.succ), rfl⟩⟩ ?_
  rintro _ ⟨W, rfl⟩
  exact dualMultiplier_le_stageLagrangian src ρ t belief s D_stage costToGoNext hlam hpos W

private lemma dualMultiplier_le_stageAMRate_of_feasible (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) {s D_stage : ℝ} (hs : s ≤ 0) (costToGoNext : Y t.succ → ℝ)
    {lam : X t.succ → ℝ} (hlam : IsDualMultiplier src t belief ρ s costToGoNext lam)
    (hpos : ∀ xNext : X t.succ, beliefPredictedInput src t belief xNext ≠ 0 → 0 < lam xNext)
    {W : DiscreteChannel (X t.succ) (Y t.succ)}
    (hfeas : beliefCondDistortion src ρ t belief W ≤ D_stage) :
    s * D_stage +
        ∑ xNext : X t.succ,
          (beliefPredictedInput src t belief xNext).toReal * Real.log (lam xNext) ≤
      stageAMRate src t belief costToGoNext W := by
  have h1 := dualMultiplier_le_stageLagrangian src ρ t belief s D_stage costToGoNext hlam hpos W
  have h2 := stageLagrangian_le_of_feasible src ρ t belief hs costToGoNext hfeas
  rw [stageAMRate_def]
  linarith

/-- Dual multiplier weak duality against the primal stagewise rate-distortion cost-to-go
`stageRateDistortion`. -/
theorem dualMultiplier_le_stageRateDistortion (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) {s D_stage : ℝ} (hs : s ≤ 0) (costToGoNext : Y t.succ → ℝ)
    {lam : X t.succ → ℝ} (hlam : IsDualMultiplier src t belief ρ s costToGoNext lam)
    (hpos : ∀ xNext : X t.succ, beliefPredictedInput src t belief xNext ≠ 0 → 0 < lam xNext)
    (hnonempty : { W : DiscreteChannel (X t.succ) (Y t.succ) |
      beliefCondDistortion src ρ t belief W ≤ D_stage }.Nonempty) :
    s * D_stage +
        ∑ xNext : X t.succ,
          (beliefPredictedInput src t belief xNext).toReal * Real.log (lam xNext) ≤
      stageRateDistortion src ρ t belief costToGoNext D_stage := by
  obtain ⟨W₀, hW₀⟩ := hnonempty
  rw [stageRateDistortion_def]
  refine le_csInf ⟨stageAMRate src t belief costToGoNext W₀, W₀, hW₀, rfl⟩ ?_
  rintro _ ⟨W, hfeas, rfl⟩
  exact dualMultiplier_le_stageAMRate_of_feasible src ρ t belief hs costToGoNext hlam hpos hfeas

end StageRateDistortionAndDual

/-! ### 2. Marginal Multiplier, Theorem 4 Stopping Bounds, and Finite-Step Termination -/

section StoppingCriterion

variable {n : ℕ} {X Y : Fin (n + 1) → Type*}

/-- Marginal normalization multiplier
$c_t[y_{t-1}](y_t) = \sum_{x_t} P_t^{\mathrm{M}o}(x_t \mid y_{t-1})
A_t(x_t, y_t, s_t) / Z_t(q, x_t)$ in Theorem 6. -/
def amMarginalMultiplier (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) (yNext : Y t.succ) : ℝ :=
  ∑ xNext : X t.succ,
    (beliefPredictedInput src t belief xNext).toReal *
      (boltzmannKernel ρ t s costToGoNext xNext yNext /
        boltzmannPartition ρ t s costToGoNext q xNext)

lemma amMarginalMultiplier_def (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) (yNext : Y t.succ) :
    amMarginalMultiplier src ρ t belief s costToGoNext q yNext =
      ∑ xNext : X t.succ,
        (beliefPredictedInput src t belief xNext).toReal *
          (boltzmannKernel ρ t s costToGoNext xNext yNext /
            boltzmannPartition ρ t s costToGoNext q xNext) := rfl

/-- Strict positivity of `amMarginalMultiplier` at every reproduction symbol $y_{t+1}$. -/
theorem amMarginalMultiplier_pos (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) (yNext : Y t.succ) :
    0 < amMarginalMultiplier src ρ t belief s costToGoNext q yNext := by
  obtain ⟨x₀, hx₀⟩ := (beliefPredictedInput src t belief).support_nonempty
  have hp₀ : 0 < (beliefPredictedInput src t belief x₀).toReal :=
    ENNReal.toReal_pos hx₀ ((beliefPredictedInput src t belief).apply_ne_top x₀)
  rw [amMarginalMultiplier_def]
  refine lt_of_lt_of_le
    (mul_pos hp₀ (div_pos (boltzmannKernel_pos ρ t s costToGoNext x₀ yNext)
      (boltzmannPartition_pos ρ t s costToGoNext q x₀)))
    (Finset.single_le_sum (fun xNext _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (div_nonneg (boltzmannKernel_pos ρ t s costToGoNext xNext yNext).le
        (boltzmannPartition_pos ρ t s costToGoNext q xNext).le)) (Finset.mem_univ x₀))

theorem amMarginalMultiplier_nonneg (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) (yNext : Y t.succ) :
    0 ≤ amMarginalMultiplier src ρ t belief s costToGoNext q yNext :=
  (amMarginalMultiplier_pos src ρ t belief s costToGoNext q yNext).le

/-- Factorization $(q_{W_q}(y)).\mathrm{toReal} = (q(y)).\mathrm{toReal} \cdot c_t(y)$. -/
theorem toReal_optimalOutputDist_optimalTestChannel (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) (yNext : Y t.succ) :
    (optimalOutputDist src t belief (optimalTestChannel ρ t s costToGoNext q) yNext).toReal =
      (q yNext).toReal * amMarginalMultiplier src ρ t belief s costToGoNext q yNext := by
  rw [toReal_optimalOutputDist_apply, amMarginalMultiplier_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xNext _ ↦ ?_
  rw [toReal_optimalTestChannel_apply]
  ring

/-- Normalization $\sum_{y_t} q(y_t) c_t(y_t) = 1$. -/
theorem sum_mul_amMarginalMultiplier_eq_one (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) :
    ∑ yNext : Y t.succ,
      (q yNext).toReal * amMarginalMultiplier src ρ t belief s costToGoNext q yNext = 1 := by
  simp_rw [← toReal_optimalOutputDist_optimalTestChannel]
  exact (optimalOutputDist src t belief (optimalTestChannel ρ t s costToGoNext q)).sum_toReal_eq_one

/-- Dual feasibility of $\lambda^*(x_t) = Z_t(q, x_t)^{-1}$ whenever $c_t(y_t) \le 1$ for all
$y_t$. -/
theorem isDualMultiplier_inv_boltzmannPartition (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ) (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ))
    (hct : ∀ yNext : Y t.succ, amMarginalMultiplier src ρ t belief s costToGoNext q yNext ≤ 1) :
    IsDualMultiplier src t belief ρ s costToGoNext
      (fun xNext ↦ (boltzmannPartition ρ t s costToGoNext q xNext)⁻¹) := by
  refine ⟨fun xNext ↦ inv_nonneg.2 (boltzmannPartition_pos ρ t s costToGoNext q xNext).le,
    fun yNext ↦ ?_⟩
  have heq : (∑ xNext : X t.succ,
      (beliefPredictedInput src t belief xNext).toReal *
        (boltzmannPartition ρ t s costToGoNext q xNext)⁻¹ *
        boltzmannKernel ρ t s costToGoNext xNext yNext) =
      amMarginalMultiplier src ρ t belief s costToGoNext q yNext := by
    rw [amMarginalMultiplier_def]
    refine Finset.sum_congr rfl fun xNext _ ↦ by ring
  rw [heq]
  exact hct yNext

/-- Exact attainment of `dpCostToGo` and `stageLagrangian` at
$\lambda^*(x_t) = Z_t(q, x_t)^{-1}$ at any fixed point
$q = \mathrm{optimalOutputDist}\;\mathrm{src}\;t\;\mathrm{belief}\;W^*$ with
$c_t(y_t) \le 1$. -/
theorem dualMultiplier_attained_at_fixedPoint (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n)
    [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ))
    (hfp : optimalOutputDist src t belief (optimalTestChannel ρ t s costToGoNext q) = q)
    (hct : ∀ yNext : Y t.succ, amMarginalMultiplier src ρ t belief s costToGoNext q yNext ≤ 1) :
    let lamStar : X t.succ → ℝ :=
      fun xNext ↦ (boltzmannPartition ρ t s costToGoNext q xNext)⁻¹
    let WStar := optimalTestChannel ρ t s costToGoNext q
    IsDualMultiplier src t belief ρ s costToGoNext lamStar ∧
      s * D_stage +
          ∑ xNext : X t.succ,
            (beliefPredictedInput src t belief xNext).toReal * Real.log (lamStar xNext) =
        stageLagrangian src ρ t belief s D_stage costToGoNext WStar ∧
      s * D_stage +
          ∑ xNext : X t.succ,
            (beliefPredictedInput src t belief xNext).toReal * Real.log (lamStar xNext) =
        dpCostToGo src ρ t belief s D_stage costToGoNext := by
  intro lamStar WStar
  have hdual : IsDualMultiplier src t belief ρ s costToGoNext lamStar :=
    isDualMultiplier_inv_boltzmannPartition src ρ t belief s costToGoNext q hct
  have hval : s * D_stage +
      ∑ xNext : X t.succ,
        (beliefPredictedInput src t belief xNext).toReal * Real.log (lamStar xNext) =
      stageFreeEnergy src ρ t belief s D_stage costToGoNext q := by
    rw [stageFreeEnergy_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun xNext _ ↦ ?_
    simp [lamStar, Real.log_inv]
  have hlag : stageFreeEnergy src ρ t belief s D_stage costToGoNext q =
      stageLagrangian src ρ t belief s D_stage costToGoNext WStar := by
    rw [stageFreeEnergy_eq_doubleMinObj]
    have hq : doubleMinObj src ρ t belief s D_stage costToGoNext WStar q =
        doubleMinObj src ρ t belief s D_stage costToGoNext WStar
          (optimalOutputDist src t belief WStar) := by
      rw [hfp]
    exact hq.trans (doubleMinObj_optimalOutputDist_eq_stageLagrangian src ρ t belief s D_stage
      costToGoNext WStar)
  have hle := dualMultiplier_le_dpCostToGo src ρ t belief s D_stage costToGoNext hdual
    (fun xNext _ ↦ inv_pos.2 (boltzmannPartition_pos ρ t s costToGoNext q xNext))
  have hge := dpCostToGo_le_stageLagrangian src ρ t belief s D_stage costToGoNext WStar
  refine ⟨hdual, hval.trans hlag, le_antisymm hle ?_⟩
  rw [hval, hlag]
  exact hge

/-- Upper-bound stopping-criterion term
$T_{U_t}[y_{t-1}, P_t^o] = \sum_{y_t} P_t(y_t \mid y_{t-1}) c_t(y_t) \log c_t(y_t)$
(`\eqref{CostToGo-upper-bound}`). -/
def stoppingUpperTerm (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) : ℝ :=
  ∑ yNext : Y t.succ,
    (q yNext).toReal * amMarginalMultiplier src ρ t belief s costToGoNext q yNext *
      Real.log (amMarginalMultiplier src ρ t belief s costToGoNext q yNext)

lemma stoppingUpperTerm_def (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) :
    stoppingUpperTerm src ρ t belief s costToGoNext q =
      ∑ yNext : Y t.succ,
        (q yNext).toReal * amMarginalMultiplier src ρ t belief s costToGoNext q yNext *
          Real.log (amMarginalMultiplier src ρ t belief s costToGoNext q yNext) := rfl

/-- Exact KL-divergence representation $T_{U_t} = D_{\mathrm{KL}}(q_{W_q} \Vert q)$. -/
theorem stoppingUpperTerm_eq_discreteKLDiv (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) :
    stoppingUpperTerm src ρ t belief s costToGoNext q =
      discreteKLDiv
        (fun yNext ↦
          (optimalOutputDist src t belief (optimalTestChannel ρ t s costToGoNext q) yNext).toReal)
        (fun yNext ↦ (q yNext).toReal) := by
  rw [stoppingUpperTerm_def, discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun yNext _ ↦ ?_
  rw [toReal_optimalOutputDist_optimalTestChannel]
  by_cases hqy : (q yNext).toReal = 0
  · simp [hqy]
  · rw [mul_div_cancel_left₀ _ hqy]

theorem stoppingUpperTerm_nonneg (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) :
    0 ≤ stoppingUpperTerm src ρ t belief s costToGoNext q := by
  rw [stoppingUpperTerm_eq_discreteKLDiv]
  refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (optimalOutputDist src t belief (optimalTestChannel ρ t s costToGoNext q)).sum_toReal_eq_one
    q.sum_toReal_eq_one fun yNext hqy ↦ ?_
  rw [toReal_optimalOutputDist_optimalTestChannel, hqy, zero_mul]

/-- Lower-bound stopping-criterion term
$T_{L_t}[y_{t-1}, P_t^o] = \max_{y_t \in \mathcal{Y}_t} \log c_t(y_t)$
(`\eqref{CostToGo-lower-bound}`). -/
def stoppingLowerTerm (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun yNext : Y t.succ ↦
    Real.log (amMarginalMultiplier src ρ t belief s costToGoNext q yNext)

lemma stoppingLowerTerm_def (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) :
    stoppingLowerTerm src ρ t belief s costToGoNext q =
      Finset.univ.sup' Finset.univ_nonempty fun yNext : Y t.succ ↦
        Real.log (amMarginalMultiplier src ρ t belief s costToGoNext q yNext) := rfl

lemma log_amMarginalMultiplier_le_stoppingLowerTerm (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n)
    [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) (yNext : Y t.succ) :
    Real.log (amMarginalMultiplier src ρ t belief s costToGoNext q yNext) ≤
      stoppingLowerTerm src ρ t belief s costToGoNext q :=
  Finset.le_sup' (fun y : Y t.succ ↦
    Real.log (amMarginalMultiplier src ρ t belief s costToGoNext q y)) (Finset.mem_univ yNext)

/-- Upper-minus-lower bound stopping gap $T_{L_t} - T_{U_t}$. -/
def stoppingGap (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) : ℝ :=
  stoppingLowerTerm src ρ t belief s costToGoNext q -
    stoppingUpperTerm src ρ t belief s costToGoNext q

lemma stoppingGap_def (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) :
    stoppingGap src ρ t belief s costToGoNext q =
      stoppingLowerTerm src ρ t belief s costToGoNext q -
        stoppingUpperTerm src ρ t belief s costToGoNext q := rfl

/-- Exact upper-bound evaluation identity (`\label{theorem:stopping-criterion}`,
`\eqref{CostToGo-upper-bound}`): for
$W_q = \mathrm{optimalTestChannel}\;\rho\;t\;s\;\mathrm{costToGoNext}\;q$ at
$D_q = \mathrm{beliefCondDistortion}\;\mathrm{src}\;\rho\;t\;\mathrm{belief}\;W_q$,
$\mathrm{stageAMRate}\;\mathrm{src}\;t\;\mathrm{belief}\;\mathrm{costToGoNext}\;W_q =
s D_q - \sum_{x_t} P_t^{\mathrm{M}o}(x_t) \log Z_t(q, x_t) - T_{U_t}$. -/
theorem stageAMRate_optimalTestChannel_eq (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) :
    let Wq := optimalTestChannel ρ t s costToGoNext q
    let Dq := beliefCondDistortion src ρ t belief Wq
    stageAMRate src t belief costToGoNext Wq =
      s * Dq -
        (∑ xNext : X t.succ,
          (beliefPredictedInput src t belief xNext).toReal *
            Real.log (boltzmannPartition ρ t s costToGoNext q xNext)) -
        stoppingUpperTerm src ρ t belief s costToGoNext q := by
  intro Wq Dq
  have hdom : ∀ yNext : Y t.succ, optimalOutputDist src t belief Wq yNext ≠ 0 → q yNext ≠ 0 := by
    intro yNext hy
    have hmem : yNext ∈ (optimalOutputDist src t belief
        (optimalTestChannel ρ t s costToGoNext q)).support :=
      (PMF.mem_support_iff _ yNext).2 hy
    rw [optimalOutputDist_def, optimalTestChannel_eq_baChannelStep,
      support_channelOutputPMF_baChannelStep, PMF.mem_support_iff] at hmem
    exact hmem
  have h1 := doubleMinObj_eq_stageLagrangian_add_klDiv src ρ t belief s Dq costToGoNext Wq hdom
  have h2 := doubleMinObj_optimalTestChannel_eq src ρ t belief s Dq costToGoNext q
  have h3 := stageLagrangian_eq_stageAMRate_sub src ρ t belief s Dq costToGoNext Wq
  have h4 := stoppingUpperTerm_eq_discreteKLDiv src ρ t belief s costToGoNext q
  rw [stageAMDistortion_def, sub_self, mul_zero, sub_zero] at h3
  change doubleMinObj src ρ t belief s Dq costToGoNext Wq q = _ at h2
  linarith

private lemma stoppingLowerBound_le_stageAMRate_of_feasible (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n)
    [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) {s D : ℝ} (hs : s ≤ 0)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ))
    {W : DiscreteChannel (X t.succ) (Y t.succ)}
    (hfeas : beliefCondDistortion src ρ t belief W ≤ D) :
    s * D -
        (∑ xNext : X t.succ,
          (beliefPredictedInput src t belief xNext).toReal *
            Real.log (boltzmannPartition ρ t s costToGoNext q xNext)) -
        stoppingLowerTerm src ρ t belief s costToGoNext q ≤
      stageAMRate src t belief costToGoNext W := by
  let M := Real.exp (stoppingLowerTerm src ρ t belief s costToGoNext q)
  have hM_pos : 0 < M := Real.exp_pos _
  let lam : X t.succ → ℝ :=
    fun xNext ↦ (M * boltzmannPartition ρ t s costToGoNext q xNext)⁻¹
  have hlam : IsDualMultiplier src t belief ρ s costToGoNext lam := by
    refine ⟨fun xNext ↦ inv_nonneg.2
      (mul_pos hM_pos (boltzmannPartition_pos ρ t s costToGoNext q xNext)).le, fun yNext ↦ ?_⟩
    have hsum_eq : (∑ xNext : X t.succ,
        (beliefPredictedInput src t belief xNext).toReal * lam xNext *
          boltzmannKernel ρ t s costToGoNext xNext yNext) =
        M⁻¹ * amMarginalMultiplier src ρ t belief s costToGoNext q yNext := by
      rw [amMarginalMultiplier_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xNext _ ↦ ?_
      simp only [lam, mul_inv]
      ring
    rw [hsum_eq]
    have hct_le : amMarginalMultiplier src ρ t belief s costToGoNext q yNext ≤ M := by
      rw [← Real.exp_log (amMarginalMultiplier_pos src ρ t belief s costToGoNext q yNext)]
      exact Real.exp_le_exp.2
        (log_amMarginalMultiplier_le_stoppingLowerTerm src ρ t belief s costToGoNext q yNext)
    calc M⁻¹ * amMarginalMultiplier src ρ t belief s costToGoNext q yNext
        ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hct_le (inv_nonneg.2 hM_pos.le)
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  have hdual := dualMultiplier_le_stageAMRate_of_feasible src ρ t belief hs costToGoNext hlam
    (fun xNext _ ↦ inv_pos.2
      (mul_pos hM_pos (boltzmannPartition_pos ρ t s costToGoNext q xNext))) hfeas
  have hlog_sum :
      ∑ xNext : X t.succ,
        (beliefPredictedInput src t belief xNext).toReal * Real.log (lam xNext) =
      -(∑ xNext : X t.succ,
          (beliefPredictedInput src t belief xNext).toReal *
            Real.log (boltzmannPartition ρ t s costToGoNext q xNext)) -
        stoppingLowerTerm src ρ t belief s costToGoNext q := by
    have hterm : ∀ xNext : X t.succ,
        (beliefPredictedInput src t belief xNext).toReal * Real.log (lam xNext) =
          -((beliefPredictedInput src t belief xNext).toReal *
            Real.log (boltzmannPartition ρ t s costToGoNext q xNext)) -
          (beliefPredictedInput src t belief xNext).toReal *
            stoppingLowerTerm src ρ t belief s costToGoNext q := fun xNext ↦ by
      simp only [lam, M, Real.log_inv,
        Real.log_mul (Real.exp_pos _).ne'
          (boltzmannPartition_pos ρ t s costToGoNext q xNext).ne',
        Real.log_exp]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
      (beliefPredictedInput src t belief).sum_toReal_eq_one, one_mul]
  linarith

/-- Lower bound (`\label{theorem:stopping-criterion}`, `\eqref{CostToGo-lower-bound}`) on the
primal stagewise rate-distortion cost-to-go function `stageRateDistortion`: for any `s ≤ 0`, `D`,
and feasible channel set `{ W | beliefCondDistortion src ρ t belief W ≤ D }.Nonempty`,
$s D - \sum_{x_t} P_t^{\mathrm{M}o}(x_t) \log Z_t(q, x_t) - T_{L_t} \le R_t(D)$. -/
theorem stoppingLowerBound_le_stageRateDistortion (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n)
    [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) {s D : ℝ} (hs : s ≤ 0)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ))
    (hnonempty : { W : DiscreteChannel (X t.succ) (Y t.succ) |
      beliefCondDistortion src ρ t belief W ≤ D }.Nonempty) :
    s * D -
        (∑ xNext : X t.succ,
          (beliefPredictedInput src t belief xNext).toReal *
            Real.log (boltzmannPartition ρ t s costToGoNext q xNext)) -
        stoppingLowerTerm src ρ t belief s costToGoNext q ≤
      stageRateDistortion src ρ t belief costToGoNext D := by
  obtain ⟨W₀, hW₀⟩ := hnonempty
  rw [stageRateDistortion_def]
  refine le_csInf ⟨stageAMRate src t belief costToGoNext W₀, W₀, hW₀, rfl⟩ ?_
  rintro _ ⟨W, hfeas, rfl⟩
  exact stoppingLowerBound_le_stageAMRate_of_feasible src ρ t belief hs costToGoNext q hfeas

/-- **Theorem 6 (`\label{theorem:stopping-criterion}`, `\eqref{CostToGo-upper-bound}`,
`\eqref{CostToGo-lower-bound}`, `\eqref{distortion-point-s}`)**: for any $s \le 0$ and output
marginal $q$, at $W_q = \mathrm{optimalTestChannel}\;\rho\;t\;s\;\mathrm{costToGoNext}\;q$ and
$D_q = \mathrm{beliefCondDistortion}\;\mathrm{src}\;\rho\;t\;\mathrm{belief}\;W_q$,
$R_t(D_q) = \mathrm{stageRateDistortion}\;\dots\;D_q$ satisfies both Eq. (24) and Eq. (25). -/
theorem stoppingBounds_at_optimalDistortion (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n)
    [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) {s : ℝ} (hs : s ≤ 0)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) :
    let Wq := optimalTestChannel ρ t s costToGoNext q
    let Dq := beliefCondDistortion src ρ t belief Wq
    (s * Dq -
        (∑ xNext : X t.succ,
          (beliefPredictedInput src t belief xNext).toReal *
            Real.log (boltzmannPartition ρ t s costToGoNext q xNext)) -
        stoppingLowerTerm src ρ t belief s costToGoNext q ≤
      stageRateDistortion src ρ t belief costToGoNext Dq) ∧
    (stageRateDistortion src ρ t belief costToGoNext Dq ≤
      s * Dq -
        (∑ xNext : X t.succ,
          (beliefPredictedInput src t belief xNext).toReal *
            Real.log (boltzmannPartition ρ t s costToGoNext q xNext)) -
        stoppingUpperTerm src ρ t belief s costToGoNext q) := by
  intro Wq Dq
  refine ⟨stoppingLowerBound_le_stageRateDistortion src ρ t belief hs costToGoNext q
    ⟨Wq, show beliefCondDistortion src ρ t belief Wq ≤ Dq from le_rfl⟩, ?_⟩
  have hle := stageRateDistortion_le_stageAMRate src ρ t belief costToGoNext (W := Wq) le_rfl
  have heq := stageAMRate_optimalTestChannel_eq src ρ t belief s costToGoNext q
  change stageAMRate src t belief costToGoNext Wq = _ at heq
  linarith

/-- Inequality $T_{U_t} \le T_{L_t}$. -/
theorem stoppingUpperTerm_le_stoppingLowerTerm (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n)
    [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) :
    stoppingUpperTerm src ρ t belief s costToGoNext q ≤
      stoppingLowerTerm src ρ t belief s costToGoNext q := by
  calc stoppingUpperTerm src ρ t belief s costToGoNext q
      ≤ ∑ yNext : Y t.succ,
          (q yNext).toReal * amMarginalMultiplier src ρ t belief s costToGoNext q yNext *
            stoppingLowerTerm src ρ t belief s costToGoNext q := by
        refine Finset.sum_le_sum fun yNext _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (log_amMarginalMultiplier_le_stoppingLowerTerm src ρ t belief s costToGoNext q yNext)
          (mul_nonneg ENNReal.toReal_nonneg
            (amMarginalMultiplier_nonneg src ρ t belief s costToGoNext q yNext))
    _ = (∑ yNext : Y t.succ,
          (q yNext).toReal * amMarginalMultiplier src ρ t belief s costToGoNext q yNext) *
          stoppingLowerTerm src ρ t belief s costToGoNext q := by
        rw [Finset.sum_mul]
    _ = stoppingLowerTerm src ρ t belief s costToGoNext q := by
        rw [sum_mul_amMarginalMultiplier_eq_one, one_mul]

/-- Nonnegativity of the true upper-minus-lower bound gap $T_{L_t} - T_{U_t} \ge 0$. -/
theorem stoppingGap_nonneg (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) :
    0 ≤ stoppingGap src ρ t belief s costToGoNext q :=
  sub_nonneg.2 (stoppingUpperTerm_le_stoppingLowerTerm src ρ t belief s costToGoNext q)

/-- Nonpositivity $T_{U_t} - T_{L_t} \le 0$ of the reversed expression written in line 461 of
`arXiv:2411.11698v1`. -/
theorem stoppingUpperTerm_sub_stoppingLowerTerm_nonpos (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n)
    [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) :
    stoppingUpperTerm src ρ t belief s costToGoNext q -
      stoppingLowerTerm src ρ t belief s costToGoNext q ≤ 0 :=
  sub_nonpos.2 (stoppingUpperTerm_le_stoppingLowerTerm src ρ t belief s costToGoNext q)

/-- Vanishing of `stoppingGap` characterizes $c_t(y_t) \le 1$ globally (and hence $c_t(y_t) = 1$ on
$\mathrm{supp}(q)$). -/
theorem stoppingGap_eq_zero_iff (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) :
    stoppingGap src ρ t belief s costToGoNext q = 0 ↔
      ∀ yNext : Y t.succ, amMarginalMultiplier src ρ t belief s costToGoNext q yNext ≤ 1 := by
  constructor
  · intro hgap
    have heq : stoppingUpperTerm src ρ t belief s costToGoNext q =
        stoppingLowerTerm src ρ t belief s costToGoNext q :=
      (sub_eq_zero.1 hgap).symm
    have hTL_nonpos : stoppingLowerTerm src ρ t belief s costToGoNext q ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hdiff_zero :
          ∑ yNext : Y t.succ,
            (q yNext).toReal * amMarginalMultiplier src ρ t belief s costToGoNext q yNext *
              (stoppingLowerTerm src ρ t belief s costToGoNext q -
                Real.log (amMarginalMultiplier src ρ t belief s costToGoNext q yNext)) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          sum_mul_amMarginalMultiplier_eq_one, one_mul, ← stoppingUpperTerm_def, heq, sub_self]
      have hsupp_eq : ∀ yNext : Y t.succ, q yNext ≠ 0 →
          amMarginalMultiplier src ρ t belief s costToGoNext q yNext =
            Real.exp (stoppingLowerTerm src ρ t belief s costToGoNext q) := by
        intro yNext hqy
        have hzero_term := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
          mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
            (amMarginalMultiplier_nonneg src ρ t belief s costToGoNext q y))
            (sub_nonneg.2
              (log_amMarginalMultiplier_le_stoppingLowerTerm src ρ t belief s costToGoNext q y))).1
          hdiff_zero yNext (Finset.mem_univ yNext)
        have hq_pos : 0 < (q yNext).toReal := ENNReal.toReal_pos hqy (q.apply_ne_top yNext)
        have hc_pos : 0 < amMarginalMultiplier src ρ t belief s costToGoNext q yNext :=
          amMarginalMultiplier_pos src ρ t belief s costToGoNext q yNext
        rcases mul_eq_zero.mp hzero_term with h1 | h2
        · exfalso; exact (mul_pos hq_pos hc_pos).ne' h1
        · have hlog_eq : Real.log (amMarginalMultiplier src ρ t belief s costToGoNext q yNext) =
              stoppingLowerTerm src ρ t belief s costToGoNext q :=
            (sub_eq_zero.1 h2).symm
          rw [← Real.exp_log hc_pos, hlog_eq]
      have hsum_gt : 1 < ∑ yNext : Y t.succ,
          (q yNext).toReal * amMarginalMultiplier src ρ t belief s costToGoNext q yNext := by
        calc (1 : ℝ) = (∑ yNext : Y t.succ, (q yNext).toReal) * 1 := by
              rw [q.sum_toReal_eq_one, one_mul]
          _ < (∑ yNext : Y t.succ, (q yNext).toReal) *
                Real.exp (stoppingLowerTerm src ρ t belief s costToGoNext q) := by
              rw [q.sum_toReal_eq_one, one_mul, one_mul]
              exact Real.one_lt_exp_iff.2 hpos
          _ = ∑ yNext : Y t.succ,
                (q yNext).toReal * amMarginalMultiplier src ρ t belief s costToGoNext q yNext := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun yNext _ ↦ ?_
              by_cases hqy : q yNext = 0
              · simp [hqy]
              · rw [hsupp_eq yNext hqy]
      linarith [sum_mul_amMarginalMultiplier_eq_one src ρ t belief s costToGoNext q]
    intro yNext
    have hlog_le : Real.log (amMarginalMultiplier src ρ t belief s costToGoNext q yNext) ≤ 0 :=
      (log_amMarginalMultiplier_le_stoppingLowerTerm src ρ t belief s costToGoNext q yNext).trans
        hTL_nonpos
    exact (Real.log_le_iff_le_exp
      (amMarginalMultiplier_pos src ρ t belief s costToGoNext q yNext)).1 hlog_le |>.trans
      (by simp)
  · intro hct
    have hTL_nonpos : stoppingLowerTerm src ρ t belief s costToGoNext q ≤ 0 := by
      rw [stoppingLowerTerm_def, Finset.sup'_le_iff]
      intro yNext _
      exact Real.log_nonpos
        (amMarginalMultiplier_nonneg src ρ t belief s costToGoNext q yNext) (hct yNext)
    have hTU_nn := stoppingUpperTerm_nonneg src ρ t belief s costToGoNext q
    have hle := stoppingUpperTerm_le_stoppingLowerTerm src ρ t belief s costToGoNext q
    rw [stoppingGap_def]
    linarith

/-- On any full-support distribution `q`, `stoppingGap = 0` iff $c_t(y_t) = 1$ everywhere. -/
theorem stoppingGap_eq_zero_iff_of_ne_zero (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) {q : PMF (Y t.succ)}
    (hq : ∀ yNext : Y t.succ, q yNext ≠ 0) :
    stoppingGap src ρ t belief s costToGoNext q = 0 ↔
      ∀ yNext : Y t.succ, amMarginalMultiplier src ρ t belief s costToGoNext q yNext = 1 := by
  rw [stoppingGap_eq_zero_iff]
  refine ⟨fun hle yNext ↦ ?_, fun heq yNext ↦ (heq yNext).le⟩
  have hsum : ∑ y : Y t.succ,
      (q y).toReal * (1 - amMarginalMultiplier src ρ t belief s costToGoNext q y) = 0 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, q.sum_toReal_eq_one,
      sum_mul_amMarginalMultiplier_eq_one, sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 (hle y))).1 hsum yNext (Finset.mem_univ yNext)
  have hq_pos : 0 < (q yNext).toReal := ENNReal.toReal_pos (hq yNext) (q.apply_ne_top yNext)
  rcases mul_eq_zero.mp hzero with h1 | h2
  · exfalso; exact hq_pos.ne' h1
  · linarith

private lemma amMarginalMultiplier_tendsto_of_tendsto_pmf (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ) (costToGoNext : Y t.succ → ℝ)
    {qSeq : ℕ → PMF (Y t.succ)} {qStar : PMF (Y t.succ)}
    (hconv : ∀ yNext : Y t.succ,
      Filter.Tendsto (fun k ↦ (qSeq k yNext).toReal) Filter.atTop (nhds (qStar yNext).toReal))
    (yNext : Y t.succ) :
    Filter.Tendsto
      (fun k ↦ amMarginalMultiplier src ρ t belief s costToGoNext (qSeq k) yNext)
      Filter.atTop
      (nhds (amMarginalMultiplier src ρ t belief s costToGoNext qStar yNext)) := by
  simp_rw [amMarginalMultiplier_def]
  refine tendsto_sum_finset_sc Finset.univ fun xNext _ ↦ tendsto_const_nhds.mul ?_
  have hZ_conv :
      Filter.Tendsto (fun k ↦ boltzmannPartition ρ t s costToGoNext (qSeq k) xNext)
        Filter.atTop (nhds (boltzmannPartition ρ t s costToGoNext qStar xNext)) := by
    simp_rw [boltzmannPartition_eq_sc]
    exact tendsto_sum_finset_sc Finset.univ fun y' _ ↦ (hconv y').mul_const _
  exact tendsto_const_nhds.div hZ_conv (boltzmannPartition_pos ρ t s costToGoNext qStar xNext).ne'

private lemma stoppingUpperTerm_tendsto_of_tendsto_pmf (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ) (costToGoNext : Y t.succ → ℝ)
    {qSeq : ℕ → PMF (Y t.succ)} {qStar : PMF (Y t.succ)}
    (hconv : ∀ yNext : Y t.succ,
      Filter.Tendsto (fun k ↦ (qSeq k yNext).toReal) Filter.atTop (nhds (qStar yNext).toReal)) :
    Filter.Tendsto
      (fun k ↦ stoppingUpperTerm src ρ t belief s costToGoNext (qSeq k))
      Filter.atTop
      (nhds (stoppingUpperTerm src ρ t belief s costToGoNext qStar)) := by
  simp_rw [stoppingUpperTerm_def]
  refine tendsto_sum_finset_sc Finset.univ fun yNext _ ↦ ?_
  have hc := amMarginalMultiplier_tendsto_of_tendsto_pmf src ρ t belief s costToGoNext hconv yNext
  have hlog : Filter.Tendsto
      (fun k ↦ Real.log (amMarginalMultiplier src ρ t belief s costToGoNext (qSeq k) yNext))
      Filter.atTop
      (nhds (Real.log (amMarginalMultiplier src ρ t belief s costToGoNext qStar yNext))) := by
    change Filter.Tendsto (Real.log ∘ fun k ↦
        amMarginalMultiplier src ρ t belief s costToGoNext (qSeq k) yNext)
      Filter.atTop
      (nhds (Real.log (amMarginalMultiplier src ρ t belief s costToGoNext qStar yNext)))
    exact (Real.continuousAt_log
      (amMarginalMultiplier_pos src ρ t belief s costToGoNext qStar yNext).ne').tendsto.comp hc
  exact ((hconv yNext).mul hc).mul hlog

private lemma stoppingLowerTerm_tendsto_of_tendsto_pmf (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n)
    [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ) (costToGoNext : Y t.succ → ℝ)
    {qSeq : ℕ → PMF (Y t.succ)} {qStar : PMF (Y t.succ)}
    (hconv : ∀ yNext : Y t.succ,
      Filter.Tendsto (fun k ↦ (qSeq k yNext).toReal) Filter.atTop (nhds (qStar yNext).toReal)) :
    Filter.Tendsto
      (fun k ↦ stoppingLowerTerm src ρ t belief s costToGoNext (qSeq k))
      Filter.atTop
      (nhds (stoppingLowerTerm src ρ t belief s costToGoNext qStar)) := by
  simp_rw [stoppingLowerTerm_def]
  refine finset_sup'_tendsto Finset.univ Finset.univ_nonempty fun yNext _ ↦ ?_
  have hc := amMarginalMultiplier_tendsto_of_tendsto_pmf src ρ t belief s costToGoNext hconv yNext
  change Filter.Tendsto (Real.log ∘ fun k ↦
      amMarginalMultiplier src ρ t belief s costToGoNext (qSeq k) yNext)
    Filter.atTop
    (nhds (Real.log (amMarginalMultiplier src ρ t belief s costToGoNext qStar yNext)))
  exact (Real.continuousAt_log
    (amMarginalMultiplier_pos src ρ t belief s costToGoNext qStar yNext).ne').tendsto.comp hc

private lemma amMarginalMultiplier_le_one_at_am_limit (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ) (costToGoNext : Y t.succ → ℝ)
    {q₀ : PMF (Y t.succ)} (hq₀ : ∀ yNext : Y t.succ, q₀ yNext ≠ 0)
    {qStar : PMF (Y t.succ)}
    (hfp : optimalOutputDist src t belief (optimalTestChannel ρ t s costToGoNext qStar) = qStar)
    (hconv : ∀ yNext : Y t.succ,
      Filter.Tendsto
        (fun k ↦ (stageAMOutputIter src ρ t belief s costToGoNext q₀ k yNext).toReal)
        Filter.atTop (nhds (qStar yNext).toReal)) :
    ∀ yNext : Y t.succ,
      amMarginalMultiplier src ρ t belief s costToGoNext qStar yNext ≤ 1 := by
  intro y₀
  by_contra hnot
  have hgt : 1 < amMarginalMultiplier src ρ t belief s costToGoNext qStar y₀ := lt_of_not_ge hnot
  let qSeq := stageAMOutputIter src ρ t belief s costToGoNext q₀
  have hc := amMarginalMultiplier_tendsto_of_tendsto_pmf src ρ t belief s costToGoNext hconv y₀
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hc
    (amMarginalMultiplier src ρ t belief s costToGoNext qStar y₀ - 1) (sub_pos.2 hgt)
  have hc_ge : ∀ k ≥ K, 1 ≤ amMarginalMultiplier src ρ t belief s costToGoNext (qSeq k) y₀ := by
    intro k hk
    have hd := abs_lt.1 (by simpa only [Real.dist_eq] using hK k hk)
    linarith
  have hmono : ∀ m : ℕ, (qSeq K y₀).toReal ≤ (qSeq (K + m) y₀).toReal := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [← Nat.add_assoc, show qSeq (K + m + 1) = optimalOutputDist src t belief
          (optimalTestChannel ρ t s costToGoNext (qSeq (K + m))) from rfl,
        toReal_optimalOutputDist_optimalTestChannel]
      exact ih.trans (le_mul_of_one_le_right ENNReal.toReal_nonneg
        (hc_ge (K + m) (Nat.le_add_right K m)))
  have hqK_pos : 0 < (qSeq K y₀).toReal := ENNReal.toReal_pos
    (stageAMOutputIter_ne_zero src ρ t belief s costToGoNext hq₀ K y₀)
    ((qSeq K).apply_ne_top y₀)
  have hlim : (qSeq K y₀).toReal ≤ (qStar y₀).toReal := by
    by_contra hlt
    have hpos : 0 < (qSeq K y₀).toReal - (qStar y₀).toReal := sub_pos.2 (lt_of_not_ge hlt)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (hconv y₀) _ hpos
    have hm := abs_lt.1 (by simpa only [Real.dist_eq] using hM (K + M) (Nat.le_add_left M K))
    linarith [hmono M]
  have hqStar_pos : 0 < (qStar y₀).toReal := lt_of_lt_of_le hqK_pos hlim
  have hmul_eq : (qStar y₀).toReal =
      (qStar y₀).toReal * amMarginalMultiplier src ρ t belief s costToGoNext qStar y₀ := by
    have hev := congrArg (fun p : PMF (Y t.succ) ↦ (p y₀).toReal) hfp
    rw [toReal_optimalOutputDist_optimalTestChannel] at hev
    exact hev.symm
  have hlt := lt_mul_of_one_lt_right hqStar_pos hgt
  linarith

/-- Convergence of the stopping gap `stoppingGap ... (stageAMOutputIter ... q₀ k)` to `0` along
any full-support AM sequence (Algorithm 1). -/
theorem tendsto_stoppingGap_zero (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ) (costToGoNext : Y t.succ → ℝ)
    {q₀ : PMF (Y t.succ)} (hq₀ : ∀ yNext : Y t.succ, q₀ yNext ≠ 0) :
    Filter.Tendsto
      (fun k ↦ stoppingGap src ρ t belief s costToGoNext
        (stageAMOutputIter src ρ t belief s costToGoNext q₀ k))
      Filter.atTop (nhds 0) := by
  obtain ⟨qStar, hfp, hq_conv, _⟩ := theorem_stageAM_convergence src ρ t belief s costToGoNext hq₀
  have hct := amMarginalMultiplier_le_one_at_am_limit src ρ t belief s costToGoNext hq₀ hfp hq_conv
  have hgap_zero : stoppingGap src ρ t belief s costToGoNext qStar = 0 :=
    (stoppingGap_eq_zero_iff src ρ t belief s costToGoNext qStar).2 hct
  have hTL := stoppingLowerTerm_tendsto_of_tendsto_pmf src ρ t belief s costToGoNext hq_conv
  have hTU := stoppingUpperTerm_tendsto_of_tendsto_pmf src ρ t belief s costToGoNext hq_conv
  simp_rw [stoppingGap_def]
  rw [← hgap_zero, stoppingGap_def]
  exact hTL.sub hTU

/-- Finite-step tolerance termination for Algorithm 1: for any
error tolerance `0 < ε` and full-support initialization `q₀`, the stagewise alternating
minimization reaches `stoppingGap ≤ ε` at some finite step `k : ℕ`. -/
theorem exists_stoppingGap_le (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ) (costToGoNext : Y t.succ → ℝ)
    {q₀ : PMF (Y t.succ)} (hq₀ : ∀ yNext : Y t.succ, q₀ yNext ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      stoppingGap src ρ t belief s costToGoNext
        (stageAMOutputIter src ρ t belief s costToGoNext q₀ k) ≤ ε := by
  have htend := tendsto_stoppingGap_zero src ρ t belief s costToGoNext hq₀
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend ε hε
  refine ⟨N, ?_⟩
  have hd := hN N le_rfl
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (stoppingGap_nonneg src ρ t belief s costToGoNext _)] at hd
  exact hd.le

/-- Exact primal-dual equality `stageRateDistortion = dpCostToGo` at a fixed point `q` satisfying
`c_t(y_t) ≤ 1` when `s ≤ 0`. -/
theorem stageRateDistortion_eq_dpCostToGo_at_fixedPoint (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n)
    [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) {s : ℝ} (hs : s ≤ 0)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ))
    (hfp : optimalOutputDist src t belief (optimalTestChannel ρ t s costToGoNext q) = q)
    (hct : ∀ yNext : Y t.succ, amMarginalMultiplier src ρ t belief s costToGoNext q yNext ≤ 1) :
    let WStar := optimalTestChannel ρ t s costToGoNext q
    let DStar := beliefCondDistortion src ρ t belief WStar
    stageRateDistortion src ρ t belief costToGoNext DStar =
      dpCostToGo src ρ t belief s DStar costToGoNext := by
  intro WStar DStar
  have hge := dpCostToGo_le_stageRateDistortion src ρ t belief hs costToGoNext
    ⟨WStar, show beliefCondDistortion src ρ t belief WStar ≤ DStar from le_rfl⟩
  have hle_rate :=
    stageRateDistortion_le_stageAMRate src ρ t belief costToGoNext (W := WStar) le_rfl
  obtain ⟨_, hlag_eq, hdp_eq⟩ :=
    dualMultiplier_attained_at_fixedPoint src ρ t belief s DStar costToGoNext q hfp hct
  have hsub := stageLagrangian_eq_stageAMRate_sub src ρ t belief s DStar costToGoNext WStar
  rw [stageAMDistortion_def, sub_self, mul_zero, sub_zero] at hsub
  linarith

end StoppingCriterion

end Papers.arxiv_2411_11698
