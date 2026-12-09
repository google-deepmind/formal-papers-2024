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

public import Papers.arxiv_2411_11698.DoubleMinimization

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stagewise Alternating Minimization and Convergence (Theorem 5)

Formalization of Section III.B of `arXiv:2411.11698v1`: the dynamic alternating minimization (AM)
iteration (`\eqref{policy-update}`, `\eqref{output-update}`), monotone Lagrangian descent,
Csiszár–Tusnády telescoping KL bound, and unconditional convergence of output marginals, tilted test
channels, stage distortions, and stagewise cost-to-go rates to a stationary solution on the
stagewise rate-distortion curve (`\label{theorem:convergence}`, `\eqref{CostToGo-belief-policy}`,
`\eqref{Distortion-belief-policy}`).

## Main declarations

- `Papers.arxiv_2411_11698.stageAMOutputIter`, `Papers.arxiv_2411_11698.stageAMChannelIter`,
  `Papers.arxiv_2411_11698.stageAMRate`, `Papers.arxiv_2411_11698.stageAMDistortion`,
  `Papers.arxiv_2411_11698.stageFreeEnergy`: stagewise alternating minimization output and test
  channel sequences (`\eqref{policy-update}`, `\eqref{output-update}`), stagewise rate-plus-cost
  functional (`\eqref{CostToGo-belief-policy}`), stagewise distortion
  (`\eqref{Distortion-belief-policy}`), and Boltzmann free-energy surrogate $W_t(q)$.
- `Papers.arxiv_2411_11698.stageAM_sandwich`,
  `Papers.arxiv_2411_11698.sum_stageFreeEnergy_sub_stageLagrangian_le`,
  `Papers.arxiv_2411_11698.tendsto_stageFreeEnergy_stageAMOutputIter`,
  `Papers.arxiv_2411_11698.tendsto_stageLagrangian_stageAMChannelIter`,
  `Papers.arxiv_2411_11698.tendsto_stageAMOutputIter`,
  `Papers.arxiv_2411_11698.tendsto_stageAMChannelIter`,
  `Papers.arxiv_2411_11698.tendsto_stageAMDistortion`,
  `Papers.arxiv_2411_11698.tendsto_stageAMRate`,
  `Papers.arxiv_2411_11698.theorem_stageAM_convergence`: monotone descent, Csiszár–Tusnády
  telescoping KL bound, and unconditional convergence of all AM iterates
  (Theorem 5).

## Source correspondence

In `main.tex` (`arXiv:2411.11698v1`):
- `\label{theorem:convergence}`, `\eqref{policy-update}`, `\eqref{output-update}`,
  `\eqref{CostToGo-belief-policy}`, `\eqref{Distortion-belief-policy}`:
  `stageAMOutputIter`, `stageAMChannelIter`, `stageAMRate`, `stageAMDistortion`, `stageFreeEnergy`,
  `stageAM_sandwich`, `sum_stageFreeEnergy_sub_stageLagrangian_le`,
  `tendsto_stageFreeEnergy_stageAMOutputIter`, `tendsto_stageLagrangian_stageAMChannelIter`,
  `tendsto_stageAMOutputIter`, `tendsto_stageAMChannelIter`, `tendsto_stageAMDistortion`,
  `tendsto_stageAMRate`, `theorem_stageAM_convergence`.

## Formalization notes

None in this module (the stopping-criterion sign reversal following Theorem 4 is documented in
`Papers/arxiv_2411_11698/StoppingCriterion.lean` and `Papers/arxiv_2411_11698/README.md`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open InformationTheory ProbabilityTheory Set Filter

namespace Papers.arxiv_2411_11698

private lemma toReal_ne_zero_iff_of_ne_top {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    a.toReal ≠ 0 ↔ a ≠ 0 := by
  rw [ne_eq, ENNReal.toReal_eq_zero_iff]
  simp [ha]

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ℕ → ι → ℝ} {g : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (fun k ↦ f k i) atTop (nhds (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f k i) atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-! ### 1. Stagewise Alternating Minimization Updates and Functionals -/

section AlternatingMinimizationDefs

variable {n : ℕ} {X Y : Fin (n + 1) → Type*}

/-- Stagewise alternating minimization output marginal sequence $P_t^{(k)}(y_t \mid y_{t-1})$
(`\eqref{output-update}`) initialized at $P_t^{(0)}(y_t \mid y_{t-1}) = q_0$. -/
def stageAMOutputIter (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (Y t.succ)] (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q₀ : PMF (Y t.succ)) : ℕ → PMF (Y t.succ)
  | 0 => q₀
  | k + 1 =>
    optimalOutputDist src t belief
      (optimalTestChannel ρ t s costToGoNext
        (stageAMOutputIter src ρ t belief s costToGoNext q₀ k))

@[simp] lemma stageAMOutputIter_zero (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (Y t.succ)] (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q₀ : PMF (Y t.succ)) :
    stageAMOutputIter src ρ t belief s costToGoNext q₀ 0 = q₀ := rfl

@[simp] lemma stageAMOutputIter_succ (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (Y t.succ)] (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q₀ : PMF (Y t.succ)) (k : ℕ) :
    stageAMOutputIter src ρ t belief s costToGoNext q₀ (k + 1) =
      optimalOutputDist src t belief
        (optimalTestChannel ρ t s costToGoNext
          (stageAMOutputIter src ρ t belief s costToGoNext q₀ k)) := rfl

/-- Stagewise alternating minimization test channel sequence $P_t^{(k+1)}(y_t \mid y_{t-1}, x_t)$
(`\eqref{policy-update}`) induced by `stageAMOutputIter ... q₀ k`. -/
def stageAMChannelIter (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (Y t.succ)] (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q₀ : PMF (Y t.succ)) (k : ℕ) :
    DiscreteChannel (X t.succ) (Y t.succ) :=
  optimalTestChannel ρ t s costToGoNext
    (stageAMOutputIter src ρ t belief s costToGoNext q₀ k)

lemma stageAMChannelIter_def (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (Y t.succ)] (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q₀ : PMF (Y t.succ)) (k : ℕ) :
    stageAMChannelIter src ρ t belief s costToGoNext q₀ k =
      optimalTestChannel ρ t s costToGoNext
        (stageAMOutputIter src ρ t belief s costToGoNext q₀ k) := rfl

lemma stageAMOutputIter_succ_eq (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (Y t.succ)] (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q₀ : PMF (Y t.succ)) (k : ℕ) :
    stageAMOutputIter src ρ t belief s costToGoNext q₀ (k + 1) =
      optimalOutputDist src t belief
        (stageAMChannelIter src ρ t belief s costToGoNext q₀ k) := rfl

/-- Pointwise test-channel update formula `\eqref{policy-update}`. -/
theorem toReal_stageAMChannelIter_apply (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (Y t.succ)] (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q₀ : PMF (Y t.succ)) (k : ℕ)
    (xNext : X t.succ) (yNext : Y t.succ) :
    (stageAMChannelIter src ρ t belief s costToGoNext q₀ k xNext yNext).toReal =
      (stageAMOutputIter src ρ t belief s costToGoNext q₀ k yNext).toReal *
        boltzmannKernel ρ t s costToGoNext xNext yNext /
        boltzmannPartition ρ t s costToGoNext
          (stageAMOutputIter src ρ t belief s costToGoNext q₀ k) xNext :=
  toReal_optimalTestChannel_apply ρ t s costToGoNext _ xNext yNext

/-- Pointwise output-marginal update formula `\eqref{output-update}`. -/
theorem toReal_stageAMOutputIter_succ_apply (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q₀ : PMF (Y t.succ)) (k : ℕ) (yNext : Y t.succ) :
    (stageAMOutputIter src ρ t belief s costToGoNext q₀ (k + 1) yNext).toReal =
      (stageAMOutputIter src ρ t belief s costToGoNext q₀ k yNext).toReal *
        ∑ xNext : X t.succ,
          (beliefPredictedInput src t belief xNext).toReal *
            boltzmannKernel ρ t s costToGoNext xNext yNext /
            boltzmannPartition ρ t s costToGoNext
              (stageAMOutputIter src ρ t belief s costToGoNext q₀ k) xNext := by
  rw [stageAMOutputIter_succ_eq, toReal_optimalOutputDist_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xNext _ ↦ ?_
  rw [toReal_stageAMChannelIter_apply]
  ring

/-- Full-support initialization (`∀ y, q₀ y ≠ 0`) is preserved along `stageAMOutputIter`. -/
theorem stageAMOutputIter_ne_zero (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (Y t.succ)] (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) {q₀ : PMF (Y t.succ)}
    (hq₀ : ∀ yNext : Y t.succ, q₀ yNext ≠ 0) (k : ℕ) (yNext : Y t.succ) :
    stageAMOutputIter src ρ t belief s costToGoNext q₀ k yNext ≠ 0 := by
  induction k generalizing yNext with
  | zero => exact hq₀ yNext
  | succ k ih =>
    rw [stageAMOutputIter_succ, optimalOutputDist_def, optimalTestChannel_eq_baChannelStep,
      ← PMF.mem_support_iff, support_channelOutputPMF_baChannelStep, PMF.mem_support_iff]
    exact ih yNext

/-- Identification of `stageAMChannelIter` with single-stage `blahutArimotoIter`. -/
theorem stageAMChannelIter_eq_blahutArimotoIter (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q₀ : PMF (Y t.succ)) (k : ℕ) :
    stageAMChannelIter src ρ t belief s costToGoNext q₀ k =
      blahutArimotoIter (beliefPredictedInput src t belief)
        (effDistortion ρ t s costToGoNext) 1
        (stageAMChannelIter src ρ t belief s costToGoNext q₀ 0) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stageAMChannelIter_def, stageAMOutputIter_succ_eq, ih, blahutArimotoIter_succ,
      optimalTestChannel_eq_baChannelStep, optimalOutputDist_eq_baMarginalStep]

/-- Stagewise mutual-information plus future cost-to-go functional
$\mathbb{I}_t[y_{t-1}, P_t^o, W]$ (`\eqref{CostToGo-belief-policy}`). -/
def stageAMRate (src : MarkovSource n X) (t : Fin n)
    [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (costToGoNext : Y t.succ → ℝ)
    (W : DiscreteChannel (X t.succ) (Y t.succ)) : ℝ :=
  beliefCondMutualInfo src t belief W +
    ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
      (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
        costToGoNext yNext

lemma stageAMRate_def (src : MarkovSource n X) (t : Fin n)
    [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (costToGoNext : Y t.succ → ℝ)
    (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    stageAMRate src t belief costToGoNext W =
      beliefCondMutualInfo src t belief W +
        ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
          (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
            costToGoNext yNext := rfl

/-- Expanded double-sum form of `stageAMRate` matching `\eqref{CostToGo-belief-policy}`. -/
theorem stageAMRate_eq_sum (src : MarkovSource n X) (t : Fin n)
    [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (costToGoNext : Y t.succ → ℝ)
    (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    stageAMRate src t belief costToGoNext W =
      ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
        (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
          (Real.log ((W xNext yNext).toReal /
            (optimalOutputDist src t belief W yNext).toReal) + costToGoNext yNext) := by
  rw [stageAMRate_def, beliefCondMutualInfo_def, stageMutualInfoNats_eq_sum, optimalOutputDist_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun xNext _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun yNext _ ↦ by ring

/-- Stagewise conditional distortion functional $D_t[y_{t-1}, P_t^o, W]$
(`\eqref{Distortion-belief-policy}`). -/
def stageAMDistortion (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (W : DiscreteChannel (X t.succ) (Y t.succ)) : ℝ :=
  beliefCondDistortion src ρ t belief W

lemma stageAMDistortion_def (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    stageAMDistortion src ρ t belief W = beliefCondDistortion src ρ t belief W := rfl

lemma stageLagrangian_eq_stageAMRate_sub (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ) (costToGoNext : Y t.succ → ℝ)
    (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    stageLagrangian src ρ t belief s D_stage costToGoNext W =
      stageAMRate src t belief costToGoNext W -
        s * (stageAMDistortion src ρ t belief W - D_stage) := by
  have hlag_def : stageLagrangian src ρ t belief s D_stage costToGoNext W =
      beliefCondMutualInfo src t belief W -
        s * (beliefCondDistortion src ρ t belief W - D_stage) +
        ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
          (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
            costToGoNext yNext := rfl
  rw [hlag_def, stageAMRate_def, stageAMDistortion_def]
  ring

/-- Dual free-energy surrogate
$W_t(q) = s_t D_{\mathrm{stage}} - \sum_{x_t} P_t^{\mathrm{M}o}(x_t) \log Z_t(q, x_t)$
in Theorem 3. -/
def stageFreeEnergy (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) : ℝ :=
  s * D_stage - ∑ xNext : X t.succ,
    (beliefPredictedInput src t belief xNext).toReal *
      Real.log (boltzmannPartition ρ t s costToGoNext q xNext)

lemma stageFreeEnergy_def (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) :
    stageFreeEnergy src ρ t belief s D_stage costToGoNext q =
      s * D_stage - ∑ xNext : X t.succ,
        (beliefPredictedInput src t belief xNext).toReal *
          Real.log (boltzmannPartition ρ t s costToGoNext q xNext) := rfl

lemma stageFreeEnergy_eq_doubleMinObj (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) :
    stageFreeEnergy src ρ t belief s D_stage costToGoNext q =
      doubleMinObj src ρ t belief s D_stage costToGoNext
        (optimalTestChannel ρ t s costToGoNext q) q :=
  (doubleMinObj_optimalTestChannel_eq src ρ t belief s D_stage costToGoNext q).symm

end AlternatingMinimizationDefs

/-! ### 2. Convergence of Stagewise Alternating Minimization (Theorem 3) -/

section Convergence

variable {n : ℕ} {X Y : Fin (n + 1) → Type*}

private lemma channelOutputPMF_ne_zero_of_mul {α β : Type*}
    (p : PMF α) (W : DiscreteChannel α β) (x : α) {y : β}
    (h : (p x).toReal * (W x y).toReal ≠ 0) :
    channelOutputPMF p W y ≠ 0 := by
  have hpx : p x ≠ 0 := fun hp0 ↦ h (by simp [hp0])
  have hwy : W x y ≠ 0 := fun hw0 ↦ h (by simp [hw0])
  rw [channelOutputPMF_def, PMF.bind_apply, ne_eq, tsum_eq_zero_iff]
  push Not
  exact ⟨x, mul_ne_zero hpx hwy⟩

/-- Lower bound $V_t^{(k)} \le W_t(q^{(k)})$ in the alternating minimization sandwich. -/
theorem stageLagrangian_le_stageFreeEnergy_iter (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q₀ : PMF (Y t.succ)) (k : ℕ) :
    stageLagrangian src ρ t belief s D_stage costToGoNext
        (stageAMChannelIter src ρ t belief s costToGoNext q₀ k) ≤
      stageFreeEnergy src ρ t belief s D_stage costToGoNext
        (stageAMOutputIter src ρ t belief s costToGoNext q₀ k) := by
  rw [stageFreeEnergy_eq_doubleMinObj, ← stageAMChannelIter_def]
  refine stageLagrangian_le_doubleMinObj src ρ t belief s D_stage costToGoNext _ fun yNext hy ↦ ?_
  have hmem : yNext ∈ (optimalOutputDist src t belief
      (stageAMChannelIter src ρ t belief s costToGoNext q₀ k)).support :=
    (PMF.mem_support_iff _ yNext).2 hy
  rw [optimalOutputDist_def, stageAMChannelIter_def, optimalTestChannel_eq_baChannelStep,
    support_channelOutputPMF_baChannelStep, PMF.mem_support_iff] at hmem
  exact hmem

/-- Upper bound $W_t(q^{(k+1)}) \le V_t^{(k)}$ in the alternating minimization sandwich. -/
theorem stageFreeEnergy_succ_le_stageLagrangian_iter (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q₀ : PMF (Y t.succ)) (k : ℕ) :
    stageFreeEnergy src ρ t belief s D_stage costToGoNext
        (stageAMOutputIter src ρ t belief s costToGoNext q₀ (k + 1)) ≤
      stageLagrangian src ρ t belief s D_stage costToGoNext
        (stageAMChannelIter src ρ t belief s costToGoNext q₀ k) := by
  rw [stageFreeEnergy_eq_doubleMinObj,
    ← doubleMinObj_optimalOutputDist_eq_stageLagrangian src ρ t belief s D_stage costToGoNext
      (stageAMChannelIter src ρ t belief s costToGoNext q₀ k),
    ← stageAMOutputIter_succ_eq]
  refine doubleMinObj_optimalTestChannel_le src ρ t belief s D_stage costToGoNext _ _
    fun xNext yNext hx hw ↦ ?_
  rw [stageAMOutputIter_succ_eq, optimalOutputDist_def]
  refine channelOutputPMF_ne_zero_of_mul _ _ xNext ?_
  exact mul_ne_zero
    ((toReal_ne_zero_iff_of_ne_top ((beliefPredictedInput src t belief).apply_ne_top xNext)).2 hx)
    ((toReal_ne_zero_iff_of_ne_top
      ((stageAMChannelIter src ρ t belief s costToGoNext q₀ k xNext).apply_ne_top yNext)).2 hw)

/-- Alternating minimization sandwich:
$W_t(q^{(k+1)}) \le V_t^{(k)} \le W_t(q^{(k)})$ and
$V_t^{(k+1)} \le W_t(q^{(k+1)}) \le V_t^{(k)}$. -/
theorem stageAM_sandwich (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q₀ : PMF (Y t.succ)) (k : ℕ) :
    (stageFreeEnergy src ρ t belief s D_stage costToGoNext
        (stageAMOutputIter src ρ t belief s costToGoNext q₀ (k + 1)) ≤
      stageLagrangian src ρ t belief s D_stage costToGoNext
        (stageAMChannelIter src ρ t belief s costToGoNext q₀ k) ∧
      stageLagrangian src ρ t belief s D_stage costToGoNext
        (stageAMChannelIter src ρ t belief s costToGoNext q₀ k) ≤
      stageFreeEnergy src ρ t belief s D_stage costToGoNext
        (stageAMOutputIter src ρ t belief s costToGoNext q₀ k)) ∧
    (stageLagrangian src ρ t belief s D_stage costToGoNext
        (stageAMChannelIter src ρ t belief s costToGoNext q₀ (k + 1)) ≤
      stageFreeEnergy src ρ t belief s D_stage costToGoNext
        (stageAMOutputIter src ρ t belief s costToGoNext q₀ (k + 1)) ∧
      stageFreeEnergy src ρ t belief s D_stage costToGoNext
        (stageAMOutputIter src ρ t belief s costToGoNext q₀ (k + 1)) ≤
      stageLagrangian src ρ t belief s D_stage costToGoNext
        (stageAMChannelIter src ρ t belief s costToGoNext q₀ k)) :=
  ⟨⟨stageFreeEnergy_succ_le_stageLagrangian_iter src ρ t belief s D_stage costToGoNext q₀ k,
    stageLagrangian_le_stageFreeEnergy_iter src ρ t belief s D_stage costToGoNext q₀ k⟩,
   ⟨stageLagrangian_le_stageFreeEnergy_iter src ρ t belief s D_stage costToGoNext q₀ (k + 1),
    stageFreeEnergy_succ_le_stageLagrangian_iter src ρ t belief s D_stage costToGoNext q₀ k⟩⟩

/-- Monotone descent of $V_t^{(k)}$ along `stageAMChannelIter`. -/
theorem antitone_stageLagrangian_stageAMChannelIter (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q₀ : PMF (Y t.succ)) :
    Antitone (fun k ↦ stageLagrangian src ρ t belief s D_stage costToGoNext
      (stageAMChannelIter src ρ t belief s costToGoNext q₀ k)) :=
  antitone_nat_of_succ_le fun k ↦
    (stageAM_sandwich src ρ t belief s D_stage costToGoNext q₀ k).2.1.trans
      (stageAM_sandwich src ρ t belief s D_stage costToGoNext q₀ k).2.2

/-- Monotone descent of $W_t(q^{(k)})$ along `stageAMOutputIter`. -/
theorem antitone_stageFreeEnergy_stageAMOutputIter (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q₀ : PMF (Y t.succ)) :
    Antitone (fun k ↦ stageFreeEnergy src ρ t belief s D_stage costToGoNext
      (stageAMOutputIter src ρ t belief s costToGoNext q₀ k)) :=
  antitone_nat_of_succ_le fun k ↦
    (stageAM_sandwich src ρ t belief s D_stage costToGoNext q₀ k).1.1.trans
      (stageAM_sandwich src ρ t belief s D_stage costToGoNext q₀ k).1.2

private lemma discreteKLDiv_output_le_sum {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (W₁ W₂ : DiscreteChannel α β)
    (hsupp : ∀ x y, p x ≠ 0 → W₁ x y ≠ 0 → W₂ x y ≠ 0) :
    discreteKLDiv (fun y ↦ (channelOutputPMF p W₁ y).toReal)
        (fun y ↦ (channelOutputPMF p W₂ y).toReal) ≤
      ∑ x : α, (p x).toReal *
        discreteKLDiv (fun y ↦ (W₁ x y).toReal) (fun y ↦ (W₂ x y).toReal) := by
  rw [discreteKLDiv_eq_sum]
  simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hq₁ : (channelOutputPMF p W₁ y).toReal = 0
  · have hrow0 : ∀ x : α, (p x).toReal * (W₁ x y).toReal = 0 := by
      rw [toReal_channelOutputPMF_apply] at hq₁
      exact fun x ↦ (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).1 hq₁ x (Finset.mem_univ x)
    simp only [hq₁, zero_mul]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    rcases mul_eq_zero.mp (hrow0 x) with hp0 | hw0
    · simp [hp0]
    · simp [hw0]
  · have hq₁_pos : 0 < (channelOutputPMF p W₁ y).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq₁)
    have hq₁_ne0 : channelOutputPMF p W₁ y ≠ 0 :=
      (toReal_ne_zero_iff_of_ne_top ((channelOutputPMF p W₁).apply_ne_top y)).1 hq₁
    obtain ⟨x₀, hx₀p, hx₀w⟩ := (PMF.mem_support_bind_iff _ _ _).1
      ((PMF.mem_support_iff _ y).2 hq₁_ne0)
    have hq₂_ne0 : channelOutputPMF p W₂ y ≠ 0 :=
      (PMF.mem_support_iff _ y).1 ((PMF.mem_support_bind_iff _ _ _).2
        ⟨x₀, hx₀p, hsupp x₀ y hx₀p hx₀w⟩)
    have hq₂_pos : 0 < (channelOutputPMF p W₂ y).toReal :=
      ENNReal.toReal_pos hq₂_ne0 ((channelOutputPMF p W₂).apply_ne_top y)
    rw [toReal_channelOutputPMF_apply, Finset.sum_mul]
    have hrow_le :
        (∑ x : α, (p x).toReal * (W₁ x y).toReal *
          Real.log ((∑ x', (p x').toReal * (W₁ x' y).toReal) /
            (channelOutputPMF p W₂ y).toReal)) ≤
        ∑ x : α,
          ((p x).toReal * ((W₁ x y).toReal *
              Real.log ((W₁ x y).toReal / (W₂ x y).toReal)) +
            ((p x).toReal * (W₂ x y).toReal *
              ((∑ x', (p x').toReal * (W₁ x' y).toReal) /
                (channelOutputPMF p W₂ y).toReal) -
              (p x).toReal * (W₁ x y).toReal)) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hpw : (p x).toReal * (W₁ x y).toReal = 0
      · rcases mul_eq_zero.mp hpw with hp0 | hw0
        · simp [hp0]
        · simp only [hw0, mul_zero, zero_mul, sub_zero, zero_add]
          exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (div_nonneg (Finset.sum_nonneg fun _ _ ↦
              mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
      · have hpx0 : p x ≠ 0 := fun hp0 ↦ hpw (by simp [hp0])
        have hwy0 : W₁ x y ≠ 0 := fun hw0 ↦ hpw (by simp [hw0])
        have hw₁_pos : 0 < (W₁ x y).toReal := ENNReal.toReal_pos hwy0 ((W₁ x).apply_ne_top y)
        have hw₂_pos : 0 < (W₂ x y).toReal :=
          ENNReal.toReal_pos (hsupp x y hpx0 hwy0) ((W₂ x).apply_ne_top y)
        have hpos : 0 < (p x).toReal * (W₁ x y).toReal :=
          mul_pos (ENNReal.toReal_pos hpx0 (p.apply_ne_top x)) hw₁_pos
        have hlog := Real.log_le_sub_one_of_pos
          (div_pos (mul_pos hw₂_pos hq₁_pos) (mul_pos hw₁_pos hq₂_pos))
        have hlog_eq :
            Real.log ((W₂ x y).toReal * (channelOutputPMF p W₁ y).toReal /
                ((W₁ x y).toReal * (channelOutputPMF p W₂ y).toReal)) =
              Real.log ((channelOutputPMF p W₁ y).toReal / (channelOutputPMF p W₂ y).toReal) -
                Real.log ((W₁ x y).toReal / (W₂ x y).toReal) := by
          rw [Real.log_div (mul_pos hw₂_pos hq₁_pos).ne' (mul_pos hw₁_pos hq₂_pos).ne',
            Real.log_mul hw₂_pos.ne' hq₁_pos.ne', Real.log_mul hw₁_pos.ne' hq₂_pos.ne',
            Real.log_div hq₁_pos.ne' hq₂_pos.ne', Real.log_div hw₁_pos.ne' hw₂_pos.ne']
          ring
        rw [hlog_eq] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        have hsimp : (p x).toReal * (W₁ x y).toReal *
            ((W₂ x y).toReal * (channelOutputPMF p W₁ y).toReal /
              ((W₁ x y).toReal * (channelOutputPMF p W₂ y).toReal) - 1) =
            (p x).toReal * (W₂ x y).toReal *
              ((channelOutputPMF p W₁ y).toReal / (channelOutputPMF p W₂ y).toReal) -
            (p x).toReal * (W₁ x y).toReal := by
          field_simp [hw₁_pos.ne', hq₂_pos.ne']
        have hassoc : (p x).toReal * (W₁ x y).toReal *
            (Real.log ((channelOutputPMF p W₁ y).toReal / (channelOutputPMF p W₂ y).toReal) -
              Real.log ((W₁ x y).toReal / (W₂ x y).toReal)) =
            (p x).toReal * (W₁ x y).toReal *
              Real.log ((channelOutputPMF p W₁ y).toReal / (channelOutputPMF p W₂ y).toReal) -
            (p x).toReal * ((W₁ x y).toReal * Real.log ((W₁ x y).toReal / (W₂ x y).toReal)) := by
          ring
        have hterm :
            (p x).toReal * ((W₁ x) y).toReal *
              Real.log ((∑ x', (p x').toReal * ((W₁ x') y).toReal) /
                (channelOutputPMF p W₂ y).toReal) ≤
            (p x).toReal * (((W₁ x) y).toReal *
              Real.log (((W₁ x) y).toReal / ((W₂ x) y).toReal)) +
            ((p x).toReal * ((W₂ x) y).toReal *
              ((∑ x', (p x').toReal * ((W₁ x') y).toReal) /
                (channelOutputPMF p W₂ y).toReal) -
              (p x).toReal * ((W₁ x) y).toReal) := by
          rw [← toReal_channelOutputPMF_apply p W₁ y]
          linarith
        exact hterm
    have hrem_zero :
        ∑ x : α,
          ((p x).toReal * (W₂ x y).toReal *
            ((∑ x', (p x').toReal * (W₁ x' y).toReal) / (channelOutputPMF p W₂ y).toReal) -
            (p x).toReal * (W₁ x y).toReal) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← toReal_channelOutputPMF_apply,
        mul_div_cancel₀ _ hq₂_pos.ne', sub_self]
    rw [Finset.sum_add_distrib, hrem_zero, add_zero] at hrow_le
    exact hrow_le

/-- Exact single-step Csiszár–Tusnády KL identity for any competing test channel `WStar`. -/
theorem stageFreeEnergy_sub_stageLagrangian_eq_klDiv (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ) (costToGoNext : Y t.succ → ℝ)
    (WStar : DiscreteChannel (X t.succ) (Y t.succ))
    {q : PMF (Y t.succ)} (hq : ∀ yNext : Y t.succ, q yNext ≠ 0) :
    stageFreeEnergy src ρ t belief s D_stage costToGoNext q -
        stageLagrangian src ρ t belief s D_stage costToGoNext WStar =
      discreteKLDiv
          (fun yNext ↦ (optimalOutputDist src t belief WStar yNext).toReal)
          (fun yNext ↦ (q yNext).toReal) -
        ∑ xNext : X t.succ, (beliefPredictedInput src t belief xNext).toReal *
          discreteKLDiv (fun yNext ↦ (WStar xNext yNext).toReal)
            (fun yNext ↦ (optimalTestChannel ρ t s costToGoNext q xNext yNext).toReal) := by
  have h1 := doubleMinObj_eq_stageLagrangian_add_klDiv src ρ t belief s D_stage costToGoNext
    WStar (fun y _ ↦ hq y)
  have h2 := doubleMinObj_eq_baObjective_add src ρ t belief s D_stage costToGoNext WStar q
  have h3 := baObjective_sub_baObjective_baChannelStep_eq_sum_discreteKLDiv
    (beliefPredictedInput src t belief) (effDistortion ρ t s costToGoNext) 1 WStar q
    (fun _ y _ _ ↦ hq y)
  have h4 : baObjective (beliefPredictedInput src t belief) (effDistortion ρ t s costToGoNext) 1
      (baChannelStep (effDistortion ρ t s costToGoNext) 1 q) q + s * D_stage =
      stageFreeEnergy src ρ t belief s D_stage costToGoNext q := by
    rw [← optimalTestChannel_eq_baChannelStep, ← doubleMinObj_eq_baObjective_add,
      stageFreeEnergy_eq_doubleMinObj]
  simp_rw [optimalTestChannel_eq_baChannelStep]
  linarith

/-- One-step Csiszár–Tusnády telescoping inequality along `stageAMOutputIter`. -/
theorem stageFreeEnergy_sub_stageLagrangian_le_klDiv_sub (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ) (costToGoNext : Y t.succ → ℝ)
    (WStar : DiscreteChannel (X t.succ) (Y t.succ))
    {q₀ : PMF (Y t.succ)} (hq₀ : ∀ yNext : Y t.succ, q₀ yNext ≠ 0) (k : ℕ) :
    stageFreeEnergy src ρ t belief s D_stage costToGoNext
        (stageAMOutputIter src ρ t belief s costToGoNext q₀ k) -
      stageLagrangian src ρ t belief s D_stage costToGoNext WStar ≤
    discreteKLDiv
        (fun yNext ↦ (optimalOutputDist src t belief WStar yNext).toReal)
        (fun yNext ↦ (stageAMOutputIter src ρ t belief s costToGoNext q₀ k yNext).toReal) -
      discreteKLDiv
        (fun yNext ↦ (optimalOutputDist src t belief WStar yNext).toReal)
        (fun yNext ↦
          (stageAMOutputIter src ρ t belief s costToGoNext q₀ (k + 1) yNext).toReal) := by
  have hqk := stageAMOutputIter_ne_zero src ρ t belief s costToGoNext hq₀ k
  have hid := stageFreeEnergy_sub_stageLagrangian_eq_klDiv src ρ t belief s D_stage costToGoNext
    WStar hqk
  have hdpi := discreteKLDiv_output_le_sum (beliefPredictedInput src t belief) WStar
    (stageAMChannelIter src ρ t belief s costToGoNext q₀ k) fun x y _ _ ↦ by
      rw [stageAMChannelIter_def, optimalTestChannel_eq_baChannelStep, ← PMF.mem_support_iff,
        support_baChannelStep_eq_support, PMF.mem_support_iff]
      exact hqk y
  rw [← optimalOutputDist_def, ← optimalOutputDist_def, ← stageAMOutputIter_succ_eq,
    stageAMChannelIter_def] at hdpi
  linarith

/-- Csiszár–Tusnády telescoping KL bound: for any competing test
channel `WStar` with $q^* = \mathrm{optimalOutputDist}\;\mathrm{src}\;t\;\mathrm{belief}\;W^*$ and
full-support `q₀`, $\sum_{k=0}^{K-1} (W_t(q^{(k)}) - \mathrm{stageLagrangian}(W^*)) \le
D_{\mathrm{KL}}(q^* \Vert q_0)$. -/
theorem sum_stageFreeEnergy_sub_stageLagrangian_le (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ) (costToGoNext : Y t.succ → ℝ)
    (WStar : DiscreteChannel (X t.succ) (Y t.succ))
    {q₀ : PMF (Y t.succ)} (hq₀ : ∀ yNext : Y t.succ, q₀ yNext ≠ 0) (K : ℕ) :
    ∑ k ∈ Finset.range K,
      (stageFreeEnergy src ρ t belief s D_stage costToGoNext
          (stageAMOutputIter src ρ t belief s costToGoNext q₀ k) -
        stageLagrangian src ρ t belief s D_stage costToGoNext WStar) ≤
      discreteKLDiv
        (fun yNext ↦ (optimalOutputDist src t belief WStar yNext).toReal)
        (fun yNext ↦ (q₀ yNext).toReal) := by
  have hsum :
      ∑ k ∈ Finset.range K,
        (stageFreeEnergy src ρ t belief s D_stage costToGoNext
            (stageAMOutputIter src ρ t belief s costToGoNext q₀ k) -
          stageLagrangian src ρ t belief s D_stage costToGoNext WStar) ≤
      discreteKLDiv
          (fun yNext ↦ (optimalOutputDist src t belief WStar yNext).toReal)
          (fun yNext ↦ (stageAMOutputIter src ρ t belief s costToGoNext q₀ 0 yNext).toReal) -
        discreteKLDiv
          (fun yNext ↦ (optimalOutputDist src t belief WStar yNext).toReal)
          (fun yNext ↦ (stageAMOutputIter src ρ t belief s costToGoNext q₀ K yNext).toReal) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hstep := stageFreeEnergy_sub_stageLagrangian_le_klDiv_sub src ρ t belief s D_stage
        costToGoNext WStar hq₀ K
      linarith
  have hkl_nn : 0 ≤ discreteKLDiv
      (fun yNext ↦ (optimalOutputDist src t belief WStar yNext).toReal)
      (fun yNext ↦ (stageAMOutputIter src ρ t belief s costToGoNext q₀ K yNext).toReal) := by
    refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (optimalOutputDist src t belief WStar).sum_toReal_eq_one
      (stageAMOutputIter src ρ t belief s costToGoNext q₀ K).sum_toReal_eq_one
      fun yNext hq0 ↦ ?_
    exfalso
    exact ((toReal_ne_zero_iff_of_ne_top
      ((stageAMOutputIter src ρ t belief s costToGoNext q₀ K).apply_ne_top yNext)).2
      (stageAMOutputIter_ne_zero src ρ t belief s costToGoNext hq₀ K yNext)) hq0
  rw [stageAMOutputIter_zero] at hsum
  linarith

/-- Lower boundedness of `Set.range (stageLagrangian ...)` when `[Nonempty (Y t.succ)]`. -/
theorem bddBelow_range_stageLagrangian (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ) (costToGoNext : Y t.succ → ℝ) :
    BddBelow (Set.range fun W : DiscreteChannel (X t.succ) (Y t.succ) ↦
      stageLagrangian src ρ t belief s D_stage costToGoNext W) := by
  obtain ⟨x₀, _⟩ := (beliefPredictedInput src t belief).support_nonempty
  have : Nonempty (X t.succ) := ⟨x₀⟩
  let S : Finset (X t.succ × Y t.succ) := Finset.univ ×ˢ Finset.univ
  have hS : S.Nonempty := Finset.univ_nonempty
  let M : ℝ := S.inf' hS fun xy ↦ effDistortion ρ t s costToGoNext xy.1 xy.2
  refine ⟨1 * M + s * D_stage, ?_⟩
  rintro _ ⟨W, rfl⟩
  dsimp only
  rw [stageLagrangian_eq_rdLagrangian_add]
  refine add_le_add_left (rdLagrangian_lower_bound _ (fun x y ↦ ?_) zero_le_one W) _
  exact Finset.inf'_le (fun xy : X t.succ × Y t.succ ↦
    effDistortion ρ t s costToGoNext xy.1 xy.2) (Finset.mem_univ (x, y))

theorem dpCostToGo_le_stageLagrangian (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ) (costToGoNext : Y t.succ → ℝ)
    (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    dpCostToGo src ρ t belief s D_stage costToGoNext ≤
      stageLagrangian src ρ t belief s D_stage costToGoNext W :=
  csInf_le (bddBelow_range_stageLagrangian src ρ t belief s D_stage costToGoNext) ⟨W, rfl⟩

/-- Convergence of the dual free-energy surrogate $W_t(q^{(k)})$ to `dpCostToGo`. -/
theorem tendsto_stageFreeEnergy_stageAMOutputIter (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ) (costToGoNext : Y t.succ → ℝ)
    {q₀ : PMF (Y t.succ)} (hq₀ : ∀ yNext : Y t.succ, q₀ yNext ≠ 0) :
    Filter.Tendsto
      (fun k ↦ stageFreeEnergy src ρ t belief s D_stage costToGoNext
        (stageAMOutputIter src ρ t belief s costToGoNext q₀ k))
      Filter.atTop
      (nhds (dpCostToGo src ρ t belief s D_stage costToGoNext)) := by
  obtain ⟨y₀, _⟩ := q₀.support_nonempty
  have : Nonempty (Y t.succ) := ⟨y₀⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hne : (Set.range fun W : DiscreteChannel (X t.succ) (Y t.succ) ↦
      stageLagrangian src ρ t belief s D_stage costToGoNext W).Nonempty :=
    ⟨_, ⟨fun _ ↦ q₀, rfl⟩⟩
  obtain ⟨_, ⟨WStar, rfl⟩, hWStar⟩ := exists_lt_of_csInf_lt hne (by
    change dpCostToGo src ρ t belief s D_stage costToGoNext <
      dpCostToGo src ρ t belief s D_stage costToGoNext + ε / 2
    linarith)
  let C := discreteKLDiv
    (fun yNext ↦ (optimalOutputDist src t belief WStar yNext).toReal)
    (fun yNext ↦ (q₀ yNext).toReal)
  refine ⟨Nat.floor (C / (ε / 2)) + 1, fun k hk ↦ ?_⟩
  have hK_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hN_lt : C / (ε / 2) < (k : ℝ) + 1 := by
    have hfl : C / (ε / 2) < (Nat.floor (C / (ε / 2)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_cast : ((Nat.floor (C / (ε / 2)) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
    push_cast at hk_cast
    linarith
  have hC_lt : C < ((k : ℝ) + 1) * (ε / 2) := (div_lt_iff₀ (half_pos hε)).1 hN_lt
  have hsum := sum_stageFreeEnergy_sub_stageLagrangian_le src ρ t belief s D_stage
    costToGoNext WStar hq₀ (k + 1)
  have hanti := antitone_stageFreeEnergy_stageAMOutputIter src ρ t belief s D_stage
    costToGoNext q₀
  have hmul : ((k : ℝ) + 1) *
      (stageFreeEnergy src ρ t belief s D_stage costToGoNext
          (stageAMOutputIter src ρ t belief s costToGoNext q₀ k) -
        stageLagrangian src ρ t belief s D_stage costToGoNext WStar) ≤ C := by
    calc ((k : ℝ) + 1) *
          (stageFreeEnergy src ρ t belief s D_stage costToGoNext
              (stageAMOutputIter src ρ t belief s costToGoNext q₀ k) -
            stageLagrangian src ρ t belief s D_stage costToGoNext WStar)
        = ∑ _ ∈ Finset.range (k + 1),
            (stageFreeEnergy src ρ t belief s D_stage costToGoNext
                (stageAMOutputIter src ρ t belief s costToGoNext q₀ k) -
              stageLagrangian src ρ t belief s D_stage costToGoNext WStar) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ j ∈ Finset.range (k + 1),
            (stageFreeEnergy src ρ t belief s D_stage costToGoNext
                (stageAMOutputIter src ρ t belief s costToGoNext q₀ j) -
              stageLagrangian src ρ t belief s D_stage costToGoNext WStar) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact sub_le_sub_right (hanti (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) _
      _ ≤ C := hsum
  have hlow : dpCostToGo src ρ t belief s D_stage costToGoNext ≤
      stageFreeEnergy src ρ t belief s D_stage costToGoNext
        (stageAMOutputIter src ρ t belief s costToGoNext q₀ k) :=
    (dpCostToGo_le_stageLagrangian src ρ t belief s D_stage costToGoNext _).trans
      (stageLagrangian_le_stageFreeEnergy_iter src ρ t belief s D_stage costToGoNext q₀ k)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hlow)]
  nlinarith

/-- Convergence of the stagewise Lagrangian $V_t^{(k)}$ to `dpCostToGo`. -/
theorem tendsto_stageLagrangian_stageAMChannelIter (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ) (costToGoNext : Y t.succ → ℝ)
    {q₀ : PMF (Y t.succ)} (hq₀ : ∀ yNext : Y t.succ, q₀ yNext ≠ 0) :
    Filter.Tendsto
      (fun k ↦ stageLagrangian src ρ t belief s D_stage costToGoNext
        (stageAMChannelIter src ρ t belief s costToGoNext q₀ k))
      Filter.atTop
      (nhds (dpCostToGo src ρ t belief s D_stage costToGoNext)) := by
  obtain ⟨y₀, _⟩ := q₀.support_nonempty
  have : Nonempty (Y t.succ) := ⟨y₀⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_stageFreeEnergy_stageAMOutputIter src ρ t belief s D_stage costToGoNext hq₀)
    (fun k ↦ dpCostToGo_le_stageLagrangian src ρ t belief s D_stage costToGoNext _)
    (fun k ↦ stageLagrangian_le_stageFreeEnergy_iter src ρ t belief s D_stage costToGoNext q₀ k)

/-- Convergence of stagewise distortion $D_t^{(k)} \to D_t(W^*)$ whenever $W^{(k)} \to W^*$
entrywise. -/
theorem tendsto_stageAMDistortion_of_tendsto_channel (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc))
    {WSeq : ℕ → DiscreteChannel (X t.succ) (Y t.succ)}
    {WStar : DiscreteChannel (X t.succ) (Y t.succ)}
    (hconv : ∀ xNext yNext, Filter.Tendsto (fun k ↦ (WSeq k xNext yNext).toReal)
      Filter.atTop (nhds (WStar xNext yNext).toReal)) :
    Filter.Tendsto (fun k ↦ stageAMDistortion src ρ t belief (WSeq k))
      Filter.atTop (nhds (stageAMDistortion src ρ t belief WStar)) := by
  simp only [stageAMDistortion_def, beliefCondDistortion_def]
  exact tendsto_sum_finset Finset.univ fun xNext _ ↦
    tendsto_sum_finset Finset.univ fun yNext _ ↦
      ((hconv xNext yNext).const_mul _).mul_const _

/-- Convergence of stagewise rate-plus-cost $\mathbb{I}_t^{(k)} \to \mathbb{I}_t(W^*)$ whenever
$W^{(k)} \to W^*$ entrywise. -/
theorem tendsto_stageAMRate_of_tendsto_channel (src : MarkovSource n X)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (costToGoNext : Y t.succ → ℝ)
    {WSeq : ℕ → DiscreteChannel (X t.succ) (Y t.succ)}
    {WStar : DiscreteChannel (X t.succ) (Y t.succ)}
    (hconv : ∀ xNext yNext, Filter.Tendsto (fun k ↦ (WSeq k xNext yNext).toReal)
      Filter.atTop (nhds (WStar xNext yNext).toReal)) :
    Filter.Tendsto (fun k ↦ stageAMRate src t belief costToGoNext (WSeq k))
      Filter.atTop (nhds (stageAMRate src t belief costToGoNext WStar)) := by
  have hout : ∀ yNext : Y t.succ,
      Filter.Tendsto (fun k ↦ (optimalOutputDist src t belief (WSeq k) yNext).toReal)
        Filter.atTop (nhds (optimalOutputDist src t belief WStar yNext).toReal) := by
    intro yNext
    simp_rw [toReal_optimalOutputDist_apply]
    exact tendsto_sum_finset Finset.univ fun xNext _ ↦ (hconv xNext yNext).const_mul _
  have hmi : Filter.Tendsto (fun k ↦ beliefCondMutualInfo src t belief (WSeq k))
      Filter.atTop (nhds (beliefCondMutualInfo src t belief WStar)) := by
    simp only [beliefCondMutualInfo_def, stageMutualInfoNats_def,
      ← channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
      channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, pmfShannonEntropyReal_def,
      ← optimalOutputDist_def]
    refine Filter.Tendsto.sub ?_ ?_
    · exact tendsto_sum_finset Finset.univ fun yNext _ ↦
        (Real.continuous_negMulLog.tendsto _).comp (hout yNext)
    · exact tendsto_sum_finset Finset.univ fun xNext _ ↦
        Filter.Tendsto.const_mul _ (tendsto_sum_finset Finset.univ fun yNext _ ↦
          (Real.continuous_negMulLog.tendsto _).comp (hconv xNext yNext))
  simp only [stageAMRate_def]
  exact hmi.add (tendsto_sum_finset Finset.univ fun xNext _ ↦
    tendsto_sum_finset Finset.univ fun yNext _ ↦
      ((hconv xNext yNext).const_mul _).mul_const _)

private lemma boltzmannPartition_eq (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (Y t.succ)]
    (s : ℝ) (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) (xNext : X t.succ) :
    boltzmannPartition ρ t s costToGoNext q xNext =
      ∑ yNext : Y t.succ, (q yNext).toReal * boltzmannKernel ρ t s costToGoNext xNext yNext :=
  rfl

private lemma toReal_pmf_le_one {α : Type*} (p : PMF α) (y : α) :
    (p y).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p y)

private lemma sq_sqrt_sub_le_klTerm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ a * Real.log (a / b) - a + b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.sqrt_zero, sq, hb.le]
  · let u : ℝ := Real.sqrt (a / b)
    have hu_pos : 0 < u := Real.sqrt_pos.2 (div_pos ha_pos hb)
    have hu_sq : u ^ 2 = a / b := Real.sq_sqrt (div_pos ha_pos hb).le
    have ha_eq : a = b * u ^ 2 := by rw [hu_sq]; field_simp [hb.ne']
    have hsqrt_ab : Real.sqrt a * Real.sqrt b = b * u := by
      rw [ha_eq, Real.sqrt_mul hb.le, Real.sqrt_sq hu_pos.le]
      calc (Real.sqrt b * u) * Real.sqrt b = (Real.sqrt b * Real.sqrt b) * u := by ring
        _ = b * u := by rw [Real.mul_self_sqrt hb.le]
    have hlog := Real.log_le_sub_one_of_pos (one_div_pos.2 hu_pos)
    rw [one_div, Real.log_inv] at hlog
    have hu_log : 0 ≤ u * Real.log u - u + 1 := by
      have hmul := mul_le_mul_of_nonneg_left (neg_le.1 hlog) hu_pos.le
      rw [mul_neg, mul_sub, mul_one, mul_inv_cancel₀ hu_pos.ne'] at hmul
      linarith
    have hlog_ab : Real.log (a / b) = 2 * Real.log u := by
      rw [← hu_sq, Real.log_pow]
      norm_num
    have h2ab : 2 * Real.sqrt a * Real.sqrt b = 2 * (b * u) := by
      rw [mul_assoc, hsqrt_ab]
    have hdiff :
        (a * Real.log (a / b) - a + b) - (Real.sqrt a - Real.sqrt b) ^ 2 =
          2 * b * u * (u * Real.log u - u + 1) := by
      rw [hlog_ab, sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb.le, h2ab, ha_eq]
      ring
    have hnonneg : 0 ≤ 2 * b * u * (u * Real.log u - u + 1) := by positivity
    linarith

private lemma sq_sub_le_four_mul_klTerm {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    (a - b) ^ 2 ≤ 4 * (a * Real.log (a / b) - a + b) := by
  have hsa : Real.sqrt a ≤ 1 := Real.sqrt_le_one.2 ha1
  have hsb : Real.sqrt b ≤ 1 := Real.sqrt_le_one.2 hb1
  have hsum_nn : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
  have hsum_le : Real.sqrt a + Real.sqrt b ≤ 2 := by linarith
  have hsum_sq_le : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ 4 := by nlinarith
  have hfac : (a - b) ^ 2 = (Real.sqrt a - Real.sqrt b) ^ 2 * (Real.sqrt a + Real.sqrt b) ^ 2 := by
    have : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
      calc a - b = (Real.sqrt a) ^ 2 - (Real.sqrt b) ^ 2 := by
            rw [Real.sq_sqrt ha0, Real.sq_sqrt hb0.le]
        _ = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by ring
    rw [this, mul_pow]
  rw [hfac]
  calc (Real.sqrt a - Real.sqrt b) ^ 2 * (Real.sqrt a + Real.sqrt b) ^ 2
      ≤ (Real.sqrt a - Real.sqrt b) ^ 2 * 4 :=
        mul_le_mul_of_nonneg_left hsum_sq_le (sq_nonneg _)
    _ = 4 * (Real.sqrt a - Real.sqrt b) ^ 2 := by ring
    _ ≤ 4 * (a * Real.log (a / b) - a + b) :=
        mul_le_mul_of_nonneg_left (sq_sqrt_sub_le_klTerm ha0 hb0) (by norm_num)

private lemma discreteKLDiv_eq_sum_klTerm {α : Type*} [Fintype α] (p q : PMF α) :
    discreteKLDiv (fun y ↦ (p y).toReal) (fun y ↦ (q y).toReal) =
      ∑ y : α, ((p y).toReal * Real.log ((p y).toReal / (q y).toReal) -
        (p y).toReal + (q y).toReal) := by
  rw [discreteKLDiv_eq_sum]
  have hzero : ∑ y : α, (-(p y).toReal + (q y).toReal) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, p.sum_toReal_eq_one, q.sum_toReal_eq_one]
    ring
  calc ∑ y : α, (p y).toReal * Real.log ((p y).toReal / (q y).toReal)
      = ∑ y : α, (p y).toReal * Real.log ((p y).toReal / (q y).toReal) +
          ∑ y : α, (-(p y).toReal + (q y).toReal) := by rw [hzero, add_zero]
    _ = ∑ y : α, ((p y).toReal * Real.log ((p y).toReal / (q y).toReal) -
          (p y).toReal + (q y).toReal) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ by ring

private lemma sq_sub_le_four_mul_discreteKLDiv {α : Type*} [Fintype α]
    (p q : PMF α) (hq : ∀ y, q y ≠ 0) (y₀ : α) :
    ((p y₀).toReal - (q y₀).toReal) ^ 2 ≤
      4 * discreteKLDiv (fun y ↦ (p y).toReal) (fun y ↦ (q y).toReal) := by
  rw [discreteKLDiv_eq_sum_klTerm]
  have hterm : ∀ y : α,
      ((p y).toReal - (q y).toReal) ^ 2 ≤
        4 * ((p y).toReal * Real.log ((p y).toReal / (q y).toReal) -
          (p y).toReal + (q y).toReal) := fun y ↦
    sq_sub_le_four_mul_klTerm ENNReal.toReal_nonneg (toReal_pmf_le_one p y)
      (ENNReal.toReal_pos (hq y) (q.apply_ne_top y)) (toReal_pmf_le_one q y)
  have hnn : ∀ y : α,
      0 ≤ (p y).toReal * Real.log ((p y).toReal / (q y).toReal) - (p y).toReal + (q y).toReal :=
    fun y ↦ by linarith [hterm y, sq_nonneg ((p y).toReal - (q y).toReal)]
  have hsingle := Finset.single_le_sum (fun y _ ↦ hnn y) (Finset.mem_univ y₀)
  linarith [hterm y₀]

private lemma eq_of_discreteKLDiv_eq_zero {α : Type*} [Fintype α]
    (p q : PMF α) (hdom : ∀ y, p y ≠ 0 → q y ≠ 0)
    (hkl : discreteKLDiv (fun y ↦ (p y).toReal) (fun y ↦ (q y).toReal) = 0) : p = q := by
  let t : α → ℝ := fun y ↦
    (p y).toReal * Real.log ((p y).toReal / (q y).toReal) - (p y).toReal + (q y).toReal
  have hsum : ∑ y : α, t y = 0 := by rw [← discreteKLDiv_eq_sum_klTerm, hkl]
  have hnn : ∀ y ∈ Finset.univ, 0 ≤ t y := by
    intro y _
    by_cases hqy : q y = 0
    · have hpy : p y = 0 := by_contra fun hp ↦ hdom y hp hqy
      simp [t, hpy, hqy]
    · have hsq := sq_sub_le_four_mul_klTerm ENNReal.toReal_nonneg (toReal_pmf_le_one p y)
        (ENNReal.toReal_pos hqy (q.apply_ne_top y)) (toReal_pmf_le_one q y)
      linarith [sq_nonneg ((p y).toReal - (q y).toReal)]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top y) (q.apply_ne_top y)).1
  by_cases hqy : q y = 0
  · have hpy : p y = 0 := by_contra fun hp ↦ hdom y hp hqy
    simp [hpy, hqy]
  · have hty : t y = 0 := hzero y (Finset.mem_univ y)
    have hsq := sq_sub_le_four_mul_klTerm ENNReal.toReal_nonneg (toReal_pmf_le_one p y)
      (ENNReal.toReal_pos hqy (q.apply_ne_top y)) (toReal_pmf_le_one q y)
    have hsq0 : ((p y).toReal - (q y).toReal) ^ 2 ≤ 0 := by
      calc ((p y).toReal - (q y).toReal) ^ 2 ≤ 4 * t y := hsq
        _ = 0 := by rw [hty, mul_zero]
    have hsub : (p y).toReal - (q y).toReal = 0 :=
      sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))
    linarith

private lemma tendsto_of_antitone_subseq_zero {d : ℕ → ℝ} {φ : ℕ → ℕ}
    (hanti : Antitone d) (hnn : ∀ k, 0 ≤ d k)
    (htend : Filter.Tendsto (fun j ↦ d (φ j)) Filter.atTop (nhds 0)) :
    Filter.Tendsto d Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at htend ⊢
  intro ε hε
  obtain ⟨J, hJ⟩ := htend ε hε
  refine ⟨φ J, fun k hk ↦ ?_⟩
  have hFJ : d (φ J) < ε := by
    have hdist := hJ J le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hnn (φ J))] at hdist
  have hle : d k ≤ d (φ J) := hanti hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn k)]
  exact hle.trans_lt hFJ

private lemma stageFreeEnergy_tendsto_of_tendsto_pmf (src : MarkovSource n X)
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ) (costToGoNext : Y t.succ → ℝ)
    {qSeq : ℕ → PMF (Y t.succ)} {qStar : PMF (Y t.succ)}
    (hconv : ∀ yNext : Y t.succ,
      Filter.Tendsto (fun j ↦ (qSeq j yNext).toReal) Filter.atTop (nhds (qStar yNext).toReal)) :
    Filter.Tendsto
      (fun j ↦ stageFreeEnergy src ρ t belief s D_stage costToGoNext (qSeq j))
      Filter.atTop
      (nhds (stageFreeEnergy src ρ t belief s D_stage costToGoNext qStar)) := by
  simp only [stageFreeEnergy_def]
  refine tendsto_const_nhds.sub (tendsto_sum_finset Finset.univ fun xNext _ ↦ ?_)
  refine tendsto_const_nhds.mul ?_
  have hZ_conv :
      Filter.Tendsto (fun j ↦ boltzmannPartition ρ t s costToGoNext (qSeq j) xNext)
        Filter.atTop (nhds (boltzmannPartition ρ t s costToGoNext qStar xNext)) := by
    simp_rw [boltzmannPartition_eq]
    exact tendsto_sum_finset Finset.univ fun yNext _ ↦ (hconv yNext).mul_const _
  exact (Real.continuousAt_log
    (boltzmannPartition_pos ρ t s costToGoNext qStar xNext).ne').tendsto.comp hZ_conv

private lemma stageLagrangian_shift_D (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ) (costToGoNext : Y t.succ → ℝ)
    (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    stageLagrangian src ρ t belief s D_stage costToGoNext W =
      stageLagrangian src ρ t belief s 0 costToGoNext W + s * D_stage := by
  simp only [stageLagrangian_def]
  ring

private lemma dpCostToGo_shift_D (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)] [Nonempty (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ) (costToGoNext : Y t.succ → ℝ) :
    dpCostToGo src ρ t belief s D_stage costToGoNext =
      dpCostToGo src ρ t belief s 0 costToGoNext + s * D_stage := by
  let W0 : DiscreteChannel (X t.succ) (Y t.succ) := fun _ ↦ PMF.uniformFintype (Y t.succ)
  have hne : (Set.range fun W : DiscreteChannel (X t.succ) (Y t.succ) ↦
      stageLagrangian src ρ t belief s 0 costToGoNext W).Nonempty := ⟨_, ⟨W0, rfl⟩⟩
  have hneD : (Set.range fun W : DiscreteChannel (X t.succ) (Y t.succ) ↦
      stageLagrangian src ρ t belief s D_stage costToGoNext W).Nonempty := ⟨_, ⟨W0, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    conv_rhs => rw [dpCostToGo_def]
    refine le_csInf hne ?_
    rintro _ ⟨W, rfl⟩
    rw [sub_le_iff_le_add, ← stageLagrangian_shift_D]
    exact dpCostToGo_le_stageLagrangian src ρ t belief s D_stage costToGoNext W
  · conv_rhs => rw [dpCostToGo_def]
    refine le_csInf hneD ?_
    rintro _ ⟨W, rfl⟩
    dsimp only
    rw [stageLagrangian_shift_D]
    exact add_le_add (dpCostToGo_le_stageLagrangian src ρ t belief s 0 costToGoNext W) le_rfl

/-- **Full unconditional convergence of stagewise alternating minimization (Theorem 5)**:
starting from any full-support initial marginal
`q₀` (`∀ yNext, q₀ yNext ≠ 0`), there exists a fixed-point marginal `qStar` with tilted channel
`WStar = optimalTestChannel ρ t s costToGoNext qStar` and stagewise distortion
`DStar = stageAMDistortion src ρ t belief WStar` such that:
1. `optimalOutputDist src t belief WStar = qStar`;
2. `stageAMOutputIter ... q₀ k yNext → qStar yNext` for every `yNext`;
3. `stageAMChannelIter ... q₀ k xNext yNext → WStar xNext yNext` for every `xNext, yNext`;
4. `stageAMDistortion ... (stageAMChannelIter ... q₀ k) → DStar`;
5. `stageAMRate ... (stageAMChannelIter ... q₀ k) → stageAMRate ... WStar`;
6. `stageAMRate ... WStar = dpCostToGo src ρ t belief s DStar costToGoNext`. -/
theorem theorem_stageAM_convergence (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ) (costToGoNext : Y t.succ → ℝ)
    {q₀ : PMF (Y t.succ)} (hq₀ : ∀ yNext : Y t.succ, q₀ yNext ≠ 0) :
    ∃ qStar : PMF (Y t.succ),
      let WStar := optimalTestChannel ρ t s costToGoNext qStar
      let DStar := stageAMDistortion src ρ t belief WStar
      optimalOutputDist src t belief WStar = qStar ∧
        (∀ yNext : Y t.succ, Filter.Tendsto
          (fun k ↦ (stageAMOutputIter src ρ t belief s costToGoNext q₀ k yNext).toReal)
          Filter.atTop (nhds (qStar yNext).toReal)) ∧
        (∀ xNext yNext, Filter.Tendsto
          (fun k ↦ (stageAMChannelIter src ρ t belief s costToGoNext q₀ k xNext yNext).toReal)
          Filter.atTop (nhds (WStar xNext yNext).toReal)) ∧
        Filter.Tendsto
          (fun k ↦ stageAMDistortion src ρ t belief
            (stageAMChannelIter src ρ t belief s costToGoNext q₀ k))
          Filter.atTop (nhds DStar) ∧
        Filter.Tendsto
          (fun k ↦ stageAMRate src t belief costToGoNext
            (stageAMChannelIter src ρ t belief s costToGoNext q₀ k))
          Filter.atTop (nhds (stageAMRate src t belief costToGoNext WStar)) ∧
        stageAMRate src t belief costToGoNext WStar =
          dpCostToGo src ρ t belief s DStar costToGoNext := by
  obtain ⟨y₀, _⟩ := q₀.support_nonempty
  have : Nonempty (Y t.succ) := ⟨y₀⟩
  let qSeq := stageAMOutputIter src ρ t belief s costToGoNext q₀
  let qVec : ℕ → (Y t.succ → ℝ) := fun k y ↦ (qSeq k y).toReal
  have hmem : ∀ k, qVec k ∈ Set.pi Set.univ (fun _ : Y t.succ ↦ Set.Icc (0 : ℝ) 1) :=
    fun k y _ ↦ ⟨ENNReal.toReal_nonneg, toReal_pmf_le_one _ y⟩
  obtain ⟨qVecStar, hqVec_mem, φ, hφ_mono, hφ_conv⟩ :=
    (isCompact_univ_pi fun _ : Y t.succ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
      hmem
  have hqVec_nn : ∀ y, 0 ≤ qVecStar y := fun y ↦ (hqVec_mem y (Set.mem_univ y)).1
  have hqVec_sum : ∑ y : Y t.succ, qVecStar y = 1 := by
    refine tendsto_nhds_unique
      (tendsto_sum_finset Finset.univ fun y _ ↦ (tendsto_pi_nhds.1 hφ_conv) y) ?_
    have hconst : (fun k : ℕ ↦ ∑ y : Y t.succ, (qVec ∘ φ) k y) = fun _ ↦ (1 : ℝ) := by
      ext k
      exact (qSeq (φ k)).sum_toReal_eq_one
    rw [hconst]
    exact tendsto_const_nhds
  let qStar : PMF (Y t.succ) := PMF.ofFintype (fun y ↦ ENNReal.ofReal (qVecStar y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hqVec_nn y), hqVec_sum, ENNReal.ofReal_one])
  have hqStar_toReal : ∀ yNext : Y t.succ, (qStar yNext).toReal = qVecStar yNext := fun yNext ↦ by
    simp only [qStar, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (hqVec_nn yNext)
  have hsub_y : ∀ yNext : Y t.succ,
      Filter.Tendsto (fun j ↦ (qSeq (φ j) yNext).toReal)
        Filter.atTop (nhds (qStar yNext).toReal) := by
    intro yNext
    rw [hqStar_toReal]
    exact (tendsto_pi_nhds.1 hφ_conv) yNext
  have hfree_sub :
      Filter.Tendsto (fun j ↦ stageFreeEnergy src ρ t belief s 0 costToGoNext (qSeq (φ j)))
        Filter.atTop (nhds (stageFreeEnergy src ρ t belief s 0 costToGoNext qStar)) :=
    stageFreeEnergy_tendsto_of_tendsto_pmf src ρ t belief s 0 costToGoNext hsub_y
  have hfree_all :
      Filter.Tendsto (fun j ↦ stageFreeEnergy src ρ t belief s 0 costToGoNext (qSeq (φ j)))
        Filter.atTop (nhds (dpCostToGo src ρ t belief s 0 costToGoNext)) :=
    (tendsto_stageFreeEnergy_stageAMOutputIter src ρ t belief s 0 costToGoNext hq₀).comp
      hφ_mono.tendsto_atTop
  have hfree_eq :
      stageFreeEnergy src ρ t belief s 0 costToGoNext qStar =
        dpCostToGo src ρ t belief s 0 costToGoNext :=
    tendsto_nhds_unique hfree_sub hfree_all
  let WStar := optimalTestChannel ρ t s costToGoNext qStar
  have hdomStar : ∀ yNext : Y t.succ, optimalOutputDist src t belief WStar yNext ≠ 0 →
      qStar yNext ≠ 0 := by
    intro yNext hy
    have hmem_supp : yNext ∈ (optimalOutputDist src t belief WStar).support :=
      (PMF.mem_support_iff _ yNext).2 hy
    dsimp only [WStar] at hmem_supp
    rw [optimalOutputDist_def, optimalTestChannel_eq_baChannelStep,
      support_channelOutputPMF_baChannelStep, PMF.mem_support_iff] at hmem_supp
    exact hmem_supp
  have hdouble := doubleMinObj_eq_stageLagrangian_add_klDiv src ρ t belief s 0 costToGoNext
    WStar hdomStar
  rw [← stageFreeEnergy_eq_doubleMinObj, hfree_eq] at hdouble
  have hle_lag : dpCostToGo src ρ t belief s 0 costToGoNext ≤
      stageLagrangian src ρ t belief s 0 costToGoNext WStar :=
    dpCostToGo_le_stageLagrangian src ρ t belief s 0 costToGoNext WStar
  have hkl_nn : 0 ≤ discreteKLDiv
      (fun yNext ↦ (optimalOutputDist src t belief WStar yNext).toReal)
      (fun yNext ↦ (qStar yNext).toReal) :=
    discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (optimalOutputDist src t belief WStar).sum_toReal_eq_one qStar.sum_toReal_eq_one
      fun yNext hq0' ↦ by
        have hqy : qStar yNext = 0 := by
          rw [ENNReal.toReal_eq_zero_iff] at hq0'
          exact hq0'.resolve_right (qStar.apply_ne_top yNext)
        have hout0 : optimalOutputDist src t belief WStar yNext = 0 :=
          by_contra fun ho ↦ hdomStar yNext ho hqy
        simp [hout0]
  have hkl_zero : discreteKLDiv
      (fun yNext ↦ (optimalOutputDist src t belief WStar yNext).toReal)
      (fun yNext ↦ (qStar yNext).toReal) = 0 := by linarith
  have hlag_eq : stageLagrangian src ρ t belief s 0 costToGoNext WStar =
      dpCostToGo src ρ t belief s 0 costToGoNext := by linarith
  have hfp : optimalOutputDist src t belief WStar = qStar :=
    eq_of_discreteKLDiv_eq_zero _ _ hdomStar hkl_zero
  let d : ℕ → ℝ := fun k ↦
    discreteKLDiv (fun yNext ↦ (qStar yNext).toReal) (fun yNext ↦ (qSeq k yNext).toReal)
  have hd_anti : Antitone d := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hstep := stageFreeEnergy_sub_stageLagrangian_le_klDiv_sub src ρ t belief s 0 costToGoNext
      WStar hq₀ k
    rw [hfp, hlag_eq] at hstep
    have hge0 : 0 ≤ stageFreeEnergy src ρ t belief s 0 costToGoNext (qSeq k) -
        dpCostToGo src ρ t belief s 0 costToGoNext :=
      sub_nonneg.2 ((dpCostToGo_le_stageLagrangian src ρ t belief s 0 costToGoNext _).trans
        (stageLagrangian_le_stageFreeEnergy_iter src ρ t belief s 0 costToGoNext q₀ k))
    change d (k + 1) ≤ d k at *
    linarith [hstep, hge0]
  have hd_nn : ∀ k, 0 ≤ d k := fun k ↦
    discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      qStar.sum_toReal_eq_one (qSeq k).sum_toReal_eq_one fun yNext hq0' ↦ by
        exfalso
        exact ((toReal_ne_zero_iff_of_ne_top ((qSeq k).apply_ne_top yNext)).2
          (stageAMOutputIter_ne_zero src ρ t belief s costToGoNext hq₀ k yNext)) hq0'
  have hd_sub : Filter.Tendsto (fun j ↦ d (φ j)) Filter.atTop (nhds 0) := by
    have hsum_zero : ∑ _ : Y t.succ, (0 : ℝ) = 0 := by simp
    rw [← hsum_zero]
    simp_rw [d, discreteKLDiv_eq_sum]
    refine tendsto_sum_finset Finset.univ fun yNext _ ↦ ?_
    by_cases hqy : qStar yNext = 0
    · simp [hqy]
    · have hq_pos : 0 < (qStar yNext).toReal :=
        ENNReal.toReal_pos hqy (qStar.apply_ne_top yNext)
      have hdiv :
          Filter.Tendsto (fun j ↦ (qStar yNext).toReal / (qSeq (φ j) yNext).toReal)
            Filter.atTop (nhds 1) := by
        simpa [Pi.div_def, div_self hq_pos.ne'] using
          (tendsto_const_nhds (x := (qStar yNext).toReal)).div (hsub_y yNext) hq_pos.ne'
      have hlog :
          Filter.Tendsto (fun j ↦ Real.log ((qStar yNext).toReal / (qSeq (φ j) yNext).toReal))
            Filter.atTop (nhds 0) := by
        simpa [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
      simpa [mul_zero] using (tendsto_const_nhds (x := (qStar yNext).toReal)).mul hlog
  have hd_all : Filter.Tendsto d Filter.atTop (nhds 0) :=
    tendsto_of_antitone_subseq_zero hd_anti hd_nn hd_sub
  have hq_conv : ∀ yNext : Y t.succ,
      Filter.Tendsto (fun k ↦ (qSeq k yNext).toReal) Filter.atTop (nhds (qStar yNext).toReal) := by
    intro yNext
    rw [Metric.tendsto_atTop] at hd_all ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hd_all (ε ^ 2 / 4) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hdist : d k < ε ^ 2 / 4 := by
      have hdk := hN k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn k)] at hdk
    have hsq := sq_sub_le_four_mul_discreteKLDiv qStar (qSeq k)
      (stageAMOutputIter_ne_zero src ρ t belief s costToGoNext hq₀ k) yNext
    have hsq_lt : ((qStar yNext).toReal - (qSeq k yNext).toReal) ^ 2 < ε ^ 2 := by
      change _ ≤ 4 * d k at hsq
      linarith
    have habs : |(qSeq k yNext).toReal - (qStar yNext).toReal| < ε := by
      rw [abs_sub_comm]
      exact (sq_lt_sq.1 (by simpa [sq_abs] using hsq_lt)).trans_eq (abs_of_pos hε)
    rwa [Real.dist_eq]
  have hW_conv : ∀ xNext yNext,
      Filter.Tendsto
        (fun k ↦ (stageAMChannelIter src ρ t belief s costToGoNext q₀ k xNext yNext).toReal)
        Filter.atTop (nhds (WStar xNext yNext).toReal) := by
    intro xNext yNext
    simp_rw [toReal_stageAMChannelIter_apply]
    dsimp only [WStar]
    rw [toReal_optimalTestChannel_apply]
    have hZ_conv :
        Filter.Tendsto (fun k ↦ boltzmannPartition ρ t s costToGoNext (qSeq k) xNext)
          Filter.atTop (nhds (boltzmannPartition ρ t s costToGoNext qStar xNext)) := by
      simp_rw [boltzmannPartition_eq]
      exact tendsto_sum_finset Finset.univ fun y' _ ↦ (hq_conv y').mul_const _
    exact ((hq_conv yNext).mul_const _).div hZ_conv
      (boltzmannPartition_pos ρ t s costToGoNext qStar xNext).ne'
  have hD_conv := tendsto_stageAMDistortion_of_tendsto_channel src ρ t belief hW_conv
  have hR_conv := tendsto_stageAMRate_of_tendsto_channel src t belief costToGoNext hW_conv
  let DStar := stageAMDistortion src ρ t belief WStar
  have hrate_eq : stageAMRate src t belief costToGoNext WStar =
      dpCostToGo src ρ t belief s DStar costToGoNext := by
    have hlag_shift :
        stageLagrangian src ρ t belief s DStar costToGoNext WStar =
          dpCostToGo src ρ t belief s DStar costToGoNext := by
      rw [stageLagrangian_shift_D, hlag_eq, ← dpCostToGo_shift_D]
    have hsub := stageLagrangian_eq_stageAMRate_sub src ρ t belief s DStar costToGoNext WStar
    change stageLagrangian src ρ t belief s DStar costToGoNext WStar =
      stageAMRate src t belief costToGoNext WStar - s * (DStar - DStar) at hsub
    rw [sub_self, mul_zero, sub_zero] at hsub
    linarith
  exact ⟨qStar, hfp, hq_conv, hW_conv, hD_conv, hR_conv, hrate_eq⟩

/-- Unconditional entrywise convergence of the alternating minimization output marginal sequence
`stageAMOutputIter` to a fixed point `qStar`. -/
theorem tendsto_stageAMOutputIter (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Finite (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ) (costToGoNext : Y t.succ → ℝ)
    {q₀ : PMF (Y t.succ)} (hq₀ : ∀ yNext : Y t.succ, q₀ yNext ≠ 0) :
    ∃ qStar : PMF (Y t.succ),
      optimalOutputDist src t belief (optimalTestChannel ρ t s costToGoNext qStar) = qStar ∧
        ∀ yNext : Y t.succ, Filter.Tendsto
          (fun k ↦ (stageAMOutputIter src ρ t belief s costToGoNext q₀ k yNext).toReal)
          Filter.atTop (nhds (qStar yNext).toReal) := by
  let _ : Fintype (X t.succ) := Fintype.ofFinite (X t.succ)
  obtain ⟨qStar, hfp, hq, _⟩ := theorem_stageAM_convergence src ρ t belief s costToGoNext hq₀
  exact ⟨qStar, hfp, hq⟩

/-- Unconditional entrywise convergence of the alternating minimization test channel sequence
`stageAMChannelIter` to `optimalTestChannel ρ t s costToGoNext qStar`. -/
theorem tendsto_stageAMChannelIter (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Finite (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ) (costToGoNext : Y t.succ → ℝ)
    {q₀ : PMF (Y t.succ)} (hq₀ : ∀ yNext : Y t.succ, q₀ yNext ≠ 0) :
    ∃ qStar : PMF (Y t.succ),
      let WStar := optimalTestChannel ρ t s costToGoNext qStar
      optimalOutputDist src t belief WStar = qStar ∧
        ∀ xNext yNext, Filter.Tendsto
          (fun k ↦ (stageAMChannelIter src ρ t belief s costToGoNext q₀ k xNext yNext).toReal)
          Filter.atTop (nhds (WStar xNext yNext).toReal) := by
  let _ : Fintype (X t.succ) := Fintype.ofFinite (X t.succ)
  obtain ⟨qStar, hfp, _, hW, _⟩ := theorem_stageAM_convergence src ρ t belief s costToGoNext hq₀
  exact ⟨qStar, hfp, hW⟩

/-- Unconditional convergence of stagewise distortion $D_t^{(k)} \to D_{s_t}[y_{t-1}, P_t^o]$
along `stageAMChannelIter`. -/
theorem tendsto_stageAMDistortion (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ) (costToGoNext : Y t.succ → ℝ)
    {q₀ : PMF (Y t.succ)} (hq₀ : ∀ yNext : Y t.succ, q₀ yNext ≠ 0) :
    ∃ qStar : PMF (Y t.succ),
      let WStar := optimalTestChannel ρ t s costToGoNext qStar
      Filter.Tendsto
        (fun k ↦ stageAMDistortion src ρ t belief
          (stageAMChannelIter src ρ t belief s costToGoNext q₀ k))
        Filter.atTop (nhds (stageAMDistortion src ρ t belief WStar)) := by
  obtain ⟨qStar, _, _, _, hD, _⟩ := theorem_stageAM_convergence src ρ t belief s costToGoNext hq₀
  exact ⟨qStar, hD⟩

/-- Unconditional convergence of stagewise cost-to-go rate $\mathbb{I}_t^{(k)}$ to
`dpCostToGo` at the limit distortion $D_{s_t}[y_{t-1}, P_t^o]$. -/
theorem tendsto_stageAMRate (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ) (costToGoNext : Y t.succ → ℝ)
    {q₀ : PMF (Y t.succ)} (hq₀ : ∀ yNext : Y t.succ, q₀ yNext ≠ 0) :
    ∃ qStar : PMF (Y t.succ),
      let WStar := optimalTestChannel ρ t s costToGoNext qStar
      let DStar := stageAMDistortion src ρ t belief WStar
      Filter.Tendsto
        (fun k ↦ stageAMRate src t belief costToGoNext
          (stageAMChannelIter src ρ t belief s costToGoNext q₀ k))
        Filter.atTop (nhds (dpCostToGo src ρ t belief s DStar costToGoNext)) := by
  obtain ⟨qStar, _, _, _, _, hR, hrate_eq⟩ :=
    theorem_stageAM_convergence src ρ t belief s costToGoNext hq₀
  exact ⟨qStar, by simpa only [← hrate_eq] using hR⟩

end Convergence

end Papers.arxiv_2411_11698

