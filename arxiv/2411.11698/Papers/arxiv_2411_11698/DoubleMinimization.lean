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

public import Papers.arxiv_2411_11698.DynamicProgramming
public import PaperLib.InformationTheory.RateDistortion.BlahutArimoto

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Double Minimization Characterization and Exponential Boltzmann Tilting (Lemma 4)

Formalization of Lemma 4 (`\label{lemma:double-min}`, Eqs. `\eqref{DM-CostToGo}`,
`\eqref{AM-output}`, `\eqref{AM-policy}`) and the distortion parameterization
(`\eqref{distortion-point-s}`) from Section III.B of `arXiv:2411.11698v1`.

## Main declarations

- `Papers.arxiv_2411_11698.boltzmannKernel`, `Papers.arxiv_2411_11698.boltzmannPartition`,
  `Papers.arxiv_2411_11698.optimalOutputDist`, `Papers.arxiv_2411_11698.optimalTestChannel`,
  `Papers.arxiv_2411_11698.effDistortion`, `Papers.arxiv_2411_11698.doubleMinObj`:
  double-minimization objective (`\eqref{DM-CostToGo}`), exponential Boltzmann tilt $A_t$, optimal
  output marginal (`\eqref{AM-output}`), and optimal tilted test channel (`\eqref{AM-policy}`).
- `Papers.arxiv_2411_11698.doubleMinObj_eq_stageLagrangian_add_klDiv`,
  `Papers.arxiv_2411_11698.stageLagrangian_le_doubleMinObj`,
  `Papers.arxiv_2411_11698.stageLagrangian_eq_sInf_doubleMinObj`,
  `Papers.arxiv_2411_11698.dpCostToGo_eq_sInf_doubleMinObj`,
  `Papers.arxiv_2411_11698.dpCostToGo_eq_nested_sInf_doubleMinObj`,
  `Papers.arxiv_2411_11698.doubleMinObj_optimalTestChannel_eq`,
  `Papers.arxiv_2411_11698.doubleMinObj_optimalTestChannel_le`,
  `Papers.arxiv_2411_11698.optimalDistortion_eq`: exact KL-divergence identities, double
  minimization characterizations (Lemma 4, `\eqref{DM-CostToGo}`),
  and distortion parameterization (`\eqref{distortion-point-s}`).

## Source correspondence

In `main.tex` (`arXiv:2411.11698v1`):
- `\label{lemma:double-min}`, `\eqref{DM-CostToGo}`, `\eqref{AM-output}`, `\eqref{AM-policy}`,
  `\eqref{distortion-point-s}`: `boltzmannKernel`, `boltzmannPartition`, `optimalOutputDist`,
  `optimalTestChannel`, `doubleMinObj`, `doubleMinObj_eq_stageLagrangian_add_klDiv`,
  `stageLagrangian_le_doubleMinObj`, `stageLagrangian_eq_sInf_doubleMinObj`,
  `dpCostToGo_eq_sInf_doubleMinObj`, `dpCostToGo_eq_nested_sInf_doubleMinObj`,
  `doubleMinObj_optimalTestChannel_eq`, `doubleMinObj_optimalTestChannel_le`,
  `optimalDistortion_eq`.

## Formalization notes

None in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory ProbabilityTheory Set

namespace Papers.arxiv_2411_11698

section DoubleMinimization

/-- Exponential Boltzmann kernel
$A_t[P_{t+1}^o](x_t, y_t, s_t) = \exp(s_t \rho_t(x_t, y_t) - R_{t+1}(D_{t+1}[y_t, P_{t+1}^o]))$
from Lemma 2. -/
def boltzmannKernel {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (ρ : DistortionFamily n X Y) (t : Fin n) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (xNext : X t.succ) (yNext : Y t.succ) : ℝ :=
  Real.exp (s * ρ t.succ xNext yNext - costToGoNext yNext)

lemma boltzmannKernel_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (ρ : DistortionFamily n X Y) (t : Fin n) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (xNext : X t.succ) (yNext : Y t.succ) :
    boltzmannKernel ρ t s costToGoNext xNext yNext =
      Real.exp (s * ρ t.succ xNext yNext - costToGoNext yNext) := rfl

lemma boltzmannKernel_pos {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (ρ : DistortionFamily n X Y) (t : Fin n) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (xNext : X t.succ) (yNext : Y t.succ) :
    0 < boltzmannKernel ρ t s costToGoNext xNext yNext :=
  Real.exp_pos _

/-- Normalization factor $Z_t(x_t) = \sum_{y_t \in \mathcal{Y}_t} q(y_t) A_t(x_t, y_t, s_t)$
for a given output distribution $q : \mathrm{PMF}(\mathcal{Y}_{t+1})$. -/
def boltzmannPartition {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (Y t.succ)] (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) (xNext : X t.succ) : ℝ :=
  ∑ yNext : Y t.succ, (q yNext).toReal * boltzmannKernel ρ t s costToGoNext xNext yNext

lemma boltzmannPartition_pos {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (Y t.succ)] (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) (xNext : X t.succ) :
    0 < boltzmannPartition ρ t s costToGoNext q xNext := by
  have hsum : ∑ yNext : Y t.succ, (q yNext).toReal = 1 := q.sum_toReal_eq_one
  have hex : ∃ y₀ : Y t.succ, 0 < (q y₀).toReal := by
    by_contra h
    push Not at h
    have hzero : ∑ yNext : Y t.succ, (q yNext).toReal = 0 :=
      Finset.sum_eq_zero fun yNext _ ↦ le_antisymm (h yNext) ENNReal.toReal_nonneg
    linarith
  rcases hex with ⟨y₀, hy₀⟩
  exact lt_of_lt_of_le (mul_pos hy₀ (boltzmannKernel_pos ρ t s costToGoNext xNext y₀))
    (Finset.single_le_sum (fun yNext _ ↦
      mul_nonneg ENNReal.toReal_nonneg (boltzmannKernel_pos ρ t s costToGoNext xNext yNext).le)
      (Finset.mem_univ y₀))

/-- Optimal output distribution `\eqref{AM-output}` induced by a fixed test channel $W$ and
belief state `belief`:
$P_t(y_t \mid y_{t-1}) = \sum_{x_t} P_t^{\mathrm{M}o}(x_t \mid y_{t-1}) W(y_t \mid x_t)$. -/
def optimalOutputDist {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n)
    (belief : PMF (X t.castSucc))
    (W : DiscreteChannel (X t.succ) (Y t.succ)) : PMF (Y t.succ) :=
  channelOutputPMF (beliefPredictedInput src t belief) W

lemma optimalOutputDist_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n)
    (belief : PMF (X t.castSucc))
    (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    optimalOutputDist src t belief W = channelOutputPMF (beliefPredictedInput src t belief) W :=
  rfl

lemma toReal_optimalOutputDist_apply {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n) [Fintype (X t.succ)]
    (belief : PMF (X t.castSucc))
    (W : DiscreteChannel (X t.succ) (Y t.succ)) (yNext : Y t.succ) :
    (optimalOutputDist src t belief W yNext).toReal =
      ∑ xNext : X t.succ,
        (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal :=
  toReal_channelOutputPMF_apply (beliefPredictedInput src t belief) W yNext

/-- Optimal Boltzmann-tilted test channel `\eqref{AM-policy}` for a fixed output distribution
$q : \mathrm{PMF}(\mathcal{Y}_{t+1})$:
$P_t(y_t \mid y_{t-1}, x_t) = \frac{q(y_t) A_t(x_t, y_t, s_t)}{\sum_{y'_t} q(y'_t)
A_t(x_t, y'_t, s_t)}$. -/
def optimalTestChannel {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (Y t.succ)] (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) :
    DiscreteChannel (X t.succ) (Y t.succ) := fun xNext ↦
  PMF.ofFintype (fun yNext ↦ ENNReal.ofReal
    ((q yNext).toReal * boltzmannKernel ρ t s costToGoNext xNext yNext /
      boltzmannPartition ρ t s costToGoNext q xNext)) (by
    have hZ := boltzmannPartition_pos ρ t s costToGoNext q xNext
    rw [← ENNReal.ofReal_sum_of_nonneg (fun yNext _ ↦ div_nonneg
      (mul_nonneg ENNReal.toReal_nonneg (boltzmannKernel_pos ρ t s costToGoNext xNext yNext).le)
      hZ.le)]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    change ENNReal.ofReal (boltzmannPartition ρ t s costToGoNext q xNext *
      (boltzmannPartition ρ t s costToGoNext q xNext)⁻¹) = 1
    rw [mul_inv_cancel₀ hZ.ne', ENNReal.ofReal_one])

lemma toReal_optimalTestChannel_apply {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (Y t.succ)] (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ))
    (xNext : X t.succ) (yNext : Y t.succ) :
    (optimalTestChannel ρ t s costToGoNext q xNext yNext).toReal =
      (q yNext).toReal * boltzmannKernel ρ t s costToGoNext xNext yNext /
        boltzmannPartition ρ t s costToGoNext q xNext := by
  rw [optimalTestChannel, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  exact div_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (boltzmannKernel_pos ρ t s costToGoNext xNext yNext).le)
    (boltzmannPartition_pos ρ t s costToGoNext q xNext).le

/-- Effective single-stage distortion
$\tilde{d}_t(x_t, y_t) = -s_t \rho_t(x_t, y_t) + R_{t+1}(D_{t+1}[y_t, P_{t+1}^o])$ combining the
distortion penalty and future cost-to-go. -/
def effDistortion {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (ρ : DistortionFamily n X Y) (t : Fin n) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (xNext : X t.succ) (yNext : Y t.succ) : ℝ :=
  -s * ρ t.succ xNext yNext + costToGoNext yNext

/-- Definitional unfolding of `effDistortion`. -/
lemma effDistortion_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (ρ : DistortionFamily n X Y) (t : Fin n) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (xNext : X t.succ) (yNext : Y t.succ) :
    effDistortion ρ t s costToGoNext xNext yNext =
      -s * ρ t.succ xNext yNext + costToGoNext yNext := rfl

/-- Bridge between `stageLagrangian` and single-stage `rdLagrangian` at unit inverse temperature. -/
theorem stageLagrangian_eq_rdLagrangian_add
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ)
    (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    stageLagrangian src ρ t belief s D_stage costToGoNext W =
      rdLagrangian (beliefPredictedInput src t belief) (effDistortion ρ t s costToGoNext) 1 W +
        s * D_stage := by
  rw [stageLagrangian_def, rdLagrangian_def, beliefCondMutualInfo_def, stageMutualInfoNats_eq_sum,
    channelMutualInfoNat_def, expectedDistortion_def, beliefCondDistortion_def, one_mul]
  have h1 : s * ((∑ xNext : X t.succ, ∑ yNext : Y t.succ,
        (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
          ρ t.succ xNext yNext) - D_stage) =
      (∑ xNext : X t.succ, ∑ yNext : Y t.succ,
        (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
          (s * ρ t.succ xNext yNext)) - s * D_stage := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun xNext _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun yNext _ ↦ by ring
  rw [h1]
  have h2 : (∑ xNext : X t.succ, ∑ yNext : Y t.succ,
        (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
          effDistortion ρ t s costToGoNext xNext yNext) =
      (∑ xNext : X t.succ, ∑ yNext : Y t.succ,
        (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
          costToGoNext yNext) -
      (∑ xNext : X t.succ, ∑ yNext : Y t.succ,
        (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
          (s * ρ t.succ xNext yNext)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun xNext _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun yNext _ ↦ ?_
    rw [effDistortion_def]
    ring
  rw [h2]
  ring

/-- Double-minimization objective `\eqref{DM-CostToGo}` over test channel $W$ and auxiliary
output distribution $q$. -/
def doubleMinObj {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ)
    (W : DiscreteChannel (X t.succ) (Y t.succ))
    (q : PMF (Y t.succ)) : ℝ :=
  ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
    (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
      (Real.log ((W xNext yNext).toReal / (q yNext).toReal) -
        s * ρ t.succ xNext yNext + costToGoNext yNext) + s * D_stage

/-- Definitional unfolding of `doubleMinObj`. -/
lemma doubleMinObj_def {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ)
    (W : DiscreteChannel (X t.succ) (Y t.succ))
    (q : PMF (Y t.succ)) :
    doubleMinObj src ρ t belief s D_stage costToGoNext W q =
      ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
        (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
          (Real.log ((W xNext yNext).toReal / (q yNext).toReal) -
            s * ρ t.succ xNext yNext + costToGoNext yNext) + s * D_stage := rfl

/-- Bridge between `doubleMinObj` and single-stage `baObjective` at unit inverse temperature. -/
theorem doubleMinObj_eq_baObjective_add
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ)
    (W : DiscreteChannel (X t.succ) (Y t.succ))
    (q : PMF (Y t.succ)) :
    doubleMinObj src ρ t belief s D_stage costToGoNext W q =
      baObjective (beliefPredictedInput src t belief) (effDistortion ρ t s costToGoNext) 1 W q +
        s * D_stage := by
  rw [doubleMinObj, baObjective_def, expectedDistortion_def, one_mul]
  have hsum : (∑ xNext : X t.succ, ∑ yNext : Y t.succ,
        (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
          (Real.log ((W xNext yNext).toReal / (q yNext).toReal) -
            s * ρ t.succ xNext yNext + costToGoNext yNext)) =
      (∑ xNext : X t.succ, ∑ yNext : Y t.succ,
        (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
          Real.log ((W xNext yNext).toReal / (q yNext).toReal)) +
      (∑ xNext : X t.succ, ∑ yNext : Y t.succ,
        (beliefPredictedInput src t belief xNext).toReal * (W xNext yNext).toReal *
          effDistortion ρ t s costToGoNext xNext yNext) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun xNext _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun yNext _ ↦ ?_
    rw [effDistortion]
    ring
  rw [hsum]

/-- Bridge between `optimalOutputDist` and `baMarginalStep`. -/
lemma optimalOutputDist_eq_baMarginalStep
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (t : Fin n)
    (belief : PMF (X t.castSucc))
    (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    optimalOutputDist src t belief W = baMarginalStep (beliefPredictedInput src t belief) W :=
  rfl

/-- Bridge between `boltzmannPartition` and `baPartitionFn`. -/
lemma boltzmannPartition_eq_baPartitionFn
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (Y t.succ)] (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) (xNext : X t.succ) :
    boltzmannPartition ρ t s costToGoNext q xNext =
      baPartitionFn (effDistortion ρ t s costToGoNext) 1 q xNext := by
  rw [boltzmannPartition, baPartitionFn_def]
  refine Finset.sum_congr rfl fun yNext _ ↦ ?_
  rw [boltzmannKernel_def, effDistortion]
  congr 2
  ring

/-- Bridge between `optimalTestChannel` and `baChannelStep`. -/
lemma optimalTestChannel_eq_baChannelStep
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (Y t.succ)] (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) :
    optimalTestChannel ρ t s costToGoNext q =
      baChannelStep (effDistortion ρ t s costToGoNext) 1 q := by
  ext xNext yNext
  rw [optimalTestChannel, baChannelStep_def, PMF.ofFintype_apply, PMF.ofFintype_apply,
    boltzmannPartition_eq_baPartitionFn, boltzmannKernel_def, effDistortion]
  congr 4
  ring

/-- At $q = \mathrm{optimalOutputDist}\;\mathrm{src}\;t\;\mathrm{belief}\;W$, `doubleMinObj`
reduces identically to `stageLagrangian`. -/
theorem doubleMinObj_optimalOutputDist_eq_stageLagrangian
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ)
    (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    doubleMinObj src ρ t belief s D_stage costToGoNext W
        (optimalOutputDist src t belief W) =
      stageLagrangian src ρ t belief s D_stage costToGoNext W := by
  rw [doubleMinObj_eq_baObjective_add, stageLagrangian_eq_rdLagrangian_add,
    optimalOutputDist_def, baObjective_channelOutputPMF_eq_rdLagrangian]

/-- Exact KL-divergence excess identity for the inner minimization of Lemma 4
(`\label{lemma:double-min}`, `\eqref{AM-output}`): for any output distribution $q$ dominating
$q^* = \mathrm{optimalOutputDist}\;\mathrm{src}\;t\;\mathrm{belief}\;W$,
$\mathrm{doubleMinObj}(W, q) = \mathrm{stageLagrangian}(W) + \sum_y q^*(y) \log(q^*(y) / q(y))$. -/
theorem doubleMinObj_eq_stageLagrangian_add_klDiv
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ)
    (W : DiscreteChannel (X t.succ) (Y t.succ))
    {q : PMF (Y t.succ)}
    (hdom : ∀ yNext : Y t.succ,
      optimalOutputDist src t belief W yNext ≠ 0 → q yNext ≠ 0) :
    doubleMinObj src ρ t belief s D_stage costToGoNext W q =
      stageLagrangian src ρ t belief s D_stage costToGoNext W +
        discreteKLDiv
          (fun yNext ↦ (optimalOutputDist src t belief W yNext).toReal)
          (fun yNext ↦ (q yNext).toReal) := by
  rw [doubleMinObj_eq_baObjective_add, stageLagrangian_eq_rdLagrangian_add, optimalOutputDist_def]
  have hsub := baObjective_sub_rdLagrangian_eq_discreteKLDiv
    (beliefPredictedInput src t belief) (effDistortion ρ t s costToGoNext) 1 W q hdom
  linarith

/-- Inner minimization inequality of Lemma 4 (`\label{lemma:double-min}`, `\eqref{AM-output}`):
for any fixed test channel $W$, `optimalOutputDist src t belief W` minimizes `doubleMinObj` over
all output distributions $q$. -/
theorem stageLagrangian_le_doubleMinObj
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ)
    (W : DiscreteChannel (X t.succ) (Y t.succ))
    {q : PMF (Y t.succ)}
    (hdom : ∀ yNext : Y t.succ,
      optimalOutputDist src t belief W yNext ≠ 0 → q yNext ≠ 0) :
    stageLagrangian src ρ t belief s D_stage costToGoNext W ≤
      doubleMinObj src ρ t belief s D_stage costToGoNext W q := by
  rw [doubleMinObj_eq_baObjective_add, stageLagrangian_eq_rdLagrangian_add]
  have hle := rdLagrangian_le_baObjective
    (beliefPredictedInput src t belief) (effDistortion ρ t s costToGoNext) 1 W q hdom
  linarith

/-- Inner infimum characterization of Lemma 4 (`\label{lemma:double-min}`, `\eqref{DM-CostToGo}`):
for any fixed test channel $W$, `stageLagrangian` equals the infimum of `doubleMinObj` over
dominating output distributions $q$. -/
theorem stageLagrangian_eq_sInf_doubleMinObj
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ)
    (W : DiscreteChannel (X t.succ) (Y t.succ)) :
    stageLagrangian src ρ t belief s D_stage costToGoNext W =
      sInf { v : ℝ | ∃ q : PMF (Y t.succ),
        (∀ yNext, optimalOutputDist src t belief W yNext ≠ 0 → q yNext ≠ 0) ∧
        v = doubleMinObj src ρ t belief s D_stage costToGoNext W q } := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, optimalOutputDist src t belief W, fun _ h ↦ h,
      (doubleMinObj_optimalOutputDist_eq_stageLagrangian
        src ρ t belief s D_stage costToGoNext W).symm⟩ ?_
    rintro _ ⟨q, hdom, rfl⟩
    exact stageLagrangian_le_doubleMinObj src ρ t belief s D_stage costToGoNext W hdom
  · refine csInf_le ⟨stageLagrangian src ρ t belief s D_stage costToGoNext W, ?_⟩
      ⟨optimalOutputDist src t belief W, fun _ h ↦ h,
        (doubleMinObj_optimalOutputDist_eq_stageLagrangian
          src ρ t belief s D_stage costToGoNext W).symm⟩
    rintro _ ⟨q, hdom, rfl⟩
    exact stageLagrangian_le_doubleMinObj src ρ t belief s D_stage costToGoNext W hdom

/-- Exact double-infimum characterization of Lemma 4 (`\label{lemma:double-min}`,
`\eqref{DM-CostToGo}`): `dpCostToGo` equals the joint infimum of `doubleMinObj` over `(W, q)`
satisfying `optimalOutputDist ... W yNext ≠ 0 → q yNext ≠ 0`. -/
theorem dpCostToGo_eq_sInf_doubleMinObj
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ) :
    dpCostToGo src ρ t belief s D_stage costToGoNext =
      sInf { v : ℝ | ∃ (W : DiscreteChannel (X t.succ) (Y t.succ)) (q : PMF (Y t.succ)),
        (∀ yNext, optimalOutputDist src t belief W yNext ≠ 0 → q yNext ≠ 0) ∧
        v = doubleMinObj src ρ t belief s D_stage costToGoNext W q } := by
  by_cases hY : Nonempty (Y t.succ)
  · let W₀ : DiscreteChannel (X t.succ) (Y t.succ) := fun _ ↦ PMF.pure (Classical.arbitrary _)
    have hS₁_ne : (Set.range fun W : DiscreteChannel (X t.succ) (Y t.succ) ↦
        stageLagrangian src ρ t belief s D_stage costToGoNext W).Nonempty := ⟨_, ⟨W₀, rfl⟩⟩
    have hS₂_ne : { v : ℝ | ∃ (W : DiscreteChannel (X t.succ) (Y t.succ)) (q : PMF (Y t.succ)),
        (∀ yNext, optimalOutputDist src t belief W yNext ≠ 0 → q yNext ≠ 0) ∧
        v = doubleMinObj src ρ t belief s D_stage costToGoNext W q }.Nonempty :=
      ⟨_, ⟨W₀, optimalOutputDist src t belief W₀, fun _ h ↦ h, rfl⟩⟩
    obtain ⟨m, hm⟩ := bddBelow_stageLagrangian_range src ρ t belief s D_stage costToGoNext
    have hS₂_bdd : BddBelow { v : ℝ | ∃ (W : DiscreteChannel (X t.succ) (Y t.succ))
        (q : PMF (Y t.succ)),
        (∀ yNext, optimalOutputDist src t belief W yNext ≠ 0 → q yNext ≠ 0) ∧
        v = doubleMinObj src ρ t belief s D_stage costToGoNext W q } := by
      refine ⟨m, ?_⟩
      rintro _ ⟨W, q, hdom, rfl⟩
      exact le_trans (hm ⟨W, rfl⟩)
        (stageLagrangian_le_doubleMinObj src ρ t belief s D_stage costToGoNext W hdom)
    rw [dpCostToGo_def]
    refine le_antisymm (le_csInf hS₂_ne ?_) (le_csInf hS₁_ne ?_)
    · rintro _ ⟨W, q, hdom, rfl⟩
      exact le_trans
        (dpCostToGo_le_stageLagrangian_univ src ρ t belief s D_stage costToGoNext W)
        (stageLagrangian_le_doubleMinObj src ρ t belief s D_stage costToGoNext W hdom)
    · rintro _ ⟨W, rfl⟩
      exact csInf_le hS₂_bdd ⟨W, optimalOutputDist src t belief W, fun _ h ↦ h,
        (doubleMinObj_optimalOutputDist_eq_stageLagrangian
          src ρ t belief s D_stage costToGoNext W).symm⟩
  · obtain ⟨x₀, _⟩ := (beliefPredictedInput src t belief).support_nonempty
    have hS₁_empty : (Set.range fun W : DiscreteChannel (X t.succ) (Y t.succ) ↦
        stageLagrangian src ρ t belief s D_stage costToGoNext W) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨W, _⟩ ↦
        hY ⟨(W x₀).support_nonempty.choose⟩
    have hS₂_empty : { v : ℝ | ∃ (W : DiscreteChannel (X t.succ) (Y t.succ))
        (q : PMF (Y t.succ)),
        (∀ yNext, optimalOutputDist src t belief W yNext ≠ 0 → q yNext ≠ 0) ∧
        v = doubleMinObj src ρ t belief s D_stage costToGoNext W q } = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, q, _⟩ ↦
        hY ⟨q.support_nonempty.choose⟩
    rw [dpCostToGo_def, hS₁_empty, hS₂_empty]

/-- Nested double-infimum characterization of Lemma 4 (`\label{lemma:double-min}`,
`\eqref{DM-CostToGo}`): `dpCostToGo` as `inf_W inf_q doubleMinObj`. -/
theorem dpCostToGo_eq_nested_sInf_doubleMinObj
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ) :
    dpCostToGo src ρ t belief s D_stage costToGoNext =
      sInf (Set.range fun W : DiscreteChannel (X t.succ) (Y t.succ) ↦
        sInf { v : ℝ | ∃ q : PMF (Y t.succ),
          (∀ yNext, optimalOutputDist src t belief W yNext ≠ 0 → q yNext ≠ 0) ∧
          v = doubleMinObj src ρ t belief s D_stage costToGoNext W q }) := by
  rw [dpCostToGo_def]
  simp_rw [← stageLagrangian_eq_sInf_doubleMinObj]

/-- Exact value of `doubleMinObj` at the optimal Boltzmann-tilted test channel
`optimalTestChannel ρ t s costToGoNext q` (`\eqref{AM-policy}`):
$\mathrm{doubleMinObj}(W^*, q) = s D_{\mathrm{stage}} - \sum_{x} P^{\mathrm{M}o}(x) \log Z_t(x)$. -/
theorem doubleMinObj_optimalTestChannel_eq
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ)
    (q : PMF (Y t.succ)) :
    doubleMinObj src ρ t belief s D_stage costToGoNext
        (optimalTestChannel ρ t s costToGoNext q) q =
      s * D_stage - ∑ xNext : X t.succ,
        (beliefPredictedInput src t belief xNext).toReal *
          Real.log (boltzmannPartition ρ t s costToGoNext q xNext) := by
  rw [doubleMinObj_eq_baObjective_add, optimalTestChannel_eq_baChannelStep,
    baObjective_baChannelStep_eq]
  simp_rw [boltzmannPartition_eq_baPartitionFn]
  ring

/-- Outer minimization inequality of Lemma 4 (`\label{lemma:double-min}`, `\eqref{AM-policy}`):
for any fixed output distribution $q$ dominating $W$ on the support of $P^{\mathrm{M}o}$,
`optimalTestChannel ρ t s costToGoNext q` minimizes `doubleMinObj` over all discrete test
channels $W$. -/
theorem doubleMinObj_optimalTestChannel_le
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s D_stage : ℝ)
    (costToGoNext : Y t.succ → ℝ)
    (q : PMF (Y t.succ))
    (W : DiscreteChannel (X t.succ) (Y t.succ))
    (hsupp : ∀ xNext yNext,
      beliefPredictedInput src t belief xNext ≠ 0 → W xNext yNext ≠ 0 → q yNext ≠ 0) :
    doubleMinObj src ρ t belief s D_stage costToGoNext
        (optimalTestChannel ρ t s costToGoNext q) q ≤
      doubleMinObj src ρ t belief s D_stage costToGoNext W q := by
  rw [doubleMinObj_eq_baObjective_add, doubleMinObj_eq_baObjective_add,
    optimalTestChannel_eq_baChannelStep]
  have hle := baObjective_baChannelStep_le
    (beliefPredictedInput src t belief) (effDistortion ρ t s costToGoNext) 1 W q hsupp
  linarith

/-- Distortion formula `\eqref{distortion-point-s}` obtained by substituting the optimal
Boltzmann-tilted test channel `\eqref{AM-policy}` into `beliefCondDistortion`. -/
theorem optimalDistortion_eq
    {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (src : MarkovSource n X) (ρ : DistortionFamily n X Y)
    (t : Fin n) [Fintype (X t.succ)] [Fintype (Y t.succ)]
    (belief : PMF (X t.castSucc)) (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) :
    beliefCondDistortion src ρ t belief (optimalTestChannel ρ t s costToGoNext q) =
      ∑ xNext : X t.succ, ∑ yNext : Y t.succ,
        (beliefPredictedInput src t belief xNext).toReal *
          ((q yNext).toReal * boltzmannKernel ρ t s costToGoNext xNext yNext /
            boltzmannPartition ρ t s costToGoNext q xNext) *
          ρ t.succ xNext yNext := by
  simp only [beliefCondDistortion_def, toReal_optimalTestChannel_apply]

end DoubleMinimization

end Papers.arxiv_2411_11698
