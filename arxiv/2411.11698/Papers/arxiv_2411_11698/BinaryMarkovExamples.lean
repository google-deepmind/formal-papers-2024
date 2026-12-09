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

public import Papers.arxiv_2411_11698.Algorithms
public import PaperLib.InformationTheory.RateDistortion.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section IV Binary Symmetric Markov Source Examples

Formalization of the Hamming distortion, Table I binary belief matrices, uniform $N$-level
quantized belief grids, time-varying and time-invariant binary symmetric Markov source models
(Examples 1 and 2), stationary symmetric fixed-point verification, and symmetry preservation from
Section IV of `arXiv:2411.11698v1`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_11698.binaryHammingDistortionFamily`,
  `Papers.arxiv_2411_11698.binaryBeliefMatrix`,
  `Papers.arxiv_2411_11698.uniformBinaryBeliefGrid`,
  `uniformBinaryBeliefMatrices`: Hamming distortion, Table I belief matrix, and
  $N^2$-element quantization grid.
- `Papers.arxiv_2411_11698.timeVaryingBSMS`,
  `Papers.arxiv_2411_11698.timeVaryingBSMS_marginalPMF_eq_uniform`,
  `Papers.arxiv_2411_11698.example1_n2_forward_totalRate_nonneg`: time-varying binary symmetric
  Markov source (Example 1).
- `Papers.arxiv_2411_11698.timeInvariantBSMS`,
  `Papers.arxiv_2411_11698.symmetric_stationarity_step`,
  `Papers.arxiv_2411_11698.example2_symmetric_fixedPoint`,
  `Papers.arxiv_2411_11698.example2_forward_totalRate_nonneg`: time-invariant binary symmetric
  Markov source (Example 2), stationary fixed-point
  characterization, and symmetry preservation.

## Source correspondence

In `main.tex` (`arXiv:2411.11698v1`):
- `\label{numerical-results}`,
  `\label{example-time-invariant}`: `binaryHammingDistortionFamily`, `binaryBeliefMatrix`,
  `uniformBinaryBeliefGrid`, `uniformBinaryBeliefMatrices`, `timeVaryingBSMS`,
  `timeVaryingBSMS_marginalPMF_eq_uniform`, `example1_n2_forward_totalRate_nonneg`,
  `timeInvariantBSMS`, `symmetric_stationarity_step`, `example2_symmetric_fixedPoint`,
  `example2_forward_totalRate_nonneg`.

## Formalization notes

Wall-clock timing benchmarks (Table III) and floating-point trajectory plots (Figs. 2–3) are
empirical runtime illustrations of Algorithms 1–2; this module formalizes the mathematical
models, quantization grids, symmetry preservation, and stationary fixed-point theorem.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory ProbabilityTheory Set

namespace Papers.arxiv_2411_11698

section NumericalExamples

/-- Single-letter Hamming distortion family $\rho_t(x_t, y_t) = \mathbf{1}_{x_t \ne y_t}$ on
`Bool` (Section IV). -/
def binaryHammingDistortionFamily (n : ℕ) :
    DistortionFamily n (fun _ ↦ Bool) (fun _ ↦ Bool) :=
  fun _ x y ↦ hammingDistortion Bool x y

@[simp] theorem binaryHammingDistortionFamily_apply (n : ℕ) (t : Fin (n + 1)) (x y : Bool) :
    binaryHammingDistortionFamily n t x y = hammingDistortion Bool x y := rfl

theorem binaryHammingDistortionFamily_nonneg (n : ℕ) (t : Fin (n + 1)) (x y : Bool) :
    0 ≤ binaryHammingDistortionFamily n t x y :=
  hammingDistortion_nonneg Bool x y

theorem binaryHammingDistortionFamily_le_one (n : ℕ) (t : Fin (n + 1)) (x y : Bool) :
    binaryHammingDistortionFamily n t x y ≤ 1 :=
  hammingDistortion_le_one Bool x y

/-- Binary distribution on `Bool` assigning probability `p` to `true` and `1 - p` to `false`. -/
def bernoulliBoolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun x : Bool ↦ ENNReal.ofReal (if x then p else 1 - p)) (by
    simp [← ENNReal.ofReal_add, hp0, sub_nonneg.mpr hp1])

@[simp] theorem toReal_bernoulliBoolPMF_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBoolPMF p hp0 hp1 true).toReal = p := by
  simp [bernoulliBoolPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal hp0]

@[simp] theorem toReal_bernoulliBoolPMF_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBoolPMF p hp0 hp1 false).toReal = 1 - p := by
  simp [bernoulliBoolPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

theorem bernoulliBoolPMF_half :
    bernoulliBoolPMF (1 / 2) (by norm_num) (by norm_num) = PMF.uniformFintype Bool := by
  ext x
  apply (ENNReal.toReal_eq_toReal_iff' ((bernoulliBoolPMF _ _ _).apply_ne_top x)
    ((PMF.uniformFintype Bool).apply_ne_top x)).mp
  cases x
  · simp; norm_num
  · simp

/-- Binary belief matrix $P_t^o(x_{t-1} \mid y_{t-1})$ from Table 1
with $P(\mathrm{true} \mid \mathrm{false}) = \alpha_t^{00}$ and
$P(\mathrm{true} \mid \mathrm{true}) = \alpha_t^{01}$. -/
def binaryBeliefMatrix (α00 α01 : ℝ) (h00_0 : 0 ≤ α00) (h00_1 : α00 ≤ 1)
    (h01_0 : 0 ≤ α01) (h01_1 : α01 ≤ 1) : Bool → PMF Bool
  | false => bernoulliBoolPMF α00 h00_0 h00_1
  | true => bernoulliBoolPMF α01 h01_0 h01_1

@[simp] theorem binaryBeliefMatrix_false (α00 α01 : ℝ) (h00_0 : 0 ≤ α00) (h00_1 : α00 ≤ 1)
    (h01_0 : 0 ≤ α01) (h01_1 : α01 ≤ 1) :
    binaryBeliefMatrix α00 α01 h00_0 h00_1 h01_0 h01_1 false =
      bernoulliBoolPMF α00 h00_0 h00_1 := rfl

@[simp] theorem binaryBeliefMatrix_true (α00 α01 : ℝ) (h00_0 : 0 ≤ α00) (h00_1 : α00 ≤ 1)
    (h01_0 : 0 ≤ α01) (h01_1 : α01 ≤ 1) :
    binaryBeliefMatrix α00 α01 h00_0 h00_1 h01_0 h01_1 true =
      bernoulliBoolPMF α01 h01_0 h01_1 := rfl

/-- Uniform midpoint quantization level $(i + 1/2) / N \in (0, 1)$ for $i \in \mathrm{Fin}\,N$. -/
def qLevel (N : ℕ) (i : Fin N) : ℝ :=
  ((i.1 : ℝ) + 1 / 2) / (N : ℝ)

theorem qLevel_pos {N : ℕ} (hN : 0 < N) (i : Fin N) : 0 < qLevel N i := by
  dsimp only [qLevel]; exact div_pos (by positivity) (Nat.cast_pos.mpr hN)

theorem qLevel_lt_one {N : ℕ} (hN : 0 < N) (i : Fin N) : qLevel N i < 1 := by
  dsimp only [qLevel]
  rw [div_lt_one (Nat.cast_pos.mpr hN)]
  have hi : (i.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
  linarith

/-- Uniform $N$-level quantized belief-state grid $\mathcal{B}_t$ on `Bool` (Section IV). -/
def uniformBinaryBeliefGrid (n N : ℕ) (hN : 0 < N) : BeliefGrid n (fun _ ↦ Bool) where
  grid := fun _ ↦ (List.finRange N).map fun i ↦
    bernoulliBoolPMF (qLevel N i) (qLevel_pos hN i).le (qLevel_lt_one hN i).le
  grid_ne_nil := fun _ ↦ by
    rw [ne_eq, ← List.length_eq_zero_iff, List.length_map, List.length_finRange]
    exact hN.ne'

/-- Collection of all $N^2$ quantized binary belief matrices $P_t^o(x_{t-1} \mid y_{t-1})$ formed
by pairs $(\alpha_t^{00}, \alpha_t^{01})$ from the $N$ uniform quantization levels (Section IV). -/
def uniformBinaryBeliefMatrices (N : ℕ) (hN : 0 < N) : List (Bool → PMF Bool) :=
  (List.finRange N).flatMap fun i ↦
    (List.finRange N).map fun j ↦
      binaryBeliefMatrix (qLevel N i) (qLevel N j)
        (qLevel_pos hN i).le (qLevel_lt_one hN i).le
        (qLevel_pos hN j).le (qLevel_lt_one hN j).le

theorem uniformBinaryBeliefMatrices_length (N : ℕ) (hN : 0 < N) :
    (uniformBinaryBeliefMatrices N hN).length = N ^ 2 := by
  dsimp only [uniformBinaryBeliefMatrices]
  rw [List.length_flatMap]
  simp_rw [List.length_map, List.length_finRange, List.map_const', List.sum_replicate,
    List.length_finRange, smul_eq_mul, sq]

private lemma channelOutputPMF_uniform_bsc (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    channelOutputPMF (PMF.uniformFintype Bool) (binarySymmetricChannel ε h0 h1) =
      PMF.uniformFintype Bool := by
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF _ _).apply_ne_top y)
    ((PMF.uniformFintype Bool).apply_ne_top y)).mp
  rw [toReal_channelOutputPMF_apply]
  simp_rw [toReal_binarySymmetricChannel_apply]
  cases y <;> simp <;> ring

private lemma prefixPMF_last_succ {n : ℕ} {X : Fin (n + 1) → Type*} [∀ t, Nonempty (X t)]
    (src : MarkovSource n X) (k : ℕ) :
    (src.prefixPMF (k + 1)).map PrefixTuple.last =
      channelOutputPMF ((src.prefixPMF k).map PrefixTuple.last) (src.stepAt k) := by
  change (channelJointPMF (src.prefixPMF k) (fun xPrev ↦ src.stepAt k xPrev.last)).map Prod.snd = _
  rw [map_snd_channelJointPMF, channelOutputPMF_def, channelOutputPMF_def, PMF.bind_map]
  rfl

/-- Time-varying binary symmetric Markov source (Example 1) with
uniform initial law and stagewise transition matrix
$\begin{pmatrix} 1 - \alpha_t & \alpha_t \\ \alpha_t & 1 - \alpha_t \end{pmatrix}$. -/
def timeVaryingBSMS (n : ℕ) (α : Fin n → ℝ) (h0 : ∀ t, 0 ≤ α t) (h1 : ∀ t, α t ≤ 1) :
    MarkovSource n (fun _ ↦ Bool) where
  init := PMF.uniformFintype Bool
  step t := binarySymmetricChannel (α t) (h0 t) (h1 t)

private lemma marginalPMF_eq {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ t, Nonempty (X t)] (src : MarkovSource n X) (t : Fin (n + 1)) :
    src.marginalPMF t = (stageFin_val_of_lt t) ▸ (src.prefixPMF t.1).map PrefixTuple.last := rfl

private lemma boltzmannPartition_eq {n : ℕ} {X Y : Fin (n + 1) → Type*}
    (ρ : DistortionFamily n X Y) (t : Fin n) [Fintype (Y t.succ)] (s : ℝ)
    (costToGoNext : Y t.succ → ℝ) (q : PMF (Y t.succ)) (xNext : X t.succ) :
    boltzmannPartition ρ t s costToGoNext q xNext =
      ∑ yNext : Y t.succ, (q yNext).toReal * boltzmannKernel ρ t s costToGoNext xNext yNext := rfl

/-- Every stage marginal distribution of `timeVaryingBSMS` is uniform
(`PMF.uniformFintype Bool`). -/
theorem timeVaryingBSMS_marginalPMF_eq_uniform (n : ℕ) (α : Fin n → ℝ)
    (h0 : ∀ t, 0 ≤ α t) (h1 : ∀ t, α t ≤ 1) (t : Fin (n + 1)) :
    (timeVaryingBSMS n α h0 h1).marginalPMF t = PMF.uniformFintype Bool := by
  have hprefix : ∀ (k : ℕ) (hk : k ≤ n),
      ((timeVaryingBSMS n α h0 h1).prefixPMF k).map PrefixTuple.last =
        PMF.uniformFintype Bool := by
    intro k
    induction k with
    | zero =>
        intro _
        rw [MarkovSource.prefixPMF_zero]
        dsimp only [timeVaryingBSMS]
        exact PMF.map_id _
    | succ k ih =>
        intro hk1
        have hk : k < n := by omega
        have hstep_last := prefixPMF_last_succ (timeVaryingBSMS n α h0 h1) k
        rw [hstep_last, ih hk.le]
        have hstep_eq : (timeVaryingBSMS n α h0 h1).stepAt k =
            binarySymmetricChannel (α ⟨k, hk⟩) (h0 ⟨k, hk⟩) (h1 ⟨k, hk⟩) := by
          ext xPrev xNext
          rw [MarkovSource.stepAt_fin (timeVaryingBSMS n α h0 h1) ⟨k, hk⟩ xPrev xNext]
          simp [timeVaryingBSMS]
        rw [hstep_eq]
        exact channelOutputPMF_uniform_bsc (α ⟨k, hk⟩) (h0 ⟨k, hk⟩) (h1 ⟨k, hk⟩)
  rw [marginalPMF_eq, hprefix t.1 (Nat.le_of_lt_succ t.2)]
  simp

/-- Concrete $n = 2$ time-varying BSMS parameters for Example 1 (`α₀ = 1/5`, `α₁ = 2/5`). -/
def example1AlphaN2 (t : Fin 2) : ℝ :=
  if t.1 = 0 then 1 / 5 else 2 / 5

lemma example1AlphaN2_nonneg (t : Fin 2) : 0 ≤ example1AlphaN2 t := by
  dsimp only [example1AlphaN2]; split_ifs <;> norm_num

lemma example1AlphaN2_le_one (t : Fin 2) : example1AlphaN2 t ≤ 1 := by
  dsimp only [example1AlphaN2]; split_ifs <;> norm_num

/-- Concrete $n = 2$ instantiation of `forwardDP` on `timeVaryingBSMS` (`N = 2`, `s = -2`, `K = 2`)
yields a nonnegative total approximate rate. -/
theorem example1_n2_forward_totalRate_nonneg :
    0 ≤ (forwardDP
      (timeVaryingBSMS 2 example1AlphaN2 example1AlphaN2_nonneg example1AlphaN2_le_one)
      (binaryHammingDistortionFamily 2)
      (uniformBinaryBeliefGrid 2 2 (by norm_num))
      (fun _ ↦ (-2 : ℝ)) 2
      (binarySymmetricChannel (1 / 5) (by norm_num) (by norm_num))).totalRate :=
  forwardDP_totalRate_nonneg _ _ _ _ _ _

/-- Time-invariant binary symmetric Markov source (Example 2)
with constant transition matrix
$\begin{pmatrix} 1 - \alpha & \alpha \\ \alpha & 1 - \alpha \end{pmatrix}$. -/
def timeInvariantBSMS (n : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    MarkovSource n (fun _ ↦ Bool) :=
  timeVaryingBSMS n (fun _ ↦ α) (fun _ ↦ h0) (fun _ ↦ h1)

theorem timeInvariantBSMS_marginalPMF_eq_uniform (n : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (t : Fin (n + 1)) :
    (timeInvariantBSMS n α h0 h1).marginalPMF t = PMF.uniformFintype Bool :=
  timeVaryingBSMS_marginalPMF_eq_uniform n (fun _ ↦ α) (fun _ ↦ h0) (fun _ ↦ h1) t

/-- Concrete parameter $\alpha = 2/5$ (`0.4`) in Example 2. -/
def example2Alpha : ℝ := 2 / 5

/-- Concrete Lagrangian slope $s = -2$ in Examples 1 and 2. -/
def example2Slope : ℝ := -2

/-- **Stationary symmetry theorem for Example 2**:
when the belief matrix is symmetric ($\alpha_t^{01} = 1 - \alpha_t^{00}$), the output distribution
is uniform (`PMF.uniformFintype Bool`), and future cost-to-go is symmetric
(`costToGoNext true = costToGoNext false`):
1. the marginal predicted source distribution under uniform $Y_{t-1}$ is uniform;
2. the Boltzmann partition function satisfies $Z_t(\mathrm{false}) = Z_t(\mathrm{true})$;
3. the optimal test channel $W^* = \mathrm{optimalTestChannel}$ is symmetric
   ($W^*(\mathrm{true} \mid \mathrm{false}) = W^*(\mathrm{false} \mid \mathrm{true})$);
4. the marginal updated output distribution under uniform $Y_{t-1}$ remains uniform;
5. the Bayes belief update `beliefBayesUpdate` preserves symmetry across `(yPrev, yNext)`. -/
theorem symmetric_stationarity_step {n : ℕ} (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (t : Fin n) (s : ℝ) (costToGoNext : Bool → ℝ)
    (hcost : costToGoNext true = costToGoNext false)
    (α00 : ℝ) (h00_0 : 0 ≤ α00) (h00_1 : α00 ≤ 1) :
    let src := timeInvariantBSMS n α h0 h1
    let ρ := binaryHammingDistortionFamily n
    let beliefMat : Bool → PMF Bool := binaryBeliefMatrix α00 (1 - α00) h00_0 h00_1
      (sub_nonneg.mpr h00_1) (sub_le_self 1 h00_0)
    let q : PMF Bool := PMF.uniformFintype Bool
    let Wstar : DiscreteChannel ((fun _ : Fin (n + 1) ↦ Bool) t.succ)
      ((fun _ : Fin (n + 1) ↦ Bool) t.succ) := optimalTestChannel ρ t s costToGoNext q
    channelOutputPMF (PMF.uniformFintype Bool)
        (fun yPrev ↦ beliefPredictedInput src t (beliefMat yPrev)) = PMF.uniformFintype Bool ∧
      boltzmannPartition ρ t s costToGoNext q false =
        boltzmannPartition ρ t s costToGoNext q true ∧
      (Wstar false true).toReal = (Wstar true false).toReal ∧
      channelOutputPMF (PMF.uniformFintype Bool)
        (fun yPrev ↦ optimalOutputDist (Y := fun _ ↦ Bool) src t (beliefMat yPrev) Wstar) =
        PMF.uniformFintype Bool ∧
      ∀ (yPrev yNext xNext : Bool),
        (beliefBayesUpdate (Y := fun _ ↦ Bool)
          src t (beliefMat (!yPrev)) Wstar (!yNext) (!xNext)).toReal =
          (beliefBayesUpdate (Y := fun _ ↦ Bool)
            src t (beliefMat yPrev) Wstar yNext xNext).toReal := by
  intro src ρ beliefMat q Wstar
  have hpred_sym : ∀ (yPrev xNext : Bool),
      (beliefPredictedInput src t (beliefMat (!yPrev)) (!xNext)).toReal =
        (beliefPredictedInput src t (beliefMat yPrev) xNext).toReal := by
    intro yPrev xNext
    rw [toReal_beliefPredictedInput_apply, toReal_beliefPredictedInput_apply]
    dsimp only [src, timeInvariantBSMS, timeVaryingBSMS, beliefMat]
    simp_rw [toReal_binarySymmetricChannel_apply]
    cases yPrev <;> cases xNext <;> simp <;> ring
  have hpred_unif :
      channelOutputPMF (PMF.uniformFintype Bool)
        (fun yPrev ↦ beliefPredictedInput src t (beliefMat yPrev)) = PMF.uniformFintype Bool := by
    ext xNext
    apply (ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF _ _).apply_ne_top xNext)
      ((PMF.uniformFintype Bool).apply_ne_top xNext)).mp
    rw [toReal_channelOutputPMF_apply]
    simp_rw [toReal_beliefPredictedInput_apply]
    dsimp only [src, timeInvariantBSMS, timeVaryingBSMS, beliefMat]
    simp_rw [toReal_binarySymmetricChannel_apply]
    cases xNext <;> simp <;> ring
  have hZ : boltzmannPartition ρ t s costToGoNext q false =
      boltzmannPartition ρ t s costToGoNext q true := by
    rw [boltzmannPartition_eq, boltzmannPartition_eq]
    dsimp only [ρ, q]
    simp_rw [boltzmannKernel_def, binaryHammingDistortionFamily_apply, hammingDistortion_def]
    simp [hcost, add_comm]
  have hW_off : (Wstar false true).toReal = (Wstar true false).toReal := by
    dsimp only [Wstar]
    rw [toReal_optimalTestChannel_apply, toReal_optimalTestChannel_apply, hZ]
    dsimp only [ρ, q]
    simp_rw [boltzmannKernel_def, binaryHammingDistortionFamily_apply, hammingDistortion_def]
    simp [hcost]
  have hW_diag : (Wstar false false).toReal = (Wstar true true).toReal := by
    dsimp only [Wstar]
    rw [toReal_optimalTestChannel_apply, toReal_optimalTestChannel_apply, hZ]
    dsimp only [ρ, q]
    simp_rw [boltzmannKernel_def, binaryHammingDistortionFamily_apply, hammingDistortion_def]
    simp [hcost]
  have hout_sym : ∀ (yPrev yNext : Bool),
      (optimalOutputDist (Y := fun _ ↦ Bool) src t (beliefMat (!yPrev)) Wstar (!yNext)).toReal =
        (optimalOutputDist (Y := fun _ ↦ Bool) src t (beliefMat yPrev) Wstar yNext).toReal := by
    intro yPrev yNext
    rw [toReal_optimalOutputDist_apply, toReal_optimalOutputDist_apply]
    simp only [Fintype.sum_bool]
    rw [← hpred_sym yPrev false, ← hpred_sym yPrev true]
    cases yNext <;> simp [hW_off, hW_diag] <;> ring
  have hout_unif :
      channelOutputPMF (PMF.uniformFintype Bool)
        (fun yPrev ↦ optimalOutputDist (Y := fun _ ↦ Bool) src t (beliefMat yPrev) Wstar) =
        PMF.uniformFintype Bool := by
    ext yNext
    apply (ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF _ _).apply_ne_top yNext)
      ((PMF.uniformFintype Bool).apply_ne_top yNext)).mp
    rw [toReal_channelOutputPMF_apply]
    have hflip0 := hout_sym false false
    have hflip1 := hout_sym false true
    have hsum1 :
        (optimalOutputDist (Y := fun _ ↦ Bool) src t (beliefMat false) Wstar false).toReal +
        (optimalOutputDist (Y := fun _ ↦ Bool) src t (beliefMat false) Wstar true).toReal = 1 := by
      have hs := PMF.sum_toReal_eq_one
        (optimalOutputDist (Y := fun _ ↦ Bool) src t (beliefMat false) Wstar)
      simpa [add_comm] using hs
    cases yNext <;> simp at hflip0 hflip1 ⊢ <;> linarith
  have hbayes : ∀ (yPrev yNext xNext : Bool),
      (beliefBayesUpdate (Y := fun _ ↦ Bool)
        src t (beliefMat (!yPrev)) Wstar (!yNext) (!xNext)).toReal =
        (beliefBayesUpdate (Y := fun _ ↦ Bool)
          src t (beliefMat yPrev) Wstar yNext xNext).toReal := by
    intro yPrev yNext xNext
    have hout_eq :
        channelOutputPMF (beliefPredictedInput src t (beliefMat (!yPrev))) Wstar (!yNext) =
          channelOutputPMF (beliefPredictedInput src t (beliefMat yPrev)) Wstar yNext := by
      apply (ENNReal.toReal_eq_toReal_iff'
        ((channelOutputPMF _ _).apply_ne_top (!yNext))
        ((channelOutputPMF _ _).apply_ne_top yNext)).mp
      exact hout_sym yPrev yNext
    have hW_eq : (Wstar (!xNext) (!yNext)).toReal = (Wstar xNext yNext).toReal := by
      cases xNext <;> cases yNext <;> simp [hW_off, hW_diag]
    rw [beliefBayesUpdate_def, beliefBayesUpdate_def]
    split_ifs with hpy1 hpy2 hpy2
    · simp
    · exact False.elim (hpy2 (hout_eq ▸ hpy1))
    · exact False.elim (hpy1 (hout_eq.symm ▸ hpy2))
    · rw [PMF.ofFintype_apply, PMF.ofFintype_apply, hout_eq,
        ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_mul,
        hpred_sym, hW_eq]
  exact ⟨hpred_unif, hZ, hW_off, hout_unif, hbayes⟩

/-- **Stationary symmetric fixed point for Example 2**:
at uniform prior belief `bUnif = PMF.uniformFintype Bool` and symmetric future cost-to-go
`costToGoNext true = costToGoNext false` on `timeInvariantBSMS`, the uniform output distribution
`qUnif = PMF.uniformFintype Bool` is an exact fixed point of the stagewise alternating minimization
step, every marginal multiplier $c_t(y_t)$ equals $1$, and the stopping gap vanishes identically
(`stoppingGap = 0`). -/
theorem example2_symmetric_fixedPoint {n : ℕ} (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (t : Fin n) (s : ℝ) (costToGoNext : Bool → ℝ)
    (hcost : costToGoNext true = costToGoNext false) :
    let src := timeInvariantBSMS n α h0 h1
    let ρ := binaryHammingDistortionFamily n
    let bUnif : PMF Bool := PMF.uniformFintype Bool
    let qUnif : PMF Bool := PMF.uniformFintype Bool
    let WStar : DiscreteChannel ((fun _ : Fin (n + 1) ↦ Bool) t.succ)
      ((fun _ : Fin (n + 1) ↦ Bool) t.succ) :=
      optimalTestChannel ρ t s costToGoNext qUnif
    optimalOutputDist (Y := fun _ ↦ Bool) src t bUnif WStar = qUnif ∧
      (∀ yNext : Bool,
        amMarginalMultiplier (Y := fun _ ↦ Bool) src ρ t bUnif s costToGoNext qUnif yNext = 1) ∧
      stoppingGap (Y := fun _ ↦ Bool) src ρ t bUnif s costToGoNext qUnif = 0 := by
  intro src ρ bUnif qUnif WStar
  have hpred : beliefPredictedInput src t bUnif = PMF.uniformFintype Bool := by
    rw [beliefPredictedInput_def]
    exact channelOutputPMF_uniform_bsc α h0 h1
  have hZ : boltzmannPartition ρ t s costToGoNext qUnif false =
      boltzmannPartition ρ t s costToGoNext qUnif true := by
    rw [boltzmannPartition_eq, boltzmannPartition_eq]
    dsimp only [ρ, qUnif]
    simp_rw [boltzmannKernel_def, binaryHammingDistortionFamily_apply, hammingDistortion_def]
    simp [hcost, add_comm]
  have hmult : ∀ yNext : Bool,
      amMarginalMultiplier (Y := fun _ ↦ Bool) src ρ t bUnif s costToGoNext qUnif yNext = 1 := by
    intro yNext
    rw [amMarginalMultiplier_def, Fintype.sum_bool, hpred]
    have hZ_ne : boltzmannPartition ρ t s costToGoNext qUnif false ≠ 0 :=
      (boltzmannPartition_pos ρ t s costToGoNext qUnif false).ne'
    have hq_half : ∀ b : Bool, (PMF.uniformFintype Bool b).toReal = 1 / 2 := by
      intro b; simp
    have hZ_eq : boltzmannPartition ρ t s costToGoNext qUnif false =
        2⁻¹ * boltzmannKernel ρ t s costToGoNext false yNext +
          2⁻¹ * boltzmannKernel ρ t s costToGoNext true yNext := by
      rw [boltzmannPartition_eq, Fintype.sum_bool]
      dsimp only [ρ, qUnif]
      simp_rw [hq_half, boltzmannKernel_def, binaryHammingDistortionFamily_apply,
        hammingDistortion_def]
      (cases yNext <;> simp [hcost]); ring
    rw [← hZ, hq_half false, hq_half true, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
      add_comm (_ * boltzmannKernel ρ t s costToGoNext true yNext), one_div, ← hZ_eq]
    exact div_self hZ_ne
  have hfp : optimalOutputDist (Y := fun _ ↦ Bool) src t bUnif WStar = qUnif := by
    ext yNext
    apply (ENNReal.toReal_eq_toReal_iff'
      ((optimalOutputDist (Y := fun _ ↦ Bool) src t bUnif WStar).apply_ne_top yNext)
      (qUnif.apply_ne_top yNext)).mp
    rw [show WStar = optimalTestChannel ρ t s costToGoNext qUnif from rfl,
      toReal_optimalOutputDist_optimalTestChannel, hmult yNext, mul_one]
  exact ⟨hfp, hmult,
    (stoppingGap_eq_zero_iff (Y := fun _ ↦ Bool) src ρ t bUnif s costToGoNext qUnif).2
      (fun yNext ↦ (hmult yNext).le)⟩

/-- Concrete $n = 2$ instantiation of `forwardDP` for Example 2 (`\label{example-time-invariant}`,
`α = 2/5`, `s = -2`, `N = 3`, `K = 2`) yields a nonnegative total approximate rate. -/
theorem example2_forward_totalRate_nonneg :
    0 ≤ (forwardDP
      (timeInvariantBSMS 2 example2Alpha (by norm_num [example2Alpha])
        (by norm_num [example2Alpha]))
      (binaryHammingDistortionFamily 2)
      (uniformBinaryBeliefGrid 2 3 (by norm_num))
      (fun _ ↦ example2Slope) 2
      (binarySymmetricChannel (1 / 5) (by norm_num) (by norm_num))).totalRate :=
  forwardDP_totalRate_nonneg _ _ _ _ _ _

end NumericalExamples

end Papers.arxiv_2411_11698

end
