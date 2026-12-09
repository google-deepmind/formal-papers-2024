/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Yirka, "Even quantum advice is
   unlikely to solve PP", arXiv:2403.09994 (v2), https://arxiv.org/abs/2403.09994, DOI:
   https://doi.org/10.4086/toc.2025.v021a007. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.QMA
public import Papers.arxiv_2403_09994.Prerequisites.Computability.Quantum.NonuniformCircuit

import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
import CslibFrontier.Computability.Complexity.Classes.QMA.MA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oblivious Two-Stage Quantum Proof Classes (`YQP`, `YQP*`, and `YQP*/poly`)

This module formalizes uniform two-stage quantum verification protocols with an intermediate
single-qubit advice-testing measurement (`TwoStageQuantumFamily`), defining the untrusted-advice /
oblivious-proof classes `YQP` and `YQPStar` (`YQP*`) introduced by Aaronson (2007) and refined by
Aaronson and Drucker (2014), together with the classical-advice extension `YQPStarPoly`
(`YQP*/poly`).

In a two-stage protocol `Y_n(x, ρ)`, Stage 1 applies a uniform circuit `A_n` to the `n`-bit input
`x`, a `p(n)`-qubit mixed state `ρ` (`IsDensityMatrix ρ`), and zero-initialized ancillas, then
measures a designated advice-testing wire `advWire n` to obtain `b_adv ∈ {0, 1}`. Conditioned on
`b_adv = 1`, Stage 2 applies `B_n` to the post-measurement state and measures `outWire n` to obtain
`b_out ∈ {0, 1}`:
* **Completeness**: for every input length `n`, there exists a density matrix `ρ_n` on `p(n)` qubits
  such that `E[b_adv] ≥ 9/10` on all `x ∈ {0, 1}^n`.
* **Soundness**: for every `x` and every density matrix `ρ` satisfying `E[b_adv] ≥ 1/10`,
  `Pr[b_out = L(x) | b_adv = 1] ≥ 9/10`.
* **Input-oblivious Stage 1 (`YQP*`)**: Stage 1 (`A_n` and `advWire n`) acts exclusively on the
  advice and ancilla registers (wires `≥ n`), so `b_adv` is independent of `x`.

Using coherent deferred measurement of `b_adv` into a fresh ancilla qubit followed by `CNOT`
output swapping, we prove `BQP ⊆ YQPStar ⊆ YQP ⊆ QMA`, `YQP ⊆ BQPQPoly`, and
`YQPStarPoly ⊆ BQPQPoly` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.Quantum.TwoStageQuantumFamily`: polynomial-time uniform two-stage
  Hadamard–Toffoli circuit family with designated `advWire` and `outWire`.
* `PaperLib.Computability.Quantum.TwoStageQuantumFamily.IsInputObliviousStage1`: Stage-1 gates and
  `advWire` act only on wires `≥ n`.
* `PaperLib.Computability.Quantum.TwoStageQuantumFamily.IsYQPVerifier`: mixed-state completeness
  (`≥ 9/10`) and conditional soundness (`advProb ≥ 1/10 → condOutProb ≥ 9/10`).
* `PaperLib.Computability.Quantum.YQP`, `PaperLib.Computability.Quantum.YQPStar`: untrusted quantum
  advice classes `YQP` and `YQP*`.
* `PaperLib.Computability.Quantum.ClassicalAdviceTwoStageFamily`,
  `PaperLib.Computability.Quantum.YQPStarPoly`: two-stage protocols with polynomial-length classical
  advice (`YQP*/poly`).

## Main results

* `PaperLib.Computability.Quantum.TwoStageQuantumFamily.advProbAt_eq_of_isInputObliviousStage1`:
  when Stage 1 is input-oblivious, `E[b_adv]` is independent of the `n`-bit input `x`.
* `PaperLib.Computability.Quantum.BQP_subset_YQPStar`: `BQP ⊆ YQP*`.
* `PaperLib.Computability.Quantum.YQPStar_subset_YQP`: `YQP* ⊆ YQP`.
* `PaperLib.Computability.Quantum.YQP_subset_QMA`: `YQP ⊆ QMA`.
* `PaperLib.Computability.Quantum.YQP_subset_BQPQPoly`: `YQP ⊆ BQP/qpoly`.
* `PaperLib.Computability.Quantum.YQPStar_subset_YQPStarPoly`,
  `PaperLib.Computability.Quantum.YQPStarPoly_subset_BQPQPoly`: `YQP* ⊆ YQP*/poly ⊆ BQP/qpoly`.

## References

* S. Aaronson, *The Learnability of Quantum States* (2007), Proceedings of the Royal Society A
  463(2088), 3089–3114, doi:10.1098/rspa.2007.0113.
* S. Aaronson and A. Drucker, *A Full Characterization of Quantum Advice* (2014), SIAM Journal on
  Computing 43(3), 1131–1183, Section 2 & Section 5, doi:10.1137/110856939.

## Tags

quantum complexity, YQP, oblivious QMA, untrusted quantum advice, deferred measurement
-/

public section

namespace PaperLib.Computability.Quantum

open Cslib Cslib.Complexity Cslib.Quantum Cslib.Quantum.GateCode Finset
open _root_.Turing.MultiTapeTM
  (ComputableInPolyTime encBits encBits_apply encList encPair encUnary)
open scoped InnerProductSpace

/-! ### 1. Uniform two-stage quantum verification families -/

/-- A **polynomial-time uniform two-stage quantum circuit family** over `{Hadamard, NOT, CNOT,
Toffoli}`: at input length `n`, the `width n`-qubit register holds `x` on `0 .. n - 1`, a
`adviceLength n`-qubit state `ρ` on `n .. n + adviceLength n - 1`, and zeros elsewhere; Stage 1 runs
`stage1Gates n` and measures `advWire n`,
  and Stage 2 runs `stage2Gates n` and measures `outWire n`. -/
structure TwoStageQuantumFamily where
  /-- Total number of qubits at input length `n`. -/
  width : ℕ → ℕ
  /-- Number of advice/witness qubits at input length `n`. -/
  adviceLength : ℕ → ℕ
  /-- Designated 1-qubit advice-testing wire measured after Stage 1. -/
  advWire : ℕ → ℕ
  /-- Designated 1-qubit output wire measured after Stage 2. -/
  outWire : ℕ → ℕ
  /-- Gate codes of Stage 1 (`A_n`). -/
  stage1Gates : ℕ → List GateCode
  /-- Gate codes of Stage 2 (`B_n`). -/
  stage2Gates : ℕ → List GateCode
  computableInPolyTime_width : ComputableInPolyTime width encUnary encUnary
  computableInPolyTime_adviceLength : ComputableInPolyTime adviceLength encUnary encUnary
  computableInPolyTime_advWire : ComputableInPolyTime advWire encUnary encUnary
  computableInPolyTime_outWire : ComputableInPolyTime outWire encUnary encUnary
  computableInPolyTime_stage1Gates :
    ComputableInPolyTime stage1Gates encUnary (encList encGateCode)
  computableInPolyTime_stage2Gates :
    ComputableInPolyTime stage2Gates encUnary (encList encGateCode)
  add_adviceLength_le : ∀ n, n + adviceLength n ≤ width n
  advWire_lt : ∀ n, advWire n < width n
  outWire_lt : ∀ n, outWire n < width n
  wellFormed_stage1 : ∀ n, ∀ g ∈ stage1Gates n, WellFormed (width n) g
  wellFormed_stage2 : ∀ n, ∀ g ∈ stage2Gates n, WellFormed (width n) g

namespace TwoStageQuantumFamily

variable (Y : TwoStageQuantumFamily)

theorem width_pos (n : ℕ) : 0 < Y.width n :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (Y.advWire_lt n)

theorem le_width (n : ℕ) : n ≤ Y.width n :=
  (Nat.le_add_right n _).trans (Y.add_adviceLength_le n)

/-- Embedding of the `adviceLength n` advice qubits `n .. n + adviceLength n - 1`. -/
def adviceQubits (n : ℕ) : Fin (Y.adviceLength n) ↪ Fin (Y.width n) :=
  blockEmb n (Y.add_adviceLength_le n)

@[simp]
theorem adviceQubits_apply_val (n : ℕ) (i : Fin (Y.adviceLength n)) :
    (Y.adviceQubits n i : ℕ) = i.val + n :=
  blockEmb_apply_val n (Y.add_adviceLength_le n) i

/-- Linear map sending a pure advice state `ψ` to the unnormalized post-Stage-1 state projected onto
`advWire n = true` at parameter `n` and input bits `x`. -/
noncomputable def stage1AcceptMapAt (n : ℕ) (x : List Bool) :
    Qubits (Y.adviceLength n) →ₗ[ℂ] Qubits (Y.width n) :=
  projOutcomes (fun y : Fin (Y.width n) → Bool ↦ y ⟨Y.advWire n, Y.advWire_lt n⟩ = true) ∘ₗ
    (Circuit.eval (Circuit.ofCodes (Y.width n) (Y.stage1Gates n))).toLinearMap ∘ₗ
    (embedState (Y.adviceQubits n) (inputState (Y.width n) x)).toLinearMap

/-- Linear map sending a pure advice state `ψ` to the unnormalized post-Stage-2 state projected onto
`advWire n = true` after Stage 1 and `outWire n = b` after Stage 2. -/
noncomputable def jointAcceptMapAt (n : ℕ) (x : List Bool) (b : Bool) :
    Qubits (Y.adviceLength n) →ₗ[ℂ] Qubits (Y.width n) :=
  projOutcomes (fun y : Fin (Y.width n) → Bool ↦ y ⟨Y.outWire n, Y.outWire_lt n⟩ = b) ∘ₗ
    (Circuit.eval (Circuit.ofCodes (Y.width n) (Y.stage2Gates n))).toLinearMap ∘ₗ
    Y.stage1AcceptMapAt n x

/-- Expected value `E[b_adv] = Pr[b_adv = 1]` on input `x` and `n`-indexed density matrix `ρ`. -/
noncomputable def advProbAt (n : ℕ) (x : List Bool)
    (ρ : Matrix (Fin (Y.adviceLength n) → Bool) (Fin (Y.adviceLength n) → Bool) ℂ) : ℝ :=
  densityQuadForm (Y.stage1AcceptMapAt n x) ρ

/-- Joint probability `Pr[b_adv = 1 ∧ b_out = b]` on input `x` and `n`-indexed density matrix `ρ`.
-/
noncomputable def jointProbAt (n : ℕ) (x : List Bool) (b : Bool)
    (ρ : Matrix (Fin (Y.adviceLength n) → Bool) (Fin (Y.adviceLength n) → Bool) ℂ) : ℝ :=
  densityQuadForm (Y.jointAcceptMapAt n x b) ρ

/-- Conditional probability `Pr[b_out = b | b_adv = 1] = jointProbAt / advProbAt`. -/
noncomputable def condOutProbAt (n : ℕ) (x : List Bool) (b : Bool)
    (ρ : Matrix (Fin (Y.adviceLength n) → Bool) (Fin (Y.adviceLength n) → Bool) ℂ) : ℝ :=
  Y.jointProbAt n x b ρ / Y.advProbAt n x ρ

/-- Expected value `E[b_adv]` on input `x` (`n = x.length`) and density matrix `ρ`. -/
noncomputable abbrev advProb (x : List Bool)
    (ρ : Matrix (Fin (Y.adviceLength x.length) → Bool)
      (Fin (Y.adviceLength x.length) → Bool) ℂ) : ℝ :=
  Y.advProbAt x.length x ρ

/-- Joint probability `Pr[b_adv = 1 ∧ b_out = b]` on input `x` (`n = x.length`) and `ρ`. -/
noncomputable abbrev jointProb (x : List Bool) (b : Bool)
    (ρ : Matrix (Fin (Y.adviceLength x.length) → Bool)
      (Fin (Y.adviceLength x.length) → Bool) ℂ) : ℝ :=
  Y.jointProbAt x.length x b ρ

/-- Conditional probability `Pr[b_out = b | b_adv = 1]` on input `x` (`n = x.length`) and `ρ`. -/
noncomputable abbrev condOutProb (x : List Bool) (b : Bool)
    (ρ : Matrix (Fin (Y.adviceLength x.length) → Bool)
      (Fin (Y.adviceLength x.length) → Bool) ℂ) : ℝ :=
  Y.condOutProbAt x.length x b ρ

theorem advProbAt_pureState (n : ℕ) (x : List Bool) (ψ : Qubits (Y.adviceLength n)) :
    Y.advProbAt n x (pureState ψ) =
      measureProb
        (Circuit.eval (Circuit.ofCodes (Y.width n) (Y.stage1Gates n))
          (embedState (Y.adviceQubits n) (inputState (Y.width n) x) ψ))
        (univ.filter fun y ↦ y ⟨Y.advWire n, Y.advWire_lt n⟩ = true) := by
  rw [advProbAt, densityQuadForm_pureState]
  change ‖projOutcomes (fun y : Fin (Y.width n) → Bool ↦ y ⟨Y.advWire n, Y.advWire_lt n⟩ = true)
    (Circuit.eval (Circuit.ofCodes (Y.width n) (Y.stage1Gates n))
      (embedState (Y.adviceQubits n) (inputState (Y.width n) x) ψ))‖ ^ 2 = _
  rw [norm_projOutcomes_sq]

/-- Evaluation formula for `stage1AcceptMapAt`. -/
theorem stage1AcceptMapAt_apply (n : ℕ) (x : List Bool) (ψ : Qubits (Y.adviceLength n)) :
    Y.stage1AcceptMapAt n x ψ =
      projOutcomes (fun y : Fin (Y.width n) → Bool ↦ y ⟨Y.advWire n, Y.advWire_lt n⟩ = true)
        (Circuit.eval (Circuit.ofCodes (Y.width n) (Y.stage1Gates n))
          (embedState (Y.adviceQubits n) (inputState (Y.width n) x) ψ)) := by
  dsimp [stage1AcceptMapAt]

@[simp]
theorem projOutcomes_advWire_stage1AcceptMapAt (n : ℕ) (x : List Bool)
    (ψ : Qubits (Y.adviceLength n)) :
    projOutcomes (fun y : Fin (Y.width n) → Bool ↦ y ⟨Y.advWire n, Y.advWire_lt n⟩ = true)
        (Y.stage1AcceptMapAt n x ψ) =
      Y.stage1AcceptMapAt n x ψ := by
  dsimp [stage1AcceptMapAt]
  rw [projOutcomes_projOutcomes]
  simp

/-- Squared norm of `stage1AcceptMapAt` equals `advProbAt` on a pure state. -/
theorem advProbAt_eq_norm_stage1AcceptMapAt_sq (n : ℕ) (x : List Bool)
    (ψ : Qubits (Y.adviceLength n)) :
    Y.advProbAt n x (pureState ψ) = ‖Y.stage1AcceptMapAt n x ψ‖ ^ 2 :=
  densityQuadForm_pureState _ ψ

/-- Convex-sum linearity of `advProbAt`. -/
theorem advProbAt_sum_real {α : Type*} (n : ℕ) (x : List Bool) (s : Finset α)
    (w : α → ℝ)
    (σ : α → Matrix (Fin (Y.adviceLength n) → Bool) (Fin (Y.adviceLength n) → Bool) ℂ) :
    Y.advProbAt n x (∑ i ∈ s, (w i : ℂ) • σ i) =
      ∑ i ∈ s, w i * Y.advProbAt n x (σ i) :=
  densityQuadForm_sum_real _ s w σ

/-- Convex-sum linearity of `jointProbAt`. -/
theorem jointProbAt_sum_real {α : Type*} (n : ℕ) (x : List Bool) (b : Bool) (s : Finset α)
    (w : α → ℝ)
    (σ : α → Matrix (Fin (Y.adviceLength n) → Bool) (Fin (Y.adviceLength n) → Bool) ℂ) :
    Y.jointProbAt n x b (∑ i ∈ s, (w i : ℂ) • σ i) =
      ∑ i ∈ s, w i * Y.jointProbAt n x b (σ i) :=
  densityQuadForm_sum_real _ s w σ

/-- Threshold characterization of `condOutProbAt` when `0 < advProbAt`. -/
theorem le_condOutProbAt_iff {n : ℕ} {x : List Bool} {b : Bool}
    {ρ : Matrix (Fin (Y.adviceLength n) → Bool) (Fin (Y.adviceLength n) → Bool) ℂ} {c : ℝ}
    (hpos : 0 < Y.advProbAt n x ρ) :
    c ≤ Y.condOutProbAt n x b ρ ↔ c * Y.advProbAt n x ρ ≤ Y.jointProbAt n x b ρ :=
  le_div_iff₀ hpos

/-- Threshold characterization of `condOutProb` when `0 < advProb`. -/
theorem le_condOutProb_iff {x : List Bool} {b : Bool}
    {ρ : Matrix (Fin (Y.adviceLength x.length) → Bool)
      (Fin (Y.adviceLength x.length) → Bool) ℂ} {c : ℝ}
    (hpos : 0 < Y.advProb x ρ) :
    c ≤ Y.condOutProb x b ρ ↔ c * Y.advProb x ρ ≤ Y.jointProb x b ρ :=
  le_div_iff₀ hpos

/-- Mixed-to-pure completeness extraction for `advProbAt`. -/
theorem exists_unit_pure_of_advProbAt_ge {n : ℕ} {x : List Bool}
    {ρ : Matrix (Fin (Y.adviceLength n) → Bool) (Fin (Y.adviceLength n) → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) {c : ℝ} (hc : c ≤ Y.advProbAt n x ρ) :
    ∃ ψ : Qubits (Y.adviceLength n), ‖ψ‖ = 1 ∧ c ≤ Y.advProbAt n x (pureState ψ) := by
  obtain ⟨ψ, hψ, hge⟩ :=
    (exists_densityMatrix_ge_iff_exists_unit_pure (Y.stage1AcceptMapAt n x) c).mp ⟨ρ, hρ, hc⟩
  exact ⟨ψ, hψ, by rwa [advProbAt, densityQuadForm_pureState]⟩

theorem jointProbAt_pureState (n : ℕ) (x : List Bool) (b : Bool)
    (ψ : Qubits (Y.adviceLength n)) :
    Y.jointProbAt n x b (pureState ψ) =
      measureProb
        (Circuit.eval (Circuit.ofCodes (Y.width n) (Y.stage2Gates n))
          (Y.stage1AcceptMapAt n x ψ))
        (univ.filter fun y ↦ y ⟨Y.outWire n, Y.outWire_lt n⟩ = b) := by
  rw [jointProbAt, densityQuadForm_pureState]
  change ‖projOutcomes (fun y : Fin (Y.width n) → Bool ↦ y ⟨Y.outWire n, Y.outWire_lt n⟩ = b)
    (Circuit.eval (Circuit.ofCodes (Y.width n) (Y.stage2Gates n))
      (Y.stage1AcceptMapAt n x ψ))‖ ^ 2 = _
  rw [norm_projOutcomes_sq]

theorem jointProbAt_true_add_false (n : ℕ) (x : List Bool)
    {ρ : Matrix (Fin (Y.adviceLength n) → Bool) (Fin (Y.adviceLength n) → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) :
    Y.jointProbAt n x true ρ + Y.jointProbAt n x false ρ = Y.advProbAt n x ρ := by
  have hpure (ψ : Qubits (Y.adviceLength n)) :
      ‖Y.jointAcceptMapAt n x true ψ‖ ^ 2 + ‖Y.jointAcceptMapAt n x false ψ‖ ^ 2 =
        ‖Y.stage1AcceptMapAt n x ψ‖ ^ 2 := by
    set φ := Circuit.eval (Circuit.ofCodes (Y.width n) (Y.stage2Gates n))
      (Y.stage1AcceptMapAt n x ψ)
    have h1 : ‖Y.jointAcceptMapAt n x true ψ‖ ^ 2 =
        measureProb φ (univ.filter fun y ↦ y ⟨Y.outWire n, Y.outWire_lt n⟩ = true) :=
      (densityQuadForm_pureState _ ψ).symm.trans (Y.jointProbAt_pureState n x true ψ)
    have h2 : ‖Y.jointAcceptMapAt n x false ψ‖ ^ 2 =
        measureProb φ (univ.filter fun y ↦ y ⟨Y.outWire n, Y.outWire_lt n⟩ = false) :=
      (densityQuadForm_pureState _ ψ).symm.trans (Y.jointProbAt_pureState n x false ψ)
    rw [h1, h2]
    have hcompl : (univ.filter fun y : Fin (Y.width n) → Bool ↦
        y ⟨Y.outWire n, Y.outWire_lt n⟩ = false) =
        (univ.filter fun y : Fin (Y.width n) → Bool ↦
          y ⟨Y.outWire n, Y.outWire_lt n⟩ = true)ᶜ := by
      ext y; simp
    rw [hcompl, measureProb_compl]
    have hnorm : ‖φ‖ = ‖Y.stage1AcceptMapAt n x ψ‖ := LinearIsometryEquiv.norm_map _ _
    rw [hnorm]; ring
  obtain ⟨w, b, -, -, rfl⟩ := exists_convex_pureState_of_isDensityMatrix hρ
  rw [jointProbAt, jointProbAt, advProbAt, densityQuadForm_sum_real, densityQuadForm_sum_real,
    densityQuadForm_sum_real, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [densityQuadForm_pureState, densityQuadForm_pureState, densityQuadForm_pureState, ← mul_add,
    hpure]

theorem advProbAt_nonneg (n : ℕ) (x : List Bool)
    {ρ : Matrix (Fin (Y.adviceLength n) → Bool) (Fin (Y.adviceLength n) → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) : 0 ≤ Y.advProbAt n x ρ :=
  densityQuadForm_nonneg_of_isDensityMatrix _ hρ

theorem advProbAt_le_one (n : ℕ) (x : List Bool)
    {ρ : Matrix (Fin (Y.adviceLength n) → Bool) (Fin (Y.adviceLength n) → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) : Y.advProbAt n x ρ ≤ 1 := by
  refine densityQuadForm_le_const_of_isDensityMatrix _ (fun ψ hψ ↦ ?_) hρ
  rw [← Y.advProbAt_eq_norm_stage1AcceptMapAt_sq n x ψ, advProbAt_pureState]
  refine (measureProb_le_measureProb_univ _ _).trans_eq ?_
  rw [measureProb_univ, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map, hψ, one_pow]

theorem jointProbAt_nonneg (n : ℕ) (x : List Bool) (b : Bool)
    {ρ : Matrix (Fin (Y.adviceLength n) → Bool) (Fin (Y.adviceLength n) → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) : 0 ≤ Y.jointProbAt n x b ρ :=
  densityQuadForm_nonneg_of_isDensityMatrix _ hρ

theorem jointProbAt_le_advProbAt (n : ℕ) (x : List Bool) (b : Bool)
    {ρ : Matrix (Fin (Y.adviceLength n) → Bool) (Fin (Y.adviceLength n) → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) : Y.jointProbAt n x b ρ ≤ Y.advProbAt n x ρ := by
  have hsum := Y.jointProbAt_true_add_false n x hρ
  cases b
  · have := Y.jointProbAt_nonneg n x true hρ; linarith
  · have := Y.jointProbAt_nonneg n x false hρ; linarith

/-- **Input-oblivious Stage 1**: neither `advWire n` nor any gate of `stage1Gates n` touches the
first `n` input qubits `0, …, n - 1`. -/
@[expose]
def IsInputObliviousStage1 : Prop :=
  (∀ n, n ≤ Y.advWire n) ∧
  (∀ n, ∀ g ∈ Y.stage1Gates n, ∀ w ∈ g.2.1 :: g.2.2, n ≤ w)

/-- Unshifted Stage-1 gate codes on the `(width n - n)`-qubit advice+ancilla subregister. -/
def localStage1Gates (n : ℕ) : List GateCode :=
  (Y.stage1Gates n).map fun g ↦ (g.1, g.2.1 - n, g.2.2.map (· - n))

/-- `localStage1Gates` is computable in polynomial time from unary `n`. -/
@[fun_prop]
theorem computableInPolyTime_localStage1Gates :
    ComputableInPolyTime Y.localStage1Gates encUnary (encList encGateCode) := by
  unfold localStage1Gates
  have hg1 := Y.computableInPolyTime_stage1Gates
  have hfn : ComputableInPolyTime
      (fun p : ℕ × GateCode ↦ (p.2.1, p.2.2.1 - p.1, p.2.2.2.map (· - p.1)))
      (encPair encUnary encGateCode) encGateCode := by fun_prop
  exact ComputableInPolyTime.mapWithInput hg1 hfn

theorem map_shift_localStage1Gates (hY : Y.IsInputObliviousStage1) (n : ℕ) :
    (Y.localStage1Gates n).map (GateCode.shift n) = Y.stage1Gates n := by
  rw [localStage1Gates, List.map_map]
  suffices ∀ g ∈ Y.stage1Gates n,
      GateCode.shift n (g.1, g.2.1 - n, g.2.2.map (· - n)) = g by
    revert this
    generalize Y.stage1Gates n = l
    intro this
    induction l with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, Function.comp_apply]
      rw [this g (List.mem_cons_self ..),
        ih fun g' hg' ↦ this g' (List.mem_cons_of_mem _ hg')]
  intro ⟨b, t, cs⟩ hg
  have hall := hY.2 n (b, t, cs) hg
  have ht : n ≤ t := hall t (List.mem_cons_self ..)
  simp only [GateCode.shift, Nat.sub_add_cancel ht, List.map_map]
  congr 2
  have hcs : ∀ c ∈ cs, c - n + n = c := fun c hc ↦
    Nat.sub_add_cancel (hall c (List.mem_cons_of_mem _ hc))
  clear ht hall hg hY
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, Function.comp_apply, hcs c (List.mem_cons_self ..)]
    rw [ih fun c' hc' ↦ hcs c' (List.mem_cons_of_mem _ hc')]

theorem wellFormed_localStage1Gates (hY : Y.IsInputObliviousStage1) (n : ℕ) :
    ∀ g ∈ Y.localStage1Gates n, WellFormed (Y.width n - n) g := by
  intro g₀ hg₀
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg₀
  have hwf := Y.wellFormed_stage1 n g hg
  have hall := hY.2 n g hg
  obtain ⟨_ | _, t, cs⟩ := g
  · obtain ⟨hlen, hnd, hlt⟩ := hwf
    refine ⟨by simpa using hlen, ?_, ?_⟩
    · have hinj_on : ∀ a ∈ t :: cs, ∀ b ∈ t :: cs, a - n = b - n → a = b := by
        intro a ha b hb heq
        have := hall a ha; have := hall b hb; omega
      -- Deduce `(t - n :: cs.map (· - n)).Nodup` from `hnd` and `hinj_on`:
      change ((t :: cs).map (· - n)).Nodup
      exact List.Nodup.map_on hinj_on hnd
    · simp only [List.mem_cons, List.mem_map]
      rintro i (rfl | ⟨c, hc, rfl⟩)
      · have := hlt t (List.mem_cons_self ..); have := hall t (List.mem_cons_self ..); omega
      · have := hlt c (List.mem_cons_of_mem _ hc); have := hall c (List.mem_cons_of_mem _ hc); omega
  · obtain ⟨ht, rfl⟩ := hwf
    have htn := hall t (List.mem_cons_self ..)
    dsimp only at htn ⊢
    exact ⟨by omega, rfl⟩

/-- **Input independence of `b_adv` under `IsInputObliviousStage1`**: for any `x₁, x₂` of length at
most `n` and any `ρ`, `Y.advProbAt n x₁ ρ = Y.advProbAt n x₂ ρ`. -/
theorem advProbAt_eq_of_isInputObliviousStage1 (hY : Y.IsInputObliviousStage1) {n : ℕ}
    {x₁ x₂ : List Bool} (hx₁ : x₁.length ≤ n) (hx₂ : x₂.length ≤ n)
    (ρ : Matrix (Fin (Y.adviceLength n) → Bool) (Fin (Y.adviceLength n) → Bool) ℂ) :
    Y.advProbAt n x₁ ρ = Y.advProbAt n x₂ ρ := by
  -- Suffices to check equality on pure states `pureState ψ` when `IsDensityMatrix ρ`? Even better:
  -- check directly that `⟪stage1AcceptMapAt n x₁ u, stage1AcceptMapAt n x₁ v⟫` is independent of
  -- `x`!
  let subW := Y.width n - n
  have hsub : n + subW ≤ Y.width n := by have := Y.le_width n; dsimp [subW]; omega
  let eSub : Fin subW ↪ Fin (Y.width n) := blockEmb n hsub
  let eAdvLocal : Fin (Y.adviceLength n) ↪ Fin subW :=
    blockEmb 0 (by dsimp [subW]; have := Y.add_adviceLength_le n; omega)
  let zeroSub : Fin subW → Bool := fun _ ↦ false
  let advLoc : Fin subW := ⟨Y.advWire n - n, by
    dsimp [subW]; have := hY.1 n; have := Y.advWire_lt n; omega⟩
  have hfactor (x : List Bool) (hx : x.length ≤ n) (ψ : Qubits (Y.adviceLength n)) :
      Y.stage1AcceptMapAt n x ψ =
        embedState eSub (inputState (Y.width n) x)
          (projOutcomes (fun y : Fin subW → Bool ↦ y advLoc = true)
            (Circuit.eval (Circuit.ofCodes subW (Y.localStage1Gates n))
              (embedState eAdvLocal zeroSub ψ))) := by
    have hemb_eq :
        embedState (Y.adviceQubits n) (inputState (Y.width n) x) ψ =
          embedState eSub (inputState (Y.width n) x) (embedState eAdvLocal zeroSub ψ) := by
      rw [← sum_smul_ket ψ]
      simp only [map_sum, map_smul, embedState_ket]
      refine sum_congr rfl fun z _ ↦ congrArg (ψ.ofLp z • ket ·) (funext fun q ↦ ?_)
      by_cases hq1 : q.val < n
      · rw [glue_of_not _ _ _ (fun j hj ↦ by
            have := congrArg Fin.val hj; simp [adviceQubits] at this; omega),
          glue_of_not eSub _ _ (fun j hj ↦ by
            have := congrArg Fin.val hj; simp [eSub] at this; omega)]
      · have hq_sub : q = eSub ⟨q.val - n, by dsimp [subW]; omega⟩ :=
          Fin.ext (by simp [eSub]; omega)
        conv_rhs => rw [hq_sub, glue_apply_emb]
        by_cases hq2 : q.val < n + Y.adviceLength n
        · have hq_adv : q = Y.adviceQubits n ⟨q.val - n, by omega⟩ :=
            Fin.ext (by simp [adviceQubits]; omega)
          have hloc : (⟨q.val - n, by dsimp [subW]; omega⟩ : Fin subW) =
              eAdvLocal ⟨q.val - n, by omega⟩ := Fin.ext (by simp [eAdvLocal])
          conv_lhs => rw [hq_adv, glue_apply_emb]
          rw [hloc, glue_apply_emb]
        · rw [glue_of_not _ _ _ (fun j hj ↦ by
              have := congrArg Fin.val hj; simp [adviceQubits] at this; have := j.2; omega),
            glue_of_not eAdvLocal _ _ (fun j hj ↦ by
              have := congrArg Fin.val hj; simp [eAdvLocal] at this; have := j.2; omega)]
          simp [zeroSub, inputState, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (show x.length ≤ q.val by omega)]
    have hcodes_eq :
        Circuit.ofCodes (Y.width n) (Y.stage1Gates n) =
          (Circuit.ofCodes subW (Y.localStage1Gates n)).mapWires eSub := by
      conv_lhs => rw [← Y.map_shift_localStage1Gates hY n]
      exact Circuit.ofCodes_map_shift hsub (Y.wellFormed_localStage1Gates hY n)
    dsimp [stage1AcceptMapAt]
    rw [hemb_eq, hcodes_eq, Circuit.eval_mapWires_embedState]
    ext Ys
    simp only [projOutcomes_apply, embedState_apply]
    by_cases ha : AgreeOff eSub Ys (inputState (Y.width n) x)
    · have hadv_eq : Ys ⟨Y.advWire n, Y.advWire_lt n⟩ = (Ys ∘ eSub) advLoc := by
        have : (⟨Y.advWire n, Y.advWire_lt n⟩ : Fin (Y.width n)) = eSub advLoc :=
          Fin.ext (by simp [eSub, advLoc]; have := hY.1 n; omega)
        rw [this]; rfl
      simp [ha, hadv_eq]
    · simp [ha]
  let L_loc : Qubits (Y.adviceLength n) →ₗ[ℂ] Qubits subW :=
    projOutcomes (fun y : Fin subW → Bool ↦ y advLoc = true) ∘ₗ
      (Circuit.eval (Circuit.ofCodes subW (Y.localStage1Gates n))).toLinearMap ∘ₗ
      (embedState eAdvLocal zeroSub).toLinearMap
  have hcomp_eq (x : List Bool) (hx : x.length ≤ n) :
      Y.stage1AcceptMapAt n x =
        (embedState eSub (inputState (Y.width n) x)).toLinearMap ∘ₗ L_loc :=
    LinearMap.ext (hfactor x hx)
  rw [advProbAt, advProbAt, hcomp_eq x₁ hx₁, hcomp_eq x₂ hx₂,
    densityQuadForm_comp_linearIsometry, densityQuadForm_comp_linearIsometry]

/-- **`YQP` verifier condition**: length-uniform completeness `≥ 9/10` for some density matrix `ρ_n`
and universal mixed-state soundness `advProb ≥ 1/10 → condOutProb (decide (x ∈ L)) ≥ 9/10`. -/
@[expose]
def IsYQPVerifier (L : Set (List Bool)) : Prop :=
  (∀ n : ℕ,
    ∃ ρ : Matrix (Fin (Y.adviceLength n) → Bool) (Fin (Y.adviceLength n) → Bool) ℂ,
      IsDensityMatrix ρ ∧
      ∀ x : List Bool, x.length = n → 9 / 10 ≤ Y.advProbAt n x ρ) ∧
  (∀ (x : List Bool)
      (ρ : Matrix (Fin (Y.adviceLength x.length) → Bool)
        (Fin (Y.adviceLength x.length) → Bool) ℂ),
    IsDensityMatrix ρ →
    1 / 10 ≤ Y.advProb x ρ →
    9 / 10 ≤ Y.condOutProb x (@decide (x ∈ L) (Classical.propDecidable _)) ρ)

end TwoStageQuantumFamily

/-- **`YQP`**: languages decided by a polynomial-time uniform two-stage quantum family with
untrusted length-dependent quantum advice. -/
@[expose]
def YQP : Set (Set (List Bool)) :=
  {L | ∃ Y : TwoStageQuantumFamily, Y.IsYQPVerifier L}

/-- **`YQP*` (`YQPStar`)**: languages in `YQP` whose Stage-1 advice-testing circuit is independent
of the input `x`. -/
@[expose]
def YQPStar : Set (Set (List Bool)) :=
  {L | ∃ Y : TwoStageQuantumFamily, Y.IsInputObliviousStage1 ∧ Y.IsYQPVerifier L}

/-- **`YQP* ⊆ YQP`**. -/
theorem YQPStar_subset_YQP : YQPStar ⊆ YQP := by
  rintro L ⟨Y, -, hY⟩
  exact ⟨Y, hY⟩

/-! ### 2. `BQP ⊆ YQP*`, deferred measurement, `YQP ⊆ QMA`, and `YQP ⊆ BQP/qpoly` -/

/-- **`BQP ⊆ YQP*`**: amplify `BQP` error below `1 / 16 ≤ 1 / 10`, take `adviceLength = 0`, set
`advWire n = F.width n ≥ n` to `true` in Stage 1, and run the amplified `BQP` circuit in Stage 2. -/
theorem BQP_subset_YQPStar : BQP encBits ⊆ YQPStar := by
  classical
  intro L hL
  obtain ⟨F, hF⟩ := (mem_BQP_iff_forall_errorExponent (enc := encBits)).mp hL (Polynomial.C 4)
  let Y : TwoStageQuantumFamily :=
    { width := fun n ↦ F.width n + 1
      adviceLength := fun _ ↦ 0
      advWire := fun n ↦ F.width n
      outWire := fun _ ↦ 0
      stage1Gates := fun n ↦ [(false, F.width n, [])]
      stage2Gates := fun n ↦ F.gates n
      computableInPolyTime_width := by have := F.computableInPolyTime_width; fun_prop
      computableInPolyTime_adviceLength := ComputableInPolyTime.const 0
      computableInPolyTime_advWire := F.computableInPolyTime_width
      computableInPolyTime_outWire := ComputableInPolyTime.const 0
      computableInPolyTime_stage1Gates := by have := F.computableInPolyTime_width; fun_prop
      computableInPolyTime_stage2Gates := F.computableInPolyTime_gates
      add_adviceLength_le := fun n ↦ by have := F.le_width n; omega
      advWire_lt := fun n ↦ Nat.lt_succ_self _
      outWire_lt := fun n ↦ Nat.succ_pos _
      wellFormed_stage1 := fun n g hg ↦ by
        rw [List.mem_singleton] at hg; subst hg
        exact ⟨by simp, by simp, by simp⟩
      wellFormed_stage2 := fun n g hg ↦ by
        have h := F.wellFormed n g hg
        obtain ⟨_ | _, t, cs⟩ := g
        · exact ⟨h.1, h.2.1, fun i hi ↦ (h.2.2 i hi).trans_le (Nat.le_succ _)⟩
        · exact ⟨h.1.trans_le (Nat.le_succ _), h.2⟩ }
  have hob : Y.IsInputObliviousStage1 := by
    refine ⟨fun n ↦ F.le_width n, fun n g hg w hw ↦ ?_⟩
    dsimp [Y] at hg
    rw [List.mem_singleton] at hg; subst hg
    rw [List.mem_singleton] at hw; subst hw; exact F.le_width n
  -- Compute `Y.advProbAt n x (pureState ψ) = ‖ψ‖^2` and `Y.jointProbAt n x true (pureState ψ) =
  -- ‖ψ‖^2 * F.acceptProb x` (`x.length = n`).
  have hcalc (x : List Bool) (ψ : Qubits (Y.adviceLength x.length)) :
      Y.advProb x (pureState ψ) = ‖ψ‖ ^ 2 ∧
      Y.jointProb x true (pureState ψ) = ‖ψ‖ ^ 2 * F.acceptProb x := by
    let n := x.length
    have hψ_eq : ψ = ψ.ofLp default • ket default := by
      ext z; rw [Subsingleton.elim z default]; simp
    have hcl1 : IsClassical (F.width n + 1) [(false, F.width n, [])] := by
      simp [IsClassical, WellFormed]
    have hemb_ket :
        embedState (Y.adviceQubits n) (inputState (F.width n + 1) x) (ket default) =
          ket (inputState (F.width n + 1) x) := by
      rw [embedState_ket]
      exact congrArg ket (funext fun q ↦ glue_of_not _ _ _ fun i _ ↦ Fin.elim0 i)
    let eF : Fin (F.width n) ↪ Fin (F.width n + 1) := blockEmb 0 (by omega)
    let topTrue : Fin (F.width n + 1) → Bool :=
      Function.update (inputState (F.width n + 1) x) ⟨F.width n, Nat.lt_succ_self _⟩ true
    have hst1_ket :
        Y.stage1AcceptMapAt n x (ket default) =
          embedState eF topTrue (ket (inputState (F.width n) x)) := by
      rw [Y.stage1AcceptMapAt_apply, hemb_ket]
      change projOutcomes
          (fun y : Fin (F.width n + 1) → Bool ↦ y ⟨F.width n, Nat.lt_succ_self _⟩ = true)
          (Circuit.eval (Circuit.ofCodes (F.width n + 1) [(false, F.width n, [])])
            (ket (inputState (F.width n + 1) x))) = _
      rw [Circuit.eval_ofCodes_ket hcl1, embedState_ket]
      have hrun1 : classicalRun [(false, F.width n, [])] (inputState (F.width n + 1) x) =
        topTrue := by
        refine funext_readBit fun c ↦ ?_
        rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
        by_cases hc : c = F.width n
        · subst hc
          have h0 : readBit (inputState (F.width n + 1) x) (F.width n) = false :=
            readBit_inputState_of_le (F.le_width n)
          simp only [target_mk, Nat.lt_succ_self (F.width n), and_self, decide_true,
            Bool.true_and, controls_mk, List.all_nil, h0, Bool.false_xor]
          rw [readBit_of_lt _ (Nat.lt_succ_self _)]
          simp [topTrue]
        · simp only [target_mk, hc, false_and, decide_false, Bool.false_and, Bool.xor_false]
          by_cases hcW : c < F.width n + 1
          · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW]
            dsimp only [topTrue]
            rw [Function.update_of_ne (Fin.ne_of_val_ne
              (show (⟨c, hcW⟩ : Fin (F.width n + 1)).val ≠ F.width n from hc))]
          · rw [readBit_of_le _ (not_lt.mp hcW), readBit_of_le _ (not_lt.mp hcW)]
      rw [hrun1]
      have hglue_top : glue eF (inputState (F.width n) x) topTrue = topTrue := by
        funext q
        by_cases hq : q.val < F.width n
        · have hsub : q = eF ⟨q.val, hq⟩ := Fin.ext (by simp [eF])
          rw [hsub, glue_apply_emb]
          dsimp only [topTrue]
          rw [Function.update_of_ne (Fin.ne_of_val_ne
            (show (eF ⟨q.val, hq⟩).val ≠ F.width n by simp [eF]; omega))]
          rfl
        · exact glue_of_not eF _ _ fun j hj ↦ by
            have := congrArg Fin.val hj; simp [eF] at this; omega
      rw [hglue_top]
      ext y
      simp only [projOutcomes_apply, ket_apply]
      by_cases hy : y = topTrue
      · subst hy; simp [topTrue]
      · simp [hy]
    have hcodes_F :
        Circuit.ofCodes (F.width n + 1) (F.gates n) =
          (Circuit.ofCodes (F.width n) (F.gates n)).mapWires eF := by
      conv_lhs => rw [← List.map_id'' GateCode.shift_zero (F.gates n)]
      exact Circuit.ofCodes_map_shift (by omega) (F.wellFormed n)
    have hnorm_ψ : ‖ψ.ofLp default‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_subsingleton _ default]
    refine ⟨?_, ?_⟩
    · conv_lhs =>
        rw [TwoStageQuantumFamily.advProb, TwoStageQuantumFamily.advProbAt,
          densityQuadForm_pureState, hψ_eq]
      rw [map_smul, hst1_ket, norm_smul, LinearIsometry.norm_map,
        norm_ket, mul_one, hnorm_ψ]
    · conv_lhs =>
        rw [TwoStageQuantumFamily.jointProb, TwoStageQuantumFamily.jointProbAt,
          densityQuadForm_pureState, hψ_eq]
      have hja : Y.jointAcceptMapAt n x true (ψ.ofLp default • ket default) =
          ψ.ofLp default •
            projOutcomes (fun y : Fin (F.width n + 1) → Bool ↦ y ⟨0, Nat.succ_pos _⟩ = true)
              (Circuit.eval (Circuit.ofCodes (F.width n + 1) (F.gates n))
                (embedState eF topTrue (ket (inputState (F.width n) x)))) := by
        rw [map_smul]
        congr 1
        dsimp only [TwoStageQuantumFamily.jointAcceptMapAt, LinearMap.comp_apply]
        rw [hst1_ket]
        rfl
      rw [hja, hcodes_F, Circuit.eval_mapWires_embedState, norm_smul, mul_pow, hnorm_ψ]
      congr 1
      rw [norm_projOutcomes_sq, measureProb, sum_filter]
      set Φ := Circuit.eval (Circuit.ofCodes (F.width n) (F.gates n))
        (ket (inputState (F.width n) x))
      have hterm (y : Fin (F.width n + 1) → Bool) :
          (if y ⟨0, Nat.succ_pos _⟩ = true then
            ‖(embedState eF topTrue Φ).ofLp y‖ ^ 2 else 0) =
          if AgreeOff eF y topTrue then
            (if (y ∘ eF) ∈ accepting (F.width n) then ‖Φ.ofLp (y ∘ eF)‖ ^ 2 else 0)
          else 0 := by
        rw [embedState_apply]
        by_cases ha : AgreeOff eF y topTrue
        · have hacc_iff : y 0 = true ↔ (y ∘ eF) ∈ accepting (F.width n) := by
            rw [mem_accepting (F.width_pos n)]; rfl
          simp [ha, hacc_iff]
        · simp [ha]
      simp_rw [hterm]
      rw [sum_agreeOff eF topTrue]
      dsimp only [Φ, n]
      simp [glue_comp, UniformCircuitFamily.acceptProb,
        Cslib.Quantum.acceptProb, Circuit.run, measureProb]
  refine ⟨Y, hob, ⟨fun n ↦ ⟨pureState (ket default), isDensityMatrix_pureState (norm_ket _),
      fun x hx ↦ ?_⟩, fun x ρ hρ hadv ↦ ?_⟩⟩
  · subst hx
    change 9 / 10 ≤ Y.advProb x (pureState (ket default))
    rw [(hcalc x (ket default)).1, norm_ket]; norm_num
  · obtain ⟨w, b, hw, hsum, rfl⟩ := exists_convex_pureState_of_isDensityMatrix hρ
    have hadv_one : Y.advProb x (∑ i, (w i : ℂ) • pureState (b i)) = 1 := by
      rw [TwoStageQuantumFamily.advProb, TwoStageQuantumFamily.advProbAt, densityQuadForm_sum_real]
      calc
        ∑ i, w i * densityQuadForm (Y.stage1AcceptMapAt x.length x) (pureState (b i))
          = ∑ i, w i * ‖b i‖ ^ 2 := sum_congr rfl fun i _ ↦ by
            rw [← TwoStageQuantumFamily.advProbAt, ← TwoStageQuantumFamily.advProb,
              (hcalc x (b i)).1]
        _ = ∑ i, w i := sum_congr rfl fun i _ ↦ by rw [b.orthonormal.1 i, one_pow, mul_one]
        _ = 1 := hsum
    have hjoint_true : Y.jointProb x true (∑ i, (w i : ℂ) • pureState (b i)) =
        F.acceptProb x := by
      rw [TwoStageQuantumFamily.jointProb, TwoStageQuantumFamily.jointProbAt,
        densityQuadForm_sum_real]
      calc
        ∑ i, w i * densityQuadForm (Y.jointAcceptMapAt x.length x true) (pureState (b i))
          = ∑ i, w i * (‖b i‖ ^ 2 * F.acceptProb x) := sum_congr rfl fun i _ ↦ by
            rw [← TwoStageQuantumFamily.jointProbAt, ← TwoStageQuantumFamily.jointProb,
              (hcalc x (b i)).2]
        _ = (∑ i, w i) * F.acceptProb x := by
            rw [sum_mul]; refine sum_congr rfl fun i _ ↦ by rw [b.orthonormal.1 i, one_pow, one_mul]
        _ = F.acceptProb x := by rw [hsum, one_mul]
    have hF_x := hF x
    simp only [encBits_apply, Polynomial.eval_C] at hF_x
    rw [TwoStageQuantumFamily.condOutProb, TwoStageQuantumFamily.condOutProbAt]
    change 9 / 10 ≤ Y.jointProb x (decide (x ∈ L)) _ / Y.advProb x _
    rw [hadv_one, div_one]
    by_cases hxL : x ∈ L
    · simp only [hxL, decide_true, hjoint_true]
      have hge := hF_x.1 hxL
      norm_num at hge ⊢; linarith
    · have hsum_tf := Y.jointProbAt_true_add_false x.length x hρ
      simp only [hxL, decide_false]
      have hle := hF_x.2 hxL
      norm_num at hle
      change 9 / 10 ≤ Y.jointProb x false _
      change Y.jointProb x true _ + Y.jointProb x false _ = Y.advProb x _ at hsum_tf
      rw [hadv_one, hjoint_true] at hsum_tf
      linarith

/-- Deferred-measurement single-stage circuit converting any `TwoStageQuantumFamily` into a
`UniformVerifierFamily` whose acceptance probability on `(x, ψ)` equals
`Y.jointProb x true (pureState ψ)`. -/
abbrev TwoStageQuantumFamily.toVerifierFamily (Y : TwoStageQuantumFamily) :
    UniformVerifierFamily :=
  let W₀ := Y.width
  { width := fun n ↦ W₀ n + 2
    gates := fun n ↦
      Y.stage1Gates n ++
        [(false, W₀ n, [Y.advWire n])] ++
        Y.stage2Gates n ++
        [(false, W₀ n + 1, [W₀ n, Y.outWire n]),
          (false, 0, [W₀ n + 1]),
          (false, W₀ n + 1, [0]),
          (false, 0, [W₀ n + 1])]
    computableInPolyTime_width := by
      dsimp [W₀]; have := Y.computableInPolyTime_width; fun_prop
    computableInPolyTime_gates := by
      dsimp [W₀]
      have := Y.computableInPolyTime_width
      have := Y.computableInPolyTime_advWire
      have := Y.computableInPolyTime_outWire
      have := Y.computableInPolyTime_stage1Gates
      have := Y.computableInPolyTime_stage2Gates
      fun_prop
    le_width := fun n ↦ (Y.le_width n).trans (by dsimp [W₀]; omega)
    width_pos := fun n ↦ by omega
    wellFormed := fun n g hg ↦ by
      have hw2 : W₀ n ≤ W₀ n + 2 := by omega
      have hadv := Y.advWire_lt n
      have hout := Y.outWire_lt n
      have mono {g' : GateCode} (h : WellFormed (W₀ n) g') : WellFormed (W₀ n + 2) g' := by
        obtain ⟨_ | _, t, cs⟩ := g'
        · exact ⟨h.1, h.2.1, fun i hi ↦ (h.2.2 i hi).trans_le hw2⟩
        · exact ⟨h.1.trans_le hw2, h.2⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with ((hg | rfl) | hg) | (rfl | rfl | rfl | rfl)
      · exact mono (Y.wellFormed_stage1 n g hg)
      · exact ⟨by simp, by simp; dsimp [W₀]; omega, by simp; dsimp [W₀]; omega⟩
      · exact mono (Y.wellFormed_stage2 n g hg)
      · exact ⟨by simp, by simp; dsimp [W₀]; omega, by simp; dsimp [W₀]; omega⟩
      · exact ⟨by simp, by simp, by simp⟩
      · exact ⟨by simp, by simp, by simp⟩
      · exact ⟨by simp, by simp, by simp⟩
    witnessLength := Y.adviceLength
    computableInPolyTime_witnessLength := Y.computableInPolyTime_adviceLength
    add_witnessLength_le := fun n ↦ (Y.add_adviceLength_le n).trans (by dsimp [W₀]; omega) }

/-- **Exact deferred-measurement semantics**: `Y.toVerifierFamily.acceptProb x ψ` equals
`Y.jointProb x true (pureState ψ)`. -/
theorem TwoStageQuantumFamily.acceptProb_toVerifierFamily (Y : TwoStageQuantumFamily)
    (x : List Bool) (ψ : Qubits (Y.adviceLength x.length)) :
    Y.toVerifierFamily.acceptProb x ψ = Y.jointProb x true (pureState ψ) := by
  let n := x.length
  let W₀ := Y.width n
  let e₀ : Fin W₀ ↪ Fin (W₀ + 2) := blockEmb 0 (by omega)
  let zeroAux : Fin (W₀ + 2) → Bool := fun _ ↦ false
  let trueAux : Fin (W₀ + 2) → Bool := Function.update zeroAux ⟨W₀, by omega⟩ true
  have hinit :
      embedState (Y.toVerifierFamily.witnessQubits n) (inputState (W₀ + 2) x) ψ =
        embedState e₀ zeroAux (embedState (Y.adviceQubits n) (inputState W₀ x) ψ) := by
    rw [← sum_smul_ket ψ]
    simp only [map_sum, map_smul, embedState_ket]
    refine sum_congr rfl fun z _ ↦
      congrArg (fun s : Fin (W₀ + 2) → Bool ↦ ψ.ofLp z • ket s) (funext fun q ↦ ?_)
    by_cases hqW : q.val < W₀
    · have hsub : q = e₀ ⟨q.val, hqW⟩ := Fin.ext (by simp [e₀])
      conv_rhs => rw [hsub, glue_apply_emb]
      by_cases hq_adv : n ≤ q.val ∧ q.val < n + Y.adviceLength n
      · have h1 : q = Y.toVerifierFamily.witnessQubits n
            ⟨q.val - n, show q.val - n < Y.adviceLength n by omega⟩ :=
          Fin.ext (by simp [TwoStageQuantumFamily.toVerifierFamily,
            UniformVerifierFamily.witnessQubits]; omega)
        have h2 : (⟨q.val, hqW⟩ : Fin W₀) = Y.adviceQubits n ⟨q.val - n, by omega⟩ :=
          Fin.ext (by simp [TwoStageQuantumFamily.adviceQubits]; omega)
        conv_lhs => rw [h1, glue_apply_emb]
        rw [h2, glue_apply_emb]
      · rw [glue_of_not _ _ _ (fun j hj ↦ by
            have hj_lt : j.val < Y.adviceLength n := j.2
            have hj_val := congrArg Fin.val hj
            simp [TwoStageQuantumFamily.toVerifierFamily,
              UniformVerifierFamily.witnessQubits] at hj_val
            omega),
          glue_of_not _ _ _ (fun j hj ↦ by
            have hj_lt : j.val < Y.adviceLength n := j.2
            have hj_val := congrArg Fin.val hj
            simp [TwoStageQuantumFamily.adviceQubits] at hj_val
            omega)]
        rfl
    · rw [glue_of_not _ _ _ (fun j hj ↦ by
          have hj_lt : j.val < Y.adviceLength n := j.2
          have hadv_le := Y.add_adviceLength_le n
          have hj_val := congrArg Fin.val hj
          simp [TwoStageQuantumFamily.toVerifierFamily,
            UniformVerifierFamily.witnessQubits] at hj_val
          dsimp [W₀] at hqW
          omega),
        glue_of_not e₀ _ _ (fun j hj ↦ by
          have hj_lt := j.2
          have hj_val := congrArg Fin.val hj
          simp [e₀] at hj_val; omega)]
      simp [zeroAux, inputState, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (show x.length ≤ q.val by
          have := Y.le_width n; dsimp [W₀] at hqW; omega)]
  have heval_sub (gs : List GateCode) (hgs : ∀ g ∈ gs, WellFormed W₀ g)
      (aux : Fin (W₀ + 2) → Bool) (φ : Qubits W₀) :
      Circuit.eval (Circuit.ofCodes (W₀ + 2) gs) (embedState e₀ aux φ) =
        embedState e₀ aux (Circuit.eval (Circuit.ofCodes W₀ gs) φ) := by
    conv_lhs => rw [← List.map_id'' GateCode.shift_zero gs,
      Circuit.ofCodes_map_shift (by omega) hgs]
    exact Circuit.eval_mapWires_embedState _ _ _ _
  -- Step 1: CNOT `(false, W₀, [Y.advWire n])` splits into `trueAux` (`Π_adv`) and `zeroAux`
  -- (`Π_¬adv`).
  let U₁ := Circuit.eval (Circuit.ofCodes W₀ (Y.stage1Gates n))
    (embedState (Y.adviceQubits n) (inputState W₀ x) ψ)
  have hcnot_mid :
      Circuit.eval (Circuit.ofCodes (W₀ + 2) [(false, W₀, [Y.advWire n])])
          (embedState e₀ zeroAux U₁) =
        embedState e₀ trueAux (Y.stage1AcceptMapAt n x ψ) +
          embedState e₀ zeroAux
            (projOutcomes (fun y : Fin W₀ →
              Bool ↦ ¬ (y ⟨Y.advWire n, Y.advWire_lt n⟩ = true)) U₁) := by
    have hcl : IsClassical (W₀ + 2) [(false, W₀, [Y.advWire n])] := by
      simp only [IsClassical, List.mem_singleton, forall_eq, WellFormed, true_and]
      have := Y.advWire_lt n
      exact ⟨by simp, by simp; dsimp [W₀]; omega, by simp; dsimp [W₀]; omega⟩
    conv_lhs =>
      rw [← projOutcomes_add_projOutcomes_not
        (fun y : Fin W₀ → Bool ↦ y ⟨Y.advWire n, Y.advWire_lt n⟩ = true) U₁]
    rw [map_add, map_add]
    congr 1
    · change Circuit.eval _ (embedState e₀ zeroAux (Y.stage1AcceptMapAt n x ψ)) = _
      rw [embedState_eq_sum, embedState_eq_sum, map_sum]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [map_smul, Circuit.eval_ofCodes_ket hcl]
      by_cases hz : z ⟨Y.advWire n, Y.advWire_lt n⟩ = true
      · congr 2
        refine funext_readBit fun c ↦ ?_
        rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
        have hadv_val : readBit (glue e₀ z zeroAux) (Y.advWire n) = true := by
          have hadv := Y.advWire_lt n
          rw [readBit_of_lt _ (by dsimp [W₀]; omega)]
          have : (⟨Y.advWire n, by dsimp [W₀]; omega⟩ : Fin (W₀ + 2)) =
              e₀ ⟨Y.advWire n, hadv⟩ := Fin.ext (by simp [e₀])
          rw [this, glue_apply_emb, hz]
        simp only [target_mk, show W₀ < W₀ + 2 by omega, and_true, controls_mk, List.all_cons,
          List.all_nil, Bool.and_true, hadv_val]
        by_cases hcW : c = W₀
        · subst hcW
          rw [readBit_glue_of_forall_ne e₀ _ _ (fun j hj ↦ by simp [e₀] at hj; omega),
            readBit_glue_of_forall_ne e₀ _ _ (fun j hj ↦ by simp [e₀] at hj; omega),
            readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
          simp [zeroAux, trueAux]
        · simp only [hcW, decide_false, Bool.xor_false]
          by_cases hclt : c < W₀
          · have : (⟨c, by omega⟩ : Fin (W₀ + 2)) = e₀ ⟨c, hclt⟩ := Fin.ext (by simp [e₀])
            rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega), this, glue_apply_emb,
              glue_apply_emb]
          · rw [readBit_glue_of_forall_ne e₀ _ _ (fun j hj ↦ by simp [e₀] at hj; omega),
              readBit_glue_of_forall_ne e₀ _ _ (fun j hj ↦ by simp [e₀] at hj; omega)]
            by_cases hc2 : c < W₀ + 2
            · rw [readBit_of_lt _ hc2, readBit_of_lt _ hc2]
              dsimp only [trueAux]
              rw [Function.update_of_ne
                (Fin.ne_of_val_ne (show (⟨c, hc2⟩ : Fin (W₀ + 2)).val ≠ W₀ from hcW))]
            · rw [readBit_of_le _ (not_lt.mp hc2), readBit_of_le _ (not_lt.mp hc2)]
      · simp [TwoStageQuantumFamily.stage1AcceptMapAt, projOutcomes_apply, hz]
    · rw [embedState_eq_sum, map_sum]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [map_smul, Circuit.eval_ofCodes_ket hcl]
      by_cases hz : z ⟨Y.advWire n, Y.advWire_lt n⟩ = true
      · simp [projOutcomes_apply, hz]
      · congr 2
        refine funext_readBit fun c ↦ ?_
        rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
        have hadv_val : readBit (glue e₀ z zeroAux) (Y.advWire n) = false := by
          have hadv := Y.advWire_lt n
          rw [readBit_of_lt _ (by dsimp [W₀]; omega)]
          have : (⟨Y.advWire n, by dsimp [W₀]; omega⟩ : Fin (W₀ + 2)) =
              e₀ ⟨Y.advWire n, hadv⟩ := Fin.ext (by simp [e₀])
          rw [this, glue_apply_emb]
          exact Bool.eq_false_iff.mpr hz
        simp [hadv_val]
  -- Step 2: Final classical postprocessing `postCl` preserves probabilities via
  -- `Circuit.measureProb_eval_ofCodes`, reading `Y W₀ && Y (outWire n)` into qubit `0`!
  let postCl : List GateCode :=
    [(false, W₀ + 1, [W₀, Y.outWire n]),
      (false, 0, [W₀ + 1]),
      (false, W₀ + 1, [0]),
      (false, 0, [W₀ + 1])]
  have hpost_cl : IsClassical (W₀ + 2) postCl := by
    have hout := Y.outWire_lt n
    simp only [postCl, IsClassical, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, true_and]
    exact ⟨⟨by simp, by simp; dsimp [W₀]; omega, by simp; dsimp [W₀]; omega⟩,
      ⟨by simp, by simp, by simp⟩,
      ⟨by simp, by simp, by simp⟩,
      ⟨by simp, by simp, by simp⟩⟩
  have hpost_acc (Ys : Fin (W₀ + 2) → Bool) (hlast : Ys ⟨W₀ + 1, by omega⟩ = false) :
      classicalRun postCl Ys ∈ accepting (W₀ + 2) ↔
        Ys ⟨W₀, by omega⟩ = true ∧
          Ys ⟨Y.outWire n, by have := Y.outWire_lt n; dsimp [W₀]; omega⟩ = true := by
    rw [mem_accepting (by omega), ← readBit_fin (classicalRun postCl Ys) ⟨0, by omega⟩]
    change readBit (classicalRun postCl Ys) 0 = true ↔ _
    dsimp [postCl]
    set Y1 := classicalStep (false, W₀ + 1, [W₀, Y.outWire n]) Ys
    have hY1_last : readBit Y1 (W₀ + 1) =
        (Ys ⟨W₀, by omega⟩ &&
          Ys ⟨Y.outWire n, by have := Y.outWire_lt n; dsimp [W₀]; omega⟩) := by
      dsimp only [Y1]
      rw [readBit_classicalStep]
      have hout : Y.outWire n < W₀ + 2 := by have := Y.outWire_lt n; dsimp [W₀]; omega
      simp [show W₀ + 1 < W₀ + 2 by omega, readBit_of_lt _ (show W₀ + 1 < W₀ + 2 by omega),
        hlast, readBit_of_lt _ (show W₀ < W₀ + 2 by omega), readBit_of_lt _ hout]
    simp only [readBit_classicalStep, target_mk, show 0 < W₀ + 2 by omega,
      show W₀ + 1 < W₀ + 2 by omega, and_self, decide_true, show 0 ≠ W₀ + 1 by omega,
      show W₀ + 1 ≠ 0 by omega, Bool.true_and, controls_mk, List.all_cons, List.all_nil,
      Bool.and_true, hY1_last]
    cases readBit Y1 0 <;>
      cases Ys ⟨W₀, by omega⟩ <;>
      cases Ys ⟨Y.outWire n, by have := Y.outWire_lt n; dsimp [W₀]; omega⟩ <;> simp
  -- Combine Stage 1, CNOT, Stage 2, and `postCl`:
  dsimp only [UniformVerifierFamily.acceptProb]
  change measureProb
      (Circuit.eval
        (Circuit.ofCodes (W₀ + 2)
          (Y.stage1Gates n ++ [(false, W₀, [Y.advWire n])] ++ Y.stage2Gates n ++ postCl))
        (embedState (Y.toVerifierFamily.witnessQubits n) (inputState (W₀ + 2) x) ψ))
      (accepting (W₀ + 2)) = _
  rw [hinit, Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.ofCodes_append,
    Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    heval_sub _ (Y.wellFormed_stage1 n), hcnot_mid, map_add,
    heval_sub _ (Y.wellFormed_stage2 n), heval_sub _ (Y.wellFormed_stage2 n),
    Circuit.measureProb_eval_ofCodes hpost_cl]
  set Φ₁ := Circuit.eval (Circuit.ofCodes W₀ (Y.stage2Gates n)) (Y.stage1AcceptMapAt n x ψ)
  set Φ₀ := Circuit.eval (Circuit.ofCodes W₀ (Y.stage2Gates n))
    (projOutcomes (fun y : Fin W₀ → Bool ↦ ¬ (y ⟨Y.advWire n, Y.advWire_lt n⟩ = true)) U₁)
  -- On `embedState e₀ zeroAux Φ₀`, wire `W₀` is `false`, so `classicalRun postCl Ys ∉ accepting`:
  have hterm (Ys : Fin (W₀ + 2) → Bool) :
      (if classicalRun postCl Ys ∈ accepting (W₀ + 2) then
        ‖(embedState e₀ trueAux Φ₁ + embedState e₀ zeroAux Φ₀).ofLp Ys‖ ^ 2 else 0) =
      if AgreeOff e₀ Ys trueAux then
        (if (Ys ∘ e₀) ⟨Y.outWire n, Y.outWire_lt n⟩ = true then ‖Φ₁.ofLp (Ys ∘ e₀)‖ ^ 2 else 0)
      else 0 := by
    rw [WithLp.ofLp_add, Pi.add_apply, embedState_apply, embedState_apply]
    have hW₀_off : ∀ j : Fin W₀, e₀ j ≠ ⟨W₀, by omega⟩ := by
      intro j hj; have := congrArg Fin.val hj; simp [e₀] at this; omega
    have hlast_off : ∀ j : Fin W₀, e₀ j ≠ ⟨W₀ + 1, by omega⟩ := by
      intro j hj; have := congrArg Fin.val hj; simp [e₀] at this; omega
    by_cases ha1 : AgreeOff e₀ Ys trueAux
    · have hnot0 : ¬ AgreeOff e₀ Ys zeroAux := by
        intro ha0
        have := (ha1 ⟨W₀, by omega⟩ hW₀_off).symm.trans (ha0 ⟨W₀, by omega⟩ hW₀_off)
        simp [trueAux, zeroAux] at this
      have hlast : Ys ⟨W₀ + 1, by omega⟩ = false := by
        rw [ha1 ⟨W₀ + 1, by omega⟩ hlast_off]
        have hne : (⟨W₀ + 1, by omega⟩ : Fin (W₀ + 2)) ≠ ⟨W₀, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        exact Function.update_of_ne hne true zeroAux
      have hw0 : Ys ⟨W₀, by omega⟩ = true := by
        rw [ha1 ⟨W₀, by omega⟩ hW₀_off]; simp [trueAux]
      have hout_eq : Ys ⟨Y.outWire n, by have := Y.outWire_lt n; dsimp [W₀]; omega⟩ =
          (Ys ∘ e₀) ⟨Y.outWire n, Y.outWire_lt n⟩ := rfl
      simp [ha1, hnot0, hpost_acc Ys hlast, hw0, hout_eq]
    · simp only [ha1, ↓reduceIte, zero_add]
      by_cases ha0 : AgreeOff e₀ Ys zeroAux
      · have hlast : Ys ⟨W₀ + 1, by omega⟩ = false := ha0 ⟨W₀ + 1, by omega⟩ hlast_off
        have hw0 : Ys ⟨W₀, by omega⟩ = false := ha0 ⟨W₀, by omega⟩ hW₀_off
        simp [hpost_acc Ys hlast, hw0]
      · by_cases hc : classicalRun postCl Ys ∈ accepting (W₀ + 2) <;> simp [hc, ha0]
  simp_rw [hterm]
  rw [sum_agreeOff e₀ trueAux]
  dsimp only [Φ₁, W₀, n]
  simp [glue_comp, TwoStageQuantumFamily.jointProb, TwoStageQuantumFamily.jointProbAt_pureState,
    measureProb, sum_filter]

/-- **`YQP ⊆ QMA`**: using `Y.toVerifierFamily`, any `x ∈ L` admits a pure unit witness achieving
`advProb ≥ 9/10` and hence `acceptProb ≥ 81/100 ≥ 2/3`, while for `x ∉ L` every unit witness `ψ`
either has `advProb < 1/10 ≤ 1/3` or satisfies conditional soundness `jointProb true ≤ 1/10 ≤
  1/3`. -/
theorem YQP_subset_QMA : YQP ⊆ QMA encBits := by
  classical
  rintro L ⟨Y, hcomp, hsound⟩
  rw [mem_QMA]
  refine ⟨Y.toVerifierFamily, fun x ↦ ⟨fun hxL ↦ ?_, fun hxL ψ hψ ↦ ?_⟩⟩
  · simp only [encBits_apply]
    obtain ⟨ρ, hρ, hρ_adv⟩ := hcomp x.length
    have hadv_ge : 9 / 10 ≤ densityQuadForm (Y.stage1AcceptMapAt x.length x) ρ :=
      hρ_adv x rfl
    obtain ⟨ψ, hψ_norm, hψ_adv⟩ :=
      (exists_densityMatrix_ge_iff_exists_unit_pure (Y.stage1AcceptMapAt x.length x) (9 / 10)).mp
        ⟨ρ, hρ, hadv_ge⟩
    refine ⟨ψ, hψ_norm, ?_⟩
    rw [Y.acceptProb_toVerifierFamily x ψ]
    have hp_adv : 9 / 10 ≤ Y.advProb x (pureState ψ) := by
      rwa [TwoStageQuantumFamily.advProb, TwoStageQuantumFamily.advProbAt,
        densityQuadForm_pureState]
    have hcond := hsound x (pureState ψ) (isDensityMatrix_pureState hψ_norm) (by linarith)
    simp only [hxL, decide_true, TwoStageQuantumFamily.condOutProb,
      TwoStageQuantumFamily.condOutProbAt] at hcond
    have hpos : 0 < Y.advProb x (pureState ψ) := by linarith
    have hj_ge : (9 / 10) * Y.advProb x (pureState ψ) ≤ Y.jointProb x true (pureState ψ) :=
      (le_div_iff₀ hpos).mp hcond
    nlinarith
  · simp only [encBits_apply] at ψ hψ ⊢
    rw [Y.acceptProb_toVerifierFamily x ψ]
    have hdm := isDensityMatrix_pureState hψ
    by_cases hadv : 1 / 10 ≤ Y.advProb x (pureState ψ)
    · have hcond := hsound x (pureState ψ) hdm hadv
      simp only [hxL, decide_false, TwoStageQuantumFamily.condOutProb,
        TwoStageQuantumFamily.condOutProbAt] at hcond
      have hpos : 0 < Y.advProb x (pureState ψ) := by linarith
      have hj_false : (9 / 10) * Y.advProb x (pureState ψ) ≤ Y.jointProb x false (pureState ψ) :=
        (le_div_iff₀ hpos).mp hcond
      have hsum := Y.jointProbAt_true_add_false x.length x hdm
      have hle1 := Y.advProbAt_le_one x.length x hdm
      change Y.jointProb x true (pureState ψ) + Y.jointProb x false (pureState ψ) =
        Y.advProb x (pureState ψ) at hsum
      change Y.advProb x (pureState ψ) ≤ 1 at hle1
      nlinarith
    · have hle := Y.jointProbAt_le_advProbAt x.length x true hdm
      change Y.jointProb x true (pureState ψ) ≤ Y.advProb x (pureState ψ) at hle
      linarith

/-- **`YQP ⊆ BQP/qpoly`**: on the length-dependent mixed advice state `ρ_n` from `IsYQPVerifier`,
`Y.toVerifierFamily` accepts members with probability `≥ 81/100 ≥ 2/3` and non-members with
probability `≤ 1/10 ≤ 1/3`, which purifies into `BQPQPoly` via `mem_BQPQPoly_iff_densityMatrix`. -/
theorem YQP_subset_BQPQPoly : YQP ⊆ BQPQPoly := by
  classical
  rintro L ⟨Y, hcomp, hsound⟩
  rw [mem_BQPQPoly_iff_densityMatrix]
  choose ρ hρ hρ_adv using hcomp
  have hquad_eq (x : List Bool)
      (σ : Matrix (Fin (Y.adviceLength x.length) → Bool)
        (Fin (Y.adviceLength x.length) → Bool) ℂ) (hσ : IsDensityMatrix σ) :
      densityQuadForm (verifierAcceptLinearMap Y.toVerifierFamily x) σ =
        Y.jointProb x true σ := by
    obtain ⟨w, b, -, -, rfl⟩ := exists_convex_pureState_of_isDensityMatrix hσ
    rw [TwoStageQuantumFamily.jointProb, TwoStageQuantumFamily.jointProbAt,
      densityQuadForm_sum_real, densityQuadForm_sum_real]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [densityQuadForm_pureState, norm_verifierAcceptLinearMap_sq,
      Y.acceptProb_toVerifierFamily x (b i), TwoStageQuantumFamily.jointProb,
      TwoStageQuantumFamily.jointProbAt]
  refine ⟨Y.toVerifierFamily, ρ, hρ, fun x ↦ ?_⟩
  have hdm := hρ x.length
  rw [hquad_eq x (ρ x.length) hdm]
  have hadv_ge : 9 / 10 ≤ Y.advProb x (ρ x.length) := hρ_adv x.length x rfl
  have hpos : 0 < Y.advProb x (ρ x.length) := by linarith
  have hcond := hsound x (ρ x.length) hdm (by linarith)
  refine ⟨fun hxL ↦ ?_, fun hxL ↦ ?_⟩
  · simp only [hxL, decide_true, TwoStageQuantumFamily.condOutProb,
      TwoStageQuantumFamily.condOutProbAt] at hcond
    have hj := (le_div_iff₀ hpos).mp hcond
    nlinarith
  · simp only [hxL, decide_false, TwoStageQuantumFamily.condOutProb,
      TwoStageQuantumFamily.condOutProbAt] at hcond
    have hj_false := (le_div_iff₀ hpos).mp hcond
    have hsum := Y.jointProbAt_true_add_false x.length x hdm
    have hle1 := Y.advProbAt_le_one x.length x hdm
    change Y.jointProb x true _ + Y.jointProb x false _ = Y.advProb x _ at hsum
    change Y.advProb x _ ≤ 1 at hle1
    nlinarith

/-! ### 3. Classical-advice two-stage protocols and `YQP*/poly` (`YQPStarPoly`) -/

/-- A **polynomial-time uniform two-stage quantum family with classical advice**: the
`adviceLength n` advice register splits into `classicalAdviceLength n` classical advice wires
followed by `quantumAdviceLength n` untrusted quantum witness wires. -/
structure ClassicalAdviceTwoStageFamily extends TwoStageQuantumFamily where
  /-- Number of classical advice bits at input length `n`. -/
  classicalAdviceLength : ℕ → ℕ
  /-- Number of untrusted quantum witness qubits at input length `n`. -/
  quantumAdviceLength : ℕ → ℕ
  computableInPolyTime_classicalAdviceLength :
    ComputableInPolyTime classicalAdviceLength encUnary encUnary
  computableInPolyTime_quantumAdviceLength :
    ComputableInPolyTime quantumAdviceLength encUnary encUnary
  adviceLength_eq : ∀ n, adviceLength n = classicalAdviceLength n + quantumAdviceLength n

namespace ClassicalAdviceTwoStageFamily

variable (C : ClassicalAdviceTwoStageFamily)

/-- Concatenate a `classicalAdviceLength n`-bit string `a` and a `quantumAdviceLength n`-bit string
`z` into `Fin (C.adviceLength n) → Bool`. -/
def combineAdviceBits (n : ℕ) (a : Fin (C.classicalAdviceLength n) → Bool)
    (z : Fin (C.quantumAdviceLength n) → Bool) : Fin (C.adviceLength n) → Bool :=
  fun q ↦
    if h : q.val < C.classicalAdviceLength n then a ⟨q.val, h⟩
    else z ⟨q.val - C.classicalAdviceLength n, by have := C.adviceLength_eq n; omega⟩

@[simp]
theorem combineAdviceBits_of_lt (n : ℕ) (a : Fin (C.classicalAdviceLength n) → Bool)
    (z : Fin (C.quantumAdviceLength n) → Bool) (q : Fin (C.adviceLength n))
    (hq : q.val < C.classicalAdviceLength n) :
    C.combineAdviceBits n a z q = a ⟨q.val, hq⟩ :=
  dite_eq_left hq

@[simp]
theorem combineAdviceBits_of_not_lt (n : ℕ) (a : Fin (C.classicalAdviceLength n) → Bool)
    (z : Fin (C.quantumAdviceLength n) → Bool) (q : Fin (C.adviceLength n))
    (hq : ¬ q.val < C.classicalAdviceLength n) :
    C.combineAdviceBits n a z q =
      z ⟨q.val - C.classicalAdviceLength n, by have := C.adviceLength_eq n; omega⟩ :=
  dite_eq_right hq

theorem combineAdviceBits_injective (n : ℕ) (a : Fin (C.classicalAdviceLength n) → Bool) :
    Function.Injective (C.combineAdviceBits n a) := by
  intro z₁ z₂ heq
  funext i
  have h := congrFun heq ⟨C.classicalAdviceLength n + i.val, by
    have := C.adviceLength_eq n; omega⟩
  simpa [combineAdviceBits, show ¬ (C.classicalAdviceLength n + i.val < C.classicalAdviceLength n)
    by omega] using h

/-- Isometric embedding `|ψ⟩ ↦ |a⟩ ⊗ |ψ⟩` into `Qubits (C.adviceLength n)`. -/
noncomputable def embedClassicalAdvice (n : ℕ) (a : Fin (C.classicalAdviceLength n) → Bool) :
    Qubits (C.quantumAdviceLength n) →ₗᵢ[ℂ] Qubits (C.adviceLength n) :=
  let eQ : Fin (C.quantumAdviceLength n) ↪ Fin (C.adviceLength n) :=
    ⟨fun i ↦ ⟨C.classicalAdviceLength n + i.val, by have := C.adviceLength_eq n; omega⟩,
      fun i₁ i₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let baseA : Fin (C.adviceLength n) → Bool :=
    fun q ↦ if h : q.val < C.classicalAdviceLength n then a ⟨q.val, h⟩ else false
  embedState eQ baseA

theorem embedClassicalAdvice_ket (n : ℕ) (a : Fin (C.classicalAdviceLength n) → Bool)
    (z : Fin (C.quantumAdviceLength n) → Bool) :
    C.embedClassicalAdvice n a (ket z) = ket (C.combineAdviceBits n a z) := by
  rw [embedClassicalAdvice, embedState_ket]
  congr 1; funext q
  by_cases hq : q.val < C.classicalAdviceLength n
  · rw [glue_of_not _ _ _ (fun i hi ↦ by
      have hval := congrArg Fin.val hi
      change C.classicalAdviceLength n + i.val = q.val at hval
      omega)]
    simp [combineAdviceBits, hq]
  · have hsub : q = ⟨C.classicalAdviceLength n + (q.val - C.classicalAdviceLength n), by
        have := q.2; omega⟩ := Fin.ext (by dsimp; omega)
    let i : Fin (C.quantumAdviceLength n) :=
      ⟨q.val - C.classicalAdviceLength n, by have := C.adviceLength_eq n; omega⟩
    change glue _ z _ q = _
    have hq_emb : q = ⟨C.classicalAdviceLength n + i.val, by have := C.adviceLength_eq n; omega⟩ :=
      hsub
    rw [hq_emb]
    exact (glue_apply_emb _ z _ i).trans (by simp [combineAdviceBits, i])

/-- Expected value `E[b_adv]` with fixed classical advice `a` and quantum density matrix `ρ`. -/
noncomputable def advProbWithClassicalAt (n : ℕ) (x : List Bool)
    (a : Fin (C.classicalAdviceLength n) → Bool)
    (ρ : Matrix (Fin (C.quantumAdviceLength n) → Bool)
      (Fin (C.quantumAdviceLength n) → Bool) ℂ) : ℝ :=
  densityQuadForm
    (C.toTwoStageQuantumFamily.stage1AcceptMapAt n x ∘ₗ (C.embedClassicalAdvice n a).toLinearMap)
    ρ

/-- Joint probability `Pr[b_adv = 1 ∧ b_out = b]` with fixed classical advice `a` and `ρ`. -/
noncomputable def jointProbWithClassicalAt (n : ℕ) (x : List Bool)
    (a : Fin (C.classicalAdviceLength n) → Bool) (b : Bool)
    (ρ : Matrix (Fin (C.quantumAdviceLength n) → Bool)
      (Fin (C.quantumAdviceLength n) → Bool) ℂ) : ℝ :=
  densityQuadForm
    (C.toTwoStageQuantumFamily.jointAcceptMapAt n x b ∘ₗ (C.embedClassicalAdvice n a).toLinearMap)
    ρ

/-- Conditional probability `Pr[b_out = b | b_adv = 1]` with fixed classical advice `a` and `ρ`. -/
noncomputable def condOutProbWithClassicalAt (n : ℕ) (x : List Bool)
    (a : Fin (C.classicalAdviceLength n) → Bool) (b : Bool)
    (ρ : Matrix (Fin (C.quantumAdviceLength n) → Bool)
      (Fin (C.quantumAdviceLength n) → Bool) ℂ) : ℝ :=
  C.jointProbWithClassicalAt n x a b ρ / C.advProbWithClassicalAt n x a ρ

theorem advProbWithClassicalAt_pureState (n : ℕ) (x : List Bool)
    (a : Fin (C.classicalAdviceLength n) → Bool) (ψ : Qubits (C.quantumAdviceLength n)) :
    C.advProbWithClassicalAt n x a (pureState ψ) =
      C.toTwoStageQuantumFamily.advProbAt n x (pureState (C.embedClassicalAdvice n a ψ)) := by
  rw [advProbWithClassicalAt, densityQuadForm_pureState,
    TwoStageQuantumFamily.advProbAt, densityQuadForm_pureState]
  rfl

theorem jointProbWithClassicalAt_pureState (n : ℕ) (x : List Bool)
    (a : Fin (C.classicalAdviceLength n) → Bool) (b : Bool)
    (ψ : Qubits (C.quantumAdviceLength n)) :
    C.jointProbWithClassicalAt n x a b (pureState ψ) =
      C.toTwoStageQuantumFamily.jointProbAt n x b (pureState (C.embedClassicalAdvice n a ψ)) := by
  rw [jointProbWithClassicalAt, densityQuadForm_pureState,
    TwoStageQuantumFamily.jointProbAt, densityQuadForm_pureState]
  rfl

@[simp]
theorem advProbWithClassicalAt_pureState_zero (n : ℕ) (x : List Bool)
    (a : Fin (C.classicalAdviceLength n) → Bool) :
    C.advProbWithClassicalAt n x a (pureState 0) = 0 := by
  simp [advProbWithClassicalAt]

@[simp]
theorem jointProbWithClassicalAt_pureState_zero (n : ℕ) (x : List Bool)
    (a : Fin (C.classicalAdviceLength n) → Bool) (b : Bool) :
    C.jointProbWithClassicalAt n x a b (pureState 0) = 0 := by
  simp [jointProbWithClassicalAt]

/-- Convex-sum linearity of `advProbWithClassicalAt`. -/
theorem advProbWithClassicalAt_sum_real {α : Type*} (n : ℕ) (x : List Bool)
    (a : Fin (C.classicalAdviceLength n) → Bool) (s : Finset α) (w : α → ℝ)
    (σ : α → Matrix (Fin (C.quantumAdviceLength n) → Bool)
      (Fin (C.quantumAdviceLength n) → Bool) ℂ) :
    C.advProbWithClassicalAt n x a (∑ i ∈ s, (w i : ℂ) • σ i) =
      ∑ i ∈ s, w i * C.advProbWithClassicalAt n x a (σ i) :=
  densityQuadForm_sum_real _ s w σ

/-- Convex-sum linearity of `jointProbWithClassicalAt`. -/
theorem jointProbWithClassicalAt_sum_real {α : Type*} (n : ℕ) (x : List Bool)
    (a : Fin (C.classicalAdviceLength n) → Bool) (b : Bool) (s : Finset α) (w : α → ℝ)
    (σ : α → Matrix (Fin (C.quantumAdviceLength n) → Bool)
      (Fin (C.quantumAdviceLength n) → Bool) ℂ) :
    C.jointProbWithClassicalAt n x a b (∑ i ∈ s, (w i : ℂ) • σ i) =
      ∑ i ∈ s, w i * C.jointProbWithClassicalAt n x a b (σ i) :=
  densityQuadForm_sum_real _ s w σ

/-- Threshold characterization of `condOutProbWithClassicalAt` when `0 < advProbWithClassicalAt`. -/
theorem le_condOutProbWithClassicalAt_iff {n : ℕ} {x : List Bool}
    {a : Fin (C.classicalAdviceLength n) → Bool} {b : Bool}
    {ρ : Matrix (Fin (C.quantumAdviceLength n) → Bool)
      (Fin (C.quantumAdviceLength n) → Bool) ℂ} {c : ℝ}
    (hpos : 0 < C.advProbWithClassicalAt n x a ρ) :
    c ≤ C.condOutProbWithClassicalAt n x a b ρ ↔
      c * C.advProbWithClassicalAt n x a ρ ≤ C.jointProbWithClassicalAt n x a b ρ :=
  le_div_iff₀ hpos

/-- Mixed-to-pure completeness extraction for `advProbWithClassicalAt`. -/
theorem exists_unit_pure_of_advProbWithClassicalAt_ge {n : ℕ} {x : List Bool}
    {a : Fin (C.classicalAdviceLength n) → Bool}
    {ρ : Matrix (Fin (C.quantumAdviceLength n) → Bool)
      (Fin (C.quantumAdviceLength n) → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) {c : ℝ} (hc : c ≤ C.advProbWithClassicalAt n x a ρ) :
    ∃ ψ : Qubits (C.quantumAdviceLength n),
      ‖ψ‖ = 1 ∧ c ≤ C.advProbWithClassicalAt n x a (pureState ψ) := by
  obtain ⟨ψ, hψ, hge⟩ :=
    (exists_densityMatrix_ge_iff_exists_unit_pure
      (C.toTwoStageQuantumFamily.stage1AcceptMapAt n x ∘ₗ
        (C.embedClassicalAdvice n a).toLinearMap) c).mp ⟨ρ, hρ, hc⟩
  exact ⟨ψ, hψ, by rwa [advProbWithClassicalAt, densityQuadForm_pureState]⟩

/-- **`YQP*/poly` verifier condition** for a fixed sequence of trusted classical advice strings `a`.
-/
@[expose]
def IsYQPStarPolyVerifier (a : (n : ℕ) → Fin (C.classicalAdviceLength n) → Bool)
    (L : Set (List Bool)) : Prop :=
  C.toTwoStageQuantumFamily.IsInputObliviousStage1 ∧
  (∀ n : ℕ,
    ∃ ρ : Matrix (Fin (C.quantumAdviceLength n) → Bool)
        (Fin (C.quantumAdviceLength n) → Bool) ℂ,
      IsDensityMatrix ρ ∧
      ∀ x : List Bool, x.length = n → 9 / 10 ≤ C.advProbWithClassicalAt n x (a n) ρ) ∧
  (∀ (x : List Bool)
      (ρ : Matrix (Fin (C.quantumAdviceLength x.length) → Bool)
        (Fin (C.quantumAdviceLength x.length) → Bool) ℂ),
    IsDensityMatrix ρ →
    1 / 10 ≤ C.advProbWithClassicalAt x.length x (a x.length) ρ →
    9 / 10 ≤ C.condOutProbWithClassicalAt x.length x (a x.length)
      (@decide (x ∈ L) (Classical.propDecidable _)) ρ)

end ClassicalAdviceTwoStageFamily

/-- **`YQP*/poly` (`YQPStarPoly`)**: languages decided by an input-oblivious two-stage quantum
protocol assisted by polynomial-length trusted classical advice. -/
@[expose]
def YQPStarPoly : Set (Set (List Bool)) :=
  {L | ∃ (C : ClassicalAdviceTwoStageFamily)
    (a : (n : ℕ) → Fin (C.classicalAdviceLength n) → Bool),
    C.IsYQPStarPolyVerifier a L}

/-- **`YQP* ⊆ YQP*/poly`**, taking zero bits of classical advice. -/
theorem YQPStar_subset_YQPStarPoly : YQPStar ⊆ YQPStarPoly := by
  rintro L ⟨Y, hob, hcomp, hsound⟩
  let C : ClassicalAdviceTwoStageFamily :=
    { toTwoStageQuantumFamily := Y
      classicalAdviceLength := fun _ ↦ 0
      quantumAdviceLength := Y.adviceLength
      computableInPolyTime_classicalAdviceLength := ComputableInPolyTime.const 0
      computableInPolyTime_quantumAdviceLength := Y.computableInPolyTime_adviceLength
      adviceLength_eq := fun n ↦ (Nat.zero_add _).symm }
  have hemb_id (n : ℕ) (ψ : Qubits (Y.adviceLength n)) :
      C.embedClassicalAdvice n Fin.elim0 ψ = ψ := by
    rw [← sum_smul_ket ψ, map_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, C.embedClassicalAdvice_ket]
    exact congrArg (ψ.ofLp z • ket ·)
      (funext fun q ↦ by simp [ClassicalAdviceTwoStageFamily.combineAdviceBits, C])
  have hadv_eq (n : ℕ) (x : List Bool)
      (ρ : Matrix (Fin (Y.adviceLength n) → Bool) (Fin (Y.adviceLength n) → Bool) ℂ) :
      C.advProbWithClassicalAt n x Fin.elim0 ρ = Y.advProbAt n x ρ :=
    congrArg (fun f ↦ densityQuadForm f ρ)
      (LinearMap.ext fun ψ ↦ by
        simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, hemb_id]
        rfl)
  have hjoint_eq (n : ℕ) (x : List Bool) (b : Bool)
      (ρ : Matrix (Fin (Y.adviceLength n) → Bool) (Fin (Y.adviceLength n) → Bool) ℂ) :
      C.jointProbWithClassicalAt n x Fin.elim0 b ρ = Y.jointProbAt n x b ρ :=
    congrArg (fun f ↦ densityQuadForm f ρ)
      (LinearMap.ext fun ψ ↦ by
        simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, hemb_id]
        rfl)
  refine ⟨C, fun _ ↦ Fin.elim0, hob, fun n ↦ ?_, fun x ρ hρ hadv ↦ ?_⟩
  · obtain ⟨ρ, hρ, h⟩ := hcomp n
    refine ⟨ρ, hρ, fun x hx ↦ ?_⟩
    rw [hadv_eq]; exact h x hx
  · rw [hadv_eq] at hadv
    have h := hsound x ρ hρ hadv
    rwa [ClassicalAdviceTwoStageFamily.condOutProbWithClassicalAt, hjoint_eq, hadv_eq]

/-- **`YQP*/poly ⊆ BQP/qpoly`**: on input length `n`, pick a unit pure eigenstate `ψ_n` from the
completeness density matrix `ρ_n` (valid across all `x ∈ {0, 1}^n` because Stage 1 is
input-oblivious!), combine it with `a_n` via `embedClassicalAdvice n (a n) ψ_n`, and run
`C.toTwoStageQuantumFamily.toVerifierFamily`. -/
theorem YQPStarPoly_subset_BQPQPoly : YQPStarPoly ⊆ BQPQPoly := by
  classical
  rintro L ⟨C, a, hob, hcomp, hsound⟩
  -- For each `n`, extract a unit pure state `ψ n` with `9/10 ≤ advProbWithClassicalAt n (replicate
  -- n false) (a n) (pureState (ψ n))`.
  have hex_pure (n : ℕ) :
      ∃ ψ : Qubits (C.quantumAdviceLength n), ‖ψ‖ = 1 ∧
        ∀ x : List Bool, x.length = n →
          9 / 10 ≤ C.advProbWithClassicalAt n x (a n) (pureState ψ) := by
    obtain ⟨ρ, hρ, hρ_adv⟩ := hcomp n
    let x₀ := List.replicate n false
    have h9 : 9 / 10 ≤ C.advProbWithClassicalAt n x₀ (a n) ρ := hρ_adv x₀ List.length_replicate
    obtain ⟨ψ, hψ, hψ_ge⟩ :=
      (exists_densityMatrix_ge_iff_exists_unit_pure _ (9 / 10)).mp ⟨ρ, hρ, h9⟩
    refine ⟨ψ, hψ, fun x hx ↦ ?_⟩
    have hx₀_le : x₀.length ≤ n := by simp [x₀]
    rw [C.advProbWithClassicalAt_pureState,
      C.toTwoStageQuantumFamily.advProbAt_eq_of_isInputObliviousStage1 hob hx.le hx₀_le,
      ← C.advProbWithClassicalAt_pureState, ClassicalAdviceTwoStageFamily.advProbWithClassicalAt,
      densityQuadForm_pureState]
    exact hψ_ge
  choose ψ hψ_norm hψ_adv using hex_pure
  rw [mem_BQPQPoly_iff_densityMatrix]
  refine ⟨C.toTwoStageQuantumFamily.toVerifierFamily,
    fun n ↦ pureState (C.embedClassicalAdvice n (a n) (ψ n)),
    fun n ↦ isDensityMatrix_pureState (by rw [LinearIsometry.norm_map, hψ_norm n]),
    fun x ↦ ?_⟩
  rw [densityQuadForm_pureState, norm_verifierAcceptLinearMap_sq,
    C.toTwoStageQuantumFamily.acceptProb_toVerifierFamily, TwoStageQuantumFamily.jointProb,
    ← C.jointProbWithClassicalAt_pureState]
  have hdm := isDensityMatrix_pureState (hψ_norm x.length)
  have hadv_ge : 9 / 10 ≤ C.advProbWithClassicalAt x.length x (a x.length)
      (pureState (ψ x.length)) := hψ_adv x.length x rfl
  have hpos : 0 < C.advProbWithClassicalAt x.length x (a x.length) (pureState (ψ x.length)) := by
    linarith
  have hcond := hsound x (pureState (ψ x.length)) hdm (by linarith)
  refine ⟨fun hxL ↦ ?_, fun hxL ↦ ?_⟩
  · simp only [hxL, decide_true, ClassicalAdviceTwoStageFamily.condOutProbWithClassicalAt] at hcond
    have hj := (le_div_iff₀ hpos).mp hcond
    nlinarith
  · simp only [hxL, decide_false, ClassicalAdviceTwoStageFamily.condOutProbWithClassicalAt] at hcond
    have hj_false := (le_div_iff₀ hpos).mp hcond
    have hdm_emb := isDensityMatrix_pureState
      (show ‖C.embedClassicalAdvice x.length (a x.length) (ψ x.length)‖ = 1 by
        rw [LinearIsometry.norm_map, hψ_norm])
    have hsum := C.toTwoStageQuantumFamily.jointProbAt_true_add_false x.length x hdm_emb
    have hle1 := C.toTwoStageQuantumFamily.advProbAt_le_one x.length x hdm_emb
    rw [← C.jointProbWithClassicalAt_pureState, ← C.jointProbWithClassicalAt_pureState,
      ← C.advProbWithClassicalAt_pureState] at hsum
    rw [← C.advProbWithClassicalAt_pureState] at hle1
    nlinarith

-- Non-vacuity and sharpness checks:
-- (1) `{x | x.headD false = true}` belongs to `YQPStar` and `YQPStarPoly`.
-- (2) An idle Stage-1 family (`stage1Gates = []` reading ancilla `n`) never satisfies
-- `IsYQPVerifier`.
example :
    (∃ L : Set (List Bool), L.Nonempty ∧ Lᶜ.Nonempty ∧ L ∈ YQPStar ∧ L ∈ YQPStarPoly) ∧
    (∃ (Y : TwoStageQuantumFamily) (L : Set (List Bool)), ¬ Y.IsYQPVerifier L) := by
  refine ⟨?_, ?_⟩
  · let L : Set (List Bool) := {x | x.headD false = true}
    have hP : L ∈ P encBits := ⟨fun x ↦ x.headD false, by fun_prop, fun _ ↦ Iff.rfl⟩
    have hY : L ∈ YQPStar := BQP_subset_YQPStar (BPP_subset_BQP (P_subset_BPP hP))
    exact ⟨L, ⟨[true], rfl⟩, ⟨[false], by simp [L]⟩, hY, YQPStar_subset_YQPStarPoly hY⟩
  · let Y₀ : TwoStageQuantumFamily :=
      { width := fun n ↦ n + 1
        adviceLength := fun _ ↦ 0
        advWire := fun n ↦ n
        outWire := fun _ ↦ 0
        stage1Gates := fun _ ↦ []
        stage2Gates := fun _ ↦ []
        computableInPolyTime_width := by fun_prop
        computableInPolyTime_adviceLength := ComputableInPolyTime.const 0
        computableInPolyTime_advWire := by fun_prop
        computableInPolyTime_outWire := ComputableInPolyTime.const 0
        computableInPolyTime_stage1Gates :=
          ComputableInPolyTime.const (encOut := encList encGateCode) []
        computableInPolyTime_stage2Gates :=
          ComputableInPolyTime.const (encOut := encList encGateCode) []
        add_adviceLength_le := fun n ↦ Nat.le_succ n
        advWire_lt := fun n ↦ Nat.lt_succ_self n
        outWire_lt := fun n ↦ Nat.succ_pos n
        wellFormed_stage1 := fun _ _ h ↦ False.elim (List.not_mem_nil h)
        wellFormed_stage2 := fun _ _ h ↦ False.elim (List.not_mem_nil h) }
    refine ⟨Y₀, ∅, fun ⟨hcomp, _⟩ ↦ ?_⟩
    obtain ⟨ρ, hρ, hadv⟩ := hcomp 0
    have h9 := hadv [] rfl
    obtain ⟨ψ, hψ, hψ_ge⟩ :=
      (exists_densityMatrix_ge_iff_exists_unit_pure _ (9 / 10)).mp ⟨ρ, hρ, h9⟩
    rw [← densityQuadForm_pureState, ← TwoStageQuantumFamily.advProbAt,
      Y₀.advProbAt_pureState 0 [] ψ] at hψ_ge
    dsimp [Y₀, TwoStageQuantumFamily.adviceQubits] at hψ_ge
    have hψ_eq : ψ = ψ.ofLp default • ket default := by
      ext z; rw [Subsingleton.elim z default]; simp
    rw [hψ_eq, map_smul, embedState_ket, Circuit.eval_nil,
      measureProb_smul, measureProb_ket] at hψ_ge
    have hglue0 : glue (blockEmb 0 (show 0 + 0 ≤ 0 + 1 by omega)) default
        (inputState 1 []) 0 = false := by
      rw [glue_of_not _ _ _ (fun i _ ↦ Fin.elim0 i)]; rfl
    simp only [mem_filter, mem_univ, true_and] at hψ_ge
    rw [hglue0] at hψ_ge
    simp at hψ_ge
    linarith

end PaperLib.Computability.Quantum
