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

public import CslibFrontier.Computability.Circuit.Quantum.Counter
public import Papers.arxiv_2403_09994.Prerequisites.Computability.Quantum.WitnessPurification

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Marriott–Watrous Jordan-Walk Rounds, Parity Distribution, and Majority Postprocessing

This module provides the shared circuit and analytical foundation for Marriott–Watrous in-place
quantum amplification (Marriott and Watrous 2005, Section 3.2, Theorem 3.3) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Circuit building blocks**: wire layout (`mwScratchBase`, `mwRecBase`, `mwRecWire`,
   `mwAgreeBase`, `mwAgreeWire`, `mwCounterBase`, `mwMajWire`, `mwPostBase`), single-round
   forward-backward codes (`mwRoundCodes`), reversible agreement+majority postprocessing
   (`mwMajPostCodes`), and the canonical `R`-round strong amplification circuit (`mwStrongCodes`),
   with well-formedness, Hadamard counts, and polynomial-time uniformity.
2. **Parity Markov walk and sharp arbitrary-`R` probability bounds**: `bernProb`, `walkEnd`,
   `recBitsOfAgree`, exact signed-parity identity `sum_walkEnd_true_bernProb`, sharp
   exponential-moment majority tail bound `mw_majority_tail_le` (`(4 * p * (1 - p)) ^ R`,
   specializing to `(8 / 9) ^ R` at `p = 1 / 3` and `p = 2 / 3`), general majority bounds
   `mw_majority_probability_bounds`, and post-selected parity-walk bounds `mw_probability_bounds`.
3. **Coherent round evolution and classical postprocessing semantics**: `mwRecConfig`,
   `mw_rounds_state` (for arbitrary `j ≤ R` and width `W ≥ mwPostBase m k R`), and
   `readBit_classicalRun_mwMajPostCodes`.

## Main definitions

* `PaperLib.Computability.Quantum.mwPostBase`, `PaperLib.Computability.Quantum.mwMajWire`,
  `PaperLib.Computability.Quantum.mwRoundCodes`, `PaperLib.Computability.Quantum.mwMajPostCodes`,
  `PaperLib.Computability.Quantum.mwStrongCodes`: register layout and gate codes of the canonical
  `R`-round Marriott–Watrous circuit.
* `PaperLib.Computability.Quantum.bernProb`, `PaperLib.Computability.Quantum.walkEnd`,
  `PaperLib.Computability.Quantum.recBitsOfAgree`, `PaperLib.Computability.Quantum.mwRecConfig`:
  Bernoulli weights, parity Markov walk, recorded-bit reconstruction, and record configurations.

## Main results

* `PaperLib.Computability.Quantum.wellFormed_mwStrongCodes`,
  `PaperLib.Computability.Quantum.computableInPolyTime_mwStrongCodes`,
  `PaperLib.Computability.Quantum.mwStrongHadCount_eq`: gate well-formedness, polynomial-time
  uniformity, and Hadamard count `2 * R * hadamardCount gsA`.
* `PaperLib.Computability.Quantum.mw_majority_tail_le`,
  `PaperLib.Computability.Quantum.mw_majority_probability_bounds`,
  `PaperLib.Computability.Quantum.mw_probability_bounds`: arbitrary-`R` exponential-moment tail
  bounds for general completeness and soundness parameters.
* `PaperLib.Computability.Quantum.mw_rounds_state`,
  `PaperLib.Computability.Quantum.readBit_classicalRun_mwMajPostCodes`: coherent `j`-round
  Jordan-walk state decomposition and reversible majority postprocessing semantics.

## References

* C. Marriott and J. Watrous, *Quantum Arthur–Merlin games* (2005), Computational Complexity
  14(2), 122–152, Section 3.2, Theorem 3.3, doi:10.1007/s00037-005-0194-x.

## Tags

quantum circuits, QMA, Marriott-Watrous amplification, Jordan walk, exponential moment bound
-/

public section

namespace PaperLib.Computability.Quantum

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Finset
open _root_.Turing.MultiTapeTM (ComputableInPolyTime encList encPair encUnary)

/-! ### 1. Wire layout and canonical Marriott–Watrous circuit -/

/-- Starting wire of the `k` ancilla-check scratch qubits in `mwStrongCodes` and `mwCodes`. -/
def mwScratchBase (m k : ℕ) : ℕ := m + k

/-- Starting wire of the `2 * R + 2` recorded outcome qubits `y_0, …, y_{2R+1}`. -/
def mwRecBase (m k : ℕ) : ℕ := m + 2 * k

/-- Wire holding the `t`-th recorded outcome `y_t` (`0 ≤ t ≤ 2 * R + 1`). -/
def mwRecWire (m k t : ℕ) : ℕ := mwRecBase m k + t

/-- Starting wire of the `2 * R` consecutive agreement indicator qubits `z_0, …, z_{2R-1}`. -/
def mwAgreeBase (m k R : ℕ) : ℕ := mwRecBase m k + 2 * R + 2

/-- Wire holding the `t`-th agreement indicator `z_t = (y_{t+1} == y_t)` (`0 ≤ t < 2 * R`). -/
def mwAgreeWire (m k R t : ℕ) : ℕ := mwAgreeBase m k R + t

/-- Base ancilla wire of the reversible majority counter. -/
def mwCounterBase (m k R : ℕ) : ℕ := mwAgreeBase m k R + 2 * R

/-- Wire holding the strict-majority vote of the `2 * R` agreement indicators. -/
def mwMajWire (m k R : ℕ) : ℕ :=
  Counter.level (mwCounterBase m k R) (R + 1) (2 * R) R

/-- First wire after the reversible counter's ancillas, and total register width of
`mwStrongCodes m k adv R gsA`. -/
def mwPostBase (m k R : ℕ) : ℕ :=
  mwCounterBase m k R + 1 + (2 * R + 1) * (R + 1)

/-- One two-step Marriott–Watrous round `j`: forward `gsA` + record `adv`, then `gsA.reverse` +
reversible ancilla-zero check. -/
def mwRoundCodes (m k adv j : ℕ) (gsA : List GateCode) : List GateCode :=
  gsA ++ [(false, mwRecWire m k (2 * j + 1), [adv])] ++
    gsA.reverse ++ ancillaZeroCheckCodes m k (mwScratchBase m k) (mwRecWire m k (2 * j + 2))

/-- Classical postprocessing codes computing `z_t = (y_{t+1} == y_t)` (`0 ≤ t < 2 * R`) and their
strict majority `maj(z)` into `mwMajWire` via `Counter.codes`. -/
def mwMajPostCodes (m k R : ℕ) : List GateCode :=
  ((List.range (2 * R)).flatMap fun t ↦
    [(false, mwAgreeWire m k R t, [mwRecWire m k t]),
      (false, mwAgreeWire m k R t, [mwRecWire m k (t + 1)]),
      (false, mwAgreeWire m k R t, [])]) ++
  Counter.codes (mwCounterBase m k R) (R + 1) (mwAgreeWire m k R) (2 * R)

/-- **Canonical Marriott–Watrous in-place strong error-reduction circuit**: initialize `y_0 = true`,
run `R` forward-backward rounds, and compute the strict majority `maj(z)` into `mwMajWire`. -/
def mwStrongCodes (m k adv R : ℕ) (gsA : List GateCode) : List GateCode :=
  [(false, mwRecWire m k 0, [])] ++
    ((List.range R).flatMap fun j ↦ mwRoundCodes m k adv j gsA) ++
    mwMajPostCodes m k R

/-- Unfolding equation for `mwStrongCodes` into alternating rounds followed by `mwMajPostCodes`. -/
theorem mwStrongCodes_eq (m k adv R : ℕ) (gsA : List GateCode) :
    mwStrongCodes m k adv R gsA =
      ([(false, mwRecWire m k 0, [])] ++
        ((List.range R).flatMap fun j ↦ mwRoundCodes m k adv j gsA)) ++
      mwMajPostCodes m k R := by rfl

/-- `mwMajWire` lies strictly below `mwPostBase`. -/
theorem mwMajWire_lt_mwPostBase (m k R : ℕ) : mwMajWire m k R < mwPostBase m k R := by
  unfold mwMajWire mwPostBase Counter.level
  have : 2 * R * (R + 1) + R < (2 * R + 1) * (R + 1) := by nlinarith
  omega

/-- The `(m + k)`-qubit workspace fits inside `mwPostBase m k R`. -/
theorem workspace_le_mwPostBase (m k R : ℕ) : m + k ≤ mwPostBase m k R := by
  unfold mwPostBase mwCounterBase mwAgreeBase mwRecBase; omega

/-- Every recorded outcome wire lies outside the `(m + k)`-qubit workspace. -/
theorem workspace_le_mwRecWire (m k t : ℕ) : m + k ≤ mwRecWire m k t := by
  unfold mwRecWire mwRecBase; omega

/-- Every agreement wire and counter wire lies outside the `(m + k)`-qubit workspace. -/
theorem workspace_le_mwAgreeBase (m k R : ℕ) : m + k ≤ mwAgreeBase m k R := by
  unfold mwAgreeBase mwRecBase; omega

/-- The majority output wire lies outside the `(m + k)`-qubit workspace. -/
theorem workspace_le_mwMajWire (m k R : ℕ) : m + k ≤ mwMajWire m k R := by
  unfold mwMajWire Counter.level mwCounterBase mwAgreeBase mwRecBase; omega

/-- The majority output wire lies at or above `mwAgreeBase`. -/
theorem mwAgreeBase_le_mwMajWire (m k R : ℕ) : mwAgreeBase m k R ≤ mwMajWire m k R := by
  unfold mwMajWire Counter.level mwCounterBase; omega

/-- Recorded outcome wires `0 ≤ t ≤ 2 * R + 1` lie strictly below `mwAgreeBase`. -/
theorem mwRecWire_lt_mwAgreeBase {m k R t : ℕ} (ht : t ≤ 2 * R + 1) :
    mwRecWire m k t < mwAgreeBase m k R := by
  unfold mwRecWire mwAgreeBase; omega

/-- Recorded outcome wires `0 ≤ t ≤ 2 * R + 1` lie strictly below `mwPostBase`. -/
theorem mwRecWire_lt_mwPostBase {m k R t : ℕ} (ht : t ≤ 2 * R + 1) :
    mwRecWire m k t < mwPostBase m k R := by
  dsimp only [mwRecWire, mwPostBase, mwCounterBase, mwAgreeBase, mwRecBase]; omega

/-- Every control wire of a gate in `mwMajPostCodes` lies outside the `(m + k)`-qubit workspace. -/
theorem mwMajPostCodes_mem_controls_ge {m k R : ℕ} {g : GateCode}
    (hg : g ∈ mwMajPostCodes m k R) {c : ℕ} (hc : c ∈ g.controls) : m + k ≤ c := by
  simp only [mwMajPostCodes, Counter.codes, Counter.stage, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ⟨s, hs, rfl | rfl | rfl⟩ | (rfl | ⟨s, hs, l, hl, rfl | rfl | rfl⟩)
  all_goals
    simp only [controls_mk, List.mem_cons, List.not_mem_nil, or_false,
      Counter.level, Counter.below, mwCounterBase, mwAgreeWire, mwAgreeBase,
      mwRecWire, mwRecBase] at hc
  all_goals
    (try split_ifs at hc) <;> omega

/-- Every target wire of a gate in `mwMajPostCodes` lies in the agreement/counter region
`≥ mwAgreeBase m k R` (hence never overwrites the workspace or record wires). -/
theorem mwMajPostCodes_mem_target_ge {m k R : ℕ} {g : GateCode}
    (hg : g ∈ mwMajPostCodes m k R) : mwAgreeBase m k R ≤ g.target := by
  simp only [mwMajPostCodes, Counter.codes, Counter.stage, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ⟨s, hs, rfl | rfl | rfl⟩ | (rfl | ⟨s, hs, l, hl, rfl | rfl | rfl⟩)
  all_goals
    dsimp only [target_mk, Counter.level, mwCounterBase, mwAgreeWire, mwAgreeBase,
      mwRecWire, mwRecBase]
    omega

/-- `mwPostBase` is computable in polynomial time from unary `m, k, R`. -/
@[fun_prop]
theorem computableInPolyTime_mwPostBase {γ : Type} {enc : γ ↪ List Bool} {m k R : γ → ℕ}
    (hm : ComputableInPolyTime m enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hR : ComputableInPolyTime R enc encUnary) :
    ComputableInPolyTime (fun c ↦ mwPostBase (m c) (k c) (R c)) enc encUnary := by
  unfold mwPostBase mwCounterBase mwAgreeBase mwRecBase; fun_prop

/-- `mwMajWire` is computable in polynomial time from unary `m, k, R`. -/
@[fun_prop]
theorem computableInPolyTime_mwMajWire {γ : Type} {enc : γ ↪ List Bool} {m k R : γ → ℕ}
    (hm : ComputableInPolyTime m enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hR : ComputableInPolyTime R enc encUnary) :
    ComputableInPolyTime (fun c ↦ mwMajWire (m c) (k c) (R c)) enc encUnary := by
  unfold mwMajWire Counter.level mwCounterBase mwAgreeBase mwRecBase; fun_prop

/-- `mwRecWire` is computable in polynomial time from unary `m, k, t`. -/
@[fun_prop]
theorem computableInPolyTime_mwRecWire {γ : Type} {enc : γ ↪ List Bool} {m k t : γ → ℕ}
    (hm : ComputableInPolyTime m enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun c ↦ mwRecWire (m c) (k c) (t c)) enc encUnary := by
  unfold mwRecWire mwRecBase; fun_prop

theorem hadamardCount_mwRoundList (m k adv R : ℕ) (gsA : List GateCode) :
    hadamardCount ((List.range R).flatMap fun j ↦ mwRoundCodes m k adv j gsA) =
      2 * R * hadamardCount gsA := by
  have hrev_had : hadamardCount gsA.reverse = hadamardCount gsA := by
    rw [hadamardCount_eq_countP, hadamardCount_eq_countP, List.countP_reverse]
  have hadd (l₁ l₂ : List GateCode) :
      hadamardCount (l₁ ++ l₂) = hadamardCount l₁ + hadamardCount l₂ := by
    simp [hadamardCount_eq_countP]
  have hround (j : ℕ) : hadamardCount (mwRoundCodes m k adv j gsA) = 2 * hadamardCount gsA := by
    simp only [mwRoundCodes, hadd, hrev_had, hadamardCount_ancillaZeroCheckCodes,
      hadamardCount_cons_false, hadamardCount_nil]; ring
  induction R with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, hadd, ih, hround]; ring

theorem hadamardCount_mwMajPostCodes (m k R : ℕ) :
    hadamardCount (mwMajPostCodes m k R) = 0 := by
  rw [hadamardCount_eq_countP, List.countP_eq_zero]
  intro g hg
  simp only [mwMajPostCodes, Counter.codes, Counter.stage, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ⟨_, _, rfl | rfl | rfl⟩ | (rfl | ⟨_, _, _, _, rfl | rfl | rfl⟩) <;> simp

@[simp]
theorem mwStrongHadCount_eq (m k adv R : ℕ) (gsA : List GateCode) :
    hadamardCount (mwStrongCodes m k adv R gsA) = 2 * R * hadamardCount gsA := by
  have hadd (l₁ l₂ : List GateCode) :
      hadamardCount (l₁ ++ l₂) = hadamardCount l₁ + hadamardCount l₂ := by
    simp [hadamardCount_eq_countP]
  simp only [mwStrongCodes, hadd, hadamardCount_mwRoundList, hadamardCount_mwMajPostCodes,
    hadamardCount_cons_false, hadamardCount_nil]; ring

/-- Monotonicity of `WellFormed` with respect to register width. -/
theorem wellFormed_mono_width {W₁ W₂ : ℕ} (hW : W₁ ≤ W₂) {g : GateCode} (hg : WellFormed W₁ g) :
    WellFormed W₂ g := by
  obtain ⟨_ | _, t, cs⟩ := g
  · obtain ⟨hlen, hnd, hlt⟩ := hg
    exact ⟨hlen, hnd, fun i hi ↦ (hlt i hi).trans_le hW⟩
  · exact ⟨hg.1.trans_le hW, hg.2⟩

/-- Monotonicity of `IsClassical` with respect to register width. -/
theorem isClassical_mono_width {W₁ W₂ : ℕ} (hW : W₁ ≤ W₂) {cs : List GateCode}
    (hcs : IsClassical W₁ cs) : IsClassical W₂ cs :=
  fun g hg ↦ ⟨(hcs g hg).1, wellFormed_mono_width hW (hcs g hg).2⟩

theorem isClassical_mwMajPostCodes {m k R : ℕ} :
    IsClassical (mwPostBase m k R) (mwMajPostCodes m k R) := by
  have hrec_lt (t : ℕ) (ht : t ≤ 2 * R + 1) : mwRecWire m k t < mwAgreeBase m k R := by
    unfold mwRecWire mwAgreeBase; omega
  have hagree_lt (t : ℕ) (ht : t < 2 * R) : mwAgreeWire m k R t < mwCounterBase m k R := by
    unfold mwAgreeWire mwCounterBase; omega
  rw [mwMajPostCodes, IsClassical.append]
  refine ⟨IsClassical.flatMap fun t ht ↦ ?_, Counter.isClassical_codes
    (fun t ht ↦ hagree_lt t ht) (by unfold mwPostBase; omega)⟩
  have ht' := List.mem_range.mp ht
  have h1 := hrec_lt t (by omega)
  have h2 := hrec_lt (t + 1) (by omega)
  have h3 := hagree_lt t ht'
  have hltW : mwCounterBase m k R < mwPostBase m k R := by unfold mwPostBase; omega
  simp only [IsClassical, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    true_and]
  refine ⟨⟨by simp, ?_, ?_⟩, ⟨by simp, ?_, ?_⟩, ⟨by simp, ?_, ?_⟩⟩ <;>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true, forall_eq_or_imp, forall_eq] <;>
    dsimp only [mwPostBase, mwCounterBase, mwAgreeWire, mwAgreeBase, mwRecWire, mwRecBase] at * <;>
    omega

theorem wellFormed_mwRounds_prefix {W m k adv R : ℕ} (hk : 0 < k) (hadv : adv < m + k)
    (hW : mwPostBase m k R ≤ W) {gsA : List GateCode} (hgsA : ∀ g ∈ gsA, WellFormed (m + k) g) :
    ∀ g ∈ [(false, mwRecWire m k 0, [])] ++
      ((List.range R).flatMap fun j ↦ mwRoundCodes m k adv j gsA), WellFormed W g := by
  have hwA_le : m + k ≤ W := (workspace_le_mwPostBase m k R).trans hW
  have hrec_lt (t : ℕ) (ht : t ≤ 2 * R + 1) : mwRecWire m k t < W :=
    (mwRecWire_lt_mwPostBase ht).trans_le hW
  have hrec_ge (t : ℕ) : m + k ≤ mwRecWire m k t := by unfold mwRecWire mwRecBase; omega
  intro g hg
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hg
  rcases hg with hg | ⟨j, hj, hg⟩
  · rw [List.mem_singleton] at hg; subst hg
    exact ⟨by simp, by simp, by simpa using hrec_lt 0 (by omega)⟩
  · simp only [mwRoundCodes, List.mem_append, List.mem_reverse] at hg
    rcases hg with ((hg | hg) | hg) | hg
    · exact wellFormed_mono_width hwA_le (hgsA g hg)
    · rw [List.mem_singleton] at hg; subst hg
      have h1 := hrec_lt (2 * j + 1) (by omega)
      have h2 := hrec_ge (2 * j + 1)
      exact ⟨by simp, by simp; omega, by simp; omega⟩
    · exact wellFormed_mono_width hwA_le (hgsA g hg)
    · exact (isClassical_ancillaZeroCheckCodes hk (by unfold mwScratchBase; omega)
        (by unfold mwScratchBase mwRecWire mwRecBase; omega)
        (hrec_lt (2 * j + 2) (by omega)) g hg).2

/-- Every gate in `mwStrongCodes m k adv R gsA` is well-formed on `mwPostBase m k R` when `0 < k`,
`adv < m + k`, and `gsA` is well-formed on `m + k`. -/
theorem wellFormed_mwStrongCodes {m k adv R : ℕ} {gsA : List GateCode}
    (hk : 0 < k) (hadv : adv < m + k) (hgsA : ∀ g ∈ gsA, WellFormed (m + k) g) :
    ∀ g ∈ mwStrongCodes m k adv R gsA, WellFormed (mwPostBase m k R) g := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact wellFormed_mwRounds_prefix hk hadv le_rfl hgsA g hg
  · exact (isClassical_mwMajPostCodes g hg).2

@[fun_prop]
theorem computableInPolyTime_mwMajPostCodes {γ : Type} {enc : γ ↪ List Bool}
    {m k R : γ → ℕ}
    (hm : ComputableInPolyTime m enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hR : ComputableInPolyTime R enc encUnary) :
    ComputableInPolyTime (fun c ↦ mwMajPostCodes (m c) (k c) (R c))
      enc (encList encGateCode) := by
  have hstage : ComputableInPolyTime
      (fun p : γ × ℕ ↦ Counter.stage (mwCounterBase (m p.1) (k p.1) (R p.1)) (R p.1 + 1)
        (mwAgreeWire (m p.1) (k p.1) (R p.1) p.2) p.2)
      (encPair enc encUnary) (encList encGateCode) := by
    simp only [Counter.stage, Counter.level, Counter.below, mwCounterBase, mwAgreeWire, mwAgreeBase,
      mwRecBase]
    fun_prop
  simp only [mwMajPostCodes, Counter.codes, mwCounterBase, mwAgreeWire, mwAgreeBase, mwRecWire,
    mwRecBase]
  fun_prop

theorem computableInPolyTime_mwRoundList {γ : Type} {enc : γ ↪ List Bool}
    {m k adv R : γ → ℕ} {gsA : γ → List GateCode}
    (hm : ComputableInPolyTime m enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hadv : ComputableInPolyTime adv enc encUnary)
    (hR : ComputableInPolyTime R enc encUnary)
    (hgsA : ComputableInPolyTime gsA enc (encList encGateCode)) :
    ComputableInPolyTime
      (fun c ↦ (List.range (R c)).flatMap fun j ↦ mwRoundCodes (m c) (k c) (adv c) j (gsA c))
      enc (encList encGateCode) := by
  have hanc : ComputableInPolyTime
      (fun p : γ × ℕ ↦ ancillaZeroCheckCodes (m p.1) (k p.1)
        (mwScratchBase (m p.1) (k p.1)) (mwRecWire (m p.1) (k p.1) (2 * p.2 + 2)))
      (encPair enc encUnary) (encList encGateCode) := by
    unfold mwScratchBase mwRecWire mwRecBase; fun_prop
  have hround : ComputableInPolyTime
      (fun p : γ × ℕ ↦ mwRoundCodes (m p.1) (k p.1) (adv p.1) p.2 (gsA p.1))
      (encPair enc encUnary) (encList encGateCode) := by
    unfold mwRoundCodes mwRecWire mwRecBase; fun_prop
  fun_prop

/-- `mwStrongCodes` is computable in polynomial time from unary `m, k, adv, R` and `gsA`. -/
@[fun_prop]
theorem computableInPolyTime_mwStrongCodes {γ : Type} {enc : γ ↪ List Bool}
    {m k adv R : γ → ℕ} {gsA : γ → List GateCode}
    (hm : ComputableInPolyTime m enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hadv : ComputableInPolyTime adv enc encUnary)
    (hR : ComputableInPolyTime R enc encUnary)
    (hgsA : ComputableInPolyTime gsA enc (encList encGateCode)) :
    ComputableInPolyTime (fun c ↦ mwStrongCodes (m c) (k c) (adv c) (R c) (gsA c))
      enc (encList encGateCode) := by
  have hrounds := computableInPolyTime_mwRoundList hm hk hadv hR hgsA
  have hmaj := computableInPolyTime_mwMajPostCodes hm hk hR
  simp only [mwStrongCodes, mwRecWire, mwRecBase]
  fun_prop

/-! ### 2. Parity walk state-tracking and arbitrary-`R` probability bounds -/

/-- Bernoulli distribution weight on `Bool`: `p` on `true`, `1 - p` on `false`. -/
def bernProb (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

@[simp]
theorem bernProb_true (p : ℝ) : bernProb p true = p := by simp [bernProb]

@[simp]
theorem bernProb_false (p : ℝ) : bernProb p false = 1 - p := by simp [bernProb]

theorem bernProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernProb p b := by
  cases b <;> dsimp [bernProb] <;> linarith

theorem sum_bernProb (p : ℝ) : ∑ b : Bool, bernProb p b = 1 := by
  simp [bernProb]

/-- Parity walk state after `t` transitions starting at `true`: step `s` stays put when `z s = true`
and flips when `z s = false`. -/
def walkEnd : (t : ℕ) → (Fin t → Bool) → Bool
  | 0, _ => true
  | t + 1, z => if z (Fin.last t) then walkEnd t (Fin.init z) else !(walkEnd t (Fin.init z))

/-- Recorded bit sequence `(y_1, …, y_t)` generated by agreement bits `z : Fin t → Bool` starting
from `y_0 = true`. -/
def recBitsOfAgree : (t : ℕ) → (Fin t → Bool) → (Fin t → Bool)
  | 0, _ => Fin.elim0
  | t + 1, z => Fin.snoc (recBitsOfAgree t (Fin.init z)) (walkEnd (t + 1) z)

theorem recBitsOfAgree_last (t : ℕ) (z : Fin (t + 1) → Bool) :
    recBitsOfAgree (t + 1) z (Fin.last t) = walkEnd (t + 1) z := by
  simp [recBitsOfAgree]

theorem recBitsOfAgree_castSucc (t : ℕ) (z : Fin (t + 1) → Bool) (i : Fin t) :
    recBitsOfAgree (t + 1) z i.castSucc = recBitsOfAgree t (Fin.init z) i := by
  simp [recBitsOfAgree]

private lemma beq_recBitsOfAgree_step (t : ℕ) (z : Fin t → Bool) (s : Fin t) :
    ((if _ : s.val = 0 then true else recBitsOfAgree t z ⟨s.val - 1, by omega⟩) ==
      recBitsOfAgree t z s) = z s := by
  induction t with
  | zero => exact s.elim0
  | succ t ih =>
    rcases Fin.eq_castSucc_or_eq_last s with ⟨i, rfl⟩ | rfl
    · have hih := ih (Fin.init z) i
      by_cases hi0 : i.val = 0
      · rw [dite_eq_left (show i.castSucc.val = 0 from hi0), recBitsOfAgree_castSucc]
        rw [dite_eq_left hi0] at hih
        exact hih
      · have hi0' : i.castSucc.val ≠ 0 := hi0
        have hprev : (⟨i.castSucc.val - 1, by omega⟩ : Fin (t + 1)) =
            (⟨i.val - 1, by omega⟩ : Fin t).castSucc := rfl
        rw [dite_eq_right hi0', hprev, recBitsOfAgree_castSucc, recBitsOfAgree_castSucc]
        rw [dite_eq_right hi0] at hih
        exact hih
    · rw [recBitsOfAgree_last]
      cases t with
      | zero =>
        have h0 : (Fin.last 0).val = 0 := rfl
        rw [dite_eq_left h0, walkEnd]
        cases z (Fin.last 0) <;> rfl
      | succ t =>
        have hne : (Fin.last (t + 1)).val ≠ 0 := by simp
        rw [dite_eq_right hne]
        have hprev : (⟨(Fin.last (t + 1)).val - 1, by omega⟩ : Fin (t + 2)) =
            (Fin.last t).castSucc := Fin.ext (by simp)
        rw [hprev, recBitsOfAgree_castSucc, recBitsOfAgree_last]
        change (walkEnd (t + 1) (Fin.init z) ==
            if z (Fin.last (t + 1)) then walkEnd (t + 1) (Fin.init z)
            else !(walkEnd (t + 1) (Fin.init z))) =
          z (Fin.last (t + 1))
        cases z (Fin.last (t + 1)) <;> cases walkEnd (t + 1) (Fin.init z) <;> rfl

/-- Distinct agreement sequences produce distinct recorded outcome sequences. -/
theorem recBitsOfAgree_injective (t : ℕ) : Function.Injective (recBitsOfAgree t) := by
  intro z₁ z₂ h
  funext s
  rw [← beq_recBitsOfAgree_step t z₁ s, ← beq_recBitsOfAgree_step t z₂ s, h]

theorem walkEnd_eq_true_of_eq_zero {t : ℕ} (ht : t = 0) (z : Fin t → Bool) :
    walkEnd t z = true := by
  subst ht; rfl

theorem recBitsOfAgree_pred {t : ℕ} (ht : t ≠ 0) (z : Fin t → Bool) :
    recBitsOfAgree t z ⟨t - 1, by omega⟩ = walkEnd t z := by
  cases t with
  | zero => contradiction
  | succ t => exact recBitsOfAgree_last t z

private lemma sum_signed_walkEnd (p : ℝ) (t : ℕ) :
    ∑ z : Fin t → Bool,
        (if walkEnd t z then (1 : ℝ) else -1) * ∏ i : Fin t, bernProb p (z i) =
      (2 * p - 1) ^ t := by
  induction t with
  | zero => simp [walkEnd]
  | succ t ih =>
    rw [← (Fin.snocEquiv fun _ : Fin (t + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type, sum_comm]
    have hstep (z : Fin t → Bool) :
        ∑ b : Bool,
            (if walkEnd (t + 1) ((Fin.snocEquiv fun _ : Fin (t + 1) ↦ Bool) (b, z)) then (1 : ℝ)
              else -1) *
              ∏ i : Fin (t + 1),
                bernProb p ((Fin.snocEquiv fun _ : Fin (t + 1) ↦ Bool) (b, z) i) =
          ((if walkEnd t z then (1 : ℝ) else -1) * ∏ i : Fin t, bernProb p (z i)) *
            (2 * p - 1) := by
      simp only [Fin.snocEquiv_apply]
      rw [Fintype.sum_bool]
      simp only [walkEnd, Fin.snoc_last, Fin.init_snoc, Fin.prod_univ_castSucc, bernProb]
      cases walkEnd t z <;> simp <;> ring
    simp_rw [hstep, ← sum_mul, ih, pow_succ]

theorem sum_walkEnd_true_bernProb (p : ℝ) (R : ℕ) :
    ∑ z : Fin (2 * R) → Bool with walkEnd (2 * R) z = true,
        ∏ i : Fin (2 * R), bernProb p (z i) =
      (1 + (2 * p - 1) ^ (2 * R)) / 2 := by
  have htot : ∑ z : Fin (2 * R) → Bool, ∏ i : Fin (2 * R), bernProb p (z i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin (2 * R)) (b : Bool) ↦ bernProb p b)]
    simp only [sum_bernProb, prod_const_one]
  have hsign := sum_signed_walkEnd p (2 * R)
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin (2 * R) → Bool))
    (fun z ↦ walkEnd (2 * R) z = true) (fun z ↦ ∏ i, bernProb p (z i))
  have hsign_split :
      (∑ z : Fin (2 * R) → Bool,
        (if walkEnd (2 * R) z then (1 : ℝ) else -1) * ∏ i : Fin (2 * R), bernProb p (z i)) =
      (∑ z ∈ univ.filter (fun z ↦ walkEnd (2 * R) z = true), ∏ i, bernProb p (z i)) -
        (∑ z ∈ univ.filter (fun z ↦ ¬ walkEnd (2 * R) z = true), ∏ i, bernProb p (z i)) := by
    rw [sub_eq_add_neg, ← sum_filter_add_sum_filter_not (univ : Finset (Fin (2 * R) → Bool))
      (fun z ↦ walkEnd (2 * R) z = true)]
    congr 1
    · refine sum_congr rfl fun z hz ↦ ?_
      simp [(mem_filter.mp hz).2]
    · rw [← sum_neg_distrib]
      refine sum_congr rfl fun z hz ↦ ?_
      have hfalse : walkEnd (2 * R) z = false := Bool.eq_false_iff.mpr (mem_filter.mp hz).2
      simp [hfalse]
  linarith

/-- **Sharp Chernoff/exponential-moment bound for `2 * R` independent `Bernoulli(p)` trials**:
when `0 ≤ p ≤ 1 / 2`, at least `R` successes (and in particular strict majority `> R`) occur with
probability at most `(4 * p * (1 - p)) ^ R`. At `p = 1 / 3`, `4 * p * (1 - p) = 8 / 9`. -/
theorem mw_majority_tail_le {p : ℝ} (hp0 : 0 ≤ p) (hp12 : p ≤ 1 / 2) (R : ℕ) :
    ∑ z : Fin (2 * R) → Bool with R ≤ (univ.filter fun i ↦ z i = true).card,
        ∏ i, bernProb p (z i) ≤
      (4 * p * (1 - p)) ^ R := by
  by_cases hp_zero : p = 0
  · subst hp_zero
    cases R with
    | zero => simp [bernProb]
    | succ r =>
      have hzero :
          ∑ z : Fin (2 * (r + 1)) → Bool with
              r + 1 ≤ (univ.filter fun i ↦ z i = true).card,
              ∏ i, bernProb 0 (z i) = 0 := by
        refine sum_eq_zero fun z hz ↦ ?_
        have hpos : 0 < (univ.filter fun i ↦ z i = true).card := by
          have := (mem_filter.mp hz).2; omega
        obtain ⟨i, hi⟩ := card_pos.mp hpos
        exact prod_eq_zero (mem_univ i) (by simp [(mem_filter.mp hi).2, bernProb])
      rw [hzero]
      simp
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
    have h1p_pos : 0 < 1 - p := by linarith
    let θ : ℝ := Real.sqrt ((1 - p) / p)
    have hθ_ge : 1 ≤ θ := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((one_le_div hp_pos).mpr (by linarith))
    have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ_ge
    have hθ_inv : θ⁻¹ = Real.sqrt (p / (1 - p)) := by
      rw [← Real.sqrt_inv, inv_div]
    let wt (b : Bool) : ℝ := if b then θ else θ⁻¹
    have hwt_pos (b : Bool) : 0 < wt b := by cases b <;> dsimp [wt] <;> positivity
    have hterm (z : Fin (2 * R) → Bool)
        (hz : R ≤ (univ.filter fun i ↦ z i = true).card) :
        ∏ i, bernProb p (z i) ≤ ∏ i, bernProb p (z i) * wt (z i) := by
      have hcard_sum := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * R))))
        (fun i ↦ z i = true)
      simp only [card_univ, Fintype.card_fin] at hcard_sum
      set c₁ : ℕ := (univ.filter fun i : Fin (2 * R) ↦ z i = true).card
      set c₀ : ℕ := (univ.filter fun i : Fin (2 * R) ↦ ¬ z i = true).card
      have hprod_wt : 1 ≤ ∏ i : Fin (2 * R), wt (z i) := by
        have hsplit : ∏ i : Fin (2 * R), wt (z i) = θ ^ c₁ * (θ⁻¹) ^ c₀ := by
          rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin (2 * R) ↦ z i = true)]
          congr 1
          · rw [← prod_const (s := univ.filter fun i : Fin (2 * R) ↦ z i = true) θ]
            exact prod_congr rfl fun i hi ↦ by simp [wt, (mem_filter.mp hi).2]
          · rw [← prod_const (s := univ.filter fun i : Fin (2 * R) ↦ ¬ z i = true) θ⁻¹]
            exact prod_congr rfl fun i hi ↦ by simp [wt, (mem_filter.mp hi).2]
        rw [hsplit, show c₁ = (c₁ - c₀) + c₀ by omega, pow_add, mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hθ_pos.ne', one_pow, mul_one]
        exact one_le_pow₀ hθ_ge
      rw [prod_mul_distrib]
      exact le_mul_of_one_le_right
        (prod_nonneg fun i _ ↦ bernProb_nonneg hp0 (by linarith) (z i)) hprod_wt
    have hsum_le :
        (∑ z : Fin (2 * R) → Bool with R ≤ (univ.filter fun i ↦ z i = true).card,
            ∏ i, bernProb p (z i)) ≤
          ∑ z : Fin (2 * R) → Bool, ∏ i, bernProb p (z i) * wt (z i) := by
      refine (sum_le_sum fun z hz ↦ hterm z (mem_filter.mp hz).2).trans ?_
      refine sum_le_univ_sum_of_nonneg fun z ↦ ?_
      exact prod_nonneg fun i _ ↦
        mul_nonneg (bernProb_nonneg hp0 (by linarith) (z i)) (hwt_pos _).le
    have hprod_all :
        (∑ z : Fin (2 * R) → Bool, ∏ i, bernProb p (z i) * wt (z i)) =
          (4 * p * (1 - p)) ^ R := by
      rw [← Fintype.prod_sum (fun (_ : Fin (2 * R)) (b : Bool) ↦ bernProb p b * wt b)]
      have hsingle : (∑ b : Bool, bernProb p b * wt b) = 2 * Real.sqrt (p * (1 - p)) := by
        rw [Fintype.sum_bool]
        simp only [bernProb_true, bernProb_false, wt, ↓reduceIte, Bool.false_eq_true, hθ_inv]
        have hp_mul : p * Real.sqrt ((1 - p) / p) = Real.sqrt (p * (1 - p)) := by
          calc p * Real.sqrt ((1 - p) / p)
              = Real.sqrt (p ^ 2) * Real.sqrt ((1 - p) / p) := by rw [Real.sqrt_sq hp_pos.le]
            _ = Real.sqrt (p ^ 2 * ((1 - p) / p)) := (Real.sqrt_mul (sq_nonneg p) _).symm
            _ = Real.sqrt (p * (1 - p)) := by congr 1; field_simp
        have h1p_mul : (1 - p) * Real.sqrt (p / (1 - p)) = Real.sqrt (p * (1 - p)) := by
          calc (1 - p) * Real.sqrt (p / (1 - p))
              = Real.sqrt ((1 - p) ^ 2) * Real.sqrt (p / (1 - p)) := by
                  rw [Real.sqrt_sq h1p_pos.le]
            _ = Real.sqrt ((1 - p) ^ 2 * (p / (1 - p))) :=
                  (Real.sqrt_mul (sq_nonneg (1 - p)) _).symm
            _ = Real.sqrt (p * (1 - p)) := by congr 1; field_simp
        linarith
      simp only [prod_const, card_univ, Fintype.card_fin, hsingle, pow_mul, mul_pow,
        Real.sq_sqrt (mul_nonneg hp0 h1p_pos.le)]
      ring_nf
    exact hsum_le.trans hprod_all.le

/-- **General arbitrary-`R` binomial majority bounds** for `2 * R` independent `Bernoulli(p)`
trials:
* If `1 / 2 ≤ p`, strict majority holds with probability at least `1 - (4 * p * (1 - p)) ^ R`.
* If `p ≤ 1 / 2`, strict majority holds with probability at most `(4 * p * (1 - p)) ^ R`. -/
theorem mw_majority_probability_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : ℕ) :
    (1 / 2 ≤ p →
      1 - (4 * p * (1 - p)) ^ R ≤
        ∑ z : Fin (2 * R) → Bool with R < (univ.filter fun i ↦ z i = true).card,
          ∏ i, bernProb p (z i)) ∧
    (p ≤ 1 / 2 →
      ∑ z : Fin (2 * R) → Bool with R < (univ.filter fun i ↦ z i = true).card,
          ∏ i, bernProb p (z i) ≤
        (4 * p * (1 - p)) ^ R) := by
  refine ⟨fun hp_hi ↦ ?_, fun hp_lo ↦ ?_⟩
  · have htot : ∑ z : Fin (2 * R) → Bool, ∏ i : Fin (2 * R), bernProb p (z i) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin (2 * R)) (b : Bool) ↦ bernProb p b)]
      simp only [sum_bernProb, prod_const_one]
    have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin (2 * R) → Bool))
      (fun z ↦ R < (univ.filter fun i ↦ z i = true).card) (fun z ↦ ∏ i, bernProb p (z i))
    have htail :
        ∑ z : Fin (2 * R) → Bool with ¬ R < (univ.filter fun i ↦ z i = true).card,
            ∏ i, bernProb p (z i) ≤
          (4 * p * (1 - p)) ^ R := by
      let flip : (Fin (2 * R) → Bool) ≃ (Fin (2 * R) → Bool) :=
        { toFun := fun z i ↦ !(z i)
          invFun := fun z i ↦ !(z i)
          left_inv := fun z ↦ funext fun i ↦ by simp
          right_inv := fun z ↦ funext fun i ↦ by simp }
      have hbij :
          (∑ z : Fin (2 * R) → Bool with ¬ R < (univ.filter fun i ↦ z i = true).card,
              ∏ i, bernProb p (z i)) =
            ∑ z : Fin (2 * R) → Bool with R ≤ (univ.filter fun i ↦ z i = true).card,
              ∏ i, bernProb (1 - p) (z i) := by
        refine sum_bij (fun z _ ↦ flip z) ?_ (fun _ _ _ _ h ↦ flip.injective h) ?_ ?_
        · intro z hz
          have hle : (univ.filter fun i : Fin (2 * R) ↦ z i = true).card ≤ R :=
            Nat.le_of_not_lt (mem_filter.mp hz).2
          have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * R))))
            (fun i ↦ z i = true)
          simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at hsum
          have hflip : (univ.filter fun i ↦ flip z i = true) =
              univ.filter fun i ↦ z i = false := by ext i; simp [flip]
          exact mem_filter.mpr ⟨mem_univ _, by rw [hflip]; omega⟩
        · intro z hz
          have hge := (mem_filter.mp hz).2
          have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * R))))
            (fun i ↦ z i = true)
          simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at hsum
          have hflip : (univ.filter fun i ↦ flip z i = true) =
              univ.filter fun i ↦ z i = false := by ext i; simp [flip]
          refine ⟨flip z, mem_filter.mpr ⟨mem_univ _, ?_⟩, flip.apply_symm_apply z⟩
          simp only [not_lt]; rw [hflip]; omega
        · intro z _
          refine prod_congr rfl fun i _ ↦ ?_
          cases h : z i <;> simp [flip, bernProb, h]
      rw [hbij]
      exact (mw_majority_tail_le (p := 1 - p) (by linarith) (by linarith) R).trans_eq
        (by congr 1; ring)
    linarith
  · have hsub :
        (univ.filter fun z : Fin (2 * R) → Bool ↦ R < (univ.filter fun i ↦ z i = true).card) ⊆
          univ.filter fun z : Fin (2 * R) → Bool ↦ R ≤ (univ.filter fun i ↦ z i = true).card :=
      fun z hz ↦ mem_filter.mpr ⟨mem_univ z, (mem_filter.mp hz).2.le⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      prod_nonneg fun _ _ ↦ bernProb_nonneg hp0 hp1 _).trans (mw_majority_tail_le hp0 hp_lo R)

/-- **Arbitrary-`R` parity-walk and majority probability bounds** for witness-preserving
post-selected Marriott–Watrous amplification (`accEvent`: `maj(z) ∧ walkEnd (2 * R) z`):
1. If `1 / 2 ≤ p`, then `p * ((1 + (2 * p - 1) ^ (2 * R)) / 2 - (4 * p * (1 - p)) ^ R) ≤
     p * ∑ z ∈ accEvent, ∏ i, bernProb p (z i)`.
2. If `p ≤ 1 / 2`, then `p * ∑ z ∈ accEvent, ∏ i, bernProb p (z i) ≤ p * (4 * p * (1 - p)) ^ R`. -/
theorem mw_probability_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : ℕ) :
    let accEvent : Finset (Fin (2 * R) → Bool) :=
      univ.filter fun z ↦ R < (univ.filter fun i ↦ z i = true).card ∧ walkEnd (2 * R) z = true
    (1 / 2 ≤ p →
      p * ((1 + (2 * p - 1) ^ (2 * R)) / 2 - (4 * p * (1 - p)) ^ R) ≤
        p * ∑ z ∈ accEvent, ∏ i, bernProb p (z i)) ∧
    (p ≤ 1 / 2 →
      p * ∑ z ∈ accEvent, ∏ i, bernProb p (z i) ≤ p * (4 * p * (1 - p)) ^ R) := by
  intro accEvent
  have hq : ∀ b : Bool, 0 ≤ bernProb p b := bernProb_nonneg hp0 hp1
  have hmaj := mw_majority_probability_bounds hp0 hp1 R
  refine ⟨fun hp_hi ↦ ?_, fun hp_lo ↦ ?_⟩
  · have hwalk := sum_walkEnd_true_bernProb p R
    let walkSet := univ.filter fun z : Fin (2 * R) → Bool ↦ walkEnd (2 * R) z = true
    let minSet := univ.filter fun z : Fin (2 * R) → Bool ↦
      ¬ R < (univ.filter fun i ↦ z i = true).card
    have hwalk_split :
        (∑ z ∈ walkSet, ∏ i, bernProb p (z i)) ≤
          (∑ z ∈ accEvent, ∏ i, bernProb p (z i)) +
            (∑ z ∈ minSet, ∏ i, bernProb p (z i)) := by
      have hsub : walkSet ⊆ accEvent ∪ minSet := by
        intro z hz
        rw [mem_union]
        by_cases hm : R < (univ.filter fun i ↦ z i = true).card
        · exact Or.inl (mem_filter.mpr ⟨mem_univ z, hm, (mem_filter.mp hz).2⟩)
        · exact Or.inr (mem_filter.mpr ⟨mem_univ z, hm⟩)
      have hunion : (∑ z ∈ accEvent ∪ minSet, ∏ i, bernProb p (z i)) ≤
          (∑ z ∈ accEvent, ∏ i, bernProb p (z i)) + (∑ z ∈ minSet, ∏ i, bernProb p (z i)) := by
        have hinter_nonneg : 0 ≤ ∑ z ∈ accEvent ∩ minSet, ∏ i : Fin (2 * R), bernProb p (z i) :=
          sum_nonneg fun z _ ↦ prod_nonneg fun i _ ↦ hq (z i)
        rw [← sum_union_inter]
        linarith
      exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ prod_nonneg fun _ _ ↦ hq _).trans
        hunion
    have htot : ∑ z : Fin (2 * R) → Bool, ∏ i : Fin (2 * R), bernProb p (z i) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin (2 * R)) (b : Bool) ↦ bernProb p b)]
      simp only [sum_bernProb, prod_const_one]
    have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin (2 * R) → Bool))
      (fun z ↦ R < (univ.filter fun i ↦ z i = true).card) (fun z ↦ ∏ i, bernProb p (z i))
    have hmin_le : ∑ z ∈ minSet, ∏ i, bernProb p (z i) ≤ (4 * p * (1 - p)) ^ R := by
      have h1 := hmaj.1 hp_hi
      dsimp only [minSet]
      linarith
    exact mul_le_mul_of_nonneg_left (by linarith) hp0
  · have hsub : accEvent ⊆
        univ.filter fun z : Fin (2 * R) → Bool ↦ R < (univ.filter fun i ↦ z i = true).card :=
      fun z hz ↦ mem_filter.mpr ⟨mem_univ z, (mem_filter.mp hz).2.1⟩
    have hacc_le : ∑ z ∈ accEvent, ∏ i, bernProb p (z i) ≤ (4 * p * (1 - p)) ^ R :=
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ prod_nonneg fun _ _ ↦ hq _).trans
        (hmaj.2 hp_lo)
    exact mul_le_mul_of_nonneg_left hacc_le hp0

/-! ### 3. Coherent Jordan-walk rounds and majority postprocessing semantics -/

/-- Classical basis configuration on `W` qubits setting `y_0 = true`, `y_1, …, y_t` to `y`, and all
other wires to `false`. -/
def mwRecConfig (W m k t : ℕ) (y : Fin t → Bool) : Fin W → Bool :=
  fun q ↦
    if q.val = mwRecWire m k 0 then true
    else if h : mwRecBase m k + 1 ≤ q.val ∧ q.val < mwRecBase m k + 1 + t then
      y ⟨q.val - (mwRecBase m k + 1), by omega⟩
    else false

/-- `mwRecConfig` holds `true` on the initial record wire `y_0`. -/
theorem mwRecConfig_apply_recWire_zero {W m k t : ℕ} (y : Fin t → Bool)
    (h0 : mwRecWire m k 0 < W) :
    mwRecConfig W m k t y ⟨mwRecWire m k 0, h0⟩ = true := by
  simp [mwRecConfig]

/-- `mwRecConfig` holds `y s` on record wire `s + 1` when `s < t`, and `false` otherwise. -/
theorem mwRecConfig_apply_recWire_succ {W m k t s : ℕ} (y : Fin t → Bool)
    (hs : mwRecWire m k (s + 1) < W) :
    mwRecConfig W m k t y ⟨mwRecWire m k (s + 1), hs⟩ =
      if h : s < t then y ⟨s, h⟩ else false := by
  simp only [mwRecConfig, show mwRecWire m k (s + 1) ≠ mwRecWire m k 0 by unfold mwRecWire; omega,
    ↓reduceIte]
  by_cases h : s < t
  · have hrange : mwRecBase m k + 1 ≤ mwRecWire m k (s + 1) ∧
        mwRecWire m k (s + 1) < mwRecBase m k + 1 + t := by
      unfold mwRecWire; omega
    rw [dite_eq_left hrange, dite_eq_left h]
    congr 1; ext; dsimp only [mwRecWire]; omega
  · have hnot : ¬ (mwRecBase m k + 1 ≤ mwRecWire m k (s + 1) ∧
        mwRecWire m k (s + 1) < mwRecBase m k + 1 + t) := by
      unfold mwRecWire; omega
    rw [dite_eq_right hnot, dite_eq_right h]

theorem mwRecConfig_update_succ {W m k R t : ℕ} (hW : mwPostBase m k R ≤ W) (ht : t + 1 ≤ 2 * R + 1)
    (y : Fin t → Bool) (b : Bool) :
    (if b then
        Function.update (mwRecConfig W m k t y)
          ⟨mwRecWire m k (t + 1), (mwRecWire_lt_mwPostBase ht).trans_le hW⟩
          true
      else mwRecConfig W m k t y) =
      mwRecConfig W m k (t + 1) (Fin.snoc (α := fun _ ↦ Bool) y b) := by
  funext q
  have hr_lt : mwRecWire m k (t + 1) < W := (mwRecWire_lt_mwPostBase ht).trans_le hW
  by_cases hq : q.val = mwRecWire m k (t + 1)
  · have hq_fin : q = ⟨mwRecWire m k (t + 1), hr_lt⟩ := Fin.ext hq
    subst hq_fin
    have hne0 : mwRecWire m k (t + 1) ≠ mwRecWire m k 0 := by unfold mwRecWire; omega
    have hrange : mwRecBase m k + 1 ≤ mwRecWire m k (t + 1) ∧
        mwRecWire m k (t + 1) < mwRecBase m k + 1 + (t + 1) := by
      unfold mwRecWire; omega
    have hnot_old : ¬ (mwRecWire m k (t + 1) < mwRecBase m k + 1 + t) := by
      unfold mwRecWire; omega
    have hidx : (⟨mwRecWire m k (t + 1) - (mwRecBase m k + 1), by omega⟩ : Fin (t + 1)) =
        Fin.last t := Fin.ext (by unfold mwRecWire; simp; omega)
    cases b
    · simp [mwRecConfig, hne0, hnot_old, hrange, hidx]
    · simp [mwRecConfig, hne0, hrange, hidx]
  · have hq_ne : q ≠ ⟨mwRecWire m k (t + 1), hr_lt⟩ := fun h ↦ hq (congrArg Fin.val h)
    have hupd :
        (if b then Function.update (mwRecConfig W m k t y) ⟨mwRecWire m k (t + 1), hr_lt⟩ true
        else mwRecConfig W m k t y) q = mwRecConfig W m k t y q := by
      cases b <;> simp [hq_ne]
    rw [hupd]
    simp only [mwRecConfig]
    by_cases h0 : q.val = mwRecWire m k 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : mwRecBase m k + 1 ≤ q.val ∧ q.val < mwRecBase m k + 1 + t
      · have h2 : mwRecBase m k + 1 ≤ q.val ∧ q.val < mwRecBase m k + 1 + (t + 1) :=
          ⟨h1.1, by omega⟩
        rw [dite_eq_left h1, dite_eq_left h2]
        have hcast : (⟨q.val - (mwRecBase m k + 1), by omega⟩ : Fin (t + 1)) =
            (⟨q.val - (mwRecBase m k + 1), by omega⟩ : Fin t).castSucc := rfl
        rw [hcast, Fin.snoc_castSucc]
      · have h2 : ¬ (mwRecBase m k + 1 ≤ q.val ∧ q.val < mwRecBase m k + 1 + (t + 1)) := by
          intro h2
          apply h1
          refine ⟨h2.1, ?_⟩
          unfold mwRecWire at hq
          omega
        rw [dite_eq_right h1, dite_eq_right h2]

/-- **Coherent `j`-round Jordan-walk state decomposition**: after initializing `y_0 = true` and
executing `j ≤ R` Marriott–Watrous rounds on a unit eigenvector `ψ` of `acceptOpOfCodes` with
eigenvalue `p`, the `W`-qubit state (`mwPostBase m k R ≤ W`) is an orthogonal sum over agreement
sequences `z : Fin (2 * j) → Bool` on configurations `mwRecConfig W m k (2 * j) (recBitsOfAgree z)`,
with workspace component `(γ z : ℂ) • (if walkEnd (2 * j) z then v₁ else w₀)` of squared norm
`∏ i, bernProb p (z i)`. -/
theorem mw_rounds_state {W m k R : ℕ} (hW : mwPostBase m k R ≤ W) (hk : 0 < k)
    (adv : Fin (m + k)) {gsA : List GateCode} (hgsA : ∀ g ∈ gsA, WellFormed (m + k) g)
    {ψ : Qubits m} (hψ : ‖ψ‖ = 1) {p : ℝ}
    (heig : acceptOpOfCodes m k adv gsA ψ = (p : ℂ) • ψ) :
    let hwA0 : 0 + (m + k) ≤ W := by have := workspace_le_mwPostBase m k R; omega
    let U := Circuit.eval (Circuit.ofCodes (m + k) gsA)
    let Urev := Circuit.eval (Circuit.ofCodes (m + k) gsA.reverse)
    let P₁ := projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true)
    let Pnon := projOutcomes (fun y ↦ ¬ AgreeOff (witEmb m k) y (zeroBasis (m + k)))
    let v₁ := initEmb m k ψ
    let w₀ := Pnon (Urev (P₁ (U v₁)))
    ∀ j ≤ R,
      ∃ γ : (Fin (2 * j) → Bool) → ℝ,
        Circuit.eval
          (Circuit.ofCodes W
            ([(false, mwRecWire m k 0, [])] ++
              ((List.range j).flatMap fun r ↦ mwRoundCodes m k adv.val r gsA)))
          (embedState (blockEmb 0 hwA0) (zeroBasis W) v₁) =
          (∑ z : Fin (2 * j) → Bool,
            embedState (blockEmb 0 hwA0) (mwRecConfig W m k (2 * j) (recBitsOfAgree (2 * j) z))
              ((γ z : ℂ) • (if walkEnd (2 * j) z then v₁ else w₀))) ∧
        ∀ z : Fin (2 * j) → Bool,
          ‖(γ z : ℂ) • (if walkEnd (2 * j) z then v₁ else w₀)‖ ^ 2 =
            ∏ i : Fin (2 * j), bernProb p (z i) := by
  intro hwA0 U Urev P₁ Pnon v₁ w₀ j hj
  have hwA : m + k ≤ W := (workspace_le_mwPostBase m k R).trans hW
  let P₀ := projOutcomes (fun y : Fin (m + k) → Bool ↦ ¬ (y adv = true))
  let Pinit := projOutcomes (fun y ↦ AgreeOff (witEmb m k) y (zeroBasis (m + k)))
  obtain ⟨hp0, hp1, hv₁_sq, _, hw₀_sq, hj1, hj2, hj3, hj4, hj5, hj6, hj7, hj8⟩ :=
    jordan_round_identities adv hgsA hψ heig
  change ‖v₁‖ ^ 2 = 1 at hv₁_sq
  change ‖w₀‖ ^ 2 = p * (1 - p) at hw₀_sq
  change Pinit (Urev (P₁ (U v₁))) = (p : ℂ) • v₁ at hj1
  change Pnon (Urev (P₁ (U v₁))) = w₀ at hj2
  change Pinit (Urev (P₀ (U v₁))) = ((1 - p : ℝ) : ℂ) • v₁ at hj3
  change Pnon (Urev (P₀ (U v₁))) = (-1 : ℂ) • w₀ at hj4
  change Pinit (Urev (P₁ (U w₀))) = ((p * (1 - p) : ℝ) : ℂ) • v₁ at hj5
  change Pnon (Urev (P₁ (U w₀))) = ((1 - p : ℝ) : ℂ) • w₀ at hj6
  change Pinit (Urev (P₀ (U w₀))) = (-(p * (1 - p) : ℝ) : ℂ) • v₁ at hj7
  change Pnon (Urev (P₀ (U w₀))) = (p : ℂ) • w₀ at hj8
  induction j with
  | zero =>
    refine ⟨fun _ ↦ 1, ?_, fun z ↦ ?_⟩
    · have hr0 : mwRecWire m k 0 < W := (mwRecWire_lt_mwPostBase (by omega)).trans_le hW
      have hcl0 : IsClassical W [(false, mwRecWire m k 0, [])] := by
        simp [IsClassical, WellFormed, hr0]
      have : Subsingleton (Fin (2 * 0) → Bool) := ⟨fun a b ↦ funext fun i ↦ Fin.elim0 i⟩
      simp only [List.range_zero, List.flatMap_nil, List.append_nil]
      rw [Fintype.sum_subsingleton _ default]
      simp only [walkEnd, ↓reduceIte, Complex.ofReal_one, one_smul]
      refine Circuit.eval_ofCodes_embedState hcl0 _ _ _ _ (fun x ↦ ?_) v₁
      refine funext_readBit fun c ↦ ?_
      rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
      simp only [target_mk, hr0, and_true, controls_mk, List.all_nil, Bool.and_true]
      by_cases hc0 : c = mwRecWire m k 0
      · subst hc0
        have hge : m + k ≤ mwRecWire m k 0 := by unfold mwRecWire mwRecBase; omega
        rw [readBit_glue_of_forall_ne _ _ _ (fun i hi ↦ by simp at hi; omega),
          readBit_glue_of_forall_ne _ _ _ (fun i hi ↦ by simp at hi; omega),
          readBit_of_lt _ hr0, readBit_of_lt _ hr0]
        simp [mwRecConfig]
      · simp only [hc0, decide_false, Bool.xor_false]
        by_cases hcw : c < m + k
        · rw [readBit_of_lt _ (hcw.trans_le hwA), readBit_of_lt _ (hcw.trans_le hwA)]
          have : (⟨c, hcw.trans_le hwA⟩ : Fin W) = blockEmb 0 hwA0 ⟨c, hcw⟩ := Fin.ext (by simp)
          rw [this, glue_apply_emb, glue_apply_emb]
        · rw [readBit_glue_of_forall_ne _ _ _ (fun i hi ↦ by simp at hi; omega),
            readBit_glue_of_forall_ne _ _ _ (fun i hi ↦ by simp at hi; omega)]
          by_cases hcW : c < W
          · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW]
            simp [mwRecConfig, hc0]
          · rw [readBit_of_le _ (not_lt.mp hcW), readBit_of_le _ (not_lt.mp hcW)]
    · change ‖((1 : ℝ) : ℂ) • v₁‖ ^ 2 = ∏ i : Fin 0, bernProb p (z i)
      simp only [Complex.ofReal_one, one_smul, hv₁_sq, univ_eq_empty, prod_empty]
  | succ j ih =>
    obtain ⟨γ, hstate, hnorm⟩ := ih (by omega)
    let stepCoeff (yprev z₁ z₂ : Bool) : ℝ :=
      match yprev, z₁, z₂ with
      | true, true, true => p
      | true, true, false => 1
      | true, false, false => 1 - p
      | true, false, true => -1
      | false, false, true => p * (1 - p)
      | false, false, false => 1 - p
      | false, true, false => -(p * (1 - p))
      | false, true, true => p
    let γ' (z : Fin (2 * (j + 1)) → Bool) : ℝ :=
      let z₀ : Fin (2 * j) → Bool := fun i ↦ z ⟨i.val, by omega⟩
      let z₁ : Bool := z ⟨2 * j, by omega⟩
      let z₂ : Bool := z ⟨2 * j + 1, by omega⟩
      γ z₀ * stepCoeff (walkEnd (2 * j) z₀) z₁ z₂
    refine ⟨γ', ?_, fun z ↦ ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc,
        Circuit.ofCodes_append, Circuit.eval_append, hstate, map_sum]
      have hr1_lt : mwRecWire m k (2 * j + 1) < W :=
        (mwRecWire_lt_mwPostBase (by omega)).trans_le hW
      have hr2_lt : mwRecWire m k (2 * j + 2) < W :=
        (mwRecWire_lt_mwPostBase (by omega)).trans_le hW
      have hbranch (z₀ : Fin (2 * j) → Bool) :
          Circuit.eval (Circuit.ofCodes W (mwRoundCodes m k adv.val j gsA))
            (embedState (blockEmb 0 hwA0) (mwRecConfig W m k (2 * j) (recBitsOfAgree (2 * j) z₀))
              ((γ z₀ : ℂ) • (if walkEnd (2 * j) z₀ then v₁ else w₀))) =
          ∑ z₁ : Bool, ∑ z₂ : Bool,
            let z1 : Fin (2 * j + 1) → Bool := Fin.snoc (α := fun _ ↦ Bool) z₀ z₁
            let z2 : Fin (2 * j + 2) → Bool := Fin.snoc (α := fun _ ↦ Bool) z1 z₂
            embedState (blockEmb 0 hwA0)
              (mwRecConfig W m k (2 * j + 2) (recBitsOfAgree (2 * j + 2) z2))
              (((γ z₀ * stepCoeff (walkEnd (2 * j) z₀) z₁ z₂ : ℝ) : ℂ) •
                (if walkEnd (2 * j + 2) z2 then v₁ else w₀)) := by
        set aux₀ := mwRecConfig W m k (2 * j) (recBitsOfAgree (2 * j) z₀)
        set φ₀ := (γ z₀ : ℂ) • (if walkEnd (2 * j) z₀ then v₁ else w₀)
        have haux₀_r1 : aux₀ ⟨mwRecWire m k (2 * j + 1), hr1_lt⟩ = false := by
          simp only [aux₀, mwRecConfig, show mwRecWire m k (2 * j + 1) ≠ mwRecWire m k 0 by
            unfold mwRecWire; omega, ↓reduceIte]
          rw [dite_eq_right (by unfold mwRecWire; omega)]
        rw [mwRoundCodes, Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.ofCodes_append,
          Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
          eval_workspace_ofCodes hwA hgsA aux₀ φ₀,
          eval_cnot_from_workspace hwA adv (by unfold mwRecWire mwRecBase; omega) hr1_lt aux₀
            haux₀_r1 (U φ₀)]
        have hupd1 (b₁ : Bool) :
            (if b₁ then Function.update aux₀ ⟨mwRecWire m k (2 * j + 1), hr1_lt⟩ true else aux₀) =
              mwRecConfig W m k (2 * j + 1)
                (Fin.snoc (α := fun _ ↦ Bool) (recBitsOfAgree (2 * j) z₀) b₁) :=
          mwRecConfig_update_succ hW (by omega) _ b₁
        have h1_true := hupd1 true
        have h1_false := hupd1 false
        simp only [↓reduceIte, Bool.false_eq_true] at h1_true h1_false
        rw [h1_true, h1_false, map_add, map_add,
          eval_workspace_ofCodes hwA (fun g hg ↦ hgsA g (List.mem_reverse.mp hg)),
          eval_workspace_ofCodes hwA (fun g hg ↦ hgsA g (List.mem_reverse.mp hg)),
          eval_ancillaZeroCheck_embedState hk (by unfold mwScratchBase; omega)
            (by unfold mwScratchBase mwRecWire mwRecBase; omega) hr2_lt _
            (fun i hi ↦ by
              simp only [mwRecConfig, show mwScratchBase m k + i ≠ mwRecWire m k 0 by
                unfold mwScratchBase mwRecWire mwRecBase; omega, ↓reduceIte]
              rw [dite_eq_right (by unfold mwScratchBase mwRecBase; omega)])
            (by
              simp only [mwRecConfig, show mwRecWire m k (2 * j + 2) ≠ mwRecWire m k 0 by
                unfold mwRecWire; omega, ↓reduceIte]
              rw [dite_eq_right (by unfold mwRecWire; omega)]),
          eval_ancillaZeroCheck_embedState hk (by unfold mwScratchBase; omega)
            (by unfold mwScratchBase mwRecWire mwRecBase; omega) hr2_lt _
            (fun i hi ↦ by
              simp only [mwRecConfig, show mwScratchBase m k + i ≠ mwRecWire m k 0 by
                unfold mwScratchBase mwRecWire mwRecBase; omega, ↓reduceIte]
              rw [dite_eq_right (by unfold mwScratchBase mwRecBase; omega)])
            (by
              simp only [mwRecConfig, show mwRecWire m k (2 * j + 2) ≠ mwRecWire m k 0 by
                unfold mwRecWire; omega, ↓reduceIte]
              rw [dite_eq_right (by unfold mwRecWire; omega)])]
        have h2_tt := mwRecConfig_update_succ hW (by omega)
          (Fin.snoc (α := fun _ ↦ Bool) (recBitsOfAgree (2 * j) z₀) true) true
        have h2_tf := mwRecConfig_update_succ hW (by omega)
          (Fin.snoc (α := fun _ ↦ Bool) (recBitsOfAgree (2 * j) z₀) true) false
        have h2_ft := mwRecConfig_update_succ hW (by omega)
          (Fin.snoc (α := fun _ ↦ Bool) (recBitsOfAgree (2 * j) z₀) false) true
        have h2_ff := mwRecConfig_update_succ hW (by omega)
          (Fin.snoc (α := fun _ ↦ Bool) (recBitsOfAgree (2 * j) z₀) false) false
        simp only [↓reduceIte, Bool.false_eq_true] at h2_tt h2_tf h2_ft h2_ff
        rw [h2_tt, h2_tf, h2_ft, h2_ff]
        simp only [Fintype.sum_bool]
        let mkL (b₁ b₂ : Bool) (v : Qubits (m + k)) :=
          embedState (blockEmb 0 hwA0)
            (mwRecConfig W m k (2 * j + 2)
              (Fin.snoc (α := fun _ ↦ Bool)
                (Fin.snoc (α := fun _ ↦ Bool) (recBitsOfAgree (2 * j) z₀) b₁) b₂)) v
        let mkR (z₁ z₂ : Bool) :=
          let z2 := Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) z₀ z₁) z₂
          embedState (blockEmb 0 hwA0)
            (mwRecConfig W m k (2 * j + 2) (recBitsOfAgree (2 * j + 2) z2))
            (((γ z₀ * stepCoeff (walkEnd (2 * j) z₀) z₁ z₂ : ℝ) : ℂ) •
              (if walkEnd (2 * j + 2) z2 then v₁ else w₀))
        change (mkL true true (Pinit (Urev (P₁ (U φ₀)))) +
            mkL true false (Pnon (Urev (P₁ (U φ₀))))) +
          (mkL false true (Pinit (Urev (P₀ (U φ₀)))) +
            mkL false false (Pnon (Urev (P₀ (U φ₀))))) = _
        cases hw : walkEnd (2 * j) z₀
        · have hφ : φ₀ = (γ z₀ : ℂ) • w₀ := by simp [φ₀, hw]
          have hstep_w (z₁ z₂ : Bool) :
              stepCoeff (walkEnd (2 * j) z₀) z₁ z₂ = stepCoeff false z₁ z₂ := by rw [hw]
          rw [hφ]
          have eq1 : mkL true true (Pinit (Urev (P₁ (U ((γ z₀ : ℂ) • w₀))))) = mkR false true := by
            dsimp only [mkL, mkR]; rw [hstep_w]
            rw [show recBitsOfAgree (2 * j + 2) _ = _ by simp [recBitsOfAgree, walkEnd, hw]; rfl,
              show walkEnd (2 * j + 2) _ = true by simp [walkEnd, hw]]
            simp only [↓reduceIte]; congr 1
            simp_rw [map_smul, hj5, smul_smul]; dsimp only [stepCoeff]; congr 1; push_cast; ring
          have eq2 :
              mkL true false (Pnon (Urev (P₁ (U ((γ z₀ : ℂ) • w₀))))) = mkR false false := by
            dsimp only [mkL, mkR]; rw [hstep_w]
            rw [show recBitsOfAgree (2 * j + 2) _ = _ by simp [recBitsOfAgree, walkEnd, hw]; rfl,
              show walkEnd (2 * j + 2) _ = false by simp [walkEnd, hw]]
            simp only [Bool.false_eq_true, ↓reduceIte]; congr 1
            simp_rw [map_smul, hj6, smul_smul]; dsimp only [stepCoeff]; congr 1; push_cast; ring
          have eq3 :
              mkL false true (Pinit (Urev (P₀ (U ((γ z₀ : ℂ) • w₀))))) = mkR true false := by
            dsimp only [mkL, mkR]; rw [hstep_w]
            rw [show recBitsOfAgree (2 * j + 2) _ = _ by simp [recBitsOfAgree, walkEnd, hw]; rfl,
              show walkEnd (2 * j + 2) _ = true by simp [walkEnd, hw]]
            simp only [↓reduceIte]; congr 1
            simp_rw [map_smul, hj7, smul_smul]; dsimp only [stepCoeff]; congr 1; push_cast; ring
          have eq4 :
              mkL false false (Pnon (Urev (P₀ (U ((γ z₀ : ℂ) • w₀))))) = mkR true true := by
            dsimp only [mkL, mkR]; rw [hstep_w]
            rw [show recBitsOfAgree (2 * j + 2) _ = _ by simp [recBitsOfAgree, walkEnd, hw]; rfl,
              show walkEnd (2 * j + 2) _ = false by simp [walkEnd, hw]]
            simp only [Bool.false_eq_true, ↓reduceIte]; congr 1
            simp_rw [map_smul, hj8, smul_smul]; dsimp only [stepCoeff]; congr 1; push_cast; ring
          dsimp only [mkL, mkR] at eq1 eq2 eq3 eq4 ⊢
          rw [eq1, eq2, eq3, eq4]; simp only [hw]; abel
        · have hφ : φ₀ = (γ z₀ : ℂ) • v₁ := by simp [φ₀, hw]
          have hstep_w (z₁ z₂ : Bool) :
              stepCoeff (walkEnd (2 * j) z₀) z₁ z₂ = stepCoeff true z₁ z₂ := by rw [hw]
          rw [hφ]
          have eq1 : mkL true true (Pinit (Urev (P₁ (U ((γ z₀ : ℂ) • v₁))))) = mkR true true := by
            dsimp only [mkL, mkR]; rw [hstep_w]
            rw [show recBitsOfAgree (2 * j + 2) _ = _ by simp [recBitsOfAgree, walkEnd, hw]; rfl,
              show walkEnd (2 * j + 2) _ = true by simp [walkEnd, hw]]
            simp only [↓reduceIte]; congr 1
            simp_rw [map_smul, hj1, smul_smul]; dsimp only [stepCoeff]; congr 1; push_cast; ring
          have eq2 :
              mkL true false (Pnon (Urev (P₁ (U ((γ z₀ : ℂ) • v₁))))) = mkR true false := by
            dsimp only [mkL, mkR]; rw [hstep_w]
            rw [show recBitsOfAgree (2 * j + 2) _ = _ by simp [recBitsOfAgree, walkEnd, hw]; rfl,
              show walkEnd (2 * j + 2) _ = false by simp [walkEnd, hw]]
            simp only [Bool.false_eq_true, ↓reduceIte]; congr 1
            simp_rw [map_smul, hj2]; dsimp only [stepCoeff]; congr 1; push_cast; ring
          have eq3 :
              mkL false true (Pinit (Urev (P₀ (U ((γ z₀ : ℂ) • v₁))))) = mkR false false := by
            dsimp only [mkL, mkR]; rw [hstep_w]
            rw [show recBitsOfAgree (2 * j + 2) _ = _ by simp [recBitsOfAgree, walkEnd, hw]; rfl,
              show walkEnd (2 * j + 2) _ = true by simp [walkEnd, hw]]
            simp only [↓reduceIte]; congr 1
            simp_rw [map_smul, hj3, smul_smul]; dsimp only [stepCoeff]; congr 1; push_cast; ring
          have eq4 :
              mkL false false (Pnon (Urev (P₀ (U ((γ z₀ : ℂ) • v₁))))) = mkR false true := by
            dsimp only [mkL, mkR]; rw [hstep_w]
            rw [show recBitsOfAgree (2 * j + 2) _ = _ by simp [recBitsOfAgree, walkEnd, hw]; rfl,
              show walkEnd (2 * j + 2) _ = false by simp [walkEnd, hw]]
            simp only [Bool.false_eq_true, ↓reduceIte]; congr 1
            simp_rw [map_smul, hj4, smul_smul]; dsimp only [stepCoeff]; congr 1; push_cast; ring
          dsimp only [mkL, mkR] at eq1 eq2 eq3 eq4 ⊢
          rw [eq1, eq2, eq3, eq4]; simp only [hw]; abel
      simp_rw [hbranch]
      conv_rhs =>
        change ∑ z : Fin (2 * j + 2) → Bool,
          embedState (blockEmb 0 hwA0)
            (mwRecConfig W m k (2 * j + 2) (recBitsOfAgree (2 * j + 2) z))
            ((γ' z : ℂ) • (if walkEnd (2 * j + 2) z then v₁ else w₀))
        rw [← (Fin.snocEquiv fun _ : Fin (2 * j + 2) ↦ Bool).sum_comp, Fintype.sum_prod_type,
          sum_comm,
          ← (Fin.snocEquiv fun _ : Fin (2 * j + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type,
          sum_comm]
      refine sum_congr rfl fun z₀ _ ↦ sum_congr rfl fun z₁ _ ↦ sum_congr rfl fun z₂ _ ↦ ?_
      have hsnoc_eq :
          (Fin.snocEquiv fun _ : Fin (2 * j + 2) ↦ Bool)
            (z₂, (Fin.snocEquiv fun _ : Fin (2 * j + 1) ↦ Bool) (z₁, z₀)) =
          Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) z₀ z₁) z₂ := rfl
      have hγ'_apply :
          γ' (Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) z₀ z₁) z₂) =
            γ z₀ * stepCoeff (walkEnd (2 * j) z₀) z₁ z₂ := by
        dsimp only [γ']
        have hz₀_eq : (fun i : Fin (2 * j) ↦
            Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) z₀ z₁) z₂
              ⟨i.val, by omega⟩) = z₀ := by
          funext i
          change Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) z₀ z₁) z₂
            i.castSucc.castSucc = z₀ i
          simp
        have hz₁_eq :
            Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) z₀ z₁) z₂
              ⟨2 * j, by omega⟩ = z₁ := by
          change Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) z₀ z₁) z₂
            (Fin.last (2 * j)).castSucc = z₁
          simp
        have hz₂_eq :
            Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) z₀ z₁) z₂
              ⟨2 * j + 1, by omega⟩ = z₂ := by
          change Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) z₀ z₁) z₂
            (Fin.last (2 * j + 1)) = z₂
          simp
        rw [hz₀_eq, hz₁_eq, hz₂_eq]
      rw [hsnoc_eq, hγ'_apply]
    · let z' : Fin (2 * j + 2) → Bool := z
      let z₀ : Fin (2 * j) → Bool := Fin.init (Fin.init z')
      let z₁ : Bool := (Fin.init z') (Fin.last (2 * j))
      let z₂ : Bool := z' (Fin.last (2 * j + 1))
      have hz_snoc : z' =
          Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) z₀ z₁) z₂ := by
        simp [z₀, z₁, z₂, Fin.snoc_init_self]
      have hnorm0 := hnorm z₀
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at hnorm0
      change ‖(γ' z : ℂ) • (if walkEnd (2 * j + 2) z' then v₁ else w₀)‖ ^ 2 =
        ∏ i : Fin (2 * j + 2), bernProb p (z' i)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hprod_split : (∏ i : Fin (2 * j + 2), bernProb p (z' i)) =
          (∏ i : Fin (2 * j), bernProb p (z₀ i)) * bernProb p z₁ * bernProb p z₂ := by
        conv_lhs => rw [hz_snoc]
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        simp [mul_assoc]
      have hγ'_eq : γ' z = γ z₀ * stepCoeff (walkEnd (2 * j) z₀) z₁ z₂ := rfl
      rw [hprod_split, hγ'_eq, hz_snoc]
      cases hw : walkEnd (2 * j) z₀ <;> cases z₁ <;> cases z₂
      all_goals
        simp only [hw, Bool.false_eq_true, ↓reduceIte] at hnorm0
        try rw [hv₁_sq] at hnorm0
        try rw [hw₀_sq] at hnorm0
        rw [← hnorm0]
        simp only [walkEnd, Fin.snoc_last, Fin.init_snoc, hw, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, stepCoeff, bernProb]
        try rw [hv₁_sq]
        try rw [hw₀_sq]
        ring

/-- Exact classical semantics of `mwMajPostCodes` on any register width `W ≥ mwPostBase m k R`. -/
theorem readBit_classicalRun_mwMajPostCodes {W m k R : ℕ} (hW : mwPostBase m k R ≤ W)
    (z : Fin (2 * R) → Bool) (bLast : Bool) :
    let yFull := Fin.snoc (α := fun _ ↦ Bool) (recBitsOfAgree (2 * R) z) bLast
    let aux := mwRecConfig W m k (2 * R + 1) yFull
    let aux₂ := classicalRun (mwMajPostCodes m k R) aux
    readBit aux₂ (mwMajWire m k R) =
      decide (R < (univ.filter fun i : Fin (2 * R) ↦ z i = true).card) ∧
    (∀ t ≤ 2 * R + 1, readBit aux₂ (mwRecWire m k t) = readBit aux (mwRecWire m k t)) ∧
    (∀ p, mwPostBase m k R ≤ p → readBit aux₂ p = false) := by
  intro yFull aux aux₂
  let agreeStage := (List.range (2 * R)).flatMap fun t ↦
    [(false, mwAgreeWire m k R t, [mwRecWire m k t]),
      (false, mwAgreeWire m k R t, [mwRecWire m k (t + 1)]),
      (false, mwAgreeWire m k R t, [])]
  have hagree_cl : IsClassical W agreeStage := by
    have := isClassical_mono_width hW (isClassical_mwMajPostCodes (m := m) (k := k) (R := R))
    rw [mwMajPostCodes, IsClassical.append] at this
    exact this.1
  have hagree_read : ∀ g ∈ agreeStage, ∀ g' ∈ agreeStage, g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    simp only [agreeStage, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hg hg'
    obtain ⟨t, ht, rfl | rfl | rfl⟩ := hg <;> obtain ⟨t', ht', rfl | rfl | rfl⟩ := hg' <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, mwAgreeWire, mwAgreeBase, mwRecWire,
        mwRecBase] <;>
      first | trivial | omega
  let aux₁ := classicalRun agreeStage aux
  have haux_rec (t : ℕ) (ht : t ≤ 2 * R + 1) :
      readBit aux (mwRecWire m k t) =
        if _ : t = 0 then true else yFull ⟨t - 1, by omega⟩ := by
    rw [readBit_of_lt _ ((mwRecWire_lt_mwPostBase ht).trans_le hW)]
    by_cases ht0 : t = 0
    · subst ht0; simp [aux, mwRecConfig]
    · simp only [ht0, ↓reduceDIte, aux, mwRecConfig,
        show mwRecWire m k t ≠ mwRecWire m k 0 by unfold mwRecWire; omega, ↓reduceIte,
        dite_eq_left (show mwRecBase m k + 1 ≤ mwRecWire m k t ∧
          mwRecWire m k t < mwRecBase m k + 1 + (2 * R + 1) by unfold mwRecWire; omega)]
      congr 1; ext; dsimp only [mwRecWire]; omega
  have haux₁_agree (t : ℕ) (ht : t < 2 * R) :
      readBit aux₁ (mwAgreeWire m k R t) = z ⟨t, ht⟩ := by
    have hw_lt : mwAgreeWire m k R t < W := by
      dsimp only [mwAgreeWire, mwPostBase, mwCounterBase, mwAgreeBase, mwRecBase] at hW ⊢
      omega
    have hinit : readBit aux (mwAgreeWire m k R t) = false := by
      rw [readBit_of_lt _ hw_lt]
      simp only [aux, mwRecConfig, show mwAgreeWire m k R t ≠ mwRecWire m k 0 by
        unfold mwAgreeWire mwAgreeBase mwRecWire; omega, ↓reduceIte]
      rw [dite_eq_right (by unfold mwAgreeWire mwAgreeBase; omega)]
    have hfold : readBit aux₁ (mwAgreeWire m k R t) =
        (List.range (2 * R)).foldl (fun b s ↦
          b ^^ ((decide (mwAgreeWire m k R t = mwAgreeWire m k R s) &&
              readBit aux (mwRecWire m k s)) ^^
            (decide (mwAgreeWire m k R t = mwAgreeWire m k R s) &&
              readBit aux (mwRecWire m k (s + 1))) ^^
            decide (mwAgreeWire m k R t = mwAgreeWire m k R s))) false := by
      dsimp only [aux₁, agreeStage]
      rw [readBit_classicalRun_of_forall_notMem hagree_cl hagree_read, hinit,
        List.foldl_flatMap]
      refine List.foldl_ext _ _ _ fun b s _ ↦ ?_
      simp only [List.foldl_cons, List.foldl_nil, target_mk, controls_mk,
        List.all_cons, List.all_nil, Bool.and_true]
      cases decide (mwAgreeWire m k R t = mwAgreeWire m k R s) <;> simp
    rw [hfold, foldl_xor_range (2 * R) t _ false
      (fun s _ hne ↦ by
        have : mwAgreeWire m k R t ≠ mwAgreeWire m k R s := by unfold mwAgreeWire; omega
        simp [this])]
    simp only [ht, decide_true, Bool.true_and, Bool.false_xor]
    rw [haux_rec t (by omega), haux_rec (t + 1) (by omega)]
    have hy1 : yFull ⟨t + 1 - 1, by omega⟩ = recBitsOfAgree (2 * R) z ⟨t, ht⟩ := by
      have hidx : (⟨t + 1 - 1, by omega⟩ : Fin (2 * R + 1)) = (⟨t, ht⟩ : Fin (2 * R)).castSucc :=
        Fin.ext (by simp)
      exact (congrArg yFull hidx).trans (Fin.snoc_castSucc _ _ _)
    simp only [Nat.succ_ne_zero, ↓reduceDIte, hy1]
    have hstep := beq_recBitsOfAgree_step (2 * R) z ⟨t, ht⟩
    rw [← hstep]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [↓reduceDIte]
      cases recBitsOfAgree (2 * R) z ⟨0, ht⟩ <;> rfl
    · have hy0 : yFull ⟨t - 1, by omega⟩ = recBitsOfAgree (2 * R) z ⟨t - 1, by omega⟩ := by
        have hidx : (⟨t - 1, by omega⟩ : Fin (2 * R + 1)) =
            (⟨t - 1, by omega⟩ : Fin (2 * R)).castSucc := Fin.ext rfl
        exact (congrArg yFull hidx).trans (Fin.snoc_castSucc _ _ _)
      simp only [ht0, ↓reduceDIte, hy0]
      cases recBitsOfAgree (2 * R) z ⟨t - 1, by omega⟩ <;>
        cases recBitsOfAgree (2 * R) z ⟨t, ht⟩ <;> rfl
  have haux₁_rec (t : ℕ) (ht : t ≤ 2 * R + 1) :
      readBit aux₁ (mwRecWire m k t) = readBit aux (mwRecWire m k t) :=
    readBit_classicalRun_of_forall_ne (fun g hg ↦ by
      simp only [agreeStage, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hg
      obtain ⟨s, _, rfl | rfl | rfl⟩ := hg <;>
        dsimp only [GateCode.target, mwAgreeWire, mwAgreeBase, mwRecWire, mwRecBase] <;> omega)
      aux
  have haux₁_high (p : ℕ) (hp : mwCounterBase m k R ≤ p) : readBit aux₁ p = false := by
    rw [readBit_classicalRun_of_forall_ne (fun g hg ↦ by
      simp only [agreeStage, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hg
      obtain ⟨s, hs, rfl | rfl | rfl⟩ := hg <;>
        dsimp only [GateCode.target, mwAgreeWire, mwAgreeBase, mwCounterBase] at * <;> omega)]
    by_cases hpW : p < W
    · rw [readBit_of_lt _ hpW]
      simp only [aux, mwRecConfig, show p ≠ mwRecWire m k 0 by
        unfold mwRecWire mwCounterBase mwAgreeBase at *; omega, ↓reduceIte]
      rw [dite_eq_right (by unfold mwCounterBase mwAgreeBase at *; omega)]
    · exact readBit_of_le _ (not_lt.mp hpW)
  have hcnt := Counter.readBit_classicalRun_codes
    (N := W) (base := mwCounterBase m k R) (T := R + 1)
    (src := mwAgreeWire m k R) (k := 2 * R)
    (fun s hs ↦ by unfold mwAgreeWire mwCounterBase; omega)
    (by unfold mwPostBase at hW; omega)
    aux₁ haux₁_high
  have hcount_eq : Counter.count aux₁ (mwAgreeWire m k R) (2 * R) =
      (univ.filter fun i : Fin (2 * R) ↦ z i = true).card := by
    rw [Counter.count]
    refine card_bij (fun s hs ↦ ⟨s, mem_range.mp (mem_filter.mp hs).1⟩)
      (fun s hs ↦ by
        have hs_lt := mem_range.mp (mem_filter.mp hs).1
        have hbit := (mem_filter.mp hs).2
        rw [haux₁_agree s hs_lt] at hbit
        exact mem_filter.mpr ⟨mem_univ _, hbit⟩)
      (fun a _ b _ hab ↦ congrArg Fin.val hab)
      (fun i hi ↦ ⟨i.val, mem_filter.mpr ⟨mem_range.mpr i.2, by
        rw [haux₁_agree i.val i.2]; exact (mem_filter.mp hi).2⟩, rfl⟩)
  have haux₂_eq : aux₂ =
      classicalRun (Counter.codes (mwCounterBase m k R) (R + 1)
        (mwAgreeWire m k R) (2 * R)) aux₁ := by
    dsimp only [aux₂, mwMajPostCodes]
    rw [classicalRun_append]
  have hmaj : readBit aux₂ (mwMajWire m k R) =
      decide (R < (univ.filter fun i : Fin (2 * R) ↦ z i = true).card) := by
    rw [haux₂_eq]
    simpa [mwMajWire, hcount_eq] using hcnt.2 R (Nat.lt_succ_self R)
  have haux₂_rec (t : ℕ) (ht : t ≤ 2 * R + 1) :
      readBit aux₂ (mwRecWire m k t) = readBit aux (mwRecWire m k t) := by
    rw [haux₂_eq, hcnt.1 _ (by unfold mwRecWire mwCounterBase mwAgreeBase; omega), haux₁_rec t ht]
  have haux₂_post (p : ℕ) (hp : mwPostBase m k R ≤ p) : readBit aux₂ p = false := by
    rw [haux₂_eq, readBit_classicalRun_of_forall_ne (fun g hg ↦ by
      simp only [Counter.codes, Counter.stage, List.mem_cons, List.mem_flatMap, List.mem_range,
        List.not_mem_nil, or_false] at hg
      rcases hg with rfl | ⟨s, hs, i, hi, rfl | rfl | rfl⟩
      · unfold mwPostBase at hp; dsimp; omega
      all_goals
        dsimp [Counter.level]
        unfold mwPostBase at hp
        have : (s + 1) * (R + 1) + i < (2 * R + 1) * (R + 1) := by
          have : s + 1 ≤ 2 * R := by omega
          nlinarith
        omega), haux₁_high p (by unfold mwPostBase at hp; omega)]
  exact ⟨hmaj, haux₂_rec, haux₂_post⟩

-- Non-vacuity check: `mwStrongCodes` on 1 witness qubit and 1 ancilla qubit with a Hadamard gate is
-- well-formed and multiplies Hadamard gate count by `2 * R = 2` at `R = 1`.
example :
    (∀ g ∈ mwStrongCodes 1 1 0 1 [(true, 0, [])], WellFormed (mwPostBase 1 1 1) g) ∧
    hadamardCount (mwStrongCodes 1 1 0 1 [(true, 0, [])]) = 2 :=
  ⟨wellFormed_mwStrongCodes Nat.one_pos (by omega)
      (fun g hg ↦ by rw [List.mem_singleton] at hg; subst hg; exact ⟨by omega, rfl⟩),
    by simp [mwStrongHadCount_eq]⟩

end PaperLib.Computability.Quantum
