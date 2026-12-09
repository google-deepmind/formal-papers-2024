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

public import PaperLib.Computability.Complexity.APP
public import Papers.arxiv_2403_09994.Prerequisites.Computability.Quantum.ObliviousQMA

import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import CslibFrontier.Computability.Complexity.Classes.QMA.MA
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.SharpP.Products
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 Preliminaries: `YQP`, `YQP*`, `APP`, and Quantum Acceptance Probabilities in `GapP`

This module formalizes Section 2 (`Preliminaries`, `main.tex:347–486`) of Justin Yirka, *"Even
quantum advice is unlikely to solve PP"* (`arXiv:2403.09994v2`):

* **Definition 2.1 (`def:YQP`, `main.tex:388–414`)**: uniform two-stage quantum verification
  protocols (`TwoStageQuantumFamily`) and the untrusted-advice complexity classes `YQP` and
  `YQPStar` (`YQP*`), together with the structural inclusions `BQP ⊆ YQP* ⊆ YQP ⊆ QMA` and
  `YQP ⊆ BQP/qpoly` (`main.tex:421–422`).
* **Definition 2.2 (`def:APP`, `main.tex:433–443`)**: Fenner's `GapP`-ratio characterization of
  `APP`, together with `APP ⊆ PP` (`main.tex:453`).
* **Lemma 2.3 (`lem:quantumGapP`, `main.tex:477–485`)**: acceptance probabilities of polynomial-time
  uniform quantum circuit families as `GapP` ratios. In `main.tex:483`, Lemma 2.3 writes the
  denominator `5^{t(n)}` from the quantum Turing machine formulation of Fortnow and Rogers (1999,
  Lemma 3.2, amplitudes `{0, ±3/5, ±4/5, ±1}`) while citing Watrous (2008, Section IV.5) for
  uniform quantum circuit families over `{Hadamard, Toffoli}`, where amplitudes lie in
  `{0, ±1, ±1/√2}` and the exact denominator is `2^{t(n)}`. Both the disproof of literal
  `5^{t(n)}` on a 1-gate Hadamard circuit (`lemma_2_3_literal_five_pow_refuted`) and the sharp
  `2^{t(n)}` theorem (`lemma_2_3_quantum_circuit_acceptProb_gapP`) are proved here under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2403_09994

open Cslib Cslib.Complexity Cslib.Quantum Cslib.Quantum.GateCode Finset
open PaperLib
open _root_.Turing.MultiTapeTM (ComputableInPolyTime encBits encList encUnary)

/-! ### 1. Definition 2.1 (`YQP`, `YQP*`) and structural inclusions (`main.tex:388–422`) -/

/-- **Definition 2.1 (`main.tex:388–401`)**: polynomial-time uniform two-stage quantum circuit
families `{Y_n = (A_n, B_n)}_{n ∈ ℕ}` with designated advice-testing wire `advWire` and output wire
`outWire`. -/
abbrev TwoStageQuantumFamily := PaperLib.Computability.Quantum.TwoStageQuantumFamily

/-- **Definition 2.1 (`main.tex:388–411`)**: the class `YQP` of languages decided by a
polynomial-time uniform two-stage quantum family with untrusted length-dependent quantum advice. -/
abbrev YQP : Set (Set (List Bool)) := PaperLib.Computability.Quantum.YQP

/-- **Definition 2.1 (`main.tex:412–414`)**: the subclass `YQP*` (`YQPStar`) in which Stage 1 is
independent of the input `x`. -/
abbrev YQPStar : Set (Set (List Bool)) := PaperLib.Computability.Quantum.YQPStar

/-- Uniform polynomial-time quantum computation with polynomial-size quantum advice (`BQP/qpoly`,
`main.tex:370–375`). -/
abbrev BQPQPoly : Set (Set (List Bool)) := PaperLib.Computability.Quantum.BQPQPoly

/-- Oblivious two-stage quantum proofs with polynomial-size classical advice (`YQP*/poly`,
`main.tex:425`). -/
abbrev YQPStarPoly : Set (Set (List Bool)) := PaperLib.Computability.Quantum.YQPStarPoly

/-- **`BQP ⊆ YQP*`** (`main.tex:421`). -/
theorem bqp_subset_yqpStar : BQP encBits ⊆ YQPStar :=
  PaperLib.Computability.Quantum.BQP_subset_YQPStar

/-- **`YQP* ⊆ YQP`** (`main.tex:421`). -/
theorem yqpStar_subset_yqp : YQPStar ⊆ YQP :=
  PaperLib.Computability.Quantum.YQPStar_subset_YQP

/-- **`YQP ⊆ QMA`** (`main.tex:421`). -/
theorem yqp_subset_qma : YQP ⊆ QMA encBits :=
  PaperLib.Computability.Quantum.YQP_subset_QMA

/-- **`YQP ⊆ BQP/qpoly`** (`main.tex:422`). -/
theorem yqp_subset_bqpQPoly : YQP ⊆ BQPQPoly :=
  PaperLib.Computability.Quantum.YQP_subset_BQPQPoly

/-! ### 2. Definition 2.2 (`APP`) and `APP ⊆ PP` (`main.tex:433–453`) -/

/-- **Definition 2.2 (`def:APP`, `main.tex:433–443`)**: `L ∈ APP enc` iff there exist
`f ∈ GapP enc`, `g ∈ GapP encBits`, and constants `0 ≤ λ < υ ≤ 1` with `g(1^n) > 0`,
`υ g(1^n) ≤ f(x) ≤ g(1^n)` for `x ∈ L`, and `0 ≤ f(x) ≤ λ g(1^n)` for `x ∉ L`. -/
abbrev APP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  PaperLib.Computability.APP enc

/-- **`APP ⊆ PP`** (`main.tex:453`). -/
theorem app_subset_pp {α : Type} {enc : α ↪ List Bool} : APP enc ⊆ PP enc :=
  PaperLib.Computability.APP_subset_PP

/-! ### 3. Lemma 2.3 (`lem:quantumGapP`, `main.tex:477–485`): literal-denominator refutation and
`2^{t(n)}` theorem -/

private lemma hadamardCount_le_length (gs : List GateCode) :
    hadamardCount gs ≤ gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨_ | _, t, cs⟩ := g <;>
      simp only [hadamardCount_cons_false, hadamardCount_cons_true, List.length_cons] <;> omega

/-- **Uniform single-Hadamard circuit family** (`width n = n + 1`, `gates n = [(true, 0, [])]`),
satisfying `(gates n).length = 1` for every `n`. -/
def singleHadamardFamily : UniformCircuitFamily where
  width n := n + 1
  gates _ := [(true, 0, [])]
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_gates :=
    ComputableInPolyTime.const (encOut := Turing.MultiTapeTM.encList encGateCode) [(true, 0, [])]
  le_width n := Nat.le_succ n
  width_pos n := Nat.succ_pos n
  wellFormed n g hg := by
    rw [List.mem_singleton] at hg; subst hg
    exact ⟨Nat.succ_pos n, rfl⟩

/-- Standing-hypothesis non-vacuity witness for Lemma 2.3: `singleHadamardFamily` is a
polynomial-time uniform quantum circuit family of size bounded by `t = 1`. -/
theorem exists_uniformCircuitFamily_size_bounded :
    ∃ (Q : UniformCircuitFamily) (t : Polynomial ℕ),
      ∀ n : ℕ, (Q.gates n).length ≤ t.eval n :=
  ⟨singleHadamardFamily, Polynomial.C 1, fun _ ↦ by simp [singleHadamardFamily]⟩

/-- **Disproof of Literal `5^{t(n)}` Denominator in Lemma 2.3 (`main.tex:477–485`)**: for
the polynomial-time uniform Hadamard–Toffoli circuit family `singleHadamardFamily` (of size `1 ≤
t(n)`
for `t = 1`), on the 1-bit input `x = [false]` the acceptance probability is `1 / 2`, which cannot
equal `f(x) / 5^{t(|x|)}` for **any** integer-valued function `f : List Bool → ℤ` (in particular any
`f ∈ GapP encBits`) and **any** polynomial `t : Polynomial ℕ` because `5^k` is odd for all `k : ℕ`.
-/
theorem lemma_2_3_literal_five_pow_refuted :
    ∃ (Q : UniformCircuitFamily) (t₀ : Polynomial ℕ),
      (∀ n : ℕ, (Q.gates n).length ≤ t₀.eval n) ∧
      ∀ (t : Polynomial ℕ) (f : List Bool → ℤ),
        Q.acceptProb [false] ≠
          (f [false] : ℝ) / (5 : ℝ) ^ (t.eval ([false] : List Bool).length) := by
  refine ⟨singleHadamardFamily, Polynomial.C 1, fun _ ↦ by simp [singleHadamardFamily],
    fun t f heq ↦ ?_⟩
  -- Compute `singleHadamardFamily.acceptProb [false] = 1 / 2` via `acceptProb_eq_acceptGap`:
  have hwf : ∀ g ∈ singleHadamardFamily.gates 1, WellFormed 2 g :=
    singleHadamardFamily.wellFormed 1
  have hp := acceptProb_eq_acceptGap (m := 2) (singleHadamardFamily.gates 1) hwf [false]
  have hin : List.ofFn (inputState 2 [false]) = [false, false] := by
    rw [ofFn_inputState (by simp)]; rfl
  have hgap : acceptGap [(true, 0, [])] [false, false] = 1 := by
    decide
  have hprob : singleHadamardFamily.acceptProb [false] = 1 / 2 := by
    change Cslib.Quantum.acceptProb 2 (singleHadamardFamily.gates 1) [false] = 1 / 2
    rw [hp]
    dsimp [singleHadamardFamily]
    rw [hin, hgap]
    norm_num
  rw [hprob] at heq
  set k := t.eval ([false] : List Bool).length
  have h5_pos : (0 : ℝ) < (5 : ℝ) ^ k := by positivity
  have hclear : (5 : ℝ) ^ k = 2 * (f [false] : ℝ) := by
    field_simp [h5_pos.ne'] at heq
    linarith
  have hint : (5 : ℤ) ^ k = 2 * f [false] := by exact_mod_cast hclear
  have hodd : Odd ((5 : ℤ) ^ k) := Odd.pow ⟨2, by ring⟩
  have heven : Even ((5 : ℤ) ^ k) := ⟨f [false], by linarith⟩
  exact Int.not_even_iff_odd.mpr hodd heven

/-- **Lemma 2.3 (`lem:quantumGapP`, `main.tex:477–485`, repaired for Hadamard–Toffoli circuits per
Watrous 2008, Section IV.5)**: for any polynomial-time uniform family of quantum circuits `Q` whose
size `(Q.gates n).length` is bounded by a polynomial `t(n)`, there exists `f ∈ GapP encBits` such
that for every bitstring `x`, `Q.acceptProb x = f(x) / 2^{t(|x|)}`. -/
theorem lemma_2_3_quantum_circuit_acceptProb_gapP (Q : UniformCircuitFamily) (t : Polynomial ℕ)
    (ht : ∀ n : ℕ, (Q.gates n).length ≤ t.eval n) :
    ∃ f ∈ GapP encBits,
      ∀ x : List Bool,
        Q.acceptProb x = (f x : ℝ) / (2 : ℝ) ^ (t.eval x.length) := by
  have hg₀ := acceptGap_mem_GapP (enc := encBits) Q
  let padExp (x : List Bool) : ℕ := t.eval x.length - hadamardCount (Q.gates x.length)
  have hpadExp : ComputableInPolyTime padExp encBits encUnary := by
    have := Q.computableInPolyTime_gates
    dsimp [padExp]
    simp only [hadamardCount_eq_countP]
    fun_prop
  have hpad : (fun x : List Bool ↦ (2 : ℤ) ^ padExp x) ∈ GapP encBits :=
    GapP.pow_mem_polyTime (mem_GapP_of_polyTime (ComputableInPolyTime.const 2)) hpadExp
  refine ⟨fun x ↦ acceptGap (Q.gates x.length)
      (List.ofFn (inputState (Q.width x.length) x)) * (2 : ℤ) ^ padExp x,
    GapP.mul_mem hg₀ hpad, fun x ↦ ?_⟩
  have hle_had : hadamardCount (Q.gates x.length) ≤ t.eval x.length :=
    (hadamardCount_le_length _).trans (ht x.length)
  have hp := acceptProb_eq_acceptGap (Q.gates x.length) (Q.wellFormed x.length) x
  dsimp [UniformCircuitFamily.acceptProb]
  rw [hp]
  push_cast
  have hpow_split : (2 : ℝ) ^ (t.eval x.length) =
      (2 : ℝ) ^ hadamardCount (Q.gates x.length) * (2 : ℝ) ^ padExp x := by
    rw [← pow_add]
    congr 1
    dsimp [padExp]; omega
  rw [hpow_split]
  have hpad_ne : (2 : ℝ) ^ padExp x ≠ 0 := by positivity
  have hhad_ne : (2 : ℝ) ^ hadamardCount (Q.gates x.length) ≠ 0 := by positivity
  field_simp [hpad_ne, hhad_ne]

/-- Non-vacuity witness for Definitions 2.1 and 2.2: the nontrivial language
`{x | x.headD false = true}` belongs to both `YQPStar` and `APP encBits`. -/
theorem exists_nontrivial_mem_YQPStar_and_APP :
    ∃ L : Set (List Bool),
      L.Nonempty ∧ Lᶜ.Nonempty ∧ L ∈ YQPStar ∧ L ∈ APP encBits := by
  let L : Set (List Bool) := {x | x.headD false = true}
  have hP : L ∈ P encBits := ⟨fun x ↦ x.headD false, by fun_prop, fun _ ↦ Iff.rfl⟩
  have hBPP : L ∈ BPP encBits := P_subset_BPP hP
  exact ⟨L, ⟨[true], rfl⟩, ⟨[false], by simp [L]⟩,
    bqp_subset_yqpStar (BPP_subset_BQP hBPP),
    PaperLib.Computability.AWPP_subset_APP (BPP_subset_AWPP hBPP)⟩

end Papers.arxiv_2403_09994
