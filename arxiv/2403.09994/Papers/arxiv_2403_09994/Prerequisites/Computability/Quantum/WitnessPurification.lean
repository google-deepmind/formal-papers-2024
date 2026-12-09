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

public import CslibFrontier.Computability.Circuit.Quantum.Controlled
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Computability.Circuit.Quantum.PathSum
public import CslibFrontier.Foundations.LinearAlgebra.TracePower

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Witness Purification, Acceptance Operators, and Bell-Pair Preparation

This module formalizes positive acceptance operators `acceptOpOfCodes` for quantum verification
circuits on an `m`-qubit witness register and `k`-qubit ancilla register, reversible
ancilla-all-zero
testing (`ancillaZeroCheckCodes`), two-dimensional Jordan invariant subspace transition identities
(`jordan_round_identities`), and Bell-pair preparation of the maximally mixed witness state
(`eprMixCodes`). All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Computability.Quantum.witEmb`, `PaperLib.Computability.Quantum.initEmb`,
  `PaperLib.Computability.Quantum.unembedInit`: initial witness embedding `|ψ⟩ ↦ |ψ⟩ ⊗ |0^k⟩` and
  its left-inverse projection.
* `PaperLib.Computability.Quantum.acceptMapOfCodes`,
`PaperLib.Computability.Quantum.acceptOpOfCodes`:
  acceptance linear map `Π_adv ∘ U_A ∘ ι_0` and positive acceptance operator `Q = B† ∘ B`.
* `PaperLib.Computability.Quantum.ancillaZeroCheckCodes`: reversible NOT / prefix-Toffoli /
uncompute
  ancilla-zero check.
* `PaperLib.Computability.Quantum.eprMixCodes`: Hadamard + CNOT Bell-pair preparation of `I / 2^m`.

## Main results

* `PaperLib.Computability.Quantum.isPositive_acceptOpOfCodes`,
  `PaperLib.Computability.Quantum.re_inner_acceptOpOfCodes`: positivity and quadratic form of
  `acceptOpOfCodes`.
* `PaperLib.Computability.Quantum.classicalRun_ancillaZeroCheckCodes`: exact reversible semantics of
  `ancillaZeroCheckCodes`.
* `PaperLib.Computability.Quantum.jordan_round_identities`: two-dimensional Jordan subspace
  identities for unit eigenvectors of `acceptOpOfCodes`.
* `PaperLib.Computability.Quantum.measureProb_eprMixCodes_eq_avg_orthonormal`: uniform orthonormal
  basis averaging via `eprMixCodes`.

## References

* C. Marriott and J. Watrous, *Quantum Arthur–Merlin games* (2005), Computational Complexity
  14(2), 122–152, Section 3.2, doi:10.1007/s00037-005-0194-x.
* C. Jordan, *Essai sur la géométrie à $n$ dimensions* (1875), Bulletin de la Société
  Mathématique de France 3, 103–174.
* J. Watrous, *The Theory of Quantum Information* (2018), Cambridge University Press, ISBN
  978-1-107-18056-7.

## Tags

quantum circuits, witness purification, acceptance operator, Jordan lemma, Bell pairs
-/

public section

namespace PaperLib.Computability.Quantum

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Finset Module
open _root_.Turing.MultiTapeTM (ComputableInPolyTime encList encPair encUnary)
open scoped InnerProductSpace

/-! ### 1. Initial witness embedding and positive acceptance operator -/

/-- Embedding of the `m` witness qubits `0, …, m - 1` into an `(m + k)`-qubit workspace. -/
def witEmb (m k : ℕ) : Fin m ↪ Fin (m + k) :=
  blockEmb 0 (by omega)

@[simp]
theorem witEmb_apply_val (m k : ℕ) (i : Fin m) : (witEmb m k i : ℕ) = i := by
  simp [witEmb]

/-- All-false basis string on `N` qubits. -/
def zeroBasis (N : ℕ) : Fin N → Bool :=
  fun _ ↦ false

@[simp]
theorem zeroBasis_apply (N : ℕ) (i : Fin N) : zeroBasis N i = false := by
  simp [zeroBasis]

/-- Isometric embedding `|ψ⟩ ↦ |ψ⟩ ⊗ |0^k⟩` of `Qubits m` into `Qubits (m + k)`. -/
noncomputable def initEmb (m k : ℕ) : Qubits m →ₗᵢ[ℂ] Qubits (m + k) :=
  embedState (witEmb m k) (zeroBasis (m + k))

@[simp]
theorem initEmb_ket (m k : ℕ) (z : Fin m → Bool) :
    initEmb m k (ket z) = ket (glue (witEmb m k) z (zeroBasis (m + k))) := by
  rw [initEmb, embedState_ket]

/-- Left-inverse projection extracting the `|ψ⟩ ⊗ |0^k⟩` component on `Qubits m`. -/
noncomputable def unembedInit (m k : ℕ) : Qubits (m + k) →ₗ[ℂ] Qubits m where
  toFun φ := WithLp.toLp 2 fun z ↦ φ.ofLp (glue (witEmb m k) z (zeroBasis (m + k)))
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private theorem unembedInit_apply (m k : ℕ) (φ : Qubits (m + k)) (z : Fin m → Bool) :
    (unembedInit m k φ).ofLp z = φ.ofLp (glue (witEmb m k) z (zeroBasis (m + k))) := by
  simp [unembedInit]

@[simp]
theorem unembedInit_initEmb (m k : ℕ) (ψ : Qubits m) :
    unembedInit m k (initEmb m k ψ) = ψ := by
  ext z
  simp [unembedInit_apply, initEmb, embedState_apply, agreeOff_glue, glue_comp]

theorem initEmb_unembedInit (m k : ℕ) (φ : Qubits (m + k)) :
    initEmb m k (unembedInit m k φ) =
      projOutcomes (fun y ↦ AgreeOff (witEmb m k) y (zeroBasis (m + k))) φ := by
  ext y
  simp only [initEmb, embedState_apply, projOutcomes_apply, unembedInit_apply]
  split_ifs with h
  · rw [glue_comp_of_agreeOff h]
  · rfl

theorem agreeOff_witEmb_iff (m k : ℕ) (y : Fin (m + k) → Bool) :
    AgreeOff (witEmb m k) y (zeroBasis (m + k)) ↔ ∀ i < k, readBit y (m + i) = false := by
  constructor
  · intro h i hi
    rw [readBit_of_lt y (by omega)]
    exact h ⟨m + i, by omega⟩ fun j hj ↦ by
      have : (j : ℕ) = m + i := by simpa using congrArg Fin.val hj
      omega
  · intro h j hj
    have hge : m ≤ (j : ℕ) := by
      by_contra hlt
      exact hj ⟨j, Nat.lt_of_not_ge hlt⟩ (Fin.ext (by simp))
    have := h (j - m) (by omega)
    rw [show m + (j - m) = j by omega, readBit_fin] at this
    exact this

private lemma inner_initEmb_eq (m k : ℕ) (ψ : Qubits m) (φ : Qubits (m + k)) :
    ⟪initEmb m k ψ, φ⟫_ℂ = ⟪ψ, unembedInit m k φ⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [initEmb, embedState_apply, unembedInit_apply]
  have hterm (y : Fin (m + k) → Bool) :
      inner ℂ (if AgreeOff (witEmb m k) y (zeroBasis (m + k)) then ψ.ofLp (y ∘ witEmb m k) else 0)
          (φ.ofLp y) =
        if AgreeOff (witEmb m k) y (zeroBasis (m + k)) then
          inner ℂ (ψ.ofLp (y ∘ witEmb m k)) (φ.ofLp y)
        else 0 := by
    split_ifs <;> simp
  simp_rw [hterm]
  rw [sum_agreeOff (witEmb m k) (zeroBasis (m + k))
    (fun y ↦ inner ℂ (ψ.ofLp (y ∘ witEmb m k)) (φ.ofLp y))]
  simp only [glue_comp]

private lemma adjoint_initEmb_eq (m k : ℕ) :
    (initEmb m k).toLinearMap.adjoint = unembedInit m k := by
  apply LinearMap.ext
  intro φ
  apply ext_inner_left ℂ
  intro ψ
  rw [LinearMap.adjoint_inner_right, LinearIsometry.coe_toLinearMap, inner_initEmb_eq]

private lemma adjoint_projOutcomes_eq {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (projOutcomes (ι := ι) p).adjoint = projOutcomes p := by
  apply LinearMap.ext
  intro φ
  apply ext_inner_left ℂ
  intro ψ
  rw [LinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  refine sum_congr rfl fun y _ ↦ ?_
  by_cases hp : p y <;> simp [projOutcomes_apply, hp]

private lemma adjoint_eval_ofCodes_eq {W : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) :
    (Circuit.eval (Circuit.ofCodes W gs)).toLinearMap.adjoint =
      (Circuit.eval (Circuit.ofCodes W gs.reverse)).toLinearMap := by
  apply LinearMap.ext
  intro φ
  apply ext_inner_left ℂ
  intro ψ
  rw [LinearMap.adjoint_inner_right]
  change ⟪(Circuit.eval (Circuit.ofCodes W gs)) ψ, φ⟫_ℂ =
    ⟪ψ, (Circuit.eval (Circuit.ofCodes W gs.reverse)) φ⟫_ℂ
  conv_lhs => rw [← Circuit.eval_ofCodes_of_reverse hgs φ]
  exact (Circuit.eval (Circuit.ofCodes W gs)).inner_map_map ψ _

/-- The **acceptance linear map** `Π_{adv=1} ∘ U_A ∘ ι_0` of a circuit `gsA` on `m` witness qubits
and `k` zero-initialized ancilla qubits, reading designated output wire `adv`. -/
noncomputable def acceptMapOfCodes (m k : ℕ) (adv : Fin (m + k)) (gsA : List GateCode) :
    Qubits m →ₗ[ℂ] Qubits (m + k) :=
  projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true) ∘ₗ
    (Circuit.eval (Circuit.ofCodes (m + k) gsA)).toLinearMap ∘ₗ
    (initEmb m k).toLinearMap

/-- The **positive acceptance operator** `Q = B† ∘ B` on `Qubits m` associated with `gsA` and wire
`adv`. -/
noncomputable def acceptOpOfCodes (m k : ℕ) (adv : Fin (m + k)) (gsA : List GateCode) :
    Qubits m →ₗ[ℂ] Qubits m :=
  (acceptMapOfCodes m k adv gsA).adjoint ∘ₗ acceptMapOfCodes m k adv gsA

/-- `acceptOpOfCodes` is a positive operator on `Qubits m`. -/
theorem isPositive_acceptOpOfCodes (m k : ℕ) (adv : Fin (m + k)) (gsA : List GateCode) :
    (acceptOpOfCodes m k adv gsA).IsPositive :=
  LinearMap.isPositive_adjoint_comp_self _

/-- The quadratic form `re ⟪ψ, acceptOpOfCodes ψ⟫` equals the squared norm `‖acceptMapOfCodes ψ‖^2`,
i.e., the probability that `gsA` outputs `true` on wire `adv`. -/
theorem re_inner_acceptOpOfCodes (m k : ℕ) (adv : Fin (m + k)) (gsA : List GateCode)
    (ψ : Qubits m) :
    RCLike.re ⟪ψ, acceptOpOfCodes m k adv gsA ψ⟫_ℂ =
      measureProb (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k ψ))
        (univ.filter fun y ↦ y adv = true) := by
  rw [acceptOpOfCodes, LinearMap.re_inner_adjoint_comp_self_apply]
  change ‖projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true)
    (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k ψ))‖ ^ 2 = _
  rw [norm_projOutcomes_sq]

private theorem initEmb_acceptOpOfCodes_eq {m k : ℕ} (adv : Fin (m + k)) {gsA : List GateCode}
    (hgs : ∀ g ∈ gsA, WellFormed (m + k) g) (ψ : Qubits m) :
    initEmb m k (acceptOpOfCodes m k adv gsA ψ) =
      projOutcomes (fun y ↦ AgreeOff (witEmb m k) y (zeroBasis (m + k)))
        (Circuit.eval (Circuit.ofCodes (m + k) gsA.reverse)
          (projOutcomes (fun y ↦ y adv = true)
            (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k ψ)))) := by
  have hadj : (acceptMapOfCodes m k adv gsA).adjoint =
      unembedInit m k ∘ₗ
        (Circuit.eval (Circuit.ofCodes (m + k) gsA.reverse)).toLinearMap ∘ₗ
        projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true) := by
    rw [acceptMapOfCodes, LinearMap.adjoint_comp, LinearMap.adjoint_comp,
      adjoint_projOutcomes_eq, adjoint_eval_ofCodes_eq hgs, adjoint_initEmb_eq,
      LinearMap.comp_assoc]
  rw [acceptOpOfCodes, LinearMap.comp_apply, hadj, acceptMapOfCodes]
  change initEmb m k (unembedInit m k
    (Circuit.eval (Circuit.ofCodes (m + k) gsA.reverse)
      (projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true)
        (projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true)
          (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k ψ)))))) = _
  rw [projOutcomes_projOutcomes]
  simp only [and_self, initEmb_unembedInit]

/-! ### 2. Reversible ancilla-all-zero check -/

/-- Preparatory classical gates flipping `m .. m + k - 1` and computing their prefix AND into
clean scratch wires `scratch .. scratch + k - 1`. -/
def prepAncillaZeroCodes (m k scratch : ℕ) : List GateCode :=
  ((List.range k).map fun i ↦ (false, m + i, [])) ++
    ((false, scratch, [m]) ::
      (List.range (k - 1)).map fun i ↦ (false, scratch + i + 1, [scratch + i, m + i + 1]))

/-- Reversible classical gate list that XORs `decide (∀ i < k, y (m + i) = false)` into a fresh
wire `target` using `k ≥ 1` clean scratch wires starting at `scratch`, then uncomputes all scratch
wires and restores `m .. m + k - 1`. -/
def ancillaZeroCheckCodes (m k scratch target : ℕ) : List GateCode :=
  prepAncillaZeroCodes m k scratch ++
    [(false, target, [scratch + (k - 1)])] ++
    (prepAncillaZeroCodes m k scratch).reverse

private theorem isClassical_prepAncillaZeroCodes {W m k scratch : ℕ} (hk : 0 < k)
    (hm : m + k ≤ scratch) (hscr : scratch + k ≤ W) :
    IsClassical W (prepAncillaZeroCodes m k scratch) := by
  rw [prepAncillaZeroCodes, IsClassical.append]
  refine ⟨fun g hg ↦ ?_, IsClassical.cons.mpr ⟨?_, fun g hg ↦ ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi
    exact ⟨rfl, by simp, by simp, by simp; omega⟩
  · exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi
    refine ⟨rfl, by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true, not_false_eq_true]
      exact ⟨by omega, by omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by omega, by omega, by omega⟩

/-- `ancillaZeroCheckCodes` consists of well-formed classical gates when `0 < k`,
`m + k ≤ scratch`, and `scratch + k ≤ target < W`. -/
theorem isClassical_ancillaZeroCheckCodes {W m k scratch target : ℕ} (hk : 0 < k)
    (hm : m + k ≤ scratch) (hscr : scratch + k ≤ target) (ht : target < W) :
    IsClassical W (ancillaZeroCheckCodes m k scratch target) := by
  have hprep := isClassical_prepAncillaZeroCodes (W := W) hk hm (by omega)
  rw [ancillaZeroCheckCodes, IsClassical.append, IsClassical.append]
  refine ⟨⟨hprep, fun g hg ↦ ?_⟩, hprep.reverse⟩
  rw [List.mem_singleton] at hg
  subst hg
  exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩

/-- `ancillaZeroCheckCodes` contains zero Hadamard gates. -/
@[simp]
theorem hadamardCount_ancillaZeroCheckCodes (m k scratch target : ℕ) :
    hadamardCount (ancillaZeroCheckCodes m k scratch target) = 0 := by
  rw [hadamardCount_eq_countP, List.countP_eq_zero]
  intro g hg
  simp only [ancillaZeroCheckCodes, prepAncillaZeroCodes, List.mem_append, List.mem_reverse,
    List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩) | rfl) | (⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩) <;>
    simp

/-- `ancillaZeroCheckCodes` is computable in polynomial time from unary wire indices. -/
@[fun_prop]
theorem computableInPolyTime_ancillaZeroCheckCodes {γ : Type} {enc : γ ↪ List Bool}
    {m k scratch target : γ → ℕ}
    (hm : ComputableInPolyTime m enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hscr : ComputableInPolyTime scratch enc encUnary)
    (ht : ComputableInPolyTime target enc encUnary) :
    ComputableInPolyTime
      (fun c ↦ ancillaZeroCheckCodes (m c) (k c) (scratch c) (target c))
      enc (encList encGateCode) := by
  unfold ancillaZeroCheckCodes prepAncillaZeroCodes
  fun_prop

private lemma readBit_prepAncillaZeroCodes_last {W m k scratch : ℕ} (hk : 0 < k)
    (hm : m + k ≤ scratch) (hscr : scratch + k ≤ W) (X : Fin W → Bool)
    (hX_scr : ∀ i < k, readBit X (scratch + i) = false) :
    readBit (classicalRun (prepAncillaZeroCodes m k scratch) X) (scratch + (k - 1)) =
      decide (∀ i < k, readBit X (m + i) = false) := by
  let Y₀ := classicalRun ((List.range k).map fun i ↦ ((false, m + i, []) : GateCode)) X
  have hY₀_anc (i : ℕ) (hi : i < k) : readBit Y₀ (m + i) = !readBit X (m + i) := by
    have hlt : ∀ g ∈ (List.range k).map (fun i ↦ ((false, m + i, []) : GateCode)),
        GateCode.target g < W := by
      intro g hg; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hj; dsimp; omega
    have hnd : (((List.range k).map (fun i ↦ ((false, m + i, []) : GateCode))).map
        GateCode.target).Nodup := by
      rw [List.map_map]
      exact List.nodup_range.map fun a b hab ↦ by dsimp at hab; omega
    have hread : ∀ g ∈ (List.range k).map (fun i ↦ ((false, m + i, []) : GateCode)),
        ∀ g' ∈ (List.range k).map (fun i ↦ ((false, m + i, []) : GateCode)),
          GateCode.target g ∉ GateCode.controls g' := by
      intro _ _ _ hg'; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg'; simp
    have hmem : ((false, m + i, []) : GateCode) ∈
        (List.range k).map fun j ↦ (false, m + j, []) :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    simpa using readBit_classicalRun_of_mem hlt hnd hread X hmem
  have hY₀_scr (i : ℕ) (hi : i < k) : readBit Y₀ (scratch + i) = false := by
    rw [readBit_classicalRun_of_forall_ne (fun g hg ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hj; dsimp; omega), hX_scr i hi]
  let Y₁ := classicalStep (false, scratch, [m]) Y₀
  have hY₁_zero : readBit Y₁ scratch = decide (∀ i < (1 : ℕ), readBit X (m + i) = false) := by
    rw [readBit_classicalStep]
    have hscr0 : readBit Y₀ scratch = false := by simpa using hY₀_scr 0 hk
    have hanc0 : readBit Y₀ m = !readBit X m := by simpa using hY₀_anc 0 hk
    simp only [target_mk, show scratch < W by omega, and_self, decide_true, controls_mk,
      List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, hscr0, Bool.false_xor, hanc0]
    cases h0 : readBit X m <;> simp [h0]
  have hY₁_anc (i : ℕ) (hi : i < k) : readBit Y₁ (m + i) = !readBit X (m + i) := by
    rw [readBit_classicalStep]
    simp [show m + i ≠ scratch by omega, hY₀_anc i hi]
  have hY₁_scr (i : ℕ) (hi0 : 0 < i) (hi : i < k) : readBit Y₁ (scratch + i) = false := by
    rw [readBit_classicalStep]
    have hne : scratch + i ≠ scratch := by omega
    simp only [target_mk, hne, false_and, decide_false, Bool.false_and, Bool.xor_false,
      hY₀_scr i hi]
  -- Induct along the `k - 1` Toffoli prefix-AND steps.
  suffices hchain : ∀ s ≤ k - 1,
      let Z := classicalRun ((List.range s).map fun i ↦
        ((false, scratch + i + 1, [scratch + i, m + i + 1]) : GateCode)) Y₁
      readBit Z (scratch + s) = decide (∀ i < s + 1, readBit X (m + i) = false) ∧
      (∀ i < k, readBit Z (m + i) = !readBit X (m + i)) ∧
      (∀ i, s < i → i < k → readBit Z (scratch + i) = false) by
    obtain ⟨hlast, -, -⟩ := hchain (k - 1) le_rfl
    rw [prepAncillaZeroCodes, classicalRun_append, classicalRun_cons]
    simpa [show k - 1 + 1 = k by omega, Y₀, Y₁] using hlast
  intro s hs
  induction s with
  | zero =>
    exact ⟨by simpa using hY₁_zero, hY₁_anc, fun i hi0 hi ↦ hY₁_scr i hi0 hi⟩
  | succ s ih =>
    obtain ⟨ih_val, ih_anc, ih_scr⟩ := ih (by omega)
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, classicalRun_append,
      classicalRun_cons, classicalRun_nil]
    set Z := classicalRun ((List.range s).map fun i ↦
      ((false, scratch + i + 1, [scratch + i, m + i + 1]) : GateCode)) Y₁
    refine ⟨?_, fun i hi ↦ ?_, fun i his hi ↦ ?_⟩
    · rw [readBit_classicalStep]
      have hsame : scratch + (s + 1) = scratch + s + 1 := by omega
      simp only [target_mk, show scratch + s + 1 < W by omega, and_true, hsame, decide_true,
        controls_mk, List.all_cons, List.all_nil, Bool.and_true]
      rw [show readBit Z (scratch + s + 1) = false from by
          rw [← hsame]; exact ih_scr (s + 1) (by omega) (by omega),
        Bool.false_xor, ih_val,
        show m + s + 1 = m + (s + 1) by omega, ih_anc (s + 1) (by omega)]
      by_cases hall : ∀ i < s + 1, readBit X (m + i) = false
      · rw [decide_eq_true hall, Bool.true_and]
        cases hnext : readBit X (m + (s + 1))
        · simp only [Bool.not_false]
          exact (decide_eq_true fun i hi ↦ by
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
            · exact hnext
            · exact hall i hlt).symm
        · simp only [Bool.not_true]
          exact (decide_eq_false fun h ↦ by
            have := h (s + 1) (by omega); simp [hnext] at this).symm
      · rw [decide_eq_false hall, Bool.false_and]
        exact (decide_eq_false fun h ↦
          hall fun i hi ↦ h i (by omega)).symm
    · rw [readBit_classicalStep]
      simp [show m + i ≠ scratch + s + 1 by omega, ih_anc i hi]
    · rw [readBit_classicalStep]
      simp [show scratch + i ≠ scratch + s + 1 by omega, ih_scr i (by omega) hi]

/-- **Exact reversible semantics of `ancillaZeroCheckCodes`**: when the `k` scratch wires and
`target` start at `false`, `ancillaZeroCheckCodes` sets `target` to
`decide (∀ i < k, readBit X (m + i) = false)` and restores every other wire to `X`. -/
theorem classicalRun_ancillaZeroCheckCodes {W m k scratch target : ℕ} (hk : 0 < k)
    (hm : m + k ≤ scratch) (hscr : scratch + k ≤ target) (ht : target < W)
    (X : Fin W → Bool) (hX_scr : ∀ i < k, readBit X (scratch + i) = false)
    (hX_t : readBit X target = false) :
    classicalRun (ancillaZeroCheckCodes m k scratch target) X =
      Function.update X ⟨target, ht⟩ (decide (∀ i < k, readBit X (m + i) = false)) := by
  let prep := prepAncillaZeroCodes m k scratch
  have hprep_cl := isClassical_prepAncillaZeroCodes (W := W) hk hm (by omega)
  have hprep_not_t : ∀ g ∈ prep, target ∉ g.2.1 :: g.2.2 := by
    intro g hg
    simp only [prep, prepAncillaZeroCodes, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons] at hg
    rcases hg with ⟨i, hi, rfl⟩ | rfl | ⟨i, hi, rfl⟩ <;> simp <;> omega
  let Y := classicalRun prep X
  have hY_last : readBit Y (scratch + (k - 1)) = decide (∀ i < k, readBit X (m + i) = false) :=
    readBit_prepAncillaZeroCodes_last hk hm (by omega) X hX_scr
  have hY_t : readBit Y target = false := by
    rw [readBit_classicalRun_of_forall_ne (fun g hg h ↦ by
        apply hprep_not_t g hg
        have ht_eq : g.2.1 = target := h
        rw [ht_eq]
        exact List.mem_cons_self ..),
      hX_t]
  let singleT : Fin 1 ↪ Fin W := ⟨![⟨target, ht⟩], fun i j _ ↦ Subsingleton.elim i j⟩
  let b := decide (∀ i < k, readBit X (m + i) = false)
  have hmid : classicalStep (false, target, [scratch + (k - 1)]) Y =
      glue singleT (fun _ ↦ b) Y := by
    funext q
    by_cases hq : q = ⟨target, ht⟩
    · subst hq
      have h1 := readBit_classicalStep (m := W) (false, target, [scratch + (k - 1)]) Y target
      rw [readBit_of_lt _ ht] at h1
      simp only [target_mk, ht, and_self, decide_true, controls_mk, List.all_cons, List.all_nil,
        Bool.and_true, hY_t, hY_last, Bool.false_xor] at h1
      have h2 : glue singleT (fun _ ↦ b) Y ⟨target, ht⟩ = b :=
        glue_apply_emb singleT (fun _ ↦ b) Y 0
      exact h1.trans h2.symm
    · have h1 : classicalStep (false, target, [scratch + (k - 1)]) Y q = Y q := by
        simp [classicalStep, ht, Function.update_of_ne hq]
      have h2 : glue singleT (fun _ ↦ b) Y q = Y q :=
        glue_of_not singleT (fun _ ↦ b) Y fun i hi ↦
          hq (by rw [Subsingleton.elim i 0] at hi; exact hi.symm)
      exact h1.trans h2.symm
  rw [ancillaZeroCheckCodes, classicalRun_append, classicalRun_append, classicalRun_cons,
    classicalRun_nil]
  change classicalRun prep.reverse (classicalStep (false, target, [scratch + (k - 1)]) Y) = _
  rw [hmid, classicalRun_glue singleT
    (fun g hg i h ↦ by
      rw [Subsingleton.elim i 0] at h
      apply hprep_not_t g (List.mem_reverse.mp hg)
      dsimp [singleT] at h
      rw [← h]
      exact List.mem_cons_self ..)
    (fun g hg i hmem ↦ by
      rw [Subsingleton.elim i 0] at hmem
      exact hprep_not_t g (List.mem_reverse.mp hg) (List.mem_cons_of_mem _ hmem))]
  have hunrun : classicalRun prep.reverse Y = X := by
    rw [← classicalUnrun_eq_classicalRun_reverse]
    exact classicalUnrun_classicalRun hprep_cl X
  rw [hunrun]
  funext q
  by_cases hq : q = ⟨target, ht⟩
  · subst hq
    change glue singleT (fun _ ↦ b) X (singleT 0) = Function.update X ⟨target, ht⟩ b ⟨target, ht⟩
    rw [glue_apply_emb, Function.update_self]
  · exact (glue_of_not singleT (fun _ ↦ b) X fun i hi ↦
      hq (by rw [Subsingleton.elim i 0] at hi; exact hi.symm)).trans
      (Function.update_of_ne hq ..).symm

/-! ### 3. Coherent workspace steps and Jordan 2D subspace identities -/

/-- Coherent workspace helper `eval_cnot_from_workspace` for in-place round evolution. -/
theorem eval_cnot_from_workspace {W wA : ℕ} (hwA : wA ≤ W) (adv : Fin wA)
    {r : ℕ} (hr_ge : wA ≤ r) (hr_lt : r < W)
    (aux : Fin W → Bool) (haux_r : aux ⟨r, hr_lt⟩ = false) (φ : Qubits wA) :
    Circuit.eval (Circuit.ofCodes W [(false, r, [adv.val])])
        (embedState (blockEmb 0 (by omega)) aux φ) =
      embedState (blockEmb 0 (by omega)) (Function.update aux ⟨r, hr_lt⟩ true)
          (projOutcomes (fun y : Fin wA → Bool ↦ y adv = true) φ) +
        embedState (blockEmb 0 (by omega)) aux
          (projOutcomes (fun y : Fin wA → Bool ↦ ¬ (y adv = true)) φ) := by
  have hwA0 : 0 + wA ≤ W := by omega
  have hcl : IsClassical W [(false, r, [adv.val])] := by
    simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
    exact ⟨by simp, by simp; omega, by simp; omega⟩
  conv_lhs => rw [← projOutcomes_add_projOutcomes_not (fun y : Fin wA → Bool ↦ y adv = true) φ]
  rw [map_add, map_add]
  congr 1
  · rw [embedState_eq_sum, embedState_eq_sum, map_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, Circuit.eval_ofCodes_ket hcl]
    by_cases hz : z adv = true
    · congr 2
      refine funext_readBit fun c ↦ ?_
      rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
      have hadv_val : readBit (glue (blockEmb 0 hwA0) z aux) adv.val = true := by
        rw [readBit_of_lt _ (adv.2.trans_le hwA)]
        have : (⟨adv.val, adv.2.trans_le hwA⟩ : Fin W) = blockEmb 0 hwA0 adv :=
          Fin.ext (by simp)
        rw [this, glue_apply_emb, hz]
      simp only [target_mk, hr_lt, and_true, controls_mk, List.all_cons, List.all_nil,
        Bool.and_true, hadv_val]
      by_cases hcr : c = r
      · subst hcr
        rw [readBit_glue_of_forall_ne _ _ _ (fun i hi ↦ by simp at hi; omega),
          readBit_glue_of_forall_ne _ _ _ (fun i hi ↦ by simp at hi; omega),
          readBit_of_lt _ hr_lt, readBit_of_lt _ hr_lt, haux_r, Function.update_self]
        simp
      · simp only [hcr, decide_false, Bool.xor_false]
        by_cases hcw : c < wA
        · rw [readBit_of_lt _ (hcw.trans_le hwA), readBit_of_lt _ (hcw.trans_le hwA)]
          have : (⟨c, hcw.trans_le hwA⟩ : Fin W) = blockEmb 0 hwA0 ⟨c, hcw⟩ := Fin.ext (by simp)
          rw [this, glue_apply_emb, glue_apply_emb]
        · rw [readBit_glue_of_forall_ne _ _ _ (fun i hi ↦ by simp at hi; omega),
            readBit_glue_of_forall_ne _ _ _ (fun i hi ↦ by simp at hi; omega)]
          by_cases hcW : c < W
          · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW,
              Function.update_of_ne (fun h ↦ hcr (congrArg Fin.val h))]
          · rw [readBit_of_le _ (not_lt.mp hcW), readBit_of_le _ (not_lt.mp hcW)]
    · simp [projOutcomes_apply, hz]
  · rw [embedState_eq_sum, map_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, Circuit.eval_ofCodes_ket hcl]
    by_cases hz : z adv = true
    · simp [projOutcomes_apply, hz]
    · congr 2
      refine funext_readBit fun c ↦ ?_
      rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
      have hadv_val : readBit (glue (blockEmb 0 hwA0) z aux) adv.val = false := by
        rw [readBit_of_lt _ (adv.2.trans_le hwA)]
        have : (⟨adv.val, adv.2.trans_le hwA⟩ : Fin W) = blockEmb 0 hwA0 adv :=
          Fin.ext (by simp)
        rw [this, glue_apply_emb]
        exact Bool.eq_false_iff.mpr hz
      simp [hadv_val]

/-- Coherent workspace helper `eval_ancillaZeroCheck_embedState` for in-place round evolution. -/
theorem eval_ancillaZeroCheck_embedState {W m k scratch r : ℕ} (hk : 0 < k)
    (hm : m + k ≤ scratch) (hscr : scratch + k ≤ r) (hr : r < W)
    (aux : Fin W → Bool) (haux_scr : ∀ i (hi : i < k), aux ⟨scratch + i, by omega⟩ = false)
    (haux_r : aux ⟨r, hr⟩ = false) (φ : Qubits (m + k)) :
    Circuit.eval (Circuit.ofCodes W (ancillaZeroCheckCodes m k scratch r))
        (embedState (blockEmb 0 (by omega)) aux φ) =
      embedState (blockEmb 0 (by omega)) (Function.update aux ⟨r, hr⟩ true)
          (projOutcomes (fun y ↦ AgreeOff (witEmb m k) y (zeroBasis (m + k))) φ) +
        embedState (blockEmb 0 (by omega)) aux
          (projOutcomes (fun y ↦ ¬ AgreeOff (witEmb m k) y (zeroBasis (m + k))) φ) := by
  have hwA : 0 + (m + k) ≤ W := by omega
  have hcl := isClassical_ancillaZeroCheckCodes hk hm hscr hr
  conv_lhs =>
    rw [← projOutcomes_add_projOutcomes_not
      (fun y : Fin (m + k) → Bool ↦ AgreeOff (witEmb m k) y (zeroBasis (m + k))) φ]
  rw [map_add, map_add]
  have hstep_ket (z : Fin (m + k) → Bool) :
      classicalRun (ancillaZeroCheckCodes m k scratch r) (glue (blockEmb 0 hwA) z aux) =
        Function.update (glue (blockEmb 0 hwA) z aux) ⟨r, hr⟩
          (decide (AgreeOff (witEmb m k) z (zeroBasis (m + k)))) := by
    rw [classicalRun_ancillaZeroCheckCodes hk hm hscr hr _
      (fun i hi ↦ by
        rw [readBit_glue_of_forall_ne _ _ _ (fun j hj ↦ by simp at hj; omega),
          readBit_of_lt _ (by omega), haux_scr i hi])
      (by
        rw [readBit_glue_of_forall_ne _ _ _ (fun j hj ↦ by simp at hj; omega),
          readBit_of_lt _ hr, haux_r])]
    congr 1
    refine decide_eq_decide.mpr ?_
    rw [agreeOff_witEmb_iff]
    exact forall₂_congr fun i hi ↦ by
      rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
      have : (⟨m + i, by omega⟩ : Fin W) = blockEmb 0 hwA ⟨m + i, by omega⟩ := Fin.ext (by simp)
      rw [this, glue_apply_emb]
  have hupd_glue (z : Fin (m + k) → Bool) (b : Bool) :
      Function.update (glue (blockEmb 0 hwA) z aux) ⟨r, hr⟩ b =
        glue (blockEmb 0 hwA) z (Function.update aux ⟨r, hr⟩ b) := by
    funext q
    by_cases hq : q = ⟨r, hr⟩
    · subst hq
      rw [Function.update_self,
        glue_of_not _ _ _ (fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega),
        Function.update_self]
    · rw [Function.update_of_ne hq]
      by_cases hqw : q.val < m + k
      · have : q = blockEmb 0 hwA ⟨q.val, hqw⟩ := Fin.ext (by simp)
        rw [this, glue_apply_emb, glue_apply_emb]
      · rw [glue_of_not _ _ _ (fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega),
          glue_of_not _ _ _ (fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega),
          Function.update_of_ne hq]
  congr 1
  · rw [embedState_eq_sum, embedState_eq_sum, map_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, Circuit.eval_ofCodes_ket hcl, hstep_ket]
    by_cases hz : AgreeOff (witEmb m k) z (zeroBasis (m + k))
    · simp [projOutcomes_apply, hz, hupd_glue]
    · simp [projOutcomes_apply, hz]
  · rw [embedState_eq_sum, map_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, Circuit.eval_ofCodes_ket hcl, hstep_ket]
    by_cases hz : AgreeOff (witEmb m k) z (zeroBasis (m + k))
    · simp [projOutcomes_apply, hz]
    · simp only [projOutcomes_apply, hz, not_false_eq_true, ↓reduceIte, decide_false, hupd_glue]
      have : Function.update aux ⟨r, hr⟩ false = aux := by
        funext q
        by_cases hq : q = ⟨r, hr⟩
        · subst hq; simp [haux_r]
        · simp [hq]
      rw [this]

/-- Coherent workspace helper `eval_workspace_ofCodes` for in-place round evolution. -/
theorem eval_workspace_ofCodes {W wA : ℕ} (hwA : wA ≤ W) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed wA g) (aux : Fin W → Bool) (φ : Qubits wA) :
    Circuit.eval (Circuit.ofCodes W gs) (embedState (blockEmb 0 (by omega)) aux φ) =
      embedState (blockEmb 0 (by omega)) aux (Circuit.eval (Circuit.ofCodes wA gs) φ) := by
  have hwA0 : 0 + wA ≤ W := by omega
  have hshift : ∀ l : List GateCode, l.map (GateCode.shift 0) = l := fun l ↦ by
    induction l with
    | nil => rfl
    | cons g tl ih => simp [ih]
  conv_lhs => rw [← hshift gs, Circuit.ofCodes_map_shift hwA0 hgs]
  exact Circuit.eval_mapWires_embedState _ _ _ _

/-- Coherent workspace helper `jordan_round_identities` for in-place round evolution. -/
theorem jordan_round_identities {m k : ℕ} (adv : Fin (m + k)) {gsA : List GateCode}
    (hgsA : ∀ g ∈ gsA, WellFormed (m + k) g)
    {ψ : Qubits m} (hψ : ‖ψ‖ = 1) {p : ℝ}
    (heig : acceptOpOfCodes m k adv gsA ψ = (p : ℂ) • ψ) :
    let U := Circuit.eval (Circuit.ofCodes (m + k) gsA)
    let Urev := Circuit.eval (Circuit.ofCodes (m + k) gsA.reverse)
    let P₁ := projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true)
    let P₀ := projOutcomes (fun y : Fin (m + k) → Bool ↦ ¬ (y adv = true))
    let Pinit := projOutcomes (fun y ↦ AgreeOff (witEmb m k) y (zeroBasis (m + k)))
    let Pnon := projOutcomes (fun y ↦ ¬ AgreeOff (witEmb m k) y (zeroBasis (m + k)))
    let v₁ := initEmb m k ψ
    let w₀ := Pnon (Urev (P₁ (U v₁)))
    0 ≤ p ∧ p ≤ 1 ∧ ‖v₁‖ ^ 2 = 1 ∧ ‖P₁ (U v₁)‖ ^ 2 = p ∧ ‖w₀‖ ^ 2 = p * (1 - p) ∧
    Pinit (Urev (P₁ (U v₁))) = (p : ℂ) • v₁ ∧
    Pnon (Urev (P₁ (U v₁))) = w₀ ∧
    Pinit (Urev (P₀ (U v₁))) = ((1 - p : ℝ) : ℂ) • v₁ ∧
    Pnon (Urev (P₀ (U v₁))) = (-1 : ℂ) • w₀ ∧
    Pinit (Urev (P₁ (U w₀))) = ((p * (1 - p) : ℝ) : ℂ) • v₁ ∧
    Pnon (Urev (P₁ (U w₀))) = ((1 - p : ℝ) : ℂ) • w₀ ∧
    Pinit (Urev (P₀ (U w₀))) = (-(p * (1 - p) : ℝ) : ℂ) • v₁ ∧
    Pnon (Urev (P₀ (U w₀))) = (p : ℂ) • w₀ := by
  intro U Urev P₁ P₀ Pinit Pnon v₁ w₀
  have hv₁_norm : ‖v₁‖ = 1 := by rw [(initEmb m k).norm_map, hψ]
  have hp_eq : p = measureProb (U v₁) (univ.filter fun y ↦ y adv = true) := by
    have hre := re_inner_acceptOpOfCodes m k adv gsA ψ
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ] at hre
    simpa [U, v₁] using hre
  have hp0 : 0 ≤ p := hp_eq ▸ measureProb_nonneg _ _
  have hp1 : p ≤ 1 := by
    rw [hp_eq]
    refine (measureProb_le_measureProb_univ _ _).trans_eq ?_
    rw [measureProb_univ, U.norm_map, hv₁_norm, one_pow]
  have hnorm_P₁ : ‖P₁ (U v₁)‖ ^ 2 = p := by
    rw [norm_projOutcomes_sq, hp_eq]
  have h1 : Pinit (Urev (P₁ (U v₁))) = (p : ℂ) • v₁ := by
    have h := initEmb_acceptOpOfCodes_eq adv hgsA ψ
    rw [heig, map_smul] at h
    exact h.symm
  have hsplit_init (φ : Qubits (m + k)) : Pinit φ + Pnon φ = φ :=
    projOutcomes_add_projOutcomes_not _ φ
  have hsum_v₁ : Urev (P₁ (U v₁)) = (p : ℂ) • v₁ + w₀ := by
    rw [← h1]
    exact (hsplit_init _).symm
  have horth_init (φ₁ φ₂ : Qubits (m + k)) : ⟪Pinit φ₁, Pnon φ₂⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    refine sum_eq_zero fun y _ ↦ ?_
    by_cases hy : AgreeOff (witEmb m k) y (zeroBasis (m + k)) <;>
      simp [Pinit, Pnon, projOutcomes_apply, hy]
  have hnorm_w₀ : ‖w₀‖ ^ 2 = p * (1 - p) := by
    have hnorm_tot : ‖Urev (P₁ (U v₁))‖ ^ 2 = p := by
      rw [Urev.norm_map, hnorm_P₁]
    have hpyth : ‖(p : ℂ) • v₁ + w₀‖ ^ 2 = ‖(p : ℂ) • v₁‖ ^ 2 + ‖w₀‖ ^ 2 := by
      have horth : ⟪(p : ℂ) • v₁, w₀⟫_ℂ = 0 := by
        rw [← h1]
        exact horth_init _ _
      rw [norm_add_sq (𝕜 := ℂ), horth]
      simp
    rw [hsum_v₁, hpyth, norm_smul, Complex.norm_real, Real.norm_of_nonneg hp0, hv₁_norm,
      mul_one] at hnorm_tot
    linarith
  have hv₁_init : Pinit v₁ = v₁ := by
    ext y
    simp only [Pinit, projOutcomes_apply, v₁, initEmb, embedState_apply]
    split_ifs <;> rfl
  have hv₁_non : Pnon v₁ = 0 := by
    have := hsplit_init v₁
    rw [hv₁_init] at this
    exact add_left_cancel (this.trans (add_zero v₁).symm)
  have hUrev_sum : Urev (P₁ (U v₁)) + Urev (P₀ (U v₁)) = v₁ := by
    rw [← map_add, projOutcomes_add_projOutcomes_not]
    exact Circuit.eval_ofCodes_reverse hgsA v₁
  have hsum_P₀ : Urev (P₀ (U v₁)) = ((1 - p : ℝ) : ℂ) • v₁ + (-1 : ℂ) • w₀ := by
    have : Urev (P₀ (U v₁)) = v₁ - ((p : ℂ) • v₁ + w₀) :=
      eq_sub_of_add_eq' (hsum_v₁ ▸ hUrev_sum)
    rw [this]
    ext y
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have h3 : Pinit (Urev (P₀ (U v₁))) = ((1 - p : ℝ) : ℂ) • v₁ := by
    rw [hsum_P₀, map_add, map_smul, map_smul, hv₁_init,
      show Pinit w₀ = 0 from by
        dsimp [w₀, Pinit, Pnon]
        rw [projOutcomes_projOutcomes]
        ext y; simp]
    simp
  have h4 : Pnon (Urev (P₀ (U v₁))) = (-1 : ℂ) • w₀ := by
    rw [hsum_P₀, map_add, map_smul, map_smul, hv₁_non,
      show Pnon w₀ = w₀ from by
        dsimp [w₀, Pnon]; rw [projOutcomes_projOutcomes]; simp]
    simp
  have hUw₀ : U w₀ = ((1 - p : ℝ) : ℂ) • P₁ (U v₁) - (p : ℂ) • P₀ (U v₁) := by
    have happl : U (Urev (P₁ (U v₁))) = P₁ (U v₁) :=
      Circuit.eval_ofCodes_of_reverse hgsA _
    rw [hsum_v₁, map_add, map_smul] at happl
    have hw : U w₀ = P₁ (U v₁) - (p : ℂ) • U v₁ := eq_sub_of_add_eq' happl
    rw [hw]
    ext y
    by_cases hy : y adv = true
    · simp [P₁, P₀, projOutcomes_apply, hy]; ring
    · simp [P₁, P₀, projOutcomes_apply, hy]
  have hP₁_Uw₀ : P₁ (U w₀) = ((1 - p : ℝ) : ℂ) • P₁ (U v₁) := by
    rw [hUw₀, map_sub, map_smul, map_smul]
    have hidem : P₁ (P₁ (U v₁)) = P₁ (U v₁) := by
      dsimp [P₁]; rw [projOutcomes_projOutcomes]; simp
    have horth : P₁ (P₀ (U v₁)) = 0 := by
      dsimp [P₁, P₀]; rw [projOutcomes_projOutcomes]; ext y; simp
    rw [hidem, horth, smul_zero, sub_zero]
  have hP₀_Uw₀ : P₀ (U w₀) = (-(p : ℂ)) • P₀ (U v₁) := by
    rw [hUw₀, map_sub, map_smul, map_smul]
    have horth : P₀ (P₁ (U v₁)) = 0 := by
      dsimp [P₁, P₀]; rw [projOutcomes_projOutcomes]; ext y; simp
    have hidem : P₀ (P₀ (U v₁)) = P₀ (U v₁) := by
      dsimp [P₀]; rw [projOutcomes_projOutcomes]; simp
    rw [horth, hidem, smul_zero, zero_sub, neg_smul]
  have h5 : Pinit (Urev (P₁ (U w₀))) = ((p * (1 - p) : ℝ) : ℂ) • v₁ := by
    rw [hP₁_Uw₀, map_smul, map_smul, h1, smul_smul]
    congr 1; push_cast; ring
  have h6 : Pnon (Urev (P₁ (U w₀))) = ((1 - p : ℝ) : ℂ) • w₀ := by
    rw [hP₁_Uw₀, map_smul, map_smul]
  have h7 : Pinit (Urev (P₀ (U w₀))) = (-(p * (1 - p) : ℝ) : ℂ) • v₁ := by
    rw [hP₀_Uw₀, map_smul, map_smul, h3, smul_smul]
    congr 1; push_cast; ring
  have h8 : Pnon (Urev (P₀ (U w₀))) = (p : ℂ) • w₀ := by
    rw [hP₀_Uw₀, map_smul, map_smul, h4, smul_smul]
    congr 1; ring
  exact ⟨hp0, hp1, by rw [hv₁_norm, one_pow], hnorm_P₁, hnorm_w₀,
    h1, rfl, h3, h4, h5, h6, h7, h8⟩

/-! ### 4. EPR preparation of the maximally mixed witness state -/

/-- Hadamard + CNOT gate codes preparing `m` Bell pairs between witness wires `o .. o + m - 1`
and fresh purification wires `W .. W + m - 1` on a `(W + m)`-qubit register. -/
def eprMixCodes (o W m : ℕ) : List GateCode :=
  hadamardCodes W m ++ (List.range m).map fun i ↦ (false, o + i, [W + i])

/-- `eprMixCodes` consists of well-formed gates on `W + m` qubits when `o + m ≤ W`. -/
theorem wellFormed_eprMixCodes {o W m : ℕ} (ho : o + m ≤ W) :
    ∀ g ∈ eprMixCodes o W m, WellFormed (W + m) g := by
  intro g hg
  rw [eprMixCodes, List.mem_append] at hg
  rcases hg with hg | hg
  · exact wellFormed_hadamardCodes (Nat.le_refl (W + m)) g hg
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi
    exact ⟨by simp, by simp; omega, by simp; omega⟩

/-- `eprMixCodes` has exactly `m` Hadamard gates. -/
theorem hadamardCount_eprMixCodes (o W m : ℕ) :
    hadamardCount (eprMixCodes o W m) = m := by
  rw [eprMixCodes, hadamardCount_eq_countP, List.countP_append, hadamardCodes,
    List.countP_eq_length.mpr (by intro g hg; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg; rfl),
    List.length_map, List.length_range,
    List.countP_eq_zero.mpr (by intro g hg; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; simp),
    add_zero]

/-- `eprMixCodes` is computable in polynomial time from unary `o, W, m`. -/
theorem computableInPolyTime_eprMixCodes {γ : Type} {enc : γ ↪ List Bool}
    {o W m : γ → ℕ}
    (ho : ComputableInPolyTime o enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun c ↦ eprMixCodes (o c) (W c) (m c)) enc (encList encGateCode) := by
  have hh := computableInPolyTime_hadamardCodes hW hm
  unfold eprMixCodes
  fun_prop

/-- **Running a `W`-qubit circuit after `eprMixCodes` averages the outcome probability uniformly
(`1 / 2^m`) over any orthonormal basis `b` of `Qubits m`.** -/
theorem measureProb_eprMixCodes_eq_avg_orthonormal {o W m : ℕ} (ho : o + m ≤ W)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, WellFormed W g)
    (x : List Bool) (hx : x.length ≤ o)
    (S : Finset (Fin W → Bool))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (Qubits m)) :
    measureProb
        (Circuit.run (Circuit.ofCodes (W + m) (eprMixCodes o W m ++ gs)) (inputState (W + m) x))
        (univ.filter fun Y : Fin (W + m) → Bool ↦
          (Y ∘ blockEmb 0 (by omega)) ∈ S) =
      (∑ i : ι,
        measureProb
          (Circuit.eval (Circuit.ofCodes W gs)
            (embedState (blockEmb o ho) (inputState W x) (b i))) S) /
        (2 : ℝ) ^ m := by
  have hW_le : 0 + W ≤ W + m := by omega
  have hpure_zero : ∀ i : Fin m,
      inputState (W + m) x (blockEmb W (Nat.le_refl (W + m)) i) = false := by
    intro i
    rw [← readBit_fin (inputState (W + m) x) (blockEmb W (Nat.le_refl (W + m)) i),
      blockEmb_apply_val]
    exact readBit_inputState_of_le (by omega)
  let cnotPart : List GateCode := (List.range m).map fun i ↦ (false, o + i, [W + i])
  have hcnot_cl : IsClassical (W + m) cnotPart := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi
    exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
  have hcnot_ket (z : Fin m → Bool) :
      classicalRun cnotPart (glue (blockEmb W (Nat.le_refl (W + m))) z (inputState (W + m) x)) =
        glue (blockEmb 0 hW_le) (glue (blockEmb o ho) z (inputState W x))
          (glue (blockEmb W (Nat.le_refl (W + m))) z (zeroBasis (W + m))) := by
    have hlt : ∀ g ∈ cnotPart, GateCode.target g < W + m := by
      intro g hg; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hi; dsimp; omega
    have hnd : (cnotPart.map GateCode.target).Nodup := by
      rw [List.map_map]
      exact List.nodup_range.map fun i j hij ↦ by dsimp at hij; omega
    have hread : ∀ g ∈ cnotPart, ∀ g' ∈ cnotPart, GateCode.target g ∉ GateCode.controls g' := by
      intro g hg g' hg'
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
      have := List.mem_range.mp hi
      simp; omega
    refine funext_readBit fun c ↦ ?_
    by_cases hco : o ≤ c ∧ c < o + m
    · have hg_mem : ((false, o + (c - o), [W + (c - o)]) : GateCode) ∈ cnotPart :=
        List.mem_map.mpr ⟨c - o, List.mem_range.mpr (by omega), rfl⟩
      have hval := readBit_classicalRun_of_mem hlt hnd hread
        (glue (blockEmb W (Nat.le_refl (W + m))) z (inputState (W + m) x)) hg_mem
      simp only [target_mk, show o + (c - o) = c by omega, controls_mk, List.all_cons,
        List.all_nil, Bool.and_true] at hval
      rw [hval]
      have hinit_c : readBit (glue (blockEmb W (Nat.le_refl (W + m))) z (inputState (W + m) x)) c =
          false := by
        rw [readBit_glue_of_forall_ne _ _ _ (fun j hj ↦ by simp at hj; omega),
          readBit_inputState_of_le (by omega)]
      have hctrl : readBit (glue (blockEmb W (Nat.le_refl (W + m))) z (inputState (W + m) x))
          (W + (c - o)) = z ⟨c - o, by omega⟩ := by
        rw [readBit_of_lt _ (by omega)]
        have : (⟨W + (c - o), by omega⟩ : Fin (W + m)) =
            blockEmb W (Nat.le_refl (W + m)) ⟨c - o, by omega⟩ := Fin.ext (by simp; omega)
        rw [this, glue_apply_emb]
      rw [hinit_c, hctrl, Bool.false_xor, readBit_of_lt _ (by omega)]
      have hc1 : (⟨c, by omega⟩ : Fin (W + m)) = blockEmb 0 hW_le ⟨c, by omega⟩ := Fin.ext (by simp)
      have hc2 : (⟨c, by omega⟩ : Fin W) = blockEmb o ho ⟨c - o, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hc1, glue_apply_emb, hc2, glue_apply_emb]
    · rw [readBit_classicalRun_of_forall_ne (fun g hg h ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        have := List.mem_range.mp hi; dsimp at h; omega)]
      by_cases hcW : c < W
      · rw [readBit_glue_of_forall_ne _ _ _ (fun j hj ↦ by simp at hj; omega),
          readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
        have hc1 : (⟨c, by omega⟩ : Fin (W + m)) = blockEmb 0 hW_le ⟨c, hcW⟩ := Fin.ext (by simp)
        rw [hc1, glue_apply_emb, glue_of_not _ _ _ (fun j hj ↦ by
          have := congrArg Fin.val hj; simp at this; omega)]
        rfl
      · by_cases hctot : c < W + m
        · rw [readBit_of_lt _ hctot, readBit_of_lt _ hctot,
            glue_of_not (blockEmb 0 hW_le) _ _ (fun j hj ↦ by
              have := congrArg Fin.val hj; simp at this; omega)]
          have hc_emb : (⟨c, hctot⟩ : Fin (W + m)) =
              blockEmb W (Nat.le_refl (W + m)) ⟨c - W, by omega⟩ := Fin.ext (by simp; omega)
          rw [hc_emb, glue_apply_emb, glue_apply_emb]
        · rw [readBit_of_le _ (not_lt.mp hctot), readBit_of_le _ (not_lt.mp hctot)]
  -- Evaluate `eprMixCodes ++ gs` on `inputState (W + m) x`.
  have hrun_eq :
      Circuit.run (Circuit.ofCodes (W + m) (eprMixCodes o W m ++ gs)) (inputState (W + m) x) =
        ∑ z : Fin m → Bool,
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m •
            embedState (blockEmb 0 hW_le)
              (glue (blockEmb W (Nat.le_refl (W + m))) z (zeroBasis (W + m)))
              (Circuit.eval (Circuit.ofCodes W gs)
                (embedState (blockEmb o ho) (inputState W x) (ket z))) := by
    rw [Circuit.run, eprMixCodes, List.append_assoc, Circuit.ofCodes_append, Circuit.eval_append,
      eval_hadamardCodes_ket (Nat.le_refl (W + m)) _ hpure_zero,
      Circuit.ofCodes_append, Circuit.eval_append, map_sum, map_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, map_smul, Circuit.eval_ofCodes_ket hcnot_cl, hcnot_ket z,
      embedState_ket, ← embedState_ket (blockEmb 0 hW_le),
      eval_workspace_ofCodes (Nat.le_add_right W m) hgs]
  rw [hrun_eq, measureProb]
  -- Orthogonal purification branches `z : Fin m → Bool` separate cleanly.
  have hpoint (Y : Fin (W + m) → Bool) :
      ‖(∑ z : Fin m → Bool,
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m •
            embedState (blockEmb 0 hW_le)
              (glue (blockEmb W (Nat.le_refl (W + m))) z (zeroBasis (W + m)))
              (Circuit.eval (Circuit.ofCodes W gs)
                (embedState (blockEmb o ho) (inputState W x) (ket z)))).ofLp Y‖ ^ 2 =
        ((2 : ℝ) ^ m)⁻¹ *
          ‖(Circuit.eval (Circuit.ofCodes W gs)
            (embedState (blockEmb o ho) (inputState W x)
              (ket (fun i : Fin m ↦ Y ⟨W + i.val, by omega⟩)))).ofLp
            (Y ∘ blockEmb 0 hW_le)‖ ^ 2 := by
    let zY : Fin m → Bool := fun i ↦ Y ⟨W + i.val, by omega⟩
    have ha_iff (z : Fin m → Bool) :
        AgreeOff (blockEmb 0 hW_le) Y
          (glue (blockEmb W (Nat.le_refl (W + m))) z (zeroBasis (W + m))) ↔ z = zY := by
      constructor
      · intro ha
        funext i
        have h1 := ha ⟨W + i.val, by omega⟩ (fun j hj ↦ by
          have := congrArg Fin.val hj; simp at this; have := j.2; omega)
        have h2 : (⟨W + i.val, by omega⟩ : Fin (W + m)) =
            blockEmb W (Nat.le_refl (W + m)) i := Fin.ext (by simp; omega)
        exact ((congrArg (glue (blockEmb W (Nat.le_refl (W + m))) z (zeroBasis (W + m)))
          h2.symm).trans h1.symm).symm.trans (glue_apply_emb _ _ _ i) |> Eq.symm
      · rintro rfl q hq
        have hge : W ≤ q.val := by
          by_contra hlt
          exact hq ⟨q.val, Nat.lt_of_not_ge hlt⟩ (Fin.ext (by simp))
        have h2 : q = blockEmb W (Nat.le_refl (W + m)) ⟨q.val - W, by omega⟩ :=
          Fin.ext (by simp; omega)
        conv_rhs => rw [h2, glue_apply_emb]
        simp [zY, show W + (q.val - W) = q.val by omega]
    rw [WithLp.ofLp_sum, Finset.sum_apply,
      sum_eq_single zY (fun z _ hz ↦ by
        rw [WithLp.ofLp_smul, Pi.smul_apply, embedState_apply]
        simp only [mt (ha_iff z).mp hz, ↓reduceIte, smul_zero]) (by simp)]
    rw [WithLp.ofLp_smul, Pi.smul_apply, embedState_apply]
    simp only [(ha_iff zY).mpr rfl, ↓reduceIte, smul_eq_mul]
    rw [norm_mul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg 2), ← pow_mul, mul_comm m 2, pow_mul, inv_pow,
      Real.sq_sqrt (by norm_num), inv_pow]
  simp_rw [hpoint]
  rw [← mul_sum]
  -- Sum over `Y = (u : Fin W → Bool, z : Fin m → Bool)` and apply basis invariance of `tr(L† L)`.
  let L : Qubits m →ₗ[ℂ] EuclideanSpace ℂ S :=
    restrictOutcomes S ∘ₗ
      (Circuit.eval (Circuit.ofCodes W gs)).toLinearMap ∘ₗ
      (embedState (blockEmb o ho) (inputState W x)).toLinearMap
  have hnorm_L (φ : Qubits m) :
      measureProb (Circuit.eval (Circuit.ofCodes W gs)
        (embedState (blockEmb o ho) (inputState W x) φ)) S =
        RCLike.re ⟪φ, (L.adjoint ∘ₗ L) φ⟫_ℂ := by
    rw [LinearMap.re_inner_adjoint_comp_self_apply]
    dsimp [L]
    rw [norm_restrictOutcomes_sq]
  let splitW : (Fin (W + m) → Bool) ≃ (Fin W → Bool) × (Fin m → Bool) :=
    { toFun := fun Y ↦ (Y ∘ blockEmb 0 hW_le, fun i ↦ Y ⟨W + i.val, by omega⟩)
      invFun := fun p q ↦ if h : q.val < W then p.1 ⟨q.val, h⟩ else p.2 ⟨q.val - W, by omega⟩
      left_inv := fun Y ↦ by
        funext q
        by_cases h : q.val < W
        · dsimp; rw [dite_eq_left h]; congr 1
        · dsimp; rw [dite_eq_right h]; congr 1; ext; dsimp; omega
      right_inv := fun ⟨u, z⟩ ↦ by
        ext i
        · simp [i.2]
        · simp [show ¬ (W + i.val < W) by omega] }
  have hsum_ket :
      (∑ Y ∈ univ.filter (fun Y : Fin (W + m) → Bool ↦ (Y ∘ blockEmb 0 hW_le) ∈ S),
          ‖(Circuit.eval (Circuit.ofCodes W gs)
            (embedState (blockEmb o ho) (inputState W x)
              (ket (fun i : Fin m ↦ Y ⟨W + i.val, by omega⟩)))).ofLp
            (Y ∘ blockEmb 0 hW_le)‖ ^ 2) =
        ∑ z : Fin m → Bool, measureProb
          (Circuit.eval (Circuit.ofCodes W gs)
            (embedState (blockEmb o ho) (inputState W x) (ket z))) S := by
    rw [sum_filter]
    refine (Fintype.sum_equiv splitW _
      (fun p : (Fin W → Bool) × (Fin m → Bool) ↦
        if p.1 ∈ S then
          ‖(Circuit.eval (Circuit.ofCodes W gs)
            (embedState (blockEmb o ho) (inputState W x) (ket p.2))).ofLp p.1‖ ^ 2
        else 0)
      (fun Y ↦ by simp [splitW])).trans ?_
    rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun z _ ↦ ?_
    simp [measureProb]
  have hket_eq_basis (z : Fin m → Bool) : ket z = EuclideanSpace.basisFun (Fin m → Bool) ℂ z := by
    ext w
    simp [EuclideanSpace.basisFun_apply, ket_apply, eq_comm]
  have htrace_eq :
      ∑ z : Fin m → Bool, RCLike.re ⟪ket z, (L.adjoint ∘ₗ L) (ket z)⟫_ℂ =
        ∑ i : ι, RCLike.re ⟪b i, (L.adjoint ∘ₗ L) (b i)⟫_ℂ := by
    simp_rw [hket_eq_basis, ← map_sum,
      ← LinearMap.trace_eq_sum_inner (L.adjoint ∘ₗ L) (EuclideanSpace.basisFun (Fin m → Bool) ℂ),
      ← LinearMap.trace_eq_sum_inner (L.adjoint ∘ₗ L) b]
  rw [hsum_ket]
  simp_rw [hnorm_L]
  rw [htrace_eq, div_eq_inv_mul]

-- Non-vacuity check: on 1 witness qubit and 1 ancilla qubit with identity circuit `[]`,
-- `mwCodes` accepts `|true⟩` (`p = 1`) with probability `> 0.45 * (1 - 2^(-1))` and rejects
-- `|false⟩` (`p = 0`) with probability `< 2^(-1)`.
example :
    let adv : Fin (1 + 1) := ⟨0, by omega⟩
    let bTrue : Qubits 1 := ket (fun _ ↦ true)
    let bFalse : Qubits 1 := ket (fun _ ↦ false)
    acceptOpOfCodes 1 1 adv [] bTrue = (1 : ℂ) • bTrue ∧
    acceptOpOfCodes 1 1 adv [] bFalse = (0 : ℂ) • bFalse := by
  intro adv bTrue bFalse
  constructor
  · apply ext_inner_left ℂ
    intro φ
    rw [acceptOpOfCodes, LinearMap.comp_apply, LinearMap.adjoint_inner_right, one_smul]
    have hmap (ψ : Qubits 1) :
        acceptMapOfCodes 1 1 adv [] ψ =
          projOutcomes (fun y : Fin 2 → Bool ↦ y adv = true) (initEmb 1 1 ψ) := by
      ext y
      simp [acceptMapOfCodes, Circuit.ofCodes_nil]
    rw [hmap φ, hmap bTrue, PiLp.inner_apply, PiLp.inner_apply]
    simp only [projOutcomes_apply, initEmb, embedState_apply]
    have hsum :
        (∑ y : Fin 2 → Bool,
          inner ℂ
            (if y adv = true then
              if AgreeOff (witEmb 1 1) y (zeroBasis 2) then φ.ofLp (y ∘ witEmb 1 1) else 0
            else 0)
            (if y adv = true then
              if AgreeOff (witEmb 1 1) y (zeroBasis 2) then bTrue.ofLp (y ∘ witEmb 1 1) else 0
            else 0)) =
        inner ℂ (φ.ofLp (fun _ ↦ true)) (bTrue.ofLp (fun _ ↦ true)) := by
      let y₁ : Fin 2 → Bool := ![true, false]
      rw [sum_eq_single y₁]
      · have ha : AgreeOff (witEmb 1 1) y₁ (zeroBasis 2) := by
          rw [agreeOff_witEmb_iff]
          intro i hi; obtain rfl : i = 0 := by omega
          rfl
        have hcomp : y₁ ∘ witEmb 1 1 = fun _ ↦ true := by funext i; fin_cases i; rfl
        simp [y₁, adv, ha, hcomp]
      · intro y _ hy
        by_cases h0 : y adv = true
        · by_cases ha : AgreeOff (witEmb 1 1) y (zeroBasis 2)
          · exfalso
            apply hy
            funext j
            fin_cases j
            · exact h0
            · have h1 := (agreeOff_witEmb_iff 1 1 y).mp ha 0 (by omega)
              rw [readBit_of_lt _ (by omega)] at h1
              exact h1
          · simp [h0, ha]
        · simp [h0]
      · simp
    rw [hsum,
      sum_eq_single (fun _ : Fin 1 ↦ true) (fun z _ hz ↦ by simp [bTrue, ket_apply, hz]) (by simp)]
  · apply ext_inner_left ℂ
    intro φ
    rw [acceptOpOfCodes, LinearMap.comp_apply, LinearMap.adjoint_inner_right, zero_smul,
      inner_zero_right]
    have hz : acceptMapOfCodes 1 1 adv [] bFalse = 0 := by
      have hinit : initEmb 1 1 bFalse = ket (fun _ ↦ false) := by
        dsimp only [bFalse]; rw [initEmb_ket]; congr 1; funext q; fin_cases q <;> rfl
      have hmap :
          acceptMapOfCodes 1 1 adv [] bFalse =
            projOutcomes (fun y : Fin 2 → Bool ↦ y adv = true) (ket (fun _ ↦ false)) := by
        ext y
        simp [acceptMapOfCodes, Circuit.ofCodes_nil, hinit]
      rw [hmap]
      ext y
      simp only [projOutcomes_apply, WithLp.ofLp_zero, Pi.zero_apply]
      split_ifs with h0
      · rw [ket_apply]
        exact ite_eq_right_iff.mpr fun hy ↦ by subst hy; exact Bool.noConfusion h0
      · rfl
    rw [hz, inner_zero_right]

end PaperLib.Computability.Quantum
