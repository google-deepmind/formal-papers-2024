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

public import Papers.arxiv_2403_09994.Prerequisites.Computability.Quantum.MarriottWatrous.Rounds

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Marriott–Watrous Strong In-Place Amplification and Witness-Preserving Post-Selection

This module formalizes in-place strong error reduction for quantum verification circuits
(Marriott and Watrous 2005, Section 3.2, Theorem 3.3) in two distinct forms under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), building on the shared Jordan-walk rounds
and exponential-moment bounds in `PaperLib.Computability.Quantum.MarriottWatrous.Rounds`:

1. **Canonical Marriott–Watrous strong error reduction (`mwStrongCodes`, output wire `mwMajWire`,
   width `mwPostBase`)**: executes `R` forward-backward rounds (`2 * R` passes) and outputs the
   strict majority `maj(z)` of the `2 * R` agreement indicators. For arbitrary `R : ℕ`:
   * On any unit eigenvector `ψ` of `acceptOpOfCodes` with eigenvalue `p`, acceptance equals
     `∑_{maj(z)} ∏ i, bernProb p (z i)` (`mwStrong_eigenbasis_measureProb`).
   * On **arbitrary** unit witnesses `ψ : Qubits m` (preserving witness length `m`), completeness
     `≥ a` (`1 / 2 ≤ a ≤ 1`) amplifies to `≥ 1 - (4 * a * (1 - a)) ^ R` (in particular
     `≥ 1 - (8 / 9) ^ R` for `a = 2 / 3`), and soundness `≤ b` (`0 ≤ b ≤ 1 / 2`) amplifies to
     `≤ (4 * b * (1 - b)) ^ R` (in particular `≤ (8 / 9) ^ R` for `b = 1 / 3`)
     (`mwStrong_amplification`).
2. **Witness-preserving post-selected amplification (`mwCodes`, output wire `mwAmpWire`, width
   `mwWidth`)**: appends one final forward pass of `gsA` (recording `y_{2R+1}`) and outputs the
   conjunction `maj(z) && y_{2R} && y_{2R+1}`. Post-selecting on `y_{2R} && y_{2R+1}` leaves the
   workspace in the coherent post-acceptance state `Π_adv U_A |ψ, 0^k⟩` of one forward pass, so
   any downstream circuit `gsB` on the `(n + m + k)`-qubit outer workspace satisfies the exact
   eigenbasis joint factorization `p * jointProb = mwAcceptProb * origJointProb` for arbitrary
   `R : ℕ` and `p ∈ [0, 1]` (`mw_eigenbasis_joint_factorization`). Because post-selection on
   `y_{2R} && y_{2R+1}` multiplies completeness by roughly `p / 2` (dropping completeness below
   `1 / 2`), `mwCodes` is a witness-preserving post-selected variant rather than standard
   Theorem 3.3 strong error reduction; `mw_eigenbasis_joint_measureProb_of_gap` and
   `mw_eigenbasis_joint_measureProb` give general `(a, b)` and `(9 / 10, 1 / 10)` specializations.

## Main definitions

* `PaperLib.Computability.Quantum.mwAmpWire`, `PaperLib.Computability.Quantum.mwWidth`,
  `PaperLib.Computability.Quantum.mwPostCodes`, `PaperLib.Computability.Quantum.mwCodes`:
  post-selected output wire, register width, classical postprocessing, and gate codes of the
  `(2 * R + 1)`-pass witness-preserving post-selected Marriott–Watrous circuit.

## Main results

* `PaperLib.Computability.Quantum.mwStrong_eigenbasis_measureProb`,
  `PaperLib.Computability.Quantum.mwStrong_amplification`: canonical Marriott–Watrous Theorem 3.3
  strong in-place amplification on eigenbases and arbitrary unit witnesses.
* `PaperLib.Computability.Quantum.wellFormed_mwCodes`,
  `PaperLib.Computability.Quantum.computableInPolyTime_mwCodes`,
  `PaperLib.Computability.Quantum.mwHadCount_eq`: gate well-formedness, uniform polynomial-time
  generation, and Hadamard gate count of `mwCodes`.
* `PaperLib.Computability.Quantum.mw_eigenbasis_joint_factorization`: arbitrary-`R`, arbitrary-`p`
  exact spectral-eigenbasis formula and joint factorization `p * jointProb = mwAcceptProb *
  origJointProb`.
* `PaperLib.Computability.Quantum.mw_eigenbasis_joint_measureProb_of_gap`,
  `PaperLib.Computability.Quantum.mw_eigenbasis_joint_measureProb`: arbitrary-`R` general gap
  `(a, b)` bounds and downstream `(9 / 10, 1 / 10)` specialization at `R = 6 * (q + 1)`.

## References

* C. Marriott and J. Watrous, *Quantum Arthur–Merlin games* (2005), Computational Complexity
  14(2), 122–152, Section 3.2, Theorem 3.3, doi:10.1007/s00037-005-0194-x.

## Tags

quantum circuits, QMA, Marriott-Watrous amplification, strong error reduction,
spectral factorization
-/

public section

namespace PaperLib.Computability.Quantum

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Finset
open _root_.Turing.MultiTapeTM (ComputableInPolyTime encList encPair encUnary)
open scoped InnerProductSpace

/-! ### 1. Canonical Marriott–Watrous strong in-place amplification (Theorem 3.3) -/

private lemma initState_shift_split {n m k W : ℕ} (hW : m + k ≤ W)
    (x : List Bool) (hx : x.length ≤ n) (ψ : Qubits m) :
    let Wtot := n + W
    let hwA0 : 0 + (m + k) ≤ W := by omega
    let h_wit : n + m ≤ Wtot := by omega
    let h_emb : n + W ≤ Wtot := le_rfl
    embedState (blockEmb n h_wit) (inputState Wtot x) ψ =
      embedState (blockEmb n h_emb) (inputState Wtot x)
        (embedState (blockEmb 0 hwA0) (zeroBasis W) (initEmb m k ψ)) := by
  intro Wtot hwA0 h_wit h_emb
  have hket (z : Fin m → Bool) :
      embedState (blockEmb n h_wit) (inputState Wtot x) (ket z) =
        embedState (blockEmb n h_emb) (inputState Wtot x)
          (embedState (blockEmb 0 hwA0) (zeroBasis W) (initEmb m k (ket z))) := by
    simp only [initEmb_ket, embedState_ket]
    congr 1; funext q
    by_cases hq : n ≤ q.val
    · have hq_sub : q = blockEmb n h_emb ⟨q.val - n, by omega⟩ :=
        Fin.ext (Nat.sub_add_cancel hq).symm
      conv_rhs => rw [hq_sub, glue_apply_emb]
      by_cases hqm : q.val < n + m
      · have hq_wit : q = blockEmb n h_wit ⟨q.val - n, by omega⟩ :=
          Fin.ext (Nat.sub_add_cancel hq).symm
        conv_lhs => rw [hq_wit, glue_apply_emb]
        have h1 : (⟨q.val - n, by omega⟩ : Fin W) = blockEmb 0 hwA0 ⟨q.val - n, by omega⟩ :=
          Fin.ext (by simp)
        have h2 : (⟨q.val - n, by omega⟩ : Fin (m + k)) = witEmb m k ⟨q.val - n, by omega⟩ :=
          Fin.ext (by simp)
        rw [h1, glue_apply_emb, h2, glue_apply_emb]
      · rw [glue_of_not _ _ _ (fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega)]
        have hxq : x.length ≤ q.val := by omega
        by_cases hqw : q.val - n < m + k
        · have h1 : (⟨q.val - n, by omega⟩ : Fin W) = blockEmb 0 hwA0 ⟨q.val - n, hqw⟩ :=
            Fin.ext (by simp)
          rw [h1, glue_apply_emb, glue_of_not _ _ _ (fun j hj ↦ by
            have := congrArg Fin.val hj; simp at this; omega), zeroBasis_apply]
          exact (readBit_fin (inputState Wtot x) q).symm.trans (readBit_inputState_of_le hxq)
        · rw [glue_of_not _ _ _ (fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega),
            zeroBasis_apply]
          exact (readBit_fin (inputState Wtot x) q).symm.trans (readBit_inputState_of_le hxq)
    · rw [glue_of_not _ _ _ (fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega),
        glue_of_not _ _ _ (fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega)]
  rw [← sum_smul_ket ψ]
  simp only [map_sum, map_smul, hket]

private lemma measureProb_embedState_shift {n W : ℕ} (x : List Bool)
    (w : Fin W) (φ : Qubits W) :
    measureProb (embedState (blockEmb n (le_refl (n + W))) (inputState (n + W) x) φ)
        (univ.filter fun Y : Fin (n + W) → Bool ↦
          Y ⟨n + w.val, Nat.add_lt_add_left w.2 n⟩ = true) =
      measureProb φ (univ.filter fun y : Fin W → Bool ↦ y w = true) := by
  let e : Fin W ↪ Fin (n + W) := blockEmb n (le_refl (n + W))
  rw [measureProb, measureProb, sum_filter, sum_filter]
  have hterm (Y : Fin (n + W) → Bool) :
      (if Y ⟨n + w.val, Nat.add_lt_add_left w.2 n⟩ = true then
        ‖(embedState e (inputState (n + W) x) φ).ofLp Y‖ ^ 2
      else 0) =
      if AgreeOff e Y (inputState (n + W) x) then
        if (Y ∘ e) w = true then ‖φ.ofLp (Y ∘ e)‖ ^ 2 else 0
      else 0 := by
    rw [embedState_apply]
    have hew : e w = ⟨n + w.val, Nat.add_lt_add_left w.2 n⟩ := Fin.ext (by simp [e]; omega)
    by_cases ha : AgreeOff e Y (inputState (n + W) x)
    · simp only [ha, ↓reduceIte, Function.comp_apply, hew]
    · by_cases hy : Y ⟨n + w.val, Nat.add_lt_add_left w.2 n⟩ = true <;> simp [ha, hy]
  rw [sum_congr rfl fun Y _ ↦ hterm Y, sum_agreeOff e (inputState (n + W) x)]
  simp only [glue_comp]

private lemma mwStrong_local_state {m k R : ℕ} (hk : 0 < k) (adv : Fin (m + k))
    {gsA : List GateCode} (hgsA : ∀ g ∈ gsA, WellFormed (m + k) g)
    {ψ : Qubits m} (hψ : ‖ψ‖ = 1) {p : ℝ}
    (heig : acceptOpOfCodes m k adv gsA ψ = (p : ℂ) • ψ) :
    let W := mwPostBase m k R
    let hwA0 : 0 + (m + k) ≤ W := by have := workspace_le_mwPostBase m k R; omega
    let U := Circuit.eval (Circuit.ofCodes (m + k) gsA)
    let Urev := Circuit.eval (Circuit.ofCodes (m + k) gsA.reverse)
    let P₁ := projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true)
    let Pnon := projOutcomes (fun y ↦ ¬ AgreeOff (witEmb m k) y (zeroBasis (m + k)))
    let v₁ := initEmb m k ψ
    let w₀ := Pnon (Urev (P₁ (U v₁)))
    let postMajAux (z : Fin (2 * R) → Bool) : Fin W → Bool :=
      classicalRun (mwMajPostCodes m k R) (mwRecConfig W m k (2 * R) (recBitsOfAgree (2 * R) z))
    ∃ γ : (Fin (2 * R) → Bool) → ℝ,
      Circuit.eval (Circuit.ofCodes W (mwStrongCodes m k adv.val R gsA))
          (embedState (blockEmb 0 hwA0) (zeroBasis W) v₁) =
        (∑ z : Fin (2 * R) → Bool,
          embedState (blockEmb 0 hwA0) (postMajAux z)
            ((γ z : ℂ) • (if walkEnd (2 * R) z then v₁ else w₀))) ∧
      ∀ z : Fin (2 * R) → Bool,
        ‖(γ z : ℂ) • (if walkEnd (2 * R) z then v₁ else w₀)‖ ^ 2 =
          ∏ i : Fin (2 * R), bernProb p (z i) := by
  intro W hwA0 U Urev P₁ Pnon v₁ w₀ postMajAux
  obtain ⟨γ, hrounds_eq, hrounds_norm⟩ :=
    mw_rounds_state (W := W) le_rfl hk adv hgsA hψ heig R le_rfl
  refine ⟨γ, ?_, hrounds_norm⟩
  rw [mwStrongCodes_eq, Circuit.ofCodes_append, Circuit.eval_append, hrounds_eq, map_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  refine Circuit.eval_ofCodes_embedState isClassical_mwMajPostCodes _ _ _ _ (fun w ↦ ?_) _
  refine classicalRun_glue _ (fun g hg i ↦ ?_) (fun g hg i ↦ ?_) w _
  · have hi2 : (blockEmb 0 hwA0 i).val < m + k := by simp [blockEmb_apply_val]
    have hge := (workspace_le_mwAgreeBase m k R).trans (mwMajPostCodes_mem_target_ge hg)
    dsimp only [GateCode.target] at hge
    omega
  · intro hmem
    have hi2 : (blockEmb 0 hwA0 i).val < m + k := by simp [blockEmb_apply_val]
    have hge := mwMajPostCodes_mem_controls_ge hg hmem
    omega

private lemma mwStrong_postMajAux_props {m k R : ℕ} :
    let W := mwPostBase m k R
    let hwA0 : 0 + (m + k) ≤ W := by have := workspace_le_mwPostBase m k R; omega
    let postMajAux (z : Fin (2 * R) → Bool) : Fin W → Bool :=
      classicalRun (mwMajPostCodes m k R) (mwRecConfig W m k (2 * R) (recBitsOfAgree (2 * R) z))
    (∀ z : Fin (2 * R) → Bool,
      postMajAux z ⟨mwMajWire m k R, mwMajWire_lt_mwPostBase m k R⟩ =
        decide (R < (univ.filter fun i : Fin (2 * R) ↦ z i = true).card)) ∧
    (∀ {z₁ z₂ : Fin (2 * R) → Bool} {Y : Fin W → Bool},
      AgreeOff (blockEmb 0 hwA0) Y (postMajAux z₁) →
      AgreeOff (blockEmb 0 hwA0) Y (postMajAux z₂) → z₁ = z₂) := by
  intro W hwA0 postMajAux
  have hcfg_eq (z : Fin (2 * R) → Bool) :
      mwRecConfig W m k (2 * R) (recBitsOfAgree (2 * R) z) =
        mwRecConfig W m k (2 * R + 1)
          (Fin.snoc (α := fun _ ↦ Bool) (recBitsOfAgree (2 * R) z) false) := by
    have h := mwRecConfig_update_succ (W := W) (m := m) (k := k) (R := R) le_rfl le_rfl
      (recBitsOfAgree (2 * R) z) false
    simpa using h
  refine ⟨fun z ↦ ?_, fun {z₁ z₂ Y} ha1 ha2 ↦ ?_⟩
  · have hmaj := (readBit_classicalRun_mwMajPostCodes (W := W) le_rfl z false).1
    dsimp only [postMajAux]
    rw [hcfg_eq z,
      ← readBit_fin (classicalRun (mwMajPostCodes m k R) _)
        ⟨mwMajWire m k R, mwMajWire_lt_mwPostBase m k R⟩]
    exact hmaj
  · refine recBitsOfAgree_injective (2 * R) (funext fun i ↦ ?_)
    let w := mwRecWire m k (i.val + 1)
    have hw_lt : w < W := mwRecWire_lt_mwPostBase (by omega)
    let q : Fin W := ⟨w, hw_lt⟩
    have hq_off : ∀ j : Fin (m + k), blockEmb 0 hwA0 j ≠ q := by
      intro j hj
      have := congrArg Fin.val hj
      simp only [blockEmb_apply_val, Nat.add_zero, q, w] at this
      have := j.2; have := workspace_le_mwRecWire m k (i.val + 1); omega
    have heq := (ha1 q hq_off).symm.trans (ha2 q hq_off)
    have hkeep (z : Fin (2 * R) → Bool) :
        postMajAux z q = mwRecConfig W m k (2 * R) (recBitsOfAgree (2 * R) z) q := by
      have hrec := (readBit_classicalRun_mwMajPostCodes (W := W) le_rfl z false).2.1 (i.val + 1)
        (by omega)
      dsimp only [postMajAux]
      rw [hcfg_eq z, ← readBit_fin (classicalRun (mwMajPostCodes m k R) _) q, hrec,
        ← hcfg_eq z]
      exact readBit_fin _ q
    rw [hkeep z₁, hkeep z₂] at heq
    have hq_eval (z : Fin (2 * R) → Bool) :
        mwRecConfig W m k (2 * R) (recBitsOfAgree (2 * R) z) q = recBitsOfAgree (2 * R) z i := by
      simpa [q, w, i.2] using mwRecConfig_apply_recWire_succ (W := W)
        (recBitsOfAgree (2 * R) z) hw_lt
    rw [hq_eval z₁, hq_eval z₂] at heq
    exact heq

private lemma inner_acceptMap_eq_inner_acceptOp {m k : ℕ} (adv : Fin (m + k))
    (gsA : List GateCode) (φ₁ φ₂ : Qubits m) :
    ⟪projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true)
        (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k φ₁)),
      projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true)
        (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k φ₂))⟫_ℂ =
      ⟪φ₁, acceptOpOfCodes m k adv gsA φ₂⟫_ℂ := by
  let T : Qubits m →ₗ[ℂ] Qubits (m + k) :=
    projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true) ∘ₗ
      (Circuit.eval (Circuit.ofCodes (m + k) gsA)).toLinearMap ∘ₗ
      (initEmb m k).toLinearMap
  let Q := acceptOpOfCodes m k adv gsA
  have hsym : Q.IsSymmetric := (isPositive_acceptOpOfCodes m k adv gsA).isSymmetric
  have hquad (φ : Qubits m) : ‖T φ‖ ^ 2 = RCLike.re ⟪φ, Q φ⟫_ℂ := by
    rw [re_inner_acceptOpOfCodes, ← norm_projOutcomes_sq]
    rfl
  have hre (x y : Qubits m) : RCLike.re ⟪T x, T y⟫_ℂ = RCLike.re ⟪x, Q y⟫_ℂ := by
    have h1 := hquad (x + y)
    have h2 := hquad x
    have h3 := hquad y
    rw [map_add, norm_add_sq (𝕜 := ℂ)] at h1
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, map_add, map_add, map_add] at h1
    have hxy : RCLike.re ⟪y, Q x⟫_ℂ = RCLike.re ⟪x, Q y⟫_ℂ := by
      rw [← hsym y x, ← inner_conj_symm x (Q y)]
      exact Complex.conj_re _
    linarith
  have him : RCLike.im ⟪T φ₁, T φ₂⟫_ℂ = RCLike.im ⟪φ₁, Q φ₂⟫_ℂ := by
    have h := hre φ₁ (Complex.I • φ₂)
    rw [map_smul, map_smul, inner_smul_right, inner_smul_right] at h
    simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h ⊢
    linarith
  exact Complex.ext (hre φ₁ φ₂) him

/-- **Canonical Marriott–Watrous eigenbasis formula (Theorem 3.3)**: for arbitrary `R : ℕ` and any
unit eigenvector `ψ` of `acceptOpOfCodes m k adv gsA` with eigenvalue `p`, running `mwStrongCodes`
on `|x⟩ ⊗ |ψ⟩ ⊗ |0…0⟩` produces `true` on `mwMajWire` with probability exactly
`∑_{maj(z)} ∏ i, bernProb p (z i)`. -/
theorem mwStrong_eigenbasis_measureProb {n m k R : ℕ} (hk : 0 < k)
    (adv : Fin (m + k)) {gsA : List GateCode} (hgsA : ∀ g ∈ gsA, WellFormed (m + k) g)
    (x : List Bool) (hx : x.length ≤ n)
    {ψ : Qubits m} (hψ : ‖ψ‖ = 1) {p : ℝ}
    (heig : acceptOpOfCodes m k adv gsA ψ = (p : ℂ) • ψ) :
    let Wtot := n + mwPostBase m k R
    let h_wit : n + m ≤ Wtot := by have := workspace_le_mwPostBase m k R; omega
    let initState := embedState (blockEmb n h_wit) (inputState Wtot x) ψ
    let stAfterMW := Circuit.eval
      (Circuit.ofCodes Wtot ((mwStrongCodes m k adv.val R gsA).map (GateCode.shift n))) initState
    let majWire : Fin Wtot :=
      ⟨n + mwMajWire m k R, Nat.add_lt_add_left (mwMajWire_lt_mwPostBase m k R) n⟩
    measureProb stAfterMW (univ.filter fun Y ↦ Y majWire = true) =
      ∑ z : Fin (2 * R) → Bool with R < (univ.filter fun i ↦ z i = true).card,
        ∏ i : Fin (2 * R), bernProb p (z i) := by
  intro Wtot h_wit initState stAfterMW majWire
  let W := mwPostBase m k R
  have hwA0 : 0 + (m + k) ≤ W := by have := workspace_le_mwPostBase m k R; omega
  have hwf := wellFormed_mwStrongCodes (R := R) hk adv.2 hgsA
  dsimp only [stAfterMW, initState]
  rw [initState_shift_split (workspace_le_mwPostBase m k R) x hx ψ,
    Circuit.ofCodes_map_shift (le_refl Wtot) hwf, Circuit.eval_mapWires_embedState,
    measureProb_embedState_shift x ⟨mwMajWire m k R, mwMajWire_lt_mwPostBase m k R⟩]
  obtain ⟨γ, hstate, hnorm⟩ := mwStrong_local_state (R := R) hk adv hgsA hψ heig
  obtain ⟨hmaj_bit, hdisj⟩ := mwStrong_postMajAux_props (m := m) (k := k) (R := R)
  let postMajAux (z : Fin (2 * R) → Bool) : Fin W → Bool :=
    classicalRun (mwMajPostCodes m k R) (mwRecConfig W m k (2 * R) (recBitsOfAgree (2 * R) z))
  let vec (z : Fin (2 * R) → Bool) : Qubits (m + k) :=
    (γ z : ℂ) • (if walkEnd (2 * R) z then initEmb m k ψ else
      projOutcomes (fun y ↦ ¬ AgreeOff (witEmb m k) y (zeroBasis (m + k)))
        (Circuit.eval (Circuit.ofCodes (m + k) gsA.reverse)
          (projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true)
            (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k ψ)))))
  let wMaj : Fin W := ⟨mwMajWire m k R, mwMajWire_lt_mwPostBase m k R⟩
  have hwMaj_off : ∀ i : Fin (m + k), blockEmb 0 hwA0 i ≠ wMaj := by
    intro i hi
    have := congrArg Fin.val hi
    simp only [blockEmb_apply_val, Nat.add_zero, wMaj] at this
    have := i.2; have := workspace_le_mwMajWire m k R; omega
  change measureProb (Circuit.eval (Circuit.ofCodes W (mwStrongCodes m k adv.val R gsA))
      (embedState (blockEmb 0 hwA0) (zeroBasis W) (initEmb m k ψ)))
    (univ.filter fun Y ↦ Y wMaj = true) = _
  have hstate' :
      Circuit.eval (Circuit.ofCodes W (mwStrongCodes m k adv.val R gsA))
          (embedState (blockEmb 0 hwA0) (zeroBasis W) (initEmb m k ψ)) =
        ∑ z : Fin (2 * R) → Bool, embedState (blockEmb 0 hwA0) (postMajAux z) (vec z) := hstate
  rw [hstate', measureProb]
  have hpoint (Y : Fin W → Bool) :
      ‖(∑ z : Fin (2 * R) → Bool, embedState (blockEmb 0 hwA0) (postMajAux z) (vec z)).ofLp Y‖ ^ 2 =
        ∑ z : Fin (2 * R) → Bool,
          ‖(embedState (blockEmb 0 hwA0) (postMajAux z) (vec z)).ofLp Y‖ ^ 2 := by
    by_cases hex : ∃ z₀ : Fin (2 * R) → Bool, AgreeOff (blockEmb 0 hwA0) Y (postMajAux z₀)
    · obtain ⟨z₀, hz₀⟩ := hex
      have hne0 (z : Fin (2 * R) → Bool) (hne : z ≠ z₀) :
          (embedState (blockEmb 0 hwA0) (postMajAux z) (vec z)).ofLp Y = 0 := by
        rw [embedState_apply]
        have hna : ¬ AgreeOff (blockEmb 0 hwA0) Y (postMajAux z) := fun ha ↦ hne (hdisj ha hz₀)
        simp [hna]
      rw [WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single z₀ (fun z _ hne ↦ hne0 z hne) (by simp),
        sum_eq_single z₀ (fun z _ hne ↦ by rw [hne0 z hne]; simp) (by simp)]
    · push Not at hex
      have hall0 (z : Fin (2 * R) → Bool) :
          (embedState (blockEmb 0 hwA0) (postMajAux z) (vec z)).ofLp Y = 0 := by
        rw [embedState_apply]; simp [hex z]
      rw [WithLp.ofLp_sum, Finset.sum_apply, sum_eq_zero (fun z _ ↦ hall0 z),
        sum_eq_zero (fun z _ ↦ by rw [hall0 z]; simp), norm_zero, sq, mul_zero]
  simp_rw [hpoint]
  rw [sum_comm]
  have hinner (z : Fin (2 * R) → Bool) :
      (∑ Y ∈ univ.filter (fun Y : Fin W → Bool ↦ Y wMaj = true),
          ‖(embedState (blockEmb 0 hwA0) (postMajAux z) (vec z)).ofLp Y‖ ^ 2) =
        if R < (univ.filter fun i ↦ z i = true).card then ∏ i, bernProb p (z i) else 0 := by
    rw [sum_filter]
    have hterm (Y : Fin W → Bool) :
        (if Y wMaj = true then ‖(embedState (blockEmb 0 hwA0) (postMajAux z) (vec z)).ofLp Y‖ ^ 2
        else 0) =
        if AgreeOff (blockEmb 0 hwA0) Y (postMajAux z) then
          if postMajAux z wMaj = true then ‖(vec z).ofLp (Y ∘ blockEmb 0 hwA0)‖ ^ 2 else 0
        else 0 := by
      rw [embedState_apply]
      by_cases ha : AgreeOff (blockEmb 0 hwA0) Y (postMajAux z)
      · simp only [ha, ↓reduceIte, ha wMaj hwMaj_off]
      · by_cases hy : Y wMaj = true <;> simp [ha, hy]
    rw [sum_congr rfl fun Y _ ↦ hterm Y, sum_agreeOff (blockEmb 0 hwA0) (postMajAux z)]
    have hmz : postMajAux z wMaj =
        decide (R < (univ.filter fun i : Fin (2 * R) ↦ z i = true).card) := hmaj_bit z
    simp only [glue_comp, hmz, decide_eq_true_eq]
    split_ifs with hcond
    · rw [← EuclideanSpace.norm_sq_eq]
      exact hnorm z
    · simp
  simp_rw [hinner]
  rw [← sum_filter]

/-- **Canonical Marriott–Watrous strong in-place amplification (`Theorem 3.3`)**: for arbitrary
round count `R : ℕ`, keeping the exact same `m`-qubit witness register:
1. **Completeness**: if `1 / 2 ≤ a ≤ 1` and some unit witness `ψ` is accepted by `gsA` with
   probability at least `a`, then some unit witness `ψ₀ : Qubits m` is accepted by `mwStrongCodes`
   with probability at least `1 - (4 * a * (1 - a)) ^ R` (in particular `≥ 1 - (8 / 9) ^ R` at
   `a = 2 / 3`).
2. **Soundness**: if `0 ≤ b ≤ 1 / 2` and every unit witness is accepted by `gsA` with probability
   at most `b`, then **every** unit witness `ψ : Qubits m` is accepted by `mwStrongCodes` with
   probability at most `(4 * b * (1 - b)) ^ R` (in particular `≤ (8 / 9) ^ R` at `b = 1 / 3`). -/
theorem mwStrong_amplification {n m k R : ℕ} (hk : 0 < k)
    (adv : Fin (m + k)) {gsA : List GateCode} (hgsA : ∀ g ∈ gsA, WellFormed (m + k) g)
    (x : List Bool) (hx : x.length ≤ n) :
    let Wtot := n + mwPostBase m k R
    let h_wit : n + m ≤ Wtot := by have := workspace_le_mwPostBase m k R; omega
    let majWire : Fin Wtot :=
      ⟨n + mwMajWire m k R, Nat.add_lt_add_left (mwMajWire_lt_mwPostBase m k R) n⟩
    let accProb (φ : Qubits m) : ℝ :=
      measureProb
        (Circuit.eval
          (Circuit.ofCodes Wtot ((mwStrongCodes m k adv.val R gsA).map (GateCode.shift n)))
          (embedState (blockEmb n h_wit) (inputState Wtot x) φ))
        (univ.filter fun Y ↦ Y majWire = true)
    (∀ a : ℝ, 1 / 2 ≤ a → a ≤ 1 →
      (∃ ψ : Qubits m, ‖ψ‖ = 1 ∧
        a ≤ measureProb (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k ψ))
          (univ.filter fun y ↦ y adv = true)) →
      ∃ ψ₀ : Qubits m, ‖ψ₀‖ = 1 ∧ 1 - (4 * a * (1 - a)) ^ R ≤ accProb ψ₀) ∧
    (∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 →
      (∀ ψ : Qubits m, ‖ψ‖ = 1 →
        measureProb (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k ψ))
          (univ.filter fun y ↦ y adv = true) ≤ b) →
      ∀ ψ : Qubits m, ‖ψ‖ = 1 → accProb ψ ≤ (4 * b * (1 - b)) ^ R) := by
  intro Wtot h_wit majWire accProb
  let Q := acceptOpOfCodes m k adv gsA
  have hsym : Q.IsSymmetric := (isPositive_acceptOpOfCodes m k adv gsA).isSymmetric
  let b := hsym.eigenvectorBasis (rfl : Module.finrank ℂ (Qubits m) = Module.finrank ℂ (Qubits m))
  let lam := hsym.eigenvalues (rfl : Module.finrank ℂ (Qubits m) = Module.finrank ℂ (Qubits m))
  have heig (j) : Q (b j) = (lam j : ℂ) • b j :=
    hsym.apply_eigenvectorBasis
      (rfl : Module.finrank ℂ (Qubits m) = Module.finrank ℂ (Qubits m)) j
  have horig_spec (φ : Qubits m) :
      measureProb (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k φ))
          (univ.filter fun y ↦ y adv = true) =
        ∑ j, ‖⟪b j, φ⟫_ℂ‖ ^ 2 * lam j := by
    rw [← re_inner_acceptOpOfCodes]
    have hrepr : φ = ∑ j, ⟪b j, φ⟫_ℂ • b j := (b.sum_repr' φ).symm
    have hinner : ⟪φ, Q φ⟫_ℂ = ∑ j, ((‖⟪b j, φ⟫_ℂ‖ ^ 2 * lam j : ℝ) : ℂ) := by
      conv_lhs => rw [hrepr]
      rw [map_sum, sum_inner]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum, sum_eq_single j]
      · rw [map_smul, heig j, inner_smul_left, inner_smul_right, inner_smul_right]
        have hnorm1 : ⟪b j, b j⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]; simp
        rw [hnorm1, mul_one, ← mul_assoc, RCLike.conj_mul]
        simp [Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]
      · intro j' _ hne
        rw [map_smul, heig j', inner_smul_left, inner_smul_right, inner_smul_right,
          b.orthonormal.2 hne.symm, mul_zero, mul_zero, mul_zero]
      · simp
    change RCLike.re ⟪φ, Q φ⟫_ℂ = _
    rw [hinner, ← Complex.ofReal_sum]
    exact Complex.ofReal_re _
  have hlam_eq (j) :
      lam j = measureProb (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k (b j)))
        (univ.filter fun y ↦ y adv = true) := by
    rw [horig_spec (b j), sum_eq_single j]
    · have h1 : ‖⟪b j, b j⟫_ℂ‖ = 1 := by rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]; simp
      rw [h1, one_pow, one_mul]
    · intro j' _ hne
      rw [b.orthonormal.2 hne, norm_zero, zero_pow two_ne_zero, zero_mul]
    · simp
  have hlam_bounds (j) : 0 ≤ lam j ∧ lam j ≤ 1 := by
    obtain ⟨h0, h1, _⟩ := jordan_round_identities adv hgsA (b.orthonormal.1 j) (heig j)
    exact ⟨h0, h1⟩
  refine ⟨fun a ha12 ha1 ⟨ψ, hψ, haψ⟩ ↦ ?_, fun b₀ hb0 hb12 hsound ψ hψ ↦ ?_⟩
  · have hsum_c : ∑ j, ‖⟪b j, ψ⟫_ℂ‖ ^ 2 = 1 := by
      simpa [hψ] using b.sum_sq_norm_inner_right ψ
    have hex_j : ∃ j₀, a ≤ lam j₀ := by
      by_contra hall
      push Not at hall
      have hpos : ∃ j₁, 0 < ‖⟪b j₁, ψ⟫_ℂ‖ ^ 2 := by
        by_contra h0; push Not at h0
        have : ∑ j, ‖⟪b j, ψ⟫_ℂ‖ ^ 2 = 0 :=
          sum_eq_zero fun j _ ↦ le_antisymm (h0 j) (sq_nonneg _)
        linarith
      obtain ⟨j₁, hj₁⟩ := hpos
      have hlt : ∑ j, ‖⟪b j, ψ⟫_ℂ‖ ^ 2 * lam j < a := by
        calc
          ∑ j, ‖⟪b j, ψ⟫_ℂ‖ ^ 2 * lam j
            < ∑ j, ‖⟪b j, ψ⟫_ℂ‖ ^ 2 * a :=
              sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hall j).le (sq_nonneg _))
                ⟨j₁, mem_univ _, mul_lt_mul_of_pos_left (hall j₁) hj₁⟩
          _ = a := by rw [← sum_mul, hsum_c, one_mul]
      rw [← horig_spec ψ] at hlt
      linarith
    obtain ⟨j₀, hj₀⟩ := hex_j
    refine ⟨b j₀, b.orthonormal.1 j₀, ?_⟩
    have hprob := mwStrong_eigenbasis_measureProb (n := n) (R := R) hk adv hgsA x hx
      (b.orthonormal.1 j₀) (heig j₀)
    have hmb := (mw_majority_probability_bounds (hlam_bounds j₀).1 (hlam_bounds j₀).2 R).1
      (ha12.trans hj₀)
    have hmono : 4 * lam j₀ * (1 - lam j₀) ≤ 4 * a * (1 - a) := by
      nlinarith [ha12, hj₀, (hlam_bounds j₀).2]
    have hpow_le : (4 * lam j₀ * (1 - lam j₀)) ^ R ≤ (4 * a * (1 - a)) ^ R :=
      pow_le_pow_left₀ (by nlinarith [(hlam_bounds j₀).1, (hlam_bounds j₀).2]) hmono R
    dsimp only [accProb]
    rw [hprob]
    linarith
  · let W := mwPostBase m k R
    have hwA0 : 0 + (m + k) ≤ W := by have := workspace_le_mwPostBase m k R; omega
    have hwf := wellFormed_mwStrongCodes (R := R) hk adv.2 hgsA
    let U := Circuit.eval (Circuit.ofCodes (m + k) gsA)
    let Urev := Circuit.eval (Circuit.ofCodes (m + k) gsA.reverse)
    let P₁ := projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true)
    let Pinit := projOutcomes (fun y ↦ AgreeOff (witEmb m k) y (zeroBasis (m + k)))
    let Pnon := projOutcomes (fun y ↦ ¬ AgreeOff (witEmb m k) y (zeroBasis (m + k)))
    let postMajAux (z : Fin (2 * R) → Bool) : Fin W → Bool :=
      classicalRun (mwMajPostCodes m k R) (mwRecConfig W m k (2 * R) (recBitsOfAgree (2 * R) z))
    let wMaj : Fin W := ⟨mwMajWire m k R, mwMajWire_lt_mwPostBase m k R⟩
    let L : Qubits m →ₗ[ℂ] Qubits W :=
      projOutcomes (fun Y : Fin W → Bool ↦ Y wMaj = true) ∘ₗ
        (Circuit.eval (Circuit.ofCodes W (mwStrongCodes m k adv.val R gsA))).toLinearMap ∘ₗ
        (embedState (blockEmb 0 hwA0) (zeroBasis W)).toLinearMap ∘ₗ
        (initEmb m k).toLinearMap
    have hacc_eq (φ : Qubits m) : accProb φ = ‖L φ‖ ^ 2 := by
      dsimp only [accProb, L]
      rw [initState_shift_split (workspace_le_mwPostBase m k R) x hx φ,
        Circuit.ofCodes_map_shift (le_refl Wtot) hwf, Circuit.eval_mapWires_embedState,
        measureProb_embedState_shift x wMaj, ← norm_projOutcomes_sq]
      rfl
    have horth_w₀ {j₁ j₂} (hne : j₁ ≠ j₂) :
        ⟪Pnon (Urev (P₁ (U (initEmb m k (b j₁))))),
          Pnon (Urev (P₁ (U (initEmb m k (b j₂)))))⟫_ℂ = 0 := by
      obtain ⟨_, _, _, _, _, hj1, _, _, _, _, _, _, _⟩ :=
        jordan_round_identities adv hgsA (b.orthonormal.1 j₁) (heig j₁)
      obtain ⟨_, _, _, _, _, hj2, _, _, _, _, _, _, _⟩ :=
        jordan_round_identities adv hgsA (b.orthonormal.1 j₂) (heig j₂)
      have hsplit (j) :
          Urev (P₁ (U (initEmb m k (b j)))) =
            Pinit (Urev (P₁ (U (initEmb m k (b j))))) +
              Pnon (Urev (P₁ (U (initEmb m k (b j))))) :=
        (projOutcomes_add_projOutcomes_not _ _).symm
      have htot_inner :
          ⟪Urev (P₁ (U (initEmb m k (b j₁)))), Urev (P₁ (U (initEmb m k (b j₂))))⟫_ℂ = 0 := by
        rw [LinearIsometryEquiv.inner_map_map,
          inner_acceptMap_eq_inner_acceptOp adv gsA (b j₁) (b j₂)]
        change ⟪b j₁, Q (b j₂)⟫_ℂ = 0
        rw [heig j₂, inner_smul_right, b.orthonormal.2 hne, mul_zero]
      have horth_pn (φ₁ φ₂ : Qubits (m + k)) : ⟪Pinit φ₁, Pnon φ₂⟫_ℂ = 0 := by
        rw [PiLp.inner_apply]
        refine sum_eq_zero fun y _ ↦ ?_
        by_cases hy : AgreeOff (witEmb m k) y (zeroBasis (m + k)) <;>
          simp [Pinit, Pnon, projOutcomes_apply, hy]
      have horth_np (φ₁ φ₂ : Qubits (m + k)) : ⟪Pnon φ₁, Pinit φ₂⟫_ℂ = 0 := by
        rw [← inner_conj_symm, horth_pn, map_zero]
      rw [hsplit j₁, hsplit j₂, inner_add_left, inner_add_right, inner_add_right,
        horth_pn, horth_np, add_zero, zero_add, hj1, hj2, inner_smul_left, inner_smul_right,
        LinearIsometry.inner_map_map, b.orthonormal.2 hne] at htot_inner
      simpa using htot_inner
    have horth_L {j₁ j₂} (hne : j₁ ≠ j₂) : ⟪L (b j₁), L (b j₂)⟫_ℂ = 0 := by
      obtain ⟨γ₁, hst₁, _⟩ :=
        mwStrong_local_state (R := R) hk adv hgsA (b.orthonormal.1 j₁) (heig j₁)
      obtain ⟨γ₂, hst₂, _⟩ :=
        mwStrong_local_state (R := R) hk adv hgsA (b.orthonormal.1 j₂) (heig j₂)
      obtain ⟨_, hdisj⟩ := mwStrong_postMajAux_props (m := m) (k := k) (R := R)
      change ⟪projOutcomes (fun Y ↦ Y wMaj = true)
          (Circuit.eval (Circuit.ofCodes W (mwStrongCodes m k adv.val R gsA))
            (embedState (blockEmb 0 hwA0) (zeroBasis W) (initEmb m k (b j₁)))),
        projOutcomes (fun Y ↦ Y wMaj = true)
          (Circuit.eval (Circuit.ofCodes W (mwStrongCodes m k adv.val R gsA))
            (embedState (blockEmb 0 hwA0) (zeroBasis W) (initEmb m k (b j₂))))⟫_ℂ = 0
      rw [hst₁, hst₂, map_sum, map_sum, sum_inner]
      refine sum_eq_zero fun z₁ _ ↦ ?_
      rw [inner_sum]
      refine sum_eq_zero fun z₂ _ ↦ ?_
      by_cases hz : z₁ = z₂
      · subst hz
        rw [PiLp.inner_apply]
        let v1 : Qubits (m + k) := (γ₁ z₁ : ℂ) • (if walkEnd (2 * R) z₁ then initEmb m k (b j₁)
          else Pnon (Urev (P₁ (U (initEmb m k (b j₁))))))
        let v2 : Qubits (m + k) := (γ₂ z₁ : ℂ) • (if walkEnd (2 * R) z₁ then initEmb m k (b j₂)
          else Pnon (Urev (P₁ (U (initEmb m k (b j₂))))))
        have hterm (Y : Fin W → Bool) :
            ⟪(projOutcomes (fun Y ↦ Y wMaj = true)
                (embedState (blockEmb 0 hwA0) (postMajAux z₁) v1)).ofLp Y,
              (projOutcomes (fun Y ↦ Y wMaj = true)
                (embedState (blockEmb 0 hwA0) (postMajAux z₁) v2)).ofLp Y⟫_ℂ =
            if AgreeOff (blockEmb 0 hwA0) Y (postMajAux z₁) then
              if Y wMaj = true then
                ⟪v1.ofLp (Y ∘ blockEmb 0 hwA0), v2.ofLp (Y ∘ blockEmb 0 hwA0)⟫_ℂ
              else 0
            else 0 := by
          simp only [projOutcomes_apply, embedState_apply]
          by_cases ha : AgreeOff (blockEmb 0 hwA0) Y (postMajAux z₁)
          · by_cases hy : Y wMaj = true <;> simp [ha, hy]
          · by_cases hy : Y wMaj = true <;> simp [ha, hy]
        have hwMaj_off : ∀ i : Fin (m + k), blockEmb 0 hwA0 i ≠ wMaj := by
          intro i hi
          have := congrArg Fin.val hi
          simp only [blockEmb_apply_val, Nat.add_zero, wMaj] at this
          have := i.2; have := workspace_le_mwMajWire m k R; omega
        change ∑ Y : Fin W → Bool,
            ⟪(projOutcomes (fun Y ↦ Y wMaj = true)
                (embedState (blockEmb 0 hwA0) (postMajAux z₁) v1)).ofLp Y,
              (projOutcomes (fun Y ↦ Y wMaj = true)
                (embedState (blockEmb 0 hwA0) (postMajAux z₁) v2)).ofLp Y⟫_ℂ = 0
        rw [sum_congr rfl fun Y _ ↦ hterm Y, sum_agreeOff (blockEmb 0 hwA0) (postMajAux z₁)]
        simp only [glue_comp]
        by_cases hmw : postMajAux z₁ wMaj = true
        · have hglue_w (u : Fin (m + k) → Bool) :
              glue (blockEmb 0 hwA0) u (postMajAux z₁) wMaj = true := by
            rw [glue_of_not _ _ _ hwMaj_off, hmw]
          simp only [hglue_w, ↓reduceIte, ← PiLp.inner_apply, v1, v2, inner_smul_left,
            inner_smul_right]
          cases walkEnd (2 * R) z₁
          · simp [horth_w₀ hne]
          · simp [LinearIsometry.inner_map_map, b.orthonormal.2 hne]
        · have hglue_w (u : Fin (m + k) → Bool) :
              glue (blockEmb 0 hwA0) u (postMajAux z₁) wMaj ≠ true := by
            rw [glue_of_not _ _ _ hwMaj_off]; exact hmw
          exact sum_eq_zero fun u _ ↦ by simp [hglue_w u]
      · rw [PiLp.inner_apply]
        refine sum_eq_zero fun Y _ ↦ ?_
        dsimp only [W, postMajAux] at hdisj
        simp only [projOutcomes_apply, embedState_apply]
        by_cases hy : Y wMaj = true
        · by_cases ha1 : AgreeOff (blockEmb 0 hwA0) Y (postMajAux z₁)
          · have ha2 : ¬ AgreeOff (blockEmb 0 hwA0) Y (postMajAux z₂) := fun ha2 ↦ by
              dsimp only [postMajAux] at ha1 ha2
              exact hz (hdisj ha1 ha2)
            dsimp only [W, postMajAux] at ha2
            simp [hy, ha2]
          · dsimp only [W, postMajAux] at ha1
            simp [hy, ha1]
        · simp [hy]
    have hpyth : ‖L ψ‖ ^ 2 = ∑ j, ‖⟪b j, ψ⟫_ℂ‖ ^ 2 * ‖L (b j)‖ ^ 2 := by
      have hrepr : ψ = ∑ j, ⟪b j, ψ⟫_ℂ • b j := (b.sum_repr' ψ).symm
      rw [← @inner_self_eq_norm_sq ℂ]
      conv_lhs => rw [hrepr, map_sum, sum_inner]
      have hdiag :
          (∑ j, ⟪L (⟪b j, ψ⟫_ℂ • b j), ∑ j', L (⟪b j', ψ⟫_ℂ • b j')⟫_ℂ) =
            ∑ j, ((‖⟪b j, ψ⟫_ℂ‖ ^ 2 * ‖L (b j)‖ ^ 2 : ℝ) : ℂ) := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [inner_sum, sum_eq_single j]
        · rw [map_smul, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
            ← mul_assoc, RCLike.conj_mul]
          simp [Complex.ofReal_mul, Complex.ofReal_pow]
        · intro j' _ hne
          rw [map_smul, map_smul, inner_smul_left, inner_smul_right, horth_L hne.symm,
            mul_zero, mul_zero]
        · simp
      rw [hdiag, ← Complex.ofReal_sum]
      exact Complex.ofReal_re _
    have hsum_c : ∑ j, ‖⟪b j, ψ⟫_ℂ‖ ^ 2 = 1 := by
      simpa [hψ] using b.sum_sq_norm_inner_right ψ
    rw [hacc_eq ψ, hpyth]
    calc
      ∑ j, ‖⟪b j, ψ⟫_ℂ‖ ^ 2 * ‖L (b j)‖ ^ 2
        ≤ ∑ j, ‖⟪b j, ψ⟫_ℂ‖ ^ 2 * (4 * b₀ * (1 - b₀)) ^ R := by
          refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← hacc_eq (b j)]
          have hlj : lam j ≤ b₀ := by rw [hlam_eq j]; exact hsound (b j) (b.orthonormal.1 j)
          have hprob := mwStrong_eigenbasis_measureProb (n := n) (R := R) hk adv hgsA x hx
            (b.orthonormal.1 j) (heig j)
          have hmb := (mw_majority_probability_bounds (hlam_bounds j).1 (hlam_bounds j).2 R).2
            (hlj.trans hb12)
          have hmono : 4 * lam j * (1 - lam j) ≤ 4 * b₀ * (1 - b₀) := by
            nlinarith [(hlam_bounds j).1, hlj, hb12]
          have hpow_le : (4 * lam j * (1 - lam j)) ^ R ≤ (4 * b₀ * (1 - b₀)) ^ R :=
            pow_le_pow_left₀ (by nlinarith [(hlam_bounds j).1, (hlam_bounds j).2]) hmono R
          dsimp only [accProb]
          rw [hprob]
          exact hmb.trans hpow_le
      _ = (4 * b₀ * (1 - b₀)) ^ R := by rw [← sum_mul, hsum_c, one_mul]

/-! ### 2. Witness-preserving post-selected `(2 * R + 1)`-pass circuit -/

/-- Designated output wire of `mwCodes`, holding `maj(z) && y_{2R} && y_{2R+1}`. -/
def mwAmpWire (m k R : ℕ) : ℕ := mwPostBase m k R + 1

/-- Total register width of the witness-preserving post-selected circuit `mwCodes m k adv R gsA`. -/
def mwWidth (m k R : ℕ) : ℕ := mwPostBase m k R + 2

/-- Classical postprocessing codes for witness-preserving post-selected amplification:
`mwMajPostCodes` followed by the conjunction `maj(z) && y_{2R} && y_{2R+1}` into `mwAmpWire`. -/
def mwPostCodes (m k R : ℕ) : List GateCode :=
  mwMajPostCodes m k R ++
  [(false, mwPostBase m k R, [mwMajWire m k R, mwRecWire m k (2 * R)]),
    (false, mwAmpWire m k R, [mwPostBase m k R, mwRecWire m k (2 * R + 1)])]

/-- **Witness-preserving post-selected Marriott–Watrous circuit**: initialize `y_0 = true`, run `R`
forward-backward rounds, run one final forward pass of `gsA` recording `y_{2R+1}`, and run
`mwPostCodes` to output `maj(z) && y_{2R} && y_{2R+1}` on `mwAmpWire`. -/
def mwCodes (m k adv R : ℕ) (gsA : List GateCode) : List GateCode :=
  [(false, mwRecWire m k 0, [])] ++
    ((List.range R).flatMap fun j ↦ mwRoundCodes m k adv j gsA) ++
    (gsA ++ [(false, mwRecWire m k (2 * R + 1), [adv])]) ++
    mwPostCodes m k R

/-- `mwPostBase m k R ≤ mwWidth m k R`. -/
theorem mwPostBase_le_mwWidth (m k R : ℕ) : mwPostBase m k R ≤ mwWidth m k R := by
  unfold mwWidth; omega

/-- `mwAmpWire` is strictly positive. -/
theorem mwAmpWire_pos (m k R : ℕ) : 0 < mwAmpWire m k R := by unfold mwAmpWire; omega

/-- `mwAmpWire` lies strictly above the `(m + k)`-qubit workspace. -/
theorem add_lt_mwAmpWire (m k R : ℕ) : m + k < mwAmpWire m k R := by
  have := workspace_le_mwPostBase m k R
  unfold mwAmpWire; omega

theorem mwAmpWire_lt_mwWidth (m k R : ℕ) : mwAmpWire m k R < mwWidth m k R := by
  unfold mwAmpWire mwWidth; omega

theorem workspace_le_mwWidth (m k R : ℕ) : m + k ≤ mwWidth m k R :=
  (workspace_le_mwPostBase m k R).trans (mwPostBase_le_mwWidth m k R)

theorem mwRecWire_lt_mwWidth {m k R t : ℕ} (ht : t ≤ 2 * R + 1) :
    mwRecWire m k t < mwWidth m k R :=
  (mwRecWire_lt_mwPostBase ht).trans_le (mwPostBase_le_mwWidth m k R)

/-- `mwWidth` is computable in polynomial time from unary `m, k, R`. -/
@[fun_prop]
theorem computableInPolyTime_mwWidth {γ : Type} {enc : γ ↪ List Bool} {m k R : γ → ℕ}
    (hm : ComputableInPolyTime m enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hR : ComputableInPolyTime R enc encUnary) :
    ComputableInPolyTime (fun c ↦ mwWidth (m c) (k c) (R c)) enc encUnary := by
  unfold mwWidth; fun_prop

/-- `mwAmpWire` is computable in polynomial time from unary `m, k, R`. -/
@[fun_prop]
theorem computableInPolyTime_mwAmpWire {γ : Type} {enc : γ ↪ List Bool} {m k R : γ → ℕ}
    (hm : ComputableInPolyTime m enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hR : ComputableInPolyTime R enc encUnary) :
    ComputableInPolyTime (fun c ↦ mwAmpWire (m c) (k c) (R c)) enc encUnary := by
  unfold mwAmpWire; fun_prop

@[simp]
theorem mwHadCount_eq (m k adv R : ℕ) (gsA : List GateCode) :
    hadamardCount (mwCodes m k adv R gsA) = (2 * R + 1) * hadamardCount gsA := by
  have hadd (l₁ l₂ : List GateCode) :
      hadamardCount (l₁ ++ l₂) = hadamardCount l₁ + hadamardCount l₂ := by
    simp [hadamardCount_eq_countP]
  have hpost : hadamardCount (mwPostCodes m k R) = 0 := by
    simp [mwPostCodes, hadd, hadamardCount_mwMajPostCodes]
  simp only [mwCodes, hadd, hadamardCount_mwRoundList, hpost, hadamardCount_cons_false,
    hadamardCount_nil]; ring

theorem isClassical_mwPostCodes {m k R : ℕ} :
    IsClassical (mwWidth m k R) (mwPostCodes m k R) := by
  rw [mwPostCodes, IsClassical.append]
  refine ⟨isClassical_mono_width (mwPostBase_le_mwWidth m k R) isClassical_mwMajPostCodes, ?_⟩
  have hlt_width : mwPostBase m k R < mwWidth m k R := by unfold mwWidth; omega
  have hr2R_lt : mwRecWire m k (2 * R) < mwPostBase m k R := mwRecWire_lt_mwPostBase (by omega)
  have hr2R1_lt : mwRecWire m k (2 * R + 1) < mwPostBase m k R := mwRecWire_lt_mwPostBase le_rfl
  have hmaj_lt : mwMajWire m k R < mwPostBase m k R := mwMajWire_lt_mwPostBase m k R
  have hne_maj : mwMajWire m k R ≠ mwRecWire m k (2 * R) := by
    have h1 := mwRecWire_lt_mwAgreeBase (m := m) (k := k) (R := R) (t := 2 * R) (by omega)
    have h2 := mwAgreeBase_le_mwMajWire m k R
    omega
  have hamp_lt : mwAmpWire m k R < mwWidth m k R := mwAmpWire_lt_mwWidth m k R
  simp only [IsClassical, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    true_and]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp
  · simp [List.nodup_cons, hmaj_lt.ne', hr2R_lt.ne', hne_maj]
  · simp [hlt_width, hmaj_lt.trans hlt_width, hr2R_lt.trans hlt_width]
  · simp
  · simp [List.nodup_cons, show mwAmpWire m k R ≠ mwPostBase m k R by unfold mwAmpWire; omega,
      hr2R1_lt.ne', show mwAmpWire m k R ≠ mwRecWire m k (2 * R + 1) by
        unfold mwAmpWire; omega]
  · simp [hamp_lt, hlt_width, hr2R1_lt.trans hlt_width]

/-- Every gate in `mwCodes m k adv R gsA` is well-formed on `mwWidth m k R` when `0 < k`,
`adv < m + k`, and `gsA` is well-formed on `m + k`. -/
theorem wellFormed_mwCodes {m k adv R : ℕ} {gsA : List GateCode}
    (hk : 0 < k) (hadv : adv < m + k) (hgsA : ∀ g ∈ gsA, WellFormed (m + k) g) :
    ∀ g ∈ mwCodes m k adv R gsA, WellFormed (mwWidth m k R) g := by
  have hwA_le : m + k ≤ mwWidth m k R := workspace_le_mwWidth m k R
  have hrec_lt := mwRecWire_lt_mwWidth (m := m) (k := k) (R := R) (t := 2 * R + 1) le_rfl
  have hrec_ge : m + k ≤ mwRecWire m k (2 * R + 1) := workspace_le_mwRecWire m k (2 * R + 1)
  intro g hg
  simp only [mwCodes, List.mem_append] at hg
  rcases hg with ((hg | hg) | (hg | hg)) | hg
  · exact wellFormed_mwRounds_prefix hk hadv (mwPostBase_le_mwWidth m k R) hgsA g
      (List.mem_append_left _ hg)
  · exact wellFormed_mwRounds_prefix hk hadv (mwPostBase_le_mwWidth m k R) hgsA g
      (List.mem_append_right _ hg)
  · exact wellFormed_mono_width hwA_le (hgsA g hg)
  · rw [List.mem_singleton] at hg; subst hg
    exact ⟨by simp, by simp; omega, by simp; omega⟩
  · exact (isClassical_mwPostCodes g hg).2

/-- `mwCodes` is computable in polynomial time from unary `m, k, adv, R` and gate list `gsA`. -/
@[fun_prop]
theorem computableInPolyTime_mwCodes {γ : Type} {enc : γ ↪ List Bool}
    {m k adv R : γ → ℕ} {gsA : γ → List GateCode}
    (hm : ComputableInPolyTime m enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hadv : ComputableInPolyTime adv enc encUnary)
    (hR : ComputableInPolyTime R enc encUnary)
    (hgsA : ComputableInPolyTime gsA enc (encList encGateCode)) :
    ComputableInPolyTime (fun c ↦ mwCodes (m c) (k c) (adv c) (R c) (gsA c))
      enc (encList encGateCode) := by
  have hrounds := computableInPolyTime_mwRoundList hm hk hadv hR hgsA
  have hmaj := computableInPolyTime_mwMajPostCodes hm hk hR
  have hpost : ComputableInPolyTime (fun c ↦ mwPostCodes (m c) (k c) (R c))
      enc (encList encGateCode) := by
    simp only [mwPostCodes, mwAmpWire]
    fun_prop
  simp only [mwCodes]
  fun_prop

/-! ### 3. Exact spectral-eigenbasis joint factorization and gap specializations -/

private lemma readBit_classicalRun_mwPostCodes {m k R : ℕ}
    (z : Fin (2 * R) → Bool) (bLast : Bool) :
    let yFull := Fin.snoc (α := fun _ ↦ Bool) (recBitsOfAgree (2 * R) z) bLast
    let aux := mwRecConfig (mwWidth m k R) m k (2 * R + 1) yFull
    readBit (classicalRun (mwPostCodes m k R) aux) (mwAmpWire m k R) =
      (decide (R < (univ.filter fun i : Fin (2 * R) ↦ z i = true).card) &&
        walkEnd (2 * R) z && bLast) := by
  intro yFull aux
  obtain ⟨hmaj, haux₂_rec, haux₂_post⟩ :=
    readBit_classicalRun_mwMajPostCodes (mwPostBase_le_mwWidth m k R) z bLast
  let aux₂ := classicalRun (mwMajPostCodes m k R) aux
  change readBit aux₂ (mwMajWire m k R) = _ at hmaj
  change ∀ t ≤ 2 * R + 1,
      readBit aux₂ (mwRecWire m k t) = readBit aux (mwRecWire m k t) at haux₂_rec
  change ∀ p, mwPostBase m k R ≤ p → readBit aux₂ p = false at haux₂_post
  rw [mwPostCodes, classicalRun_append]
  change readBit (classicalRun _ aux₂) (mwAmpWire m k R) = _
  rw [classicalRun_cons, classicalRun_cons, classicalRun_nil, readBit_classicalStep]
  have hamp_lt : mwAmpWire m k R < mwWidth m k R := mwAmpWire_lt_mwWidth m k R
  have hpost_lt : mwPostBase m k R < mwWidth m k R := by unfold mwWidth; omega
  simp only [target_mk, hamp_lt, and_self, decide_true, controls_mk, List.all_cons, List.all_nil,
    Bool.and_true]
  rw [readBit_classicalStep, readBit_classicalStep, readBit_classicalStep]
  have hne1 : mwAmpWire m k R ≠ mwPostBase m k R := by unfold mwAmpWire; omega
  have hne2 : mwRecWire m k (2 * R + 1) ≠ mwPostBase m k R :=
    (mwRecWire_lt_mwPostBase le_rfl).ne
  simp only [target_mk, hpost_lt, and_true, hne1, decide_false, Bool.false_and, Bool.xor_false,
    decide_true, Bool.true_and, controls_mk, List.all_cons, List.all_nil, Bool.and_true,
    hne2, haux₂_post (mwAmpWire m k R) (by unfold mwAmpWire; omega),
    haux₂_post (mwPostBase m k R) le_rfl, Bool.false_xor, hmaj,
    haux₂_rec (2 * R) (by omega), haux₂_rec (2 * R + 1) le_rfl]
  have haux_rec (t : ℕ) (ht : t ≤ 2 * R + 1) :
      readBit aux (mwRecWire m k t) =
        if _ : t = 0 then true else yFull ⟨t - 1, by omega⟩ := by
    rw [readBit_of_lt _ (mwRecWire_lt_mwWidth ht)]
    cases t with
    | zero =>
      simpa using mwRecConfig_apply_recWire_zero (W := mwWidth m k R) yFull
        (mwRecWire_lt_mwWidth (by omega))
    | succ s =>
      simpa [Nat.succ_ne_zero, show s < 2 * R + 1 by omega] using
        mwRecConfig_apply_recWire_succ (W := mwWidth m k R) yFull
          (mwRecWire_lt_mwWidth ht)
  have hy2R : readBit aux (mwRecWire m k (2 * R)) = walkEnd (2 * R) z := by
    rw [haux_rec (2 * R) (by omega)]
    by_cases hR0 : 2 * R = 0
    · rw [dite_eq_left hR0, walkEnd_eq_true_of_eq_zero hR0 z]
    · rw [dite_eq_right hR0]
      change Fin.snoc (α := fun _ ↦ Bool) (recBitsOfAgree (2 * R) z) bLast
        (⟨2 * R - 1, by omega⟩ : Fin (2 * R)).castSucc = walkEnd (2 * R) z
      rw [Fin.snoc_castSucc, recBitsOfAgree_pred hR0 z]
  have hy2R1 : readBit aux (mwRecWire m k (2 * R + 1)) = bLast := by
    rw [haux_rec (2 * R + 1) le_rfl, dite_eq_right (by omega)]
    change Fin.snoc (α := fun _ ↦ Bool) (recBitsOfAgree (2 * R) z) bLast (Fin.last (2 * R)) = bLast
    exact Fin.snoc_last _ _
  rw [hy2R, hy2R1, Bool.and_assoc]

/-- **Exact spectral-eigenbasis factorization for witness-preserving post-selected
Marriott–Watrous amplification**: for arbitrary `R : ℕ`, any unit eigenvector `ψ` of
`acceptOpOfCodes m k adv gsA` with eigenvalue `p` (automatically in `[0, 1]`), any `n`-bit input
`x` (`x.length ≤ n`), any downstream circuit `gsB` acting on the `(n + m + k)`-qubit outer
workspace, and any outcome set `S`:
1. `0 ≤ p` and `p ≤ 1`;
2. `mwAcceptProb = p * ∑_{maj(z) ∧ walkEnd(z)} ∏ i, bernProb p (z i)`;
3. `mwAcceptProb ≤ 1`;
4. `p * jointProb = mwAcceptProb * origJointProb`. -/
theorem mw_eigenbasis_joint_factorization {n m k R : ℕ} (hk : 0 < k)
    (adv : Fin (m + k)) {gsA gsB : List GateCode}
    (hgsA : ∀ g ∈ gsA, WellFormed (m + k) g)
    (hgsB : ∀ g ∈ gsB, WellFormed (n + (m + k)) g)
    (x : List Bool) (hx : x.length ≤ n)
    (S : Finset (Fin (n + (m + k)) → Bool))
    {ψ : Qubits m} (hψ : ‖ψ‖ = 1) {p : ℝ}
    (heig : acceptOpOfCodes m k adv gsA ψ = (p : ℂ) • ψ) :
    let Wtot := n + mwWidth m k R
    let hW_sub0 : 0 + (n + (m + k)) ≤ Wtot := by have := workspace_le_mwWidth m k R; omega
    let h_wit : n + m ≤ Wtot := by have := workspace_le_mwWidth m k R; omega
    let initState := embedState (blockEmb n h_wit) (inputState Wtot x) ψ
    let stAfterMW := Circuit.eval
      (Circuit.ofCodes Wtot ((mwCodes m k adv.val R gsA).map (GateCode.shift n))) initState
    let stAfterB := Circuit.eval (Circuit.ofCodes Wtot gsB) stAfterMW
    let ampWire : Fin Wtot :=
      ⟨n + mwAmpWire m k R, Nat.add_lt_add_left (mwAmpWire_lt_mwWidth m k R) n⟩
    let mwAcceptProb := measureProb stAfterMW (univ.filter fun Y ↦ Y ampWire = true)
    let jointProb := measureProb stAfterB
      (univ.filter fun Y ↦ Y ampWire = true ∧ (Y ∘ blockEmb 0 hW_sub0) ∈ S)
    let origPostA := embedState (blockEmb n (Nat.le_refl (n + (m + k))))
      (inputState (n + (m + k)) x)
      (projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true)
        (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k ψ)))
    let origJointProb := measureProb
      (Circuit.eval (Circuit.ofCodes (n + (m + k)) gsB) origPostA) S
    0 ≤ p ∧ p ≤ 1 ∧
    mwAcceptProb =
      p * ∑ z : Fin (2 * R) → Bool with
          R < (univ.filter fun i ↦ z i = true).card ∧ walkEnd (2 * R) z = true,
          ∏ i : Fin (2 * R), bernProb p (z i) ∧
    mwAcceptProb ≤ 1 ∧
    p * jointProb = mwAcceptProb * origJointProb := by
  intro Wtot hW_sub0 h_wit initState stAfterMW stAfterB ampWire mwAcceptProb jointProb
    origPostA origJointProb
  have hW_sub : n + (m + k) ≤ Wtot := Nat.add_le_add_left (workspace_le_mwWidth m k R) n
  obtain ⟨hp0, hp1, hv₁_sq, hnorm_P₁, _, _, _, _, _, _, _, _, _⟩ :=
    jordan_round_identities adv hgsA hψ heig
  have hwA : m + k ≤ mwWidth m k R := workspace_le_mwWidth m k R
  have hwA0 : 0 + (m + k) ≤ mwWidth m k R := by omega
  let U := Circuit.eval (Circuit.ofCodes (m + k) gsA)
  let Urev := Circuit.eval (Circuit.ofCodes (m + k) gsA.reverse)
  let P₁ := projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true)
  let P₀ := projOutcomes (fun y : Fin (m + k) → Bool ↦ ¬ (y adv = true))
  let Pnon := projOutcomes (fun y ↦ ¬ AgreeOff (witEmb m k) y (zeroBasis (m + k)))
  let v₁ := initEmb m k ψ
  let w₀ := Pnon (Urev (P₁ (U v₁)))
  change ‖P₁ (U v₁)‖ ^ 2 = p at hnorm_P₁
  obtain ⟨γ, hrounds_eq, hrounds_norm⟩ :=
    mw_rounds_state (W := mwWidth m k R) (mwPostBase_le_mwWidth m k R) hk adv hgsA hψ heig R le_rfl
  let postAux (z : Fin (2 * R) → Bool) (bLast : Bool) : Fin (mwWidth m k R) → Bool :=
    classicalRun (mwPostCodes m k R)
      (mwRecConfig (mwWidth m k R) m k (2 * R + 1)
        (Fin.snoc (α := fun _ ↦ Bool) (recBitsOfAgree (2 * R) z) bLast))
  let branchVec (z : Fin (2 * R) → Bool) (bLast : Bool) : Qubits (m + k) :=
    (γ z : ℂ) • (if bLast then P₁ (U (if walkEnd (2 * R) z then v₁ else w₀))
      else P₀ (U (if walkEnd (2 * R) z then v₁ else w₀)))
  have hlocal_mw :
      Circuit.eval (Circuit.ofCodes (mwWidth m k R) (mwCodes m k adv.val R gsA))
          (embedState (blockEmb 0 hwA0) (zeroBasis (mwWidth m k R)) v₁) =
        ∑ z : Fin (2 * R) → Bool, ∑ bLast : Bool,
          embedState (blockEmb 0 hwA0) (postAux z bLast) (branchVec z bLast) := by
    rw [mwCodes, Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append,
      Circuit.eval_append, hrounds_eq, map_sum, map_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    have hr_lt : mwRecWire m k (2 * R + 1) < mwWidth m k R := mwRecWire_lt_mwWidth le_rfl
    have haux_r : mwRecConfig (mwWidth m k R) m k (2 * R) (recBitsOfAgree (2 * R) z)
        ⟨mwRecWire m k (2 * R + 1), hr_lt⟩ = false := by
      simpa using mwRecConfig_apply_recWire_succ (W := mwWidth m k R)
        (recBitsOfAgree (2 * R) z) hr_lt
    rw [Circuit.ofCodes_append, Circuit.eval_append,
      eval_workspace_ofCodes hwA hgsA,
      eval_cnot_from_workspace hwA adv (workspace_le_mwRecWire m k (2 * R + 1)) hr_lt _ haux_r,
      map_add]
    have hupd_t := mwRecConfig_update_succ (W := mwWidth m k R) (mwPostBase_le_mwWidth m k R)
      le_rfl (recBitsOfAgree (2 * R) z) true
    have hupd_f := mwRecConfig_update_succ (W := mwWidth m k R) (mwPostBase_le_mwWidth m k R)
      le_rfl (recBitsOfAgree (2 * R) z) false
    simp only [↓reduceIte, Bool.false_eq_true] at hupd_t hupd_f
    rw [hupd_t, hupd_f, Fintype.sum_bool]
    have hpost_glue (bLast : Bool) (φ : Qubits (m + k)) :
        Circuit.eval (Circuit.ofCodes (mwWidth m k R) (mwPostCodes m k R))
            (embedState (blockEmb 0 hwA0)
              (mwRecConfig (mwWidth m k R) m k (2 * R + 1)
                (Fin.snoc (α := fun _ ↦ Bool) (recBitsOfAgree (2 * R) z) bLast)) φ) =
          embedState (blockEmb 0 hwA0) (postAux z bLast) φ := by
      refine Circuit.eval_ofCodes_embedState isClassical_mwPostCodes _ _ _ _ (fun w ↦ ?_) φ
      refine classicalRun_glue _ (fun g hg i ↦ ?_) (fun g hg i ↦ ?_) w _
      · rw [mwPostCodes, List.mem_append] at hg
        have hi2 : (blockEmb 0 hwA0 i).val < m + k := by
          simp [blockEmb_apply_val]
        rcases hg with hg | hg
        · have hge := (workspace_le_mwAgreeBase m k R).trans (mwMajPostCodes_mem_target_ge hg)
          dsimp only [GateCode.target] at hge
          omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · have := workspace_le_mwPostBase m k R; dsimp; omega
          · have := workspace_le_mwPostBase m k R; dsimp [mwAmpWire]; omega
      · intro hmem
        rw [mwPostCodes, List.mem_append] at hg
        have hi2 : (blockEmb 0 hwA0 i).val < m + k := by
          simp [blockEmb_apply_val]
        rcases hg with hg | hg
        · have hge := mwMajPostCodes_mem_controls_ge hg hmem
          omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with hmem | hmem
            · have := workspace_le_mwMajWire m k R; omega
            · have := workspace_le_mwRecWire m k (2 * R); omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with hmem | hmem
            · have := workspace_le_mwPostBase m k R; omega
            · have := workspace_le_mwRecWire m k (2 * R + 1); omega
    rw [hpost_glue true, hpost_glue false]
    simp only [branchVec, ↓reduceIte, Bool.false_eq_true, map_smul]
    abel
  have h_mw_emb : n + mwWidth m k R ≤ Wtot := le_rfl
  have hinit_eq : initState =
      embedState (blockEmb n h_mw_emb) (inputState Wtot x)
        (embedState (blockEmb 0 hwA0) (zeroBasis (mwWidth m k R)) v₁) :=
    initState_shift_split hwA x hx ψ
  have hwf_mw := wellFormed_mwCodes (R := R) hk adv.2 hgsA
  let fullAux (z : Fin (2 * R) → Bool) (bLast : Bool) : Fin Wtot → Bool :=
    glue (blockEmb n h_mw_emb) (postAux z bLast) (inputState Wtot x)
  let liftBranch (z : Fin (2 * R) → Bool) (bLast : Bool) : Qubits (n + (m + k)) :=
    embedState (blockEmb n (Nat.le_refl (n + (m + k))))
      (inputState (n + (m + k)) x) (branchVec z bLast)
  have hmerge_emb (z : Fin (2 * R) → Bool) (bLast : Bool) :
      embedState (blockEmb n h_mw_emb) (inputState Wtot x)
          (embedState (blockEmb 0 hwA0) (postAux z bLast) (branchVec z bLast)) =
        embedState (blockEmb 0 hW_sub0) (fullAux z bLast) (liftBranch z bLast) := by
    have hket (w : Fin (m + k) → Bool) :
        embedState (blockEmb n h_mw_emb) (inputState Wtot x)
            (embedState (blockEmb 0 hwA0) (postAux z bLast) (ket w)) =
          embedState (blockEmb 0 hW_sub0) (fullAux z bLast)
            (embedState (blockEmb n (Nat.le_refl (n + (m + k))))
              (inputState (n + (m + k)) x) (ket w)) := by
      simp only [embedState_ket]
      congr 1; funext q
      by_cases hq1 : q.val < n
      · have hsub : q = blockEmb 0 hW_sub0 ⟨q.val, by omega⟩ := Fin.ext (by simp)
        conv_rhs => rw [hsub, glue_apply_emb]
        rw [glue_of_not _ _ _ (fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega),
          glue_of_not _ _ _ (fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega)]
        rfl
      · by_cases hq2 : q.val < n + (m + k)
        · have hsub1 : q = blockEmb n h_mw_emb ⟨q.val - n, by omega⟩ :=
            Fin.ext (Nat.sub_add_cancel (not_lt.mp hq1)).symm
          have hsub2 : q = blockEmb 0 hW_sub0 ⟨q.val, hq2⟩ := Fin.ext (by simp)
          conv_lhs => rw [hsub1, glue_apply_emb]
          conv_rhs => rw [hsub2, glue_apply_emb]
          have hw1 : (⟨q.val - n, by omega⟩ : Fin (mwWidth m k R)) =
              blockEmb 0 hwA0 ⟨q.val - n, by omega⟩ := Fin.ext (by simp)
          have hw2 : (⟨q.val, hq2⟩ : Fin (n + (m + k))) =
              blockEmb n (Nat.le_refl _) ⟨q.val - n, by omega⟩ :=
            Fin.ext (Nat.sub_add_cancel (not_lt.mp hq1)).symm
          rw [hw1, glue_apply_emb, hw2, glue_apply_emb]
        · have hsub1 : q = blockEmb n h_mw_emb ⟨q.val - n, by omega⟩ :=
            Fin.ext (Nat.sub_add_cancel (not_lt.mp hq1)).symm
          rw [glue_of_not (blockEmb 0 hW_sub0) _ _
            (fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega)]
          dsimp [fullAux]
          rw [hsub1, glue_apply_emb, glue_apply_emb,
            glue_of_not _ _ _ (fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega)]
    dsimp [liftBranch]
    rw [← sum_smul_ket (branchVec z bLast)]
    simp only [map_sum, map_smul, hket]
  have hstMW_eq : stAfterMW =
      ∑ z : Fin (2 * R) → Bool, ∑ bLast : Bool,
        embedState (blockEmb 0 hW_sub0) (fullAux z bLast) (liftBranch z bLast) := by
    dsimp [stAfterMW]
    rw [hinit_eq, Circuit.ofCodes_map_shift h_mw_emb hwf_mw,
      Circuit.eval_mapWires_embedState, hlocal_mw, map_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [map_sum]
    exact sum_congr rfl fun bLast _ ↦ hmerge_emb z bLast
  have hstB_eq : stAfterB =
      ∑ z : Fin (2 * R) → Bool, ∑ bLast : Bool,
        embedState (blockEmb 0 hW_sub0) (fullAux z bLast)
          (Circuit.eval (Circuit.ofCodes (n + (m + k)) gsB) (liftBranch z bLast)) := by
    dsimp [stAfterB]
    rw [hstMW_eq, map_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [map_sum]
    exact sum_congr rfl fun bLast _ ↦ eval_workspace_ofCodes hW_sub hgsB _ _
  have hdisj_aux {z₁ z₂ : Fin (2 * R) → Bool} {b₁ b₂ : Bool} {Y : Fin Wtot → Bool}
      (ha1 : AgreeOff (blockEmb 0 hW_sub0) Y (fullAux z₁ b₁))
      (ha2 : AgreeOff (blockEmb 0 hW_sub0) Y (fullAux z₂ b₂)) :
      (z₁, b₁) = (z₂, b₂) := by
    have hrec_eq (t : ℕ) (ht : t ≤ 2 * R) :
        Fin.snoc (α := fun _ ↦ Bool) (recBitsOfAgree (2 * R) z₁) b₁ ⟨t, Nat.lt_succ_of_le ht⟩ =
          Fin.snoc (α := fun _ ↦ Bool) (recBitsOfAgree (2 * R) z₂) b₂
            ⟨t, Nat.lt_succ_of_le ht⟩ := by
      let w := mwRecWire m k (t + 1)
      have hw_lt : w < mwWidth m k R := mwRecWire_lt_mwWidth (by omega)
      have hnw_lt : n + w < Wtot := Nat.add_lt_add_left hw_lt n
      let q : Fin Wtot := ⟨n + w, hnw_lt⟩
      have hq_off : ∀ i : Fin (n + (m + k)), blockEmb 0 hW_sub0 i ≠ q := by
        intro i hi
        have := congrArg Fin.val hi
        simp only [blockEmb_apply_val, Nat.add_zero, q, w] at this
        have := i.2; have := workspace_le_mwRecWire m k (t + 1); omega
      have heq_Y : fullAux z₁ b₁ q = fullAux z₂ b₂ q := (ha1 q hq_off).symm.trans (ha2 q hq_off)
      have hq_emb : q = blockEmb n h_mw_emb ⟨w, hw_lt⟩ := Fin.ext (by simp [q]; omega)
      simp only [fullAux, hq_emb, glue_apply_emb] at heq_Y
      have hpost_keep (z : Fin (2 * R) → Bool) (b : Bool) :
          postAux z b ⟨w, hw_lt⟩ =
            mwRecConfig (mwWidth m k R) m k (2 * R + 1)
              (Fin.snoc (α := fun _ ↦ Bool) (recBitsOfAgree (2 * R) z) b) ⟨w, hw_lt⟩ := by
        dsimp only [postAux]
        rw [← readBit_fin (classicalRun (mwPostCodes m k R) _) ⟨w, hw_lt⟩,
          readBit_classicalRun_of_forall_ne (fun g hg ↦ by
            rw [mwPostCodes, List.mem_append] at hg
            rcases hg with hg | hg
            · have h1 := mwRecWire_lt_mwAgreeBase (m := m) (k := k) (R := R) (t := t + 1) (by omega)
              have h2 := mwMajPostCodes_mem_target_ge hg
              dsimp only [w]; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              have h1 := mwRecWire_lt_mwPostBase (m := m) (k := k) (R := R) (t := t + 1) (by omega)
              rcases hg with rfl | rfl
              · dsimp only [GateCode.target, w]; omega
              · dsimp only [GateCode.target, mwAmpWire, w]; omega), readBit_fin]
      rw [hpost_keep, hpost_keep] at heq_Y
      have hw_eval (z : Fin (2 * R) → Bool) (b : Bool) :
          mwRecConfig (mwWidth m k R) m k (2 * R + 1)
            (Fin.snoc (α := fun _ ↦ Bool) (recBitsOfAgree (2 * R) z) b) ⟨w, hw_lt⟩ =
            Fin.snoc (α := fun _ ↦ Bool) (recBitsOfAgree (2 * R) z) b
              ⟨t, Nat.lt_succ_of_le ht⟩ := by
        simpa [w, Nat.lt_succ_of_le ht] using mwRecConfig_apply_recWire_succ (W := mwWidth m k R)
          (Fin.snoc (α := fun _ ↦ Bool) (recBitsOfAgree (2 * R) z) b) hw_lt
      rw [hw_eval, hw_eval] at heq_Y
      exact heq_Y
    have hb : b₁ = b₂ := by
      have hlast := hrec_eq (2 * R) le_rfl
      have hcast : (⟨2 * R, Nat.lt_succ_of_le le_rfl⟩ : Fin (2 * R + 1)) = Fin.last (2 * R) := rfl
      simpa [hcast] using hlast
    have hz : z₁ = z₂ := recBitsOfAgree_injective (2 * R) (funext fun i ↦ by
      have hi := hrec_eq i.val i.2.le
      have hcast : (⟨i.val, Nat.lt_succ_of_le i.2.le⟩ : Fin (2 * R + 1)) = i.castSucc := rfl
      simpa [hcast] using hi)
    exact Prod.ext hz hb
  have hamp_fullAux (z : Fin (2 * R) → Bool) (bLast : Bool) :
      fullAux z bLast ampWire =
        (decide (R < (univ.filter fun i : Fin (2 * R) ↦ z i = true).card) &&
          walkEnd (2 * R) z && bLast) := by
    have hq_emb : ampWire = blockEmb n h_mw_emb ⟨mwAmpWire m k R, mwAmpWire_lt_mwWidth m k R⟩ :=
      Fin.ext (by simp [ampWire]; omega)
    dsimp only [fullAux, postAux]
    rw [hq_emb, glue_apply_emb,
      ← readBit_fin (classicalRun (mwPostCodes m k R) _)
        ⟨mwAmpWire m k R, mwAmpWire_lt_mwWidth m k R⟩]
    exact readBit_classicalRun_mwPostCodes z bLast
  have hamp_off : ∀ i : Fin (n + (m + k)), blockEmb 0 hW_sub0 i ≠ ampWire := by
    intro i hi
    have := congrArg Fin.val hi
    simp only [blockEmb_apply_val, Nat.add_zero, ampWire, mwAmpWire] at this
    have := i.2; have := workspace_le_mwPostBase m k R; omega
  have hsum_prob (vec : (Fin (2 * R) → Bool) → Bool → Qubits (n + (m + k)))
      (T : Finset (Fin (n + (m + k)) → Bool)) :
      measureProb
        (∑ z : Fin (2 * R) → Bool, ∑ bLast : Bool,
          embedState (blockEmb 0 hW_sub0) (fullAux z bLast) (vec z bLast))
        (univ.filter fun Y ↦ Y ampWire = true ∧ (Y ∘ blockEmb 0 hW_sub0) ∈ T) =
      ∑ z : Fin (2 * R) → Bool with
        R < (univ.filter fun i ↦ z i = true).card ∧ walkEnd (2 * R) z = true,
        measureProb (vec z true) T := by
    rw [measureProb]
    have hpoint (Y : Fin Wtot → Bool) :
        ‖(∑ z : Fin (2 * R) → Bool, ∑ bLast : Bool,
          embedState (blockEmb 0 hW_sub0) (fullAux z bLast) (vec z bLast)).ofLp Y‖ ^ 2 =
        ∑ z : Fin (2 * R) → Bool, ∑ bLast : Bool,
          ‖(embedState (blockEmb 0 hW_sub0) (fullAux z bLast) (vec z bLast)).ofLp Y‖ ^ 2 := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      by_cases hex : ∃ pb : (Fin (2 * R) → Bool) × Bool,
          AgreeOff (blockEmb 0 hW_sub0) Y (fullAux pb.1 pb.2)
      · obtain ⟨pb₀, hpb₀⟩ := hex
        have hne0 (pb : (Fin (2 * R) → Bool) × Bool) (hne : pb ≠ pb₀) :
            (embedState (blockEmb 0 hW_sub0) (fullAux pb.1 pb.2) (vec pb.1 pb.2)).ofLp Y = 0 := by
          rw [embedState_apply]
          have hna : ¬ AgreeOff (blockEmb 0 hW_sub0) Y (fullAux pb.1 pb.2) :=
            fun ha ↦ hne (hdisj_aux ha hpb₀)
          simp [hna]
        rw [WithLp.ofLp_sum, Finset.sum_apply,
          sum_eq_single pb₀ (fun pb _ hne ↦ hne0 pb hne) (by simp),
          sum_eq_single pb₀ (fun pb _ hne ↦ by rw [hne0 pb hne]; simp) (by simp)]
      · push Not at hex
        have hall0 (pb : (Fin (2 * R) → Bool) × Bool) :
            (embedState (blockEmb 0 hW_sub0) (fullAux pb.1 pb.2) (vec pb.1 pb.2)).ofLp Y = 0 := by
          rw [embedState_apply]; simp [hex pb]
        rw [WithLp.ofLp_sum, Finset.sum_apply, sum_eq_zero (fun pb _ ↦ hall0 pb),
          sum_eq_zero (fun pb _ ↦ by rw [hall0 pb]; simp), norm_zero, sq, mul_zero]
    simp_rw [hpoint]
    rw [sum_comm]
    conv_lhs =>
      arg 2; ext z
      rw [sum_comm]
    have hinner (z : Fin (2 * R) → Bool) (bLast : Bool) :
        (∑ Y ∈ univ.filter (fun Y : Fin Wtot → Bool ↦
            Y ampWire = true ∧ (Y ∘ blockEmb 0 hW_sub0) ∈ T),
          ‖(embedState (blockEmb 0 hW_sub0) (fullAux z bLast) (vec z bLast)).ofLp Y‖ ^ 2) =
        if R < (univ.filter fun i ↦ z i = true).card ∧ walkEnd (2 * R) z = true ∧ bLast = true then
          measureProb (vec z bLast) T
        else 0 := by
      rw [sum_filter]
      have hterm (Y : Fin Wtot → Bool) :
          (if Y ampWire = true ∧ (Y ∘ blockEmb 0 hW_sub0) ∈ T then
            ‖(embedState (blockEmb 0 hW_sub0) (fullAux z bLast) (vec z bLast)).ofLp Y‖ ^ 2
          else 0) =
          if AgreeOff (blockEmb 0 hW_sub0) Y (fullAux z bLast) then
            (if fullAux z bLast ampWire = true ∧ (Y ∘ blockEmb 0 hW_sub0) ∈ T then
              ‖(vec z bLast).ofLp (Y ∘ blockEmb 0 hW_sub0)‖ ^ 2
            else 0)
          else 0 := by
        rw [embedState_apply]
        by_cases ha : AgreeOff (blockEmb 0 hW_sub0) Y (fullAux z bLast)
        · simp only [ha, ↓reduceIte, ha ampWire hamp_off]
        · by_cases hY : Y ampWire = true ∧ (Y ∘ blockEmb 0 hW_sub0) ∈ T <;> simp [hY, ha]
      rw [sum_congr rfl fun Y _ ↦ hterm Y, sum_agreeOff (blockEmb 0 hW_sub0) (fullAux z bLast)]
      simp only [glue_comp, hamp_fullAux, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      by_cases hcond :
          R < (univ.filter fun i ↦ z i = true).card ∧ walkEnd (2 * R) z = true ∧ bLast = true
      · simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, true_and, ↓reduceIte, measureProb]
        rw [← sum_filter]
        congr 1; ext; simp
      · have hnot (u : Fin (n + (m + k)) → Bool) :
            ¬ (R < (univ.filter fun i ↦ z i = true).card ∧
              (walkEnd (2 * R) z = true ∧ bLast = true ∧ u ∈ T)) :=
          fun ⟨h1, h2, h3, _⟩ ↦ hcond ⟨h1, h2, h3⟩
        simp only [hcond, ↓reduceIte]
        exact sum_eq_zero fun u _ ↦ by simp [hnot u]
    simp_rw [hinner, Fintype.sum_bool]
    simp [sum_filter]
  have hmw_eq : mwAcceptProb =
      p * ∑ z : Fin (2 * R) → Bool with
        R < (univ.filter fun i ↦ z i = true).card ∧ walkEnd (2 * R) z = true,
        ∏ i : Fin (2 * R), bernProb p (z i) := by
    have h1 := hsum_prob liftBranch univ
    simp only [mem_univ, and_true] at h1
    dsimp [mwAcceptProb]
    rw [hstMW_eq, h1, mul_sum]
    refine sum_congr rfl fun z hz ↦ ?_
    have hwalk : walkEnd (2 * R) z = true := (mem_filter.mp hz).2.2
    rw [measureProb_univ, LinearIsometry.norm_map]
    dsimp [liftBranch, branchVec]
    simp only [hwalk, ↓reduceIte, norm_smul, mul_pow, hnorm_P₁]
    have hgz := hrounds_norm z
    simp only [hwalk, ↓reduceIte, norm_smul, Complex.norm_real, mul_pow, hv₁_sq, mul_one] at hgz
    rw [hgz, mul_comm]
  have hjoint_eq : p * jointProb = mwAcceptProb * origJointProb := by
    have h2 := hsum_prob
      (fun z bLast ↦ Circuit.eval (Circuit.ofCodes (n + (m + k)) gsB) (liftBranch z bLast)) S
    dsimp [jointProb]
    rw [hstB_eq, h2, mul_sum]
    have hterm (z : Fin (2 * R) → Bool)
        (hz : z ∈ univ.filter fun z : Fin (2 * R) → Bool ↦
          R < (univ.filter fun i ↦ z i = true).card ∧ walkEnd (2 * R) z = true) :
        p * measureProb (Circuit.eval (Circuit.ofCodes (n + (m + k)) gsB) (liftBranch z true)) S =
          (p * ∏ i : Fin (2 * R), bernProb p (z i)) * origJointProb := by
      have hwalk : walkEnd (2 * R) z = true := (mem_filter.mp hz).2.2
      have hlb : liftBranch z true = (γ z : ℂ) • origPostA := by
        dsimp [liftBranch, branchVec, origPostA, P₁, U, v₁]
        simp only [hwalk, ↓reduceIte]
        exact LinearIsometry.map_smul _ (γ z : ℂ) _
      rw [hlb, map_smul, measureProb_smul, Complex.norm_real]
      have hgz := hrounds_norm z
      simp only [hwalk, ↓reduceIte, norm_smul, Complex.norm_real, mul_pow, hv₁_sq, mul_one] at hgz
      rw [hgz]
      ring
    rw [sum_congr rfl hterm, ← sum_mul, ← mul_sum, ← hmw_eq]
  have hmw_le_one : mwAcceptProb ≤ 1 := by
    dsimp [mwAcceptProb, stAfterMW, initState]
    refine (measureProb_le_measureProb_univ _ _).trans_eq ?_
    rw [measureProb_univ, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map, hψ, one_pow]
  exact ⟨hp0, hp1, hmw_eq, hmw_le_one, hjoint_eq⟩

/-- **General gap specialization of witness-preserving post-selected Marriott–Watrous
amplification**: for arbitrary round count `R : ℕ` and arbitrary gap parameters
`0 ≤ b ≤ 1 / 2 < a`:
* If `a ≤ p`, then `(a / 2) * (1 - 2 * (4 * a * (1 - a)) ^ R) < mwAcceptProb`;
* If `p ≤ b`, then `mwAcceptProb ≤ b * (4 * b * (1 - b)) ^ R`.
At `a = 2 / 3`, `b = 1 / 3`, this gives `(1 / 3) * (1 - 2 * (8 / 9) ^ R) < mwAcceptProb` and
`mwAcceptProb ≤ (1 / 3) * (8 / 9) ^ R`. -/
theorem mw_eigenbasis_joint_measureProb_of_gap {n m k R : ℕ} (hk : 0 < k)
    (adv : Fin (m + k)) {gsA : List GateCode}
    (hgsA : ∀ g ∈ gsA, WellFormed (m + k) g)
    (x : List Bool) (hx : x.length ≤ n)
    {ψ : Qubits m} (hψ : ‖ψ‖ = 1) {p a b : ℝ}
    (ha12 : 1 / 2 < a) (hb0 : 0 ≤ b) (hb12 : b ≤ 1 / 2)
    (heig : acceptOpOfCodes m k adv gsA ψ = (p : ℂ) • ψ) :
    let Wtot := n + mwWidth m k R
    let initState := embedState (blockEmb n (by have := workspace_le_mwWidth m k R; omega))
      (inputState Wtot x) ψ
    let stAfterMW := Circuit.eval
      (Circuit.ofCodes Wtot ((mwCodes m k adv.val R gsA).map (GateCode.shift n))) initState
    let ampWire : Fin Wtot :=
      ⟨n + mwAmpWire m k R, Nat.add_lt_add_left (mwAmpWire_lt_mwWidth m k R) n⟩
    let mwAcceptProb := measureProb stAfterMW (univ.filter fun Y ↦ Y ampWire = true)
    (a ≤ p → (a / 2) * (1 - 2 * (4 * a * (1 - a)) ^ R) < mwAcceptProb) ∧
    (p ≤ b → mwAcceptProb ≤ b * (4 * b * (1 - b)) ^ R) := by
  intro Wtot initState stAfterMW ampWire mwAcceptProb
  obtain ⟨hp0, hp1, hmw_eq, _, _⟩ :=
    mw_eigenbasis_joint_factorization (n := n) (R := R) hk adv hgsA (gsB := [])
      (fun _ hg ↦ by simp at hg) x hx ∅ hψ heig
  have hmwb := mw_probability_bounds hp0 hp1 R
  refine ⟨fun hp_hi ↦ ?_, fun hp_lo ↦ ?_⟩
  · have h1 := hmwb.1 (by linarith)
    have hmono : 4 * p * (1 - p) ≤ 4 * a * (1 - a) := by nlinarith
    have hpow_le : (4 * p * (1 - p)) ^ R ≤ (4 * a * (1 - a)) ^ R :=
      pow_le_pow_left₀ (by nlinarith) hmono R
    have hpos_pow : 0 < (2 * p - 1) ^ (2 * R) := pow_pos (by linarith) (2 * R)
    have hstrict :
        p * ((1 - 2 * (4 * a * (1 - a)) ^ R) / 2) <
          p * ((1 + (2 * p - 1) ^ (2 * R)) / 2 - (4 * p * (1 - p)) ^ R) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have hmw_nonneg : 0 ≤ mwAcceptProb := measureProb_nonneg _ _
    by_cases hsign : 0 ≤ 1 - 2 * (4 * a * (1 - a)) ^ R
    · have hle : (a / 2) * (1 - 2 * (4 * a * (1 - a)) ^ R) ≤
          p * ((1 - 2 * (4 * a * (1 - a)) ^ R) / 2) := by
        nlinarith
      dsimp only [mwAcceptProb, stAfterMW, initState, ampWire]
      rw [hmw_eq]
      exact hle.trans_lt (hstrict.trans_le h1)
    · have hneg : (a / 2) * (1 - 2 * (4 * a * (1 - a)) ^ R) < 0 := by nlinarith
      exact hneg.trans_le hmw_nonneg
  · have h2 := hmwb.2 (hp_lo.trans hb12)
    have hmono : 4 * p * (1 - p) ≤ 4 * b * (1 - b) := by nlinarith
    have hpow_le : (4 * p * (1 - p)) ^ R ≤ (4 * b * (1 - b)) ^ R :=
      pow_le_pow_left₀ (by nlinarith) hmono R
    have hpb_nonneg : 0 ≤ (4 * b * (1 - b)) ^ R := pow_nonneg (by nlinarith) R
    dsimp only [mwAcceptProb, stAfterMW, initState, ampWire]
    rw [hmw_eq]
    calc
      p * ∑ z ∈ univ.filter (fun z : Fin (2 * R) → Bool ↦
            R < (univ.filter fun i ↦ z i = true).card ∧ walkEnd (2 * R) z = true),
            ∏ i : Fin (2 * R), bernProb p (z i)
        ≤ p * (4 * p * (1 - p)) ^ R := h2
      _ ≤ p * (4 * b * (1 - b)) ^ R := mul_le_mul_of_nonneg_left hpow_le hp0
      _ ≤ b * (4 * b * (1 - b)) ^ R := mul_le_mul_of_nonneg_right hp_lo hpb_nonneg

/-- **Downstream specialization of `mw_eigenbasis_joint_measureProb_of_gap`** at `R = 6 * (q + 1)`
and gap `(9 / 10, 1 / 10)`: `9 / 10 ≤ p` implies `(9 / 20) * (1 - 2 ^ (-q)) < mwAcceptProb`, and
`p ≤ 1 / 10` implies `mwAcceptProb < 2 ^ (-q)`. -/
theorem mw_eigenbasis_joint_measureProb {n m k q : ℕ} (hk : 0 < k)
    (adv : Fin (m + k)) {gsA gsB : List GateCode}
    (hgsA : ∀ g ∈ gsA, WellFormed (m + k) g)
    (hgsB : ∀ g ∈ gsB, WellFormed (n + (m + k)) g)
    (x : List Bool) (hx : x.length ≤ n)
    (S : Finset (Fin (n + (m + k)) → Bool))
    {ψ : Qubits m} (hψ : ‖ψ‖ = 1) {p : ℝ}
    (heig : acceptOpOfCodes m k adv gsA ψ = (p : ℂ) • ψ) :
    let R := 6 * (q + 1)
    let Wtot := n + mwWidth m k R
    let hW_sub0 : 0 + (n + (m + k)) ≤ Wtot := by have := workspace_le_mwWidth m k R; omega
    let h_wit : n + m ≤ Wtot := by have := workspace_le_mwWidth m k R; omega
    let initState := embedState (blockEmb n h_wit) (inputState Wtot x) ψ
    let stAfterMW := Circuit.eval
      (Circuit.ofCodes Wtot ((mwCodes m k adv.val R gsA).map (GateCode.shift n))) initState
    let stAfterB := Circuit.eval (Circuit.ofCodes Wtot gsB) stAfterMW
    let ampWire : Fin Wtot :=
      ⟨n + mwAmpWire m k R, Nat.add_lt_add_left (mwAmpWire_lt_mwWidth m k R) n⟩
    let mwAcceptProb := measureProb stAfterMW (univ.filter fun Y ↦ Y ampWire = true)
    let jointProb := measureProb stAfterB
      (univ.filter fun Y ↦ Y ampWire = true ∧ (Y ∘ blockEmb 0 hW_sub0) ∈ S)
    let origPostA := embedState (blockEmb n (Nat.le_refl (n + (m + k))))
      (inputState (n + (m + k)) x)
      (projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true)
        (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k ψ)))
    let origJointProb := measureProb
      (Circuit.eval (Circuit.ofCodes (n + (m + k)) gsB) origPostA) S
    (9 / 10 ≤ p → (9 / 20 : ℝ) * (1 - ((2 : ℝ) ^ q)⁻¹) < mwAcceptProb) ∧
    (p ≤ 1 / 10 → mwAcceptProb < ((2 : ℝ) ^ q)⁻¹) ∧
    mwAcceptProb ≤ 1 ∧
    p * jointProb = mwAcceptProb * origJointProb := by
  intro R Wtot hW_sub0 h_wit initState stAfterMW stAfterB ampWire mwAcceptProb jointProb
    origPostA origJointProb
  obtain ⟨_, _, _, hle1, hjoint⟩ :=
    mw_eigenbasis_joint_factorization (n := n) (R := R) hk adv hgsA hgsB x hx S hψ heig
  obtain ⟨hhi, hlo⟩ :=
    mw_eigenbasis_joint_measureProb_of_gap (n := n) (R := R) hk adv hgsA x hx hψ
      (a := 9 / 10) (b := 1 / 10) (by norm_num) (by norm_num) (by norm_num) heig
  have hpow : ((4 : ℝ) * (9 / 10) * (1 - 9 / 10)) ^ R < ((2 : ℝ) ^ (q + 1))⁻¹ := by
    dsimp [R]
    rw [pow_mul, ← inv_pow]
    exact pow_lt_pow_left₀ (by norm_num) (by positivity) (Nat.succ_ne_zero q)
  have h2q : ((2 : ℝ) ^ (q + 1))⁻¹ = ((2 : ℝ) ^ q)⁻¹ / 2 := by
    rw [pow_succ, mul_inv]; ring
  refine ⟨fun hp_hi ↦ ?_, fun hp_lo ↦ ?_, hle1, hjoint⟩
  · have h1 := hhi hp_hi
    have h2 : (9 / 20 : ℝ) * (1 - ((2 : ℝ) ^ q)⁻¹) ≤
        ((9 / 10 : ℝ) / 2) * (1 - 2 * ((4 : ℝ) * (9 / 10) * (1 - 9 / 10)) ^ R) := by
      linarith
    exact h2.trans_lt h1
  · have h1 := hlo hp_lo
    have hpow_sym : ((4 : ℝ) * (1 / 10) * (1 - 1 / 10)) ^ R =
        ((4 : ℝ) * (9 / 10) * (1 - 9 / 10)) ^ R := by congr 1; ring
    have hpow2 : ((2 : ℝ) ^ (q + 1))⁻¹ < ((2 : ℝ) ^ q)⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) (by positivity)]
      exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self q)
    have hnonneg : 0 ≤ ((4 : ℝ) * (9 / 10) * (1 - 9 / 10)) ^ R := by positivity
    linarith

-- Non-vacuity check: `mwStrongCodes` and `mwCodes` on 1 witness qubit and 1 ancilla qubit with a
-- Hadamard gate are well-formed and multiply Hadamard gate count by `2 * R = 2` and
-- `2 * R + 1 = 3` at `R = 1`.
example :
    (∀ g ∈ mwStrongCodes 1 1 0 1 [(true, 0, [])], WellFormed (mwPostBase 1 1 1) g) ∧
    hadamardCount (mwStrongCodes 1 1 0 1 [(true, 0, [])]) = 2 ∧
    (∀ g ∈ mwCodes 1 1 0 1 [(true, 0, [])], WellFormed (mwWidth 1 1 1) g) ∧
    hadamardCount (mwCodes 1 1 0 1 [(true, 0, [])]) = 3 :=
  ⟨wellFormed_mwStrongCodes Nat.one_pos (by omega)
      (fun g hg ↦ by rw [List.mem_singleton] at hg; subst hg; exact ⟨by omega, rfl⟩),
    by simp [mwStrongHadCount_eq],
    wellFormed_mwCodes Nat.one_pos (by omega)
      (fun g hg ↦ by rw [List.mem_singleton] at hg; subst hg; exact ⟨by omega, rfl⟩),
    by simp [mwHadCount_eq]⟩

end PaperLib.Computability.Quantum
