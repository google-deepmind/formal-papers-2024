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

public import Papers.arxiv_2403_09994.Defs

import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.SharpP.Products
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2403_09994.Prerequisites.Computability.Quantum.MarriottWatrous
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3, Lemma 3.1: `YQP* ⊆ APP` (`main.tex:506–755`)

This module proves Yirka's primary technical theorem, **Lemma 3.1 (`lem:YQPinAPP`,
`main.tex:506–755`)**: `YQPStar ⊆ APP encBits`, strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero megatheorems.

Following the paper's proof word for word:
1. Given `L ∈ YQPStar` witnessed by an input-oblivious two-stage family `Y`, extract the
`m(n)`-qubit
   advice register and `k(n) ≥ 1`-qubit ancilla register of the input-independent Stage-1 circuit
   `gsA n = Y.localStage1Gates n`.
2. Apply Marriott–Watrous strong in-place amplification (`mwCodes`) with exponent
   `q(n) = 3 * m(n) + 11 > max {3 m(n), 10}` (`R(n) = 6 * (q(n) + 1)`), recording `maj(z) ∧ y_{2R} ∧
   y_{2R+1}`
   on `mwAmpWire`, and hard-wire the maximally mixed proof state `I / 2^{m(n)}` via `eprMixCodes`.
3. Express `Pr[A'''_n accepts]` and `Pr[Y'''_n(x) accepts]` over common Hadamard-count denominators
   via `onesPairGap_zero_mem_GapP` (`GapP`), expand both probabilities in the orthonormal
   eigenbasis `{|λ_i⟩}` of the positive acceptance operator `Q = acceptOpOfCodes`, partition indices
   into `Bad = {i | p_i < 1/10}` and `Good = {i | p_i ≥ 1/10}`, and establish the paper's explicit
   constant promise separation `(λ, υ) = (1/5, 73/100) = (0.2, 0.73)` (`main.tex:721, 747`).
-/

public section

namespace Papers.arxiv_2403_09994

open Cslib Cslib.Complexity Cslib.Quantum Cslib.Quantum.GateCode Finset
open PaperLib PaperLib.Computability PaperLib.Computability.Quantum
open _root_.Turing.MultiTapeTM
  (ComputableInPolyTime encBits encBits_apply encList encPair encUnary)
open scoped InnerProductSpace

private def swapZeroCodes (w : ℕ) : List GateCode :=
  [(false, 0, [w]), (false, w, [0]), (false, 0, [w])]

private lemma isClassical_swapZeroCodes {W w : ℕ} (hw0 : 0 < w) (hwW : w < W) :
    IsClassical W (swapZeroCodes w) := by
  simp only [swapZeroCodes, IsClassical, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, true_and]
  exact ⟨⟨by simp, by simp; omega, by simp; omega⟩,
    ⟨by simp, by simp; omega, by simp; omega⟩,
    ⟨by simp, by simp; omega, by simp; omega⟩⟩

private lemma swapZeroCodes_accepting_iff {W w : ℕ} (hw0 : 0 < w) (hwW : w < W)
    (Y : Fin W → Bool) :
    classicalRun (swapZeroCodes w) Y ∈ accepting W ↔ Y ⟨w, hwW⟩ = true := by
  rw [mem_accepting (by omega),
    ← readBit_fin (classicalRun (swapZeroCodes w) Y) ⟨0, by omega⟩]
  change readBit (classicalRun (swapZeroCodes w) Y) 0 = true ↔ _
  dsimp [swapZeroCodes]
  simp only [readBit_classicalStep, target_mk, show 0 < W by omega, hwW, and_self, decide_true,
    show 0 ≠ w by omega, show w ≠ 0 by omega, Bool.true_and, controls_mk, List.all_cons,
    List.all_nil, Bool.and_true, readBit_of_lt Y (show 0 < W by omega), readBit_of_lt Y hwW]
  cases Y ⟨0, by omega⟩ <;> cases Y ⟨w, hwW⟩ <;> simp

private lemma hadamardCount_swapZeroCodes (w : ℕ) : hadamardCount (swapZeroCodes w) = 0 := by
  simp [swapZeroCodes]

private lemma wellFormed_mono_le {W₁ W₂ : ℕ} (hW : W₁ ≤ W₂) {g : GateCode}
    (hg : WellFormed W₁ g) : WellFormed W₂ g := by
  obtain ⟨_ | _, t, cs⟩ := g
  · exact ⟨hg.1, hg.2.1, fun i hi ↦ (hg.2.2 i hi).trans_le hW⟩
  · exact ⟨hg.1.trans_le hW, hg.2⟩

private lemma computableInPolyTime_padInput {W : ℕ → ℕ}
    (hW : ComputableInPolyTime W encUnary encUnary) :
    ComputableInPolyTime
      (fun x : List Bool ↦ x ++ List.replicate (W x.length - x.length) false)
      encBits encBits := by
  have hrep : ComputableInPolyTime
      (fun x : List Bool ↦ List.replicate (W x.length - x.length) false)
      encBits encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp (by fun_prop)
  exact ComputableInPolyTime.bitsAppend ComputableInPolyTime.id' hrep

private lemma computableInPolyTime_zeroInput {W : ℕ → ℕ}
    (hW : ComputableInPolyTime W encUnary encUnary) :
    ComputableInPolyTime
      (fun y : List Bool ↦ List.replicate (W y.length) false)
      encBits encBits :=
  (ComputableInPolyTime.bitsReplicate false).comp (by fun_prop)

private lemma yqp_horig_eq {Y : TwoStageQuantumFamily} (hob : Y.IsInputObliviousStage1) (n : ℕ) :
    let m := Y.adviceLength n
    let k := (Y.width n - (n + m)) + 1
    have hwidth_eq : n + (m + k) = Y.width n + 1 := by
      dsimp [m, k]; have := Y.add_adviceLength_le n; omega
    let advLoc : Fin (m + k) :=
      ⟨Y.advWire n - n, by have := hob.1 n; have := Y.advWire_lt n; omega⟩
    let Q := acceptOpOfCodes m k advLoc (Y.localStage1Gates n)
    ∀ (x : List Bool), x.length ≤ n → ∀ (ψ : Qubits m),
      RCLike.re ⟪ψ, Q ψ⟫_ℂ = Y.advProbAt n x (pureState ψ) ∧
      measureProb
        (Circuit.eval (Circuit.ofCodes (n + (m + k)) (Y.stage2Gates n))
          (embedState (blockEmb n (Nat.le_refl (n + (m + k))))
            (inputState (n + (m + k)) x)
            (projOutcomes (fun y : Fin (m + k) → Bool ↦ y advLoc = true)
              (Circuit.eval (Circuit.ofCodes (m + k) (Y.localStage1Gates n))
                (initEmb m k ψ)))))
        (univ.filter fun y : Fin (n + (m + k)) → Bool ↦
          y ⟨Y.outWire n, by have := Y.outWire_lt n; omega⟩ = true) =
        Y.jointProbAt n x true (pureState ψ) := by
  classical
  intro m k hwidth_eq advLoc Q x hx ψ
  let advLocVal := Y.advWire n - n
  let gsA := Y.localStage1Gates n
  let Wpad := n + (m + k)
  have hout_Wpad : Y.outWire n < Wpad := by
    have := Y.outWire_lt n; dsimp [Wpad]; omega
  have hpad_le : 0 + Y.width n ≤ Wpad := by dsimp [Wpad]; omega
  let ePad : Fin (Y.width n) ↪ Fin Wpad := blockEmb 0 hpad_le
  let zeroPad : Fin Wpad → Bool := fun _ ↦ false
  let subW := Y.width n - n
  have hsub_pad : 0 + subW ≤ m + k := by dsimp [subW]; omega
  have hm_le_subW : 0 + m ≤ subW := by
    dsimp [subW, m]; have := Y.add_adviceLength_le n; omega
  have hadvLoc_subW : advLocVal < subW := by
    dsimp [subW, advLocVal]; have := hob.1 n; have := Y.advWire_lt n; omega
  have hadd_subW : n + subW ≤ Y.width n := by dsimp [subW]; omega
  let eSubLoc : Fin subW ↪ Fin (m + k) := blockEmb 0 hsub_pad
  have hloc_pad :
      projOutcomes (fun y : Fin (m + k) → Bool ↦ y advLoc = true)
          (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k ψ)) =
        embedState eSubLoc (zeroBasis (m + k))
          (projOutcomes (fun y : Fin subW → Bool ↦ y ⟨advLocVal, hadvLoc_subW⟩ = true)
            (Circuit.eval (Circuit.ofCodes subW gsA)
              (embedState (blockEmb 0 hm_le_subW) (fun _ ↦ false) ψ))) := by
    have hinit_split :
        initEmb m k ψ =
          embedState eSubLoc (zeroBasis (m + k))
            (embedState (blockEmb 0 hm_le_subW) (fun _ ↦ false) ψ) := by
      rw [← sum_smul_ket ψ]
      simp only [map_sum, map_smul, initEmb_ket, embedState_ket]
      refine sum_congr rfl fun z _ ↦ congrArg (ψ.ofLp z • ket ·) (funext fun q ↦ ?_)
      by_cases hqm : q.val < m
      · have hq_subW : q.val < subW := by omega
        have h1 : q = witEmb m k ⟨q.val, hqm⟩ := Fin.ext (by simp)
        have h2 : q = eSubLoc ⟨q.val, hq_subW⟩ := Fin.ext (by simp [eSubLoc])
        have h3 : (⟨q.val, hq_subW⟩ : Fin subW) = blockEmb 0 hm_le_subW ⟨q.val, hqm⟩ :=
          Fin.ext (by simp)
        conv_lhs => rw [h1, glue_apply_emb]
        conv_rhs => rw [h2, glue_apply_emb, h3, glue_apply_emb]
      · rw [glue_of_not _ _ _ (fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega)]
        by_cases hqs : q.val < subW
        · have h2 : q = eSubLoc ⟨q.val, hqs⟩ := Fin.ext (by simp [eSubLoc])
          rw [h2, glue_apply_emb, glue_of_not _ _ _ (fun j hj ↦ by
            have := congrArg Fin.val hj; simp at this; omega)]
          exact zeroBasis_apply _ _
        · rw [glue_of_not eSubLoc _ _ (fun j hj ↦ by
            have := congrArg Fin.val hj; simp [eSubLoc] at this; omega)]
    have hcodes_sub :
        Circuit.ofCodes (m + k) gsA =
          (Circuit.ofCodes subW gsA).mapWires eSubLoc := by
      conv_lhs => rw [← List.map_id'' GateCode.shift_zero gsA]
      exact Circuit.ofCodes_map_shift hsub_pad (Y.wellFormed_localStage1Gates hob n)
    rw [hinit_split, hcodes_sub, Circuit.eval_mapWires_embedState]
    ext y
    simp only [projOutcomes_apply, embedState_apply]
    by_cases ha : AgreeOff eSubLoc y (zeroBasis (m + k))
    · have hadv_eq : y advLoc = (y ∘ eSubLoc) ⟨advLocVal, hadvLoc_subW⟩ := rfl
      simp [ha, hadv_eq]
    · simp [ha]
  have hstage1_pad :
      embedState (blockEmb n (Nat.le_refl Wpad)) (inputState Wpad x)
          (projOutcomes (fun y : Fin (m + k) → Bool ↦ y advLoc = true)
            (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k ψ))) =
        embedState ePad zeroPad (Y.stage1AcceptMapAt n x ψ) := by
    rw [hloc_pad]
    have hY_loc :
        Y.stage1AcceptMapAt n x ψ =
          embedState (blockEmb n hadd_subW) (inputState (Y.width n) x)
            (projOutcomes (fun y : Fin subW → Bool ↦ y ⟨advLocVal, hadvLoc_subW⟩ = true)
              (Circuit.eval (Circuit.ofCodes subW gsA)
                (embedState (blockEmb 0 hm_le_subW) (fun _ ↦ false) ψ))) := by
      have hemb_in :
          embedState (Y.adviceQubits n) (inputState (Y.width n) x) ψ =
            embedState (blockEmb n hadd_subW) (inputState (Y.width n) x)
              (embedState (blockEmb 0 hm_le_subW) (fun _ ↦ false) ψ) := by
        rw [← sum_smul_ket ψ]
        simp only [map_sum, map_smul, embedState_ket]
        refine sum_congr rfl fun z _ ↦ congrArg (ψ.ofLp z • ket ·) (funext fun q ↦ ?_)
        by_cases hq1 : q.val < n
        · rw [glue_of_not _ _ _ (fun j hj ↦ by
              have := congrArg Fin.val hj; simp at this; omega),
            glue_of_not _ _ _ (fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega)]
        · have hq_sub : q.val - n < subW := by dsimp [subW]; omega
          have hsub1 : q = blockEmb n hadd_subW ⟨q.val - n, hq_sub⟩ :=
            Fin.ext (by simp; omega)
          conv_rhs => rw [hsub1, glue_apply_emb]
          by_cases hq2 : q.val < n + m
          · have hqm2 : q.val - n < Y.adviceLength n := by dsimp [m] at hq2; omega
            have hsub2 : q = Y.adviceQubits n ⟨q.val - n, hqm2⟩ := Fin.ext (by simp; omega)
            have hsub3 : (⟨q.val - n, hq_sub⟩ : Fin subW) =
                blockEmb 0 hm_le_subW ⟨q.val - n, hqm2⟩ := Fin.ext (by simp)
            conv_lhs => rw [hsub2, glue_apply_emb]
            rw [hsub3, glue_apply_emb]
          · rw [glue_of_not _ _ _ (fun j hj ↦ by
                have := j.2; dsimp [m] at hq2
                have := congrArg Fin.val hj; simp at this; omega),
              glue_of_not _ _ _ (fun j hj ↦ by
                have := j.2
                have := congrArg Fin.val hj; simp at this; omega)]
            simp [inputState, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (show x.length ≤ q.val by omega)]
      have hcodes_Y :
          Circuit.ofCodes (Y.width n) (Y.stage1Gates n) =
            (Circuit.ofCodes subW gsA).mapWires (blockEmb n hadd_subW) := by
        conv_lhs => rw [← Y.map_shift_localStage1Gates hob n]
        exact Circuit.ofCodes_map_shift _ (Y.wellFormed_localStage1Gates hob n)
      rw [Y.stage1AcceptMapAt_apply, hemb_in, hcodes_Y, Circuit.eval_mapWires_embedState]
      ext y
      simp only [projOutcomes_apply, embedState_apply]
      by_cases ha : AgreeOff (blockEmb n hadd_subW) y (inputState (Y.width n) x)
      · have hadv_eq : y ⟨Y.advWire n, Y.advWire_lt n⟩ =
            (y ∘ blockEmb n hadd_subW) ⟨advLocVal, hadvLoc_subW⟩ := by
          have : (⟨Y.advWire n, Y.advWire_lt n⟩ : Fin (Y.width n)) =
              blockEmb n hadd_subW ⟨advLocVal, hadvLoc_subW⟩ :=
            Fin.ext (by simp [advLocVal]; have := hob.1 n; omega)
          rw [this]; rfl
        simp [ha, hadv_eq]
      · simp [ha]
    rw [hY_loc]
    set locVec := projOutcomes (fun y : Fin subW → Bool ↦ y ⟨advLocVal, hadvLoc_subW⟩ = true)
      (Circuit.eval (Circuit.ofCodes subW gsA)
        (embedState (blockEmb 0 hm_le_subW) (fun _ ↦ false) ψ))
    rw [← sum_smul_ket locVec]
    simp only [map_sum, map_smul, embedState_ket]
    refine sum_congr rfl fun w _ ↦ congrArg (locVec.ofLp w • ket ·) (funext fun q ↦ ?_)
    by_cases hq1 : q.val < n
    · have hsub : q = ePad ⟨q.val, by have := Y.le_width n; omega⟩ := Fin.ext (by simp [ePad])
      conv_rhs => rw [hsub, glue_apply_emb]
      rw [glue_of_not _ _ _ (fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega),
        glue_of_not _ _ _ (fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega)]
      rfl
    · by_cases hq2 : q.val < Y.width n
      · have hq_mk : q.val - n < m + k := by dsimp [Wpad] at *; omega
        have hq_sub : q.val - n < subW := by dsimp [subW]; omega
        have hsubL : q = blockEmb n (Nat.le_refl Wpad) ⟨q.val - n, hq_mk⟩ :=
          Fin.ext (by simp; omega)
        have hsubL2 : (⟨q.val - n, hq_mk⟩ : Fin (m + k)) =
            eSubLoc ⟨q.val - n, hq_sub⟩ := Fin.ext (by simp [eSubLoc])
        have hsubR : q = ePad ⟨q.val, hq2⟩ := Fin.ext (by simp [ePad])
        have hsubR2 : (⟨q.val, hq2⟩ : Fin (Y.width n)) =
            blockEmb n hadd_subW ⟨q.val - n, hq_sub⟩ := Fin.ext (by simp; omega)
        conv_lhs => rw [hsubL, glue_apply_emb, hsubL2, glue_apply_emb]
        conv_rhs => rw [hsubR, glue_apply_emb, hsubR2, glue_apply_emb]
      · have hq_mk : q.val - n < m + k := by have := q.2; dsimp [Wpad] at this; omega
        have hsubL : q = blockEmb n (Nat.le_refl Wpad) ⟨q.val - n, hq_mk⟩ :=
          Fin.ext (by simp; omega)
        rw [hsubL, glue_apply_emb,
          glue_of_not eSubLoc _ _ (fun j hj ↦ by
            have := j.2; dsimp [subW] at this
            have := congrArg Fin.val hj; simp [eSubLoc] at this; omega),
          glue_of_not ePad _ _ (fun j hj ↦ by
            have := j.2; have := congrArg Fin.val hj; simp [ePad] at this; omega)]
        exact zeroBasis_apply _ _
  refine ⟨?_, ?_⟩
  · rw [re_inner_acceptOpOfCodes, ← norm_projOutcomes_sq]
    have hnorm1 :
        ‖projOutcomes (fun y : Fin (m + k) → Bool ↦ y advLoc = true)
          (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k ψ))‖ =
        ‖embedState (blockEmb n (Nat.le_refl Wpad)) (inputState Wpad x)
          (projOutcomes (fun y : Fin (m + k) → Bool ↦ y advLoc = true)
            (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k ψ)))‖ :=
      (LinearIsometry.norm_map _ _).symm
    rw [hnorm1, hstage1_pad, LinearIsometry.norm_map,
      ← Y.advProbAt_eq_norm_stage1AcceptMapAt_sq]
  · have hcodes_B :
        Circuit.ofCodes Wpad (Y.stage2Gates n) =
          (Circuit.ofCodes (Y.width n) (Y.stage2Gates n)).mapWires ePad := by
      conv_lhs => rw [← List.map_id'' GateCode.shift_zero (Y.stage2Gates n)]
      exact Circuit.ofCodes_map_shift hpad_le (Y.wellFormed_stage2 n)
    rw [hstage1_pad, hcodes_B, Circuit.eval_mapWires_embedState,
      Y.jointProbAt_pureState n x true ψ]
    set ΦB := Circuit.eval (Circuit.ofCodes (Y.width n) (Y.stage2Gates n))
      (Y.stage1AcceptMapAt n x ψ)
    rw [measureProb, sum_filter]
    have hterm (y : Fin Wpad → Bool) :
        (if y ⟨Y.outWire n, hout_Wpad⟩ = true then
          ‖(embedState ePad zeroPad ΦB).ofLp y‖ ^ 2 else 0) =
        if AgreeOff ePad y zeroPad then
          (if (y ∘ ePad) ⟨Y.outWire n, Y.outWire_lt n⟩ = true then
            ‖ΦB.ofLp (y ∘ ePad)‖ ^ 2 else 0)
        else 0 := by
      rw [embedState_apply]
      by_cases ha : AgreeOff ePad y zeroPad
      · simp only [ha, ↓reduceIte]; rfl
      · simp [ha]
    simp_rw [hterm]
    rw [sum_agreeOff ePad zeroPad]
    simp [glue_comp, measureProb, sum_filter]

/-- **Lemma 3.1 (`lem:YQPinAPP`, `main.tex:506–755`)**: `YQP* ⊆ APP`, proved with explicit
constants `(λ, υ) = (1/5, 73/100) = (0.2, 0.73)` under standard Lean axioms. -/
theorem lemma_3_1_YQPStar_subset_APP : YQPStar ⊆ APP encBits := by
  classical
  rintro L ⟨Y, hob, hcomp, hsound⟩
  -- Step 1: Extract polynomial-time parameters `m`, `k ≥ 1`, `q = 3m + 11`, `R = 6(q + 1)`, and
  -- unshifted Stage-1 gates `gsA` on `m + k` qubits.
  let m (n : ℕ) : ℕ := Y.adviceLength n
  have hsound_n {n : ℕ} (x : List Bool) (hx : x.length = n) {ψ : Qubits (m n)} (hψ : ‖ψ‖ = 1)
      (hadv : 1 / 10 ≤ Y.advProbAt n x (pureState ψ)) :
      9 / 10 ≤ Y.condOutProbAt n x (decide (x ∈ L)) (pureState ψ) := by
    subst hx
    exact hsound x (pureState ψ) (isDensityMatrix_pureState hψ) hadv
  let k (n : ℕ) : ℕ := (Y.width n - (n + m n)) + 1
  let qExp (n : ℕ) : ℕ := 3 * m n + 11
  let R (n : ℕ) : ℕ := 6 * (qExp n + 1)
  let advLocVal (n : ℕ) : ℕ := Y.advWire n - n
  let gsA (n : ℕ) : List GateCode := Y.localStage1Gates n
  have hk_pos (n : ℕ) : 0 < k n := Nat.succ_pos _
  have hwidth_eq (n : ℕ) : n + (m n + k n) = Y.width n + 1 := by
    dsimp [m, k]; have := Y.add_adviceLength_le n; omega
  have hsub_le (n : ℕ) : Y.width n - n ≤ m n + k n := by
    have := hwidth_eq n; omega
  have hadvLoc_lt (n : ℕ) : advLocVal n < m n + k n := by
    dsimp [advLocVal]; have := hob.1 n; have := Y.advWire_lt n; have := hwidth_eq n; omega
  have hgsA_wf (n : ℕ) : ∀ g ∈ gsA n, WellFormed (m n + k n) g := fun g hg ↦
    wellFormed_mono_le (hsub_le n) (Y.wellFormed_localStage1Gates hob n g hg)
  have hgsB_wf (n : ℕ) : ∀ g ∈ Y.stage2Gates n, WellFormed (n + (m n + k n)) g := fun g hg ↦
    wellFormed_mono_le (by rw [hwidth_eq]; omega) (Y.wellFormed_stage2 n g hg)
  -- Polynomial-time computability of all parameters from `n` in unary:
  have hm_poly : ComputableInPolyTime m encUnary encUnary := Y.computableInPolyTime_adviceLength
  have hk_poly : ComputableInPolyTime k encUnary encUnary := by
    dsimp [k]; have := Y.computableInPolyTime_width; fun_prop
  have hq_poly : ComputableInPolyTime qExp encUnary encUnary := by dsimp [qExp]; fun_prop
  have hR_poly : ComputableInPolyTime R encUnary encUnary := by dsimp [R]; fun_prop
  have hadvLoc_poly : ComputableInPolyTime advLocVal encUnary encUnary := by
    dsimp [advLocVal]; have := Y.computableInPolyTime_advWire; fun_prop
  have hgsA_poly : ComputableInPolyTime gsA encUnary (encList encGateCode) :=
    Y.computableInPolyTime_localStage1Gates
  -- Step 2: Define the maximally-mixed amplified circuits `gsDenom n` (`A'''_n`) and `gsNum n`
  -- (`Y'''_n`) on register width `Wtot n = n + mwWidth (m n) (k n) (R n) + m n + 1`.
  let Wmw (n : ℕ) : ℕ := n + mwWidth (m n) (k n) (R n)
  let Wpur (n : ℕ) : ℕ := Wmw n + m n
  let Wtot (n : ℕ) : ℕ := Wpur n + 1
  let ampW (n : ℕ) : ℕ := n + mwAmpWire (m n) (k n) (R n)
  let mwShifted (n : ℕ) : List GateCode :=
    (mwCodes (m n) (k n) (advLocVal n) (R n) (gsA n)).map (GateCode.shift n)
  let gsDenom (n : ℕ) : List GateCode :=
    eprMixCodes n (Wmw n) (m n) ++ mwShifted n ++ swapZeroCodes (ampW n)
  let gsNum (n : ℕ) : List GateCode :=
    eprMixCodes n (Wmw n) (m n) ++ mwShifted n ++ Y.stage2Gates n ++
      [(false, Wpur n, [ampW n, Y.outWire n])] ++ swapZeroCodes (Wpur n)
  have hampW_pos (n : ℕ) : 0 < ampW n := by
    have := mwAmpWire_pos (m n) (k n) (R n); dsimp [ampW]; omega
  have hampW_lt_Wmw (n : ℕ) : ampW n < Wmw n :=
    Nat.add_lt_add_left (mwAmpWire_lt_mwWidth (m n) (k n) (R n)) n
  have hWpur_pos (n : ℕ) : 0 < Wpur n :=
    Nat.lt_of_lt_of_le (hampW_pos n) ((hampW_lt_Wmw n).le.trans (Nat.le_add_right _ _))
  have hm_le_Wmw (n : ℕ) : n + m n ≤ Wmw n := by
    dsimp [Wmw]; have := workspace_le_mwWidth (m n) (k n) (R n); omega
  have hmwShifted_wf (n : ℕ) : ∀ g ∈ mwShifted n, WellFormed (Wmw n) g := by
    intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact (wellFormed_mwCodes (hk_pos n) (hadvLoc_lt n) (hgsA_wf n) g₀ hg₀).shift le_rfl
  have hDenom_wf (n : ℕ) : ∀ g ∈ gsDenom n, WellFormed (Wtot n) g := by
    intro g hg
    simp only [gsDenom, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact wellFormed_mono_le (Nat.le_succ _) (wellFormed_eprMixCodes (hm_le_Wmw n) g hg)
    · exact wellFormed_mono_le ((Nat.le_add_right _ _).trans (Nat.le_succ _)) (hmwShifted_wf n g hg)
    · exact (isClassical_swapZeroCodes (hampW_pos n)
        ((hampW_lt_Wmw n).trans_le ((Nat.le_add_right _ _).trans (Nat.le_succ _))) g hg).2
  have hNum_wf (n : ℕ) : ∀ g ∈ gsNum n, WellFormed (Wtot n) g := by
    intro g hg
    simp only [gsNum, List.mem_append, List.mem_singleton] at hg
    rcases hg with (((hg | hg) | hg) | rfl) | hg
    · exact wellFormed_mono_le (Nat.le_succ _) (wellFormed_eprMixCodes (hm_le_Wmw n) g hg)
    · exact wellFormed_mono_le ((Nat.le_add_right _ _).trans (Nat.le_succ _)) (hmwShifted_wf n g hg)
    · have hle : Y.width n ≤ Wtot n := by
        have h1 := hwidth_eq n
        have h2 := workspace_le_mwWidth (m n) (k n) (R n)
        dsimp [Wtot, Wpur, Wmw]; omega
      exact wellFormed_mono_le hle (Y.wellFormed_stage2 n g hg)
    · have hout_lt : Y.outWire n < ampW n := by
        have hout := Y.outWire_lt n
        have h1 := hwidth_eq n
        have h2 := add_lt_mwAmpWire (m n) (k n) (R n)
        dsimp [ampW]; omega
      have hamp_lt_pur : ampW n < Wpur n :=
        (hampW_lt_Wmw n).trans_le (Nat.le_add_right _ _)
      exact ⟨by simp, by simp; omega, by dsimp [Wtot]; simp; omega⟩
    · exact (isClassical_swapZeroCodes (hWpur_pos n) (Nat.lt_succ_self _) g hg).2
  -- Polynomial-time computability of `gsDenom`, `gsNum`, and register inputs:
  have hmw_poly := computableInPolyTime_mwCodes hm_poly hk_poly hadvLoc_poly hR_poly hgsA_poly
  have hmwShifted_poly : ComputableInPolyTime mwShifted encUnary (encList encGateCode) := by
    dsimp [mwShifted]
    have hsh : ComputableInPolyTime
        (fun p : ℕ × GateCode ↦ GateCode.shift p.1 p.2)
        (encPair encUnary encGateCode) encGateCode := by
      have : (fun p : ℕ × GateCode ↦ GateCode.shift p.1 p.2) =
          fun p ↦ (p.2.1, p.2.2.1 + p.1, p.2.2.2.map (· + p.1)) := rfl
      rw [this]; fun_prop
    exact ComputableInPolyTime.mapWithInput hmw_poly hsh
  have hWmw_poly : ComputableInPolyTime Wmw encUnary encUnary := by dsimp [Wmw]; fun_prop
  have hWpur_poly : ComputableInPolyTime Wpur encUnary encUnary := by dsimp only [Wpur]; fun_prop
  have hWtot_poly : ComputableInPolyTime Wtot encUnary encUnary := by dsimp only [Wtot]; fun_prop
  have hampW_poly : ComputableInPolyTime ampW encUnary encUnary := by dsimp [ampW]; fun_prop
  have hepr_poly : ComputableInPolyTime
      (fun n ↦ eprMixCodes n (Wmw n) (m n)) encUnary (encList encGateCode) :=
    computableInPolyTime_eprMixCodes (by fun_prop) hWmw_poly hm_poly
  have hDenom_poly : ComputableInPolyTime gsDenom encUnary (encList encGateCode) := by
    dsimp only [gsDenom, swapZeroCodes]; fun_prop
  have hNum_poly : ComputableInPolyTime gsNum encUnary (encList encGateCode) := by
    have := Y.computableInPolyTime_stage2Gates
    have := Y.computableInPolyTime_outWire
    dsimp only [gsNum, swapZeroCodes]; fun_prop
  -- Step 3: Construct `f, g ∈ GapP encBits` with common Hadamard-count scaling!
  let Xnum (x : List Bool) : List Bool :=
    x ++ List.replicate (Wtot x.length - x.length) false
  let Xden (y : List Bool) : List Bool :=
    List.replicate (Wtot y.length) false
  have hXnum_poly : ComputableInPolyTime Xnum encBits encBits :=
    computableInPolyTime_padInput hWtot_poly
  have hXden_poly : ComputableInPolyTime Xden encBits encBits :=
    computableInPolyTime_zeroInput hWtot_poly
  let f : List Bool → ℤ := fun x ↦ onesPairGap [0] (gsNum x.length) (Xnum x) (Xnum x)
  let g₀ : List Bool → ℤ := fun y ↦ onesPairGap [0] (gsDenom y.length) (Xden y) (Xden y)
  let g : List Bool → ℤ := fun y ↦ g₀ y * (2 : ℤ) ^ hadamardCount (Y.stage2Gates y.length)
  have hlen_poly : ComputableInPolyTime (fun x : List Bool ↦ x.length) encBits encUnary := by
    fun_prop
  have hf_gap : f ∈ GapP encBits :=
    onesPairGap_zero_mem_GapP (hNum_poly.comp hlen_poly) hXnum_poly hXnum_poly
  have hg₀_gap : g₀ ∈ GapP encBits :=
    onesPairGap_zero_mem_GapP (hDenom_poly.comp hlen_poly) hXden_poly hXden_poly
  have hg_gap : g ∈ GapP encBits := by
    refine GapP.mul_mem hg₀_gap
      (GapP.pow_mem_polyTime (mem_GapP_of_polyTime (ComputableInPolyTime.const 2)) ?_)
    have := Y.computableInPolyTime_stage2Gates
    simp only [hadamardCount_eq_countP]; fun_prop
  have hhad_rel (n : ℕ) :
      hadamardCount (gsNum n) =
        hadamardCount (gsDenom n) + hadamardCount (Y.stage2Gates n) := by
    have hadd (l₁ l₂ : List GateCode) :
        hadamardCount (l₁ ++ l₂) = hadamardCount l₁ + hadamardCount l₂ := by
      simp [hadamardCount_eq_countP]
    simp only [gsNum, gsDenom, hadd, hadamardCount_swapZeroCodes,
      hadamardCount_cons_false, hadamardCount_nil]
    ring
  -- Relate `(f x : ℝ)` and `(g (1^n) : ℝ)` to `acceptProb`:
  have hf_prob (x : List Bool) :
      (f x : ℝ) =
        (2 : ℝ) ^ hadamardCount (gsNum x.length) *
          Cslib.Quantum.acceptProb (Wtot x.length) (gsNum x.length) x := by
    have hle : x.length ≤ Wtot x.length := by
      dsimp [Wtot, Wpur, Wmw]; omega
    have hp := acceptProb_eq_acceptGap (gsNum x.length) (hNum_wf x.length) x
    rw [hp, ofFn_inputState hle]
    dsimp [f, Xnum]
    rw [← onesGap_eq_onesPairGap, ← acceptGap]
    have hne : (2 : ℝ) ^ hadamardCount (gsNum x.length) ≠ 0 := by positivity
    field_simp [hne]
  have hg_prob (n : ℕ) :
      (g (List.replicate n true) : ℝ) =
        (2 : ℝ) ^ hadamardCount (gsNum n) *
          Cslib.Quantum.acceptProb (Wtot n) (gsDenom n) [] := by
    have hp := acceptProb_eq_acceptGap (gsDenom n) (hDenom_wf n) []
    have hin : List.ofFn (inputState (Wtot n) []) = List.replicate (Wtot n) false := by
      rw [ofFn_inputState (Nat.zero_le _)]; simp
    rw [hp, hin]
    dsimp [g, g₀, Xden]
    simp only [List.length_replicate]
    rw [← onesGap_eq_onesPairGap, ← acceptGap]
    push_cast
    rw [hhad_rel n, pow_add]
    have hne : (2 : ℝ) ^ hadamardCount (gsDenom n) ≠ 0 := by positivity
    field_simp [hne]
  -- Step 4: Spectral eigenbasis decomposition for each `n` (`x.length = n`):
  -- Establish a clean per-length lemma giving both `0 < acceptProb (Wtot n) (gsDenom n) []` AND
  -- the `(1/5, 73/100)` ratio bounds for every `x` of length `n`!
  have hspectral_bounds (n : ℕ) :
      let pDen := Cslib.Quantum.acceptProb (Wtot n) (gsDenom n) []
      0 < pDen ∧
      ∀ (x : List Bool), x.length = n →
        let pNum := Cslib.Quantum.acceptProb (Wtot n) (gsNum n) x
        (x ∈ L → (73 / 100 : ℝ) * pDen ≤ pNum ∧ pNum ≤ pDen) ∧
        (x ∉ L → 0 ≤ pNum ∧ pNum ≤ (1 / 5 : ℝ) * pDen) := by
    intro pDen
    let advLoc : Fin (m n + k n) := ⟨advLocVal n, hadvLoc_lt n⟩
    let Q := acceptOpOfCodes (m n) (k n) advLoc (gsA n)
    have hQ_pos : Q.IsPositive := isPositive_acceptOpOfCodes (m n) (k n) advLoc (gsA n)
    have hQ_sym := hQ_pos.isSymmetric
    have hfinrank : Module.finrank ℂ (Qubits (m n)) = 2 ^ m n := by
      rw [finrank_euclideanSpace]; simp
    let Idx := Fin (2 ^ m n)
    have : NeZero (2 ^ m n) := ⟨by positivity⟩
    let b : OrthonormalBasis Idx ℂ (Qubits (m n)) := hQ_sym.eigenvectorBasis hfinrank
    let eig : Idx → ℝ := hQ_sym.eigenvalues hfinrank
    have horig_eq := yqp_horig_eq hob n
    -- Relate `pDen` and `pNum x` (`x.length = n`) to EPR eigenbasis averages!
    let eWmw_tot : Fin (Wmw n) ↪ Fin (Wtot n) :=
      blockEmb 0 (by dsimp [Wtot, Wpur]; omega)
    let eWpur_tot : Fin (Wpur n) ↪ Fin (Wtot n) :=
      blockEmb 0 (by dsimp [Wtot]; omega)
    let ampFin : Fin (Wmw n) :=
      ⟨ampW n, hampW_lt_Wmw n⟩
    let mwAccOf (i : Idx) : ℝ :=
      measureProb
        (Circuit.eval (Circuit.ofCodes (Wmw n) (mwShifted n))
          (embedState (blockEmb n (hm_le_Wmw n)) (inputState (Wmw n) []) (b i)))
        (univ.filter fun Y : Fin (Wmw n) → Bool ↦ Y ampFin = true)
    have hpDen_eq : pDen = (∑ i : Idx, mwAccOf i) / (2 : ℝ) ^ m n := by
      dsimp [pDen, Cslib.Quantum.acceptProb, gsDenom]
      rw [Circuit.run, Circuit.ofCodes_append, Circuit.eval_append,
        Circuit.measureProb_eval_ofCodes (isClassical_swapZeroCodes (hampW_pos n)
          ((hampW_lt_Wmw n).trans_le ((Nat.le_add_right _ _).trans (Nat.le_succ _))))]
      -- Pull back from `Wtot n = Wpur n + 1` to `Wpur n`:
      have hcodes_pur :
          Circuit.ofCodes (Wtot n) (eprMixCodes n (Wmw n) (m n) ++ mwShifted n) =
            (Circuit.ofCodes (Wpur n) (eprMixCodes n (Wmw n) (m n) ++ mwShifted n)).mapWires
              eWpur_tot := by
        have hwf_pur :
            ∀ g ∈ eprMixCodes n (Wmw n) (m n) ++ mwShifted n, WellFormed (Wpur n) g := by
          intro g hg
          rcases List.mem_append.mp hg with hg | hg
          · exact wellFormed_eprMixCodes (hm_le_Wmw n) g hg
          · exact wellFormed_mono_le (Nat.le_add_right _ _) (hmwShifted_wf n g hg)
        conv_lhs =>
          rw [← List.map_id'' GateCode.shift_zero (eprMixCodes n (Wmw n) (m n) ++ mwShifted n)]
        exact Circuit.ofCodes_map_shift (by dsimp [Wtot]; omega) hwf_pur
      have hket_pur :
          ket (inputState (Wtot n) []) =
            embedState eWpur_tot (fun _ ↦ false) (ket (inputState (Wpur n) [])) := by
        rw [embedState_ket]
        congr 1; funext q
        by_cases hq : q.val < Wpur n
        · have : q = eWpur_tot ⟨q.val, hq⟩ := Fin.ext (by simp [eWpur_tot])
          rw [this, glue_apply_emb]; rfl
        · rw [glue_of_not eWpur_tot _ _ (fun j hj ↦ by
            have := j.2; have := congrArg Fin.val hj; simp [eWpur_tot] at this; omega)]
          rfl
      rw [hket_pur, hcodes_pur, Circuit.eval_mapWires_embedState]
      set Ψpur := Circuit.eval
        (Circuit.ofCodes (Wpur n) (eprMixCodes n (Wmw n) (m n) ++ mwShifted n))
        (ket (inputState (Wpur n) []))
      let eWmw_pur : Fin (Wmw n) ↪ Fin (Wpur n) := blockEmb 0 (by dsimp [Wpur]; omega)
      have hamp_lt_Wtot : ampW n < Wtot n :=
        (hampW_lt_Wmw n).trans_le ((Nat.le_add_right _ _).trans (Nat.le_succ _))
      have hamp_idx :
          (⟨ampW n, hamp_lt_Wtot⟩ : Fin (Wtot n)) = eWpur_tot (eWmw_pur ampFin) :=
        Fin.ext (by simp [eWpur_tot, eWmw_pur, ampFin])
      have hsum_pur :
          (∑ Ys : Fin (Wtot n) → Bool,
            if classicalRun (swapZeroCodes (ampW n)) Ys ∈ accepting (Wtot n) then
              ‖(embedState eWpur_tot (fun _ ↦ false) Ψpur).ofLp Ys‖ ^ 2 else 0) =
          measureProb Ψpur
            (univ.filter fun Y : Fin (Wpur n) → Bool ↦
              (Y ∘ eWmw_pur) ∈
                univ.filter (fun u : Fin (Wmw n) → Bool ↦ u ampFin = true)) := by
        have hterm (Ys : Fin (Wtot n) → Bool) :
            (if classicalRun (swapZeroCodes (ampW n)) Ys ∈ accepting (Wtot n) then
              ‖(embedState eWpur_tot (fun _ ↦ false) Ψpur).ofLp Ys‖ ^ 2 else 0) =
            if AgreeOff eWpur_tot Ys (fun _ ↦ false) then
              (if ((Ys ∘ eWpur_tot) ∘ eWmw_pur) ampFin = true then
                ‖Ψpur.ofLp (Ys ∘ eWpur_tot)‖ ^ 2 else 0)
            else 0 := by
          rw [embedState_apply]
          by_cases ha : AgreeOff eWpur_tot Ys (fun _ ↦ false)
          · have hiff :
                (classicalRun (swapZeroCodes (ampW n)) Ys ∈ accepting (Wtot n)) ↔
                  (((Ys ∘ eWpur_tot) ∘ eWmw_pur) ampFin = true) := by
              rw [swapZeroCodes_accepting_iff (hampW_pos n) hamp_lt_Wtot Ys, hamp_idx]
              rfl
            simp only [ha, ↓reduceIte, hiff]
          · simp [ha]
        simp_rw [hterm]
        rw [sum_agreeOff eWpur_tot (fun _ ↦ false)]
        simp [glue_comp, measureProb, sum_filter]
      rw [hsum_pur]
      exact measureProb_eprMixCodes_eq_avg_orthonormal (hm_le_Wmw n) (hmwShifted_wf n)
        [] (Nat.zero_le n) (univ.filter fun u : Fin (Wmw n) → Bool ↦ u ampFin = true) b
    -- Note also that `mwShifted n` does not read input wires `0 .. n - 1`, so for any `x` with
    -- `x.length = n`, `mwAcceptProb` on `inputState (Wmw n) x` equals `mwAccOf i`!
    have hmwAcc_indep (x : List Bool) (hx : x.length ≤ n) (i : Idx) :
        measureProb
          (Circuit.eval (Circuit.ofCodes (Wmw n) (mwShifted n))
            (embedState (blockEmb n (hm_le_Wmw n)) (inputState (Wmw n) x) (b i)))
          (univ.filter fun Y : Fin (Wmw n) → Bool ↦ Y ampFin = true) = mwAccOf i := by
      let hsub_mw : n + mwWidth (m n) (k n) (R n) ≤ Wmw n := le_rfl
      have hm_le_mw : 0 + m n ≤ mwWidth (m n) (k n) (R n) := by
        have := workspace_le_mwWidth (m n) (k n) (R n); omega
      have hwf_mw := wellFormed_mwCodes (R := R n) (hk_pos n) (hadvLoc_lt n) (hgsA_wf n)
      have hemb_split (x' : List Bool) (hx' : x'.length ≤ n) :
          embedState (blockEmb n (hm_le_Wmw n)) (inputState (Wmw n) x') (b i) =
            embedState (blockEmb n hsub_mw) (inputState (Wmw n) x')
              (embedState (blockEmb 0 hm_le_mw)
                (zeroBasis (mwWidth (m n) (k n) (R n))) (b i)) := by
        rw [← sum_smul_ket (b i)]
        simp only [map_sum, map_smul, embedState_ket]
        refine sum_congr rfl fun z _ ↦ congrArg ((b i).ofLp z • ket ·) (funext fun q ↦ ?_)
        by_cases hq1 : q.val < n
        · rw [glue_of_not _ _ _ (fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega),
            glue_of_not _ _ _ (fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega)]
        · have hsub1 :
              q = blockEmb n hsub_mw ⟨q.val - n, by have := q.2; dsimp [Wmw] at this; omega⟩ :=
            Fin.ext (by simp; omega)
          conv_rhs => rw [hsub1, glue_apply_emb]
          by_cases hq2 : q.val < n + m n
          · have hsub2 : q = blockEmb n (hm_le_Wmw n) ⟨q.val - n, by omega⟩ :=
              Fin.ext (by simp; omega)
            have hsub3 : (⟨q.val - n, by have := q.2; dsimp [Wmw] at this; omega⟩ :
                Fin (mwWidth (m n) (k n) (R n))) = blockEmb 0 hm_le_mw ⟨q.val - n, by omega⟩ :=
              Fin.ext (by simp)
            conv_lhs => rw [hsub2, glue_apply_emb]
            rw [hsub3, glue_apply_emb]
          · rw [glue_of_not _ _ _ (fun j hj ↦ by
                have := j.2; have := congrArg Fin.val hj; simp at this; omega),
              glue_of_not _ _ _ (fun j hj ↦ by
                have := j.2; have := congrArg Fin.val hj; simp at this; omega)]
            simp [zeroBasis_apply, inputState, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (show x'.length ≤ q.val by omega)]
      have hcalc (x' : List Bool) (hx' : x'.length ≤ n) :
          measureProb
            (Circuit.eval (Circuit.ofCodes (Wmw n) (mwShifted n))
              (embedState (blockEmb n (hm_le_Wmw n)) (inputState (Wmw n) x') (b i)))
            (univ.filter fun Y : Fin (Wmw n) → Bool ↦ Y ampFin = true) =
          measureProb
            (Circuit.eval (Circuit.ofCodes (mwWidth (m n) (k n) (R n))
              (mwCodes (m n) (k n) (advLocVal n) (R n) (gsA n)))
              (embedState (blockEmb 0 hm_le_mw)
                (zeroBasis (mwWidth (m n) (k n) (R n))) (b i)))
            (univ.filter fun u ↦ u ⟨mwAmpWire (m n) (k n) (R n),
              mwAmpWire_lt_mwWidth (m n) (k n) (R n)⟩ = true) := by
        dsimp [mwShifted]
        rw [hemb_split x' hx', Circuit.ofCodes_map_shift hsub_mw hwf_mw,
          Circuit.eval_mapWires_embedState, measureProb, sum_filter]
        set Φloc := Circuit.eval (Circuit.ofCodes (mwWidth (m n) (k n) (R n))
          (mwCodes (m n) (k n) (advLocVal n) (R n) (gsA n)))
          (embedState (blockEmb 0 hm_le_mw) (zeroBasis (mwWidth (m n) (k n) (R n))) (b i))
        trans (∑ Ys : Fin (Wmw n) → Bool,
          if AgreeOff (blockEmb n hsub_mw) Ys (inputState (Wmw n) x') then
            (if (Ys ∘ blockEmb n hsub_mw) ⟨mwAmpWire (m n) (k n) (R n),
                mwAmpWire_lt_mwWidth (m n) (k n) (R n)⟩ = true then
              ‖Φloc.ofLp (Ys ∘ blockEmb n hsub_mw)‖ ^ 2 else 0)
          else 0)
        · refine sum_congr rfl fun Ys _ ↦ ?_
          rw [embedState_apply]
          by_cases ha : AgreeOff (blockEmb n hsub_mw) Ys (inputState (Wmw n) x')
          · have hamp_eq : Ys ampFin =
                (Ys ∘ blockEmb n hsub_mw) ⟨mwAmpWire (m n) (k n) (R n),
                  mwAmpWire_lt_mwWidth (m n) (k n) (R n)⟩ := by
              have : ampFin = blockEmb n hsub_mw
                  ⟨mwAmpWire (m n) (k n) (R n), mwAmpWire_lt_mwWidth (m n) (k n) (R n)⟩ :=
                Fin.ext (by simp [ampFin, ampW]; omega)
              rw [this]; rfl
            simp [ha, hamp_eq]
          · simp [ha]
        · rw [sum_agreeOff (blockEmb n hsub_mw) (inputState (Wmw n) x')]
          simp [glue_comp, measureProb, sum_filter]
      exact (hcalc x hx).trans (hcalc [] (Nat.zero_le n)).symm
    -- Existence of a good eigenstate `i_*` with `9 / 10 ≤ eig i_*`:
    obtain ⟨ρ_good, hρ_good, hgood_adv⟩ := hcomp n
    have hmax_eig : ∃ i_star : Idx, 9 / 10 ≤ eig i_star := by
      have h9 := hgood_adv (List.replicate n false) List.length_replicate
      obtain ⟨ψ_star, hψ_star, hψ_ge⟩ := Y.exists_unit_pure_of_advProbAt_ge hρ_good h9
      rw [← (horig_eq (List.replicate n false) List.length_replicate.le ψ_star).1] at hψ_ge
      obtain ⟨i_star, -, hi_max⟩ := exists_max_image univ eig univ_nonempty
      refine ⟨i_star, hψ_ge.trans ?_⟩
      rw [hQ_sym.re_inner_apply_eq_sum hfinrank]
      calc
        ∑ i, eig i * ‖⟪b i, ψ_star⟫_ℂ‖ ^ 2
          ≤ ∑ i, eig i_star * ‖⟪b i, ψ_star⟫_ℂ‖ ^ 2 :=
            sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hi_max i (mem_univ i)) (sq_nonneg _)
        _ = eig i_star := by
            rw [← mul_sum, OrthonormalBasis.sum_sq_norm_inner_right, hψ_star, one_pow, mul_one]
    obtain ⟨i_star, hi_star⟩ := hmax_eig
    have hmw_i_star := mw_eigenbasis_joint_measureProb (n := n) (q := qExp n) (hk_pos n) advLoc
      (hgsA_wf n) (hgsB_wf n) [] (Nat.zero_le n) univ (b.orthonormal.1 i_star)
      (hQ_sym.apply_eigenvectorBasis hfinrank i_star)
    have hacc_i_star_gt :
        (9 / 20 : ℝ) * (1 - ((2 : ℝ) ^ qExp n)⁻¹) < mwAccOf i_star :=
      hmw_i_star.1 hi_star
    have h2q_le : ((2 : ℝ) ^ qExp n)⁻¹ ≤ (1 / 2048 : ℝ) := by
      have h11 : (2048 : ℝ) ≤ (2 : ℝ) ^ qExp n := by
        calc (2048 : ℝ) = (2 : ℝ) ^ 11 := by norm_num
          _ ≤ (2 : ℝ) ^ qExp n := pow_le_pow_right₀ (by norm_num) (by dsimp [qExp]; omega)
      have hinv := (inv_le_inv₀ (by positivity) (by norm_num)).mpr h11
      norm_num at hinv; exact hinv
    have hacc_i_star_num : (18423 / 40960 : ℝ) < mwAccOf i_star := by linarith
    have hmwAcc_nonneg (i : Idx) : 0 ≤ mwAccOf i := measureProb_nonneg _ _
    have hsum_mw_pos : 0 < ∑ i : Idx, mwAccOf i :=
      lt_of_lt_of_le (by linarith) (single_le_sum (fun i _ ↦ hmwAcc_nonneg i) (mem_univ i_star))
    have hpDen_pos : 0 < pDen := by
      rw [hpDen_eq]; exact div_pos hsum_mw_pos (by positivity)
    refine ⟨hpDen_pos, fun x hx ↦ ?_⟩
    -- Express `pNum` via `eprMixCodes` eigenbasis average of `jointOf i`:
    have hout_sub : Y.outWire n < n + (m n + k n) := by
      have := Y.outWire_lt n; rw [hwidth_eq]; omega
    let S_out : Finset (Fin (n + (m n + k n)) → Bool) :=
      univ.filter fun y ↦ y ⟨Y.outWire n, hout_sub⟩ = true
    let hW_sub : n + (m n + k n) ≤ Wmw n :=
      Nat.add_le_add_left (workspace_le_mwWidth (m n) (k n) (R n)) n
    have hW_sub0 : 0 + (n + (m n + k n)) ≤ Wmw n := by omega
    let jointOf (i : Idx) : ℝ :=
      measureProb
        (Circuit.eval (Circuit.ofCodes (Wmw n) (Y.stage2Gates n))
          (Circuit.eval (Circuit.ofCodes (Wmw n) (mwShifted n))
            (embedState (blockEmb n (hm_le_Wmw n)) (inputState (Wmw n) x) (b i))))
        (univ.filter fun Y : Fin (Wmw n) → Bool ↦
          Y ampFin = true ∧ (Y ∘ blockEmb 0 hW_sub0) ∈ S_out)
    have hpNum_eq :
        Cslib.Quantum.acceptProb (Wtot n) (gsNum n) x =
          (∑ i : Idx, jointOf i) / (2 : ℝ) ^ m n := by
      dsimp [Cslib.Quantum.acceptProb, gsNum]
      have hpost_num :
          IsClassical (Wtot n)
            ([(false, Wpur n, [ampW n, Y.outWire n])] ++ swapZeroCodes (Wpur n)) := by
        rw [IsClassical.append]
        have hout_lt : Y.outWire n < ampW n := by
          have hout := Y.outWire_lt n; have h1 := hwidth_eq n
          have h2 := add_lt_mwAmpWire (m n) (k n) (R n)
          dsimp [ampW]; omega
        have hamp_lt_pur : ampW n < Wpur n := (hampW_lt_Wmw n).trans_le (Nat.le_add_right _ _)
        refine ⟨?_, isClassical_swapZeroCodes (hWpur_pos n) (Nat.lt_succ_self _)⟩
        simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
        exact ⟨by simp, by simp; omega, by dsimp [Wtot]; simp; omega⟩
      rw [List.append_assoc _ [(false, Wpur n, [ampW n, Y.outWire n])],
        Circuit.run, Circuit.ofCodes_append, Circuit.eval_append,
        Circuit.measureProb_eval_ofCodes hpost_num]
      -- Pull back `eprMixCodes ++ mwShifted ++ stage2Gates` from `Wtot n = Wpur n + 1` to `Wpur n`:
      let preNum := eprMixCodes n (Wmw n) (m n) ++ (mwShifted n ++ Y.stage2Gates n)
      have hpre_assoc :
          eprMixCodes n (Wmw n) (m n) ++ mwShifted n ++ Y.stage2Gates n = preNum :=
        List.append_assoc _ _ _
      have hwf_mwB : ∀ g ∈ mwShifted n ++ Y.stage2Gates n, WellFormed (Wmw n) g := by
        intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact hmwShifted_wf n g hg
        · exact wellFormed_mono_le hW_sub (hgsB_wf n g hg)
      have hwf_pre : ∀ g ∈ preNum, WellFormed (Wpur n) g := by
        intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact wellFormed_eprMixCodes (hm_le_Wmw n) g hg
        · exact wellFormed_mono_le (Nat.le_add_right _ _) (hwf_mwB g hg)
      have hcodes_pre :
          Circuit.ofCodes (Wtot n) preNum =
            (Circuit.ofCodes (Wpur n) preNum).mapWires eWpur_tot := by
        conv_lhs => rw [← List.map_id'' GateCode.shift_zero preNum]
        exact Circuit.ofCodes_map_shift (by dsimp [Wtot]; omega) hwf_pre
      have hket_in :
          ket (inputState (Wtot n) x) =
            embedState eWpur_tot (fun _ ↦ false) (ket (inputState (Wpur n) x)) := by
        rw [embedState_ket]
        congr 1; funext q
        by_cases hq : q.val < Wpur n
        · have : q = eWpur_tot ⟨q.val, hq⟩ := Fin.ext (by simp [eWpur_tot])
          rw [this, glue_apply_emb]; rfl
        · rw [glue_of_not eWpur_tot _ _ (fun j hj ↦ by
            have := j.2; have := congrArg Fin.val hj; simp [eWpur_tot] at this; omega)]
          simp [inputState, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (show x.length ≤ q.val by dsimp [Wpur, Wmw] at hq; omega)]
      rw [hpre_assoc, hket_in, hcodes_pre, Circuit.eval_mapWires_embedState]
      set Ψnum := Circuit.eval (Circuit.ofCodes (Wpur n) preNum) (ket (inputState (Wpur n) x))
      let eWmw_pur : Fin (Wmw n) ↪ Fin (Wpur n) := blockEmb 0 (by dsimp [Wpur]; omega)
      have hamp_lt_Wtot : ampW n < Wtot n :=
        (hampW_lt_Wmw n).trans_le ((Nat.le_add_right _ _).trans (Nat.le_succ _))
      have hout_lt_Wtot : Y.outWire n < Wtot n := by
        have := Y.outWire_lt n; have := hwidth_eq n
        have := workspace_le_mwWidth (m n) (k n) (R n)
        dsimp [Wtot, Wpur, Wmw]; omega
      have hamp_idx :
          (⟨ampW n, hamp_lt_Wtot⟩ : Fin (Wtot n)) = eWpur_tot (eWmw_pur ampFin) :=
        Fin.ext (by simp [eWpur_tot, eWmw_pur, ampFin])
      have hout_idx :
          (⟨Y.outWire n, hout_lt_Wtot⟩ : Fin (Wtot n)) =
            eWpur_tot (eWmw_pur (blockEmb 0 hW_sub0 ⟨Y.outWire n, hout_sub⟩)) :=
        Fin.ext (by simp [eWpur_tot, eWmw_pur])
      have hsum_num :
          (∑ Ys : Fin (Wtot n) → Bool,
            if classicalRun ([(false, Wpur n, [ampW n, Y.outWire n])] ++
                swapZeroCodes (Wpur n)) Ys ∈ accepting (Wtot n) then
              ‖(embedState eWpur_tot (fun _ ↦ false) Ψnum).ofLp Ys‖ ^ 2 else 0) =
          measureProb Ψnum
            (univ.filter fun Y : Fin (Wpur n) → Bool ↦
              (Y ∘ eWmw_pur) ∈
                univ.filter (fun u : Fin (Wmw n) → Bool ↦
                  u ampFin = true ∧ (u ∘ blockEmb 0 hW_sub0) ∈ S_out)) := by
        have hterm (Ys : Fin (Wtot n) → Bool) :
            (if classicalRun ([(false, Wpur n, [ampW n, Y.outWire n])] ++
                swapZeroCodes (Wpur n)) Ys ∈ accepting (Wtot n) then
              ‖(embedState eWpur_tot (fun _ ↦ false) Ψnum).ofLp Ys‖ ^ 2 else 0) =
            if AgreeOff eWpur_tot Ys (fun _ ↦ false) then
              (if ((Ys ∘ eWpur_tot) ∘ eWmw_pur) ampFin = true ∧
                  (((Ys ∘ eWpur_tot) ∘ eWmw_pur) ∘ blockEmb 0 hW_sub0) ∈ S_out then
                ‖Ψnum.ofLp (Ys ∘ eWpur_tot)‖ ^ 2 else 0)
            else 0 := by
          rw [embedState_apply]
          by_cases ha : AgreeOff eWpur_tot Ys (fun _ ↦ false)
          · have hWpur_lt_Wtot : Wpur n < Wtot n := Nat.lt_succ_self (Wpur n)
            have htop0 : Ys ⟨Wpur n, hWpur_lt_Wtot⟩ = false :=
              ha ⟨Wpur n, hWpur_lt_Wtot⟩ fun j hj ↦ by
                have := j.2; have := congrArg Fin.val hj; simp [eWpur_tot] at this; omega
            have htof :
                (classicalStep (false, Wpur n, [ampW n, Y.outWire n]) Ys)
                  ⟨Wpur n, hWpur_lt_Wtot⟩ =
                (Ys ⟨ampW n, hamp_lt_Wtot⟩ && Ys ⟨Y.outWire n, hout_lt_Wtot⟩) := by
              rw [← readBit_fin (classicalStep (false, Wpur n, [ampW n, Y.outWire n]) Ys),
                readBit_classicalStep]
              simp [hWpur_lt_Wtot, readBit_of_lt _ hWpur_lt_Wtot,
                htop0, readBit_of_lt _ hamp_lt_Wtot, readBit_of_lt _ hout_lt_Wtot]
            have hiff :
                (classicalRun ([(false, Wpur n, [ampW n, Y.outWire n])] ++
                  swapZeroCodes (Wpur n)) Ys ∈ accepting (Wtot n)) ↔
                (((Ys ∘ eWpur_tot) ∘ eWmw_pur) ampFin = true ∧
                  (((Ys ∘ eWpur_tot) ∘ eWmw_pur) ∘ blockEmb 0 hW_sub0) ∈ S_out) := by
              rw [classicalRun_append, classicalRun_cons, classicalRun_nil,
                swapZeroCodes_accepting_iff (hWpur_pos n) hWpur_lt_Wtot,
                htof, Bool.and_eq_true, hamp_idx, hout_idx]
              simp [S_out]
            simp only [ha, ↓reduceIte, hiff]
          · simp [ha]
        simp_rw [hterm]
        rw [sum_agreeOff eWpur_tot (fun _ ↦ false)]
        simp [glue_comp, measureProb, sum_filter]
      rw [hsum_num]
      have hepr := measureProb_eprMixCodes_eq_avg_orthonormal (hm_le_Wmw n) hwf_mwB x hx.le
        (univ.filter fun u : Fin (Wmw n) → Bool ↦
          u ampFin = true ∧ (u ∘ blockEmb 0 hW_sub0) ∈ S_out) b
      dsimp [Ψnum, preNum, Wpur, eWmw_pur]
      refine hepr.trans ?_
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Circuit.ofCodes_append, Circuit.eval_append]
    -- Partition indices `i : Idx` into `Bad` (`eig i < 1/10`) and `Good` (`1/10 ≤ eig i`):
    let Bad := univ.filter fun i : Idx ↦ ¬ (1 / 10 ≤ eig i)
    let Good := univ.filter fun i : Idx ↦ 1 / 10 ≤ eig i
    have hsplit_acc :
        (∑ i : Idx, mwAccOf i) =
          (∑ i ∈ Good, mwAccOf i) + (∑ i ∈ Bad, mwAccOf i) :=
      (sum_filter_add_sum_filter_not univ (fun i ↦ 1 / 10 ≤ eig i) mwAccOf).symm
    have hsplit_joint :
        (∑ i : Idx, jointOf i) =
          (∑ i ∈ Good, jointOf i) + (∑ i ∈ Bad, jointOf i) :=
      (sum_filter_add_sum_filter_not univ (fun i ↦ 1 / 10 ≤ eig i) jointOf).symm
    -- Per-eigenstate bounds:
    have hjoint_le_acc (i : Idx) : jointOf i ≤ mwAccOf i := by
      rw [← hmwAcc_indep x hx.le i]
      dsimp [jointOf]
      -- `stage2Gates n` does not touch `ampFin` (`ampW n ≥ n + m n + 2 * k n > Y.width n`)!
      have hno_amp : ∀ g ∈ Circuit.ofCodes (Wmw n) (Y.stage2Gates n), ∀ r, g.wires r ≠ ampFin := by
        refine Circuit.wires_ne_of_ofCodes fun bl t cs hg hmem ↦ ?_
        have hwf := Y.wellFormed_stage2 n (bl, t, cs) hg
        have hlt_w : (ampFin : ℕ) < Y.width n := by
          obtain _ | _ := bl
          · exact hwf.2.2 _ hmem
          · rw [hwf.2] at hmem; rcases List.mem_singleton.mp hmem with rfl; exact hwf.1
        have h1 := hwidth_eq n
        have h2 := add_lt_mwAmpWire (m n) (k n) (R n)
        dsimp [ampFin, ampW] at hlt_w
        omega
      set stMW := Circuit.eval (Circuit.ofCodes (Wmw n) (mwShifted n))
        (embedState (blockEmb n (hm_le_Wmw n)) (inputState (Wmw n) x) (b i))
      have hsub_ev :
          (univ.filter fun Y : Fin (Wmw n) → Bool ↦
            Y ampFin = true ∧ (Y ∘ blockEmb 0 hW_sub0) ∈ S_out) ⊆
          (univ.filter fun Y : Fin (Wmw n) → Bool ↦ Y ampFin = true) :=
        fun Y hY ↦ mem_filter.mpr ⟨mem_univ Y, (mem_filter.mp hY).2.1⟩
      refine (measureProb_mono _ hsub_ev).trans_eq ?_
      rw [← norm_projOutcomes_sq, ← Circuit.eval_projOutcomes_bit hno_amp true stMW,
        LinearIsometryEquiv.norm_map, norm_projOutcomes_sq]
    have hbad_sum_le : ∑ i ∈ Bad, mwAccOf i ≤ 1 / 2048 := by
      have hper (i : Idx) (hi : i ∈ Bad) :
          mwAccOf i ≤ ((2 : ℝ) ^ qExp n)⁻¹ := by
        have hle10 : eig i ≤ 1 / 10 := le_of_not_ge (mem_filter.mp hi).2
        have hmw := mw_eigenbasis_joint_measureProb (n := n) (q := qExp n) (hk_pos n) advLoc
          (hgsA_wf n) (hgsB_wf n) [] (Nat.zero_le n) univ (b.orthonormal.1 i)
          (hQ_sym.apply_eigenvectorBasis hfinrank i)
        exact (hmw.2.1 hle10).le
      calc
        ∑ i ∈ Bad, mwAccOf i
          ≤ ∑ _i ∈ Bad, ((2 : ℝ) ^ qExp n)⁻¹ := sum_le_sum hper
        _ = (Bad.card : ℝ) * ((2 : ℝ) ^ qExp n)⁻¹ := by simp
        _ ≤ ((2 : ℝ) ^ m n) * ((2 : ℝ) ^ qExp n)⁻¹ := by
            have hcard : (Bad.card : ℝ) ≤ (2 : ℝ) ^ m n := by
              have hc : Bad.card ≤ Fintype.card Idx := card_le_univ Bad
              simp only [Idx, Fintype.card_fin] at hc
              exact_mod_cast hc
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ 1 / 2048 := by
            have hpow : (2 : ℝ) ^ m n * 2048 ≤ (2 : ℝ) ^ qExp n := by
              calc (2 : ℝ) ^ m n * 2048
                  = (2 : ℝ) ^ (m n + 11) := by rw [pow_add]; norm_num
                _ ≤ (2 : ℝ) ^ qExp n := pow_le_pow_right₀ (by norm_num) (by dsimp [qExp]; omega)
            have hq_pos : (0 : ℝ) < (2 : ℝ) ^ qExp n := by positivity
            rw [← div_eq_mul_inv, div_le_iff₀ hq_pos]
            linarith
    have hgood_sum_ge : (18423 / 40960 : ℝ) ≤ ∑ i ∈ Good, mwAccOf i := by
      have hmem : i_star ∈ Good := mem_filter.mpr ⟨mem_univ i_star, by linarith⟩
      exact hacc_i_star_num.le.trans (single_le_sum (fun i _ ↦ hmwAcc_nonneg i) hmem)
    have hgood_factor (i : Idx) (hi : i ∈ Good) :
        (x ∈ L → (9 / 10 : ℝ) * mwAccOf i ≤ jointOf i) ∧
        (x ∉ L → jointOf i ≤ (1 / 10 : ℝ) * mwAccOf i) := by
      have heig10 : 1 / 10 ≤ eig i := (mem_filter.mp hi).2
      have heig_pos : 0 < eig i := by linarith
      have hmw := mw_eigenbasis_joint_measureProb (n := n) (q := qExp n) (hk_pos n) advLoc
        (hgsA_wf n) (hgsB_wf n) x hx.le S_out (b.orthonormal.1 i)
        (hQ_sym.apply_eigenvectorBasis hfinrank i)
      have hfac := hmw.2.2.2
      change eig i * jointOf i = _ * _ at hfac
      rw [hmwAcc_indep x hx.le i, (horig_eq x hx.le (b i)).2] at hfac
      have hdm := isDensityMatrix_pureState (b.orthonormal.1 i)
      have hadv_bi : Y.advProbAt n x (pureState (b i)) = eig i := by
        rw [← (horig_eq x hx.le (b i)).1]
        exact (hQ_sym.eigenvalues_eq_re_inner hfinrank i).symm
      have hadv10 : 1 / 10 ≤ Y.advProbAt n x (pureState (b i)) := by linarith
      have hcond := hsound_n x hx (b.orthonormal.1 i) hadv10
      have hadv_pos : 0 < Y.advProbAt n x (pureState (b i)) := by linarith
      refine ⟨fun hxL ↦ ?_, fun hxL ↦ ?_⟩
      · simp only [hxL, decide_true] at hcond
        have horig_ge : (9 / 10 : ℝ) * eig i ≤
            Y.jointProbAt n x true (pureState (b i)) := by
          have := (Y.le_condOutProbAt_iff hadv_pos).mp hcond
          linarith
        nlinarith [hmwAcc_nonneg i]
      · simp only [hxL, decide_false] at hcond
        have horig_false : (9 / 10 : ℝ) * eig i ≤
            Y.jointProbAt n x false (pureState (b i)) := by
          have := (Y.le_condOutProbAt_iff hadv_pos).mp hcond
          linarith
        have hsum_tf := Y.jointProbAt_true_add_false n x hdm
        have horig_le : Y.jointProbAt n x true (pureState (b i)) ≤ (1 / 10 : ℝ) * eig i := by
          linarith
        nlinarith [hmwAcc_nonneg i]
    -- Conclude `(73/100, 1)` on `L` and `(0, 1/5)` on `Lᶜ`!
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m n := by positivity
    have hpNum_le_pDen :
        Cslib.Quantum.acceptProb (Wtot n) (gsNum n) x ≤ pDen := by
      rw [hpNum_eq, hpDen_eq]
      exact div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ hjoint_le_acc i) h2m_pos.le
    refine ⟨fun hxL ↦ ⟨?_, hpNum_le_pDen⟩,
      fun hxL ↦ ⟨Cslib.Quantum.acceptProb_nonneg _ _ _, ?_⟩⟩
    · rw [hpNum_eq, hpDen_eq, hsplit_joint, hsplit_acc]
      have hgood_j : (9 / 10 : ℝ) * ∑ i ∈ Good, mwAccOf i ≤ ∑ i ∈ Good, jointOf i := by
        rw [mul_sum]
        exact sum_le_sum fun i hi ↦ (hgood_factor i hi).1 hxL
      have hbad_j : 0 ≤ ∑ i ∈ Bad, jointOf i :=
        sum_nonneg fun i _ ↦ measureProb_nonneg _ _
      have hnum_ineq :
          (73 / 100 : ℝ) * ((∑ i ∈ Good, mwAccOf i) + (∑ i ∈ Bad, mwAccOf i)) ≤
            (∑ i ∈ Good, jointOf i) + (∑ i ∈ Bad, jointOf i) := by
        linarith
      calc
        (73 / 100 : ℝ) * (((∑ i ∈ Good, mwAccOf i) + (∑ i ∈ Bad, mwAccOf i)) / (2 : ℝ) ^ m n)
          = ((73 / 100 : ℝ) * ((∑ i ∈ Good, mwAccOf i) + (∑ i ∈ Bad, mwAccOf i))) / (2 : ℝ) ^ m n :=
            (mul_div_assoc _ _ _).symm
        _ ≤ ((∑ i ∈ Good, jointOf i) + (∑ i ∈ Bad, jointOf i)) / (2 : ℝ) ^ m n :=
            div_le_div_of_nonneg_right hnum_ineq h2m_pos.le
    · rw [hpNum_eq, hpDen_eq, hsplit_joint, hsplit_acc]
      have hgood_j : ∑ i ∈ Good, jointOf i ≤ (1 / 10 : ℝ) * ∑ i ∈ Good, mwAccOf i := by
        rw [mul_sum]
        exact sum_le_sum fun i hi ↦ (hgood_factor i hi).2 hxL
      have hbad_j : ∑ i ∈ Bad, jointOf i ≤ ∑ i ∈ Bad, mwAccOf i :=
        sum_le_sum fun i _ ↦ hjoint_le_acc i
      have hbad_nonneg : 0 ≤ ∑ i ∈ Bad, mwAccOf i :=
        sum_nonneg fun i _ ↦ hmwAcc_nonneg i
      have hnum_ineq :
          (∑ i ∈ Good, jointOf i) + (∑ i ∈ Bad, jointOf i) ≤
            (1 / 5 : ℝ) * ((∑ i ∈ Good, mwAccOf i) + (∑ i ∈ Bad, mwAccOf i)) := by
        linarith
      calc
        ((∑ i ∈ Good, jointOf i) + (∑ i ∈ Bad, jointOf i)) / (2 : ℝ) ^ m n
          ≤ ((1 / 5 : ℝ) * ((∑ i ∈ Good, mwAccOf i) + (∑ i ∈ Bad, mwAccOf i))) / (2 : ℝ) ^ m n :=
            div_le_div_of_nonneg_right hnum_ineq h2m_pos.le
        _ = (1 / 5 : ℝ) * (((∑ i ∈ Good, mwAccOf i) + (∑ i ∈ Bad, mwAccOf i)) / (2 : ℝ) ^ m n) :=
            mul_div_assoc _ _ _
  -- Step 5: Assemble the `APP encBits` witness `(f, g, 1/5, 73/100)`!
  refine ⟨f, g, 1 / 5, 73 / 100, hf_gap, hg_gap, by norm_num, by norm_num, by norm_num,
    fun n ↦ ?_, fun x ↦ ?_⟩
  · have hpos_real : (0 : ℝ) < (g (List.replicate n true) : ℝ) := by
      rw [hg_prob n]
      exact mul_pos (by positivity) (hspectral_bounds n).1
    exact_mod_cast hpos_real
  · simp only [encBits_apply]
    rw [hf_prob x, hg_prob x.length]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ hadamardCount (gsNum x.length) := by positivity
    obtain ⟨hy, hn⟩ := (hspectral_bounds x.length).2 x rfl
    refine ⟨fun hxL ↦ ?_, fun hxL ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hy hxL
      exact ⟨by nlinarith, by nlinarith⟩
    · obtain ⟨h1, h2⟩ := hn hxL
      exact ⟨by nlinarith, by nlinarith⟩

end Papers.arxiv_2403_09994
