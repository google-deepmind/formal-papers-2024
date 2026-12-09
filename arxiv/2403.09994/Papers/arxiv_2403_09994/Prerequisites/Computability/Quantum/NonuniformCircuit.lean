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

public import PaperLib.Computability.Quantum.DensityQuadForm
public import PaperLib.Computability.Quantum.WireCompression

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import PaperLib.Computability.Quantum.CatalystGate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Simulation of Polynomial-Size Quantum Advice Circuits in `BQP/qpoly`

This module combines active-wire and Schmidt purification compression (`WireCompression`) with
single-qubit Hadamard-catalyst controlled gate simulation (`CatalystGate`) to prove that every
language decided by fixed-degree polynomial-size nonuniform Hadamard–Toffoli circuits with
length-dependent quantum advice belongs to uniform `BQPQPoly`
(`QuantumAdviceSIZEEventually_pow_subset_BQPQPoly`). All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Computability.Quantum.QuantumAdviceSIZEEventually_pow_subset_BQPQPoly`: for every fixed
  `k : ℕ`, `QuantumAdviceSIZEEventually (fun n ↦ n ^ k) ⊆ BQPQPoly`.
* `PaperLib.Computability.Quantum.QuantumAdviceSIZE_pow_subset_BQPQPoly`: for every fixed `k : ℕ`,
  `QuantumAdviceSIZE (fun n ↦ n ^ k) ⊆ BQPQPoly`.

## References

* S. Aaronson, *QMA/qpoly ⊆ PSPACE/poly: De-Merlinizing Quantum Protocols* (2006), Proceedings of
  the 21st Annual IEEE Conference on Computational Complexity (CCC 2006), 340–354,
  doi:10.1109/CCC.2006.32.
* A. Yu. Kitaev, A. H. Shen, and M. N. Vyalyi, *Classical and Quantum Computation* (2002), Graduate
  Studies in Mathematics 47, American Mathematical Society, Section 8.3, ISBN 978-0-8218-3229-5.

## Tags

quantum advice, BQP/qpoly, nonuniform quantum circuits, universal simulation
-/

public section

namespace PaperLib.Computability.Quantum

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Finset
open _root_.Turing.MultiTapeTM (ComputableInPolyTime encBits encList encPair encUnary)
open scoped InnerProductSpace

/-- **Universal simulation of fixed-polynomial quantum advice circuits in `BQP/qpoly`**: for every
fixed degree `k : ℕ`, `QuantumAdviceSIZEEventually (fun n ↦ n ^ k) ⊆ BQPQPoly`. -/
theorem QuantumAdviceSIZEEventually_pow_subset_BQPQPoly (k : ℕ) :
    QuantumAdviceSIZEEventually (fun n ↦ n ^ k) ⊆ BQPQPoly := by
  rintro L ⟨N₀, W_raw, m_raw, hW_raw, gs_raw, adv_raw, hwf_raw, hL_raw⟩
  classical
  let C_small (n : ℕ) : ℕ := (4 * n + 4) * 2 ^ N₀ + 3
  let S (n : ℕ) : ℕ := C_small n + n ^ k
  have hS_poly : ComputableInPolyTime S encUnary encUnary := by
    dsimp [S, C_small]
    have hpow : ComputableInPolyTime (fun n : ℕ ↦ n ^ k) encUnary encUnary := by
      clear * -
      induction k with
      | zero => simpa using ComputableInPolyTime.const 1
      | succ k ih =>
        have hid : ComputableInPolyTime (fun n : ℕ ↦ n) encUnary encUnary := by fun_prop
        simpa [pow_succ, Function.comp_def] using
          ComputableInPolyTime.unary_mul.comp (ih.prod hid)
    fun_prop
  -- First show that for EVERY `n ≥ 1`, there exist `gs_comp` of length `≤ S n` on
  -- `W_sim n := n + 6 * S n + 3 * S n` and unit `ψ_comp : Qubits (6 * S n)` deciding `L` on `{0,
  -- 1}^n`.
  let W_sim (n : ℕ) : ℕ := n + 6 * S n + 3 * S n
  have hex_all_pos (n : ℕ) (hn : 0 < n) :
      ∃ (gs' : List GateCode) (ψ' : Qubits (6 * S n)),
        gs'.length ≤ S n ∧
        (∀ g ∈ gs', WellFormed (W_sim n) g) ∧
        ‖ψ'‖ = 1 ∧
        ∀ (x : List Bool) (hx : x.length = n),
          let p := rawVerifierAcceptProb (W_sim n) (6 * S n)
            (by dsimp [W_sim]; omega : x.length + 6 * S n ≤ W_sim n) gs' x ψ'
          (x ∈ L → 2 / 3 ≤ p) ∧ (x ∉ L → p ≤ 1 / 3) := by
    by_cases hge : N₀ ≤ n
    · obtain ⟨hpos, hnorm, hwf, hlen⟩ := hwf_raw n hge
      have hlen' : (gs_raw n).length ≤ S n := hlen.trans (Nat.le_add_left _ _)
      obtain ⟨gs', ψ', h1, h2, h3, h4⟩ :=
        exists_compressed_advice_circuit (S := S n) hn (hW_raw n) hwf hlen' hnorm
      refine ⟨gs', ψ', h1, h2, h3, fun x hx ↦ ?_⟩
      dsimp only
      rw [h4 x hx]
      cases hx
      exact hL_raw x hge
    · -- Finite prefix `1 ≤ n < N₀`: build a classical reversible lookup circuit on `W_sim n`
      -- flipping a fresh target wire `outW = n + 6 * S n + (n + 1)` whenever the input matches any
      -- `w : Fin n → Bool` with `List.ofFn w ∈ L`, then swapping `0` and `outW`.
      have hn_lt : n < N₀ := not_le.mp hge
      have h2n_le : 2 ^ n ≤ 2 ^ N₀ := Nat.pow_le_pow_right (by norm_num) hn_lt.le
      have h3S : n + 2 ≤ 3 * S n := by
        dsimp [S, C_small]
        have h1 : 4 * n + 4 ≤ (4 * n + 4) * 2 ^ N₀ :=
          Nat.le_mul_of_pos_right _ (Nat.two_pow_pos N₀)
        omega
      let scrBase := n + 6 * S n
      let outW := scrBase + n
      -- Match pattern `pat : Fin n → Bool`: negate input wires `i` where `pat i = false`, chain
      -- AND into `scrBase .. scrBase + n - 1`, CNOT `scrBase + (n - 1)` into `outW`, uncompute!
      let matchPrep (pat : Fin n → Bool) : List GateCode :=
        ((List.range n).flatMap fun i ↦
          if h : i < n then (if pat ⟨i, h⟩ then [] else [(false, i, [])]) else []) ++
        ((false, scrBase, [0]) ::
          (List.range (n - 1)).map fun i ↦ (false, scrBase + i + 1, [scrBase + i, i + 1]))
      let matchOne (pat : Fin n → Bool) : List GateCode :=
        if List.ofFn pat ∈ L then
          matchPrep pat ++ [(false, outW, [scrBase + (n - 1)])] ++ (matchPrep pat).reverse
        else []
      let allPats : List (Fin n → Bool) := (univ : Finset (Fin n → Bool)).toList
      let swap0Out : List GateCode :=
        [(false, 0, [outW]), (false, outW, [0]), (false, 0, [outW])]
      let gs_lut : List GateCode := (allPats.flatMap matchOne) ++ swap0Out
      have hprep_len (pat : Fin n → Bool) : (matchPrep pat).length ≤ 2 * n := by
        have h1 : (((List.range n).flatMap fun i ↦
            if h : i < n then (if pat ⟨i, h⟩ then ([] : List GateCode) else [(false, i, [])])
            else [])).length ≤ n := by
          have : ∀ m, (((List.range m).flatMap fun i ↦
              if h : i < n then (if pat ⟨i, h⟩ then ([] : List GateCode) else [(false, i, [])])
              else [])).length ≤ m := by
            intro m; induction m with
            | zero => simp
            | succ m ih =>
              rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
              split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> omega
          exact this n
        simp only [matchPrep, List.length_append, List.length_cons, List.length_map,
          List.length_range]
        omega
      have hone_len (pat : Fin n → Bool) : (matchOne pat).length ≤ 4 * n + 1 := by
        dsimp [matchOne]
        split_ifs
        · simp only [List.length_append, List.length_singleton, List.length_reverse]
          have := hprep_len pat; omega
        · simp
      have hlut_len : gs_lut.length ≤ S n := by
        have hflat : (allPats.flatMap matchOne).length ≤ allPats.length * (4 * n + 1) := by
          have : ∀ l : List (Fin n →
            Bool), (l.flatMap matchOne).length ≤ l.length * (4 * n + 1) := by
            intro l; induction l with
            | nil => simp
            | cons p l ih =>
              simp only [List.flatMap_cons, List.length_append, List.length_cons]
              have := hone_len p; nlinarith
          exact this allPats
        have hpats_card : allPats.length = 2 ^ n := by
          simp [allPats, length_toList]
        simp only [gs_lut, swap0Out, List.length_append, List.length_cons, List.length_nil]
        dsimp [S, C_small]
        rw [hpats_card] at hflat
        have hbound : 2 ^ n * (4 * n + 1) ≤ (4 * n + 4) * 2 ^ N₀ := by
          calc 2 ^ n * (4 * n + 1)
            _ ≤ 2 ^ N₀ * (4 * n + 4) := Nat.mul_le_mul h2n_le (by omega)
            _ = (4 * n + 4) * 2 ^ N₀ := Nat.mul_comm _ _
        exact (Nat.add_le_add_right (hflat.trans hbound) 3).trans (Nat.le_add_right _ _)
      have hprep_cl (pat : Fin n → Bool) : IsClassical (W_sim n) (matchPrep pat) := by
        dsimp only [matchPrep]
        rw [IsClassical.append]
        refine ⟨IsClassical.flatMap fun i hi ↦ ?_, IsClassical.cons.mpr ⟨?_, fun g hg ↦ ?_⟩⟩
        · split_ifs <;> simp [IsClassical, WellFormed]; dsimp [W_sim]; omega
        · exact ⟨rfl, by simp, by simp; dsimp [scrBase]; omega,
            by simp; dsimp [W_sim, scrBase]; omega⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
          have := List.mem_range.mp hi
          have hi_lt : i + 1 < n := Nat.add_lt_of_lt_sub this
          refine ⟨rfl, by simp, ?_, ?_⟩
          · simp; dsimp [scrBase]; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
              forall_eq]
            dsimp [W_sim, scrBase]; exact ⟨by omega, by omega, by omega⟩
      have hlut_cl : IsClassical (W_sim n) gs_lut := by
        dsimp only [gs_lut]
        rw [IsClassical.append]
        refine ⟨IsClassical.flatMap fun pat _ ↦ ?_, ?_⟩
        · dsimp [matchOne]
          split_ifs
          · rw [IsClassical.append, IsClassical.append]
            refine ⟨⟨hprep_cl pat, ?_⟩, (hprep_cl pat).reverse⟩
            simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
            exact ⟨by simp, by simp; dsimp [outW, scrBase]; omega,
              by simp; dsimp [W_sim, outW, scrBase]; omega⟩
          · intro _ h; cases h
        · simp only [swap0Out, IsClassical, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, true_and]
          exact ⟨⟨by simp, by simp; dsimp [outW, scrBase]; omega,
              by simp; dsimp [W_sim, outW, scrBase]; omega⟩,
            ⟨by simp, by simp; dsimp [outW, scrBase]; omega,
              by simp; dsimp [W_sim, outW, scrBase]; omega⟩,
            ⟨by simp, by simp; dsimp [outW, scrBase]; omega,
              by simp; dsimp [W_sim, outW, scrBase]; omega⟩⟩
      -- Evaluate `matchOne pat` on any `X` with `X (scrBase + i) = false` (`i < n`).
      have hrun_one (pat : Fin n → Bool) (X : Fin (W_sim n) → Bool)
          (hscr : ∀ i < n, readBit X (scrBase + i) = false) :
          classicalRun (matchOne pat) X =
            if List.ofFn pat ∈ L ∧ (∀ i : Fin n, X ⟨i.val, by dsimp [W_sim]; omega⟩ = pat i) then
              Function.update X ⟨outW, by dsimp [W_sim, outW, scrBase]; omega⟩
                (!X ⟨outW, by dsimp [W_sim, outW, scrBase]; omega⟩)
            else X := by
        by_cases hpatL : List.ofFn pat ∈ L
        · conv_lhs =>
            dsimp only [matchOne]
            simp only [hpatL, ↓reduceIte]
          -- Similar to `classicalRun_ancillaZeroCheckCodes`: `matchPrep pat` leaves `outW`
          -- untouched and computes `decide (∀ i, X i = pat i)` into `scrBase + (n - 1)`.
          let negPart := (List.range n).flatMap fun i ↦
            if h : i < n then (if pat ⟨i, h⟩ then ([] : List GateCode) else [(false, i, [])])
            else []
          let Y₀ := classicalRun negPart X
          have hY₀_in (i : ℕ) (hi : i < n) :
              readBit Y₀ i = (X ⟨i, by dsimp [W_sim]; omega⟩ == pat ⟨i, hi⟩) := by
            have hcl_neg : IsClassical (W_sim n) negPart := by
              have := hprep_cl pat
              dsimp only [matchPrep] at this
              rw [IsClassical.append] at this
              exact this.1
            have hread : ∀ g ∈ negPart, ∀ g' ∈ negPart, g.2.1 ∉ g'.2.2 := by
              intro _ _ g' hg'
              simp only [negPart, List.mem_flatMap, List.mem_range] at hg'
              obtain ⟨j, hj, hg'⟩ := hg'
              split_ifs at hg'
              · cases hg'
              · rw [List.mem_singleton] at hg'; subst hg'; simp
            dsimp only [Y₀, negPart]
            rw [readBit_classicalRun_of_forall_notMem hcl_neg hread,
              readBit_of_lt _ (by dsimp [W_sim]; omega), List.foldl_flatMap]
            -- Fold over `List.range n`: only `j = i` can touch wire `i`.
            have hfold : ∀ m ≤ n,
                (List.range m).foldl
                  (fun b j ↦ ((if h : j < n then
                    if pat ⟨j, h⟩ then ([] : List GateCode) else [(false, j, [])]
                  else []).foldl
                    (fun acc g ↦ acc ^^ (decide (i = g.2.1) && g.2.2.all (readBit X))) b))
                  (X ⟨i, by dsimp [W_sim]; omega⟩) =
                if i < m then (X ⟨i, by dsimp [W_sim]; omega⟩ == pat ⟨i, hi⟩)
                else X ⟨i, by dsimp [W_sim]; omega⟩ := by
              intro m hm; induction m with
              | zero => simp
              | succ m ih =>
                rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                  ih (by omega), dite_eq_left (show m < n by omega)]
                by_cases him : i = m
                · subst him
                  simp only [lt_irrefl, ↓reduceIte, Nat.lt_succ_self]
                  cases pat ⟨i, hi⟩ <;> cases X ⟨i, by dsimp [W_sim]; omega⟩ <;> simp
                · have hiff : i < m + 1 ↔ i < m := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
                  rw [if_congr hiff rfl rfl]
                  cases pat ⟨m, hm⟩ <;> simp [him]
            simpa [hi] using hfold n le_rfl
          have hY₀_scr (i : ℕ) (hi : i < n) : readBit Y₀ (scrBase + i) = false := by
            dsimp only [Y₀]
            rw [readBit_classicalRun_of_forall_ne (fun g hg ↦ by
              simp only [negPart, List.mem_flatMap, List.mem_range] at hg
              obtain ⟨j, hj, hg⟩ := hg
              split_ifs at hg
              · cases hg
              · rw [List.mem_singleton] at hg; subst hg; dsimp [scrBase]; omega),
              hscr i hi]
          let Y₁ := classicalStep (false, scrBase, [0]) Y₀
          have hchain : ∀ s ≤ n - 1,
              let Z := classicalRun ((List.range s).map fun i ↦
                ((false, scrBase + i + 1, [scrBase + i, i + 1]) : GateCode)) Y₁
              readBit Z (scrBase + s) =
                decide (∀ i : Fin n, i.val < s + 1 → X ⟨i.val, by dsimp [W_sim]; omega⟩ = pat i) ∧
              (∀ i : ℕ, (hi : i < n) →
                readBit Z i = (X ⟨i, by dsimp [W_sim]; omega⟩ == pat ⟨i, hi⟩)) ∧
              (∀ i, s < i → i < n → readBit Z (scrBase + i) = false) := by
            intro s hs; induction s with
            | zero =>
              refine ⟨?_, fun i hi ↦ ?_, fun i hi0 hi ↦ ?_⟩
              · have hscr0 : readBit Y₀ scrBase = false := by simpa using hY₀_scr 0 hn
                dsimp only [Y₁]
                rw [List.range_zero, List.map_nil, classicalRun_nil, Nat.add_zero,
                  readBit_classicalStep]
                simp only [target_mk, show scrBase < W_sim n by dsimp [W_sim, scrBase]; omega,
                  and_self, decide_true, Bool.true_and, controls_mk, List.all_cons, List.all_nil,
                  Bool.and_true, hscr0, Bool.false_xor, hY₀_in 0 hn]
                rw [Bool.beq_eq_decide_eq]
                refine decide_eq_decide.mpr ⟨fun h0 i hi ↦ ?_,
                  fun hall ↦ hall ⟨0, hn⟩ (by simp)⟩
                have : i = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
                subst this; exact h0
              · dsimp only [Y₁]
                rw [List.range_zero, List.map_nil, classicalRun_nil, readBit_classicalStep]
                simp [show i ≠ scrBase by dsimp [scrBase]; omega, hY₀_in i hi]
              · dsimp only [Y₁]
                rw [List.range_zero, List.map_nil, classicalRun_nil, readBit_classicalStep]
                simp [Nat.ne_of_gt hi0, hY₀_scr i hi]
            | succ s ih =>
              have hs_lt : s + 1 < n := (Nat.le_sub_one_iff_lt hn).mp hs
              obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
              rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
                classicalRun_append, classicalRun_cons, classicalRun_nil]
              set Z := classicalRun ((List.range s).map fun i ↦
                ((false, scrBase + i + 1, [scrBase + i, i + 1]) : GateCode)) Y₁
              refine ⟨?_, fun i hi ↦ ?_, fun i his hi ↦ ?_⟩
              · rw [readBit_classicalStep]
                have hsame : scrBase + (s + 1) = scrBase + s + 1 := by omega
                rw [hsame]
                simp only [target_mk, show scrBase + s +
                  1 < W_sim n by dsimp [W_sim, scrBase]; omega,
                  and_self, decide_true, controls_mk, List.all_cons, List.all_nil, Bool.and_true,
                  show readBit Z (scrBase + s + 1) =
                    false by rw [← hsame]; exact ih3 (s + 1) (by omega) hs_lt,
                  Bool.false_xor, ih1, ih2 (s + 1) hs_lt]
                rw [Bool.true_and, Bool.beq_eq_decide_eq, ← Bool.decide_and]
                refine decide_eq_decide.mpr ⟨fun ⟨ha, hb⟩ i hi ↦ ?_,
                  fun hall ↦ ⟨fun i hi ↦ hall i (by omega), hall ⟨s + 1, hs_lt⟩ (by dsimp; omega)⟩⟩
                rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
                · have : i = ⟨s + 1, hs_lt⟩ := Fin.ext heq
                  subst this; exact hb
                · exact ha i hlt
              · rw [readBit_classicalStep]
                simp [show i ≠ scrBase + s + 1 by dsimp [scrBase]; omega, ih2 i hi]
              · rw [readBit_classicalStep]
                simp [show scrBase + i ≠ scrBase + s + 1 by omega, ih3 i (by omega) hi]
          have hlast : readBit (classicalRun (matchPrep pat) X) (scrBase + (n - 1)) =
              decide (∀ i : Fin n, X ⟨i.val, by dsimp [W_sim]; omega⟩ = pat i) := by
            obtain ⟨h1, -, -⟩ := hchain (n - 1) le_rfl
            dsimp only [matchPrep]
            rw [classicalRun_append, classicalRun_cons]
            refine h1.trans (decide_eq_decide.mpr ⟨fun h i ↦ h i (by omega), fun h i _ ↦ h i⟩)
          have hprep_not_out : ∀ g ∈ matchPrep pat, outW ∉ g.2.1 :: g.2.2 := by
            intro g hg
            simp only [matchPrep, List.mem_append, List.mem_flatMap, List.mem_range,
              List.mem_cons, List.mem_map] at hg
            rcases hg with ⟨i, hi, hg⟩ | rfl | ⟨i, hi, rfl⟩
            · split_ifs at hg
              · cases hg
              · rw [List.mem_singleton] at hg; subst hg; simp; dsimp [outW, scrBase]; omega
            · simp; dsimp [outW, scrBase]; omega
            · simp; dsimp [outW, scrBase]; omega
          let hout_lt : outW < W_sim n := by dsimp [W_sim, outW, scrBase]; omega
          let singleOut : Fin 1 ↪ Fin (W_sim n) :=
            ⟨![⟨outW, hout_lt⟩], fun i j _ ↦ Subsingleton.elim i j⟩
          let Yp := classicalRun (matchPrep pat) X
          have hlast_Yp : readBit Yp (scrBase + (n - 1)) =
              decide (∀ i : Fin n, X ⟨i.val, by dsimp [W_sim]; omega⟩ = pat i) := hlast
          have hYp_out : Yp ⟨outW, hout_lt⟩ = X ⟨outW, hout_lt⟩ := by
            rw [← readBit_fin Yp ⟨outW, hout_lt⟩, ← readBit_fin X ⟨outW, hout_lt⟩]
            exact readBit_classicalRun_of_forall_ne
              (fun g hg h ↦ by
                apply hprep_not_out g hg
                have heq : g.2.1 = outW := h
                rw [heq]; exact List.mem_cons_self ..) X
          let newBit := X ⟨outW, hout_lt⟩ ^^
            decide (∀ i : Fin n, X ⟨i.val, by dsimp [W_sim]; omega⟩ = pat i)
          have hmid : classicalStep (false, outW, [scrBase + (n - 1)]) Yp =
              glue singleOut (fun _ ↦ newBit) Yp := by
            funext q
            by_cases hq : q = ⟨outW, hout_lt⟩
            · subst hq
              have h1 := readBit_classicalStep (m := W_sim n)
                (false, outW, [scrBase + (n - 1)]) Yp outW
              rw [readBit_of_lt _ hout_lt, readBit_of_lt _ hout_lt] at h1
              simp only [target_mk, hout_lt, and_self, decide_true, Bool.true_and, controls_mk,
                List.all_cons, List.all_nil, Bool.and_true, hYp_out, hlast_Yp] at h1
              exact h1.trans (glue_apply_emb singleOut (fun _ ↦ newBit) Yp 0).symm
            · have h1 : classicalStep (false, outW, [scrBase + (n - 1)]) Yp q = Yp q := by
                simp [classicalStep, hout_lt, Function.update_of_ne hq]
              exact h1.trans (glue_of_not singleOut _ Yp fun i hi ↦
                hq (by rw [Subsingleton.elim i 0] at hi; exact hi.symm)).symm
          rw [classicalRun_append, classicalRun_append, classicalRun_cons, classicalRun_nil]
          change classicalRun (matchPrep pat).reverse
            (classicalStep (false, outW, [scrBase + (n - 1)]) Yp) = _
          rw [hmid, classicalRun_glue singleOut
            (fun g hg i h ↦ by
              rw [Subsingleton.elim i 0] at h
              apply hprep_not_out g (List.mem_reverse.mp hg)
              dsimp [singleOut] at h
              rw [← h]; exact List.mem_cons_self ..)
            (fun g hg i hm ↦ by
              rw [Subsingleton.elim i 0] at hm
              exact hprep_not_out g (List.mem_reverse.mp hg) (List.mem_cons_of_mem _ hm))]
          have hun : classicalRun (matchPrep pat).reverse Yp = X := by
            rw [← classicalUnrun_eq_classicalRun_reverse]
            exact classicalUnrun_classicalRun (hprep_cl pat) X
          rw [hun]
          by_cases hmatch : ∀ i : Fin n, X ⟨i.val, by dsimp [W_sim]; omega⟩ = pat i
          · conv_rhs => simp only [hpatL, hmatch, implies_true, and_self, ↓reduceIte]
            funext q
            by_cases hq : q = ⟨outW, hout_lt⟩
            · subst hq
              rw [Function.update_self]
              exact (glue_apply_emb singleOut (fun _ ↦ newBit) X 0).trans
                (by simp [newBit, hmatch])
            · rw [glue_of_not singleOut _ X (fun i hi ↦
                hq (by rw [Subsingleton.elim i 0] at hi; exact hi.symm)),
                Function.update_of_ne hq]
          · conv_rhs => simp only [hpatL, hmatch, and_false, ↓reduceIte]
            funext q
            by_cases hq : q = ⟨outW, hout_lt⟩
            · subst hq
              exact (glue_apply_emb singleOut (fun _ ↦ newBit) X 0).trans
                (by simp [newBit, hmatch])
            · exact glue_of_not singleOut _ X fun i hi ↦
                hq (by rw [Subsingleton.elim i 0] at hi; exact hi.symm)
        · simp [matchOne, hpatL]
      -- Now fold `matchOne` across `allPats` (nodup containing all `Fin n → Bool`):
      refine ⟨gs_lut, ket default, hlut_len, fun g hg ↦ (hlut_cl g hg).2, norm_ket _,
        fun x hx ↦ ?_⟩
      dsimp only
      have hWsim_x : x.length + 6 * S n ≤ W_sim n := by dsimp [W_sim]; omega
      have hglue_init :
          glue (blockEmb x.length hWsim_x)
            (default : Fin (6 * S n) → Bool) (inputState (W_sim n) x) =
          inputState (W_sim n) x := by
        funext q
        by_cases hq : x.length ≤ q.val ∧ q.val < x.length + 6 * S n
        · have hsub : q = blockEmb x.length hWsim_x ⟨q.val - x.length, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hsub, glue_apply_emb]
          change false = inputState (W_sim n) x _
          simp [inputState, List.getD_eq_getElem?_getD]
        · exact glue_of_not _ _ _ fun i hi ↦ hq (by
            have := congrArg Fin.val hi; simp at this; have := i.2; omega)
      -- Evaluate `classicalRun gs_lut (inputState (W_sim n) x)` at bit `0`:
      let patX : Fin n → Bool := fun i ↦ x.getD i.val false
      have hx_ofFn : List.ofFn patX = x := by
        apply List.ext_getElem (by simp [hx])
        intro i h1 h2; simp [patX, List.getD_eq_getElem?_getD, h2]
      have hfold_pats : ∀ (l : List (Fin n → Bool)), l.Nodup →
          let Z := classicalRun (l.flatMap matchOne) (inputState (W_sim n) x)
          (∀ i < n, readBit Z (scrBase + i) = false) ∧
          (∀ i : Fin n, Z ⟨i.val, by dsimp [W_sim]; omega⟩ = patX i) ∧
          Z ⟨outW, by dsimp [W_sim, outW, scrBase]; omega⟩ =
            decide (patX ∈ l ∧ x ∈ L) := by
        intro l hnd
        induction l using List.reverseRecOn with
        | nil =>
          refine ⟨fun i hi ↦ ?_, fun i ↦ rfl, ?_⟩
          · simp [classicalRun_nil, readBit_inputState_of_le (show x.length ≤ scrBase + i by
              dsimp [scrBase]; omega)]
          · simp [classicalRun_nil, inputState, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (show x.length ≤ outW by dsimp [outW, scrBase]; omega)]
        | append_singleton l pat ih =>
          rw [List.nodup_append] at hnd
          obtain ⟨hnd_l, -, hdisj⟩ := hnd
          obtain ⟨ih_scr, ih_in, ih_out⟩ := ih hnd_l
          rw [List.flatMap_append, List.flatMap_singleton, classicalRun_append,
            hrun_one pat _ ih_scr]
          have hmatch_iff :
              (∀ i : Fin n,
                (classicalRun (l.flatMap matchOne) (inputState (W_sim n) x))
                  ⟨i.val, by dsimp [W_sim]; omega⟩ = pat i) ↔ pat = patX := by
            simp_rw [ih_in]
            exact ⟨fun h ↦ (funext h).symm, fun h i ↦ by rw [h]⟩
          by_cases hcond : List.ofFn pat ∈ L ∧ pat = patX
          · have hcond' : List.ofFn pat ∈ L ∧
                (∀ i : Fin n, (classicalRun (l.flatMap matchOne) (inputState (W_sim n) x))
                  ⟨i.val, by dsimp [W_sim]; omega⟩ = pat i) :=
              ⟨hcond.1, hmatch_iff.mpr hcond.2⟩
            dsimp only
            simp only [hcond'.1, hcond'.2, implies_true, and_self, ↓reduceIte]
            rcases hcond with ⟨hpat_in, rfl⟩
            have hnot_l : patX ∉ l :=
              fun hm ↦ hdisj patX hm patX (List.mem_singleton_self patX) rfl
            refine ⟨fun i hi ↦ ?_, fun i ↦ ?_, ?_⟩
            · have hscr_lt : scrBase + i < W_sim n := by dsimp [W_sim, scrBase]; omega
              rw [readBit_of_lt _ hscr_lt,
                Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [outW]; omega))]
              exact (readBit_of_lt _ hscr_lt).symm.trans (ih_scr i hi)
            · rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [outW, scrBase]; omega)),
                ih_in i]
            · rw [Function.update_self, ih_out]
              simp [hnot_l, hx_ofFn ▸ hpat_in]
          · have hncond' : ¬ (List.ofFn pat ∈ L ∧
                (∀ i : Fin n, (classicalRun (l.flatMap matchOne) (inputState (W_sim n) x))
                  ⟨i.val, by dsimp [W_sim]; omega⟩ = pat i)) :=
              fun ⟨h1, h2⟩ ↦ hcond ⟨h1, hmatch_iff.mp h2⟩
            dsimp only
            simp only [hncond', ↓reduceIte]
            refine ⟨ih_scr, ih_in, ih_out.trans ?_⟩
            by_cases heq : patX = pat
            · subst heq
              have hx_not_L : x ∉ L := fun hxL ↦ hcond ⟨hx_ofFn.symm ▸ hxL, rfl⟩
              simp [hx_not_L]
            · simp [heq]
      obtain ⟨-, -, hout_val⟩ := hfold_pats allPats (nodup_toList _)
      have hpatX_mem : patX ∈ allPats := mem_toList.mpr (mem_univ patX)
      rw [rawVerifierAcceptProb_ket, hglue_init, Circuit.eval_ofCodes_ket hlut_cl]
      dsimp only [gs_lut]
      rw [classicalRun_append, measureProb_ket]
      -- Evaluate 3-CNOT swap `swap0Out` at wire `0`:
      set Zf := classicalRun (allPats.flatMap matchOne) (inputState (W_sim n) x)
      have hswap0 :
          (classicalRun swap0Out Zf) ⟨0, by dsimp [W_sim]; omega⟩ =
            Zf ⟨outW, by dsimp [W_sim, outW, scrBase]; omega⟩ := by
        rw [← readBit_fin (classicalRun swap0Out Zf) ⟨0, by dsimp [W_sim]; omega⟩]
        have hout_pos : 0 < outW := by dsimp [outW, scrBase]; omega
        have hout_lt : outW < W_sim n := by dsimp [W_sim, outW, scrBase]; omega
        have h0_lt : 0 < W_sim n := by dsimp [W_sim]; omega
        change readBit (classicalRun swap0Out Zf) 0 = _
        dsimp only [swap0Out]
        rw [classicalRun_cons, classicalRun_cons, classicalRun_cons, classicalRun_nil]
        simp only [readBit_classicalStep, target_mk, h0_lt, hout_lt, and_self, decide_true,
          show 0 ≠ outW by omega, show outW ≠ 0 by omega, Bool.true_and, controls_mk,
          List.all_cons, List.all_nil, Bool.and_true, readBit_of_lt Zf h0_lt,
          readBit_of_lt Zf hout_lt]
        cases Zf ⟨0, h0_lt⟩ <;> cases Zf ⟨outW, hout_lt⟩ <;> rfl
      have hacc_eq :
          (if classicalRun swap0Out Zf ∈ accepting (W_sim n) then (1 : ℝ) else 0) =
            if x ∈ L then 1 else 0 := by
        refine if_congr ?_ rfl rfl
        rw [mem_accepting (by dsimp [W_sim]; omega), hswap0, hout_val]
        simp [hpatX_mem]
      rw [hacc_eq]
      exact ⟨fun hxL ↦ by simp [hxL]; norm_num, fun hxL ↦ by simp [hxL]⟩
  -- Step 6: Build the single uniform verifier `V : UniformVerifierFamily` simulating
  -- `(W_sim n, S n)` via `allValidGates (W_sim n)` and `catalystQubit`!
  let G (n : ℕ) : ℕ := (allValidGates (W_sim n)).length
  have hWsim_poly : ComputableInPolyTime W_sim encUnary encUnary := by
    dsimp [W_sim]; fun_prop
  have hGates_poly := computableInPolyTime_allValidGates hWsim_poly
  have hG_poly : ComputableInPolyTime G encUnary encUnary := by
    dsimp [G]; fun_prop
  -- Witness layout for `V` at input length `n`:
  -- For `n = 0`: `witnessLength 0 = 1`, `width 0 = 1`, `gates 0 = []` (wire `0` IS witness wire
  -- `0`!).
  -- For `n ≥ 1`:
  --   `0 .. n - 1`: input `x`
  --   `n .. n + 6 * S n - 1`: quantum advice `ψ' n` (`6 * S n` wires)
  --   `n + 6 * S n .. n + 6 * S n + S n * G n - 1`: classical slot-gate control bits (`S n * G n`
  -- wires)
  --   `catWire n := n + 6 * S n + S n * G n`: `catalystQubit` (`1` wire)
  --   So `witnessLength n := 6 * S n + S n * G n + 1`!
  --   Ancilla wires (`3 * S n + 1` zero-initialized wires starting at `ancBase n := n +
  -- witnessLength n`):
  --   `ancBase n .. ancBase n + 3 * S n - 1`: the `3 * S n` ancillas of `W_sim n`
  --   `andWire n := ancBase n + 3 * S n`: clean `0`-scratch wire for controlled Toffoli!
  --   WAIT: to reuse `eval_controlledGateCodes` directly (which expects the `W_sim n` wires to sit
  --   contiguously at `0 .. W_sim n - 1`!), we simply swap the `3 * S n` ancilla wires at `ancBase
  -- n`
  --   with `n + 6 * S n .. n + 9 * S n - 1`? EVEN BETTER: no swap needed — just map each gate `g`
  --   of `allValidGates (W_sim n)` along `embedSimWire n : w < n + 6 * S n ↦ w, else w - (n + 6 * S
  -- n) + ancBase n`?
  --   Actually, swapping `n + 6 * S n + j` and `ancBase n + j` (`j < 3 * S n`) at the VERY START of
  --   the circuit takes `3 * (3 * S n)` CNOTs, placing `x`, `ψ'`, and `0^{3 S n}` contiguously on
  --   `0 .. W_sim n - 1` (`W_sim n = n + 9 * S n`) while moving the first `3 * S n` classical
  --   control bits up to `ancBase n .. ancBase n + 3 * S n - 1`!
  --   OR EVEN SIMPLER: put `3 * S n` extra witness wires set to `|0⟩` in `n + 6 * S n .. n + 9 * S
  -- n - 1`!
  --   YES!! Look! Merlin's advice in `BQP/qpoly` is TRUSTED (`advice n`), so setting witness wires
  --   `6 * S n .. 9 * S n - 1` to `|0⟩` inside `advice n` puts `x`, `ψ'`, AND `0^{3 S n}` ALREADY
  --   CONTIGUOUSLY ON `0 .. W_sim n - 1` WITH ZERO SWAP GATES!!
  --   AND put `andWire n := n + 9 * S n + S n * G n` as a zero-initialized ancilla wire AFTER the
  --   witness block? Wait: `eval_controlledGateCodes` wanted `ctrl < andWire < catWire`: put
  -- `andWire`
  --   as witness wire `9 * S n + S n * G n` (initialized to `|0⟩` in trusted `advice n`!) and
  --   `catWire` as witness wire `9 * S n + S n * G n + 1` (initialized to `catalystQubit` in
  -- trusted
  --   `advice n`!)!
  --   CHECK THAT WIRE ORDERING FOR `n ≥ 1`:
  --   - `0 .. W_sim n - 1` (`W_sim n = n + 9 * S n`): `x` (`n`), `ψ'` (`6 * S n`), `|0⟩` (`3 * S
  -- n`)!
  --   - `W_sim n .. W_sim n + S n * G n - 1`: classical slot-gate control bits `ctrl(s, j)`!
  --   - `andWire n := W_sim n + S n * G n`: `|0⟩`!
  --   - `catWire n := W_sim n + S n * G n + 1`: `catalystQubit`!
  --   - `width n := W_sim n + S n * G n + 2` (`= n + witnessLength n`!)!
  --   EVERY SINGLE INEQUALITY `W_sim n ≤ ctrl < andWire < catWire < width n` HOLDS AUTOMATICALLY!!
  let witLen (n : ℕ) : ℕ :=
    if n = 0 then 1 else 9 * S n + S n * G n + 2
  let totWidth (n : ℕ) : ℕ := n + witLen n
  let ctrlWire (n s j : ℕ) : ℕ := W_sim n + s * G n + j
  let andW (n : ℕ) : ℕ := W_sim n + S n * G n
  let catW (n : ℕ) : ℕ := W_sim n + S n * G n + 1
  let simGates (n : ℕ) : List GateCode :=
    if n = 0 then []
    else
      (List.range (S n)).flatMap fun s ↦
        (allValidGates (W_sim n)).zipIdx.flatMap fun p ↦
          controlledGateCodes (ctrlWire n s p.2) (andW n) (catW n) p.1
  have hwitLen_poly : ComputableInPolyTime witLen encUnary encUnary := by
    dsimp [witLen]; fun_prop
  have htotWidth_poly : ComputableInPolyTime totWidth encUnary encUnary := by
    dsimp [totWidth]; fun_prop
  have hctrlGate_poly : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (GateCode × ℕ)) ↦
        controlledGateCodes (ctrlWire q.1.1 q.1.2 q.2.2) (andW q.1.1) (catW q.1.1) q.2.1)
      (encPair (encPair encUnary encUnary) (encPair encGateCode encUnary))
      (encList encGateCode) := by
    dsimp [ctrlWire, andW, catW, W_sim]
    fun_prop
  have hsimGates_poly : ComputableInPolyTime simGates encUnary (encList encGateCode) := by
    have hslot : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦
          (allValidGates (W_sim p.1)).zipIdx.flatMap fun g ↦
            controlledGateCodes (ctrlWire p.1 p.2 g.2) (andW p.1) (catW p.1) g.1)
        (encPair encUnary encUnary) (encList encGateCode) := by
      have hzip : ComputableInPolyTime
          (fun p : ℕ × ℕ ↦ (allValidGates (W_sim p.1)).zipIdx)
          (encPair encUnary encUnary) (encList (encPair encGateCode encUnary)) := by fun_prop
      exact ComputableInPolyTime.flatMapWithInput hzip
        (hctrlGate_poly.comp ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.snd _ _)))
    dsimp [simGates]
    fun_prop
  have hsimGates_wf (n : ℕ) : ∀ g ∈ simGates n, WellFormed (totWidth n) g := by
    by_cases hn0 : n = 0
    · simp [simGates, hn0]
    · intro c hc
      simp only [simGates, hn0, ↓reduceIte, List.mem_flatMap, List.mem_range] at hc
      obtain ⟨s, hs, ⟨g, j⟩, hgj, hc⟩ := hc
      obtain ⟨_, hj_lt, hg_eq⟩ := List.mem_zipIdx hgj
      simp only [Nat.zero_add, Nat.sub_zero] at hj_lt hg_eq hc
      have hg_mem : g ∈ allValidGates (W_sim n) := hg_eq ▸ List.getElem_mem hj_lt
      have hg_wf : WellFormed (W_sim n) g := wellFormed_mem_allValidGates.mp hg_mem
      have hctrl_ge : W_sim n ≤ ctrlWire n s j := by dsimp [ctrlWire]; omega
      have hctrl_lt : ctrlWire n s j < andW n := by
        dsimp [ctrlWire, andW, G] at *
        have : s * (allValidGates (W_sim n)).length + j <
            S n * (allValidGates (W_sim n)).length := by
          calc
            s * (allValidGates (W_sim n)).length + j
              < s * (allValidGates (W_sim n)).length + (allValidGates (W_sim n)).length := by omega
            _ = (s + 1) * (allValidGates (W_sim n)).length := by ring
            _ ≤ S n * (allValidGates (W_sim n)).length :=
                Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hs)
        omega
      have hand_lt : andW n < catW n := by dsimp [andW, catW]; omega
      have hcat_lt : catW n < totWidth n := by
        dsimp [catW, totWidth, witLen, W_sim]; simp [hn0]; omega
      exact wellFormed_controlledGateCodes hctrl_ge hctrl_lt hand_lt hcat_lt hg_wf c hc
  let V : UniformVerifierFamily :=
    { width := totWidth
      gates := simGates
      computableInPolyTime_width := htotWidth_poly
      computableInPolyTime_gates := hsimGates_poly
      le_width := fun n ↦ Nat.le_add_right n _
      width_pos := fun n ↦ by
        dsimp [totWidth, witLen]; split_ifs <;> omega
      wellFormed := hsimGates_wf
      witnessLength := witLen
      computableInPolyTime_witnessLength := hwitLen_poly
      add_witnessLength_le := fun _ ↦ le_rfl }
  -- Construct the advice state `adviceV n : Qubits (witLen n)` for every `n : ℕ`.
  let adviceV (n : ℕ) : Qubits (witLen n) :=
    if hn0 : n = 0 then
      ket (fun _ ↦ decide ([] ∈ L))
    else
      let hpos : 0 < n := Nat.pos_of_ne_zero hn0
      let gs' := Classical.choose (hex_all_pos n hpos)
      let ψ' := Classical.choose (Classical.choose_spec (hex_all_pos n hpos))
      -- Classical bit assignment on the remaining `3 * S n + S n * G n + 1` non-`ψ'` non-catalyst
      -- wires:
      let ctrlBit (s j : ℕ) : Bool :=
        if hs : s < gs'.length then
          decide ((allValidGates (W_sim n)).idxOf gs'[s] = j)
        else false
      let witStr (z : Fin (6 * S n) → Bool) (bCat : Fin 1 → Bool) : Fin (witLen n) → Bool :=
        fun q ↦
          if h1 : q.val < 6 * S n then z ⟨q.val, h1⟩
          else if q.val < 9 * S n then false
          else if q.val < 9 * S n + S n * G n then
            let off := q.val - 9 * S n
            ctrlBit (off / G n) (off % G n)
          else if q.val = 9 * S n + S n * G n then false
          else bCat 0
      ∑ bCat : Fin 1 → Bool,
        catalystQubit.ofLp bCat •
          ∑ z : Fin (6 * S n) → Bool, ψ'.ofLp z • ket (witStr z bCat)
  have hadviceV_norm (n : ℕ) : ‖adviceV n‖ = 1 := by
    dsimp [adviceV]
    split_ifs with hn0
    · exact norm_ket _
    · set hpos : 0 < n := Nat.pos_of_ne_zero hn0
      set gs' := Classical.choose (hex_all_pos n hpos)
      set ψ' := Classical.choose (Classical.choose_spec (hex_all_pos n hpos))
      have hψ'_norm : ‖ψ'‖ = 1 :=
        (Classical.choose_spec (Classical.choose_spec (hex_all_pos n hpos))).2.2.1
      have hwit_len_eq : witLen n = 9 * S n + S n * G n + 2 := by simp [witLen, hn0]
      let ctrlBit (s j : ℕ) : Bool :=
        if hs : s < gs'.length then decide ((allValidGates (W_sim n)).idxOf gs'[s] = j) else false
      let witStr (z : Fin (6 * S n) → Bool) (bCat : Fin 1 → Bool) : Fin (witLen n) → Bool :=
        fun q ↦
          if h1 : q.val < 6 * S n then z ⟨q.val, h1⟩
          else if q.val < 9 * S n then false
          else if q.val < 9 * S n + S n * G n then
            ctrlBit ((q.val - 9 * S n) / G n) ((q.val - 9 * S n) % G n)
          else if q.val = 9 * S n + S n * G n then false
          else bCat 0
      have hwitStr_inj {z₁ z₂ : Fin (6 * S n) → Bool} {b₁ b₂ : Fin 1 → Bool}
          (heq : witStr z₁ b₁ = witStr z₂ b₂) : z₁ = z₂ ∧ b₁ = b₂ := by
        refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
        · have := congrFun heq ⟨i.val, by omega⟩; simpa [witStr, i.2] using this
        · fin_cases i
          have := congrFun heq ⟨9 * S n + S n * G n + 1, by omega⟩
          simpa [witStr, show ¬ (9 * S n + S n * G n + 1 < 6 * S n) by omega,
            show ¬ (9 * S n + S n * G n + 1 < 9 * S n) by omega,
            show ¬ (9 * S n + S n * G n + 1 < 9 * S n + S n * G n) by omega] using this
      -- Compute squared norm directly via orthonormal `ket (witStr z bCat)` states!
      let flatVec := ∑ p : (Fin (6 * S n) → Bool) × (Fin 1 → Bool),
        (catalystQubit.ofLp p.2 * ψ'.ofLp p.1) • ket (witStr p.1 p.2)
      have heq_flat :
          (∑ bCat : Fin 1 → Bool, catalystQubit.ofLp bCat •
            ∑ z : Fin (6 * S n) → Bool, ψ'.ofLp z • ket (witStr z bCat)) = flatVec := by
        dsimp [flatVec]
        rw [Fintype.sum_prod_type_right]
        refine sum_congr rfl fun bCat _ ↦ ?_
        rw [smul_sum]
        exact sum_congr rfl fun z _ ↦ smul_smul _ _ _
      rw [heq_flat, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        ← @inner_self_eq_norm_sq ℂ]
      have horth : Orthonormal ℂ (fun p : (Fin (6 * S n) → Bool) × (Fin 1 → Bool) ↦
          ket (witStr p.1 p.2)) := by
        refine ⟨fun p ↦ norm_ket _, fun p₁ p₂ hne ↦ ?_⟩
        dsimp only
        rw [PiLp.inner_apply]
        refine sum_eq_zero fun y _ ↦ ?_
        by_cases hy : y = witStr p₁.1 p₁.2
        · subst hy
          have hne_str : witStr p₁.1 p₁.2 ≠ witStr p₂.1 p₂.2 := fun h ↦
            hne (Prod.ext (hwitStr_inj h).1 (hwitStr_inj h).2)
          simp [ket_apply, hne_str]
        · simp [ket_apply, hy]
      dsimp only [flatVec]
      rw [Orthonormal.inner_sum horth]
      have hre (c : ℂ) : RCLike.re ((starRingEnd ℂ) c * c) = ‖c‖ ^ 2 := by
        rw [RCLike.conj_mul]; norm_cast
      simp only [map_sum, hre]
      rw [Fintype.sum_prod_type_right]
      calc
        ∑ bCat : Fin 1 → Bool, ∑ z : Fin (6 * S n) → Bool,
            ‖catalystQubit.ofLp bCat * ψ'.ofLp z‖ ^ 2
          = (∑ bCat : Fin 1 → Bool, ‖catalystQubit.ofLp bCat‖ ^ 2) *
              (∑ z : Fin (6 * S n) → Bool, ‖ψ'.ofLp z‖ ^ 2) := by
            rw [sum_mul]
            refine sum_congr rfl fun bCat _ ↦ ?_
            rw [mul_sum]
            exact sum_congr rfl fun z _ ↦ by rw [norm_mul, mul_pow]
        _ = ‖catalystQubit‖ ^ 2 * ‖ψ'‖ ^ 2 := by
            rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq]
        _ = 1 := by rw [norm_catalystQubit, hψ'_norm]; norm_num
  rw [mem_BQPQPoly_iff_densityMatrix]
  refine ⟨V, fun n ↦ pureState (adviceV n),
    fun n ↦ isDensityMatrix_pureState (hadviceV_norm n), fun x ↦ ?_⟩
  rw [densityQuadForm_pureState, norm_verifierAcceptLinearMap_sq]
  by_cases hx0 : x.length = 0
  · obtain rfl : x = [] := List.length_eq_zero_iff.mp hx0
    have hprob0 : V.acceptProb [] (adviceV 0) = if [] ∈ L then 1 else 0 := by
      dsimp [V, UniformVerifierFamily.acceptProb, UniformVerifierFamily.witnessQubits,
        adviceV, simGates, totWidth, witLen]
      rw [Circuit.eval_nil, embedState_ket, measureProb_ket]
      refine if_congr ?_ rfl rfl
      rw [mem_accepting (by omega)]
      have hglue : glue (blockEmb 0 (by omega)) (fun _ : Fin 1 ↦ decide ([] ∈ L))
          (inputState 1 []) ⟨0, by omega⟩ = decide ([] ∈ L) :=
        glue_apply_emb (blockEmb 0 (by omega)) _ _ 0
      rw [hglue]
      simp
    dsimp only [List.length_nil]
    rw [hprob0]
    exact ⟨fun h ↦ by simp [h]; norm_num, fun h ↦ by simp [h]⟩
  · -- Main case `n = x.length ≥ 1`:
    set n := x.length
    have hpos : 0 < n := Nat.pos_of_ne_zero hx0
    set gs' := Classical.choose (hex_all_pos n hpos)
    set ψ' := Classical.choose (Classical.choose_spec (hex_all_pos n hpos))
    obtain ⟨hgs'_len, hgs'_wf, hψ'_norm, hgs'_bounds⟩ :=
      Classical.choose_spec (Classical.choose_spec (hex_all_pos n hpos))
    -- Show `V.acceptProb x (adviceV n) = rawVerifierAcceptProb (W_sim n) (6 * S n) _ gs' x ψ'`.
    suffices hsim_eq :
        V.acceptProb x (adviceV n) =
          rawVerifierAcceptProb (W_sim n) (6 * S n)
            (Nat.le_add_right (n + 6 * S n) (3 * S n)) gs' x ψ' by
      rw [hsim_eq]
      exact hgs'_bounds x rfl
    have hwit_eq : witLen n = 9 * S n + S n * G n + 2 := by simp [witLen, hx0]
    have htot_eq : totWidth n = W_sim n + S n * G n + 2 := by
      dsimp [totWidth, W_sim]; rw [hwit_eq]; ring
    let ctrlBit (s j : ℕ) : Bool :=
      if hs : s < gs'.length then decide ((allValidGates (W_sim n)).idxOf gs'[s] = j) else false
    let auxBase : Fin (totWidth n) → Bool :=
      fun q ↦
        if q.val < W_sim n then false
        else if q.val < W_sim n + S n * G n then
          let off := q.val - W_sim n
          ctrlBit (off / G n) (off % G n)
        else false
    have hcat_lt : catW n < totWidth n := by rw [htot_eq]; dsimp [catW]; omega
    let eSim : Fin (W_sim n) ↪ Fin (totWidth n) := blockEmb 0 (by rw [htot_eq]; omega)
    let eCat : Fin 1 ↪ Fin (totWidth n) := ⟨![⟨catW n, hcat_lt⟩], fun i j _ ↦ Subsingleton.elim i j⟩
    let lift (φ : Qubits (W_sim n)) : Qubits (totWidth n) :=
      ∑ b : Fin 1 → Bool, catalystQubit.ofLp b • embedState eSim (glue eCat b auxBase) φ
    let initSim : Qubits (W_sim n) :=
      embedState (blockEmb n (Nat.le_add_right (n + 6 * S n) (3 * S n))) (inputState (W_sim n) x) ψ'
    -- Verify initial state equals `lift initSim`!
    have hinit_lift :
        embedState (V.witnessQubits n) (inputState (totWidth n) x) (adviceV n) = lift initSim := by
      dsimp [adviceV]
      rw [dite_eq_right hx0]
      dsimp [lift, initSim]
      rw [map_sum]
      refine sum_congr rfl fun bCat _ ↦ ?_
      rw [map_smul]
      congr 1
      conv_rhs => rw [← sum_smul_ket ψ']
      simp only [map_sum, map_smul, embedState_ket]
      refine sum_congr rfl fun z _ ↦ ?_
      congr 2; funext q
      by_cases hq1 : q.val < n
      · have hsub : q = eSim ⟨q.val, by dsimp [W_sim]; omega⟩ := Fin.ext (by simp [eSim])
        conv_rhs => rw [hsub, glue_apply_emb]
        rw [glue_of_not _ _ _ (fun j hj ↦ by
            have := congrArg Fin.val hj; simp [V,
              UniformVerifierFamily.witnessQubits] at this; omega),
          glue_of_not _ _ _ (fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega)]
        rfl
      · by_cases hq2 : q.val < n + 6 * S n
        · have hsub1 : q = V.witnessQubits n ⟨q.val - n, by dsimp [V]; rw [hwit_eq]; omega⟩ :=
            Fin.ext (by simp [V, UniformVerifierFamily.witnessQubits]; omega)
          have hsub2 : q = eSim ⟨q.val, by dsimp [W_sim]; omega⟩ := Fin.ext (by simp [eSim])
          have hsub3 : (⟨q.val, by dsimp [W_sim]; omega⟩ : Fin (W_sim n)) =
              blockEmb n (Nat.le_add_right (n + 6 * S n) (3 * S n)) ⟨q.val - n, by omega⟩ :=
            Fin.ext (by simp; omega)
          conv_lhs => rw [hsub1, glue_apply_emb]
          conv_rhs => rw [hsub2, glue_apply_emb, hsub3, glue_apply_emb]
          simp [show q.val - n < 6 * S n by omega]
        · by_cases hq3 : q.val < W_sim n
          · have hsub1 : q = V.witnessQubits n
                ⟨q.val - n, by dsimp [V]; dsimp [W_sim] at hq3; rw [hwit_eq]; omega⟩ :=
              Fin.ext (by simp [V, UniformVerifierFamily.witnessQubits]; omega)
            have hsub2 : q = eSim ⟨q.val, hq3⟩ := Fin.ext (by simp [eSim])
            conv_lhs => rw [hsub1, glue_apply_emb]
            conv_rhs => rw [hsub2, glue_apply_emb]
            rw [glue_of_not _ _ _ (fun j hj ↦ by
              have := congrArg Fin.val hj; simp at this; have := j.2; omega)]
            simp [show ¬ (q.val - n < 6 * S n) by omega,
              show q.val - n < 9 * S n by dsimp [W_sim] at hq3; omega,
              inputState, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (show x.length ≤ q.val by omega)]
          · rw [glue_of_not eSim _ _ (fun j hj ↦ by
              have := congrArg Fin.val hj; simp [eSim] at this; have := j.2; omega)]
            have hsub1 : q = V.witnessQubits n ⟨q.val - n, by
                have := q.2; dsimp [V, totWidth] at this ⊢; omega⟩ :=
              Fin.ext (by simp [V, UniformVerifierFamily.witnessQubits]; omega)
            conv_lhs => rw [hsub1, glue_apply_emb]
            by_cases hq_cat : q = ⟨catW n, hcat_lt⟩
            · have hq_val : q.val = catW n := congrArg Fin.val hq_cat
              conv_rhs =>
                rw [show (q : Fin (totWidth n)) = eCat 0 from hq_cat, glue_apply_emb]
              simp only [hq_val]
              dsimp [catW, W_sim]
              simp [show ¬ (n + 6 * S n + 3 * S n + S n * G n + 1 - n < 6 * S n) by omega,
                show ¬ (n + 6 * S n + 3 * S n + S n * G n + 1 - n < 9 * S n) by omega,
                show ¬ (n + 6 * S n + 3 * S n + S n * G n + 1 - n < 9 * S n + S n * G n) by omega,
                show ¬ (n + 6 * S n + 3 * S n + S n * G n + 1 - n = 9 * S n + S n * G n) by omega]
            · rw [glue_of_not eCat _ _ (fun j hj ↦ by
                rw [Subsingleton.elim j 0] at hj; exact hq_cat hj.symm)]
              dsimp only [auxBase]
              simp only [show ¬ ((q : Fin (totWidth n)).val < W_sim n) from hq3, ↓reduceIte]
              by_cases hq4 : q.val < W_sim n + S n * G n
              · simp [ctrlBit, gs',
                  show (q : Fin (totWidth n)).val < W_sim n + S n * G n from hq4,
                  show ¬ (q.val - n < 6 * S n) by omega,
                  show ¬ (q.val - n < 9 * S n) by dsimp [W_sim] at hq3; omega,
                  show q.val - n < 9 * S n + S n * G n by dsimp [W_sim] at hq4; omega,
                  show q.val - n - 9 * S n = q.val - W_sim n by dsimp [W_sim]; omega]
              · simp only [show ¬ ((q : Fin (totWidth n)).val < W_sim n + S n * G n) from hq4,
                  ↓reduceIte]
                have hq_and : q.val - n = 9 * S n + S n * G n := by
                  have hlt_tot : q.val < totWidth n := q.2
                  rw [htot_eq] at hlt_tot
                  have hne_cat : q.val ≠ catW n := fun h ↦ hq_cat (Fin.ext h)
                  dsimp [catW, W_sim] at hne_cat hlt_tot hq4
                  omega
                simp [hq_and,
                  show ¬ (9 * S n + S n * G n < 6 * S n) by omega,
                  show ¬ (9 * S n + S n * G n < 9 * S n) by omega]
    -- Induct slot-by-slot using `eval_controlledGateCodes`!
    have hand_zero : auxBase ⟨andW n, by rw [htot_eq]; dsimp [andW]; omega⟩ = false := by
      dsimp [auxBase, andW]
      simp [show ¬ (W_sim n + S n * G n < W_sim n) by omega]
    have hG_pos : 0 < G n :=
      length_allValidGates_pos (by dsimp [W_sim]; omega)
    have hctrl_aux (s j : ℕ) (hs : s < S n) (hj : j < G n) :
        auxBase ⟨ctrlWire n s j, by
          rw [htot_eq]; dsimp [ctrlWire]
          have : s * G n + j < S n * G n := by
            calc s * G n + j < s * G n + G n := by omega
              _ = (s + 1) * G n := by ring
              _ ≤ S n * G n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hs)
          omega⟩ = ctrlBit s j := by
      have hlt_prod : s * G n + j < S n * G n := by
        calc s * G n + j < s * G n + G n := by omega
          _ = (s + 1) * G n := by ring
          _ ≤ S n * G n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hs)
      dsimp [auxBase, ctrlWire]
      simp only [show ¬ (W_sim n + s * G n + j < W_sim n) by omega,
        show W_sim n + s * G n + j < W_sim n + S n * G n by omega, ↓reduceIte]
      have hsub : W_sim n + s * G n + j - W_sim n = s * G n + j := by omega
      rw [hsub]
      have hdiv : (s * G n + j) / G n = s := by
        rw [mul_comm s (G n), Nat.mul_add_div hG_pos, Nat.div_eq_zero_iff.mpr (Or.inr hj), add_zero]
      have hmod : (s * G n + j) % G n = j := by
        rw [mul_comm s (G n), Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      rw [hdiv, hmod]
    have hslot_eval (s : ℕ) (hs : s < S n) (φ : Qubits (W_sim n)) :
        Circuit.eval
          (Circuit.ofCodes (totWidth n)
            ((allValidGates (W_sim n)).zipIdx.flatMap fun p ↦
              controlledGateCodes (ctrlWire n s p.2) (andW n) (catW n) p.1))
          (lift φ) =
        if hs_gs : s < gs'.length then
          lift (Circuit.eval (Circuit.ofCodes (W_sim n) [gs'[s]]) φ)
        else lift φ := by
      -- Induct over prefixes of `(allValidGates (W_sim n)).zipIdx`:
      let Lall := allValidGates (W_sim n)
      have hprefix : ∀ (m_idx : ℕ) (hm_le : m_idx ≤ Lall.length),
          Circuit.eval
            (Circuit.ofCodes (totWidth n)
              ((Lall.take m_idx).zipIdx.flatMap fun p ↦
                controlledGateCodes (ctrlWire n s p.2) (andW n) (catW n) p.1))
            (lift φ) =
          if hs_gs : s < gs'.length then
            if Lall.idxOf gs'[s] < m_idx then
              lift (Circuit.eval (Circuit.ofCodes (W_sim n) [gs'[s]]) φ)
            else lift φ
          else lift φ := by
        intro m_idx hm_le
        induction m_idx with
        | zero => simp
        | succ m_idx ih =>
          have hm_lt : m_idx < Lall.length := Nat.lt_of_succ_le hm_le
          rw [List.take_add_one, List.getElem?_eq_getElem hm_lt, Option.toList_some,
            List.zipIdx_append, List.length_take_of_le hm_lt.le, Nat.zero_add,
            List.zipIdx_singleton, List.flatMap_append, List.flatMap_singleton,
            Circuit.ofCodes_append, Circuit.eval_append, ih hm_lt.le]
          have hg_wf : WellFormed (W_sim n) Lall[m_idx] :=
            wellFormed_mem_allValidGates.mp (List.getElem_mem hm_lt)
          have hctrl_ge : W_sim n ≤ ctrlWire n s m_idx := by dsimp [ctrlWire]; omega
          have hctrl_lt : ctrlWire n s m_idx < andW n := by
            dsimp [ctrlWire, andW, G, Lall]
            have : s * (allValidGates (W_sim n)).length + m_idx <
                S n * (allValidGates (W_sim n)).length := by
              calc s * (allValidGates (W_sim n)).length + m_idx
                  < s * (allValidGates (W_sim n)).length +
                      (allValidGates (W_sim n)).length := by dsimp [Lall] at hm_lt; omega
                _ = (s + 1) * (allValidGates (W_sim n)).length := by ring
                _ ≤ S n * (allValidGates (W_sim n)).length :=
                    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hs)
            omega
          have hand_lt : andW n < catW n := by dsimp [andW, catW]; omega
          let curSt : Qubits (W_sim n) :=
            if hs_gs : s < gs'.length then
              if Lall.idxOf gs'[s] < m_idx then
                Circuit.eval (Circuit.ofCodes (W_sim n) [gs'[s]]) φ
              else φ
            else φ
          have hcur :
              (if hs_gs : s < gs'.length then
                if Lall.idxOf gs'[s] < m_idx then
                  lift (Circuit.eval (Circuit.ofCodes (W_sim n) [gs'[s]]) φ)
                else lift φ
              else lift φ) = lift curSt := by
            dsimp only [curSt]; split_ifs <;> rfl
          dsimp only
          rw [hcur, eval_controlledGateCodes hctrl_ge hctrl_lt hand_lt hcat_lt hg_wf auxBase
              hand_zero,
            hctrl_aux s m_idx hs hm_lt]
          by_cases hs_len : s < gs'.length
          · have hc_val : ctrlBit s m_idx = decide (Lall.idxOf gs'[s] = m_idx) :=
              dite_eq_left hs_len
            simp only [hc_val]
            dsimp only [curSt]
            rw [dite_eq_left hs_len, dite_eq_left hs_len]
            by_cases hidx_eq : Lall.idxOf gs'[s] = m_idx
            · have hget_eq : Lall[m_idx] = gs'[s] := by
                cases hidx_eq
                exact List.getElem_idxOf hm_lt
              simp only [hidx_eq, lt_irrefl, Nat.lt_succ_self, decide_true, ↓reduceIte, hget_eq]
              rfl
            · simp only [hidx_eq, decide_false, Bool.false_eq_true, ↓reduceIte]
              change lift (if Lall.idxOf gs'[s] < m_idx then
                  Circuit.eval (Circuit.ofCodes (W_sim n) [gs'[s]]) φ else φ) = _
              have hiff : Lall.idxOf gs'[s] < m_idx ↔ Lall.idxOf gs'[s] < m_idx + 1 := by omega
              rw [if_congr hiff rfl rfl]
              split_ifs <;> rfl
          · have hc_val : ctrlBit s m_idx = false := dite_eq_right hs_len
            simp only [hc_val, Bool.false_eq_true, ↓reduceIte]
            dsimp only [curSt]
            rw [dite_eq_right hs_len, dite_eq_right hs_len]
      have hfull := hprefix Lall.length le_rfl
      rw [List.take_length] at hfull
      rw [hfull]
      by_cases hs_gs : s < gs'.length
      · have hmem : gs'[s] ∈ Lall :=
          wellFormed_mem_allValidGates.mpr (hgs'_wf _ (List.getElem_mem hs_gs))
        have hidx_lt : Lall.idxOf gs'[s] < Lall.length := List.idxOf_lt_length_of_mem hmem
        rw [dite_eq_left hs_gs, dite_eq_left hs_gs]
        simp only [hidx_lt, ↓reduceIte]
      · rw [dite_eq_right hs_gs, dite_eq_right hs_gs]
    have hall_slots : ∀ (r : ℕ) (hr : r ≤ S n),
        Circuit.eval
          (Circuit.ofCodes (totWidth n)
            ((List.range r).flatMap fun s ↦
              (allValidGates (W_sim n)).zipIdx.flatMap fun p ↦
                controlledGateCodes (ctrlWire n s p.2) (andW n) (catW n) p.1))
          (lift initSim) =
        lift (Circuit.eval (Circuit.ofCodes (W_sim n) (gs'.take r)) initSim) := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          Circuit.ofCodes_append, Circuit.eval_append, ih (Nat.le_of_succ_le hr),
          hslot_eval r (Nat.lt_of_succ_le hr)]
        by_cases hr_gs : r < gs'.length
        · rw [dite_eq_left hr_gs, List.take_add_one, List.getElem?_eq_getElem hr_gs,
            Option.toList_some, Circuit.ofCodes_append, Circuit.eval_append]
        · rw [dite_eq_right hr_gs, List.take_of_length_le (by omega),
            List.take_of_length_le (by omega)]
    -- Finish by computing `measureProb (lift Φ) (accepting (totWidth n))`!
    have hx_ne0 : x.length ≠ 0 := hx0
    dsimp [UniformVerifierFamily.acceptProb, V]
    rw [hinit_lift]
    dsimp [simGates]
    simp only [hx_ne0, ↓reduceIte]
    change measureProb
      (Circuit.eval
        (Circuit.ofCodes (totWidth n)
          ((List.range (S n)).flatMap fun s ↦
            (allValidGates (W_sim n)).zipIdx.flatMap fun p ↦
              controlledGateCodes (ctrlWire n s p.2) (andW n) (catW n) p.1))
        (lift initSim))
      (accepting (totWidth n)) = _
    rw [hall_slots (S n) le_rfl, List.take_of_length_le hgs'_len]
    set Φ := Circuit.eval (Circuit.ofCodes (W_sim n) gs') initSim
    dsimp [lift]
    -- Orthogonal catalyst branches `b : Fin 1 → Bool` sum to `‖catalystQubit‖^2 * measureProb Φ
    -- (accepting _) = measureProb Φ (accepting _)`:
    have hdisj_cat {b₁ b₂ : Fin 1 → Bool} {Y : Fin (totWidth n) → Bool}
        (ha1 : AgreeOff eSim Y (glue eCat b₁ auxBase))
        (ha2 : AgreeOff eSim Y (glue eCat b₂ auxBase)) : b₁ = b₂ := by
      funext i; fin_cases i
      have hcat_off : ∀ j : Fin (W_sim n), eSim j ≠ ⟨catW n, hcat_lt⟩ := by
        intro j hj; have := congrArg Fin.val hj; simp [eSim, catW] at this; have := j.2; omega
      have heq := (ha1 ⟨catW n, hcat_lt⟩ hcat_off).symm.trans (ha2 ⟨catW n, hcat_lt⟩ hcat_off)
      simpa [show (⟨catW n, hcat_lt⟩ : Fin (totWidth n)) = eCat 0 from rfl] using heq
    rw [measureProb]
    have hpoint (Y : Fin (totWidth n) → Bool) :
        ‖(∑ b : Fin 1 → Bool,
            catalystQubit.ofLp b • embedState eSim (glue eCat b auxBase) Φ).ofLp Y‖ ^ 2 =
          ∑ b : Fin 1 → Bool,
            ‖catalystQubit.ofLp b‖ ^ 2 *
              ‖(embedState eSim (glue eCat b auxBase) Φ).ofLp Y‖ ^ 2 := by
      by_cases hex : ∃ b₀, AgreeOff eSim Y (glue eCat b₀ auxBase)
      · obtain ⟨b₀, hb₀⟩ := hex
        rw [WithLp.ofLp_sum, Finset.sum_apply,
          sum_eq_single b₀ (fun b _ hne ↦ by
            rw [WithLp.ofLp_smul, Pi.smul_apply, embedState_apply]
            have hna : ¬ AgreeOff eSim Y (glue eCat b auxBase) := fun ha ↦ hne (hdisj_cat ha hb₀)
            simp [hna]) (by simp),
          sum_eq_single b₀ (fun b _ hne ↦ by
            rw [embedState_apply]
            have hna : ¬ AgreeOff eSim Y (glue eCat b auxBase) := fun ha ↦ hne (hdisj_cat ha hb₀)
            simp [hna]) (by simp)]
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
      · push Not at hex
        rw [WithLp.ofLp_sum, Finset.sum_apply,
          sum_eq_zero (fun b _ ↦ by
            rw [WithLp.ofLp_smul, Pi.smul_apply, embedState_apply]; simp [hex b]),
          sum_eq_zero (fun b _ ↦ by
            rw [embedState_apply]; simp [hex b]),
          norm_zero, sq, mul_zero]
    simp_rw [hpoint]
    rw [sum_comm]
    have hinner (b : Fin 1 → Bool) :
        (∑ Y ∈ accepting (totWidth n),
          ‖catalystQubit.ofLp b‖ ^ 2 *
            ‖(embedState eSim (glue eCat b auxBase) Φ).ofLp Y‖ ^ 2) =
          ‖catalystQubit.ofLp b‖ ^ 2 * measureProb Φ (accepting (W_sim n)) := by
      rw [← mul_sum]
      congr 1
      have hsum_acc :
          (∑ Y ∈ accepting (totWidth n),
            ‖(embedState eSim (glue eCat b auxBase) Φ).ofLp Y‖ ^ 2) =
          ∑ Y : Fin (totWidth n) → Bool,
            if Y ∈ accepting (totWidth n) then
              ‖(embedState eSim (glue eCat b auxBase) Φ).ofLp Y‖ ^ 2 else 0 := by
        simp
      rw [hsum_acc]
      have hterm (Y : Fin (totWidth n) → Bool) :
          (if Y ∈ accepting (totWidth n) then
            ‖(embedState eSim (glue eCat b auxBase) Φ).ofLp Y‖ ^ 2 else 0) =
          if AgreeOff eSim Y (glue eCat b auxBase) then
            (if (Y ∘ eSim) ∈ accepting (W_sim n) then ‖Φ.ofLp (Y ∘ eSim)‖ ^ 2 else 0)
          else 0 := by
        rw [embedState_apply]
        by_cases ha : AgreeOff eSim Y (glue eCat b auxBase)
        · have hacc_iff : Y ∈ accepting (totWidth n) ↔ (Y ∘ eSim) ∈ accepting (W_sim n) := by
            rw [mem_accepting (by rw [htot_eq]; dsimp [W_sim]; omega),
              mem_accepting (by dsimp [W_sim]; omega)]
            rfl
          simp [ha, hacc_iff]
        · by_cases hY : Y ∈ accepting (totWidth n) <;> simp [hY, ha]
      simp_rw [hterm]
      rw [sum_agreeOff eSim (glue eCat b auxBase)]
      simp [glue_comp, measureProb]
    simp_rw [hinner, ← sum_mul, ← EuclideanSpace.norm_sq_eq, norm_catalystQubit, one_pow, one_mul]
    rw [← norm_restrictOutcomes_sq, norm_restrictOutcomes_sq_eq_rawVerifierAcceptProb]

/-- Fixed-polynomial quantum circuits with quantum advice belong to `BQPQPoly`. -/
theorem QuantumAdviceSIZE_pow_subset_BQPQPoly (k : ℕ) :
    QuantumAdviceSIZE (fun n ↦ n ^ k) ⊆ BQPQPoly :=
  (QuantumAdviceSIZE_subset_QuantumAdviceSIZEEventually _).trans
    (QuantumAdviceSIZEEventually_pow_subset_BQPQPoly k)

-- Non-vacuity check: the nontrivial language `{x | x.headD false = true}` belongs to
-- `QuantumSIZE (fun _ ↦ 0)` and hence to `BQPQPoly`.
example :
    ∃ L : Set (List Bool),
      L.Nonempty ∧ Lᶜ.Nonempty ∧
      L ∈ QuantumSIZE (fun _ ↦ 0) ∧
      L ∈ BQPQPoly := by
  let L : Set (List Bool) := {x | x.headD false = true}
  have hQS : L ∈ QuantumSIZE (fun _ ↦ 0) := by
    refine ⟨fun n ↦ n + 1, fun _ ↦ [], fun n ↦ ⟨Nat.le_succ n, Nat.succ_pos n, by simp, by simp⟩,
      fun x ↦ ?_⟩
    have hp : Cslib.Quantum.acceptProb (x.length + 1) [] x =
        if x.headD false = true then 1 else 0 := by
      rw [Cslib.Quantum.acceptProb, Circuit.run, Circuit.ofCodes_nil, Circuit.eval_nil,
        measureProb_ket]
      refine if_congr ?_ rfl rfl
      rw [mem_accepting (Nat.succ_pos _)]
      rcases x with _ | ⟨b, xs⟩ <;> rfl
    rw [hp]
    exact ⟨fun hx ↦ by simp [L] at hx; simp [hx]; norm_num,
      fun hx ↦ by simp [L] at hx; simp [hx]⟩
  exact ⟨L, ⟨[true], rfl⟩, ⟨[false], by simp [L]⟩, hQS,
    QuantumAdviceSIZE_pow_subset_BQPQPoly 0
      (QuantumSIZE_subset_QuantumAdviceSIZE _
        (by
          obtain ⟨W, gs, hwf, hL⟩ := hQS
          exact ⟨W, gs, fun n ↦ ⟨(hwf n).1, (hwf n).2.1, (hwf n).2.2.1,
            (hwf n).2.2.2.trans (by simp)⟩, hL⟩))⟩

end PaperLib.Computability.Quantum
