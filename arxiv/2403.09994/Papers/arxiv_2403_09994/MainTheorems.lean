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

public import PaperLib.Computability.Quantum.WireCompression
public import Papers.arxiv_2403_09994.PPInYQPStar
public import Papers.arxiv_2403_09994.YQPinAPP

import CslibFrontier.Computability.Complexity.Classes.QMA.Counting
import CslibFrontier.Computability.Complexity.Classes.QMA.MA
import PaperLib.Computability.Quantum.CircuitLowerBound
import Papers.arxiv_2403_09994.Prerequisites.Computability.Quantum.NonuniformCircuit

/-!
# Section 3 Main Results: Corollary 3.2 (`PP^{YQP*} = PP`), Theorem 3.3, and Theorem 3.4

This module formalizes Corollary 3.2, Theorem 3.3, and Theorem 3.4 (`main.tex:757–825`) of Justin
Yirka, *"Even quantum advice is unlikely to solve PP"* (`arXiv:2403.09994v2`), strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems:

* **Corollary 3.2 (`lem:YQPisLow`, `main.tex:760–762`)**: `YQP*` is `PP`-low (`PPWithOracle A enc =
  PP enc` for every `A ∈ YQP*`, and `PPWithClassOracle YQPStar enc = PP enc`), proved from
  `YQP* ⊆ APP` (`lemma_3_1_YQPStar_subset_APP`) and `PP^APP = PP`.
* **Theorem 3.3 (`thm:main`, `main.tex:779–807`)**: if `PP ⊆ BQP/qpoly`, then the Counting
  Hierarchy collapses to `CH = QMA = YQP*` (and `CH = PP = YQP*`), combining the unconditional
  proof `PP ⊆ BQP/qpoly → PP ⊆ YQP*` (`pp_subset_yqpStar_of_pp_subset_bqpQPoly`) with
  Corollary 3.2 (`CountingHierarchy_eq_PP_of_PP_low`).
* **Theorem 3.4 (`thm:PPcircs`, `main.tex:813–825`)**: `PP` does not have quantum circuits of size
  `n^k` for any fixed `k : ℕ`, even with quantum advice (proved for `QuantumAdviceSIZE`,
  `QuantumSIZE`, and their asymptotic `Eventually` strengthenings via Theorem 3.3 and
  `not_PWithClassOracle_PP_subset_QuantumAdviceSIZEEventually`).
-/

public section

namespace Papers.arxiv_2403_09994

open Cslib Cslib.Complexity
open PaperLib PaperLib.Computability PaperLib.Computability.Quantum
open _root_.Turing.MultiTapeTM (encBits)

/-! ### 1. Corollary 3.2 (`lem:YQPisLow`, `main.tex:760–762`): `YQP*` is `PP`-low -/

/-- **Corollary 3.2 (`lem:YQPisLow`, `main.tex:760–762`, per-oracle form)**: every language
`A ∈ YQP*` is low for `PP` (`PPWithOracle A enc = PP enc`), proved under standard Lean axioms. -/
theorem corollary_3_2_PPWithOracle_eq_PP {α : Type} {A : Set (List Bool)}
    (hA : A ∈ YQPStar) (enc : α ↪ List Bool) :
    PPWithOracle A enc = PP enc :=
  PPWithOracle_eq_PP_of_mem_APP (lemma_3_1_YQPStar_subset_APP hA) enc

/-- **Corollary 3.2 (`lem:YQPisLow`, `main.tex:760–762`, class-oracle form)**: `PP^{YQP*} = PP`,
proved under standard Lean axioms. -/
theorem corollary_3_2_PP_YQPStar_eq_PP {α : Type} (enc : α ↪ List Bool) :
    PPWithClassOracle YQPStar enc = PP enc :=
  PPWithClassOracle_eq_PP_of_forall_low
    ⟨∅, bqp_subset_yqpStar (BPP_subset_BQP (P_subset_BPP empty_mem_P))⟩
    fun _ hA ↦ corollary_3_2_PPWithOracle_eq_PP hA enc

/-! ### 2. Theorem 3.3 (`thm:main`, `main.tex:779–807`): Counting Hierarchy Collapse -/

/-- **Theorem 3.3 (`thm:main`, `main.tex:779–807`)**: if `PP ⊆ BQP/qpoly`, then the Counting
Hierarchy collapses to `CH = QMA = YQP*` (and `CH = PP = YQP*`). -/
theorem theorem_3_3_countingHierarchy_collapse
    (h : PP encBits ⊆ BQPQPoly) :
    CountingHierarchy encBits = QMA encBits ∧
    QMA encBits = YQPStar ∧
    CountingHierarchy encBits = PP encBits := by
  have hPP_YQP : PP encBits ⊆ YQPStar := pp_subset_yqpStar_of_pp_subset_bqpQPoly h
  have hYQP_QMA : YQPStar ⊆ QMA encBits := yqpStar_subset_yqp.trans yqp_subset_qma
  have hQMA_PP : QMA encBits ⊆ PP encBits := QMA_subset_PP
  have hYQP_eq_PP : YQPStar = PP encBits :=
    Set.Subset.antisymm (hYQP_QMA.trans hQMA_PP) hPP_YQP
  have hQMA_eq_YQP : QMA encBits = YQPStar :=
    Set.Subset.antisymm (hQMA_PP.trans hPP_YQP) hYQP_QMA
  have hCH_eq_PP : CountingHierarchy encBits = PP encBits :=
    CountingHierarchy_eq_PP_of_PP_low encBits hPP_YQP
      (fun _ hA ↦ corollary_3_2_PPWithOracle_eq_PP hA encBits)
      (fun _ hA ↦ corollary_3_2_PPWithOracle_eq_PP hA encBits)
  exact ⟨hCH_eq_PP.trans (hYQP_eq_PP.symm.trans hQMA_eq_YQP.symm), hQMA_eq_YQP, hCH_eq_PP⟩

/-! ### 3. Theorem 3.4 (`thm:PPcircs`, `main.tex:813–825`): `PP` Quantum-Advice Circuit Bounds -/

/-- **Theorem 3.4 (`thm:PPcircs`, `main.tex:813–825`, asymptotic quantum-advice form)**: for every
fixed `k : ℕ`, `PP` is not contained in `QuantumAdviceSIZEEventually (fun n ↦ n ^ k)`. -/
theorem theorem_3_4_PP_not_subset_QuantumAdviceSIZEEventually (k : ℕ) :
    ¬ (PP encBits ⊆ QuantumAdviceSIZEEventually (fun n ↦ n ^ k)) := by
  intro hPP_cir
  have hPP_bqp : PP encBits ⊆ BQPQPoly :=
    hPP_cir.trans (QuantumAdviceSIZEEventually_pow_subset_BQPQPoly k)
  have hCH_PP : CountingHierarchy encBits = PP encBits :=
    (theorem_3_3_countingHierarchy_collapse hPP_bqp).2.2
  have hPPP_PP : PWithClassOracle (PP encBits) encBits ⊆ PP encBits :=
    hCH_PP ▸ PWithClassOracle_PP_subset_CountingHierarchy encBits
  exact not_PWithClassOracle_PP_subset_QuantumAdviceSIZEEventually k (hPPP_PP.trans hPP_cir)

/-- **Theorem 3.4 (`thm:PPcircs`, `main.tex:813–825`, quantum-advice form)**: `PP` does not have
quantum circuits of size `n^k` for any fixed `k : ℕ`, even if the circuits can use quantum
advice. -/
theorem theorem_3_4_PP_not_subset_QuantumAdviceSIZE (k : ℕ) :
    ¬ (PP encBits ⊆ QuantumAdviceSIZE (fun n ↦ n ^ k)) :=
  fun h ↦ theorem_3_4_PP_not_subset_QuantumAdviceSIZEEventually k
    (h.trans (QuantumAdviceSIZE_subset_QuantumAdviceSIZEEventually _))

/-- **Theorem 3.4 (`thm:PPcircs`, `main.tex:813–825`, asymptotic unassisted form)**: `PP` is not
contained in `QuantumSIZEEventually (fun n ↦ n ^ k)` for any fixed `k : ℕ`. -/
theorem theorem_3_4_PP_not_subset_QuantumSIZEEventually (k : ℕ) :
    ¬ (PP encBits ⊆ QuantumSIZEEventually (fun n ↦ n ^ k)) :=
  fun h ↦ theorem_3_4_PP_not_subset_QuantumAdviceSIZEEventually k
    (h.trans (QuantumSIZEEventually_subset_QuantumAdviceSIZEEventually _))

/-- **Theorem 3.4 (`thm:PPcircs`, `main.tex:813–825`, unassisted quantum circuits form)**: `PP`
does not have quantum circuits of size `n^k` for any fixed `k : ℕ`. -/
theorem theorem_3_4_PP_not_subset_QuantumSIZE (k : ℕ) :
    ¬ (PP encBits ⊆ QuantumSIZE (fun n ↦ n ^ k)) :=
  fun h ↦ theorem_3_4_PP_not_subset_QuantumAdviceSIZE k
    (h.trans (QuantumSIZE_subset_QuantumAdviceSIZE _))

/-- Non-vacuity witness for Corollary 3.2 and Theorem 3.4: there exists a concrete non-degenerate
language in `YQPStar` that is `PP`-low, and for every `k : ℕ` there exists a concrete language
`L_k ∈ PP encBits` outside `QuantumAdviceSIZE (fun n ↦ n ^ k)`. -/
theorem exists_PP_language_not_in_QuantumAdviceSIZE (k : ℕ) :
    (∃ A : Set (List Bool), A.Nonempty ∧ Aᶜ.Nonempty ∧ A ∈ YQPStar ∧
      PPWithOracle A encBits = PP encBits) ∧
    (∃ L : Set (List Bool), L ∈ PP encBits ∧ L ∉ QuantumAdviceSIZE (fun n ↦ n ^ k)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨A, hne, hne_c, hY, -⟩ := exists_nontrivial_mem_YQPStar_and_APP
    exact ⟨A, hne, hne_c, hY, corollary_3_2_PPWithOracle_eq_PP hY encBits⟩
  · by_contra hno
    push Not at hno
    exact theorem_3_4_PP_not_subset_QuantumAdviceSIZE k fun L hL ↦ hno L hL

end Papers.arxiv_2403_09994
