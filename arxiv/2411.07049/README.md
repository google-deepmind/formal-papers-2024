# Formalization of `arXiv:2411.07049`: Verified Performance-Optimal Causally-Consistent Database Transactions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the models, invariants, reduction theorem, refinement theorem,
and main correctness theorem of Eiger-PORT+ from *"Pushing the Limit: Verified Performance-Optimal
Causally-Consistent Database Transactions"* (`arXiv:2411.07049v2`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Pushing the Limit: Verified Performance-Optimal Causally-Consistent Database Transactions*
- **Author(s)**: Shabnam Ghasemirad, Christoph Sprenger, Si Liu, Luca Multazzu, David Basin
- **Copyright**: Copyright © 2024 Shabnam Ghasemirad, Christoph Sprenger, Si Liu, Luca Multazzu, David Basin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.07049 (`arXiv:2411.07049v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Dependencies

All mathematical models, definitions, invariants, examples, lemmas, and theorems in Sections 2–4
and Appendix A of `arXiv:2411.07049v2` are formalized inside `namespace Papers.arxiv_2411_07049`
and exported through `Papers/arxiv_2411_07049.lean`. Section 5 of the paper presents empirical
deployment and benchmark evaluations and contains no formal mathematical theorems.

- **Upstream `Cslib` reuse**: Labeled transition systems, multi-step execution traces (`LTS.MTr`),
  and reachability (`LTS.CanReach`) are built directly on `Cslib.LTS`
  (`Cslib.Foundations.Semantics.LTS.Basic`).
- **Universe polymorphism**: Key spaces (`Key`), value spaces (`Val`), and client identifier spaces
  (`ClientID`) are polymorphic across arbitrary universes (`Type uK`, `Type uV`, `Type uC`),
  requiring only `[Fintype Key]` and `[Nonempty Key]` (for finite `min`/`max` over partitions in
  `gst` and `clClock` updates) and `[LinearOrder ClientID]` (for unique tie-breaking timestamps
  `(cts, cl)`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2411_07049.lean` | Root umbrella re-exporting all submodules |
| `TransitionSystem.lean` | `TransitionSystem` (on `Cslib.LTS`), `reach`, `IsInvariant`, `TransitionSystem.Refines`, `TransitionSystem.RefinesWithInv` |
| `AbstractModel.lean` | Abstract TCCv transaction model `absTCCv` (`I_TCCv`), `canCommitTCCv`, `LWW`, `RYW`, `viewWf`, `IsUpdateKV` |
| `Protocol.lean` | Eiger-PORT+ LTS `epp`, commit-ordered LTS `eppOrdered`, `extendCtsOrder`, `refMapEPP`, `eventMapEPP` |
| `InvariantDefs.lean` | Inductive invariant `EPPInv` (all 5 categories of Section 4.4) and static consequence theorems |
| `ReadInvariants.lean` | Preservation of `EPPInv` across read-path transitions (`clReadInvoke`, `registerRead`, `clReadDone`) |
| `WriteInvariants.lean` | Preservation of `EPPInv` across write-path transitions (`clWriteInvoke`, `prepareWrite`, `clWriteCommit`, `commitWrite`, `clWriteDone`) |
| `Invariants.lean` | Combined `eppInv_invariant`, `eppInv_invariant_ordered`, `epp_ts_chain`, `epp_views_wf`, `epp_views_closed`, `epp_ctsOrder_sorted` |
| `Refinement.lean` | Refinement proof (`eppOrdered_refines_absTCCv`) and Lemma 2 (`epp_refinement`) |
| `Commutation.lean` | Causal conflict relation `EPPConflict`, Lamport time `stepLamportTime`, adjacent-step commutation (`epp_commute_of_not_conflict`) |
| `TraceOrder.lean` | Finite traces `EPPTrace` and Lamport-clock monotonicity along causal conflicts (`eppTrace_conflict_time_le`) |
| `Reduction.lean` | Adjacent swaps, backward conflict-cone reordering, Lemma 1 (`epp_reduction`), and Theorem 1 (`epp_correct`) |
| `Examples.lean` | Example 1 (`example1_eigerPort_diverges`, `example1_epp_converges`), strict-chain disproofs, and inverted-commit execution witness |

## Statement Correspondence

| Source Reference (`arXiv:2411.07049v2`, `main.tex`) | Lean Declaration (`Papers.arxiv_2411_07049.*`) | Summary |
| :--- | :--- | :--- |
| Section 2.2 (`subsec:lts-refinement`, lines 430–448) | `TransitionSystem`, `TransitionSystem.Refines`, `TransitionSystem.RefinesWithInv`, `TransitionSystem.reach_subset_of_refinesWithInv` | LTS reachability, invariants, and simulation refinement |
| Section 2.3 (`subsec:abstract-transaction-model`, lines 450–545) | `absTCCv`, `canCommitTCCv`, `viewWf`, `LWW`, `RYW`, `nextTxids`, `IsUpdateKV` | Centralized multi-versioned KVS and abstract TCCv LTS `I_TCCv` |
| Section 3.2, Example 1 (lines 598–618) | `example1_eigerPort_diverges`, `example1_epp_converges` | Eiger-PORT divergence vs. Eiger-PORT+ convergence on `Y₁ < Y₃ < Y₄` |
| Section 4.1, 4.3, Appendix A (lines 637–779, 820–857, 1027–1158) | `epp`, `eppOrdered`, `refMapEPP`, `eventMapEPP`, `eppOrdered_reach_subset` | Distributed Eiger-PORT+ model, restricted commit-ordered model, and refinement mappings |
| Section 4.4 (`subsubsec:invariants-ep+`, lines 904–920) | `EPPInv`, `eppInv_invariant`, `epp_ts_chain`, `epp_views_wf`, `epp_views_closed`, `epp_ctsOrder_sorted` | Inductive protocol invariants across all five categories (see Formalization Notes below) |
| Section 4.4, Lemma 1 (`lem:epp-reduction`, lines 875–884) | `epp_reduction` | `(epp initVal).reach = (eppOrdered initVal).reach` |
| Section 4.4, Lemma 2 (`lem:epp-refinement`, lines 890–902) | `epp_refinement` | `refMapEPP initVal '' (eppOrdered initVal).reach ⊆ (absTCCv initVal).reach` |
| Section 4.4, Theorem 1 (`thm:epp-correct`, lines 862–865) | `epp_correct` | `refMapEPP initVal '' (epp initVal).reach ⊆ (absTCCv initVal).reach` |
| Non-vacuity & strictness witness | `epp_inverted_commit_witness` | Concrete 6-step execution separating `eppTr` from `eppOrderedTr` while verifying Lemma 1 and Theorem 1 |

## Formalization Notes

- **Non-strict timestamp chain in Section 4.4 (`arXiv:2411.07049v2`, `main.tex:912`)**:
  Section 4.4 prose states the timestamp invariant with strict inequalities
  (`gst s cl < lst_map s cl k < lst s k < svr_clock s k`, describing the four timestamps as
  strictly increasing). Under the protocol definitions of Figures 4–5 and Appendix A, strict
  inequality does not hold in general:
  1. On any nonempty key and client space, the initial configuration `eppInitConfig` satisfies
     `gst = lstMap k = lst = svrClock = 0`, refuting the universal strict chain
     (`Papers.arxiv_2411_07049.epp_strict_ts_chain_false`).
  2. Even on non-initial reachable states with strictly positive server clocks, equalities arise
     naturally after a write commits with no other prepared writes (`lst' = svrClock'`), when
     `clWriteDone` copies `lst` into `lstMap`, and because `gst` is defined as the minimum of
     `lstMap` over all keys. `Papers.arxiv_2411_07049.epp_strict_ts_chain_nontrivial_counterexample`
     exhibits a concrete 5-step reachable state on `Fin 2` keys and `Fin 2` clients with
     `svrClock 0 = 3`, `lst 0 = svrClock 0`, `lstMap 0 = lst 0`, and `gst = lstMap 1 = 0`.
  3. The sharp invariant `gst s cl ≤ lst_map s cl k ≤ lst s k ≤ svr_clock s k` holds for all
     reachable states (`Papers.arxiv_2411_07049.epp_ts_chain`, part of `EPPInv`) and suffices
     without modification for all downstream proofs (Lemma 1 `epp_reduction`, Lemma 2
     `epp_refinement`, and Theorem 1 `epp_correct`).
- **Model presentation details**:
  - In `AbstractModel.lean` and `Protocol.lean`, update steps that depend on unbounded quantifiers
    or minimum/maximum witnesses (`IsUpdateKV`, `IsViewUpdate`, `IsNextLst`, `IsFnUpdate`) are
    formulated relationally so that all public definitions avoid classical choice, while remaining
    extensionally identical to the paper's transition rules.
  - Because `Fintype Key` and `Nonempty Key` are needed for `Finset.inf'`/`Finset.sup` in
    `clReadInvoke` and `clWriteDone` (`gst` minimum over keys, maximum server clock over written
    keys), `epp`, `eppOrdered`, `epp_reduction`, `epp_refinement`, and `epp_correct` carry
    `[Fintype Key]`, `[Nonempty Key]` (matching the finite nonempty set of servers/partitions in
    Section 4.1), and `[LinearOrder ClientID]` (matching the totally ordered client identifiers
    used in unique commit timestamps `(cts, cl)` in Section 4.1).

## Related formalizations

- **EPplus (Isabelle/HOL formalization by Shabnam Ghasemirad, Christoph Sprenger, Si Liu, Luca Multazzu, and David Basin)** ([https://github.com/ShabnamRad/EPplus](https://github.com/ShabnamRad/EPplus)) — Authors' original Isabelle/HOL formalization of the Eiger-PORT+ protocol and its reduction/refinement proof of TCCv accompanying arXiv:2411.07049 (TACAS 2025, doi:10.1007/978-3-031-90660-2_3); this Lean 4 package is an independent AI-generated formalization from the paper.
- **Pushing the Limit: Verified Performance-Optimal Causally-Consistent Database Transactions — TACAS 2025 Artifact (Isabelle/HOL formalization by Ghasemirad et al.)** ([https://zenodo.org/records/14622074](https://zenodo.org/records/14622074)) — Authors' archived TACAS 2025 Isabelle/HOL artifact (doi:10.5281/zenodo.14622074, concept doi:10.5281/zenodo.14622073) accompanying arXiv:2411.07049; this Lean 4 package is an independent AI-generated formalization from the paper.
