# Computationally Bounded Robust Compilation and Universally Composable Security

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the abstract framework and all definitions, axioms, lemmas, propositions,
and theorems in Sections 2–5 of Künnemann, Patrignani, and Cecchetti (`arXiv:2401.15041v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Source & Attribution

- **Title**: *Computationally Bounded Robust Compilation and Universally Composable Security*
- **Author(s)**: Robert Künnemann, Marco Patrignani, Ethan Cecchetti
- **Copyright**: Copyright © 2024 Robert Künnemann, Marco Patrignani, Ethan Cecchetti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.15041 (`arXiv:2401.15041v1`); DOI: https://doi.org/10.1109/CSF61375.2024.00024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers **all 21 formal mathematical items** in Sections 2–5 of `main.tex`
(8 definitions, 4 semantic axioms packaged as a structure/predicates with concrete inhabitants,
4 lemmas, 2 propositions, and 3 main theorems), together with the inline definitions and
instantiations (`Behav`, `CH`, `Hyp`, `HypCls`, `Emul`, statistical UC via `≅`, and
non-symmetric behavioral refinement via `⊆`), all proved under standard Lean axioms.

Section 6 of the paper presents an external CryptoVerif mechanization of the WireGuard record
subprotocol (~200 lines of CryptoVerif code external to `main.tex`, summarized by three oracle
excerpts and a 7-step script description); that external tool case study is outside the Lean 4
theorem scope of this package.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2401_15041` across the five modules under
`Papers/arxiv_2401_15041/`:

| Module | Contents |
| :--- | :--- |
| `Indistinguishability.lean` | Definition 2 (`EnsembleIndist`), exact equivalence to `Cslib.Crypto.Negligible` over `Cslib.Crypto.Game` (`PMF Bool`) and `Cslib.Crypto.Game.Indistinguishable`, and extended-real indistinguishability `WeightIndist`. |
| `RobustCompilation.lean` | `TraceSemantics`, `RHC` (Definition 4), `PRHC` (Definition 7), `PRHP` (Definition 8), `hypEq`, `hypEqCls`, `emulSet`, Proposition 1, Lemmas 1, 3, and 4, Theorem 3 (`prhc_iff_prhp_hypEqCls`, requiring only reflexivity and transitivity), `RHC ↔ PRHP Set.univ True True`, behavioral refinement (`⊆`), and sequential `PRHC` composition. |
| `ComputationalRC.lean` | `ParamTrace`, `behavAt`, `traceBitWeight`, `compInd` / `progCompInd` (Definition 5), `statInd` (`≅`), `CRHC` (Definition 6), `compHyperOf`, `compHyper`, Proposition 2, Theorem 1 (`crhc_iff_prhp_compHyper`, `crhc_iff_forall_compHyper`), and statistical hyperproperty preservation. |
| `UCConnection.lean` | `PerfUC` (Definition 1), `CompUC` (Definition 3), `StatUC`, `UCRCSemantics` (Axioms 1, 2, 4), `NonProbEnvCompleteComp` (Axiom 3) and its perfect/statistical counterparts, `CanonEnvHalts`, the trace-weight semantic bridge (`traceBitWeight_behavT_eq_execT`, `traceBitWeight_behavS_eq_execS`), Lemma 2 (`compUC_iff_mem_emulSet`, `perfUC_iff_mem_emulSet_eq`, `statUC_iff_mem_emulSet`), Theorem 2 (`crhc_iff_forall_compUC`), and the recovered perfect and statistical UC–RC correspondences. |
| `Witnesses.lean` | Concrete interactive commitment/leakage protocol model (`protoBridge`) inhabiting `UCRCSemantics`, all Axiom 3 variants, and `CanonEnvHalts` (`protoBridge_joint_nonvacuous`); strict separations of `CompUC` from `PerfUC` and `StatUC`, `CRHC` from `RHC` (`protoCompiler_crhc_and_not_rhc`), and `PRHC (· ⊆ ·)` from `PRHC Eq`; and the counterexample (`ceBridge_compUC_statUC_and_unrestricted_fail`, `ceBridge_traceBitWeight_ne_execT`) showing why `compInd`, `compHyperOf`, and `statInd` require non-probabilistic environments under `Axiom 2`. |

## Statement Correspondence (`main.tex`)

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2401_15041.*`) |
| :--- | :--- |
| Definition 1 (`def:perf-uc`, L426–430) | `PerfUC` |
| Definition 2 (`def:indist`, L444–450) | `EnsembleIndist`, `ensembleIndist_iff_negligible` |
| Definition 3 (`def:comp-uc`, L457–461) | `CompUC`, `compUC_iff_gameIndistinguishable` |
| Definition 4 (`def:rhc`, L481–486) | `RHC`, `rhc_iff_behav_eq`, `rhc_iff_prhp_univ` |
| Behavior definitions (L553–557) | `TraceSemantics.behav`, `behavAt`, `traceBitWeight` |
| Definition 5 (`def:prgm-comp-ind`, L566–572) | `compInd`, `progCompInd` |
| Definition 6 (`defn:comprhc`, L598–603) | `CRHC` |
| Hyperproperties `CH(F)`, `CH` (L656–669) | `compHyperOf`, `compHyper` |
| Theorem 1 (`thm:comprhc-ch`, L671–679) | `crhc_iff_prhp_compHyper`, `crhc_iff_forall_compHyper` |
| Axiom 1 (`ax:uc-rc`, L702–707) | `UCRCSemantics.ax_uc_rc_trg`, `UCRCSemantics.ax_uc_rc_src` |
| Axiom 2 (`ax:canon-env`, L711–716) | `UCRCSemantics.ax_canon_env_trg`, `UCRCSemantics.ax_canon_env_src` |
| Axiom 3 (`ax:nonprob-complete`, L722–726) | `UCRCSemantics.NonProbEnvCompleteComp` (and `NonProbEnvCompletePerf`, `NonProbEnvCompleteStat`) |
| Axiom 4 (`ax:final-bit`, L738–743) | `UCRCSemantics.ax_final_bit_trg`, `UCRCSemantics.ax_final_bit_src` |
| Theorem 2 (`thm:compRHCeqUC`, L746–749) | `UCRCSemantics.crhc_iff_forall_compUC` |
| Definition 7 (`def:pred-rhc`, L781–790) | `PRHC` |
| Proposition 1 (unlabeled, L799–807) | `prhc_eq_true_iff_rhc` |
| Proposition 2 (`prop:comprhc-is-predrhc`, L814–816) | `prhc_compInd_iff_crhc` |
| Definition 8 (`def:pred-rhpx`, L825–833) | `PRHP` |
| `Hyp_{≡,Q}(F)`, `HypCls_{≡,Q}` (L854–860) | `hypEq`, `hypEqCls` |
| Theorem 3 (`thm:predrhc-is-predrhpx`, L866–874) | `prhc_iff_prhp_hypEqCls` |
| Statistical UC & `≅` (§4.1, L906–914) | `statInd`, `StatUC`, `UCRCSemantics.statUC_iff_mem_emulSet`, `UCRCSemantics.prhc_statInd_iff_forall_statUC` |
| Behavioral refinement `⊆` (§4.1, L992–994) | `prhc_subset_iff_prhp_hypEqCls`, `prhc_subset_strictly_weaker_than_eq` |
| Emulation set `Emul` (L1011–1016) | `emulSet` |
| Lemma 1 (`lem:emul-is-rhc`, L1023–1025) | `prhc_iff_forall_mem_emulSet` |
| Lemma 2 (`lem:emul-is-uc`, L1029–1034) | `UCRCSemantics.compUC_iff_mem_emulSet`, `UCRCSemantics.perfUC_iff_mem_emulSet_eq` |
| Lemma 3 (`lem:emul-is-rhp`, L1051–1058) | `prhp_hypEqCls_iff_emulSet_subset` |
| Lemma 4 (`lem:emul-in-eq-contain`, L1061–1067) | `mem_emulSet_iff_emulSet_subset` |

## Formalization Notes

- **Non-probabilistic environment restriction in `compInd`, `compHyperOf`, and `statInd`
  (Definition 5 `main.tex:566-572`, `CH(F)` `main.tex:656-659`, Section 4.1 `main.tex:909`,
  Theorem 2 `main.tex:746-749`, Lemma 2 `main.tex:1029-1034`)**:
  In `main.tex:514-515`, `Behav(W)|_Z` is defined as the distribution over final bits for the
  subset of behaviors consistent with environment `Z`, and `Axiom 2` (`ax:canon-env`,
  `main.tex:711-716`) equates `ExecT_n(Z, ·)` with `ExecT_n(z(m), ·)` specifically when `Z` is
  non-probabilistic, while `Axiom 3` (`ax:nonprob-complete`, `main.tex:722-726`) bridges
  non-probabilistic environments back to arbitrary probabilistic environments. When `Z` is
  probabilistic, summing unweighted trace probabilities over all traces consistent with `Z`
  (`traceBitWeight`) need not yield a probability distribution or match `Exec_n(Z, ·)`—for
  example, when an environment samples among `2^n` queries uniformly at random while the target
  and source protocols differ by a negligible `2^-(n+2)` bias per query, both `CompUC` and
  `StatUC` hold, yet the unweighted trace-weight difference remains constant `1/4`
  (`ceBridge_traceBitWeight_ne_execT` and `ceBridge_compUC_statUC_and_unrestricted_fail` in
  `Witnesses.lean`). Consequently, without restricting `Z` to non-probabilistic environments in
  `compInd`, `compHyperOf`, and `statInd`, the literal subset-restriction forms of Lemma 2 and
  Theorem 2 do not hold. Restricting `Z` to deterministic environments (`isNonProb Z` /
  `Z ∈ B.nonProbEnvs`) in `compInd`, `compHyperOf`, and `statInd` makes `traceBitWeight` align
  with `Exec` via `Axiom 2`, while `CompUC`, `PerfUC`, and `StatUC` still quantify over all
  (including probabilistic) environments and are recovered via `Axiom 3` in Lemma 2 and
  Theorem 2.
- **Canonical-environment halting specification (`main.tex:699-700`, Lemma 2 `main.tex:1031`)**:
  The prose definition of the canonical environment `z(m)` (`main.tex:699-700`) states that
  `z(m)` halts with final bit `1` after producing `μ`. We package this as an explicit
  `CanonEnvHalts` hypothesis (relaxed from final bit `1` to halting with some bit `∃ b : Bool`)
  solely on the perfect-UC equivalences (`perfUC_iff_mem_emulSet_eq` and
  `rhc_iff_forall_perfUC`). The computational and statistical UC correspondences
  (`compUC_iff_mem_emulSet`, `crhc_iff_forall_compUC`, `statUC_iff_mem_emulSet`,
  `prhc_statInd_iff_forall_statUC`) and the reverse direction `perfUC_of_mem_emulSet_eq` require
  no halting assumption, and `protoBridge_canonEnvHalts` witnesses `CanonEnvHalts` on the
  concrete protocol model.
- **Canonical probability, extended-real trace weights (`WeightIndist`), and finite traces**:
  Binary execution distributions use `Cslib.Crypto.Game` (`PMF Bool`) and finite trace
  distributions use `PMF (List Act)` matching the finite-trace domain of Axioms 1–4
  (`main.tex:704, 738`). Because arbitrary trace sets `T : Set (ParamTrace Act)` in `CH` and
  `HypCls` need not have finite total weight, `traceBitWeight` is valued in `ℝ≥0∞` and compared
  via `ennDiff` in `WeightIndist`, avoiding `⊤.toReal = 0` totalization artifacts while
  agreeing identically with `EnsembleIndist` on `PMF Bool` ensembles
  (`weightIndist_of_game_iff`).

## Related formalizations

- **uc-is-sc.github.io — compUCisRC (Isabelle/HOL formalization by Robert Künnemann, Marco Patrignani, and Ethan Cecchetti)** ([https://uc-is-sc.github.io/](https://uc-is-sc.github.io/)) — Authors' original Isabelle/HOL formalization (compUCisRC, hosted via https://github.com/uc-is-sc/uc-is-sc.github.io) accompanying arXiv:2401.15041 (IEEE CSF 2024); this Lean 4 package is an independent AI-generated formalization from the paper.
