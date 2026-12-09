# Even Quantum Advice Is Unlikely to Solve `PP` (`arXiv:2403.09994v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete unconditional Lean 4 formalization of **"Even quantum advice is unlikely to solve PP"** by **Justin Yirka** (`arXiv:2403.09994v2`; *Theory of Computing*, Vol. 21 (2025), Article 7, pp. 1–13).

Every definition, lemma, corollary, and theorem of the paper — **Definition 2.1** (`YQP`, `YQP*`), **Definition 2.2** (`APP`), **Lemma 2.3** (acceptance probabilities of uniform quantum circuits as `GapP` ratios), **Lemma 3.1** (`YQP* ⊆ APP` via Marriott–Watrous strong in-place amplification on the maximally mixed state), **Corollary 3.2** (`PP^{YQP*} = PP`), **Theorem 3.3** (conditional Counting Hierarchy collapse `PP ⊆ BQP/qpoly → CH = QMA = YQP* = PP`), and **Theorem 3.4** (unconditional fixed-polynomial quantum-advice circuit lower bound `PP ⊈ QuantumAdviceSIZE(n^k)`) — is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Even quantum advice is unlikely to solve PP*
- **Author(s)**: Justin Yirka
- **Copyright**: Copyright © 2024 Justin Yirka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09994 (`arXiv:2403.09994v2`); DOI: https://doi.org/10.4086/toc.2025.v021a007; Theory of Computing Volume 21 (2025) Article 7 pp. 1-13 [Note]
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2403_09994.lean` — Top-level umbrella module exporting the complete formalization.
- `Papers/arxiv_2403_09994/Defs.lean` — Section 2 preliminaries (`main.tex:347–486`):
  - **Definition 2.1** (`def:YQP`, `main.tex:388–414`): `Papers.arxiv_2403_09994.TwoStageQuantumFamily`, `Papers.arxiv_2403_09994.YQP`, `Papers.arxiv_2403_09994.YQPStar`, plus `bqp_subset_yqpStar`, `yqpStar_subset_yqp`, `yqp_subset_qma`, and `yqp_subset_bqpQPoly` (`main.tex:421–422`).
  - **Definition 2.2** (`def:APP`, `main.tex:433–443`): `Papers.arxiv_2403_09994.APP` and `app_subset_pp` (`main.tex:453`).
  - **Lemma 2.3** (`lem:quantumGapP`, `main.tex:477–485`): `Papers.arxiv_2403_09994.lemma_2_3_quantum_circuit_acceptProb_gapP` and `Papers.arxiv_2403_09994.lemma_2_3_literal_five_pow_refuted`.
- `Papers/arxiv_2403_09994/YQPinAPP.lean` — Section 3, **Lemma 3.1** (`lem:YQPinAPP`, `main.tex:506–755`):
  - `Papers.arxiv_2403_09994.lemma_3_1_YQPStar_subset_APP`: proves `YQPStar ⊆ APP encBits` with explicit promise thresholds `(λ, υ) = (1/5, 73/100) = (0.2, 0.73)`.
- `Papers/arxiv_2403_09994/{EvalPermHelpers,EvalPerm,Stage1Layout,Stage1Test,TestOneTrace,FredkinStopBranch,FredkinStop,TestOneBridge,TestOneCircuit,PPInYQPStarHelpers,PPInYQPStarBridge,PPInYQPStar}.lean` — Unconditional proof of `PP ⊆ BQP/qpoly → PP ⊆ YQP*` (`Papers.arxiv_2403_09994.pp_subset_yqpStar_of_pp_subset_bqpQPoly`):
  - Uniform `EvalPerm` binary-search subroutine (`EvalPermHelpers`, `EvalPerm`), Stage-1 layout, query, and Fredkin-guarded random-stopping test framework (`Stage1Layout`, `Stage1Test`, `TestOneTrace`, `FredkinStopBranch`, `FredkinStop`), uniform quantum LFKN `TestOne` circuit (`TestOneBridge`, `TestOneCircuit`), and Lipton–CRT Stage-2 evaluation + density-matrix soundness (`PPInYQPStarHelpers`, `PPInYQPStarBridge`, `PPInYQPStar`).
- `Papers/arxiv_2403_09994/MainTheorems.lean` — Section 3 consequences (`main.tex:757–825`):
  - **Corollary 3.2** (`lem:YQPisLow`, `main.tex:760–762`): `Papers.arxiv_2403_09994.corollary_3_2_PPWithOracle_eq_PP` and `Papers.arxiv_2403_09994.corollary_3_2_PP_YQPStar_eq_PP` (`PP^{YQP*} = PP`).
  - **Theorem 3.3** (`thm:main`, `main.tex:779–807`): `Papers.arxiv_2403_09994.pp_subset_yqpStar_of_pp_subset_bqpQPoly` and `Papers.arxiv_2403_09994.theorem_3_3_countingHierarchy_collapse` (`PP ⊆ BQP/qpoly → CH = QMA = YQP* ∧ CH = PP`).
  - **Theorem 3.4** (`thm:PPcircs`, `main.tex:813–825`): `Papers.arxiv_2403_09994.theorem_3_4_PP_not_subset_QuantumAdviceSIZE`, `Papers.arxiv_2403_09994.theorem_3_4_PP_not_subset_QuantumSIZE`, their asymptotic `Eventually` forms, and non-vacuity witness `Papers.arxiv_2403_09994.exists_PP_language_not_in_QuantumAdviceSIZE`.

### Shared `PaperLib` Foundations Introduced

- `PaperLib/Computability/Complexity/APP.lean`: Fenner's `GapP`-ratio characterization of `APP`, Chebyshev constant-gap amplification, Fenner's product-denominator query weights, `PP`-lowness of `APP` (`PPWithOracle_eq_PP_of_mem_APP`), and Counting Hierarchy collapse (`CountingHierarchy_eq_PP_of_PP_low`).
- `PaperLib/Computability/Complexity/ModularCRT.lean` & `PaperLib/Computability/Complexity/PermanentIP.lean`: polynomial-time explicit CRT prime selection and reconstruction (`crtPrimesPrefix`, `crtReconstruct`), Valiant's `PP`-to-`ZeroOnePermanent` reduction (`exists_pp_zeroOnePermanent_reduction`), Lipton random self-reduction and interpolation (`liptonDecodeNat`), and the LFKN permanent sumcheck soundness theorem (`lfkn_round_soundness`).
- `Papers/arxiv_2403_09994/Prerequisites/Computability/Quantum/WitnessPurification.lean` & `Papers/arxiv_2403_09994/Prerequisites/Computability/Quantum/MarriottWatrous.lean`: positive acceptance operators, reversible ancilla-zero checks, `(2R + 1)`-pass Marriott–Watrous strong in-place amplification (`mwCodes`), Jordan 2D eigenbasis Markov parity factorization (`mw_eigenbasis_joint_measureProb`), and Bell-pair maximally mixed witness preparation (`eprMixCodes`).
- `PaperLib/Computability/Quantum/DensityQuadForm.lean`, `PaperLib/Computability/Quantum/WireCompression.lean`, `PaperLib/Computability/Quantum/CatalystGate.lean`, `Papers/arxiv_2403_09994/Prerequisites/Computability/Quantum/NonuniformCircuit.lean`, & `Papers/arxiv_2403_09994/Prerequisites/Computability/Quantum/ObliviousQMA.lean`: spectral convex decomposition of density matrices, `BQPQPoly`, nonuniform circuit size classes `QuantumSIZE` / `QuantumAdviceSIZE` with wire compression and single-qubit Hadamard-catalyst universal simulation (`QuantumAdviceSIZEEventually_pow_subset_BQPQPoly`), and two-stage quantum proof classes `YQP`, `YQPStar`, and `YQPStarPoly`.
- `PaperLib/Computability/Quantum/ReversibleFunction.lean`, `PaperLib/Computability/Quantum/CircuitEncoding.lean`, & `PaperLib/Computability/Quantum/CircuitLowerBound.lean`: clean polynomial-time reversible compilation (`exists_cleanReversibleFamily`), prefix-free quantum circuit encoding and universal simulation, and Aaronson's unconditional `P^PP` circuit lower bound against fixed-polynomial quantum-advice circuits (`not_PWithClassOracle_PP_subset_QuantumAdviceSIZEEventually`).

## Formalization Notes

- **Lemma 2.3 (`main.tex:477–485`, `arXiv:2403.09994v2`) — `2^{t(n)}` vs. `5^{t(n)}` circuit denominator**: Lemma 2.3 states that for any polynomial-time uniform family of quantum circuits `{Q_n}` of size bounded by a polynomial `t(n)`, there exists `f ∈ GapP` with `Pr[Q_n(x) accepts] = f(x) / 5^{t(n)}`, citing Watrous (2008, Section IV.5) for uniform circuit families alongside Fortnow and Rogers (1999, Lemma 3.2) for quantum Turing machines. In Fortnow and Rogers's quantum Turing machine model, transition amplitudes lie in `{0, ±3/5, ±4/5, ±1}`, producing powers of `5` in the denominator; in the standard Hadamard–Toffoli uniform quantum circuit model of Watrous (2008, Section IV.5), gate matrix entries lie in `{0, ±1, ±1/√2}` and acceptance probabilities are dyadic rationals `f(x) / 2^{t(n)}`. In `Papers.arxiv_2403_09994.Defs`, we prove under standard Lean axioms both:
  1. `Papers.arxiv_2403_09994.lemma_2_3_literal_five_pow_refuted` (paired with `Papers.arxiv_2403_09994.exists_uniformCircuitFamily_size_bounded`), showing that the 1-gate uniform Hadamard family `singleHadamardFamily` accepts `x = [false]` with probability `1 / 2 ≠ f(x) / 5^{t(|x|)}` for every integer-valued `f` and polynomial `t`; and
  2. `Papers.arxiv_2403_09994.lemma_2_3_quantum_circuit_acceptProb_gapP`, proving the exact `f(x) / 2^{t(|x|)}` identity for every polynomial-time uniform Hadamard–Toffoli family, which substitutes seamlessly into the common-denominator ratio cancellation in Lemma 3.1 (`main.tex:596–616`).
