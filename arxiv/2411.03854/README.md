# Functional Tilings and the Coven–Meyerowitz Tiling Conditions (`arXiv:2411.03854`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gergely Kiss, Itay Londner, Máté Matolcsi, and Gábor Somlai,
*Functional Tilings and the Coven-Meyerowitz Tiling Conditions* (`arXiv:2411.03854`,
*Discrete Analysis* 2025:18, DOI: `10.19086/da.144131`, published 15 September 2025).

All definitions and theorems are proved under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using shared integer-tiling, Fourier, and linear-programming
infrastructure from `Mathlib`, `TauCeti`, and `PaperLib`.

## Source & Attribution

- **Title**: *Functional tilings and the Coven-Meyerowitz tiling conditions*
- **Author(s)**: Gergely Kiss, Itay Londner, Máté Matolcsi, Gábor Somlai
- **Copyright**: Copyright © 2025 Gergely Kiss, Itay Londner, Máté Matolcsi, Gábor Somlai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03854 (`arXiv:2411.03854v3`, *Discrete Analysis* 2025:18, DOI: `10.19086/da.144131`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary of Results

### Counterexamples to Problems 1.1 and 1.2

[`CyclicPdCounterexample.lean`](Papers/arxiv_2411_03854/CyclicPdCounterexample.lean)
proves the negations of `PdTilingImpliesProperTilingProblem` and
`PdTilingCovenMeyerowitzProblem`. A single 60-point set in `ZMod 1800` has a pd-tiling
complement and fails `(T1)`. The necessary `(T1)` condition excludes a proper tiling
complement. The construction is from Pietro Bogani's AI-assisted Weak Tiling project.
The Lean proofs use OpenAI Codex and OpenAI Batch assistance and build on the original
authors’ definitions, Mathlib and PaperLib. Both negations use the standard Lean axioms.

Every mathematical definition, theorem, proposition, lemma, corollary, and proof in the compiled
source (`Final_version.tex`) is formalized inside
`namespace Papers.arxiv_2411_03854` under standard Lean axioms:

- **Section 1 (`Defs.lean`, `AutoCorrAveraging.lean`, `PeriodicExtension.lean`)**:
  Newman periodicity and cyclic reduction (`newman_periodicity_and_cyclic_reduction`), complex
  and real mask polynomials (`complexMaskPoly`, `ZMod.realMaskPoly`), total weights
  (`totalWeight`), exact-$\gcd$ step classes and step functions, four-way polynomial/cyclotomic/
  Fourier cyclic tiling characterization (`isTiling_tfae_poly_cyclotomic_fourier`), the
  Coven–Meyerowitz theorem (`covenMeyerowitzTheorem`), real `(T1)` and `(T2)` conditions
  (`RealSatisfiesT1`, `RealSatisfiesT2`), weak, pd-, and functional pd-tiling predicates, the three
  Section 1 problems (`PdTilingImpliesProperTilingProblem`, `PdTilingCovenMeyerowitzProblem`,
  `FunctionalPdTilingT2Problem`), unaveraged and unit-averaged set autocorrelations, the
  Ramanujan–Möbius step-class DFT formula (`dft_gcdStratum_stepClass_formula`), $\delta_M$
  positivity bounds (`setAutoCorrAvg_ge_deltaLowerBound`, `dft_setAutoCorrAvg_ge_deltaLowerBound`),
  cyclotomic preservation under averaging, periodic extension of counterexamples to every nonzero
  multiple $M'$ of $p^4 q^2$ (`exists_functionalPdTiling_stepFun_t1_not_t2_of_dvd`), and
  non-existence of `(T1)` functional pd-tiling counterexamples to `(T2)` for semiprime moduli
  $M = p q$ (`realSatisfiesT2_of_isFunctionalPdTiling_mul_primes`).
- **Section 2 (`DelsarteLP.lean`)**:
  Divisor classes `divSetStar`, Sands's tiling theorem (`sands_tiling_iff`), step-closed
  Cayley graphs (`cayleyGraph`, `setCayleyGraph`) and clique characterizations
  (`exists_isTiling_divSetStar_subset_iff_cliqueNum_mul_eq`), Delsarte LP parameters
  `delsartePlus`, `delsarteMinus`, `delsarteDeltaPlus` and reciprocals `lambdaPlus`,
  `lambdaMinus`, `lambdaDeltaPlus`, monotonicity (`delsarteDeltaPlus_le_delsartePlus`,
  `delsartePlus_le_delsarteMinus`, `cliqueNumH_le_delsartePlus`), LP duality via Farkas' lemma
  (`delsartePlus_mul_delsarteMinus_eq`), divisor-class equality criteria
  (`delsarte_eq_of_isTiling_divSetStar_subset`, `delsarteDeltaPlus_eq_of_isTiling_divSetStar_eq`),
  and Fourier-support extremality (`delsarte_eq_of_isTiling_dft_support`).
- **Section 3 (`AveragedCuboids.lean`)**:
  Classic $M$-cuboids (`ZMod.ClassicCuboid`, `cuboidVertexVec`, `ZMod.realCuboidEval`), the
  real cuboid test (`cyclotomic_real_dvd_realMaskPoly_iff_forall_cuboid`), modular pushforward
  weights $f_N$ (`inducedRealWeight_eq_sum_dvd`, `isStepFun_inducedRealWeight`),
  adjacent-vertex valuation lemmas (`isStepFun_cuboid_adjacent_eq`,
  `cuboid_gcd_pow_const_of_le_sub_two`, `realCuboidEval_eq_zero_of_forall_gcd_pow_eq`), the
  zero-vertex cuboid equivalence for step functions (`cyclotomic_real_dvd_tfae_of_isStepFun`), and
  the two-prime and prime-power practical criteria (`cyclotomic_real_dvd_iff_two_prime_eval`,
  `cyclotomic_real_dvd_iff_prime_pow_eval`).
- **Section 4 (`PrimePowerPdTiling.lean`, `Counterexample.lean`)**:
  Positive solution for prime-power moduli $M = p^\alpha$: every pd-tile $A \subseteq
  \mathbb{Z}/p^\alpha\mathbb{Z}$ satisfies `(T1)` and `(T2)` and properly tiles
  $\mathbb{Z}/p^\alpha\mathbb{Z}$ (`isTiling_of_pdTiles_primePow`). Explicit family of
  step-function eigenfunctions `(counterF p q, counterG p q)` on $\mathbb{Z}/(p^4 q^2)\mathbb{Z}$
  for primes $p < q < p^2$, proving Theorem `\label{main}` (`main_theorem`), negatively settling
  Problem `\label{prob3}` (`not_functionalPdTilingT2Problem`), proving non-origination from proper
  tilings (`not_exists_isTiling_setAutoCorrAvg_counterF_counterG`), and verifying the explicit
  cuboid equations (`counterG_cuboid_eq_M`, `counterF_cuboid_eq_M_div_p`).

Note on non-theorem remarks and empirical data: the brief remarks citing external literature for
spectral sets (`Section 1.2`, citing Kiss–Matolcsi–Matolcsi–Somlai 2024) and experimental
observations (`Section 1.3` for $M = p^\alpha q^\beta$ with $\beta = 1, \alpha \le 6$ or
$\beta = 2, \alpha \le 3$, and the `Appendix` table of LP solver counts for $M = 3^2 5^2 7^2$)
are computational/literature remarks without stated theorems or proofs in the paper and are not
formalized as theorems.

## Module Map

- `Papers/arxiv_2411_03854.lean` — root import entry point re-exporting all modules below.
- `Papers/arxiv_2411_03854/Defs.lean` — Section 1.1–1.3 core definitions, equivalences, and
  problems.
- `Papers/arxiv_2411_03854/AutoCorrAveraging.lean` — Section 1.2–1.3 autocorrelation averaging,
  Ramanujan–Möbius DFT, and $\delta_M$ bounds.
- `Papers/arxiv_2411_03854/DelsarteLP.lean` — Section 2 Sands's theorem, Cayley graphs, Delsarte
  LP parameters, duality, and tiling equality criteria.
- `Papers/arxiv_2411_03854/AveragedCuboids.lean` — Section 3 classic cuboids, modular pushforward,
  and step-function cyclotomic divisibility criteria.
- `Papers/arxiv_2411_03854/PrimePowerPdTiling.lean` — Section 4.1 proof that pd-tilings of
  $\mathbb{Z}/p^\alpha\mathbb{Z}$ tile properly.
- `Papers/arxiv_2411_03854/Counterexample.lean` — Section 4.2 counterexamples on
  $\mathbb{Z}/(p^4 q^2)\mathbb{Z}$, disproof of Problem `\label{prob3}`, and non-origination.
- `Papers/arxiv_2411_03854/PeriodicExtension.lean` — Section 1.3 periodic extensions to multiples
  of $p^4 q^2$ and semiprime $M = p q$ non-existence.

## Formalization Notes

Source: Gergely Kiss, Itay Londner, Máté Matolcsi, and Gábor Somlai,
*Functional Tilings and the Coven-Meyerowitz Tiling Conditions*,
`arXiv:2411.03854` (*Discrete Analysis* 2025:18, DOI: `10.19086/da.144131`,
`Final_version.tex`).
