# On a $d$-Degree Erdős–Ko–Rado Theorem (`arxiv-2407.14091`)

Lean 4 formalization (under standard Lean axioms) of:

> Hao Huang and Yi Zhang, *On a $d$-degree Erdős–Ko–Rado Theorem*, [arXiv:2407.14091v1](https://arxiv.org/abs/2407.14091v1) (`arXiv:2407.14091v1`).

All declarations are proved without `sorry` and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On a $d$-degree Erdős–Ko–Rado Theorem*
- **Author(s)**: Hao Huang, Yi Zhang
- **Source**: [https://arxiv.org/abs/2407.14091v1](https://arxiv.org/abs/2407.14091v1) (arXiv record: [`arXiv:2407.14091v1`](https://arxiv.org/abs/2407.14091v1), 2024-07-19)
- **Copyright**: Copyright © 2024 Hao Huang, Yi Zhang (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2407_14091.lean` and `Papers/arxiv_2407_14091/**/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (with formalization notes recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Module Structure

- **Combinatorial foundations (`Mathlib`)**: `Finset`, `Finset.powersetCard`, `Set.Sized`,
  `Set.Intersecting`, `Nat.choose`, `Nat.descFactorial`, `RealInnerProductSpace`.
- **Johnson scheme prerequisites (`PaperLib.Combinatorics.SetFamily.JohnsonIncidence`)**:
  - `Finset.minDegreeAt` with threshold, attainment, zero-degree, out-of-range convention
    (`Fintype.card α < d`), and double-counting bounds (`Finset.sum_card_starAt_powersetCard`,
    `Finset.minDegreeAt_mul_choose_le_card_mul_choose`,
    `Finset.lt_card_mul_choose_of_lt_minDegreeAt`).
  - `Johnson.harmonicProj`, Parseval identity `Johnson.norm_sq_eq_sum_harmonicProj`, degree-0
    formula `Johnson.norm_sq_harmonicProj_zero`, Kneser adjacency operator `Johnson.kneserOp`,
    eigenvalues, and vanishing on intersecting families (`Johnson.inner_sliceIndicator_kneserOp_eq_zero`).
  - Disjointness-inclusion decomposition `Johnson.disjOp_self_eq_sum_inclOpAdj_comp_inclOp`,
    Gram inclusion eigenvalues `Johnson.inclOpAdj_comp_inclOp_apply_of_mem_harmonicSubspace`
    (Lemma A.1), and `Johnson.norm_sq_inclOp_eq_sum_harmonicProj`.
- **Paper modules (`Papers/arxiv_2407_14091/`)**:
  - `TechnicalInequality.lean` — `techS`, `techT`, `techT_lt_techS_of_two_le`,
    `technical_falling_factorial_ineq` (Lemma A.3), and boundary witness at
    `(4, 3, 3, 11)`.
  - `SpectralInequalities.lean` — `choose_ratio_ge_choose` / `choose_ratio_eq_choose_iff`
    (Lemma 3.1), `spectral_intersecting_ineq` (Lemma 3.2),
    `alt_binomial_identity` (Lemma A.2), `disjOp_inclOp_sliceIndicator_eq`,
    `spectral_minDegree_ineq`, `spectral_minDegree_ineq_strict` (Lemma 3.3), and `Fin 5`
    example.
  - `MainTheorem.lean` — Claims 1–3, quadratic inequality
    `quadratic_intersecting_lt_minDegree` (Eq. (1) in the proof of Theorem 1.1), main theorem
    `minDegreeAt_le_choose_of_sized_intersecting` (Theorem 1.1), existential and `Fin n`
    corollaries, `1`-star tightness (`starFamily_minDegreeAt_eq`,
    `exists_tight_dDegree_ekr_family`), and the open conjecture `MinDegreeEkrConjecture`
    (Conjecture 4.1) with verified $d \in \{0, 1, 2\}$ cases.
  - `Witnesses.lean` — `(6, 3, 2)` design threshold counterexample, `(7, 3, 2)` Fano-plane tight
    non-star family, and Chvátal $d \ge 1$ counterexample on `Fin (2 * m + 1)`.
  - `Papers/arxiv_2407_14091.lean` — umbrella module re-exporting all paper modules.

## Paper-to-Lean Correspondence

| Paper reference (`arXiv:2407.14091v1`) | Lean declaration | Module |
| --- | --- | --- |
| Section 1 ($S$-degree, $\delta_d$) | `Finset.starAt`, `Finset.minDegreeAt` | `PaperLib.Combinatorics.SetFamily.JohnsonIncidence` |
| Section 2 (Kneser $KG(n, k)$ & $E_i$) | `Johnson.kneserOp`, `Johnson.harmonicProj` | `PaperLib.Combinatorics.SetFamily.JohnsonIncidence` |
| Lemma A.1 | `Johnson.inclOpAdj_comp_inclOp_eq_zero_of_lt`, `Johnson.inclOpAdj_comp_inclOp_apply_of_mem_harmonicSubspace` | `PaperLib.Combinatorics.SetFamily.JohnsonIncidence` |
| Lemma 3.1 | `Papers.arxiv_2407_14091.choose_ratio_ge_choose`, `Papers.arxiv_2407_14091.choose_ratio_eq_choose_iff` | `Papers.arxiv_2407_14091.SpectralInequalities` |
| Lemma 3.2 | `Papers.arxiv_2407_14091.spectral_intersecting_ineq` | `Papers.arxiv_2407_14091.SpectralInequalities` |
| Lemma A.2 | `Papers.arxiv_2407_14091.alt_binomial_identity` | `Papers.arxiv_2407_14091.SpectralInequalities` |
| Lemma 3.3 | `Papers.arxiv_2407_14091.spectral_minDegree_ineq`, `Papers.arxiv_2407_14091.spectral_minDegree_ineq_strict` | `Papers.arxiv_2407_14091.SpectralInequalities` |
| Lemma A.3 | `Papers.arxiv_2407_14091.technical_falling_factorial_ineq` | `Papers.arxiv_2407_14091.TechnicalInequality` |
| Proof of Theorem 1.1, Eq. (1) | `Papers.arxiv_2407_14091.quadratic_intersecting_lt_minDegree` | `Papers.arxiv_2407_14091.MainTheorem` |
| Theorem 1.1 | `Papers.arxiv_2407_14091.minDegreeAt_le_choose_of_sized_intersecting`, `Papers.arxiv_2407_14091.exists_starAt_card_le_choose_of_sized_intersecting`, `Papers.arxiv_2407_14091.minDegreeAt_le_choose_of_sized_intersecting_fin` | `Papers.arxiv_2407_14091.MainTheorem` |
| $1$-star tightness (Sections 1, 4) | `Papers.arxiv_2407_14091.starFamily_minDegreeAt_eq`, `Papers.arxiv_2407_14091.exists_tight_dDegree_ekr_family` | `Papers.arxiv_2407_14091.MainTheorem` |
| Conjecture 4.1 | `Papers.arxiv_2407_14091.MinDegreeEkrConjectureFor`, `Papers.arxiv_2407_14091.MinDegreeEkrConjecture`, `Papers.arxiv_2407_14091.minDegreeEkrConjectureFor_zero`, `Papers.arxiv_2407_14091.minDegreeEkrConjectureFor_one`, `Papers.arxiv_2407_14091.minDegreeEkrConjectureFor_two` | `Papers.arxiv_2407_14091.MainTheorem` |
| Section 1 $(6, 3, 2)$ counterexample | `Papers.arxiv_2407_14091.designSixThreeTwo`, `Papers.arxiv_2407_14091.designSixThreeTwo_counterexample` | `Papers.arxiv_2407_14091.Witnesses` |
| Section 4 $(7, 3, 2)$ Fano family | `Papers.arxiv_2407_14091.fanoSevenThreeTwo`, `Papers.arxiv_2407_14091.fanoSevenThreeTwo_tight_non_star` | `Papers.arxiv_2407_14091.Witnesses` |
| Section 4 Chvátal $d \ge 1$ construction | `Papers.arxiv_2407_14091.chvatal_dDegree_counterexample` | `Papers.arxiv_2407_14091.Witnesses` |

## Formalization Notes

All substantive results of `arXiv:2407.14091v1` (Theorem 1.1, Lemmas 3.1–3.3, Conjecture 4.1, and Appendix Lemmas A.1–A.3, together with the Section 1 and Section 4 witnesses) are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry` or custom axioms:

- Theorem 1.1 and Lemmas 3.2–3.3 are stated over an arbitrary finite ground type `[Fintype α] [DecidableEq α]`, with an explicit `Fin n` specialization `minDegreeAt_le_choose_of_sized_intersecting_fin` for Theorem 1.1.
- In Lemma 3.3 (`spectral_minDegree_ineq` and `spectral_minDegree_ineq_strict`), the paper's standing range assumptions $d < k$ and $2k \le n$ are stated explicitly as hypotheses.
- Conjecture 4.1 is stated as `Prop` predicates (`MinDegreeEkrConjectureFor` and `MinDegreeEkrConjecture`) without assuming any axiom, together with verified proofs for $d = 0, 1, 2$. The $d = 1$ proof recovers the inequality from [Huang and Zhao, Theorem 1.1](https://arxiv.org/abs/1605.07535) by reusing the spectral argument; the equality classification is not formalized here.

## Building

```bash
lake build
```
