# On Some Relationships Between the Centers and the Derived Ideal in Leibniz 3-Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source inspected: `main.tex` (*On some relationships between the centers and the derived ideal in Leibniz 3-algebras*, P. Ye. Minaiev and O. O. Pypka, `arXiv:2404.17740`).

None.

## Source & Attribution

- **Title**: *On some relationships between the centers and the derived ideal in Leibniz 3-algebras*
- **Author(s)**: P. Ye. Minaiev, O. O. Pypka
- **Copyright**: Copyright © 2024 P. Ye. Minaiev, O. O. Pypka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.17740 (`arXiv:2404.17740v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

This formalization covers all definitions, lemmas, theorems, and corollaries of `arXiv:2404.17740` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on the ternary left Leibniz $3$-ring and $3$-algebra theory in `Papers.arxiv_2404_17740.Prerequisites.Algebra.NonAssociative.Leibniz.Ternary` and the Filippov $3$-Lie algebra library in `PaperLib.Algebra.NambuPoisson.Lie3`:

- `Papers/arxiv_2404_17740.lean`: Root entry module re-exporting the formalization.
- `Papers/arxiv_2404_17740/CentersAndAnnihilators.lean`: Section 2 (*Preliminary results*) — bracket subspaces $[A, B, C]$, subalgebras and one-/three-sided ideals, left/middle/right/two-sided annihilators $\mathrm{Ann}_H^l(M)$, $\mathrm{Ann}_H^m(M)$, $\mathrm{Ann}_H^r(M)$, $\mathrm{Ann}_H(M)$, Lemma 2.1 (`lemma_2_1`), left/middle/right/$lm$-/two-sided centers $\zeta^l(L)$, $\zeta^m(L)$, $\zeta^r(L)$, $\zeta^{lm}(L)$, $\zeta(L)$, Lemma 2.2 (`lemma_2_2`), a $2$-dimensional counterexample showing $\zeta^r(L)$ is not in general an ideal (`rightCenter_not_ideal_counterexample`), and inner left multiplication derivations $l_{a,b}(x) = [a, b, x]$ (`innerLeftMul_isDerivation`).
- `Papers/arxiv_2404_17740/MainResult.lean`: Section 3 (*Main result*) — the derived ideal $[L, L, L]$, Theorem 3.1 (`theorem_3_1`: $\dim_F([L, L, L]) \le d^2(d + r)$ when $\mathrm{codim}_F(\zeta^{lm}(L)) = d$ and $\mathrm{codim}_F(\zeta^r(L)) = r$ are finite), Corollary 3.2 (`corollary_3_2`: $\dim_F([L, L, L]) \le d^3$ when $\mathrm{codim}_F(\zeta(L)) = d$ is finite), the characterization of Filippov $3$-Lie algebras over fields of characteristic $\ne 2$ (`isLie3Algebra_of_skew_char_ne_two`), Corollary 3.3 (`corollary_3_3`: $\dim_F([L, L, L]) \le \frac{d(d - 1)(d - 2)}{6}$ for Filippov $3$-Lie algebras), and non-vacuity witnesses (`theorem_3_1_nonvacuous`).
