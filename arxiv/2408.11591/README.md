# Exponential Bounds for Monochromatic Sums Equal to Products (`arXiv:2408.11591v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matt Bowen's paper *Exponential bounds for monochromatic sums equal to
products* (`arXiv:2408.11591v1`, dated `2024-08-21`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Exponential bounds for monochromatic sums equal to products*
- **Author(s)**: Matt Bowen
- **Copyright**: Copyright © 2024 Matt Bowen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.11591 (`arXiv:2408.11591`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit open-question binder (not a kernel axiom):** `Combinatorics.SumSetProdTowerConjecture` (`Papers.arxiv_2408_11591.Prerequisites.Combinatorics.Ramsey.SumSetProduct`) — used solely as an explicit hypothesis in `Papers.arxiv_2408_11591.sumSetProdRamsey_iterExpTwo_bound_of_conjecture` and characterized in `sumSetProdTowerConjecture_iff_iterExpTwo` and `sumSetProdTowerConjecture_iff_iterPow_ge_two`. All main theorems are unconditional.

## Scope

Every compiled definition, lemma, theorem, and proof in `main.tex` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with four minor statement discrepancies documented and resolved (via explicit counterexamples and repaired theorems) under `## Formalization Notes` below:

- **Main exponential bounds (Theorem 1.2, `main.tex:108–115`)**: Proved unconditionally for
  all $r \ge 2$ (`Papers.arxiv_2408_11591.sumEqProdRamsey_bounds`, with non-unit factors
  $x, y \ge 2$ matching $S_\times(r)$), and also for all $r \ge 5$ without the $x, y \ge 2$
  restriction (`Papers.arxiv_2408_11591.sumEqProdUnrestrictedRamsey_bounds`, while showing
  `sumEqProdUnrestrictedRamsey 2 = 10`). The general $(m, n)$ Ramsey bound is proved for all
  $m, n \ge 1$ in `Papers.arxiv_2408_11591.general_sum_eq_prod_ramsey` (and with entries
  $\ge 2$ in `Papers.arxiv_2408_11591.general_sum_eq_prod_ramsey_ge_two`).
- **Infinitary Bergelson–Hindman theorem (Theorem 1.1, `main.tex:96–98`)**: Derived directly from
  the finitary bound on $\mathbb{N}^+$ and $\mathbb{N}$
  (`Papers.arxiv_2408_11591.exists_mono_sumEqProd_pnat`,
  `Papers.arxiv_2408_11591.exists_mono_sumEqProd_nat`), and strengthened to four pairwise distinct
  positive integers (`card = 4`) on `ℕ+` in
  `Papers.arxiv_2408_11591.exists_mono_sum_eq_prod_pnat` via
  `Combinatorics.exists_mono_sumSetProd_pnat_gt`.
- **Dilation-invariant reduction (Lemma 2.1, `main.tex:136–138`) & multiplicative Schur
  lower bound (`main.tex:156–166`)**: Proved in full using $n$-tuples `Fin n → ℕ`
  (`exists_monochromatic_scaled_tuples`, `exists_dilation_invariant_tuples`) and prime-factor
  multiplicity $\Omega(n)$ (`two_pow_schurNumber_sub_one_lt_mulSchurNumber`,
  `two_pow_two_pow_lt_mulSchurNumber`, `mulSchurNumber_le_of_isSumEqProdRamsey`,
  `mulSchurNumber_sub_one_le_of_isSumEqProdUnrestrictedRamsey`).
- **Sumset-product finiteness & open tower problem (`main.tex:121–125`)**: The finiteness of
  $B(r)$ (Beiglböck–Bergelson–Hindman–Strauss Theorem 3.7) is proved unconditionally under standard
  Lean axioms in `Papers.arxiv_2408_11591.Prerequisites.Combinatorics.Ramsey.SumSetProduct`
  (`Combinatorics.exists_mono_sumSetProd_pnat`, `Combinatorics.exists_isSumSetProdRamsey`),
  establishing $H(r) \le B(r)$ (`sumEqProdRamsey_le_sumSetProdRamsey`) and $2^{2^r} < B(r)$ for
  $r \ge 2$ (`two_pow_two_pow_lt_sumSetProdRamsey`). The open question asking whether $B(r)$ admits
  a fixed-height exponential tower bound is represented as the explicit `Prop` predicate
  `Combinatorics.SumSetProdTowerConjecture` and connected to base-$r$ towers in
  `sumSetProdTowerConjecture_iff_iterPow_ge_two`.

## Formalization Notes

Four minor statement discrepancies in `main.tex` (`arXiv:2408.11591v1`) are resolved with explicit counterexamples and repaired theorems under standard Lean axioms:

1. **Non-unit factor condition ($x, y \ge 2$) and $r \ge 2$ in Theorem 1.2 (`main.tex:84–86`, `108–111`, `156`)**:
   - *Discrepancy*: `main.tex:109` defines $H(r)$ without explicitly stating $x, y \ge 2$, whereas `main.tex:156` defines $S_\times(r)$ on $\{2, \dots, S_\times(r)\}$ and claims any lower bound for $S_\times(r)$ gives a lower bound for Theorem 1.2. Allowing $x = 1$ or $y = 1$ (via $1 + b = 1 \cdot (b + 1)$) forces $H_{\mathrm{unr}}(2) = 10 < 16 = 2^{2^2} < S_\times(2)$. Moreover, for $r = 1$, $2^{2^r} < H(r) < r^{r^{r^{3r}}}$ fails under both definitions ($H(1) = 4$ and $H_{\mathrm{unr}}(1) = 2$, while $2^{2^1} = 4$ and $1^{1^{1^3}} = 1$).
   - *Counterexamples*: `Papers.arxiv_2408_11591.sumEqProdUnrestrictedRamsey_two` ($H_{\mathrm{unr}}(2) = 10$, avoiding $\{1,\dots,9\}$ via $\{1,4,6,9\} \sqcup \{2,3,5,7,8\}$), `Papers.arxiv_2408_11591.not_two_pow_two_pow_lt_sumEqProdUnrestrictedRamsey_two`, `Papers.arxiv_2408_11591.not_mulSchurNumber_two_le_sumEqProdUnrestrictedRamsey_two`, `Papers.arxiv_2408_11591.not_sumEqProdRamsey_bounds_one`, and `Papers.arxiv_2408_11591.not_sumEqProdUnrestrictedRamsey_bounds_one`.
   - *Repairs*: Requiring non-unit factors $x, y \ge 2$ (`Papers.arxiv_2408_11591.sumEqProdRamsey`) yields $S_\times(r) \le H(r)$ for all $r \ge 1$ (`Papers.arxiv_2408_11591.mulSchurNumber_le_of_isSumEqProdRamsey`) and $2^{2^r} < H(r) < r^{r^{r^{3r}}}$ for all $r \ge 2$ (`Papers.arxiv_2408_11591.sumEqProdRamsey_bounds`). Under unrestricted factors $x, y \ge 1$, isolating $1$ in its own color gives $S_\times(r - 1) \le H_{\mathrm{unr}}(r)$ for $r \ge 2$ (`Papers.arxiv_2408_11591.mulSchurNumber_sub_one_le_of_isSumEqProdUnrestrictedRamsey`) and $2^{2^r} < H_{\mathrm{unr}}(r) < r^{r^{r^{3r}}}$ for all $r \ge 5$ (`Papers.arxiv_2408_11591.sumEqProdUnrestrictedRamsey_bounds`).
2. **Index bounds in the general `(m, n)` statement (Theorem 1.2, `main.tex:113`)**:
   - *Discrepancy*: The set display $\{a_i, \sum_{i=1}^n a_i, x_j, \prod_{j=1}^m x_j : i \le m, j \le n\}$ swaps the index bounds of $i$ and $j$ and leaves $m, n \ge 1$ implicit ($n = 0$ gives empty sum $0 \notin \{1,\dots,N\}$; $m = 0, n \ge 2$ forces $\sum_i a_i \ge n > 1$).
   - *Counterexamples*: `Papers.arxiv_2408_11591.not_hasMonoGeneralSumEqProd_zero_right` ($n = 0$) and `Papers.arxiv_2408_11591.not_hasMonoGeneralSumEqProd_zero_left` ($m = 0, n \ge 2$).
   - *Repair*: Index `a : Fin n → ℕ` and `x : Fin m → ℕ` under `1 ≤ m` and `1 ≤ n` (`Papers.arxiv_2408_11591.general_sum_eq_prod_ramsey`, `Papers.arxiv_2408_11591.general_sum_eq_prod_ramsey_ge_two`).
3. **Tuples vs. finite sets of size `n` in Lemma 2.1 (`main.tex:136–138`, `150–152`)**:
   - *Discrepancy*: Lemma 2.1 asks for finite sets $S_1, \dots, S_M$ of cardinality $n$, whereas its proof constructs consecutive differences $i_{t+1} - i_t$ of a monochromatic $(n+1)$-clique, which can repeat. For $(r, n, M) = (2, 2, 1)$, $R(3; 2^1)^1 = 6$, and coloring $\{1, 2, 4\}$ with `0` and $\{3, 5, 6\}$ with `1` admits no 2-element subset $S_1 \subseteq \{1,\dots,6\}$ with $S_1 \cup \{\sum_{s \in S_1} s\}$ monochromatic.
   - *Counterexample*: `Papers.arxiv_2408_11591.not_exists_monochromatic_finset_card_two_six`.
   - *Repair*: Formalize each $S_j$ as an $n$-tuple `Fin n → ℕ` (`Papers.arxiv_2408_11591.exists_monochromatic_scaled_tuples`, `Papers.arxiv_2408_11591.exists_dilation_invariant_tuples`), which suffices for all downstream upper bounds.
4. **Chung–Grinstead bound $R(3; r) \le r^r$ at $r = 2$ (`main.tex:145`)**:
   - *Discrepancy*: The $m = n = 2$ tower specialization cites $R(3; r) \le r^r$, which fails at $r = 2$ since $R(3; 2) = 6 > 4 = 2^2$, while holding for all $r \ge 3$.
   - *Counterexample*: `Papers.arxiv_2408_11591.not_cliqueRamseySymm_three_two_le_two_pow_two`.
   - *Repair*: Prove $R(3; r) \le r^r$ for $r \ge 3$ (`Papers.arxiv_2408_11591.cliqueRamseySymm_three_le_self_pow`) and use the multinomial bound $R(3; r) \le r^{2r}$ for all $r \ge 2$ (`Papers.arxiv_2408_11591.cliqueRamseySymm_three_le_pow_two_mul`) together with `Papers.arxiv_2408_11591.two_mul_ramsey_pow_lt_tower` to obtain $(2 R(3; r^{R(3; r)}))^{R(3; r)} < r^{r^{r^{3r}}}$ for every $r \ge 2$.

## Module Map

- [Papers/arxiv_2408_11591.lean](Papers/arxiv_2408_11591/) — root export module importing all paper
  components.
- [Defs.lean](Papers/arxiv_2408_11591/Defs.lean) — symmetric multicolor clique Ramsey numbers `cliqueRamseySymm`,
  ordered-pair extraction `exists_monochromatic_strictMono_of_cliqueRamseySymm_le`, Chung–Grinstead
  upper bound ($r \ge 3$), $r = 2$ counterexample, uniform multinomial bound $R(3; r) \le r^{2r}$
  ($r \ge 2$), interval subproducts `subprod`, monochromatic configuration predicates, and Ramsey
  numbers `sumEqProdRamsey`, `sumEqProdUnrestrictedRamsey`, and `mulSchurNumber`.
- [UpperBounds.lean](Papers/arxiv_2408_11591/UpperBounds.lean) — dilation-invariant tuple lemma, $(r, n, M) = (2, 2, 1)$
  finite-set counterexample, general $(m, n)$ Ramsey upper bound, threshold characterizations, and
  the tower upper bound $< r^{r^{r^{3r}}}$ for $r \ge 2$.
- [LowerBounds.lean](Papers/arxiv_2408_11591/LowerBounds.lean) — finiteness and small values of `mulSchurNumber`,
  prime-factor multiplicity lower bounds $S_\times(r) \ge 2^{S_+(r) - 1} \ge 2^{2^r}$,
  reduction from `IsSumEqProdRamsey` ($S_\times(r) \le H(r)$), unrestricted $r = 2$ counterexample
  (`sumEqProdUnrestrictedRamsey 2 = 10`), and color-isolation lower bound for $r \ge 5$.
- [Main.lean](Papers/arxiv_2408_11591/Main.lean) — main two-sided bounds, infinitary Bergelson–Hindman theorems on `ℕ+`
  and `ℕ` (including pairwise-distinct 4-element witnesses on `ℕ+`), comparison with $B(r)$ and
  fixed-height tower question equivalence, boundary edge cases, and non-vacuity checks.
- [Papers/arxiv_2408_11591/Prerequisites/Combinatorics/Ramsey/SumSetProduct.lean](Papers/arxiv_2408_11591/Prerequisites/Combinatorics/Ramsey/SumSetProduct.lean)
  — reusable sumset-product Ramsey library module: configurations, ultrafilter/compactness proof
  of the Beiglböck–Bergelson–Hindman–Strauss finiteness theorem, small-color bounds, and
  `Combinatorics.SumSetProdTowerConjecture` with Kalmár elementary equivalence.
