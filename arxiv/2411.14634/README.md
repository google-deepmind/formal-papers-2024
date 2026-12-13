# Formalization of *Combining the theorems of Turán and de Bruijn-Erdős* (`arXiv:2411.14634`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No mathematical discrepancies or statement discrepancies were found in the compiled source (`scover.tex`, `arXiv:2411.14634`).

1. **Explicit small-$n$ thresholds in tightness constructions**:
   - In the $s = 2$ base case (`twoCover_card_ge`, `scover.tex:82, 162`), the hypothesis `3 ≤ n` excludes the degenerate case $n = 2$, where $(n - 1)/(s - 1) = 1$ allows no line of size $2$ to cover the single $2$-subset of $X$.
   - In the recursive tightness construction $\mathcal{L}_n(s)$ when $(s - 1) \mid (n - 1)$ (`main_theorem_tight_of_dvd` / `exists_tight_sCover_of_dvd`, `scover.tex:136, 661–666`), the formalization states the explicit threshold `2 * s - 1 ≤ n` so that the base block size $t = (n - 1)/(s - 1) \ge 2$ yields a non-degenerate near-pencil at $s = 2$.
   - In the planar realization of the grid-plus-apex construction (`corollary_planar_lines` / `planar_lines_tight_of_dvd`, `scover.tex:141–145`), the formalization states `s * (s - 1) + 1 ≤ n` so that $t = (n - 1)/(s - 1) \ge s$, ensuring that the $t$ concurrent lines through the origin (each containing $s$ points) satisfy the maximum line-size bound $s \le t$.
2. **Prime gap bound for asymptotic tightness**:
   - In `exists_asymptotic_tight_sCover` (`scover.tex:668–681`), the formalization uses the classical Prime Number Theorem in place of the Baker–Harman–Pintz interval $[x, x + x^{0.525}]$: for each fixed $\eta > 0$, `eventually_exists_prime_Ioc_mul` (`PNTShortInterval.lean`) gives a prime in $(x, x(1 + \eta)]$ for all sufficiently large $x$, derived from `PaperLib`'s proven `Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log` under standard Lean axioms. Only this eventual form is needed for the asymptotic statement, and it yields the same asymptotic upper bound $(1 + \varepsilon) n / (s - 1)$.

## Source & Attribution

- **Title**: *Combining the theorems of Turán and de Bruijn-Erdős*
- **Author(s)**: Sayok Chakravarty, Dhruv Mubayi
- **Copyright**: Copyright © 2024 Sayok Chakravarty, Dhruv Mubayi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.14634 (`arXiv:2411.14634v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, claims, theorems, and corollaries of Sayok Chakravarty and Dhruv Mubayi, *Combining the theorems of Turán and de Bruijn–Erdős* (`arXiv:2411.14634v1`, compiled source `scover.tex`). The inductive lower bounds (`main_theorem_lower_bound`), exact tightness (`main_theorem_tight_of_dvd`), asymptotic tightness (`main_theorem_asymptotic_tight`, via the classical Prime Number Theorem), strict strengthening (`main_theorem_strong`), and planar corollary (`corollary_planar_lines`) rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

An **$s$-cover** of a finite set $X$ (`IsSCover s X L`) is a linear family $\mathcal{L}$ of subsets (lines) of $X$ (meaning $|A \cap B| \le 1$ for distinct $A, B \in \mathcal{L}$) such that every $s$-subset $S \subseteq X$ contains at least two points belonging to a common line $A \in \mathcal{L}$.

- **Theorem 1 (`main_theorem_lower_bound`, `main_theorem_tight_of_dvd`, `main_theorem_asymptotic_tight`)**: For every fixed $s \ge 2$, there exists $n_0 \in \mathbb{N}$ such that every $s$-cover $\mathcal{L}$ on $n \ge n_0$ points with all lines of size at most $(n - 1)/(s - 1)$ satisfies
  $$|\mathcal{L}| \ge \frac{n - 1}{s - 1} + s - 1.$$
  When $(s - 1) \mid (n - 1)$ (and $n \ge 2s - 1$), equality is achieved by a recursive family built from near-pencils (`s = 2`) by adjoining disjoint blocks of size $t = (n - 1)/(s - 1)$. As $n \to \infty$ (including when $(s - 1) \nmid (n - 1)$), the bound is asymptotically tight via finite projective planes $\mathrm{PG}(2, q)$ and short prime gaps.
- **Corollary 1 (`corollary_planar_lines`)**: Specialization to finite point sets $\mathcal{P} \subset \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) and $1$-dimensional affine subspaces (`AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))`), including explicit planar realization of the grid-plus-apex construction when $(s - 1) \mid (n - 1)$ and $n \ge s(s - 1) + 1$.
- **Theorem 2 (`main_theorem_strong`)**: For every fixed $s \ge 3$ and $n$ sufficiently large, if every line in an $s$-cover $\mathcal{L}$ has size at most $(n - 1)/(s - 1) - 1$, then the strict inequality $|\mathcal{L}| > (n - 1)/(s - 1) + s - 1$ holds.

## Module Structure

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2411_14634.lean` | Top-level export module re-exporting all formalization components. |
| `Papers/arxiv_2411_14634/Defs.lean` | Definition of `IsSCover`, neighborhoods and vertex degrees, the uncovered-pair graph `uncoveredGraph` ($K_s$-free), Turán pair-counting bound (`sum_choose_two_ge`), and trace restriction `restrictCover`. |
| `Papers/arxiv_2411_14634/BaseCase.lean` | Base case $s = 2$ (de Bruijn–Erdős lower bound `twoCover_card_ge` and equality classification `twoCover_eq_nearPencil_or_projectivePlane` via `Configuration.HasLines` and `Configuration.ProjectivePlane`). |
| `Papers/arxiv_2411_14634/Bounds.lean` | Joint inductive hypothesis `IndHyp` and all five parts of Lemma 1 (`lemma_bounds_1` through `lemma_bounds_5`). |
| `Papers/arxiv_2411_14634/SmallMaxLineAux.lean` | Explicit rational parameter hierarchy ($\eta$, $\delta_4$, $\delta_3$, $\delta$, $\delta_1$, $\delta_2$, $\varepsilon$, `n₀Small`), Case 1 (`case1_lower_bound`), and Case 2.1 (`case2_1_lower_bound`). |
| `Papers/arxiv_2411_14634/SmallMaxLineCase2.lean` | Claim 2 (`claim_cover`) on line intersections with $P$ and Case 2.2 (`case2_2_contradiction`). |
| `Papers/arxiv_2411_14634/SmallMaxLine.lean` | Case 3 (`case3_lower_bound`) via second-moment degree averaging and unified bound `small_max_line_strict_lower_bound`. |
| `Papers/arxiv_2411_14634/LargeMaxLineAux.lean` | Degree-2 matching propagation (`covered_sdiff_of_deg_two_matching`), extremal $2$-cover contradiction (`false_of_twoCover_eq_external_deg_two`), and Case 5.2.2 iterative peeling (`case52_induction`). |
| `Papers/arxiv_2411_14634/LargeMaxLine.lean` | Case 4 / Claim 3 (`claim_strict_below_floor`) and Case 5 (`case5_lower_bound`), combined into `indStep_lower_bound`. |
| `Papers/arxiv_2411_14634/PNTShortInterval.lean` | Eventual primes in short multiplicative intervals $(x, x(1 + \eta)]$ (`eventually_exists_prime_Ioc_mul`) from the classical Prime Number Theorem. |
| `Papers/arxiv_2411_14634/TightnessAux.lean` | Near-pencil, recursive family $\mathcal{L}_n(s)$, $\mathrm{PG}(2, q)$ block embedding, prime-gap arithmetic (`exists_prime_quad_params`), and planar incidence helpers. |
| `Papers/arxiv_2411_14634/Tightness.lean` | Grid-plus-apex construction (`gridApexGround`, `gridApexLines`), exact tightness (`exists_tight_sCover_of_dvd`), asymptotic tightness (`exists_asymptotic_tight_sCover`), and planar lemmas. |
| `Papers/arxiv_2411_14634/MainResults.lean` | Strong induction on $s \ge 2$ (`main_theorem_indHyp`), Theorem 1 (`main_theorem_lower_bound`, `main_theorem_tight_of_dvd`, `main_theorem_asymptotic_tight`), Theorem 2 (`main_theorem_strong`), and Corollary 1 (`corollary_planar_lines`). |

## Source-to-Lean Correspondence

| Compiled TeX Item (`scover.tex`) | Lean Declaration(s) in `Papers.arxiv_2411_14634` |
|:--- |:--- |
| Definition 1 (`scover.tex:86–89`) | `IsSCover` |
| Grid-plus-apex construction (`scover.tex:97–130`, Fig. 1) | `gridApexGround`, `gridApexLines`, `gridApex_isSCover` |
| Theorem 1 (`scover.tex:135–137`) | `main_theorem_lower_bound`, `main_theorem_tight_of_dvd`, `main_theorem_asymptotic_tight` |
| Corollary 1 (`scover.tex:141–143`) | `corollary_planar_lines` |
| Theorem 2 (`scover.tex:151–153`) | `main_theorem_strong` |
| Lemma 1, parts 1–5 (`scover.tex:195–210`) | `lemma_bounds_1`, `lemma_bounds_2`, `lemma_bounds_3`, `lemma_bounds_4`, `lemma_bounds_5` |
| Claim 2 (`scover.tex:355–357`) | `claim_cover` |
| Claim 3 (`scover.tex:533–535`) | `claim_strict_below_floor` |
