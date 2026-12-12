# Formalization of `arxiv:2404.16016`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A question of Erdős and Graham on Egyptian fractions*
- **Author(s)**: David Conlon, Jacob Fox, Xiaoyu He, Dhruv Mubayi, Huy Tuan Pham, Andrew Suk, Jacques Verstraëte
- **Copyright**: Copyright © 2024 David Conlon, Jacob Fox, Xiaoyu He, Dhruv Mubayi, Huy Tuan Pham, Andrew Suk, Jacques Verstraëte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.16016 (`arXiv:2404.16016v2`); Discrete Analysis 2025:28, 13 pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This is a **complete** formalization of `conlon_2025.tex` (`arXiv:2404.16016v2`), covering all main results and supporting lemmas across Sections 1–4:

- **Section 1 & 2 (`Entropy.lean`, `EntropyLower.lean`)**: Lemma 3 (`lem_B_E`), Lemma 2 uniqueness & optimality (`lem_opt_dis_unique`, `lem_opt_dis_max`, `lem_opt_dis_c_le_inv`), Lemma 1's upper bound (`lem_main_ent_upper`) and Berry–Esseen lower bound (`lem_main_ent_lower`, `lem_main_ent_lower_range`), existence & uniqueness of the limiting parameter `λ(x)` (`exists_unique_limitParam`), limiting rate properties (`limitConst_pos`, `limitConst_lt_one`, `limitConst_limitParam_strictMonoOn`, `limitConst_limitParam_tendsto_zero`, `limitConst_limitParam_tendsto_one`), Riemann-sum convergence (`limitConst_riemannSum_tendsto`, `limitMean_riemannSum_tendsto`), and the asymptotic upper bound (`egyptianCountLe_upper_asymptotic`).
- **Section 3 (`ModularInverses.lean`, `ModularInversesThm.lean`)**: Lemma 4 (`lem_nbh`, with sharp repair + `lem_nbh_counterexample`), Theorem 3.2 statement (`HomogeneousAPBuildHyp`), the Wigert divisor bound on `1 ≤ m ≤ q^2` (`card_divisors_le_of_le_sq`), Claim 1 (`claim_sol_count`, `eq:sol-count`), and the full GAP-projection proof of Theorem 3.1 for prime moduli (`thm_main_prime`).
- **Section 4 (`Absorption.lean`, `AbsorptionMain.lean`, `AbsorptionLoop.lean`, `MainCount.lean`)**: Lemma 5 (`lem_powersmooth`), Croot's short-interval hypothesis (`CrootShortIntervalHyp`), Claim 2 (`claim_absorption_step`, `eq:xfx0`), `egyptianCountEq_zero` (`c_0 = 0`), the upper asymptotic (`thm_main_count_upper`), the inductive prime-power absorption loop (`absorb_primePowers`) and bad-set `o(n)`/`o(log n)` estimates (`badSet_card_o_n`, `badSet_harmonic_o_log_n`), Theorem 4.1 (`thm_main_count_explicit`), and Theorem 1.1 (`thm_main_count`, matching upper & lower asymptotics).
- **Non-vacuity (`NonVacuity.lean`)**: Concrete witnesses (`egyptian_1_witness`, `powersmooth_witness`, `lem_opt_dis_hyps`, `lem_nbh_hyps`, `claim_sol_count_hyps`, `claim_absorption_step_hyps`, `thm_main_count_explicit_den_witness`, `main_theorems_witness`).

## Main Results

| Source Result (`conlon_2025.tex`) | Lean Declaration |
| :--- | :--- |
| Theorem 1.1 (`thm:main-count`), full asymptotic & rate properties | `Papers.arxiv_2404_16016.thm_main_count`, `thm_main_count_upper` |
| Theorem 4.1 (`thm:main-count-explicit`) | `Papers.arxiv_2404_16016.thm_main_count_explicit` |
| Lemma 1 (`lem:main-ent`), upper & lower bounds | `Papers.arxiv_2404_16016.lem_main_ent_upper`, `lem_main_ent_lower` |
| Theorem 3.1 (`thm:main`), prime moduli | `Papers.arxiv_2404_16016.thm_main_prime` |
| Lemma 2 (`lem:opt-dis`), uniqueness & optimality | `Papers.arxiv_2404_16016.lem_opt_dis_unique`, `lem_opt_dis_max` |
| Lemma 3 (`lem:B-E`) | `Papers.arxiv_2404_16016.lem_B_E` |
| Theorem 3.2 (`thm:hom-AP-build`, `[CFP]`) | `Papers.arxiv_2404_16016.HomogeneousAPBuildHyp` |
| Lemma 4 (`lem:nbh`, repaired) & counterexample | `Papers.arxiv_2404_16016.lem_nbh`, `lem_nbh_counterexample` |
| Divisor bound `τ(m) ≤ exp(C log q / log log q)` | `Papers.arxiv_2404_16016.card_divisors_le_of_le_sq` |
| Claim 1 (`eq:sol-count`) | `Papers.arxiv_2404_16016.claim_sol_count` |
| Lemma 5 (`lem:powersmooth`) | `Papers.arxiv_2404_16016.lem_powersmooth` |
| Claim 2 (`eq:xfx0`) | `Papers.arxiv_2404_16016.claim_absorption_step` |
| Croot's theorem (`[C01]`) | `Papers.arxiv_2404_16016.CrootShortIntervalHyp` |

## Formalization Notes

1. **Minor repair in Lemma 4 (`lem:nbh`, `conlon_2025.tex:333-335`)**: As stated in the manuscript, Lemma 4 omits the threshold condition `b_i ≤ q` (equivalently `2 (A / q)^{1/k} ≤ a_i`). Without this condition, `⌊\overline{s d_i} / b_i⌋` can take `2` values even when `b_i > q`, while `q / b_i < 1`, invalidating the pigeonhole product bound `∏ (q / b_i) < q`. In `lem_nbh_counterexample`, we exhibit `q = 5`, `k = 2`, `d = ![1, 1]`, `a = ![25, 1]`, where every `0 < T < 5` fails `|d'_1| ≤ 2 / √5 < 1`. Adding `∀ i, 2 * (A / q)^{1/k} ≤ a_i` repairs `lem_nbh` cleanly.
2. **Upstream `PaperLib` reuse**: `lem_B_E` specializes `ProbabilityTheory.sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_div`; `card_divisors_le_of_le_sq` specializes `PaperLib.Nat.card_divisors_le_exp_global`; `lem_powersmooth` combines `Nat.tendsto_card_filter_smoothNumbers_div_atTop` and `abs_dickmanRho_sub_le` with `PaperLib.NumberTheory.PrimeCounting.ChebyshevMertens.primeCounting_twoSidedBounds`.
3. **Explicit external/modular hypotheses**: `thm_main_prime` takes `[CFP]` (`HomogeneousAPBuildHyp`); `thm_main_count_explicit` and `thm_main_count` take `PrimePowerModInvHyp` (extending Theorem 3.1 from prime moduli `q` to prime-power moduli `p^k` with an `Icc` elements-coprime-to-`q` filter); and `thm_main_count_explicit` explicitly assumes `IsPowersmooth ((n : ℝ) ^ (3 / 4 : ℝ)) x.den` (which `thm_main_count` discharges for any fixed `x : ℚ` as `n → ∞`).
