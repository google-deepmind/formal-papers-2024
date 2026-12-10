# Marton's Conjecture in Abelian Groups with Bounded Torsion (`arXiv:2404.02244v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of W. T. Gowers, Ben Green, Freddie Manners, and Terence Tao,
*Marton's Conjecture in abelian groups with bounded torsion* (`arXiv:2404.02244v2`).

## Source & Attribution

- **Title**: *Marton's Conjecture in abelian groups with bounded torsion*
- **Author(s)**: W. T. Gowers, Ben Green, Freddie Manners, Terence Tao
- **Copyright**: Copyright © 2024 W. T. Gowers, Ben Green, Freddie Manners, Terence Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02244 (`arXiv:2404.02244v2`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2404.02244v2` on canonical `Mathlib` and `PaperLib` carriers (`AddCommGroup`, `AddSubgroup`, `PMF`, `InformationTheory.pmfShannonEntropyReal`, `Finset.ruzsa_covering_add`, `Finset.balog_szemeredi_gowers_self_add`, `AddCommGroup.gowersNorm`, `AddCommGroup.mulDeriv`, `ZMod.prodDFT`, `ZMod.stdAddChar`, `MvPolynomial`), including self-contained proofs of the small-distance subgroup approximation (via collision energy) and the odd-prime $U^3$ inverse deduction.

## Module Map

Root umbrella module: `Papers/arxiv_2404_02244.lean`.

| Module | Contents |
|---|---|
| `Papers/arxiv_2404_02244/Entropy/Defs.lean` | Finitely supported `PMF`s (`IsFinSupp`), Shannon entropy, conditional entropy, mutual information, conditional mutual information, independence, product `PMF`s, and data processing (`Lemma A.4`). |
| `Papers/arxiv_2404_02244/Entropy/RuzsaCalculus.lean` | Entropic Ruzsa distance (`\eqref{ruzsa-def}`), conditional Ruzsa distance (`\eqref{cond-form}`), uniform subgroup distributions, and `Proposition A.1` (i), (ii), (iv)–(vi). |
| `Papers/arxiv_2404_02244/Entropy/EntropicBSG.lean` | Entropic Balog–Szemerédi–Gowers theorem (`Proposition A.1` (iii)). |
| `Papers/arxiv_2404_02244/Entropy/RuzsaBounds.lean` | Kaimanovich–Vershik–Madiman inequalities (`Proposition A.1` (vii)–(viii)), `Lemma A.2` (i)–(ii), and entropic Bukh dilate estimates (`Lemma A.3`). |
| `Papers/arxiv_2404_02244/Multidistance/Basic.lean` | Multidistance (`Definition 2.1`) and conditional multidistance (`\eqref{multi-def-cond}`), `Lemma 3.1`, and `Lemma A.2` (iii) (unnegated + sharp relaxed versions). |
| `Papers/arxiv_2404_02244/Multidistance/SignCounterexamples.lean` | Explicit counterexamples on $\mathbb{Z}/7\mathbb{Z}$ and $\mathbb{Z}/5\mathbb{Z}$ to the literal negated forms of `Lemma 3.1` (i) and `Lemma A.2` (iii) under `\eqref{ruzsa-def}`. |
| `Papers/arxiv_2404_02244/Multidistance/ChainRule.lean` | Multidistance chain rule (`Lemma 4.1`), conditional chain rule (`Lemma 4.2`), iterated chain rule (`Lemma 4.3`), and grid mutual-information bound (`Corollary 4.4`). |
| `Papers/arxiv_2404_02244/Multidistance/CollisionEnergy.lean` | Collision energy, $L^2$-shift identities, and Kullback–Leibler / quotient entropy estimates. |
| `Papers/arxiv_2404_02244/Multidistance/VerySmall.lean` | Small-distance subgroup approximation and small-multidistance base case (`Proposition 2.4`). |
| `Papers/arxiv_2404_02244/MainArgument/GetBetter.lean` | Three-variable zero-sum improvement lemma (`Lemma 5.5`). |
| `Papers/arxiv_2404_02244/MainArgument/MutualInfoBound.lean` | Contrapositive no-decrement condition (`NoMultidistDecrement`) and row-vs.-column mutual information bound (`Proposition 5.1`). |
| `Papers/arxiv_2404_02244/MainArgument/TorsionGrid.lean` | Torsion-grid random variables $(W, Z_1, Z_2, Z_3)$, pairwise conditional mutual information bounds (`Proposition 5.3`), and Ruzsa calculus estimates for $W$ and $Z_2$ (`Lemma 5.4`). |
| `Papers/arxiv_2404_02244/MainArgument/Endgame.lean` | Multidistance decrement (`Proposition 2.3`), multidistance subgroup approximation (`Proposition 2.2`), and unconditional proofs of `Theorem 1.3`, `Theorem 1.1`, and `Corollary 1.2`. |
| `Papers/arxiv_2404_02244/Applications/CombinatorialPFR.lean` | Iterated sumsets (`iterSumSet`) and deduction of combinatorial PFR (`Theorem 1.1`) from entropic PFR (`Theorem 1.3`, `Appendix B`). |
| `Papers/arxiv_2404_02244/Applications/QuadraticPhase.lean` | Quadratic phase polynomials on $\mathbb{F}_p^n$ (proved equivalent to total-degree $\le 2$ `MvPolynomial`s via `isQuadraticPhase_iff_exists_mvPolynomial`) and coset correlation bounds. |
| `Papers/arxiv_2404_02244/Applications/SkewKernelSymmetry.lean` | Green–Tao symmetry argument and fiber-to-coset correlation lifting. |
| `Papers/arxiv_2404_02244/Applications/InverseU3.lean` | Deduction of the polynomial Gowers $U^3(\mathbb{F}_p^n)$ inverse theorem in odd prime characteristic (`Corollary 1.2`) from combinatorial PFR (`Appendix C`). |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2404_02244`.

| Paper item (`main.tex`) | Lean declaration | Module |
|---|---|---|
| Theorem 1.1 (`\label{mainthm}`, `main.tex:165`) | `marton_conjecture_bounded_torsion` | `MainArgument/Endgame.lean` |
| Corollary 1.2 (`\label{inverse-cor}`, `main.tex:179`) | `gowers_u3_inverse_odd_prime` | `MainArgument/Endgame.lean` |
| Theorem 1.3 (`\label{main-entropy}`, `main.tex:210`) | `entropic_pfr_bounded_torsion` | `MainArgument/Endgame.lean` |
| Definition 2.1 (`\label{multi-def}`, `main.tex:290`) | `multidistPMF`, `multidistRV` | `Multidistance/Basic.lean` |
| Proposition 2.2 (`\label{thm-main-multi}`, `main.tex:301`) | `thm_main_multi` | `MainArgument/Endgame.lean` |
| Proposition 2.3 (`\label{thm-main-multi-dec}`, `main.tex:309`) | `thm_main_multi_dec` | `MainArgument/Endgame.lean` |
| Proposition 2.4 (`\label{multi-vsmall}`, `main.tex:321`) | `multi_vsmall` | `Multidistance/VerySmall.lean` |
| Lemma 3.1 (`\label{lem:ruzsa-multi}`, `main.tex:372`) | `sum_ruzsaDist_neg_le_mul_multidist`, `sum_ruzsaDist_neg_right_le_three_mul_multidist`, `sum_ruzsaDist_self_le_two_mul_multidist`, `multidist_const_le_mul_ruzsaDist_self` | `Multidistance/Basic.lean` |
| Lemma 4.1 (`\label{multidist-chain-rule}`, `main.tex:471`) | `multidist_chain_rule` | `Multidistance/ChainRule.lean` |
| Lemma 4.2 (`\label{multidist-chain-rule-cond}`, `main.tex:501`) | `multidist_chain_rule_cond` | `Multidistance/ChainRule.lean` |
| Lemma 4.3 (`\label{multidist-chain-rule-iter}`, `main.tex:517`) | `multidist_chain_rule_iter`, `multidist_chain_rule_iter_ge` | `Multidistance/ChainRule.lean` |
| Corollary 4.4 (`\label{cor-multid}`, `main.tex:548`) | `cor_multid` | `Multidistance/ChainRule.lean` |
| Proposition 5.1 (`\label{key}`, `main.tex:619`) | `key_mutualInfo_bound` | `MainArgument/MutualInfoBound.lean` |
| Proposition 5.3 (`\label{prop:52}`, `main.tex:747`) | `grid_pairwise_condMutualInfo_le` | `MainArgument/TorsionGrid.lean` |
| Lemma 5.4 (`\label{lem:ruzsa-w-z}`, `main.tex:816`) | `ruzsa_w_z_bounds` | `MainArgument/TorsionGrid.lean` |
| Lemma 5.5 (`\label{lem:get-better}`, `main.tex:891`) | `exists_improved_ruzsaDist` | `MainArgument/GetBetter.lean` |
| Proposition A.1 (`\label{ruzsa-calculus}`, `main.tex:996`) | `ruzsaDistPMF_comm`, `ruzsaDistPMF_nonneg`, `ruzsaDistPMF_triangle`, `max_entropyRV_sub_mutualInfoRV_le_entropyRV_add`, `max_entropyRV_sub_mutualInfoRV_le_entropyRV_sub`, `sum_fiber_ruzsaDist_le`, `entropyRV_sub_le_of_indep_right`, `ruzsaDistPMF_neg_right_le_three_mul`, `condRuzsaDistRV_le_add_half_mutualInfoRV`, `condRuzsaDistRV_add_right_le`, `entropyRV_add_sum_sub_le`, `ruzsaDistRV_sum_right_le` | `Entropy/RuzsaCalculus.lean`, `Entropy/EntropicBSG.lean`, `Entropy/RuzsaBounds.lean` |
| Lemma A.2 (`\label{lem:cool-dist-fact}`, `main.tex:1053`) | `ruzsaDistRV_add_sum_le`, `entropyRV_sum_le_add_sum_sub`, `entropyRV_sum_le_add_sum_add`, `ruzsaDistRV_sum_neg_le_two_mul_multidist`, `ruzsaDistRV_sum_neg_right_le_six_mul_multidist` | `Entropy/RuzsaBounds.lean`, `Multidistance/Basic.lean` |
| Lemma A.3 (`\label{lem-lin}`, `main.tex:1107`) | `entropyRV_sub_zsmul_sub_le_four_mul_abs`, `entropyRV_sub_zsmul_sub_le_log` | `Entropy/RuzsaBounds.lean` |
| Lemma A.4 (`\label{lem:data-processing}`, `main.tex:1183`) | `condMutualInfoRV_comp_le`, `condMutualInfoRV_comp_le_of_isFinSupp` | `Entropy/Defs.lean` |
| Appendix B (`\label{comb-app}`, `main.tex:1190`) | `marton_conjecture_of_entropic_constants`, `combinatorialPFRBoundedTorsion_of_entropic`, `marton_conjecture_bounded_torsion_of_entropic` | `Applications/CombinatorialPFR.lean` |
| Appendix C (`\label{u3-app}`, `main.tex:1211`) | `exists_popular_phase_graph_of_gowersNorm_three`, `gowers_u3_inverse_odd_prime_of_cov_bound`, `gowers_u3_inverse_odd_prime_of_combinatorial` | `Applications/InverseU3.lean` |

## Formalization Notes

In `arXiv:2404.02244v2`, equation `\eqref{ruzsa-def}` (`main.tex:189`) defines the entropic Ruzsa distance with a plus sign:
$$\mathrm{d}[X; Y] := \mathbf{H}[\tilde{X} + \tilde{Y}] - \tfrac{1}{2}\mathbf{H}[\tilde{X}] - \tfrac{1}{2}\mathbf{H}[\tilde{Y}],$$
whereas standard entropic Ruzsa distance uses $\mathbf{H}[\tilde{X} - \tilde{Y}]$. Under the literal additive definition `\eqref{ruzsa-def}` (which this formalization adopts verbatim as `ruzsaDistPMF` / `ruzsaDistRV`), two intermediate sign-mismatch inequalities in the source preprint do not hold literally as written, while their unnegated counterparts (actually established by the paper's proofs) and sharp $3\times$-relaxed negated bounds hold and yield all downstream theorems unconditionally:

1. **Lemma 3.1 (i) (`\label{lem:ruzsa-multi}`, `main.tex:376`, `arXiv:2404.02244v2`)**: The statement writes $\sum_{j \neq k} \mathrm{d}[X_j; -X_k] \le m(m-1)\mathrm{D}[X_I]$, whereas the proof (`main.tex:383–391`) bounds $\mathbf{H}[X_j + X_k] \le \mathbf{H}[\sum_{i \in I} X_i]$ and therefore proves the unnegated inequality $\sum_{j \neq k} \mathrm{d}[X_j; X_k] \le m(m-1)\mathrm{D}[X_I]$. Under `\eqref{ruzsa-def}`, the literal negated statement is false: taking $G = \mathbb{Z}/7\mathbb{Z}$, $I = \{0, 1\}$, and $X_0, X_1$ uniformly distributed on $\{0, 1, 3\}$ violates the literal inequality by $\frac{2}{3}\log(4/3)$ (`Papers.arxiv_2404_02244.lem_ruzsa_multi_i_counterexample_zmod7`, `Papers.arxiv_2404_02244.not_lem_ruzsa_multi_i_literal`). Both the unnegated repair (`sum_ruzsaDist_neg_le_mul_multidist`) and the $3\times$-relaxed negated bound (`sum_ruzsaDist_neg_right_le_three_mul_multidist`, via `\ref{rc-vii}`) are proved in `Multidistance/Basic.lean`, and all downstream results (`Lemma 3.1` (ii), `Proposition 2.4`, `Proposition 2.2`, `Theorem 1.3`, `Theorem 1.1`, `Corollary 1.2`) follow unconditionally.
2. **Lemma A.2 (iii) (`\label{lem:cool-dist-fact}`, `main.tex:1067`, `arXiv:2404.02244v2`)**: The statement writes $\mathrm{d}[W; -W] \le 2\mathrm{D}[X_I]$ for $W = \sum_{i \in I} X_i$, whereas the proof (`main.tex:1088–1102`) bounds $\mathbf{H}[W + W']$ and therefore proves the unnegated inequality $\mathrm{d}[W; W] \le 2\mathrm{D}[X_I]$. Under `\eqref{ruzsa-def}`, the literal negated statement is false: taking $G = \mathbb{Z}/5\mathbb{Z}$, $I = \{0, 1\}$, and two independent copies of $\frac{19}{20}\delta_0 + \frac{1}{20}\delta_1$ strictly violates $\mathrm{d}[W; -W] \le 2\mathrm{D}[X_I]$ (`Papers.arxiv_2404_02244.lem_cool_dist_fact_iii_counterexample_zmod5`, `Papers.arxiv_2404_02244.not_lem_cool_dist_fact_iii_literal`). Both the unnegated repair (`ruzsaDistPMF_sum_neg_le_two_mul_multidist`, `ruzsaDistRV_sum_neg_le_two_mul_multidist`) and the $6\times$ negated bound (`ruzsaDistRV_sum_neg_right_le_six_mul_multidist`) are proved in `Multidistance/Basic.lean`, and all downstream bounds (`Lemma 5.4`, `Proposition 2.3`, `Theorem 1.3`, `Theorem 1.1`, `Corollary 1.2`) follow unconditionally.

## Related formalizations

- [https://github.com/teorth/pfr](https://github.com/teorth/pfr) — Independent Lean 4 formalization (Marton's conjecture (the polynomial Freiman-Ruzsa conjecture)) of arXiv:2404.02244.
