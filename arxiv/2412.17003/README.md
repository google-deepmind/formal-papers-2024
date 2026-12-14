# Formalization of `arxiv:2412.17003`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title:** Anonymous Shamir's Secret Sharing via Reed-Solomon Codes Against Permutations, Insertions, and Deletions
- **Author:** Roni Con
- **Source:** <https://arxiv.org/abs/2412.17003v3>
- **License:** Adapted (AI-generated Lean 4 formalization) from Roni Con (2024), *Anonymous Shamir's Secret Sharing via Reed-Solomon Codes Against Permutations, Insertions, and Deletions*, Copyright (c) 2024 Roni Con, licensed under CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/>), provided without warranties. Modifications: mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the original author is implied. Lean 4 formalization licensed under `Apache-2.0`.

## Scope

This package formalizes the main coding-theoretic, cryptographic, and algebraic results of Con (2024):

- Equating `(n - t)`-robustness against permutations, insertions, and deletions (`SubseqRobust`) with unique secret reconstruction in anonymous Shamir's secret sharing (`clm_correcting_cond`, `cor_ano_sec_ramp`).
- The algebraic characterization of `(n - (2k - 1))`-robustness of Reed-Solomon codes `RS_{n,k}(α)` via the `(2k - 1) × (2k - 1)` matrix `V_{I,J}(α)` (`prop_algebraic_condition`).
- Combinatorial structure of minimal equal sub-pairs (`clm_no_intersection_eq_sub_pair`, `IsDecomposition`, `decomposition_exists_unique`, `clm_two_dis_ind_in_free`) and the formal determinant non-vanishing theorem (`prop_formal_det_1`).
- Existence of robust Reed-Solomon codes over sufficiently large finite fields via the Schwartz-Zippel lemma (`sz_lemma`, `prop_existence_first_cond`, `prop_determinant_implies_robustness`, `thm_main`).
- The explicit `k = 2` construction over cubic field extensions of fields with `char ≠ 2` (`explicitAlphaK2`, `thm_cnst_k_2`, `cor_cnst_k_2` over `F_{p^3}` with `q ≤ 8 * n^3`).
- The general `k ≥ 2` explicit construction (`MasonStothers.thm_abc_poly`, `explicitAlphaGen`, `thm_cnst_k_gen`, `cor_cnst_k_gen`).
- Unconditional non-vacuity witnesses (`NonVacuity.lean`).

## Main Results

| Source Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Claim 2.3 (`clm:correcting-cond`) | `Papers.arxiv_2412_17003.clm_correcting_cond` | `CodingAndAnonymity` |
| Corollary 1.13 / 1.18 (reduction) | `Papers.arxiv_2412_17003.cor_ano_sec_ramp` | `CodingAndAnonymity` |
| Corollary 1.13 / 1.18 (`cor:ano-sec-ramp`, existential) | `Papers.arxiv_2412_17003.cor_ano_sec_ramp_exists` | `RobustnessAndMain` |
| Proposition 2.5 (`prop:algebraic-condition`) | `Papers.arxiv_2412_17003.prop_algebraic_condition` | `CodingAndAnonymity` |
| Claim 3.5 (`clm:no-intersection-eq-sub-pair`) | `Papers.arxiv_2412_17003.clm_no_intersection_eq_sub_pair` | `MinimalSubpairsAndDet` |
| Section 3 Claim (`def:I-J-decomposition` existence/uniqueness) | `Papers.arxiv_2412_17003.decomposition_exists_unique` | `MinimalSubpairsAndDet` |
| Claim 3.9 (`clm:two-dis-ind-in-free`) | `Papers.arxiv_2412_17003.clm_two_dis_ind_in_free` | `MinimalSubpairsAndDet` |
| Proposition 3.10 (`prop:formal-det-1`) | `Papers.arxiv_2412_17003.prop_formal_det_1` | `MinimalSubpairsAndDet` |
| Lemma (`lem:sz-lemma`) | `Papers.arxiv_2412_17003.sz_lemma` | `SchwartzZippelAndExistence` |
| Proposition 3.11 (`prop:existance-first-cond`, 99% count) | `Papers.arxiv_2412_17003.prop_existence_first_cond_count` | `SchwartzZippelAndExistence` |
| Proposition 3.11 (`prop:existance-first-cond`) | `Papers.arxiv_2412_17003.prop_existence_first_cond` | `SchwartzZippelAndExistence` |
| Proposition 4.1 (`prop:determinant-implies-robustness`) | `Papers.arxiv_2412_17003.prop_determinant_implies_robustness` | `RobustnessAndMain` |
| Theorem 1.1 / 4.2 (`thm:main`) | `Papers.arxiv_2412_17003.thm_main` | `RobustnessAndMain` |
| Theorem 5.2 (`thm:cnst-k-2`) | `Papers.arxiv_2412_17003.thm_cnst_k_2` | `ExplicitK2` |
| Corollary (`cor:cnst-k-2`) | `Papers.arxiv_2412_17003.cor_cnst_k_2` | `ExplicitK2` |
| Theorem 5.3 / Prop. 5.6 (`thm:cnst-k-gen`) | `Papers.arxiv_2412_17003.thm_cnst_k_gen` | `ExplicitGen` |
| Corollary 2.3 (`cor:cnst-k-gen`) | `Papers.arxiv_2412_17003.cor_cnst_k_gen` | `ExplicitGen` |
| Mason–Stothers Theorem (`thm:abc-poly`) | `Papers.arxiv_2412_17003.thm_abc_poly` | `MasonStothers` |

## Formalization Notes

- `thm_main` proves existence of an evaluation vector `α : Fin n ↪ F` such that `RS_{n,k}(α)` is `(n - (2k - 1))`-robust against permutations, insertions, and deletions under the paper's field-size hypothesis `q ≥ 200 * (C(n, 2k - 1) * (2k)!)^2`.
- `thm_cnst_k_2` is stated over any field extension `E / F` with `2 ≠ (0 : F)` and `γ ∈ E` such that `1, γ, γ^2` are `F`-linearly independent, capturing `F_{q^3}` (or any degree-`≥ 3` extension) without fixing a concrete minimal polynomial.
- `MasonStothers` formalizes the positive-characteristic Mason–Stothers theorem (`thm_abc_poly`, `[VW03]`) over `(ZMod p)[X]`, and `ExplicitGen` formalizes `[Con23, Prop. 28]` (`prop_con23_28`), `thm_cnst_k_gen`, and `cor_cnst_k_gen` unconditionally from `prop_formal_det_1` and `thm_abc_poly`, with explicit field-size bound `q ≤ (2 * max n (k^2 * ℓ + 1))^(k^2 * ℓ)` (`ℓ = (4k - 2) * (2k - 1)! + 1`).
