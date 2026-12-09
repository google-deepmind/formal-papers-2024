# Formalizing Automated Market Makers in the Lean 4 Theorem Prover (`arXiv:2402.06064`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Formalizing Automated Market Makers in the Lean 4 Theorem Prover*
- **Author(s)**: Daniele Pusceddu, Massimo Bartoletti
- **Copyright**: Copyright © 2024 Daniele Pusceddu and Massimo Bartoletti (`\Copyright{Daniele Pusceddu and Massimo Bartoletti}` in `main.tex:113`)
- **Source**: https://arxiv.org/abs/2402.06064 (`arXiv:2402.06064v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, transactions, propositions, lemmas, theorems, and worked examples from *Formalizing Automated Market Makers in the Lean 4 Theorem Prover* (`arXiv:2402.06064`) in Lean 4 (`v4.36.0`), strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All declarations live in `namespace Papers.arxiv_2402_06064` and are exported via `Papers/arxiv_2402_06064.lean`.

## Module Structure

- [Defs.lean](Papers/arxiv_2402_06064/Defs.lean): Strictly positive reals `PosReal` (`ℝ>0`), users `A`, atomic tokens `T`, atomic and minted wallets (`W₀`, `W₁`), state maps (`S₀`, `S₁`), AMM pools (`AMMs`), blockchain states (`Γ`), token supplies, minted prices, user networth, and economic gain.
- [Transactions.lean](Papers/arxiv_2402_06064/Transactions.lean): Swap rate functions (`SX`, `SX.constprod`), valid transactions (`Swap`, `Create`, `Deposit`, `Redeem`), traces (`Tx`), reachability (`validInit`, `reachable`), and Proposition 1 (`th:ammreachable`).
- [ValueAndGain.lean](Papers/arxiv_2402_06064/ValueAndGain.lean): Lemma 2 (`th:valueexp`), Lemma 3 (`th:swapgain`), and Lemma 4 (`th:swapvsexch`) with its three sign equivalences.
- [Arbitrage.lean](Papers/arxiv_2402_06064/Arbitrage.lean): Lemma 5 (`th:swapdirection`), Theorem 6 (`th:suffopt`), Theorem 7 (`th:arbitsol`), and the constructive arbitrage existence companion `exists_optimal_constprod_swap`.
- [Examples.lean](Papers/arxiv_2402_06064/Examples.lean): Worked Examples 1–3 from Section 3 on a concrete reachable blockchain state, the reachable counterexample `suffopt_literal_counterexample` documenting the non-sole-LP hypothesis in Theorem 6, and the joint non-vacuity witness `headline_nonvacuity`.

## Main Results

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2402_06064.*`) |
| :--- | :--- |
| Section 2 state & supplies (`L276–330`, `L362–369`) | `PosReal`, `A`, `T`, `W₀`, `S₀`, `W₁`, `S₁`, `AMMs`, `Γ`, `S₀.supply`, `S₁.supply`, `AMMs.supply`, `Γ.atomsupply`, `Γ.mintsupply`, `AMMs.init`, `AMMs.r₀`, `AMMs.r₁` |
| Section 2 swaps & networth (`L416–431`, `L467–482`) | `SX`, `SX.constprod`, `Swap`, `Swap.y`, `Swap.apply`, `W₀.value`, `W₁.value`, `Γ.mintedprice`, `Γ.networth`, `A.gain` |
| Section 2 traces & reachability (`L374`, `L503–515`) | `Create`, `Deposit`, `Redeem`, `Tx`, `validInit`, `reachable` |
| Proposition 1 (`th:ammreachable`, `L527–531`) | `amm_init_iff_mintsupply_pos` (+ corollary `mintedprice_pos_of_reachable`, `L525`) |
| Lemma 2 (`th:valueexp`, `L549–559`) | `value_expansion_atomic`, `value_expansion_minted` |
| Lemma 3 (`th:swapgain`, `L564–571`) | `swap_gain` |
| Lemma 4 (`th:swapvsexch`, `L578–592`) | `swap_rate_vs_exchange_rate`, `swap_gain_lt_zero_iff`, `swap_gain_eq_zero_iff`, `swap_gain_gt_zero_iff` |
| Lemma 5 (`th:swapdirection`, `L600–604`) | `swap_unique_direction` |
| Example 1 (`ex:results:swapdirection`, `L609–620`) | `example_swap_sell_6_tok1_output`, `example_swap_sell_6_tok1_gain`, `example_swap_sell_6_tok0_output`, `example_swap_sell_6_tok0_gain` |
| Theorem 6 (`th:suffopt`, `L631–640`) | `suffopt` (sharp strict optimality), `suffopt_of_no_mints`, `suffopt_le` (unconditional weak optimality), `suffopt_literal_counterexample` |
| Example 2 (`ex:results:suffopt`, `L645–653`) | `example_initial_rates` |
| Theorem 7 (`th:arbitsol`, `L659–669`) | `arbitrage_constprod`, `exists_optimal_constprod_swap` |
| Example 3 (`L675–686`) | `example_optimal_input_formula`, `example_optimal_swap_output`, `example_optimal_swap_gain`, `example_optimal_swap_isOptimal`, `example_optimal_swap_aligned_rate` |

## Formalization Notes

1. **Theorem 6 (`th:suffopt`, `main.tex:631–640`, `arXiv:2402.06064`) — non-sole-LP hypothesis for strict optimality.**
   The displayed statement of Theorem 6 omits a hypothesis excluding a trader who holds the entire minted token supply of the pool `(τ₀, τ₁)`, even though its proof cites Lemma 4 (`th:swapvsexch`, which assumes `s.mints(a)(τ₀, τ₁) = 0`) and Theorem 7 (`th:arbitsol`) states `s.mints(a)(τ₀, τ₁) = 0` explicitly. When a user `a` owns 100% of a pool's positive minted supply (`s.mints.get a τ₀ τ₁ = s.mintsupply τ₀ τ₁ > 0`), Lemma 3 (`swap_gain`) implies `gain(a, o, s, apply sw') = 0` for every valid swap `sw'`, so strict inequality `gain(sw') < gain(sw)` (`Swap.isOptimal`) cannot hold.
   - `Papers.arxiv_2402_06064.suffopt_literal_counterexample` constructs a concrete reachable blockchain state (`exampleState`, reached by a single `Create` transaction) where the sole liquidity provider executes an oracle-aligned swap satisfying all literal hypotheses of `main.tex:631–640` yet `¬sw.isOptimal o`.
   - `Papers.arxiv_2402_06064.suffopt_le` proves unconditional weak optimality (`a.gain o s sw'.apply ≤ a.gain o s sw.apply`) without any LP-share restriction.
   - `Papers.arxiv_2402_06064.suffopt` proves the sharp repaired strict optimality statement under the necessary and sufficient LP-share condition `s.mints.get a τ₀ τ₁ = 0 ∨ s.mints.get a τ₀ τ₁ < s.mintsupply τ₀ τ₁` (with `suffopt_of_no_mints` specializing to `s.mints.get a τ₀ τ₁ = 0`), directly supporting Theorem 7 (`arbitrage_constprod`).

2. **Lemma 5 (`th:swapdirection`, `main.tex:600–604`, `arXiv:2402.06064`) — omitted prime in conclusion and generality.**
   Line 603 writes `then gain(a, o, s, apply sw) < 0` instead of `sw'`; the surrounding prose (`main.tex:597`), the universally bound opposite-direction transaction `sw'` (`main.tex:602`), and Example 1 (`main.tex:617–618`, where `gain(sw) = 3 > 0` and `gain(sw') = -12 < 0`) make clear that the conclusion refers to `sw'`. `Papers.arxiv_2402_06064.swap_unique_direction` formalizes this intended statement; furthermore, because `0 ≤ 1 - m / M` holds in every state and `0 < gain(sw)` already forces `0 < 1 - m / M`, the proof holds unconditionally without assuming `s.mints(a)(τ₀, τ₁) = 0`.

3. **Minor notation and transaction conventions.**
   - In Listing `tab:amm-system` (`main.tex:292,304`), `f` is a typographical placeholder for `bal` and `res` (as stated in the prose at `main.tex:221,235–238`).
   - In Lemma 2 (`th:valueexp`, `main.tex:555`), `W₁.value` is generalized from `T² → ℝ>0` to `T → T → ℝ≥0` matching Listing `list:networth` (`main.tex:470`) so it applies directly to `Γ.mintedprice` (which takes value `0` on uninitialized pools).
   - Following Section 2 (`main.tex:374`, `L532–546`), the trace type `Tx` includes all four AMM transaction kinds (`Create`, `Deposit`, `Redeem`, and `Swap`), with `Create` minting `√(v₀ · v₁)` LP tokens and `Redeem` supporting both partial redemption and full redemption (which zeroes reserves and uninitializes the pool, preserving Proposition 1 in all cases).
   - Example 2 (`main.tex:647,649`) cites `ex:results:suffopt` where `ex:results:swapdirection` is meant, and Example 3 (`main.tex:685`) omits the division slash in `(r₁ + x) / (r₀ - sw.y) = o(τ₀) / o(τ₁)`; both identities are verified in `Examples.lean`.

## Related formalizations

- **Original Lean formalization (Daniele Pusceddu, Massimo Bartoletti)** — Original Lean formalization described in arXiv:2402.06064; this Lean 4 package is an independent AI-generated formalization from the paper.
