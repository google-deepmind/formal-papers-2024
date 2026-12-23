# Data-adaptive exposure thresholds for the Horvitz-Thompson estimator of the Average Treatment Effect in experiments with network interference (`arXiv:2405.15887v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Vydhourie Thiyageswaran, Tyler McCormick and Jennifer Brennan, *Data-adaptive exposure thresholds for the Horvitz-Thompson estimator of the Average Treatment Effect in experiments with network interference*
(`arXiv:2405.15887v2`), in Lean 4 (`v4.37.0`). Every declaration builds with `0` `sorry` under the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

**What is proved.** Theorem 1 and Corollary 1 are proved in full, for unit-level and cluster-level
randomization, with constants that do not depend on the population, for graphs where every unit has a
neighbor (note 6). The cluster-level form also assumes clusters of bounded size, which the source does
not state. Proposition 1 is proved as a
statement about the signed bias. The printed formulas of Propositions 2, 3 and 4 fail in some cases;
the package gives the counterexamples and proves corrected general statements. Proposition 5 is proved
for a finite set of thresholds, where it holds for a trivial reason (note 8).

## Source & Attribution

- **Title**: *Data-adaptive exposure thresholds for the Horvitz-Thompson estimator of the Average Treatment Effect in experiments with network interference*
- **Author(s)**: Vydhourie Thiyageswaran, Tyler McCormick, Jennifer Brennan
- **Copyright**: Copyright © 2024 Vydhourie Thiyageswaran, Tyler McCormick, Jennifer Brennan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.15887 (`arXiv:2405.15887v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

### Third-party Lean code (Causalean)

The modules under `Papers/arxiv_2405_15887/Causalean/` are derived from Causalean
(https://github.com/Jiyuan-Tan/CausalSmith, commit `176974158fbbdd62b709ba138d9bdcd3140acad3`),
Copyright 2026 Jiyuan Tan, licensed under the Apache License, Version 2.0. Causalean's `NOTICE`
file reads, in full:

```text
Causalean
Copyright 2026 Jiyuan Tan

This product includes software developed as part of the Causalean project
(https://github.com/Jiyuan-Tan/AutoID), a Lean 4 library laying foundations
for the formalization of causal inference, together with the CausalSmith
theorem-generation pipeline.

This software is licensed under the Apache License, Version 2.0 (see LICENSE).

Third-party dependencies retain their own licenses, including:
  - Mathlib (Apache-2.0), leanprover-community
  - CLT (RemyDegenne/CLT)

This product vendors an adapted copy of lean-rademacher (FoML) under
third_party/lean-rademacher/, used under the MIT License
(Copyright (c) 2025 AutoRes; https://github.com/auto-res/lean-rademacher,
arXiv:2503.19605). See third_party/lean-rademacher/LICENSE and UPSTREAM.md.
```

None of the code carried over here derives from Causalean's third-party dependencies. The copies were
moved into the `Papers.arxiv_2405_15887` namespace, pruned to the declarations this formalization uses, and
adapted to this repository's source policy; each file's header records this. They supply the finite-design layer (`FiniteDesign`, its expectation and variance, and product Bernoulli designs).

## Scope Summary

The paper studies the average treatment effect under network interference, where a unit's exposure `eᵢ`
is the fraction of its neighbors that are treated. The threshold-`h` Horvitz-Thompson estimator uses
units with `zᵢ = 1, eᵢ ≥ h` and `zᵢ = 0, eᵢ ≤ 1 − h`, and the paper selects `h` by minimizing an
estimated mean squared error. The package covers the model and estimator (eqs. (1), (3), (4), (7), (9)),
Assumptions 1 to 3, the four closed-form results on power-cycle graphs (Propositions 1 and 2 in §2.1,
Propositions 3 and 4 in Appendix A.7), the estimated mean squared error of §3 and Appendix A.1,
Theorem 1, Corollary 1, and Proposition 5 for finite sets of thresholds. The simulations and data analysis are out of scope.

## Module Map

- `Setting`: the model, the estimator `τ̂_h`, its mean squared error, Assumptions 1 to 3, power cycles.
- `CycleUnit`: Propositions 1 and 2 (unit randomization).
- `Cluster`: counterexamples to Propositions 3 and 4 (cluster randomization).
- `ClusterBias`: the exact bias in Proposition 3.
- `CycleVariance`: the variance bounds for Propositions 2 and 4.
- `Selection`: the union bounds and the deterministic steps of Theorem 1 and Corollary 1.
- `LocalDesign`: the bias signal `b̂`, the variance estimator `v̂`, `M̂`, and the slopes `γ̂`, `γ*`.
- `VarianceBounds`: `Var(τ̂_h)` and `v̂(τ̂_h)` are `O(1/n)`; the bias of `τ̂_h`.
- `Concentration`: the deviation bound for `b̂`.
- `SelectionRate`: the exponential bounds with an explicit rate.
- `Theorem1`: Theorem 1 and Corollary 1 in the paper's form.
- `Proposition5`: Proposition 5 for a finite set of thresholds.
- `WitnessApplied`, `WitnessTheorem1`: a model of Assumption 3, and Theorem 1 and Corollary 1 applied
  to a two-unit example.
- `Core/**`, `Statistics/**`, `Causalean/**`: graphs, exposure estimators and finite designs.
- `Paper`: index of aliases by the paper's numbering.

## Main Results

All aliases live in `Papers.arxiv_2405_15887.TMB.Paper`; the table writes `Paper.` for that prefix.

| Source Result | Lean Declaration | Status |
| :--- | :--- | :--- |
| Eqs. (1), (3), (7), (9) | `Paper.eq1`, `Paper.eq3`, `Paper.eq7`, `Paper.eq9` | definitions |
| Eqs. (4)–(6) | `Paper.eq4` | as stated, for graphs where every unit has a neighbor |
| Assumptions 1, 2, 3 | `Paper.assumption1`, `Paper.assumption2`, `Paper.assumption3` | definitions |
| Prop 1 | `Paper.prop_1_signed`, `Paper.prop_1`, `Paper.prop_1_counterexample` | proved as the signed bias (note 1) |
| Prop 2 | `Paper.prop_2_counterexample`, `Paper.prop_2_corrected`, `Paper.prop_2_of_bracket_ne_zero` | corrected bound; as printed when its bracket is nonzero (note 2) |
| Prop 3 | `Paper.prop_3_corrected`, `Paper.prop_3_corrected_of_half_le`, `Paper.prop_3_factor_two`, `Paper.prop_3_not_approx`, `Paper.prop_3_counterexample` | corrected: exact bias (note 3) |
| Prop 4 | `Paper.prop_4_corrected`, `Paper.prop_4_variance_counterexample`, `Paper.prop_4_display`, `Paper.prop_4_counterexample` | corrected bound; the formula omits `α` (note 4) |
| Thm 1 | `Paper.thm_1_unit`, `Paper.thm_1_cluster` | proved, with `≥ Δ/2` (notes 5 and 6); bounded cluster sizes assumed for the cluster form |
| Thm 1, first inequality | `Paper.thm_1_union_bound`, `Paper.thm_1_union_bound_strict` | any design; `≥ Δ/2`, or strict without ties (note 5) |
| Thm 1, proof steps 3 and 4 | `Paper.thm_1_step_3`, `Paper.thm_1_step_4_fails` | step 3 proved; the pointwise form of step 4 fails (note 6) |
| Cor 1 | `Paper.cor_1_unit`, `Paper.cor_1_cluster` | proved, with `≥ Δ/2` (notes 5 and 7); bounded cluster sizes assumed for the cluster form |
| Cor 1, first inequality | `Paper.cor_1_union_bound` | any design; `≥ Δ/2` (note 5) |
| Cor 1, proof steps | `Paper.cor_1_bias`, `Paper.cor_1_sq_bias`, `Paper.cor_1_triangle` | proved as separate steps (note 7) |
| Prop 5 | `Paper.prop_5_finite`, `Paper.prop_5_range` | finite `H` only, where it is trivial (note 8) |

`Paper.assumption3_witness` shows that Assumption 3 has a model (empty graphs).
`Paper.thm_1_unit_applied`, `Paper.thm_1_cluster_applied`, `Paper.cor_1_unit_applied` and
`Paper.cor_1_cluster_applied` apply the four theorems to two units joined by an edge, with
`Yᵢ = eᵢ` and `H = {0, 1}`, where the two mean squared errors are `5/2` and `3`. They show only that the
hypotheses can hold together: the resulting bounds are not informative, and in the cluster-level instances
each unit is its own cluster.

## Formalization Notes

The method of the paper, choosing the threshold by estimated mean squared error, does not depend on the
closed-form power-cycle examples, and Theorem 1 supports it under unit randomization; note 6
describes a limitation under cluster randomization. The notes below concern those examples, the
reading of Theorem 1, and its proof.

### 1. Proposition 1: signed and absolute bias

- **Source location:** Proposition 1 (§2.1).
- **Statement discrepancy:** the printed value `γ(ρ_l − 1)` is called the absolute bias. It is the signed
  bias `E τ̂_h − τ`, which is negative for `γ > 0` and `l < 2k`.
- **Counterexample:** `n = 3`, `k = 1`, `l = 0`, `γ = 1`: the printed value is `−1`.
- **Repaired formulation:** the signed bias is `γ(ρ_l − 1)` and the absolute bias is `|γ|(1 − ρ_l)`, for
  every `k ≥ 1`, `n ≥ 2k + 1` and `l ≤ 2k`.

### 2. Proposition 2: the variance under unit randomization

- **Source location:** Proposition 2 (§2.1).
- **Statement discrepancy:** the bracket inside the printed `O(·)` can be zero while the variance is positive.
- **Counterexample:** `k = 1`, `h = 1/2`, `α = 0`, `β = −1`, `γ = 2`: the bracket is `1 + 1 − 2 = 0`, and
  the variance is positive for every `n ≥ 3`, so it is not `O` of the bound as `n → ∞` with the other
  parameters fixed.
- **Repaired formulation:** with `d = 2k` and `h = l/d`, `Var(τ̂_h) ≤ 4(d+1)²(|α|+|β|+|γ|)²/(n p^{dh})` for
  every `k ≥ 1`, `n ≥ d + 1` and `l ≤ d`. The factor `1/(n p^{dh})` is the paper's. The printed order in `n`
  holds for fixed parameters whenever the bracket is not zero, taking its absolute value since it can be
  negative (`Paper.prop_2_of_bracket_ne_zero`).

### 3. Proposition 3: the bias under cluster randomization

- **Source location:** Proposition 3 (Appendix A.7), "approximately `2γ(h − 1)` for `h ≥ 1/2`".
- **Counterexample:** the 6-cycle (`k = 1`) with two clusters of three consecutive units at `h = 1/2`: the
  bias is `−γ/3`, while the formula gives `−γ`.
- **Repaired formulation:** for every `k ≥ 1`, `m ≥ 2` clusters of `2k + 1` consecutive units and `h = l/(2k)`,
  the bias is exactly `−γ t(t+1)/(2k(2k+1))` with `t = min(k, 2k − l)`. For `h ≥ 1/2` and `d = 2k` this is
  `−γ(1 − h)(d(1 − h) + 1)/(d + 1)`. As the paper says, the bias for `l < k` is the same as for `l = k`.
- **Size of the difference:** the printed `2γ(h − 1)` is at least twice the bias in absolute value, and the
  two differ by at least `|γ|(1 − h)` for every number of clusters. The source states no regime for
  "approximately"; the sign and the vanishing at `h = 1` are right.

### 4. Proposition 4: the variance under cluster randomization

- **Source location:** Proposition 4 (Appendix A.7): the variance is proportional to
  `(1/(np²))(3d + 1 − 2dh)[(β + γh)² + (γ(1 − h))²]`, displayed as equal to `Θ(β²h²/(np^{2h}))`.
- **Statement discrepancy:** the expression does not involve `α`. For `β = γ = 0` it is zero, while the
  variance is positive for every `α ≠ 0`, `k ≥ 1`, `m ≥ 2` and `h = l/(2k)`.
- **Repaired formulation:** `Var(τ̂_h) ≤ 4(2d+1)(|α|+|β|+|γ|)²/(n p²)` for every `k ≥ 1`, `m ≥ 2` and
  `h = l/(2k)`. This is linear in the degree, as the paper says after the proposition.
- **The display:** as `n → ∞` with every other parameter fixed, including `d`, both sides are constants
  times `1/n`, so they are of the same order for `0 < h ≤ 1` and `β ≠ 0`, unless `h = 1` and `γ = −β`. This
  says nothing about the degree: the left side grows linearly in `d` and the right side does not involve `d`. At `h = 0` (with `d = 2`, `p = 1/2`, `β = 1`, `γ = 0`) the left side is `28/n` and the right side
  is `0`.

### 5. Ties in the union bounds

The first inequality of Theorem 1 is proved with the events `|M̂(h) − M*(h)| ≥ Δ/2`. The printed
strict form is proved when the boundary events have probability zero (`Paper.thm_1_union_bound_strict`).
Without some such condition a tie can break the wrong way: with `M* = (0, 1)`, `Δ = 1` and
`M̂ = (1/2, 1/2)`, no deviation exceeds `Δ/2`, but the minimizer of `M̂` may be the second threshold.
`Δ` is read as the gap over `h ≠ h'`; as printed the minimum includes `h = h'`. The union bounds are stated
for arbitrary criteria `M*` and `M̂` over a finite set of thresholds and any finite design, so they do not
use Assumptions 1 to 3.

### 6. Theorem 1: reading and proof

**Reading.**

- `M*(h)` is the true mean squared error of `τ̂_h` under the best average linear fit
  `Yᵢ = α + g(zᵢ) + γ*eᵢ`, as defined in §4. The printed `γ* = argmin E[Y − γe]` is read as the slope of
  the least-squares line in expectation, and `γ̂` as the least-squares slope of the outcome on the exposure,
  both with an intercept.
- The source leaves the constants `c` and `C` unspecified. Here `c` depends on `p`, on `α`, `g` and `f`, on
  a bound for the residuals `|εᵢ|`, and on `d_max` (or on `s_max` and the bound on the cluster sizes). It does
  not depend on `n`, the graph, the residuals themselves, `H`, `Δ` or `U`. Because `c` may depend on
  `d_max`, the theorem does not establish the printed dependence of the rate on `d_max` or `s_max`.
- The bound holds with the first two terms of the maximum alone, so it holds for all values of `C`, `A_{n,2}`
  and `M_{n,2}` in the third.
- `γ̂` is `0` for assignments where the exposure does not vary across units (for example, everyone treated),
  since the least-squares slope is then undefined.
- `s_max` bounds the total number of edges from one cluster to all the others, plus one. The source's
  "maximum number (plus one) of edges between clusters" could also mean the number for a pair of clusters.
- Every unit has a neighbor, `0 < p < 1`, the thresholds are at most `1`, and `H` has at least two elements.

**Added hypothesis.** The cluster-level form assumes that clusters have at most `κ` units. The source
bounds only the number of edges between clusters.

**Cluster randomization and `γ*`.** The regression is of the outcome on the exposure alone, as in §3. Under
unit randomization `zᵢ` and `eᵢ` are independent. Under cluster randomization they are correlated, and `γ*`
also picks up part of the direct effect. On the 6-cycle with two clusters of three and
`Yᵢ = βzᵢ + γeᵢ`, `γ* = γ + β`. The criterion `M*` then differs from the true mean squared error even though
the model is linear, and the `δ` of Corollary 1 is not zero. This example was computed by hand and is not
formalized.

**Proof.** The source passes from the deviation of the estimated bias `b̂ = γ̂W` to the deviation of the slope
`γ̂` (step 4). The deterministic inclusion this suggests fails (`Paper.thm_1_step_4_fails`), because the
weights in `b̂` and `b*` differ. The proof here bounds the deviation of `b̂` directly, applying McDiarmid's
inequality to `W` and to each average in `γ̂`. The variance terms need no concentration result: `v̂(τ̂_h)`
and `Var(τ̂_h)` are both `O(1/n)` for every assignment.

### 7. Corollary 1

`Paper.cor_1_unit` and `Paper.cor_1_cluster` assume `|f(e) − γ*e| ≤ δ` for `e ∈ [0, 1]` and keep the printed
`δ̃ = 16δ² + 8δU*` in both exponents; the constants are read as in note 6. The gap `Δ` is that of
the true criterion `M**`. The source obtains
`|M* − M**| ≤ δ̃` from the squared biases alone, which leaves out the difference between the two variances.
That difference is `O(1/n)` and is absorbed in the constant `c`. The steps from outcomes within `δ` to biases
within `4δ` (`Paper.cor_1_bias`), to squared biases within `δ̃` (`Paper.cor_1_sq_bias`), and the triangle
inequality (`Paper.cor_1_triangle`) are also available separately.

### 8. Proposition 5

The statement takes a supremum over `δ/2 < |h* − ĥ| < δ` as `δ → 0`. The candidate set `H` of §4 is finite,
so this range is empty once `δ` is at most the smallest distance between two thresholds
(`Paper.prop_5_range`). With the supremum over an empty set read as `0`, the limit holds for any two criteria
(`Paper.prop_5_finite`). This is a trivial fact: it uses none of the assumptions and gives no rate of
convergence, so it does not support the discussion of double-dipping. A version for an infinite set of
thresholds is not formalized.
