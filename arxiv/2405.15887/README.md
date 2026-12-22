# Data-adaptive exposure thresholds for the Horvitz-Thompson estimator of the Average Treatment Effect in experiments with network interference (`arXiv:2405.15887v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Partial formalization of Vydhourie Thiyageswaran, Tyler McCormick and Jennifer Brennan, *Data-adaptive exposure thresholds for the Horvitz-Thompson estimator of the Average Treatment Effect in experiments with network interference*
(`arXiv:2405.15887v2`), in Lean 4 (`v4.37.0`). Every declaration builds with `0` `sorry` under the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

**What is and is not proved.** Proposition 1 is proved, as a statement about the signed bias. For
Propositions 2, 3 and 4 the package gives instances where the printed formula fails; it does not prove
corrected general formulas. For Theorem 1 and Corollary 1 only the first inequality (the union bound)
and some proof steps are formalized; the exponential concentration bounds are neither proved nor
refuted. Proposition 5 is not formalized.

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
Propositions 3 and 4 in Appendix A.7), and the parts of Theorem 1
and Corollary 1 listed above. The simulations and data analysis are out of scope.

## Module Map

- `Setting`: the model, the estimator `τ̂_h`, its mean squared error, Assumptions 1 to 3, power cycles.
- `CycleUnit`: Propositions 1 and 2 (unit randomization).
- `Cluster`: Propositions 3 and 4 (cluster randomization).
- `Selection`: Theorem 1 and Corollary 1.
- `WitnessApplied`: a witness for Assumption 3.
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
| Prop 2 | `Paper.prop_2_counterexample` | counterexample (note 2) |
| Prop 3 | `Paper.prop_3_counterexample` | counterexample (note 3) |
| Prop 4 | `Paper.prop_4_counterexample` | counterexample at `h = 0` (note 4) |
| Thm 1, first inequality | `Paper.thm_1_union_bound`, `Paper.thm_1_union_bound_strict` | with `≥ Δ/2`, or strict without ties (note 5) |
| Thm 1, proof steps 3 and 4 | `Paper.thm_1_step_3`, `Paper.thm_1_step_4_fails` | step 3 proved; the pointwise form of step 4 fails (note 6) |
| Thm 1, second inequality | none | not formalized (note 6) |
| Cor 1, first inequality | `Paper.cor_1_union_bound` | with `≥ Δ/2` (note 5) |
| Cor 1, proof steps | `Paper.cor_1_bias`, `Paper.cor_1_sq_bias`, `Paper.cor_1_triangle` | proved as separate steps (note 7) |
| Cor 1, second inequality | none | not formalized (note 7) |
| Prop 5 | none | not formalized (note 8) |

`Paper.assumption3_witness` shows that Assumption 3 has a model (empty graphs).

## Formalization Notes

The method of the paper, choosing the threshold by estimated mean squared error, does not depend on the
closed-form power-cycle examples. The notes below concern those examples and the proof of Theorem 1.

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
  parameters fixed. No corrected general formula is given.

### 3. Proposition 3: the bias under cluster randomization

- **Source location:** Proposition 3 (Appendix A.7), "approximately `2γ(h − 1)` for `h ≥ 1/2`".
- **Counterexample:** the 6-cycle (`k = 1`) with two clusters of three consecutive units at `h = 1/2`: the
  bias is `−γ/3`, while the formula gives `−γ`. The source states no regime for the approximation, so this
  is one instance where the two differ by a factor of three, not a refutation of every reading. No
  corrected general formula is proved.

### 4. Proposition 4: the variance under cluster randomization

- **Source location:** Proposition 4 (Appendix A.7), the equality of the displayed expression with
  `Θ(β²h²/(np^{2h}))`.
- **Counterexample:** at `h = 0` (with `d = 2`, `p = 1/2`, `β = 1`, `γ = 0`) the left side is `28/n` and the
  right side is `0`. For fixed `0 < h < 1` and `β ≠ 0` both sides are of order `1/n`, so the discrepancy is an
  edge case. It concerns the display only; the package says nothing about the variance itself.

### 5. Ties in the union bounds

The first inequality of Theorem 1 is proved with the events `|M̂(h) − M*(h)| ≥ Δ/2`. The printed
strict form is proved when the boundary events have probability zero (`Paper.thm_1_union_bound_strict`).
Without some such condition a tie can break the wrong way: with `M* = (0, 1)`, `Δ = 1` and
`M̂ = (1/2, 1/2)`, no deviation exceeds `Δ/2`, but the minimizer of `M̂` may be the second threshold.
`Δ` is read as the gap over `h ≠ h'`; as printed the minimum includes `h = h'`. The union bounds are stated
for arbitrary criteria `M*` and `M̂` over a finite set of thresholds and any finite design, so they do not
use Assumptions 1 to 3.

### 6. Theorem 1: the concentration bound

The second inequality has unspecified constants and rests on cited concentration results. It is neither
proved nor refuted here. Step 4 of the proof passes from the deviation of the estimated bias `γ̂W` to the
deviation of the slope `γ̂`. The deterministic inclusion this suggests fails (`Paper.thm_1_step_4_fails`),
because the weights in `b̂` and `b*` differ; that counterexample uses arbitrary reals and does not by itself decide the probability inequality.

### 7. Corollary 1

The steps from outcomes within `δ` to biases within `4δ` (`Paper.cor_1_bias`), to squared biases within
`16δ² + 8δU*` (`Paper.cor_1_sq_bias`), and the triangle inequality (`Paper.cor_1_triangle`) are proved.
`Paper.cor_1_bias` assumes that the two outcome models are within `δ` for every unit and assignment. The
source's condition `sup |f(e) − γ*e| ≤ δ` gives this when the models share the direct effect and the
residuals. `Paper.cor_1_triangle` takes `|M* − M**| ≤ δ̃` as a hypothesis. The source obtains it from the squared biases
alone, which leaves out the difference between the two variances.

### 8. Proposition 5

Not formalized. The statement takes a supremum over `δ/2 < |h* − ĥ| < δ` for a random `ĥ`, and it is not
clear how to read this for the finite candidate set `H` of §4, where that range is empty for small `δ`. The
source gives a proof sketch.
