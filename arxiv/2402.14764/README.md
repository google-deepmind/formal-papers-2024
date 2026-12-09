# A Combinatorial Central Limit Theorem for Stratified Randomization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Purevdorj Tuvaandorj**, *"A Combinatorial Central Limit Theorem for Stratified Randomization"*, `arXiv:2402.14764v2` (2024-02-22).

## Formalization Notes

The notes below record three minor mathematical statement discrepancies encountered while formalizing Purevdorj Tuvaandorj, *"A Combinatorial Central Limit Theorem for Stratified Randomization"*, `arXiv:2402.14764v2` (2024-02-22).

---

### 1. Uniform vs. Pointwise Moment Bound on `c_{si}` in Corollary 2.3(a)

- **Source location**: `arXiv:2402.14764v2`, Section 2 (*Main result*), **Corollary 2.3(a)** (`SRCCLT.tex`, lines 206–211):
  > Suppose that $\lambda_{\min}(\Sigma_n) > \lambda > 0$ for $\Sigma_n \equiv n^{-1}\sum_{s=1}^S \frac{1}{n_s-1}\bigl(\sum_{i=1}^{n_s}\tilde{b}_{si}\tilde{b}_{si}'\bigr)\bigl(\sum_{j=1}^{n_s}\tilde{c}_{sj}^2\bigr)$, and for some positive constants $\delta$ and $M_0$, either
  > (a) $n^{-1}\sum_{s=1}^S\sum_{i=1}^{n_s}\|b_{si}\|^{4+\delta} < M_0$ a.s. and $n^{-1}\sum_{s=1}^S\sum_{i=1}^{n_s}|c_{si}|^{4+\delta} < \infty$ a.s. for all $n$; ...

- **Note**: In condition (a), the empirical `(4 + δ)`-th moment of `b_{si}` is bounded uniformly in `n` by `< M_0`, whereas the empirical `(4 + δ)`-th moment of `c_{si}` is printed as `< \infty` a.s. for all `n` (a typographical slip for `< M_0` a.s. for all `n`). Because `c_{si}` is a triangular array indexed by `n`, requiring `n^{-1} ∑_{s,i} |c_{si}|^{4+δ} < ∞` separately for each fixed `n` imposes no uniform bound across `n`: taking a single stratum of size `n ≥ 2` (`n = 2m`), `δ = 1`, `b_i = (-1)^i`, and `c_{n,0} = n^{1/2}`, `c_{n,1} = -n^{1/2}`, `c_{n,i} = 0` for `i ≥ 2`, all hypotheses of Corollary 2.3(a) as printed are satisfied (the fifth moment of `b` is `1 < 2`, the stratum covariance `Σ_{2m} = 4m / (2m - 1) > 2` is uniformly bounded below by `λ = 2 > 0`, and for each fixed `n` the fifth moment of `c` is finite), yet `n^{-1} ∑_{i=1}^n |c_{ni}|^5 = 2 n^{3/2} → +∞` as `n → ∞`, and the Appendix B Lyapunov upper bound (`SRCCLT.tex`, line 814) evaluates to `√2 n^{1/2} → +∞` rather than converging to `0`.

- **Lean counterexample**: `Papers.arxiv_2402_14764.exists_unbounded_fifth_moment_counterexample` (`Papers/arxiv_2402_14764/Errata.lean`).

- **Formalized statement**: Replacing `< ∞` by `< M_0` in the `(4 + δ)`-th moment bound on `c_{si}` (matching the bound on `b_{si}` and Proposition 4.1(a), `SRCCLT.tex` line 317) makes the Appendix B Lyapunov bound `O(n^{-δ/4}) → 0` and establishes Corollary 2.3(a); see `Papers.arxiv_2402_14764.vectorBilinearCLT_of_fourth_moment` (`Papers/arxiv_2402_14764/CombinatorialCLT.lean`).

---

### 2. Regularity Hypothesis for the Riemann-Sum Score Bound in Remark 4.2(2) and Proposition 4.3(a)

- **Source locations**:
  - `arXiv:2402.14764v2`, Section 4.1, **Remark 4.2(2)**, Eq. (4.4) (`SRCCLT.tex`, lines 329–335):
    > Assumption (b) on $q_{si}$ holds, for example, if $q_{si} = \varphi(i/(n_s+1))$, where $\varphi : (0, 1) \mapsto \mathbb{R}$ is a score function satisfying $\int_0^1 |\varphi(x)|^{2+\delta}\,dx < M_0/2$. This is because $(n_s+1)/n_s \le 2$ and
    > $$(n_s + 1)^{-1}\sum_{i=1}^{n_s} |\varphi(i/(n_s+1))|^{2+\delta} \le \int_0^1 |\varphi(x)|^{2+\delta}\,dx.$$
  - `arXiv:2402.14764v2`, Section 4.2, **Proposition 4.3(a)** (`SRCCLT.tex`, lines 390–392, used in Appendix E at line 879).

- **Note**: For a general score function `φ : (0, 1) → ℝ` constrained only by `∫_0^1 |φ(x)|^{2+δ} dx < M_0 / 2` without monotonicity or boundedness/regularity assumptions, the rectangles `[i/(n_s+1), (i+1)/(n_s+1)] × [0, |φ(i/(n_s+1))|^{2+δ}]` need not lie below the graph of `|φ|^{2+δ}` (and even for smooth narrow-spike functions `φ ∈ C^∞(0, 1)` of height `m + 1` and width `(m + 1)^{-4}` around `1/(m+1)`, `∫_0^1 |φ(x)|^3 dx < 1` while the grid sum diverges). For a sharp single-point witness, for `m ≥ 2`, `δ = 1`, and `φ_m(x) = (m + 1) · 1_{x = 1/(m+1)}`, the Lebesgue integral satisfies `∫_0^1 |φ_m(x)|^3 dx = 0 < 1`, whereas the grid Riemann sum `(m + 1)^{-1} ∑_{i=1}^m |φ_m(i/(m+1))|^3 = (m + 1)^2 > 0` and the discrete third moment `m^{-1} ∑_{i=1}^m |φ_m(i/(m+1))|^3 = (m + 1)^3 / m → +∞` as `m → ∞`.

- **Lean counterexample**: `Papers.arxiv_2402_14764.exists_spikeScore_integral_counterexample` (`Papers/arxiv_2402_14764/Errata.lean`).

- **Formalized statement**: Assuming `φ` (or `|φ|^{2+δ}`) is monotone (or antitone, or piecewise monotone) on `(0, 1)` — as holds for standard rank scores including the Wilcoxon score `φ(x) = x` and the normal (van der Waerden) score `φ(x) = Φ⁻¹(x)` — restores the Riemann-sum inequality `(m + 1)^{-1} ∑_{i=1}^m |φ(i/(m+1))|^{2+δ} ≤ ∫_0^1 |φ(x)|^{2+δ} dx` and the discrete moment bound `m^{-1} ∑_{i=1}^m |φ(i/(m+1))|^{2+δ} ≤ 2 ∫_0^1 |φ(x)|^{2+δ} dx`; see `riemann_sum_rpow_abs_le_intervalIntegral_of_monotoneOn` (`Papers/arxiv_2402_14764/RankScores.lean`) and `andrewsMarmerModStat_tendstoInDistribution_chiSquared` (`Papers/arxiv_2402_14764/AndrewsMarmerIV.lean`).

---

### 3. Unscaled vs. Scaled Variance Lower Bound in Proposition 4.1

- **Source locations**:
  - `arXiv:2402.14764v2`, Section 4.1, **Proposition 4.1** (`SRCCLT.tex`, lines 314–321):
    > Suppose that $\liminf_{n\to\infty}\sigma^2>\lambda>0$, and for some positive constants $M_0$ and $\delta$, either ...
    > Then, under $H_0:\beta=\beta_0$, ${\sigma}^{-1}(T-\mu)\cond \Norm{0,1}$ as $(n-S)\to \infty$.
  - `arXiv:2402.14764v2`, Section 4.1, Eq. (4.3) (`SRCCLT.tex`, lines 305–306).
  - `arXiv:2402.14764v2`, Appendix D (`SRCCLT.tex`, lines 874–875).

- **Note**: Eq. (4.3) (`SRCCLT.tex`, lines 305–306) defines the unscaled randomization variance $\sigma^2 \equiv \mathrm{Var}_\pi[T] = \sum_{s=1, n_s\ge 2}^S \frac{1}{n_s-1}\bigl(\sum_{i=1}^{n_s}\tilde{q}_{si}^2\bigr)\bigl(\sum_{i=1}^{n_s}\tilde{\rho}_{si}^2\bigr)$, whereas Appendix D (`SRCCLT.tex`, line 875) proves Proposition 4.1 by invoking Corollary 2.3 (`SRCCLT.tex`, line 207) with $b_{si} = q_{si}$ and $c_{si} = \rho_{si}$, whose covariance $\Sigma_n = n^{-1}\sigma^2$ requires $\liminf_{n\to\infty} n^{-1}\sigma^2 > \lambda > 0$. With only the unscaled condition $\liminf_{n\to\infty}\sigma^2 > \lambda > 0$, Proposition 4.1 does not hold: taking a single stratum $S = 1$ of even size $n = 2(m + 1)$, $q_{1,0} = 1$, $q_{1,1} = -1$, $q_{1,i} = 0$ for $i \ge 2$, and $\rho_{1,j} = (-1)^j$ gives $(n - S) = 2m + 1 \to \infty$, satisfies both moment conditions (a) and (b) with $\delta = 1, M_0 = 2$, and has $\sigma^2 = \frac{4(m+1)}{2m+1} > 2 > 1 > 0$, yet $n^{-1}\sigma^2 = \frac{2}{2m+1} \to 0$ and the standardized statistic $\sigma^{-1}(T - \mu) = \sqrt{\frac{2m+1}{4(m+1)}}\bigl((-1)^{\pi(0)} - (-1)^{\pi(1)}\bigr)$ is supported on $\{-\sqrt{(2m+1)/(m+1)}, 0, \sqrt{(2m+1)/(m+1)}\}$, assigning probability $0$ to $(0, 1]$ for every $m \ge 1$ rather than converging in distribution to $\mathcal{N}(0, 1)$.

- **Lean counterexample**: `Papers.arxiv_2402_14764.exists_unscaled_variance_counterexample` (`Papers/arxiv_2402_14764/Errata.lean`).

- **Formalized statement**: Replacing $\liminf_{n\to\infty}\sigma^2 > \lambda > 0$ by $\liminf_{n\to\infty} n^{-1}\sigma^2 > \lambda > 0$ matches $\lambda_{\min}(\Sigma_n) > \lambda > 0$ in Corollary 2.3 and establishes Proposition 4.1(a)–(b); see `Papers.arxiv_2402_14764.imbensRosenbaumCLT_of_fourth_moment` and `Papers.arxiv_2402_14764.imbensRosenbaumCLT_of_max_bound` (`Papers/arxiv_2402_14764/ImbensRosenbaumIV.lean`).

## Source & Attribution

- **Title**: *A Combinatorial Central Limit Theorem for Stratified Randomization*
- **Author(s)**: Purevdorj Tuvaandorj (York University)
- **Copyright**: Copyright © 2024 Purevdorj Tuvaandorj (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2402.14764](https://arxiv.org/abs/2402.14764) (`arXiv:2402.14764v2`, 2024-02-22); arXiv `math.ST` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided "as-is" and without warranties of any kind, as set forth in Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of the `CC BY 4.0` legal code ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2402_14764.lean` and `Papers/arxiv_2402_14764/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holders is implied.

## Scope

All theorems in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero open-conjecture hypotheses:

- Every theoretical definition, lemma, proposition, theorem, remark, and corollary in Sections 2–4 and Appendices A–E of `arXiv:2402.14764v2` is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
  - 1D standard normal law `ProbabilityTheory.gaussianReal 0 1` (`Mathlib.Probability.Distributions.Gaussian.Real`),
  - Multivariate normal law `ProbabilityTheory.multivariateGaussian 0 1` on `EuclideanSpace ℝ (Fin k)` (`Mathlib.Probability.Distributions.Gaussian.Multivariate`),
  - Chi-squared distribution `TauCeti.Probability.chiSquaredMeasure k` (`TauCeti.Probability.Distributions.ChiSquared.Basic`),
  - Weak convergence in distribution `MeasureTheory.TendstoInDistribution` (`Mathlib.MeasureTheory.Function.ConvergenceInDistribution`) and Lévy–Polya / Cramér–Wold / Wald–Wilks bridges (`PaperLib.Probability.CentralLimitTheorem.{PolyaSlutsky,MultivariateDelta}`, `PaperLib.Statistics.Asymptotic.WaldWilks.Basic`),
  - Finite permutation groups `Equiv.Perm (Fin m)` and uniform measures `ProbabilityTheory.uniformOn` (`TauCeti.Probability.Distributions.Uniform.Finite`),
  - Standard normal quantile `(ProbabilityTheory.gaussianReal 0 1).quantile` (`TauCeti.Probability.Quantile`).
- Section 4.2 (`SRCCLT.tex`, lines 402–440) also reports a Monte Carlo simulation experiment and numerical rejection-rate table (`Table 1`); as an empirical simulation study rather than a mathematical theorem, Table 1 is outside the formalization scope.
- Three minor statement discrepancies in `arXiv:2402.14764v2` (in Corollary 2.3(a), Remark 4.2(2) / Proposition 4.3(a), and Proposition 4.1) are documented in `## Formalization Notes` alongside compiling counterexamples and the amended statements.

## Paper-to-Lean Mapping

| Paper section (`SRCCLT.tex`) | Mathematical content | Module & main Lean declarations |
|:--- |:--- |:--- |
| Section 2, Remark 2.2(3), and Appendix A Step 1 (Figure 1) | Stratified permutations $\mathbb{S}_n$, uniform law $\mathcal{U}(\mathbb{S}_n)$, cardinality $|\mathbb{S}_n| = \prod_{s=1}^S n_s!$ and Remark 2.2(3) bounds, Bolthausen–Schneller quadruple perturbations $\tau_{\mathbb{I}_s}, \pi^\dagger, \pi^*$ | `Papers/arxiv_2402_14764/StratifiedPermutation.lean`: `StratifiedPerm`, `uniformStratifiedPermMeasure`, `card_stratifiedPerm`, `two_mul_le_sum_of_two_le`, `sum_le_two_mul_sum_sub`, `sum_sub_le_card_stratifiedPerm`, `IsCenteredStratifiedArray`, `stratifiedArrayVar`, `stratifiedPermStat`, `stratifiedLindebergSum`, `bolthausenTau`, `bolthausenDagger`, `bolthausenStar`, `sum_couplingWeight_bolthausenDagger`, `sum_couplingWeight_bolthausenStar` |
| Appendix A, Eqs. (A.1)–(A.3) | 1D normal Stein equation $f'(x) - x f(x) = h(x) - \mathbb{E}[h(Z)]$, derivative & Lipschitz bounds, Stein convergence characterization | `Papers/arxiv_2402_14764/SteinMethod.lean`: `standardNormalCdf`, `steinSolution`, `hasDerivAt_steinSolution`, `deriv_steinSolution_sub_mul`, `abs_steinSolution_le`, `abs_deriv_steinSolution_le`, `lipschitzWith_deriv_steinSolution`, `tendsto_measureReal_Iic_standardNormal_of_stein`, `tendstoInDistribution_of_stein` |
| Appendix A Step 2, Eqs. (A.8)–(A.34); Remark 2.2(2) | Quantitative finite-sample Stein coupling bound $|\mathbb{E}_\pi[g'(T^\pi) - T^\pi g(T^\pi)]| \le 384 M_0 L_n(\varepsilon) + 56 L_1 \varepsilon$ | `Papers/arxiv_2402_14764/SteinCoupling.lean`: `coupledExpectation`, `steinCouplingA1`, `steinCouplingA2`, `steinCouplingA3`, `stein_coupling_identity_E_T_g`, `stein_coupling_A1_eq_zero`, `stein_coupling_A2_eq`, `stein_coupling_bound` |
| Section 2, Theorem 2.1, Remarks 2.2(1)–(6) | Combinatorial CLT for stratified randomization, Motoo $S = 1$ specialization, Lyapunov condition, in-probability CLT via subsequencing, bilinear product arrays | `Papers/arxiv_2402_14764/CombinatorialCLT.lean`: `combinatorialCLT_conditional`, `combinatorialCLT_cdf_conditional`, `combinatorialCLT_ae`, `motoo_single_stratum_clt`, `card_stratifiedPerm_tendsto_atTop`, `stratifiedLindebergSum_le_lyapunov`, `combinatorialCLT_of_lyapunov`, `combinatorialCLT_inMeasure`, `bilinearProductArray`, `stratifiedArrayVar_bilinearProductArray`, `stratifiedLindebergSum_bilinearProductArray_le` |
| Section 2, Corollary 2.3, and Appendix B | Multivariate bilinear CLT under fourth-moment and uniform maximum bounds | `Papers/arxiv_2402_14764/CombinatorialCLT.lean`: `vectorBilinearStat`, `vectorBilinearCov`, `vectorBilinearCLT_of_fourth_moment`, `vectorBilinearCLT_of_max_bound` |
| Section 3, Remark 3.1, and Appendix C | Without-replacement stratified sampling, Madow–Sen bilinear encoding, exact variance identity $\sigma_n^2 = v^2$, Bickel / Liu–Yang Lindeberg domination and finite-population CLT | `Papers/arxiv_2402_14764/FinitePopulationCLT.lean`: `stratumWeight`, `stratumMean`, `stratumVar`, `popMean`, `popWeightedVar`, `sampleIndicator`, `card_realize_sampleIndicator`, `madowArray`, `sum_madowArray_eq_sub_popMean`, `stratifiedArrayVar_madowArray`, `liuYangLindebergSum`, `stratifiedLindebergSum_madowArray_le`, `tendsto_measureReal_Iic_standardizedSampleMean`, `finitePopulationCLT` |
| Section 4.1, Proposition 4.1, Remark 4.2(1), and Appendix D | Imbens–Rosenbaum (2005) IV statistic $T$, exact randomization mean and variance with size-one strata (Eqs. (4.1)–(4.3)), active strata reduction, null asymptotic normality | `Papers/arxiv_2402_14764/ImbensRosenbaumIV.lean`: `tendstoInDistribution_stratifiedPermStat_of_lindeberg`, `tendstoInDistribution_stratifiedPermStat_of_lyapunov`, `imbensRosenbaumStat`, `imbensRosenbaumMean`, `imbensRosenbaumVar`, `integral_imbensRosenbaumStat`, `integral_imbensRosenbaumStat_sub_mean_sq`, `activeStrataIdx`, `imbensRosenbaumCLT_of_fourth_moment`, `imbensRosenbaumCLT_of_max_bound` |
| Section 4.1, Remark 4.2(2), Eq. (4.4) | Riemann-sum moment bounds for monotone/antitone scores, Wilcoxon & normal score integrals | `Papers/arxiv_2402_14764/RankScores.lean`: `riemann_sum_rpow_abs_le_intervalIntegral_of_monotoneOn`, `riemann_sum_le_intervalIntegral_of_monotone`, `riemann_sum_le_intervalIntegral_of_antitone`, `integral_abs_rpow_three_Icc`, `wilcoxon_score_moment_bound`, `integral_abs_normalQuantile_rpow_four`, `normal_score_moment_bound` |
| Section 4.2, Eq. (4.10), and van der Vaart Lemma 13.1 | Uniform distribution of continuous within-stratum ranks, two-unit stratum variance inflation | `Papers/arxiv_2402_14764/RankScores.lean`: `rankOf`, `rankPerm`, `map_rankPerm_eq_uniformOn`, `map_rankPermStrata_eq_uniformStratifiedPermMeasure`, `two_unit_stratum_normal_score_var_lt_one` |
| Section 4.2, Proposition 4.3, Eqs. (4.6)–(4.9), and Appendix E | Modified Andrews–Marmer rank-based Anderson–Rubin statistic $B_n^* = n A_n' \Omega_n^{*-1} A_n$, whitened Gaussian CLT and $\chi^2_k$ null limit | `Papers/arxiv_2402_14764/AndrewsMarmerIV.lean`: `discreteScore`, `andrewsMarmerLinearStat`, `andrewsMarmerCov`, `andrewsMarmerModCov`, `andrewsMarmerModStat`, `andrewsMarmer_whitened_clt`, `andrewsMarmerModStat_tendstoInDistribution_chiSquared` |
| Corollary 2.3(a), Remark 4.2(2), Proposition 4.3(a), Proposition 4.1 | Counterexamples for source statement discrepancies | `Papers/arxiv_2402_14764/Errata.lean`: `exists_unbounded_fifth_moment_counterexample`, `exists_spikeScore_integral_counterexample`, `exists_unscaled_variance_counterexample` |

## Building & Verifying

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2402_14764
```
