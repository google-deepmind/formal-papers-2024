# Formalization of Complexity Analysis of the First-order Algorithms for Convex Optimization

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chenyi Li, Ziyu Wang, Wanyi He, Yuxuan Wu, Shengyang Xu, and Zaiwen Wen,
*"Formalization of Complexity Analysis of the First-order Algorithms for Convex Optimization"*
(`arXiv:2403.11437v3`, compiled source `sn-article.tex`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Chenyi Li, Ziyu Wang,
Wanyi He, Yuxuan Wu, Shengyang Xu, and Zaiwen Wen, *"Formalization of Complexity Analysis of the
First-order Algorithms for Convex Optimization"* (`arXiv:2403.11437v3`, compiled source
`sn-article.tex`).

1. **Subset convexity omitted in the prose descent lemma (`sn-article.tex`, Section 6, Lemma 1,
   lines 500–503, `arXiv:2403.11437v3`)**
   - *Source statement*: Lemma 1 states that if $f$ is $l$-Lipschitz smooth on a set $s$, then
     $f(y) \le f(x) + \nabla f(x)^\top (y - x) + \frac{l}{2}\|y - x\|^2$ for all $x, y \in s$,
     without assuming $s$ is convex (whereas the accompanying code listing
     `lipschitz_continuous_upper_bound` on lines 506–507 restricts to $s = E$). On nonconvex subsets
     $s$, the segment $[x, y]$ need not lie in $s$ and the inequality can fail (for example, on
     $s = \{0, 1\} \subseteq \mathbb{R}$ with $f(0) = 0$, $f(1) = 1$, $f'(0) = 0$, $f'(1) = 0$ on
     neighborhoods of $0$ and $1$, $f'$ is $0$-Lipschitz on $s$ while $f(1) = 1 > 0$).
   - *Formalization*: `Papers.arxiv_2403_11437.lipschitzOnWith_upper_bound` (`ConvexSmooth.lean`)
     includes `(hs : Convex ℝ s)`, while `lipschitz_continuous_upper_bound` and
     `lipschitz_continuous_upper_bound_gradient` state the global $s = \mathrm{univ}$ version.

2. **Denominator positivity `0 < m + l` omitted in divided strong-convexity–smoothness
   interpolation (`sn-article.tex`, Section 6, Lemma 2, lines 548–550, `arXiv:2403.11437v3`)**
   - *Source statement*: In Section 5.2, `StrongConvexOn` is defined for arbitrary real modulus
     `m : ℝ` (without requiring `0 ≤ m`), and Lemma 2 divides by `m + l` assuming only
     `hl : l > (0 : ℝ)`. When `m + l < 0` (e.g., `m = -2`, `l = 1`), dividing the underlying
     product inequality by `m + l < 0` reverses the inequality sign.
   - *Counterexample*: `Papers.arxiv_2403_11437.strong_convex_lipschitz_smooth_neg_modulus_counterexample`
     (`ConvexSmooth.lean`) exhibits `f = 0`, `f' = 0` on `EuclideanSpace ℝ (Fin 2)` with `m = -2`,
     `l = 1 > 0`, `x = (1, 0)`, and `y = 0`, satisfying every hypothesis of line 549 while the
     divided inequality evaluates to `2 ≤ 0` (`False`).
   - *Formalization*: `strong_convex_lipschitz_smooth_mul` proves the division-free inequality
     for all `m : ℝ` and `l : ℝ≥0`, `strong_convex_lipschitz_smooth_of_add_pos` divides under
     `0 < m + (l : ℝ)`, and `strong_convex_lipschitz_smooth` divides under `0 ≤ m` and `0 < l`.

3. **Duplicate `initial` field in `GD_fixed_stepsize` (`sn-article.tex`, Section 8.1, lines 637 and
   641, `arXiv:2403.11437v3`)**
   - *Source statement*: The printed class definition `GD_fixed_stepsize` lists `(initial : x 0 = x0)`
     twice (on line 637 and again on line 641).
   - *Formalization*: `Papers.arxiv_2403_11437.GDFixedStepsize` (`GradientSubgradient.lean`)
     retains a single `initial : x 0 = x₀` field.

4. **Iterate convergence to an arbitrary minimizer `x*` under non-unique minimizers
   (`sn-article.tex`, Section 8.2, Theorem 8 `\label{thm: subgradient method}`, lines 716–722,
   `arXiv:2403.11437v3`)**
   - *Source statement*: The prose statement of Theorem 8 claims that under Assumption 1 and positive stepsizes satisfying $a_k \to 0$ and
     $\sum_{k=0}^\infty a_k = +\infty$, the iterate sequence $\{x^k\}$ converges to the optimal
     solution $x^*$, whereas the Lean listing `subgradient_method_diminishing_step_size` (lines
     753–757) proves convergence of the best objective value $\min_{0 \le i \le k} f(x^i) \to f(x^*)$.
     When $\arg\min f$ contains more than one point, iterates need not converge to a designated
     minimizer $x^*$.
   - *Counterexample*: `Papers.arxiv_2403_11437.erratum_subgradient_not_tendsto_minimizer`
     (`GradientSubgradient.lean`) constructs $f(x) = |x_0|$ on `EuclideanSpace ℝ (Fin 2)` with
     minimizer $x^* = 0$, initial iterate $x_0 = (1, 1) \notin \arg\min f$, Lipschitz constant
     $G = 1 > 0$, subgradient selection $g(z) = (\mathrm{sign}_+(z_0), 0)$, and stepsizes
     $a_k = 1 / (k + 1)$, satisfying all hypotheses of Assumption 1 and Theorem 8 while
     $(x_k)_1 = 1$ and $\|x_k - x^*\| \ge 1$ for every $k \in \mathbb{N}$.
   - *Formalization*: `subgradient_method_diminishing_step_size` proves best-value convergence to
     `f xm` for any global minimizer `xm`, and `subgradient_method_tendsto_of_unique_min` proves
     full iterate convergence `Tendsto alg.x atTop (𝓝 xm)` on `[ProperSpace E]` when `xm` is the
     unique global minimizer of `f`.

5. **Typographical identifier truncations and fixed step-size constant `2 L` vs `2 / t` in
   composite convergence listings (`sn-article.tex`, Section 8.3 line 802 and Section 8.4 lines
   815–825 and 841–849, `arXiv:2403.11437v3`)**
   - *Source statement*:
     - In `proximal_gradient_method_converge` (line 802), `‖ x₀ - alg.x ‖ ^ 2` truncates `alg.xm`
       (`alg.x : ℕ → E`), whereas Theorem 9 (line 795) writes $\|x^0 - x^*\|^2$.
     - In `Nesterov_first_fix_stepsize_converge` (line 825), `alg.xm` appears in place of the
       theorem parameter `xm` (`Nesterov_first` has no `xm` field).
     - In Theorems 10 and 11 (lines 815–819 and 841–845), the prose allows arbitrary fixed step
       size $t \in (0, 1 / L]$, whereas the displayed right-hand side $2L / (k + 1)^2 \|x^0 - x^*\|^2$
       specializes to $t = 1 / L$ (matching `teq : ∀ n, t n = 1 / l` in the Lean classes on lines
       811 and 834).
   - *Counterexample*: `Papers.arxiv_2403_11437.nesterov_small_stepsize_counterexample`
     (`ProximalNesterov.lean`) exhibits $f(x) = \frac{1}{2}\|x\|^2$ ($L = 1$), $h = 0$,
     $x_0 = (2, 0)$, $x^* = 0$, and $t = 1 / 10 \in (0, 1]$, where at $k = 1$ (`x 2 = (1.62, 0)`),
     $f(x_2) = 1.3122 > 8 / 9 = \frac{2L}{(1 + 2)^2}\|x_0 - x^*\|^2$, whereas the general
     fixed-step bound $\frac{2}{t(k + 2)^2}\|x_0 - x^*\|^2 = \frac{80}{9}$ holds.
   - *Formalization*: `proximal_gradient_method_converge` uses `alg.xm`;
     `nesterov_first_fix_stepsize_converge` and `nesterov_second_fix_stepsize_converge` establish
     the `2 * l / (k + 2) ^ 2` rate for `t n = 1 / l`, while
     `nesterov_first_const_stepsize_converge` and `nesterov_second_const_stepsize_converge`
     establish the general `2 / (t * (k + 2) ^ 2)` rate for any constant `t ∈ (0, 1 / l]`.

6. **Class identifier mismatch `LASSO_prox` vs `LASSO` and `k = 0` evaluation in `LASSO_converge`
   (`sn-article.tex`, Section 8.5, lines 858, 874, 879–880, `arXiv:2403.11437v3`)**
   - *Source statement*: The Lasso algorithm class is declared as `LASSO_prox` on line 858 and
     referred to as `LASSO` on lines 874 and 879. Furthermore, `LASSO_converge` (line 880)
     quantifies over `∀ k` (`k : ℕ`), where at `k = 0` the right-hand side
     `alg.L / (2 * k) * ‖ x₀ - alg.xm ‖ ^ 2` evaluates to `0` by totalized division by zero,
     asserting $(f + h)(x_0) \le (f + h)(x^*)$ even when $x_0$ is not a global minimizer.
   - *Counterexample*: `Papers.arxiv_2403_11437.erratum_lasso_converge_zero_counterexample`
     (`Lasso.lean`) exhibits a 1D Lasso instance ($A = [[1]]$, $b = (2)$, $\mu = 1$, $x_0 = (0)$,
     $x^* = (1)$) where $(f + h)(x_0) - (f + h)(x^*) = 1 > 0 = \frac{L}{2 \cdot 0}\|x_0 - x^*\|^2$.
   - *Formalization*: `Papers.arxiv_2403_11437.LassoProx` and
     `Papers.arxiv_2403_11437.instProximalGradientMethodOfLassoProx` use consistent naming,
     `lasso_converge` states the `O(1 / k)` bound for `k : ℕ+`, and `lasso_converge_succ` states
     the corresponding bound at `x (k + 1)` for `k : ℕ`.

## Source & Attribution

- **Title**: *Formalization of Complexity Analysis of the First-order Algorithms for Convex Optimization*
- **Author(s)**: Chenyi Li, Ziyu Wang, Wanyi He, Yuxuan Wu, Shengyang Xu, Zaiwen Wen
- **Copyright**: Copyright © 2024 Chenyi Li, Ziyu Wang, Wanyi He, Yuxuan Wu, Shengyang Xu, Zaiwen Wen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.11437 (`arXiv:2403.11437v3`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algorithmic typeclasses, canonical constructors, convergence theorems, and
counterexamples are formalized inside `namespace Papers.arxiv_2403_11437` and verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
custom axioms.

- General convex, strongly convex, Lipschitz smooth, subgradient, proximal, gradient descent,
  subgradient descent, proximal gradient, and Nesterov acceleration results are proved on arbitrary
  real normed or Hilbert spaces (removing unnecessary finite-dimensionality / `[ProperSpace E]`
  hypotheses where the proof holds in general Hilbert spaces, while retaining `[ProperSpace E]`
  where compactness of closed bounded sets is genuinely required).
- The Lasso application (`Lasso.lean`) is formalized on `EuclideanSpace ℝ (Fin n)` with matrix
  operator-norm Lipschitz constant `‖Aᵀ * A‖₊` and coordinatewise soft-thresholding updates.
- Six statement discrepancies in `sn-article.tex` (`arXiv:2403.11437v3`) are documented with
  compiling counterexamples and amended theorems in `## Formalization Notes`.
- Figure 1 (`blueprint.pdf`, referenced at `sn-article.tex:203`) is an illustrative dependency
  graph omitted from the arXiv source archive and contains no mathematical statements.

## Module Structure

| Module | Source sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2403_11437.lean` | All | Public root umbrella re-exporting all five paper modules |
| `Papers/arxiv_2403_11437/ConvexSmooth.lean` | Sections 5.1, 5.2, 6 | Differentiable convex & `m`-strongly convex `TFAE` characterizations (`fderiv` and `gradient`), quadratic descent lemma, Baillon–Haddad cocoercivity equivalences, and strong-convexity–smoothness interpolation |
| `Papers/arxiv_2403_11437/SubgradientProximal.lean` | Sections 2.1, 3.1, 4.1, 4.2, 7 | Limit-quotient characterizations of `HasFDerivAt` and `HasGradientAt`, subgradients and `subderivAt`, geometric Hahn–Banach interior nonemptiness, smooth singleton subdifferential, Moreau–Rockafellar sum rule, proximal operator `proxProp`/`proxSet`/`proxPoint`, compactness/uniqueness, and `prox_iff_subderiv` |
| `Papers/arxiv_2403_11437/GradientSubgradient.lean` | Sections 2.2, 8.1, 8.2 | `GradientDescent`, `GDFixedStepsize`, `O(1 / k)` convex and linear strongly convex convergence rates, `SubgradientMethod`, `O(1 / √k)` telescoping bounds, diminishing-stepsize objective convergence, non-unique-minimizer iterate counterexample, and unique-minimizer iterate convergence |
| `Papers/arxiv_2403_11437/ProximalNesterov.lean` | Sections 2.2, 8.3, 8.4 | Three-point proximal-gradient inequalities, `ProximalGradientMethod` (`ISTA`) `O(1 / k)` convergence, and first (`NesterovFirstGeneral`, `NesterovFirst`) and second (`NesterovSecondGeneral`, `NesterovSecond`) Nesterov acceleration `O(1 / k^2)` convergence |
| `Papers/arxiv_2403_11437/Lasso.lean` | Section 8.5 | `\ell_1` norm, scalar and vector soft-thresholding proximal optimality, least-squares gradient and spectral Lipschitz modulus `‖Aᵀ * A‖₊`, `LassoProx`, `ProximalGradientMethod` instance, `O(1 / k)` convergence rate, and `k = 0` boundary counterexample |

## Key Formalized Results

- **Section 4 (`SubgradientProximal.lean`)**: `hasGradientAt_iff_riesz`,
  `subderivWithinAt_nonempty`, `subderivWithinAt_nonempty_of_finiteDimensional`,
  `subderivWithinAt_eq_gradient`, `subderivAt_add` (Theorem 1),
  `subderivAt_add_of_finiteDimensional`.
- **Section 5 (`ConvexSmooth.lean`)**: `convexOn_fderiv_tfae`, `convexOn_gradient_tfae`
  (Theorem 2), `strongConvexOn_fderiv_tfae`, `strongConvexOn_gradient_tfae` (Theorem 3).
- **Section 6 (`ConvexSmooth.lean`)**: `lipschitzOnWith_upper_bound`,
  `lipschitz_continuous_upper_bound`, `lipschitz_continuous_upper_bound_gradient` (Lemma 1),
  `lower_iff_lipschitz`, `lipschitz_iff_lnorm_sub_convex`, `convex_lipschitz_smooth_tfae`
  (Theorem 4), `strong_convex_lipschitz_smooth_mul`,
  `strong_convex_lipschitz_smooth_of_add_pos`, `strong_convex_lipschitz_smooth` (Lemma 2).
- **Section 7 (`SubgradientProximal.lean`)**: `proxSet_compact_of_lowersemi`,
  `proxSet_compact_of_convex`, `prox_unique_of_convex`, `existsUnique_proxProp_of_convex`
  (Theorem 5), `prox_iff_subderiv`, `prox_smul_iff_subderiv` (Theorem 6).
- **Section 8.1 (`GradientSubgradient.lean`)**: `GradientDescent`, `GDFixedStepsize`,
  `instGradientDescentOfFixedStepsize`, `gradient_method_fix_stepsize`,
  `gradient_method_strong_convex_fix_stepsize` (Theorem 7).
- **Section 8.2 (`GradientSubgradient.lean`)**: `SubgradientMethod`,
  `subgradient_method_converge`, `subgradient_method_converge_div`,
  `subgradient_method_diminishing_step_size` (Theorem 8),
  `subgradient_method_tendsto_of_unique_min`.
- **Section 8.3 (`ProximalNesterov.lean`)**: `proximal_gradient_three_point`,
  `ProximalGradientMethod`, `proximal_gradient_method_converge`,
  `proximal_gradient_method_converge_succ` (Theorem 9).
- **Section 8.4 (`ProximalNesterov.lean`)**: `NesterovFirstGeneral`, `NesterovFirst`,
  `nesterov_first_general_converge`, `nesterov_first_const_stepsize_converge`,
  `nesterov_first_fix_stepsize_converge` (Theorem 10), `NesterovSecondGeneral`, `NesterovSecond`,
  `nesterov_second_general_converge`, `nesterov_second_const_stepsize_converge`,
  `nesterov_second_fix_stepsize_converge` (Theorem 11).
- **Section 8.5 (`Lasso.lean`)**: `LassoProx`, `lassoProxOfMinimizer`,
  `instProximalGradientMethodOfLassoProx`, `lasso_converge`, `lasso_converge_succ`.

## Related formalizations

- **Companion Lean/Rocq/Coq formalization (Chenyi Li, Ziyu Wang, Wanyi He et al.)** ([https://chenyili0818.github.io/optlib-blueprint/dep_graph_document.html](https://chenyili0818.github.io/optlib-blueprint/dep_graph_document.html)) — Original Lean/Rocq/Coq formalization referenced in arXiv:2403.11437; this Lean 4 package is an independent AI-generated formalization from the paper.
