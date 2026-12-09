# On the Continuum Limit of the Follow-the-Leader Model and Its Stability (`arxiv-2403.11526`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the continuum limit of the Follow-the-Leader model and its stability*
by Fabio Ancona, Mohamed Bentaibi, and Francesco Rossi (`arXiv:2403.11526v1`; *Discrete and
Continuous Dynamical Systems*, 2025).

## Formalization Notes

All theorems, propositions, lemmas, definitions, and analytical remarks of Fabio Ancona, Mohamed
Bentaibi, and Francesco Rossi, *On the continuum limit of the Follow-the-Leader model and its
stability* (`arXiv:2403.11526v1`, DOI `10.3934/dcds.2024132`) are formalized and proved in
`Papers/arxiv_2403_11526/*.lean`. During formalization, several minor domain, indexing, and
boundary-hypothesis discrepancies in intermediate or literal TeX formulas were identified; each is
accompanied by both a compiling counterexample to the literal boundary case and the sharp repaired
statement used downstream.

---

### 1. Codomain Typo in Velocity Assumption `(V2)` (`main.tex:275-277`)

- **Paper statement (`main.tex:268-277`, Assumptions `(V1)`–`(V2)`)**:
  `(V1)` assumes `v \in \mathrm{Lip}([0, \rho_{\max}])` with `\rho_{\max} := 1`, `v(\rho_{\max}) = 0`,
  and `v'(\rho) \le c < 0` for a.e. `\rho`. Assumption `(V2)` then writes:
  `the map [0, +\infty) \ni \rho \mapsto \rho v'(\rho) \in [0, +\infty) is non-increasing.`
- **Discrepancy & formal counterexample**:
  Under `(V1)`, `v'(\rho) \le c < 0` almost everywhere on `[0, 1]`, so for positive `\rho` one has
  `\rho v'(\rho) < 0`, which cannot take values in `[0, +\infty)`. This incompatibility is proved in
  `Papers.arxiv_2403_11526.not_isLiteralVelocityV2_of_isVelocityV1` (`Defs.lean`), using the
  literal predicate `Papers.arxiv_2403_11526.IsLiteralVelocityV2`.
- **Formalized statement**:
  `Papers.arxiv_2403_11526.IsVelocityV2` (`Defs.lean`) drops the contradictory `[0, +\infty)`
  codomain requirement and restricts the domain of the non-increasing a.e. representative `g` of
  `\rho \mapsto \rho v'(\rho)` to `[0, 1]` (matching `(V1)`, where `v` is only constrained on
  `[0, \rho_{\max}] = [0, 1]`), which suffices to imply strict concavity of the LWR flux
  `f(\rho) = \rho v(\rho)` on `[0, 1]` (`Papers.arxiv_2403_11526.strictConcaveOn_lwrFlux`).

---

### 2. Strict Positivity `t > 0` in the Discrete Oleinik Estimate (`main.tex:1011`)

- **Paper statement (`main.tex:1011`, Lemma 2.7)**:
  States the discrete Oleinik decay bound `(v(\rho_{i+1}^N(t)) - v(\rho_i^N(t))) / (x_{i+1}^N(t) - x_i^N(t)) \le 1 / t`
  with quantification over `t \ge 0` (at `t = 0`, real division `r / 0 = 0` in Lean makes `1 / 0 = 0`,
  whereas the paper's proof divides by `t > 0` after solving a Bernoulli-type differential inequality).
- **Discrepancy & formal counterexample**:
  At `t = 0`, an initial configuration with `\rho_0^N(0) > \rho_1^N(0)` has
  `v(\rho_1^N(0)) - v(\rho_0^N(0)) > 0`, violating `E_0(0) \le 0` (and failing any uniform finite
  bound independent of initial gaps at `t = 0`). Formalized in
  `Papers.arxiv_2403_11526.not_discreteOleinik_at_zero` (`OleinikTV.lean`).
- **Formalized statement**:
  Proved in multiplication form `(t * E_i(t) \le 1)` for all `t \ge 0` in
  `Papers.arxiv_2403_11526.discreteOleinik_mul_le_one`, and in division form `E_i(t) \le 1 / t`
  for all `t > 0` in `Papers.arxiv_2403_11526.discreteOleinik_le_one_div` and
  `Papers.arxiv_2403_11526.discreteOleinik_last_le_one_div` (`OleinikTV.lean`).

---

### 3. Endpoint Domains for Discrete Pseudo-Inverse & Pullback Identities (`main.tex:1258`, `main.tex:1268`)

- **Paper statement (`main.tex:1258`, `main.tex:1263`, `main.tex:1268`, Section 3.1, Eqs. (3.9)–(3.10))**:
  States the piecewise-linear formula for `X_{\rho^{E,N}}(t, z)` and pushforward identity
  `\rho^{L,N}(t, z) = \rho^{E,N}(t, X_{\rho^{E,N}}(t, z))` on `z \in [0, 1]`, and states the
  pullback identity `\rho^{L,N}(t, F_{\rho^{E,N}}(t, x)) = \rho^{E,N}(t, x)` for all `x \in \mathbb{R}`.
- **Discrepancy & formal counterexample**:
  1. Under Definition 3.5 (`main.tex:1208`, `X_\mu(z) = \inf \{x \in \mathbb{R} : F_\mu(x) \ge z\}`),
     at `z = 0` the set `\{x : F_\mu(x) \ge 0\}` is all of `\mathbb{R}` rather than `[x_0^N(t), \infty)`,
     so the piecewise formula holds on `z \in (0, 1]` (a Lebesgue-null difference at `\{0\}` that leaves
     all `L^1([0, 1])` norms and Wasserstein integrals unchanged).
  2. For every `x < x_0^N(t)`, `F_{\rho^{E,N}}(t, x) = 0 \in [0, 1/N)`, so
     `\rho^{L,N}(t, F_{\rho^{E,N}}(t, x)) = \rho_0^N(t) > 0`, whereas `\rho^{E,N}(t, x) = 0`.
     Formalized in `Papers.arxiv_2403_11526.not_lagrangianDensity_comp_cumulDist_eulerianMeasure_lt`
     (`EulerianStatic.lean`).
- **Formalized statement**:
  Proved on `z \in (0, 1]` in `Papers.arxiv_2403_11526.pseudoInverse_eulerianMeasure_eq`,
  `Papers.arxiv_2403_11526.eulerianDensity_comp_pseudoInverse_eulerianMeasure`, and
  `Papers.arxiv_2403_11526.invEulerianDensity_comp_pseudoInverse_eulerianMeasure`, and on
  `x \ge x_0^N(t)` in `Papers.arxiv_2403_11526.lagrangianDensity_comp_cumulDist_eulerianMeasure_of_le`
  and `Papers.arxiv_2403_11526.invLagrangianDensity_comp_cumulDist_eulerianMeasure_of_le`, with the
  exact `L^1`/`L^2` change-of-variables identity proved unconditionally in
  `Papers.arxiv_2403_11526.setIntegral_lagrangianDensity_eq_integral_sq` (`EulerianStatic.lean`).

---

### 4. Non-Closedness / Non-Convexity of `K_T` for Topological Support (`main.tex:1507`)

- **Paper statement (`main.tex:1507`, Proposition 3.7(ii))**:
  For an arbitrary bounded set `K \subset \mathbb{R}` containing all initial positions `x_i^N(0)`,
  defines `K_T := K + [0, T v_{\max}]` and asserts `\mathrm{supp}(\rho^{E,N}(t, \cdot)) \subset K_T`.
- **Discrepancy & formal counterexample**:
  Because `K` in Definition 1.1 (`main.tex:337`) is only assumed bounded (neither closed nor an
  interval), `K_T = K + [0, T v_{\max}]` need not be convex or closed; meanwhile `\rho^{E,N}(t, \cdot)`
  is strictly positive on the entire spanning interval `[x_0^N(t), x_N^N(t)]`, whose interior can lie
  outside a disconnected set `K_T` (for example `K = \{0, 1\}` or `K = [-1, 0] \cup [2, 3]` at `T = 0`).
  Formalized both for static configurations in
  `Papers.arxiv_2403_11526.not_tsupport_eulerianDensity_subset_supportSetKT_two_point`
  (`EulerianCompactness.lean`) and for genuine Follow-the-Leader solutions in
  `Papers.arxiv_2403_11526.not_tsupport_eulerianDensity_subset_supportSetKT_isFtLSolution`
  (`LimitMeasures.lean`).
- **Formalized statement**:
  Vehicle trajectories satisfy `x_i^N(t) \in K_T` (`Papers.arxiv_2403_11526.HasUniformBoundedInitialSupport.mem_supportSetKT`)
  and `\mathrm{supp}(\rho^{D,N}(t)) \subset K_T` (`Papers.arxiv_2403_11526.HasUniformBoundedInitialSupport.support_empiricalMeasure_subset_supportSetKT`),
  while the topological supports of `\rho^{E,N}(t, \cdot)` and `y^{E,N}(t, \cdot)` are contained in
  the convex hull `\mathrm{conv}(K_T) \subseteq [\inf \overline{K}, \sup \overline{K} + T v_{\max}]`
  (`Papers.arxiv_2403_11526.HasUniformBoundedInitialSupport.supports_subset`, `EulerianCompactness.lean`).

---

### 5. Subsequence Indexing `1 / (k + 1)` vs `1 / k` in Theorem 1.2(ii) (`main.tex:550`)

- **Paper statement (`main.tex:550`, Theorem 1.2(ii), Eq. (1.12))**:
  Indexes sequences over `\mathbb{N}` starting at `1` so that uniform convergence away from `t = 0`
  is written on `[1/k, T]`.
- **Formalization note**:
  Since Lean's `ℕ` starts at `0`, the expanding compact time intervals `(0, T] = \bigcup_{k \in \mathbb{N}} [1/(k+1), T]`
  are indexed by `1 / ((k : ℝ) + 1)` in `Papers.arxiv_2403_11526.discrete_eulerian_stability_subseq_of_isVelocityV2`
  and `Papers.arxiv_2403_11526.discrete_eulerian_stability` (`Stability.lean`), alongside the
  explicit `\delta > 0` quantitative uniform estimate on `[\delta, T]` in
  `Papers.arxiv_2403_11526.discrete_eulerian_stability_delta_of_isVelocityV2`.

---

### 6. Proof-Internal Refinements Preserving Original Theorem Statements

- **Proposition 3.8(i)–(ii) (`main.tex:1535`, `EulerianCompactness.lean`)**:
  Instead of appealing informally to a chain rule `\mathrm{TV}(X_{\rho^{E,N}}(t))` on discontinuous
  step functions, `EulerianCompactness.lean` proves Helly-type `L^1_{\mathrm{loc}}` compactness of
  `X_{\rho^{E,N}}`, `X_{\rho^{D,N}}`, `F_{\rho^{E,N}}`, and `F_{\rho^{D,N}}` directly from spatial
  monotonicity, uniform range bounds, and uniform `L^1`-in-space Lipschitz continuity in time
  (`Papers.arxiv_2403_11526.exists_subseq_tendsto_pseudoInverse_and_cumulDist`).
- **Theorem 4.2 (`main.tex:1709`, `DiscreteEntropyLimit.lean`, `EntropyPassage.lean`)**:
  `Papers.arxiv_2403_11526.isLWREntropySolution_of_weak_and_interiorEntropy` specializes the
  Chen–Rascle–Panov strong-trace theorem (`Papers.arxiv_2403_11526.Prerequisites.Analysis.PDE.ChenRascleEntropy`) to the LWR flux
  `lwrFlux v` under `(V1)` and `(V2)` (which imply strict concavity and hence genuine nonlinearity on
  `[0, 1]`), dropping the unused compact-support assumption on `\bar{\rho}`. Moreover, the `(H1)`
  branch of Theorem 1.1 (`Papers.arxiv_2403_11526.isLWREntropySolution_of_init_tv_bdd_limit`)
  establishes the boundary Kružkov entropy inequality directly at `t = 0` via Helly selection and
  discrete BV contraction, without requiring `(V2)` or invoking Theorem 4.2.
- **Proposition 4.6(ii) (`main.tex:2641`, `ModifiedAtomization.lean`)**:
  The strict lower bound `\|\tilde{\rho}^{E,N}(0) - \rho^{E,N}(0)\|_{L^1(\mathbb{R})} \ge (N - 1)/(4 N) > 1/8`
  holds for `N \ge 3` (`N > 2`, as noted at `main.tex:2641`), proved in
  `Papers.arxiv_2403_11526.l1_modifiedDfr_sub_dfr_gt` (`ModifiedAtomization.lean`), which suffices
  for every strictly increasing subsequence `N_k \to \infty` in
  `Papers.arxiv_2403_11526.not_tendsto_l1_subseq_modifiedDfr`.

## Source & Attribution

- **Title**: *On the continuum limit of the Follow-the-Leader model and its stability*
- **Author(s)**: Fabio Ancona, Mohamed Bentaibi, Francesco Rossi
- **Copyright**: Copyright © 2024–2025 Fabio Ancona, Mohamed Bentaibi, Francesco Rossi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.11526 (`arXiv:2403.11526v1`); DOI: https://doi.org/10.3934/dcds.2024132; Discrete and Continuous Dynamical Systems
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Given $N + 1$ ordered vehicles $x_0^N(t) < x_1^N(t) < \dots < x_N^N(t)$ of length $\ell_N = 1/N$
evolving under the Follow-the-Leader (FtL) ODE system
$$\dot{x}_N^N(t) = v_{\max}, \qquad \dot{x}_i^N(t) = v\!\left(\frac{1/N}{x_{i+1}^N(t) - x_i^N(t)}\right) \quad (0 \le i < N),$$
the piecewise-constant Eulerian discrete density
$$\rho^{E,N}(t, x) = \sum_{i=0}^{N-1} \rho_i^N(t)\,\mathbf{1}_{[x_i^N(t), x_{i+1}^N(t))}(x), \qquad \rho_i^N(t) = \frac{1/N}{x_{i+1}^N(t) - x_i^N(t)},$$
approximates solutions of the Lighthill–Whitham–Richards (LWR) scalar conservation law
$$\partial_t \rho + \partial_x \big(\rho\,v(\rho)\big) = 0, \qquad \rho(0, \cdot) = \bar{\rho}.$$

This formalization establishes all main theorems and supporting results of the paper:

1. **Micro-to-Macro Continuum Limit (Theorem 1.1)**: For any initial configurations with uniformly
   bounded support whose Eulerian densities converge weak-$*$ in $L^\infty(\mathbb{R})$ to
   $\bar{\rho} \in L^\infty(\mathbb{R}; [0, 1])$, the full sequence $\rho^{E,N}$ converges in
   $L^1_{\mathrm{loc}}([0, +\infty) \times \mathbb{R})$ (and in $L^1([0, T] \times \mathbb{R})$ for
   every $T \ge 0$) to the unique Kružkov entropy solution $\rho$ of the LWR Cauchy problem under
   either:
   - **`(H1)`**: uniform initial total variation $\mathrm{TV}(\rho^{E,N}(0); \mathbb{R}) < C$ under
     velocity assumption `(V1)` (`Papers.arxiv_2403_11526.tendsto_eulerianDensity_lwr_of_init_tv_bdd`); or
   - **`(H2)`**: strict concavity / genuine nonlinearity hypothesis `(V2)` on $f(\rho) = \rho v(\rho)$,
     with no initial $BV$ or $L^1$ convergence requirement
     (`Papers.arxiv_2403_11526.tendsto_eulerianDensity_lwr_of_isVelocityV2`), unified in
     `Papers.arxiv_2403_11526.tendsto_eulerianDensity_lwr`.
2. **Discrete Eulerian $L^1$ and $1$-Wasserstein Stability (Theorem 1.2 & Proposition 2.5)**:
   Uniform-in-$N$ $1$-Wasserstein Lipschitz stability of $\rho^{E,N}(t)$ (`Papers.arxiv_2403_11526.discrete_eulerian_wasserstein_stability`),
   quantitative $\mathcal{O}(W_1^{1/4})$ Eulerian $L^1$ stability under `(H1)` (`Papers.arxiv_2403_11526.discrete_eulerian_stability_of_init_tv_bdd`)
   and on $[\delta, T]$ for $\delta > 0$ under `(H2)` (`Papers.arxiv_2403_11526.discrete_eulerian_stability_delta_of_isVelocityV2`),
   and uniform convergence on $[0, T]$ under `(H1)` or on $[1/(k+1), T]$ up to a subsequence under
   `(H2)` (`Papers.arxiv_2403_11526.discrete_eulerian_stability`).
3. **Standard vs. Oscillating Atomization Schemes (Section 4)**: Full analysis of the Di Francesco–Rosini
   quantile atomization (`Papers.arxiv_2403_11526.dfr_eulerianDensity_props`, `Papers.arxiv_2403_11526.dfr_l1_rate`),
   the modified oscillating atomization scheme (`Papers.arxiv_2403_11526.modifiedDfr_props`) whose
   initial Eulerian densities converge weak-$*$ in $L^\infty(\mathbb{R})$ while having no
   $L^1(\mathbb{R})$-convergent subsequence and unbounded total variation, perturbed schemes sharing
   the same continuum limit (`Papers.arxiv_2403_11526.tendsto_eulerianDensity_lwr_pair_of_gap_diff`),
   and the analytical non-concavity properties of the Bonzani–Mussone exponential velocity law
   (`Papers.arxiv_2403_11526.not_isVelocityV2_bonzaniMussoneVel`,
   `Papers.arxiv_2403_11526.not_concaveOn_lwrFlux_bonzaniMussoneVel`,
   `Papers.arxiv_2403_11526.not_strictConcaveOn_lwrFlux_bonzaniMussoneVel`).

## Module Architecture

### Reusable Scalar Conservation Law Infrastructure (`PaperLib/Analysis/PDE/`)

| Module | Contents |
|:--- |:--- |
| `PaperLib.Analysis.PDE.ScalarFluxNonlinearity` | Genuine nonlinearity (`ScalarConservation.GenuinelyNonlinear`, `ScalarConservation.GenuinelyNonlinearOn`) on intervals and whole line |
| `PaperLib.Analysis.PDE.ScalarConservationCauchy` | Weak and boundary Kružkov entropy solutions (`ScalarConservation.IsWeakCauchySolution`, `ScalarConservation.IsBoundaryEntropySolution`) |
| `PaperLib.Analysis.PDE.KruzkovCauchy` | Boundary trace extraction and Kružkov variable-doubling $L^1$-contraction up to $t = 0$ |
| `PaperLib.Analysis.PDE.KruzkovUniqueness` | Finite speed of propagation (light-cone contraction) and global $L^1_{\mathrm{loc}}$ uniqueness |
| `PaperLib.Analysis.PDE.KruzkovApproximation` | Piecewise-constant mollification, viscous parabolic approximation, maximum principle, and $BV$ compactness |
| `PaperLib.Analysis.PDE.KruzkovWellPosedness` | Global existence and uniqueness of bounded Kružkov entropy solutions (`ScalarConservation.exists_unique_isBoundaryEntropySolution`) |
| `Papers.arxiv_2403_11526.Prerequisites.Analysis.PDE.ChenRascleEntropy` | Chen–Rascle–Panov strong-trace theorem proved unconditionally under standard Lean axioms (`ScalarConservation.chen_rascle_panov_strong_trace_boundary_entropy`) |

### Paper Formalization (`Papers/arxiv_2403_11526/`)

| Module | Paper Sections | Main Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2403_11526.Defs` | §1, §2, §3.1 | `IsVelocityV1`, `IsVelocityV2`, `IsFtLSolution`, `eulerianDensity`, `lagrangianDensity`, `empiricalMeasure`, `eulerianMeasure`, `wasserstein1`, `strictConcaveOn_lwrFlux` |
| `Papers.arxiv_2403_11526.FtlDynamics` | §2 | Global FtL ODE existence/uniqueness (`exists_isFtLSolution`, `isFtLSolution_unique_on_Ici`), discrete min/max principle (`discreteDensity_le_max_init`), Prop. 2.5 (`sum_abs_invDiscreteDensity_sub_le`, `sum_abs_discreteDensity_sub_le`) |
| `Papers.arxiv_2403_11526.OleinikTV` | §2, §3 | Discrete Oleinik inequality Lem. 2.7 (`discreteOleinik_le_one_div`), Prop. 3.4 `(i)`–`(ii)` TV contraction & uniform positive-time `TV` bounds (`discreteTotalVariation_le_init`, `discreteTotalVariation_le_of_isVelocityV2`) |
| `Papers.arxiv_2403_11526.EulerianStatic` | §3.1 | Static Eulerian/Lagrangian CDF, quantile, `TV`, $L^1$/$L^2$ identities, and $W_1(\rho^{D,N}, \rho^{E,N}) = (x_N^N - x_0^N)/(2N)$ (`wasserstein1_empiricalMeasure_eulerianMeasure`) |
| `Papers.arxiv_2403_11526.EulerianInterpolation` | §4, §5 | Lem. 4.3 $L^\infty$–$L^1$ Lipschitz interpolation, Gagliardo–Nirenberg–type $L^1$/$W_1$/`TV` bound (`l1_sub_sq_le_diam_mul_sqrt_wasserstein1_mul_tv`), and Prop. 5.1 (`wasserstein1_eulerianMeasure_le_two_mul_sum_gap_diff`) |
| `Papers.arxiv_2403_11526.EulerianCompactness` | §3 | Prop. 3.7 support bounds (`HasUniformBoundedInitialSupport.supports_subset`) and Prop. 3.8 Helly compactness of $X_{\rho^{E,N}}, X_{\rho^{D,N}}, F_{\rho^{E,N}}, F_{\rho^{D,N}}$ (`exists_subseq_tendsto_pseudoInverse_and_cumulDist`) |
| `Papers.arxiv_2403_11526.LimitMeasures` | §3 | Prop. 3.10 $L^1([0,T]; W_1)$ convergence to $\rho = \partial_x F \in [0,1]$ (`exists_subseq_tendsto_wasserstein1_l1`), Lem. 3.12 weak-$*$ Lagrangian limit (`exists_subseq_tendstoWeakStar_lagrangianDensity`) |
| `Papers.arxiv_2403_11526.Stability` | §1, §5 | Props. 5.2–5.3 and Discrete Eulerian $W_1$ and $L^1$ stability Thm. 1.2 (`discrete_eulerian_wasserstein_stability`, `discrete_eulerian_stability`) |
| `Papers.arxiv_2403_11526.AtomizationSchemes` | §4 | Prop. 4.4 & Rem. 4.5 Di Francesco–Rosini atomization $L^1$, $W_1$, and `TV` bounds (`dfr_eulerianDensity_props`, `dfr_l1_rate`) |
| `Papers.arxiv_2403_11526.ModifiedAtomization` | §4 | Prop. 4.6 oscillating atomization (`modifiedDfr_props`), Rem. 4.7 Bonzani–Mussone non-concavity (`not_strictConcaveOn_lwrFlux_bonzaniMussoneVel`), joint witness (`dfr_modifiedDfr_joint_witness`) |
| `Papers.arxiv_2403_11526.DiscreteEntropyLimit` | §4 | LWR weak/entropy solutions (`IsLWRWeakSolution`, `IsLWREntropySolution`), Thm. 4.1 uniqueness (`isLWREntropySolution_unique_ae`), Thm. 4.2 strong trace (`isLWREntropySolution_of_weak_and_interiorEntropy`), and strong $L^1_{\mathrm{loc}}$ compactness (`exists_subsubseq_l1_eulerianDensity_limit`) |
| `Papers.arxiv_2403_11526.DiscreteEntropyResidual` | §4 | Quantitative $O(1/N)$ discrete weak LWR and discrete Kružkov entropy residuals (`discrete_weak_lwr_residual_le`, `discrete_kruzkov_entropy_residual_le`) |
| `Papers.arxiv_2403_11526.EntropyPassage` | §4 | Passage to the limit $N_k \to \infty$ into weak Cauchy and boundary Kružkov entropy solutions under `(H1)` and `(H2)` (`isLWRWeakSolution_of_subseq_l1_limit`, `isLWREntropySolution_of_init_tv_bdd_limit`, `isLWREntropySolution_of_isVelocityV2_limit`) |
| `Papers.arxiv_2403_11526.MicroMacroLimit` | §1, §4 | Main continuum limit Thm. 1.1 (`tendsto_eulerianDensity_lwr_of_init_tv_bdd`, `tendsto_eulerianDensity_lwr_of_isVelocityV2`, `tendsto_eulerianDensity_lwr`), full-sequence $W_1$ convergence (`tendsto_wasserstein1_empiricalMeasure_lwr`), Rem. 1.3 (`tendsto_eulerianDensity_lwr_pair_of_gap_diff`), and non-vacuity witnesses (`micromacro_nonvacuity_witness_h1`, `micromacro_nonvacuity_witness_h2`) |
