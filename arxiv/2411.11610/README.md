# Approximate predictive control barrier function for discrete-time systems (`arXiv:2411.11610v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Approximate predictive control barrier function for discrete-time systems*
(`arXiv:2411.11610v2`) by Alexandre Didier and Melanie N. Zeilinger.

A predictive control barrier function (PCBF) is the optimal value of a soft-constrained predictive
control problem. It is a control barrier function (CBF), so a safety filter can use it to steer a
system back into a safe set. The paper replaces the PCBF by a learned approximation, which removes the
need to solve the predictive problem online. It shows that the resulting closed loop is
input-to-state stable (ISS) with respect to disturbances and to the approximation error.

## Source & Attribution

- **Source:** <https://arxiv.org/abs/2411.11610v2>
- **Authors:** Alexandre Didier, Melanie N. Zeilinger
- **License of the paper:** [arXiv.org non-exclusive license to distribute 1.0](https://arxiv.org/licenses/nonexclusive-distrib/1.0/)
  (`arXiv-1.0`). The contributor of this package states that they hold the rights to the paper.
- **License of this formalization:** Apache-2.0

## Main Results

Line numbers refer to the LaTeX source `root.tex` of v2, and equation numbers to the compiled PDF.
All declarations are in the namespace `Papers.arxiv_2411_11610`.

| Source result | `root.tex` | Lean declaration | File |
| :--- | :--- | :--- | :--- |
| Class $\mathcal{K}$ and $\mathcal{KL}$ functions (footnotes) | 174, 712 | `IsClassK`, `IsClassKL`, `exists_isClassK_extension` | [`ComparisonFunctions.lean`](Papers/arxiv_2411_11610/ComparisonFunctions.lean) |
| System (1), Assumption 1 for $\mathcal{U}$ | 95–114 | `ControlSystem` | [`CBF.lean`](Papers/arxiv_2411_11610/CBF.lean) |
| Definition 1 | 118–135 | `IsCBFWith`, `IsCBF`, `nextInf_le_iff` | [`CBF.lean`](Papers/arxiv_2411_11610/CBF.lean) |
| Definition 2 | 140–149 | `safeInputs` | [`CBF.lean`](Papers/arxiv_2411_11610/CBF.lean) |
| Definition 3 | 152–160 | `IsAsymptoticallyStable` | [`Stability.lean`](Papers/arxiv_2411_11610/Stability.lean) |
| **Theorem 1** (cited) | 165–171 | `IsCBFWith.isAsymptoticallyStable` | [`Stability.lean`](Papers/arxiv_2411_11610/Stability.lean) |
| Definition 4 | 176–187 | `IsClassKCBF` | [`CBF.lean`](Papers/arxiv_2411_11610/CBF.lean) |
| Assumptions 1 and 2, PCBF (7) | 112–114, 210–235 | `PCBFProblem`, `PCBFProblem.hPB` | [`Predictive.lean`](Papers/arxiv_2411_11610/Predictive.lean) |
| **Theorem 2** (cited), corrected | 237–239 | `PCBFProblem.isLeast_hPB`, `PCBFProblem.exists_isCBF_hPB`, `PCBFProblem.safeSet_hPB` | [`Predictive.lean`](Papers/arxiv_2411_11610/Predictive.lean) |
| $\mathcal{S}_f \subseteq \mathcal{S}_{\mathrm{PB}}$ | 220 | `PCBFProblem.hf_subset_SPB` | [`Predictive.lean`](Papers/arxiv_2411_11610/Predictive.lean) |
| Safety filter (9), maximal decrease (10) | 260–273 | `filterInputs`, `approxDecrease` | [`Approximate.lean`](Papers/arxiv_2411_11610/Approximate.lean) |
| Algorithm 1 | 281–296 | `algInputs`, `closedLoop` | [`Approximate.lean`](Papers/arxiv_2411_11610/Approximate.lean) |
| Extension (11), problem (12) | 298–318 | `PCBFProblem.hCE`, `PCBFProblem.hbarPB`, `PCBFProblem.isLeast_hbarPB` | [`Extension.lean`](Papers/arxiv_2411_11610/Extension.lean) |
| **Theorem 3** and **Remark 3** | 320–350 | `PCBFProblem.exists_isCBF_hCE`, `PCBFProblem.continuous_hCE`, `PCBFProblem.hbarPB_eq_zero` | [`Extension.lean`](Papers/arxiv_2411_11610/Extension.lean) |
| **Lemma 1** | 361–399 | `exists_isClassK_le_of_pos` | [`CBF.lean`](Papers/arxiv_2411_11610/CBF.lean) |
| **Lemma 2** | 402–430 | `exists_le_isClassK_of_frontier`, `exists_le_isClassK_of_nonpos` | [`CBF.lean`](Papers/arxiv_2411_11610/CBF.lean) |
| **Theorem 4** | 648–676 | `IsCBF.isClassKCBF` | [`CBF.lean`](Papers/arxiv_2411_11610/CBF.lean) |
| **Corollary 1**, corrected | 679–685 | `PCBFProblem.exists_isClassKCBF_hPB` | [`Predictive.lean`](Papers/arxiv_2411_11610/Predictive.lean) |
| **Proposition 1** | 689–695 | `exists_mem_filterInputs`, `algInputs_nonempty` | [`Approximate.lean`](Papers/arxiv_2411_11610/Approximate.lean) |
| Definitions 5, 6 and 7 | 702–729 | `IsRobustlyInvariant`, `IsISS`, `IsISSCBF` | [`Stability.lean`](Papers/arxiv_2411_11610/Stability.lean) |
| **Lemma 3** (cited) | 731–733 | `IsISSCBF.isISS` | [`Stability.lean`](Papers/arxiv_2411_11610/Stability.lean) |
| **Theorem 5**, corrected | 740–755 | `PCBFProblem.exists_closedLoop_bound`, `PCBFProblem.exists_isISS_closedLoop` | [`Approximate.lean`](Papers/arxiv_2411_11610/Approximate.lean) |
| Remark 5 | 757–759 | `le_of_mem_algInputs_of_error_le` | [`Approximate.lean`](Papers/arxiv_2411_11610/Approximate.lean) |
| Theorem 5 for other CBFs | 761 | `IsClassKCBF.exists_closedLoop_bound`, `IsClassKCBF.isISSCBF_closedLoop` | [`Approximate.lean`](Papers/arxiv_2411_11610/Approximate.lean) |
| Approximations which are CBFs, corrected | 765 | `isCBFWith_approx` | [`Approximate.lean`](Papers/arxiv_2411_11610/Approximate.lean) |

Theorems 1 and 2 and Lemma 3 are cited in the paper without proof. Here they are proved in full, Theorem 2
under a stronger assumption (see below).

`example_isCBF` in [`Examples.lean`](Papers/arxiv_2411_11610/Examples.lean) applies Theorems 2, 3 and 5 to
a scalar system, so their hypotheses can be satisfied. `PCBFProblem.exists_isRobustlyInvariant_exact`
shows that the invariance assumption of Theorem 5 holds without errors and disturbances.

`integratorProblem_nonVacuous` applies Theorems 1, 2, 3 and 5 to a problem in which the inputs, the
disturbances, the horizon and the approximation error are all non-trivial: the integrator
$x^+ = x + u + w$ with $\mathcal{U} = [-1, 1]$, the constraint $|x| \le 2$, the horizon $N = 2$ with
$\Delta_1 = 1$, the terminal CBF $h_f(x) = |x| - 1/2$ on $[-1, 1]$, the disturbances
$\mathcal{W} = [-1/4, 1/4]$ and, for Theorem 5, the approximation
$\hat h_{\mathrm{PB}}(x) = h_{\mathrm{PB}}(x) + \min\{1, |x|\}/8$ with $\epsilon_h = 1/8$
(`integratorApprox`). The robust invariance of $\mathcal{D}_{\mathrm{PB}}$ which Theorem 5 assumes
is proved for this problem, for every continuous approximation with error at most $1/8$
(`integratorProblem_isRobustlyInvariant`). On the same problem $\bar h_{\mathrm{PB}}(0) \le -1/2$,
so that $h_{\mathrm{CE}}(0) < 0 = h_{\mathrm{PB}}(0)$ (`integratorProblem_hbarPB_neg`),
$\Delta h_{\mathrm{PB}}(9/4) > 0$ with
$9/4 \in \mathcal{D}_{\mathrm{PB}} \setminus \mathcal{S}_{\mathrm{PB}}$
(`integratorProblem_ΔhPB_pos`), and the approximation $h_{\mathrm{PB}}(x) - \min\{1, |x|\}/4$
satisfies the hypotheses of `isCBFWith_approx` (`integratorProblem_isCBFWith_approx`).

### Not formalized

- The numerical examples of Section VI and the sampling method (Algorithm 2 and the appendix).
- The predictive safety filter (6) and the stability of the algorithm which solves (6) and (7) online
  (line 765). Theorem 5 is proved for Algorithm 1, including the case $\hat h_{\mathrm{PB}} = h_{\mathrm{PB}}$.
- The sufficient condition for robust invariance of $\mathcal{D}_{\mathrm{PB}}$ in the proof of
  Theorem 5 (line 754). Robust invariance is a hypothesis of the theorem, as in the paper.
- Remark 2 and the comments on computation time, which are made without a precise statement.

## Formalization Notes

### How the statements are read

- **Spaces.** The state space is an arbitrary metric space, the input space a topological space (a
  metric space where the filter (9) minimises a distance), and the disturbance space a normed group.
  This includes $\mathbb{R}^n$, $\mathbb{R}^m$ and $\mathbb{R}^p$.
- **Functions on $\mathcal{D}$.** A function $h : \mathcal{D} \to \mathbb{R}$ is a function on the
  state space of which only the values on $\mathcal{D}$ matter, and $\mathcal{S} = \{x \in \mathcal{D}
  \mid h(x) \le 0\}$. The terminal function $h_f$ is evaluated at arbitrary predicted states in (7), so
  it is assumed to be defined and continuous everywhere.
- **Infima in (3a) and (3b).** The infimum is taken in the extended reals, and is $\infty$ if no input
  leads to $\mathcal{D}$. In (3b) the constraint $f(x,u,0) \in \mathcal{D}$ is added, because $h$ is
  only defined there. `nextInf_le_iff` shows that the infimum is attained.
- **Asymptotic stability.** $\lim_{k\to\infty} x(k) \in \mathcal{S}$ in Definition 3 is read as
  $\lVert x(k)\rVert_{\mathcal{S}} \to 0$. The state itself need not converge.
- **Theorem 1.** The paper assumes that $\mathcal{D}$ is forward invariant under every safe feedback.
  Here it suffices that this holds for the feedback under consideration.
- **Comparison functions.** They are defined on $[0, \infty)$. By `exists_isClassK_extension` this is
  equivalent to the paper's definition on $[0, c]$.
- **Theorem 5.** The comparison functions are uniform. They do not depend on the approximation
  $\hat h_{\mathrm{PB}}$, on its error bound $\epsilon_h$, or on the proposed inputs.

### Discrepancies in the source

The counterexamples are in [`Examples.lean`](Papers/arxiv_2411_11610/Examples.lean).

1. **Theorem 2 needs a stronger assumption** (lines 212, 238). Assumption 2 requires
   $\mathcal{S}_f \subseteq \overline{\mathcal{X}}_{N-1}(0)$, that is $c_x \le -\Delta_{N-1}$ on
   $\mathcal{S}_f$. If equality occurs, $h_{\mathrm{PB}}$ need not be a CBF for any $\alpha_f > 0$.
   `exists_not_isCBF_hPB` proves this for $f(x) = -x + x^3$, $N = 1$, $h_f(x) = |x|$ and
   $c_x(x) = \max\{x, |x| - 1\}$. Near $\mathcal{S}_f$ the slack of the terminal state can exceed every
   multiple of the decrease of $h_f$. The theorem is proved here if $c_x < -\Delta_{N-1}$ on
   $\mathcal{S}_f$. Corollary 1, Theorem 3 and Theorem 5 build on Theorem 2 and carry the same
   hypothesis. Existence of the minimum, continuity of $h_{\mathrm{PB}}$ and compactness of
   $\mathcal{D}_{\mathrm{PB}}$ are proved without it.
2. **Certified inputs need not be optimal in (9)** (line 279). The paper states that $u_{\mathrm{p}}$ is
   an optimal solution of (9) if $\hat h_{\mathrm{PB}}(f(x, u_{\mathrm{p}}, 0)) \le 0$. It need not
   even be feasible (`certified_not_feasible`). The proof of Theorem 5 uses that all applied inputs are
   feasible in (9), so it omits the first branch of Algorithm 1. The theorem still holds, and the proof
   here covers both branches (`le_of_mem_algInputs`).
3. **Theorem 5 with $\epsilon_h > 0$** (line 741). The estimate contains the constant $4\epsilon_h$, so
   $h_{\mathrm{PB}}$ satisfies Definition 7 only if $\epsilon_h = 0$. The theorem is stated as a bound
   $\beta(\lVert x(0)\rVert, i) + \sigma_w(\lVert \mathbf{w}_i\rVert) + \sigma_e(\epsilon_h)$, which is
   stability with respect to both the disturbance and the approximation error, as announced in the text
   before Assumption 3. For $\epsilon_h = 0$ Definitions 6 and 7 are proved literally.
4. **When $\max\{0, \hat h_{\mathrm{PB}}\}$ is a CBF** (line 765). The stated condition does not ensure
   that $\hat{\mathcal{S}}$ is control invariant, and the claim fails for $f(x) = 3/2 - |x|$ and
   $\hat h_{\mathrm{PB}}(x) = |x| - 1$ (`approx_not_isClassKCBF`). It is proved with control invariance
   added (`isCBFWith_approx`).
5. **Boundary of $\mathcal{S}$ in the proof of Theorem 4** (line 656). The equality $h = 0$ on
   $\partial\mathcal{S}$ can fail where $\mathcal{S}$ touches the boundary of $\mathcal{D}$. The proof
   here applies a version of Lemma 2 which only needs $\tilde h \le 0$ on $\mathcal{S}$.
6. **Misprints.** Line 4 of Algorithm 1 reads $f(x(k), u_{\mathrm{p}}(k)), 0$ in place of
   $f(x(k), u_{\mathrm{p}}(k), 0)$. In the definition of $\bar c$ (line 754), a lower bound of the decrease
   in terms of $h_{\mathrm{PB}}$ would use $\alpha_2^{-1}$ and not $\alpha_1^{-1}$. The second point is not
   machine-checked.
