# Admissibility and Generalized Nonuniform Dichotomies for Nonautonomous Random Dynamical Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2410.13697v1` (preprint submitted October 17, 2024; subsequently
published in *Journal of Mathematical Analysis and Applications*, 2025), constructed on shared
`Mathlib` and `PaperLib` carriers inside `namespace Papers.arxiv_2410_13697` and proved entirely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional
axioms or `sorry`.

## Formalization Notes

- **Title**: *Admissibility and generalized nonuniform dichotomies for nonautonomous random dynamical systems*
- **Authors**: Davor Dragičević, César M. Silva, Helder Vilarinho
- **Source**: `arXiv:2410.13697v1` (https://arxiv.org/abs/2410.13697v1, submitted `2024-10-17`; published version in *Journal of Mathematical Analysis and Applications*, 2025, DOI: https://doi.org/10.1016/j.jmaa.2025.129441), compiled file `main.tex`

All formal counterexamples and amended formulations referenced below are proved under standard Lean axioms in `Papers/arxiv_2410_13697/Errata.lean` and the corresponding section modules inside `namespace Papers.arxiv_2410_13697`.

---

### 1. Unshifted Logarithmic Rate $\mu_n = \log(n + 1)$ at $n = 0 \in \mathbb{Z}^+$

- **Source location**: `main.tex`, Section 2, Example 2.3 (lines 403–414), and Section 5, Example 5.1 (line 1521), in `arXiv:2410.13697v1` (where $\mathbb{Z}^+ := \{n \in \mathbb{Z} : n \ge 0\}$, `main.tex` line 253).
- **Statement in source**: Example 2.3 considers a $\mu$-dichotomy with $\mu_n = \log(n + 1)$ on $\mathbb{Z}^+$, and Example 5.1 considers a $(\mu, \nu)$-dichotomy with $\mu_n = \nu_n = \log(n + 1)$ under the Section 5 standing requirement $\nu_n \ge 1$ for all $n \in \mathbb{Z}^+$ (`main.tex` line 1448).
- **Observation**: At $n = 0 \in \mathbb{Z}^+$, $\mu_0 = \log 1 = 0$, while $\mu_1 = \log 2 > 0$, so there is no constant $\eta \ge 1$ satisfying the growth-rate condition $\mu_{n+1} \le \eta \mu_n$ (`main.tex` line 306) at $n = 0$ (and $\mu_1 / \mu_0$ is undefined at $\ell = 0$); likewise $\nu_0 = 0 < 1$.
- **Machine-checked counterexamples**:
  - `Papers.arxiv_2410_13697.not_isGrowthRate_logShiftOne` (`Papers/arxiv_2410_13697/Errata.lean`)
  - `Papers.arxiv_2410_13697.not_forall_one_le_logShiftOne` (`Papers/arxiv_2410_13697/Errata.lean`)
- **Resolution in formalization**: Shifting the index to $\mu_n = \log(n + 2)$ (`logShiftTwoRate`, `isGrowthRateWith_logShiftTwoRate`, `log_muDichotomy_bounds`) for Section 2 and $\mu_n = \nu_n = \log(n + 3) \ge 1$ (`logShiftThreeRate`, `one_le_logShiftThreeRate`, `isGrowthRateWith_logShiftThreeRate`, `log_muNuDichotomy_bounds`) for Section 5 satisfies all growth-rate and $\nu_n \ge 1$ axioms on $\mathbb{Z}^+$.

---

### 2. Prefactor $D(\ell, \omega)$ and Sign of $\lambda$ in Example 2.4

- **Source location**: `main.tex`, Section 2, Example 2.4 (lines 416–480, specifically lines 422, 430, and 441), in `arXiv:2410.13697v1`.
- **Statement in source**: Given measurable $D : \tilde{\Omega}^+ \to [1, +\infty)$ and $\lambda : \tilde{\Omega}^+ \to \mathbb{R}$, Example 2.4 defines
  $$\Phi^s(n, \ell, \omega) = \frac{K(\ell, \omega)}{K(\ell + n, \theta^n \omega)} D(\ell, \omega) \left(\frac{\mu_{\ell+n}}{\mu_\ell}\right)^{-\lambda(\ell, \omega)} P, \qquad \Phi^u(n, \ell, \omega) = \frac{K(\ell, \omega)}{K(\ell + n, \theta^n \omega)} D(\ell, \omega)^{-1} \left(\frac{\mu_{\ell+n}}{\mu_\ell}\right)^{\lambda(\ell, \omega)} Q,$$
  sets $\Phi = \Phi^s + \Phi^u$, and asserts that $\Phi$ is a linear NRDS admitting a $\mu$-dichotomy with respect to $\|v\|_{(\ell, \omega)} = K(\ell, \omega) \|v\|$.
- **Observation**: At $n = 0$, $\Phi(0, \ell, \omega) = D(\ell, \omega) P + D(\ell, \omega)^{-1} Q$, which differs from $\mathrm{Id}_X$ (and fails the cocycle composition law $\Phi(m + n, \ell, \omega) = \Phi(m, \ell + n, \theta^n \omega) \circ \Phi(n, \ell, \omega)$) whenever $P \notin \{0, \mathrm{Id}_X\}$ and $D(\ell, \omega) > 1$. In addition, a $\mu$-dichotomy requires $\lambda(\ell, \omega) > 0$ (`main.tex` line 346); when $\lambda \equiv 0$, $\Phi = \mathrm{Id}_X$ admits no $\mu$-dichotomy on a nonzero Banach space.
- **Machine-checked counterexamples**:
  - `Papers.arxiv_2410_13697.literalPrescribedCocycle_not_isLinearNRDS_of_D_ne_one` (`Papers/arxiv_2410_13697/Errata.lean`): on $X = \mathbb{R} \times \mathbb{R}$ with $P(x, y) = (x, 0)$, $K \equiv 1$, $\lambda \equiv 1$, and $D \equiv 2 \ge 1$, $\Phi(0, 0, \omega)(1, 0) = (2, 0) \neq (1, 0)$.
  - `Papers.arxiv_2410_13697.literalPrescribedCocycle_not_hasMuDichotomy_of_lam_zero` (`Papers/arxiv_2410_13697/Errata.lean`): with $D \equiv 1$ and $\lambda \equiv 0$ on $X = \mathbb{R}$, $\Phi$ is a linear NRDS that does not admit a $\mu$-dichotomy.
- **Resolution in formalization**: Omitting the $D(\ell, \omega)^{\pm 1}$ prefactor in $\Phi^s, \Phi^u$ and assuming $\lambda(\ell, \omega) > 0$ (`prescribedCocycle` in `Papers/arxiv_2410_13697/DichotomyExamples.lean`) yields a genuine linear NRDS (`isLinearNRDS_prescribedCocycle`) admitting a $\mu$-dichotomy with constant $\max(1, \max(\|P\|, \|\mathrm{Id}_X - P\|))$ (`hasMuDichotomy_prescribedCocycle`).

---

### 3. Initial Unstable Subspace $Z_\omega = \ker \Pi(0, \omega)$ in Lemma 3.5 on General Probability Spaces

- **Source location**: `main.tex`, Section 3.2, lines 777 and 793–878 (Lemma 3.5), in `arXiv:2410.13697v1`.
- **Statement in source**: Under the hypotheses of Theorem 3.3 (lines 740–755), line 777 sets $Z_\omega = \ker \Pi(0, \omega)$ and Lemma 3.5 asserts that $X = V_{(\ell_0, \omega_0)} \oplus Z_{(\ell_0, \omega_0)}$ for every $(\ell_0, \omega_0) \in \tilde{\Omega}^+$. Its proof (lines 805–815, 844–847, 872–875) constructs trajectories in $\mathcal{Y}^0(\tilde{\Omega})$ and $\mathcal{Y}_C^\Pi(\tilde{\Omega})$ supported on a single fiber $\omega = \omega_0$.
- **Observation**: Theorem 3.3 neither assumes that singletons $\{\omega_0\}$ belong to $\mathcal{F}$ nor assumes measurability of $\omega \mapsto \Pi(\ell, \omega)$. On a probability space whose $\sigma$-algebra does not separate points (for example $\Omega = \{0, 1\}$ with the indiscrete $\sigma$-algebra $\{\emptyset, \Omega\}$), every measurable trajectory is constant in $\omega$, so modifying $\Pi(0, \omega)$ from $\mathrm{Id}_{\mathbb{R}}$ to $0$ at a single point $\omega_0$ leaves the space $\mathcal{Y}_C^\Pi(\tilde{\Omega})$ — and therefore admissibility — unchanged while enlarging $\ker \Pi(0, \omega_0)$ to overlap nontrivially with $V_{(0, \omega_0)}$.
- **Machine-checked counterexample**:
  - `Papers.arxiv_2410_13697.indiscrete_lemma34_ker_not_isCompl` (`Papers/arxiv_2410_13697/Errata.lean`): on $\Omega = \mathrm{IndiscreteBool}$ with $\mathcal{F} = \bot$, $X = \mathbb{R}$, $\mu_n = e^n$, $\Phi(n, \ell, \omega) = e^{-n} \mathrm{Id}_{\mathbb{R}}$, $\Pi(\ell, \mathrm{false}) = \mathrm{Id}_{\mathbb{R}}$, and $\Pi(\ell, \mathrm{true}) = 0$, all hypotheses of Theorem 3.3 and Lemma 3.5 hold, yet $V_{(0, \mathrm{true})} = \mathbb{R}$ and $\ker \Pi(0, \mathrm{true}) = \mathbb{R}$ fail to form a direct sum.
- **Resolution in formalization**: Defining the effective initial unstable subspace $Z_{(0, \omega)} := \{(\mathcal{T} y)(0, \omega, 0) : y \in \mathcal{Y}^0(\tilde{\Omega})\} \subseteq \ker \Pi(0, \omega)$ (`effectiveUnstableZero` in `Papers/arxiv_2410_13697/ConverseSplitting.lean`) and using global normalized and measurable level-set trajectories proves Lemmas 3.5–3.11 and Theorem 3.3 (`hasMuDichotomy_of_admissible`) on arbitrary probability spaces without singleton measurability, while `effectiveUnstableZero_eq_ker` proves $Z_{(0, \omega)} = \ker \Pi(0, \omega)$ whenever `[MeasurableSingletonClass Ω]` holds.

---

### 4. Index Range and Nonuniform Factor in Section 5 Remark 4 and Sign in Example 5.1

- **Source location**: `main.tex`, Section 5, Remark 4 (lines 1463–1469) and Example 5.1 (line 1519), in `arXiv:2410.13697v1`.
- **Statement in source**:
  1. Remark 4 states that the backward $(\mu, \nu)$-dichotomy bound (line 1459: $\|\Phi(-n, \ell, \omega) Q_{(\ell, \omega)}\| \le D(\ell, \omega) (\mu_\ell / \mu_{\ell - n})^{-\lambda(\ell, \omega)} \nu_\ell^{\varepsilon(\ell, \omega)}$ for $0 \le n \le \ell$) is equivalent to requiring $\|\Phi(-n, \ell + n, \theta^n \omega) Q_{\Theta^n(\ell, \omega)}\| \le D(\ell, \omega) (\mu_{\ell + n} / \mu_\ell)^{-\lambda(\ell, \omega)} \nu_\ell^{\varepsilon(\ell, \omega)}$ for $0 \le n \le \ell$.
  2. Example 5.1 (line 1519) specializes the backward $(\mu, \nu)$-dichotomy bound for $\mu_n = \nu_n = e^n$ to $\|\Phi(-n, \ell, \omega) Q_{(\ell, \omega)}\| \le D(\ell, \omega) e^{\lambda(\ell, \omega) n + \ell \varepsilon(\ell, \omega)}$.
- **Observation**:
  1. Under the index substitution $(\ell', \omega') = (\ell + n, \theta^n \omega)$ (`0 \le n \le \ell'`), $\ell = \ell' - n$ ranges over $\mathbb{Z}^+$ and $n$ ranges over all of $\mathbb{Z}^+$ (not $0 \le n \le \ell$, which omits $(n, \ell) = (1, 0)$ corresponding to $\ell' = 1, n = 1$), and the nonuniform factor $\nu_{\ell'}^{\varepsilon(\ell', \omega')}$ becomes $\nu_{\ell + n}^{\varepsilon(\ell, \omega)}$ rather than $\nu_\ell^{\varepsilon(\ell, \omega)}$.
  2. In Example 5.1 (line 1519), $(e^\ell / e^{\ell - n})^{-\lambda(\ell, \omega)} (e^\ell)^{\varepsilon(\ell, \omega)} = e^{-\lambda(\ell, \omega) n + \ell \varepsilon(\ell, \omega)}$ carries $-\lambda(\ell, \omega) n$ rather than $+\lambda(\ell, \omega) n$.
- **Machine-checked counterexamples**:
  - `Papers.arxiv_2410_13697.remark4_literal_not_equiv` and `Papers.arxiv_2410_13697.remark4_unshifted_nu_not_equiv` (`Papers/arxiv_2410_13697/Errata.lean`)
  - `Papers.arxiv_2410_13697.example51_sign_typo_counterexample` (`Papers/arxiv_2410_13697/Errata.lean`)
- **Resolution in formalization**: `Papers.arxiv_2410_13697.muNu_unstable_est_iff_shifted` (`Papers/arxiv_2410_13697/MuNuDichotomy.lean`) proves the equivalence with $n \in \mathbb{Z}^+$ and $\nu_{\ell + n}^{\varepsilon(\ell, \omega)}$, and `exp_muNuDichotomy_bounds` proves the specialization with $e^{-\lambda(\ell, \omega) n + \ell \varepsilon(\ell, \omega)}$.

## Source & Attribution

- **Title**: *Admissibility and generalized nonuniform dichotomies for nonautonomous random dynamical systems*
- **Author(s)**: Davor Dragičević, César M. Silva, Helder Vilarinho
- **Copyright**: Copyright © 2024 Davor Dragičević, César M. Silva, Helder Vilarinho (arXiv preprint, 2024; published in *Journal of Mathematical Analysis and Applications*, 2025; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.13697v1 (`arXiv:2410.13697v1`, submitted `2024-10-17`); published version: *Journal of Mathematical Analysis and Applications* (2025), DOI: https://doi.org/10.1016/j.jmaa.2025.129441
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: All definitions, examples, remarks, technical lemmas (Lemmas 3.1,
  3.4–3.11), and main theorems (Theorems 3.2, 3.3, 4.1, and 5.2) in
  `main.tex` are formalized without weakening hypotheses or adding
  external assumptions (`[MeasurableSingletonClass Ω]` and `[SeparableSpace X]` are *not* assumed
  in the main theorems).
- **Four source discrepancies**: Discrepancies in Example 2.3 / Example 5.1 ($\mu_n = \log(n+1)$ at
  $n = 0$), Example 2.4 ($D \neq 1$ and $\lambda = 0$), Lemma 3.5 ($Z_\omega = \ker \Pi(0, \omega)$
  without singleton measurability), and Remark 4 / Example 5.1 (index shift and sign) are recorded in
  `## Formalization Notes` with machine-checked counterexamples in `Papers/arxiv_2410_13697/Errata.lean`.

## Module Map

- **Shared `PaperLib` carrier**:
  - `Papers/arxiv_2410_13697/Prerequisites/Dynamics/NonautonomousDichotomy/RandomCocycle.lean`: measure-preserving
    $\mathbb{Z}$-actions, metric dynamical systems, skew-product shifts, forward $\Theta$-invariant
    random variables, linear NRDS, random norms, and unit-sphere projection bounds.
- **Paper modules (`Papers.arxiv_2410_13697`)**:
  - [`Papers/arxiv_2410_13697.lean`](Papers/arxiv_2410_13697/): umbrella module re-exporting all 13
    submodules.
  - [`GrowthRates.lean`](Papers/arxiv_2410_13697/GrowthRates.lean): generalized discrete growth rates, ratios, window
    conditions, and two-sided integral-sum estimates (`Lemma 3.1`).
  - [`Dichotomies.lean`](Papers/arxiv_2410_13697/Dichotomies.lean): `IsUnstableBijective`, backward operators,
    `HasMuDichotomyOn`, `HasMuDichotomy`, `HasBoundedGrowthOn`, shifted equivalence, and Examples
    2.1–2.3.
  - [`DichotomyExamples.lean`](Papers/arxiv_2410_13697/DichotomyExamples.lean): Remark 1 non-invertible witness and
    Example 2.4 prescribed-rate cocycle construction.
  - [`AdmissibilitySpaces.lean`](Papers/arxiv_2410_13697/AdmissibilitySpaces.lean): Banach spaces `AdmissSpace`,
    `AdmissZeroSpace`, `AdmissWeightedSpace`, `SolvesAdmissEq`, `IsAdmissible`, and Closed Graph
    solution operator `admissSolutionOp` (`Lemma 3.4`).
  - [`DichotomyToAdmissibility.lean`](Papers/arxiv_2410_13697/DichotomyToAdmissibility.lean): sufficiency of
    $\mu$-dichotomy for admissibility (`Theorem 3.2`).
  - [`ConverseSplitting.lean`](Papers/arxiv_2410_13697/ConverseSplitting.lean): direct-sum splitting (`Lemma 3.5`),
    measurability of projections (`Lemma 3.6`), unstable-fiber invertibility (`Lemma 3.7`), and
    measurability of backward operators (`Lemma 3.8`).
  - [`ConverseStableDecay.lean`](Papers/arxiv_2410_13697/ConverseStableDecay.lean): contraction estimate along stable
    fibers (`Lemma 3.9`).
  - [`ConverseUnstableDecay.lean`](Papers/arxiv_2410_13697/ConverseUnstableDecay.lean): backward contraction estimate along
    unstable fibers (`Lemma 3.10`).
  - [`ConverseDichotomy.lean`](Papers/arxiv_2410_13697/ConverseDichotomy.lean): random-norm projection bound (`Lemma 3.11`)
    and partial converse from admissibility to $\mu$-dichotomy (`Theorem 3.3`).
  - [`Robustness.lean`](Papers/arxiv_2410_13697/Robustness.lean): persistence of admissibility and bounded growth under
    small one-step linear perturbations, and robustness of $\mu$-dichotomies (`Theorem 4.1`).
  - [`MuNuDichotomy.lean`](Papers/arxiv_2410_13697/MuNuDichotomy.lean): random and strong random nonuniform
    $(\mu, \nu)$-dichotomies, Remark 4 equivalence, Example 5.1, and equivalence with
    $\mu$-dichotomies (`Theorem 5.2`).
  - [`Errata.lean`](Papers/arxiv_2410_13697/Errata.lean): machine-checked counterexamples for all four source discrepancies.
  - [`JointWitness.lean`](Papers/arxiv_2410_13697/JointWitness.lean): non-degenerate two-dimensional hyperbolic cocycle on
    $\mathbb{R} \times \mathbb{R}$ jointly realizing Theorems 3.2, 3.3, 4.1, and 5.2.

## Main Declarations

| Source item | `main.tex` | Lean declaration | Module |
|:--- |:--- |:--- |:--- |
| Lemma 3.1 | L526–601 | `lemma_estimates_rpow`, `lemma_estimates_log` | `GrowthRates.lean` |
| Example 2.4 | L416–480 | `prescribedCocycle`, `hasMuDichotomy_prescribedCocycle` | `DichotomyExamples.lean` |
| Theorem 3.2 | L645–736 | `muDichotomy_implies_admissible` | `DichotomyToAdmissibility.lean` |
| Theorem 3.3 | L740–755 | `hasMuDichotomy_of_admissible` | `ConverseDichotomy.lean` |
| Lemma 3.4 | L758–775 | `admissSolutionOp` | `AdmissibilitySpaces.lean` |
| Lemmas 3.5–3.8 | L793–943 | `isCompl_stable_unstable`, `stronglyMeasurable_splittingProj`, `bijective_unstable_step`, `stronglyMeasurable_splittingBack` | `ConverseSplitting.lean` |
| Lemma 3.9 | L945–1124 | `stable_decay_of_admissible` | `ConverseStableDecay.lean` |
| Lemma 3.10 | L1125–1255 | `unstable_decay_of_admissible` | `ConverseUnstableDecay.lean` |
| Lemma 3.11 | L1257–1304 | `splittingProj_randomNorm_bound` | `ConverseDichotomy.lean` |
| Theorem 4.1 | L1308–1437 | `muDichotomy_robustness`, `HasMuDichotomyOn.exists_perturbation_radius` | `Robustness.lean` |
| Theorem 5.2 | L1529–1674 | `hasStrongRandomMuNuDichotomy_iff_muDichotomy` | `MuNuDichotomy.lean` |
| Joint witness | §§2–5 | `joint_2d_hyperbolic_witness` | `JointWitness.lean` |
