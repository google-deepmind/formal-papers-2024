# Formalization of `arXiv:2412.05349`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`module` system) formalization of *Controllability and observability of tempered fractional differential systems* (`arXiv:2412.05349`).

## Source & Attribution

- **Title**: *Controllability and observability of tempered fractional differential systems*
- **Author(s)**: Ilyasse Lamrani, Hanaa Zitane, Delfim F. M. Torres
- **Copyright**: Copyright © 2024 Ilyasse Lamrani, Hanaa Zitane, Delfim F. M. Torres (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.05349 (`arXiv:2412.05349`); DOI: https://doi.org/10.1016/j.cnsns.2024.108501; Commun. Nonlinear Sci. Numer. Simul. 142 (2025), Art. 108501, 14pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*Source baseline*: `Lamrani-Zitane-Torres-rv.tex` (`1,455` compiled lines up to `\end{document}`, corresponding to `arXiv:2412.05349v1`).

## Scope

- Every formalizable definition, lemma, theorem, and example across Sections 2–4 is formalized inside `namespace Papers.arxiv_2412_05349` (backed by the reusable matrix Mittag-Leffler theory in `PaperLib.Analysis.SpecialFunctions.MatrixMittagLeffler`).
- All declarations compile `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or megatheorem axioms.
- Section 1 (`Introduction`) and Section 5 (`Conclusion`) contain narrative context without theorem statements; `fig1`–`fig32` (Figures 1–6) are MATLAB trajectory plots illustrating Section 4.1 (`fig2`, `fig22`, `fig3`, and `fig32` exhibit endpoint/terminal discrepancies relative to the printed Section 4.1 formulas and text, recorded in [Formalization Notes](#formalization-notes)).
- Several source hypotheses, formulas, and numerical calculations require repairs (such as $\mathrm{Re}(s) + \rho > 0$ and right-continuity at $0^+$ for Laplace transforms, $(0, T]$ for the Caputo ODE, $\alpha > 1/2$ for the $L^2$ controllability Gramian, invertibility of $E_\alpha(T^\alpha A)$ for null controllability, and corrected circuit tables/controls); every discrepancy is documented in [Formalization Notes](#formalization-notes) and witnessed by compiling counterexamples.

## Module Layout

| Module | Coverage |
| --- | --- |
| `Papers/arxiv_2412_05349/TemperedIntegral.lean` | Section 2 (Definition 2.1, Eq. (1)): tempered Riemann--Liouville integral, semigroup law, Beta power rule |
| `Papers/arxiv_2412_05349/TemperedDerivative.lean` | Section 2 (Definition 2.2, Eq. (2)): first & Caputo tempered derivatives and Caputo–Volterra right-inverse identities |
| `Papers/arxiv_2412_05349/TemperedLaplace.lean` | Section 2 (Lemma 2.2): real-frequency Bochner & real Laplace transforms |
| `Papers/arxiv_2412_05349/TemperedComplexLaplace.lean` | Section 2 (Lemma 2.2): complex-frequency (`s : ℂ`) Bochner & `LaplaceTransform` identities |
| `Papers/arxiv_2412_05349/DuhamelKernel.lean` | Section 3 (Lemma 3.1, Eqs. (15)–(16)): resolvent, Duhamel kernel, variation of constants |
| `Papers/arxiv_2412_05349/SystemSolution.lean` | Section 3 (Eq. (5), Theorem 3.1): Volterra equation, Picard uniqueness, classical $C^1$ existence |
| `Papers/arxiv_2412_05349/Controllability.lean` | Section 3.1 (Definitions 3.1–3.2, Theorems 3.2–3.3): $L^2$ map, Gramian $W_c$, steering, Kalman & Gramian criteria |
| `Papers/arxiv_2412_05349/Observability.lean` | Section 3.2 (Theorems 3.4–3.5): output map, Gramian $W_o$, reconstruction, Kalman criterion |
| `Papers/arxiv_2412_05349/ChuaCircuit.lean` | Section 4.1: Chua's circuit linearization, $\det Q_c = -\delta$, steering & matrix checks |
| `Papers/arxiv_2412_05349/ChuaHartleyOscillator.lean` | Section 4.2: Chua--Hartley oscillator, exact observability matrix, Section 3.2 bridges |
| `Papers/arxiv_2412_05349/GramianCounterexamples.lean` | Compiling counterexamples for `t = 0` ODE, $s + \rho \le 0$ / jump-at-$0$ Laplace, $\alpha = 1/2$, $E_\alpha(T^\alpha A) = 0$, $\rho = 0$, and $t_f = 0$ |

*Library prerequisite*: [`PaperLib.Analysis.SpecialFunctions.MatrixMittagLeffler`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/MatrixMittagLeffler.lean) provides Banach-algebra and matrix Mittag-Leffler series, fractional power-kernel derivatives, Bochner Laplace transforms, matrix peeling, and existence of $2 \times 2$ real matrix zeros of $E_\alpha$ for $\alpha \in (1/2, 1)$.

## Fidelity Table

| Source | Location | Kind | Formalized Name | Proof Status | Faithfulness | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| `Lamrani-Zitane-Torres-rv.tex` | L193–208 (Definition 2.1, Eq. (1)) | Definition | `temperedIntegral`, `TemperedIntegrable`, `temperedIntegral_comp`, `temperedIntegral_exp_neg_mul_rpow` | Proved | Exact | Semigroup & Beta power rule also proved |
| `Lamrani-Zitane-Torres-rv.tex` | L210–221 (Definition 2.2, Eq. (2)) | Definition | `firstTemperedDeriv`, `caputoTemperedDeriv`, `temperedIntegral_caputoTemperedDeriv` | Proved | Exact | Caputo–Volterra right-inverse identities ($C^1$ and $W^{1,1}$) proved |
| `Lamrani-Zitane-Torres-rv.tex` | L223–232 (Remarks 2.1–2.2) | Remarks | `temperedIntegral_zero_rho`, `caputoTemperedDeriv_zero_rho` | Proved | Exact | Classical limit at $\rho = 0$ |
| `Lamrani-Zitane-Torres-rv.tex` | L234–250 (Definition 2.3, Eqs. (3)–(4)) | Definition | `NormedAlgebra.mittagLefflerOne`, `NormedAlgebra.mittagLeffler` | Proved | Exact | Defined in `MatrixMittagLeffler.lean`; real $\alpha > 0, \beta \in \mathbb{R}$ parameters (specializing $\mathrm{Re}(\alpha) > 0, \alpha' > 0$) |
| `Lamrani-Zitane-Torres-rv.tex` | L252–261 (Lemma 2.1) | Lemma | `bochnerLaplaceTransformℂ`, `bochnerLaplaceTransformℂ_ofReal_eq`, `bochnerLaplaceTransform`, `bochnerLaplaceTransform_real_eq`, `bochnerLaplaceTransform_ofReal_eq` | Proved | Exact | Complex `s : ℂ` (`TemperedComplexLaplace`) and real `s : ℝ` (`TemperedLaplace`), bridged to `LaplaceTransform` |
| `Lamrani-Zitane-Torres-rv.tex` | L263–273 (Lemma 2.2) | Lemma | `laplaceTransform_temperedIntegral`, `laplaceTransform_caputoTemperedDeriv`, `bochnerLaplaceTransformℂ_*`, `bochnerLaplaceTransform_*` | Proved | Repaired | Complex `s : ℂ` and real `s : ℝ` versions; supplies $\alpha > 0 / \alpha < 1$, $\mathrm{Re}(s) + \rho > 0$, $C^1$ / $v(0^+) = v(0)$, and integrability; see [Formalization Notes](#formalization-notes) |
| `Lamrani-Zitane-Torres-rv.tex` | L279–302 (Eq. (5)) | Definition | `IsTemperedLinearSolution`, `isTemperedLinearSolution_iff` | Proved | Repaired | Caputo tempered ODE repaired from closed $[0, T]$ to $(0, T]$ with $y(0) = y_0$; see [Formalization Notes](#formalization-notes) |
| `Lamrani-Zitane-Torres-rv.tex` | L303–312 (Lemma 3.1) | Lemma | `bochnerLaplaceTransformℂ_exp_neg_mul_mittagLefflerOne`, `bochnerLaplaceTransformℂ_exp_neg_mul_rpow_mul_mittagLeffler`, `laplaceTransform_exp_neg_mul_mittagLefflerOne`, `laplaceTransform_exp_neg_mul_rpow_mul_mittagLeffler`, `bochnerLaplaceTransform_exp_neg_mul_mittagLefflerOne_of_le`, `bochnerLaplaceTransform_exp_neg_mul_rpow_mul_mittagLeffler_of_le` | Proved | Repaired | Complex `s : ℂ` ($\mathrm{Re}(s) + \rho > 0$ and $\|A\|_2 < (\mathrm{Re}(s) + \rho)^\alpha$, or $\rho > 0$ and $\|A\|_2^{1/\alpha} \le \mathrm{Re}(s)$) and real `s : ℝ` versions; see [Formalization Notes](#formalization-notes) |
| `Lamrani-Zitane-Torres-rv.tex` | L401–490 (Theorem 3.1, Eqs. (15)–(16)) | Theorem | `temperedVariationOfConstants`, `eqOn_temperedVariationOfConstants_of_isTemperedLinearSolution`, `isTemperedLinearSolution_temperedVariationOfConstants` | Proved | Repaired | Explicit $u \in C^1([0, T])$ for Caputo ODE; $C^0$ for Volterra uniqueness; drops redundant $\det \neq 0$ hypothesis |
| `Lamrani-Zitane-Torres-rv.tex` | L507–513 (Definition 3.1) | Definition | `IsNullControllableOn`, `IsClassicalNullControllableOn` | Proved | Exact | $L^2$ Duhamel & classical $C^1$ variants |
| `Lamrani-Zitane-Torres-rv.tex` | L520–536 (Definition 3.2, Remark 3.1) | Definition | `controllabilityMap`, `controllabilityMapLp`, `IsCompleteControllableOn`, `surjective_controllabilityMapLp_iff_isCompleteControllableOn` | Proved | Repaired | Supplies $\alpha > 1/2$ for $L^2$ map well-definedness |
| `Lamrani-Zitane-Torres-rv.tex` | L538–654 (Theorem 3.2, Eqs. (17), (19)) | Theorem | `temperedControllabilityGramian`, `gramianSteeringControl`, `targetSteeringControl`, `isCompleteControllableOn_iff_posDef_temperedControllabilityGramian`, `isNullControllableOn_iff_posDef_temperedControllabilityGramian` | Proved | Repaired | Requires $1/2 < \alpha < 1$, fixed $0 < T$; null case requires `IsUnit (E_α(T^α A))` |
| `Lamrani-Zitane-Torres-rv.tex` | L661–712 (Theorem 3.3, Remark 3.2) | Theorem | `isCompleteControllableOn_iff_isControllable`, `isClassicalCompleteControllableOn_iff_isControllable`, `isCompleteControllableOn_iff_controllabilityRank_eq_card`, `posDef_temperedControllabilityGramian_iff_isControllable` | Proved | Repaired | Kalman criterion holds for all $0 < \alpha < 1$; Gramian requires $1/2 < \alpha < 1$ |
| `Lamrani-Zitane-Torres-rv.tex` | L720–748 (Eqs. (21)–(22), Definition 3.3) | Definition | `temperedOutput`, `IsObservableOn`, `isObservableOn_iff_zero_input`, `eqOn_of_isTemperedLinearSolution_of_isObservableOn` | Proved | Repaired | Corrects $D \in \mathbb{R}^{p \times m}$, $z(t)$ vs $y(t)$, and $(0, t_f]$ ODE domain |
| `Lamrani-Zitane-Torres-rv.tex` | L753–849 (Theorem 3.4, Eq. (24)) | Theorem | `temperedObservabilityGramian`, `observabilityReconstruction`, `isObservableOn_iff_posDef_temperedObservabilityGramian`, `isObservableOn_iff_isUnit_temperedObservabilityGramian`, `isObservableOn_zero_iff` | Proved | Repaired | Holds for each fixed $t_f > 0$; $t_f = 0$ reduces to injectivity of $C$ |
| `Lamrani-Zitane-Torres-rv.tex` | L855–904 (Theorem 3.5) | Theorem | `posDef_temperedObservabilityGramian_iff_isObservable`, `isObservableOn_iff_isObservable`, `isObservableOn_iff_observabilityRank_eq_card` | Proved | Repaired | Supplies $\alpha > 0$ and $t_f > 0$ |
| `Lamrani-Zitane-Torres-rv.tex` | L916–1155 (Section 4.1) | Example | `chuaNonlinearRhs`, `chuaLinearA`, `det_chuaControllabilityMatrix`, `isCompleteControllableOn_chuaLinear`, `posDef_chuaControllabilityGramian`, `chuaNumericalTargetSteering_reaches_desired_state`, `temperedControllabilityGramian_chuaNumerical_ne_printed` | Proved | Repaired | Corrects $\det Q_c = -\delta$, printed $W_c$ tables, Eqs. (30)–(31), and notes `L963`/figure mismatches |
| `Lamrani-Zitane-Torres-rv.tex` | L1156–1261 (Section 4.2) | Example | `chuaHartleyNonlinearRhs`, `chuaHartleyLinearA`, `chuaHartleyObservabilityMatrix`, `isObservable_chuaHartley`, `observabilityRank_chuaHartley`, `isObservableOn_chuaHartley`, `posDef_chuaHartleyObservabilityGramian` | Proved | Repaired | Corrects $C A^2$ block typos; proves rank $3$ for all $\delta \in \mathbb{R}$ |

## Verification

Verified on the frozen repository `HEAD` using scoped Lean 4 tools:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2412_05349.Controllability Papers.arxiv_2412_05349.Observability Papers.arxiv_2412_05349.ChuaCircuit Papers.arxiv_2412_05349.ChuaHartleyOscillator Papers.arxiv_2412_05349.GramianCounterexamples
lake exe axioms --module Papers.arxiv_2412_05349.DuhamelKernel
```

## Formalization Notes

Mathematical omissions, formula typos, proof gaps, and numerical discrepancies identified in `Lamrani-Zitane-Torres-rv.tex` (`arXiv:2412.05349v1`, `1,455` compiled lines up to `\end{document}`) during formalization in `Papers/arxiv_2412_05349/`.

### 1. Section 2 — Mittag-Leffler Parameters & Tempered Laplace Transforms

1. **Omitted hypotheses in Lemma 2.2 (L263–273) & parameter scope in Definition 2.3 (L234–250)**:
   - Lemma 2.2 states $\mathcal{L}\{{}^T I_0^{\alpha, \rho} v\}(s) = (s + \rho)^{-\alpha} \mathcal{L}\{v\}(s)$ and $\mathcal{L}\{{}^T D_0^{\alpha, \rho} v\}(s) = (s + \rho)^\alpha \mathcal{L}\{v\}(s) - (s + \rho)^{\alpha - 1} v(0)$ for $s \in \mathbb{C}$ with no hypotheses on $\alpha, \rho, s, v$. Validity requires $\alpha > 0$ (and $\alpha < 1$ for the Caputo derivative), $\mathrm{Re}(s) + \rho > 0$ (respectively $s + \rho > 0$ for real $s$), differentiability of $v$ on $(0, \infty)$, right-continuity $\lim_{t \to 0^+} v(t) = v(0)$, and exponential integrability of $e^{-s t} v(t)$ and $e^{-s t} v'(t)$ on $(0, \infty)$.
   - Counterexamples in `GramianCounterexamples.lean`: without $s + \rho > 0$, taking $\alpha = 1, \rho = 1, s = -2$, $v = \mathbf{1}_{[0, 1]}$ gives an exponentially integrable $v$ whose tempered integral is non-integrable at $s = -2$ with partial integrals $\int_0^R e^{2t} ({}^T I_0^{1, 1} v)(t)\,\mathrm{d}t \to +\infty$ (`not_temperedIntegral_laplace_of_le_neg_rho`); without right-continuity at $0^+$, taking $v = \mathbf{1}_{\{0\}}$ satisfies differentiability and integrability on $(0, \infty)$ yet violates the Caputo transform formula (`not_caputoTemperedDeriv_laplace_of_jump_zero`).
   - Both the complex-frequency identities (`TemperedComplexLaplace.lean`, $s \in \mathbb{C}$ with $\mathrm{Re}(s) + \rho > 0$) and real-frequency Banach-space identities (`TemperedLaplace.lean`, $s \in \mathbb{R}$ with $s + \rho > 0$) supply these exact hypotheses. In addition, `NormedAlgebra.mittagLeffler` (`MatrixMittagLeffler.lean`) specializes the order/shift parameters in Definition 2.3 (`L234–250`) from $\mathrm{Re}(\alpha) > 0, \alpha' > 0$ to real parameters $\alpha > 0, \beta \in \mathbb{R}$.

### 2. Section 3 — Resolvent, Domain & Well-Posedness

2. **Closed `[0, T]` vs. half-open `(0, T]` ODE domain in Eq. (5) (L288) and Eq. (21) (L727)**:
   Both displays state ${}^T D_0^{\alpha, \rho} y(t) = A y(t) + B u(t)$ on the closed interval $t \in [0, T]$. Because `caputoTemperedDeriv α ρ 0 y 0 = 0` identically (`caputoTemperedDeriv_same`), the equation fails at $t = 0$ whenever $A y_0 + B u(0) \neq 0$ (`not_caputoTemperedDeriv_ode_at_zero` in `GramianCounterexamples.lean`). `IsTemperedLinearSolution` (`SystemSolution.lean`) repairs the ODE domain to $t \in (0, T]$ (`Ioc 0 T`) together with the initial condition $y(0) = y_0$.
3. **Missing $\rho > 0$ (or $\mathrm{Re}(s) + \rho > 0$) hypothesis in Lemma 3.1 (L303–312)**:
   Lemma 3.1 assumes only $\alpha \in (0, 1)$ and $s \ge \|A\|^{1/\alpha}$. When $\rho = 0$, $A = 0$, and $s = 0$, the bound $s \ge \|A\|^{1/\alpha}$ holds while $(s + \rho)^\alpha I - A = 0$ is singular (`det_resolvent_zero_at_rho_zero` in `GramianCounterexamples.lean`). The formalization supplies both complex-frequency (`s : ℂ`, `bochnerLaplaceTransformℂ_exp_neg_mul_*` and entrywise `laplaceTransform_exp_neg_mul_*`) and real-frequency (`s : ℝ`, `bochnerLaplaceTransform_exp_neg_mul_*`) identities under $0 < \mathrm{Re}(s) + \rho$ and $\|A\|_2 < (\mathrm{Re}(s) + \rho)^\alpha$ (`isUnit_cpow_add_smul_one_sub`, `isUnit_rpow_add_smul_one_sub`), together with $\rho > 0$ in the $\mathrm{Re}(s) \ge \|A\|_2^{1/\alpha}$ corollaries (`det_cpow_add_smul_one_sub_ne_zero_of_le`, `bochnerLaplaceTransformℂ_exp_neg_mul_*_of_le`, `det_rpow_add_smul_one_sub_ne_zero_of_le` in `DuhamelKernel.lean`).
4. **Implicit input regularity & redundant resolvent hypothesis in Theorem 3.1 (L401–490)**:
   Theorem 3.1 does not state regularity hypotheses on the control $u$, and explicitly assumes $\det[(s + \rho)^\alpha I - A] \neq 0$ for $s \ge \|A\|^{1/\alpha}$ (`L405–406`) even though this invertibility holds unconditionally whenever $\rho > 0$ (`det_rpow_add_smul_one_sub_ne_zero_of_le`). Continuous inputs $u \in C^0([0, T], \mathbb{R}^m)$ yield unique continuous solutions to the Volterra integral equation (`temperedVariationOfConstants_integralEq`, `eqOn_temperedVariationOfConstants_of_integralEq`), whereas classical Caputo tempered ODE solutions on $(0, T]$ are constructed under $u \in C^1([0, T], \mathbb{R}^m)$ without the redundant $\det \neq 0$ assumption (`isTemperedLinearSolution_temperedVariationOfConstants` in `SystemSolution.lean`).

### 3. Section 3.1 — Controllability & Gramian Criteria

5. **Missing $\alpha > 1/2$ threshold in Definition 3.2, Eq. (17), and Theorem 3.2 (L520–654)**:
   The kernel $K_{\alpha, \rho, A}(T - \tau) B$ behaves like $(T - \tau)^{\alpha - 1}$ as $\tau \to T^-$, which belongs to $L^2(0, T)$ only for $\alpha > 1/2$. At $\alpha = 1/2$, $A = 0$, $B = 1$, $\rho = 1$, $T = 1$, the system is classically and $L^2$ completely controllable yet the Gramian integrand $(1 - \tau)^{-1} e^{-2(1 - \tau)} / \pi$ is non-integrable on $(0, 1)$ (`not_integrableOn_gramian_half` in `GramianCounterexamples.lean`). Accordingly, `controllabilityMapLp` and all Gramian results require $1/2 < \alpha < 1$, whereas the Kalman rank criterion (Theorem 3.3) holds for all $0 < \alpha < 1$ via smooth bump controls (`isCompleteControllableOn_iff_isControllable`, `isClassicalCompleteControllableOn_iff_isControllable` in `Controllability.lean`).
6. **Conflation of null controllability (Definition 3.1) and complete controllability (Definition 3.2) in L515–518, Theorem 3.2 (L551–556), and L625**:
   The paper equates null controllability (`y(T) = 0` for all $y_0$) with complete controllability (`L_T` surjective) and writes $E_\alpha^{-1}(T^\alpha A)$ without invertibility. However, for every $\alpha \in (1/2, 1)$ there exists $A \in M_2(\mathbb{R})$ with $E_\alpha(A) = 0$ (`Matrix.exists_mittagLefflerOne_fin_two_eq_zero`); taking $B = 0$ and $T = 1$ gives a system that is classically and mildly null controllable (via $u = 0$), even with $\rho > 0$ satisfying Lemma 3.1, yet has $W_c[0, 1] = 0$, $\mathrm{rank}\, K = 0$, and fails complete controllability (`exists_nullControllable_not_complete` in `GramianCounterexamples.lean`). Theorem 3.2 (`L551–556`) also mixes free `[0, T]` on the LHS with `"for all T > 0"` on the RHS (`L555`); the formalization repairs Theorem 3.2 for each fixed $T > 0$ by proving equivalence of $W_c[0, T] \succ 0$ with complete controllability (`isCompleteControllableOn_iff_posDef_temperedControllabilityGramian`) and adding `IsUnit (NormedAlgebra.mittagLefflerOne α (T ^ α • A))` for null controllability (`isNullControllableOn_iff_posDef_temperedControllabilityGramian`).
7. **Formula and proof slips in Theorem 3.2 and Theorem 3.3 (L584–705)**:
   - L584–587 omit the scalar weight $(T - \tau)^{\alpha - 1} e^{-\rho(T - \tau)}$ from the inner-product expansion.
   - L599 writes $\det(A) = 0$ where $\det(W_c[0, T]) = 0$ is intended.
   - L612–624 switch variable names ($x$ to $y$) and evaluate $(T - \tau)^{2\alpha - 2}$ at $\tau = T$ despite $\alpha < 1$.
   - L673–705 omit the factor $k$ in $(T - \tau)^{\alpha k}$ and appeal to uniform convergence of a series whose leading term diverges as $\tau \to T^-$; the formalization replaces that step with `Matrix.forall_mulVec_pow_eq_zero_of_mittagLeffler` and proves both necessity and sufficiency.

### 4. Section 3.2 — Observability & Reconstruction

8. **Dimension and state/output typos in Eqs. (21)–(22), Theorem 3.4, and Eq. (24) (L739–849)**:
   - L739 writes "$C$ and $D \in \mathbb{R}^{m \times n}$"; since $z(t) \in \mathbb{R}^p$ and $u(t) \in \mathbb{R}^m$, the feedthrough matrix has type $D \in \mathbb{R}^{p \times m}$ (`Matrix p m ℝ`).
   - L746, L776, L794, L797, L805, L821 (Eq. (24)), L827, L840, L844, L874, and L876 write $y(t)$ where the output $z(t)$ (or homogeneous output $\bar{y}(t)$) is intended. Initial-state reconstruction (Eq. (24)) recovers $y_0$ from the homogeneous output $z(t) - C \int_0^t K_{\alpha, \rho, A}(t - \tau) B u(\tau)\,\mathrm{d}\tau - D u(t)$ (`observabilityReconstruction_temperedOutput_zero`, `observabilityReconstruction_temperedOutput_sub` in `Observability.lean`).
   - L755–762 state "non-singular for some $t_f > 0$" on a fixed interval $[0, t_f]$, and L801 writes "singular" instead of "non-singular"; the theorem holds for each fixed $t_f > 0$ (`isObservableOn_iff_isUnit_temperedObservabilityGramian`).
9. **Missing $\alpha > 0$, $t_f > 0$, and proof gaps in Theorem 3.5 (L855–904)**:
   Theorem 3.5 omits $\alpha > 0$ and $t_f > 0$. At $t_f = 0$, observability reduces to injectivity of $C$ (`isObservableOn_zero_iff`), and the nilpotent system `nilpotentTwoA`, `coordZeroC` has Kalman observability rank $2$ while $W_o[0, 0] = 0$ and `IsObservableOn ... 0 u` fails (`not_isObservableOn_nilpotentTwo_zero` in `GramianCounterexamples.lean`). The `.tex` proof also writes $\Gamma(\alpha j + j)$ instead of $\Gamma(\alpha j + 1)$ (L882), inverts rectangular $C E_\alpha(A t^\alpha)$ as square (L877, L899), and claims a scalar analytic coefficient $\lambda_j(t)$ is a "polynomial in $t - a$" (L883–891); the formalization uses `Matrix.forall_mulVec_pow_eq_zero_of_mittagLeffler` (`isObservableOn_iff_isObservable`).

### 5. Section 4 — Circuit & Oscillator Examples

10. **Chua's circuit (Section 4.1, L963–1125)**:
    - **Controllability determinant sign (L1001)**: The printed matrix $[B, A B, A^2 B]$ has determinant $-\delta$ (`det_chuaControllabilityMatrix`, `det_chuaControllabilityMatrix_ne` in `ChuaCircuit.lean`), not $\delta$.
    - **Non-PSD numerical Gramian tables (L1029–1033, L1100–1104) & exponent typo (L1090)**: Neither printed $3 \times 3$ table for $W_c[0, 1.5]$ ($\rho = 0.5$ and $\rho = 1$) is positive semidefinite (witnessed by $v = (0, -1, 1)^T$: $v^T M_1 v = -20.4538 < 0$ and $v^T M_2 v = -17.0142 < 0$), so neither equals the positive-definite tempered controllability Gramian (`not_posSemidef_chuaPaperPrintedMatrixOne`, `not_posSemidef_chuaPaperPrintedMatrixTwo`, `temperedControllabilityGramian_chuaNumerical_ne_printed`). Line 1090 also writes $(1.5 - \tau)^{0.6}$ instead of $(1.5 - \tau)^{-0.6}$ for $2\alpha - 2$.
    - **Zero-steering formulas Eqs. (30) and (31) (L1038–1047, L1110–1117)**: Both displayed controls apply `gramianSteeringControl`, which drives $y_0$ to $0$, not to the stated target states $[1; -3.5; 3.5]$ and $[5; 9; 15]$ (`chuaNumericalPaperControl_steers_to_zero`, `chuaNumericalPaperControls_ne_nonzero_targets`). Steering to an arbitrary target $y_1$ uses `targetSteeringControl` (`chuaNumericalTargetSteering_reaches_desired_state`).
    - **Initial-condition typo & figure/text mismatches (`L963`, `fig2.pdf`, `fig22.pdf`, `fig3.pdf`, `fig32.pdf`)**: Line 963 (Eq. (27)) prints $y(t) = y_0$ instead of $y(0) = y_0$. In the companion trajectory plots, `fig2.pdf` (Figure 2) ends near $(1.4, -3.5, 2.5)$ rather than $[1; -3.5; 3.5]$ (`L1046, 1053`), `fig22.pdf` (Figure 5) ends near $(15, 9.3, 5)$ (swapping $y_1$ and $y_3$ relative to $[5; 9; 15]$ at `L1117, 1124`), and `fig3.pdf`/`fig32.pdf` decay to $0$ at $t = 1.5$ whereas $(1.5 - t)^{-0.3}$ in Eqs. (30)–(31) generically blows up as $t \to 1.5^-$.
11. **Chua--Hartley oscillator (Section 4.2, L1167–1256)**:
    - **Incorrect $C A^2$ entries in $Q_o$ (L1250–1255)**: Row 0 of the $C A^2$ block prints spurious factors of $2$ on all $\delta$ terms ($2\delta^2/49 + 2\delta - 100/7$, $2\delta^2/7 - 2\delta + 100/7$, $2\delta - 100/7$ instead of $\delta^2/49 + \delta - 100/7$, $\delta^2/7 - \delta + 100/7$, $\delta - 100/7$), and entry $(1, 0)$ prints $2\delta^2/49 + 10\delta/7 + 1$ instead of $2\delta^2/49 + 13\delta/7 + 1$ (`chuaHartleyC_mul_A_sq`, `chuaHartleyC_mul_A_sq_ne_printed` in `ChuaHartleyOscillator.lean`). Full observability rank $3$ holds for every $\delta \in \mathbb{R}$ already from $C$ and $C A$ (`isObservable_chuaHartley`, `observabilityRank_chuaHartley`).
    - **Minor notation typos**: L1196 prints $y(t) = y_0$ instead of $y(0) = y_0$, and L1167, L1184 print ${}_0 {}^T D_0^{\alpha, \rho}$ instead of ${}^T D_0^{\alpha, \rho}$.
