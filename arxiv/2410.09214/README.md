# Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Gui-Qiang G. Chen, Christopher Irving, and Monica Torres**, *Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes* (`arXiv:2410.09214v1`).

All definitions, lemmas, propositions, theorems, corollaries, examples, and counterexamples across Sections 2–12 of `arXiv:2410.09214v1` are formalized in `namespace Papers.arxiv_2410_09214` across 41 leaf modules in `Papers/arxiv_2410_09214/`, and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes*
- **Author(s)**: Gui-Qiang G. Chen, Christopher Irving, Monica Torres
- **Copyright**: Copyright © 2024 Gui-Qiang G. Chen, Christopher Irving, Monica Torres (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.09214 (`arXiv:2410.09214v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Architecture

The paper establishes a one-to-one correspondence between extended divergence-measure vector fields $\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$ on an open set $\Omega \subseteq \mathbb{R}^n$ and axiomatic Cauchy fluxes $\mathcal{F}$ governed by Radon balance and boundary-collar domination, together with interior and up-to-the-boundary Gauss–Green formulas and applications to continuum balance laws and entropy solutions of hyperbolic systems of conservation laws.

| Paper section (`arXiv:2410.09214v1`) | Modules in `Papers/arxiv_2410_09214/` | Principal declarations (`Papers.arxiv_2410_09214.*`) |
| :--- | :--- | :--- |
| **§2** Preliminaries, $\mathcal{DM}^{\mathrm{ext}}(\Omega)$, product rule, normal traces | `Preliminaries`, `Defs`, `W1pMultiplier`, `ProductRule`, `NormalTraceSupport`, `GlobalExistence` | `IsExtendedDivMeasure`, `divMeasure`, `IsLpDivMeasure`, `HasNormalTraceMeasure`, `isExtendedDivMeasure_w1pTop_smul`, `divMeasure_w1pTop_smul`, `normalTraceW1Infty`, `exists_isExtendedDivMeasure_neg_divMeasure_eq` |
| **§3** Level-set disintegration of Radon measures | `LevelDisintegration` | `IsLevelSetDisintegration`, `exists_isLevelSetDisintegration`, `IsLevelSetDisintegration.apply_inter_Ioo_frontierDist`, `IsLevelSetDisintegration.apply_inter_parallelSet_diff_closure` |
| **§4** Parallel-set traces and Gauss–Green formula on $\mathcal{O}_\mu$ | `AdaptedOpenSets`, `BoundaryDistPairing`, `TraceParallelSlices`, `TraceDisintegration` | `collarLimInf`, `collarLimSup`, `adaptedOpenClass`, `strongAdaptedOpenClass`, `IsCollarWeakStarLimit`, `exists_isLevelSetDisintegration_anzellottiPairingFrontierDist`, `exists_normalTraceMeasure_parallelSet`, `existsUnique_hasNormalTraceMeasure_of_collarLimInf_lt_top` |
| **§5** Localization of normal traces and counterexamples | `TraceLocalization`, `LocalizationExamples`, `SlitDiskExample` | `normalTraceMeasure_restrict_inter_frontier_eq_of_inter_eq`, `normalTraceMeasure_restrict_maximalLocalisationSet_eq`, `whitneyMeasure`, `whitneyCubeTraceMeasure_restrict_ne_halfSpace`, `exists_subset_and_inter_frontier_eq_and_normalTrace_restrict_ne` |
| **§6** Cauchy fluxes and classical Cauchy tetrahedron theorem | `CauchyFluxBasic`, `PolytopeBoundary`, `CauchyTetrahedron` | `IsCauchyFlux`, `cauchyFluxMeasure`, `cauchy_tetrahedron`, `cauchy_tetrahedron_unique`, `existsUnique_representing_divMeasureField_of_isCauchyFlux` |
| **§7** Collar intersections, cube skeletons, and cube face localization | `CollarIntersection`, `CubeSkeleton`, `CauchyFluxDisintegration`, `CauchyFluxExtension`, `HyperplaneGoodSets`, `CauchyFluxCubes`, `CauchyFluxCubeSlices`, `CauchyFluxHyperplanes` | `collarWeakStarLimit_biInter_le_sum`, `HasNullCubeTwoSkeleton`, `extendedCauchyFluxMeasure`, `complementCauchyFluxMeasure`, `cauchyFlux_openCube_eq_sum_faces`, `exists_null_set_cube_flux_continuity`, `integrable_hyperplaneFluxMap`, `cauchyFluxMeasure_openCube_eq_sum_pos_faces` |
| **§8** Representing field construction, global recovery, uniqueness | `CauchyFluxConstruction`, `CauchyFluxGlobalRecovery`, `CauchyFluxUniqueness` | `constructedFluxField`, `exists_representing_vectorMeasure_of_isCauchyFlux`, `isExtendedDivMeasure_and_divMeasure_constructedFluxField`, `cauchyFlux_frontier_eq_normalTrace_constructedFluxField`, `hyperplane_disintegration_of_isExtendedDivMeasure`, `eq_constructedFluxField_of_forall_hasNormalTraceMeasure` |
| **§9** Good-cube unions, local recovery, and parallel-set flux limits | `CauchyFluxGoodCubes`, `CauchyFluxGoodCubeUnions`, `CauchyFluxLocalRecovery`, `CauchyFluxConsequences` | `exists_isGoodCubeShift`, `goodCubeUnion_recovery`, `local_recovery_constructedFluxField`, `cauchyFlux_eq_neg_complementCauchyFluxMeasure`, `tendsto_cauchyFlux_parallelSet_frontier` |
| **§§10–11** Up-to-the-boundary Gauss–Green, extended Cauchy fluxes, Hahn–Banach characterization | `ExtendedTraceSupport`, `ExtendedFrontierDistPairing`, `ExtendedTraceApprox`, `ExtendedLocalization`, `ExtendedCauchyFlux`, `ExtendedCauchyFluxRecovery` | `extendedNormalTraceLipschitzDual`, `exists_isLevelSetDisintegration_extendedFrontierDistPairing`, `exists_extendedNormalTraceMeasure_parallelSet`, `HasExtendedNormalTraceMeasure`, `IsExtendedCauchyFlux`, `existsUnique_representing_divMeasureField_of_isExtendedCauchyFlux`, `existsUnique_extension_isCauchyFlux_to_isExtendedCauchyFlux`, `isExtendedDivMeasure_and_neg_divMeasure_eq_iff_exists_extension` |
| **§12** Continuum balance laws, Fuglede representation, conservation laws, entropy dissipation | `BalanceLaws`, `ConservationLaws`, `EntropyShockExample` | `IsProductionFunctional`, `existsUnique_productionMeasure`, `IsVectorCauchyFlux`, `representing_matrixExtendedDivMeasure_of_isVectorCauchyFlux`, `balance_law_iff_div_pde_system`, `weak_rankine_hugoniot_matrixExtendedDivMeasure`, `IsEntropySolution`, `entropy_balance_law`, `entropySolution_normalTrace_continuity_and_shock_jump` |

## Formalization Notes

During formalization of `arXiv:2410.09214v1`, several minor statement discrepancies and technical hypotheses were identified (including interior vs. exterior normal sign conventions in explicit examples, countable-exhaustion / non-critical-level / endpoint-exclusion hypotheses, the exterior-complement collar inequality in Lemma 7.4, Euclidean vs. $\ell^\infty$ parallel-set cube coverings, ambient vs. interior open localization sets for extended Cauchy fluxes on $\overline{\mathcal{O}}_\mu$, $\widetilde{\mu}$-null boundary excision in Fuglede's open-set measure extension, and space-time sign conventions for Cauchy entropy fluxes). Each item below documents the adjustment alongside its repaired Lean statement and, where applicable, a compiling counterexample theorem proved under standard Lean axioms.

---

### 1. Lemma 2.2 (Section 2.1): Countable Exhaustion Hypothesis in $\pi$-System Measure Coincidence

- **Source statement**: Lemma 2.2 states that if $\mu_1, \mu_2 \in \mathcal{M}(X; \mathbb{R}^m)$ agree on a family $\mathcal{A}$ closed under finite intersections that generates $\mathcal{B}(X)$, then $\mu_1 = \mu_2$ (citing Proposition 1.8 of Ambrosio, Fusco, and Pallara, *Functions of Bounded Variation and Free Discontinuity Problems*).
- **Formalization note**: Proposition 1.8 of Ambrosio–Fusco–Pallara includes the hypothesis that $\mathcal{A}$ contains a countable sequence $(B_k)$ exhausting $X$ (or a carrier set on which both measures are concentrated). Without an exhausting sequence in $\mathcal{A}$, the $\pi$-system $\mathcal{A} = \{A \subseteq \mathbb{R}^2 : A\text{ Borel},\, 0 \notin A\}$ generates $\mathcal{B}(\mathbb{R}^2)$, yet the zero measure and $\delta_0$ agree identically on $\mathcal{A}$.
- **Counterexample & repair**:
  - Counterexample (`n = 2`): `Papers.arxiv_2410_09214.exists_signedMeasure_ne_of_eq_on_piSystem_generating` (`Preliminaries.lean`).
  - Repaired theorems: `Papers.arxiv_2410_09214.measure_eq_of_eq_on_piSystem_exhausting`, `Papers.arxiv_2410_09214.signedMeasure_eq_of_eq_on_piSystem_exhausting`, and `Papers.arxiv_2410_09214.vectorMeasure_eq_of_eq_on_piSystem_exhausting` (`Preliminaries.lean`).

---

### 2. Example 2.13 (Section 2.2): Interior vs. Exterior Normal Sign on $\partial\overline{Q}$

- **Source statement**: For the divergence-free line-concentration field $\mathbf{F} = e_1\,\mathcal{H}^1 \mathbin{\llcorner} \{x_2 = 0\}$ on $\mathbb{R}^2$ and the closed unit square $\overline{Q} = [0, 1]^2$, Example 2.13 writes $(\mathbf{F} \cdot \nu)_{\partial\overline{Q}} = \delta_{(1, 0)} - \delta_{(0, 0)}$.
- **Formalization note**: Definition 2.4 (Eq. 2.13) defines $\langle \mathbf{F} \cdot \nu, \phi \rangle_{\partial E} := -\int_E \nabla\phi \cdot \mathrm{d}\mathbf{F} - \int_E \phi\,\mathrm{d}(\mathrm{div}\,\mathbf{F})$, which corresponds to the *interior* unit normal $\nu$ (Remark 2.5). Evaluating $-\int_0^1 \partial_1\phi(t, 0)\,\mathrm{d}t = \phi(0, 0) - \phi(1, 0)$ gives $(\mathbf{F} \cdot \nu)_{\partial\overline{Q}} = \delta_{(0, 0)} - \delta_{(1, 0)}$, while the jump conclusion $(\mathbf{F} \cdot \nu)_{\partial\overline{Q}} \neq (\mathbf{F} \cdot \nu)_{\partial Q} = 0$ holds unchanged.
- **Counterexample & repair**:
  - Disproof of exterior sign under Definition 2.4 (`n = 2`): `Papers.arxiv_2410_09214.not_hasNormalTraceMeasure_closure_unitSquare_exteriorSign` (`GlobalExistence.lean`).
  - Interior-normal trace & jump theorems: `Papers.arxiv_2410_09214.hasNormalTraceMeasure_closure_unitSquare` and `Papers.arxiv_2410_09214.concentrationJumpMeasure_ne_zero` (`GlobalExistence.lean`).

---

### 3. Theorem 3.1 (Section 3 Disintegration Slice Formula): Critical Values of $\overline{U^{t_2}}$

- **Source statement**: Theorem 3.1 writes $\mu(A \cap U^{t_1} \setminus \overline{U}^{t_2}) = \int_{t_1}^{t_2} \int_{d^{-1}(t)} \chi_A(x)\,\mathrm{d}\mu_t(x)\,\mathrm{d}\tau(t)$ for $0 < t_1 < t_2$ (and Eq. 3.6 in the proof interchanges $t_1, t_2$ in $U^{t_2} \setminus \overline{U}^{t_1}$).
- **Formalization note**: At a critical distance $t_2$ where $\partial U^{t_2} \subsetneq d_U^{-1}(t_2)$ (such as the center $x_0 = (5, 0)$ of $B_1(5, 0)$ in $U = B_3(0, 0) \cup B_1(5, 0) \subset \mathbb{R}^2$ at $t_2 = 1$), points of $d_U^{-1}(t_2) \setminus \overline{U^{t_2}}$ remain in $U^{t_1} \setminus \overline{U^{t_2}}$, so an atom of $\tau$ at $t_2$ makes the left-hand side strictly exceed the open-interval integral over $(t_1, t_2)$.
- **Counterexample & repair**:
  - Counterexample (`n = 2`): `Papers.arxiv_2410_09214.exists_counterexample_disintegration_slice_closure` (`LevelDisintegration.lean`).
  - Repaired theorems: `Papers.arxiv_2410_09214.IsLevelSetDisintegration.apply_inter_Ioo_frontierDist` (for $\{x \in U : t_1 < d_U(x) < t_2\}$) and `Papers.arxiv_2410_09214.IsLevelSetDisintegration.apply_inter_parallelSet_diff_closure` (assuming $\tau(\{t_2\}) = 0$ or $\partial U^{t_2} = d_U^{-1}(t_2)$, which holds outside a countable set of $t_2 > 0$).

---

### 4. Example 5.1 (Section 5, Eqs. 5.5–5.7 & 5.18–5.19): Interior vs. Exterior Normal Signs at the Corner Singularity

- **Source statement**: For the Whitney radial singular field $\mathbf{F}(x_1, x_2) = (x_1, x_2)/(x_1^2 + x_2^2)$ (with $\mathrm{div}\,\mathbf{F} = 2\pi\delta_0$) on the half-space $H = \{x_1 > 0\} = (0, \infty) \times \mathbb{R}$ and $Q = (0, 1)^2$ inside $\Omega = B_4(0) \subseteq \mathbb{R}^2$, Eqs. (5.5)–(5.7) and (5.18)–(5.19) write $(\mathbf{F} \cdot \nu)_{\partial H} = -\pi\delta_0$ and $(\mathbf{F} \cdot \nu)_{\partial Q} = -\frac{\pi}{2}\delta_0 + (\mathbf{F} \cdot \nu_{\partial Q})\,\mathcal{H}^1 \mathbin{\llcorner} \partial Q$.
- **Formalization note**: Under Definition 2.4's interior normal convention (Eq. 2.13), integration by parts on $H$ and $Q$ yields $+\pi\delta_0$ and $+\frac{\pi}{2}\delta_0 + (\mathbf{F} \cdot \nu_{\partial Q})\,\mathcal{H}^1 \mathbin{\llcorner} \partial Q$, preserving Example 5.1's central conclusion that $(\mathbf{F} \cdot \nu)_{\partial Q} \mathbin{\llcorner} (A \cap \partial Q \cap \partial H) \neq (\mathbf{F} \cdot \nu)_{\partial H} \mathbin{\llcorner} (A \cap \partial Q \cap \partial H)$ on $\partial Q \cap \partial H$ and on $B_r(0) \cap \partial Q \cap \partial H$ for every $r > 0$ because $\frac{\pi}{2}\delta_0 \neq \pi\delta_0$.
- **Counterexample & repair**:
  - Disproofs of exterior signs (`n = 2`): `Papers.arxiv_2410_09214.not_hasNormalTraceMeasure_whitneyMeasure_coordHalfSpacePos_neg`, `Papers.arxiv_2410_09214.not_hasNormalTraceMeasure_whitneyMeasure_unitSquare_negCorner`, and `Papers.arxiv_2410_09214.not_hasNormalTraceMeasure_whitneyMeasure_unitSquare_exteriorSign` (`LocalizationExamples.lean`).
  - Interior-normal traces & localization failure: `Papers.arxiv_2410_09214.hasNormalTraceMeasure_whitneyMeasure_coordHalfSpacePos`, `Papers.arxiv_2410_09214.hasNormalTraceMeasure_whitneyMeasure_unitSquare`, and `Papers.arxiv_2410_09214.whitneyCubeTraceMeasure_restrict_ne_halfSpace` (`LocalizationExamples.lean`).

---

### 5. Lemma 7.3 (Section 7.1): Parallel-Set Boundary Atoms Along Sequential Collar Weak-* Limits

- **Source statement**: Lemma 7.3(i) states that for any sequence $\varepsilon_k \to 0^+$ along which the collar scaled measures of $U_1, \dots, U_N \in \mathcal{O}_\mu$ and $U_1 \cap \dots \cap U_N \in \mathcal{O}_\mu$ converge weakly-* to $\nu_1, \dots, \nu_N$ and $\nu$, one has $\nu(S) \le \sum_i \nu_i(S \cap \partial U_i \cap \bigcap_{j \neq i} \overline{U_j})$.
- **Formalization note**: Because $\overline{(U_1 \cap U_2)^\varepsilon}$ can be strictly smaller than $\overline{U_1^\varepsilon} \cap \overline{U_2^\varepsilon}$ at interior local maxima of $\mathrm{dist}(\cdot, \partial(U_1 \cap U_2))$ lying in $\partial(U_1^\varepsilon) \cap \partial(U_2^\varepsilon)$, a sparse sequence $\varepsilon_k \to 0^+$ on which $\mu$ places atoms along $\partial(U_1^{\varepsilon_k}) \cap \partial(U_2^{\varepsilon_k})$ can produce positive mass in $\nu$ while $\nu_1 = \nu_2 = 0$. Whenever either $\mu(\Omega \cap \partial(U_i^{\varepsilon_k})) = 0$ for all $k$ (which can always be chosen on a subsequence since $\{r > 0 : \mu(\Omega \cap \partial(U_i^r)) > 0\}$ is countable) or the continuous collar weak-* limit as $\varepsilon \to 0^+$ exists, both parts (i) and (ii) of Lemma 7.3 hold.
- **Counterexample & repair**:
  - Counterexamples: `Papers.arxiv_2410_09214.exists_collarWeakStarLimit_inter_gt_sum_dim2` (`n = 2`, `EntropyShockExample.lean`) and `Papers.arxiv_2410_09214.exists_collarWeakStarLimit_inter_gt_sum` (`n = 1`, `CollarIntersection.lean`).
  - Repaired theorems & countable-avoiding subsequence: `Papers.arxiv_2410_09214.exists_isCollarWeakStarLimit_avoiding_countable` (`AdaptedOpenSets.lean`), `Papers.arxiv_2410_09214.collarWeakStarLimit_biInter_le_sum`, `Papers.arxiv_2410_09214.collarWeakStarLimit_biUnion_le_sum`, `Papers.arxiv_2410_09214.collarWeakStarLimit_iInter_le_sum_of_nhdsWithin`, and `Papers.arxiv_2410_09214.collarWeakStarLimit_iUnion_le_sum_of_nhdsWithin` (`CollarIntersection.lean`).

---

### 6. Lemma 7.4 (Section 7.1): Exterior Complement Collar Weak-* Limit Inequality

- **Source statement**: Lemma 7.4 applies the level-set disintegration $\mu \mathbin{\llcorner} U = \mathcal{L}^1 \mathbin{\llcorner} (0, \infty) \otimes_{\partial U^t} \mu_t + \tau_{\mathrm{sing}} \otimes_{\partial U^t} \tilde{\mu}_t$ of a nonnegative Radon measure $\mu$ on an open set $U$ and asserts that, for $\mathcal{L}^1$-a.e. $t > 0$, both $U^t$ and its exterior complement $(\overline{U^t})^{\mathrm{c}}$ have $\mu_t$ as their collar weak-* limit.
- **Formalization note**: For $\mathcal{L}^1$-a.e. $t > 0$, the interior collar weak-* limit of $U^t$ equals $\mu_t$ (and for coordinate half-spaces $H_{j,+}^t$ and $H_{j,-}^t$, both sides converge weakly-* to the same slice measure). For the exterior complement $(\overline{U^t})^{\mathrm{c}}$ of a general open set $U$, however, the exterior collar weak-* limit $\nu$ can be strictly smaller than $\mu_t$ (so equality $\nu = \mu_t$ fails in general). The formalization establishes the sharp domination bound $\nu \le \mu_t$—which suffices for all downstream total-variation estimates—paired with an explicit counterexample refuting $\nu = \mu_t$.
- **Counterexample & repair**:
  - Counterexample: `Papers.arxiv_2410_09214.exists_complement_collarWeakStarLimit_ne_slice`.
  - Repaired theorems: `Papers.arxiv_2410_09214.ae_tendstoWeakStarOn_parallelSet_of_disintegration`, `Papers.arxiv_2410_09214.exists_ae_collarWeakStarLimit_parallelSet`, and `Papers.arxiv_2410_09214.ae_tendstoWeakStarOn_coordHalfSpace`.

---

### 7. Lemma 7.13 (Section 7.3): Endpoint Jumps of Cube Hyperplane Slice Fluxes

- **Source statement**: Lemma 7.13 chooses an $\mathcal{L}^1$-null set $\mathcal{N}_{j,Q} \subset (a_j, b_j)$ and asserts that $t \mapsto \mathcal{F}_{H_{j,+}^t}(Q \cap \partial H_{j,+}^t)$ is continuous on $\mathbb{R} \setminus \mathcal{N}_{j,Q}$.
- **Formalization note**: Outside $(a_j, b_j)$, $Q \cap \partial H_{j,+}^t = \emptyset$ so the slice flux vanishes, whereas inside $(a_j, b_j)$ a divergence-free horizontal filament flux in $\mathbb{R}^2$ has constant slice flux $-1$, creating jump discontinuities at the endpoints $t = a_j, b_j$ unless $\{a_j, b_j\} \subseteq \mathcal{N}_{j,Q}$ (a two-point $\mathcal{L}^1$-null set).
- **Counterexample & repair**:
  - Counterexample (`n = 2`): `Papers.arxiv_2410_09214.exists_cauchyFlux_openCube_not_continuousOn_compl_subset_Ioo` (`CauchyFluxUniqueness.lean`).
  - Repaired theorem: `Papers.arxiv_2410_09214.exists_null_set_cube_flux_continuity` (`CauchyFluxCubeSlices.lean`).

---

### 8. Theorem 9.1 Proof Step 3 (Section 9.1): Euclidean vs. $\ell^\infty$ Parallel-Set Cube Covering

- **Source statement**: Step 3 of the proof of Theorem 9.1 states that for every open $A \subseteq \Omega^\varepsilon$ and $x \in A$, there exists $Q(a, b) \Subset \Omega$ with $a, b \in \mathbb{Q}^n$ such that $x \in Q(a, b)^\varepsilon \Subset A$.
- **Formalization note**: For an axis-aligned cube $Q(a, b) \subseteq \mathbb{R}^n$, the Euclidean parallel set $Q(a, b)^\varepsilon$ shrinks each coordinate interval by $\varepsilon$, so its corners lie at Euclidean distance $\sqrt{n}\,\varepsilon$ from the corners of $Q(a, b)$. On the planar disk $\Omega = B_2(0) \subset \mathbb{R}^2$ at $\varepsilon = 11/10$, $x = (4/5, 0) \in \Omega^\varepsilon$ belongs to no $Q(a, b)^\varepsilon$ with $Q(a, b) \Subset \Omega$. Covering open subsets of $\Omega^{\sqrt{n}\,\varepsilon}$ (or fixing $\varepsilon > 0$ after shrinking rational cubes directly inside $A$) suffices to generate $\mathcal{B}(\mathbb{R}^n)$ as $\varepsilon \to 0^+$ and proves Theorem 9.1 in full.
- **Counterexample & repair**:
  - Counterexample (`n = 2`): `Papers.arxiv_2410_09214.exists_mem_parallelSet_ball_not_mem_parallelSet_openCube` (`CauchyFluxLocalRecovery.lean`).
  - Repaired covering & Theorem 9.1: `Papers.arxiv_2410_09214.exists_rat_openCube_parallelSet_mem_of_subset_parallelSet_sqrt` and `Papers.arxiv_2410_09214.local_recovery_constructedFluxField` (`CauchyFluxLocalRecovery.lean`).

---

### 9. Section 10.1 Equation (10.2) & Section 10.2 Ambient Boundary Concentration

- **Source statement**:
  1. Equation (10.2) writes $\langle \mathbf{F} \cdot \nu, \mathbf{1}_\Omega \rangle_{\partial U} = (\mathrm{div}\,\mathbf{F})(U)$ for measurable $U \subseteq \Omega$.
  2. Section 10.2 represents $(\mathbf{F} \cdot \nu)_{\partial U}$ as a Radon measure on $\partial U$ for $U \in \overline{\mathcal{O}}_\mu$ (where $U \subseteq \Omega$ is no longer required to satisfy $U \Subset \Omega$).
- **Formalization note**:
  1. Definition 10.1 defines $\langle \mathbf{F} \cdot \nu, \phi \rangle_{\partial E} := -\int_E \mathrm{d}\overline{\nabla\phi \cdot \mathbf{F}} - \int_E \phi\,\mathrm{d}(\mathrm{div}\,\mathbf{F})$ (interior unit normal, matching Corollary 2.9, Eq. 2.31). Since $\overline{\nabla\mathbf{1}_\Omega \cdot \mathbf{F}} = 0$, Definition 10.1 gives $\langle \mathbf{F} \cdot \nu, \mathbf{1}_\Omega \rangle_{\partial U} = -(\mathrm{div}\,\mathbf{F})(U)$, with a minus sign.
  2. When $\partial U$ meets $\partial\Omega$ (e.g. $U = \Omega = B_1(0) \subset \mathbb{R}^2$), testing only against interior test functions $\phi \in C_{\mathrm{c}}^1(\Omega)$ as in Definition 2.4 forces the zero measure to represent the interior functional on $U = \Omega$, whereas testing against ambient $\phi \in C_{\mathrm{c}}^1(\mathbb{R}^n)$ (`HasExtendedNormalTraceMeasure`) captures boundary mass on $\partial\Omega$ and agrees with `HasNormalTraceMeasure` whenever $U \Subset \Omega$.
- **Counterexample & repair**:
  - Counterexamples (`n = 2`): `Papers.arxiv_2410_09214.exists_extended_balance_law_missing_minus_counterexample_dim_two` and `Papers.arxiv_2410_09214.exists_hasNormalTraceMeasure_zero_not_hasExtendedNormalTraceMeasure_self` (`ExtendedLocalization.lean`; general-$n$ witness `Papers.arxiv_2410_09214.exists_extended_balance_law_missing_minus_counterexample` in `ExtendedTraceSupport.lean`).
  - Repaired definitions & identities: `Papers.arxiv_2410_09214.normalTraceW1Infty_w1pTopOne` (`ProductRule.lean`), `Papers.arxiv_2410_09214.HasExtendedNormalTraceMeasure`, and `Papers.arxiv_2410_09214.hasExtendedNormalTraceMeasure_iff_hasNormalTraceMeasure` (`ExtendedLocalization.lean`).

---

### 10. Definition 10.6 & Theorem 10.7 (Section 10.2): Ambient Open Localization Sets $A \subseteq \mathbb{R}^n$

- **Source statement**: Definition 10.6 defines an extended Cauchy flux by requiring (i) balance on all open $U \subseteq \Omega$ and (ii) properties (i)–(iii) of Definition 6.4 with $\mathcal{O}_\mu$ replaced by $\overline{\mathcal{O}}_\mu$. In Definition 6.4(ii), the localization open set satisfies $A \subset \Omega$.
- **Formalization note**: When $U \in \overline{\mathcal{O}}_\mu$ reaches $\partial\Omega$ (for instance $U = \Omega = (0, 1)^2 \subset \mathbb{R}^2$), $A \cap \partial\Omega = \emptyset$ for every open $A \subseteq \Omega$, so restricting localization to $A \subseteq \Omega$ leaves zero-sum dipole measures on $\partial\Omega$ unconstrained and allows distinct extended Cauchy fluxes to restrict to the same interior Cauchy flux. Quantifying localization over all open $A \subseteq \mathbb{R}^n$ (matching Theorem 10.5 and the proof of Theorem 10.7) yields both local recovery (Eq. 10.19) and unique extension in Theorem 10.7 (Eq. 10.18).
- **Counterexample & repair**:
  - Counterexample (`n = 2`): `Papers.arxiv_2410_09214.exists_two_literal_extendedCauchyFluxes_same_cauchyFlux_dim_two` (`ExtendedCauchyFlux.lean`).
  - Repaired carrier & Theorem 10.7: `Papers.arxiv_2410_09214.IsExtendedCauchyFlux` (`ExtendedCauchyFlux.lean`), `Papers.arxiv_2410_09214.existsUnique_representing_divMeasureField_of_isExtendedCauchyFlux`, and `Papers.arxiv_2410_09214.existsUnique_extension_isCauchyFlux_to_isExtendedCauchyFlux` (`ExtendedCauchyFluxRecovery.lean`).

---

### 11. Section 12.1 Fuglede Open-Set Measure Extension (Eqs. 12.1–12.3): Boundary-Null Excision

- **Source statement**: Section 12.1 states that an open-set production functional $\mathcal{P}$ satisfying finite disjoint open additivity (12.1) and $|\mathcal{P}(U)| \le \widetilde{\mu}(U)$ (12.2) for open $U \Subset \Omega$ extends uniquely to a Radon measure $\sigma \in \mathcal{M}(\Omega; \mathbb{R}^N)$ with $\mathcal{P}(U) = \sigma(U)$ (citing Fuglede 2005).
- **Formalization note**: Disjoint open sets cannot separate two points inside a connected open set without leaving a boundary set inside $U$: on $\Omega = (0, 1)^2 \subset \mathbb{R}^2$ with $\widetilde{\mu} = \delta_{(1/3, 1/2)} + \delta_{(2/3, 1/2)}$, setting $\mathcal{P}(U) = 1$ when both points lie in the same connected component of $U$ (and $0$ otherwise) satisfies (12.1)–(12.2) yet admits no representing measure. Including $\widetilde{\mu}$-null boundary excision ($\mathcal{P}(U) = \mathcal{P}(U \setminus K)$ when $K \subset U$ is compact in $\Omega$ with $\widetilde{\mu}(K) = 0$, which holds automatically for every Radon measure and every Cauchy-flux balance functional) yields existence, uniqueness, and $\sigma \ll \widetilde{\mu}$.
- **Counterexample & repair**:
  - Counterexample (`n = 2`): `Papers.arxiv_2410_09214.exists_isProductionFunctionalLiteral_no_measure_dim_two` (`BalanceLaws.lean`).
  - Repaired carrier & theorem: `Papers.arxiv_2410_09214.IsProductionFunctional`, `Papers.arxiv_2410_09214.isProductionFunctional_of_signedMeasures`, and `Papers.arxiv_2410_09214.existsUnique_productionMeasure` (`BalanceLaws.lean`).

---

### 12. Section 12.3 Definition 12.3, Equation (12.16), & Theorem 12.4: Cauchy Entropy Flux Sign and Space-Time Subset Sign

- **Source statement**: In Definition 12.3, Equation (12.16) defines $\mathcal{F}_U^\eta(S) := -((\eta(\mathbf{u}), \mathbf{q}(\mathbf{u})) \cdot \nu)_{\partial U}(S)$, and Theorem 12.4 states both $\mathcal{F}_U^\eta(S) \ge 0$ for Borel $S \subseteq \partial U$ and $\mathcal{F}_U^\eta(\partial U) = \sigma_\eta(U) \ge 0$.
- **Formalization note**:
  1. Because Definition 2.4's normal trace already uses the *interior* unit normal $\nu_U$, $((\eta(\mathbf{u}), \mathbf{q}(\mathbf{u})) \cdot \nu)_{\partial U}(\partial U) = -\mathrm{div}(\eta(\mathbf{u}), \mathbf{q}(\mathbf{u}))(U) = +\sigma_\eta(U) \ge 0$; inserting an extra minus sign in Eq. (12.16) gives $-\sigma_\eta(U) \le 0$.
  2. On a space-time cylinder $U = (t_1, t_2) \times V \Subset \Omega \subseteq \mathbb{R}^{m+1}$, the interior time-normal is $+1$ at $t = t_1$ and $-1$ at $t = t_2$, so even for a stationary Lax shock of inviscid Burgers' equation $u_t + (u^2/2)_x = 0$ on $(-2, 2)^2 \subset \mathbb{R}^2$ with strictly convex entropy $\eta(u) = u^2/2 > 0$, the initial and final horizontal faces of $U = (-1, 1)^2$ carry opposite nonzero fluxes $\pm 1$, whereas the total boundary entropy flux $\mathcal{F}_U^\eta(\partial U) = \sigma_\eta(U) \ge 0$ holds unconditionally.
  3. Moreover, Section 12.3 derives local $\mathcal{DM}^{\mathrm{ext}}_{\mathrm{loc}}(\Omega)$ regularity rather than global $\mathcal{DM}^{\mathrm{ext}}(\Omega)$ regularity from the Lax entropy inequality (12.14). Accordingly, `entropy_balance_law` and `entropySolution_normalTrace_continuity_and_shock_jump` assume no global `IsExtendedDivMeasure Ω G_η` hypothesis, deriving local `IsExtendedDivMeasure W (G_η.restrict W)` and nonnegative entropy dissipation $\sigma_{\eta, W} = -\mathrm{div}_W(G_\eta \mathbin{\llcorner} W) \ge 0$ directly on every intermediate open set $U \Subset W \Subset \Omega$ via `existsUnique_entropyDissipationMeasure_on_compactlyContained` (with `W`-independence and global consistency established in `cauchyEntropyFlux_restrict_eq_of_isNonpositiveDivDist`, `cauchyFluxMeasure_cauchyEntropyFlux_restrict_eq_of_isNonpositiveDivDist`, `entropyDissipation_restrict_eq_of_isNonpositiveDivDist`, and `complementCauchyFluxMeasure_cauchyEntropyFlux_restrict_open_eq`).
- **Counterexample & repair**:
  - Counterexample (`n = 2`): `Papers.arxiv_2410_09214.exists_burgers_stationary_shock_sign_and_subset_counterexample_dim_two` (`EntropyShockExample.lean`).
  - Repaired definition, local compatibility, & Theorems 12.4–12.5: `Papers.arxiv_2410_09214.cauchyEntropyFlux`, `Papers.arxiv_2410_09214.isCauchyFlux_cauchyEntropyFlux`, `Papers.arxiv_2410_09214.isCauchyFlux_cauchyEntropyFlux_on_compactlyContained`, `Papers.arxiv_2410_09214.entropy_balance_law`, and `Papers.arxiv_2410_09214.entropySolution_normalTrace_continuity_and_shock_jump` (`ConservationLaws.lean`).
