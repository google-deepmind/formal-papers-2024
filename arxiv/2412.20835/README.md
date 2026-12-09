# Formalization of *A Constructive Approach to Complete Spaces* (`arXiv:2412.20835v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two statement discrepancies encountered while formalizing Valery Isaev,
*"A Constructive Approach to Complete Spaces"* (`arXiv:2412.20835v1`, `cover-spaces.tex`), together
with the corresponding counterexamples and sharp positive statements formalized under standard Lean
axioms inside `namespace Papers.arxiv_2412_20835`.

---

### 1. Forward Equality in Lemma 7.2 (`lem:locale-cauchy`, `cover-spaces.tex`, lines 1470–1480)

- **Source version and location**: `arXiv:2412.20835v1`, Section 7 (*Locales*), Lemma 7.2
  (`lem:locale-cauchy`, `cover-spaces.tex` lines 1470–1480).
- **Source statement**: For any locale $M$, a collection $D$ of subsets of $P(M)$ is a Cauchy cover
  if and only if $D = \{ \varepsilon^*(a) \mid a \in C \}$ for some subset of opens $C \subseteq O_M$
  such that $\bigvee C = \top$. In the forward direction (lines 1477–1480), given a Cauchy cover
  $D$, the proof sets $D' = \{ \varepsilon_*(U) \mid U \in D \}$ and concludes from
  $\bigvee D' = \top$ that $D = \{ \varepsilon^*(a) \mid a \in D' \}$.
- **Note**: Because $\varepsilon^* \dashv \varepsilon_*$ is an adjunction rather than an
  equivalence on arbitrary subsets of $P(M)$, its counit satisfies
  $\varepsilon^*(\varepsilon_*(U)) \subseteq U$, with strict inclusion whenever
  $U \notin \mathrm{range}(\varepsilon^*)$. Since $\mathcal{C}_{P(M)}$ is closed under enlargement
  and refinement (`(CE)`), a Cauchy cover $D$ of $P(M)$ can include subsets outside
  $\mathrm{range}(\varepsilon^*)$ alongside sets whose $\varepsilon_*$-images join to $\top$.
  Specifically, for the open-set locale $M = \mathrm{Locale.of}(\mathcal{O}(\mathbb{R}))$ of the
  Euclidean real line, the two-element cover $D = \{ \{\mathrm{pt}_0\}, P(M) \}$ (where
  $\mathrm{pt}_0 \in P(M)$ is the completely prime open-neighborhood filter of $0 \in \mathbb{R}$)
  satisfies $\varepsilon_*(P(M)) = \top$ and is therefore a Cauchy cover of $P(M)$, whereas
  $\{\mathrm{pt}_0\}$ is not of the form $\varepsilon^*(U)$ for any open set
  $U \in \mathcal{O}(\mathbb{R})$ (every open neighborhood of $0$ in $\mathbb{R}$ contains a
  nonzero real $x \neq 0$, whose point $\mathrm{pt}_x \neq \mathrm{pt}_0$ also belongs to
  $\varepsilon^*(U)$).
- **Formalized statements and counterexample (`Papers/arxiv-2412.20835/Locales.lean`)**:
  - **Counterexample**:
    `Papers.arxiv_2412_20835.not_exists_sSup_eq_top_and_eq_image_localeEpsUpper_opens_real`
    (with helper
    `Papers.arxiv_2412_20835.singleton_localePoint_notMem_range_localeEpsUpper_opens_real`)
    proves on $M = \mathrm{Locale.of}(\mathcal{O}(\mathbb{R}))$ that
    $D = \{ \{\mathrm{pt}_0\}, \mathrm{univ} \}$ satisfies `IsCauchyCover D` while no
    $C \subseteq \mathcal{O}(\mathbb{R})$ satisfies `sSup C = ⊤ ∧ D = localeEpsUpper '' C`.
  - **Unconditional backward implication** (the direction used in all downstream arguments of
    Section 7, at lines 1522, 1551, 1634, and 1667):
    `Papers.arxiv_2412_20835.isCauchyCover_image_localeEpsUpper` proves that `sSup C = ⊤`
    implies `IsCauchyCover (localeEpsUpper '' C)` for every locale $M$.
  - **Sharp characterization**:
    `Papers.arxiv_2412_20835.isCauchyCover_localePoint_iff_exists_refines` proves that `D` is a
    Cauchy cover of $P(M)$ if and only if there exists $C \subseteq O_M$ with `sSup C = ⊤` such
    that `Refines (localeEpsUpper '' C) D`; and
    `Papers.arxiv_2412_20835.isCauchyCover_localePoint_iff_exists_eq_of_subset_range` proves exact
    set equality `D = localeEpsUpper '' C` whenever `D ⊆ Set.range localeEpsUpper`.

---

### 2. Backward Implication in Proposition 8.19 (`cover-spaces.tex`, lines 2044–2048)

- **Source version and location**: `arXiv:2412.20835v1`, Section 8 (*Real numbers*), unlabelled
  Proposition 8.19 (`cover-spaces.tex` lines 2044–2048).
- **Source statement**: For metric spaces $X$ and $Y$, a function $f : X \to Y$ is locally uniform
  (relative to the subbase of uniform covers of $X$, Definition 8.18, lines 2034–2039, which
  quantifies over every Cauchy cover $E$ of $Y$) if and only if for every $\varepsilon > 0$ there
  exists $\delta_1 > 0$ such that for every $x_1 \in X$ there exists $\delta_2 > 0$ such that for
  every $x_2 \in X$ there exists $y \in Y$ satisfying
  $B_{\delta_1}(x_1) \cap B_{\delta_2}(x_2) \subseteq f^{-1}(B_\varepsilon(y))$.
- **Note**: Unfolding Definition 8.18 on a single basic uniform cover
  $E = \{ B_\varepsilon(y) \mid y \in Y \}$ of $Y$ yields the stated $\varepsilon$-$\delta_1$-$\delta_2$
  condition (`IsMetricLocallyUniform f`). However, Definition 8.18 quantifies over all Cauchy covers
  $E \in \mathcal{C}_Y = \overline{\mathcal{U}_Y}$, which are generated from uniform covers by
  refinement and *dependent* intersections (`(CG)`). In `IsLocallyUniform`, the outer scale
  $\delta_1 > 0$ must be chosen uniformly for the entire Cauchy cover $E$ before inspecting
  $x_1 \in X$. On a metric space containing bounded sets that are not totally bounded, dependent
  intersections of uniform covers produce Cauchy covers whose required radius varies across a
  single $\delta_1$-ball. In particular, on the Banach metric space $X = Y = (\mathbb{N} \to_b \mathbb{R})$
  of bounded real sequences under the supremum metric, the identity map $\mathrm{id}_X$ trivially
  satisfies the $\varepsilon$-$\delta_1$-$\delta_2$ open-ball condition (taking $\delta_1 = \varepsilon$
  and $y = x_1$), yet fails `IsLocallyUniform` relative to the uniform covers of $X$: for any
  proposed $\delta_1 > 0$, the points $p_k = (\delta_1 / 2) \mathbf{1}_{\{k\}} \in B_{\delta_1}(0)$
  are pairwise at distance $\delta_1 / 2$, allowing a dependent Cauchy cover $E$ of $X$ whose scale
  near $p_k$ is $\delta_1 / (4(k + 1)) \to 0$.
- **Formalized statements and counterexample (`Papers/arxiv-2412.20835/RealOperations.lean` and `Papers/arxiv-2412.20835/Compactness.lean`)**:
  - **Counterexample**:
    `Papers.arxiv_2412_20835.isMetricLocallyUniform_id_boundedContinuousFunction_nat_real` and
    `Papers.arxiv_2412_20835.not_isLocallyUniform_id_boundedContinuousFunction_nat_real` prove on
    $X = (\mathbb{N} \to_b \mathbb{R})$ that $\mathrm{id}_X$ satisfies `IsMetricLocallyUniform`
    while failing `IsLocallyUniform (UniformCoverStructure.ofPseudoMetricSpace X).uniformCovers`.
  - **Unconditional positive results**:
    - `Papers.arxiv_2412_20835.IsLocallyUniform.isMetricLocallyUniform` proves the forward
      implication (`IsLocallyUniform` implies `IsMetricLocallyUniform`) for all pseudo-metric
      spaces.
    - `Papers.arxiv_2412_20835.isMetricLocallyUniform_iff_forall_uniformCovers` proves that
      `IsMetricLocallyUniform f` is equivalent to the local-uniformity condition quantified over all
      uniform covers $E$ of $Y$, and `Papers.arxiv_2412_20835.IsMetricLocallyUniform.isCoverMap`
      proves that `IsMetricLocallyUniform f` unconditionally implies `IsCoverMap f` for arbitrary
      pseudo-metric spaces $X$ and $Y$.
    - `Papers.arxiv_2412_20835.isLocallyUniform_iff_isMetricLocallyUniform_of_cauchyCovers_eq`
      (specialized in `Papers.arxiv_2412_20835.isLocallyUniform_iff_isMetricLocallyUniform_of_isTotallyBoundedCover`)
      and `Papers.arxiv_2412_20835.MetricCover.isCoverMap_iff_isMetricLocallyUniform` establish
      full equivalence whenever every Cauchy cover of $Y$ is uniform (in particular when $Y$ is
      totally bounded) or whenever bounded inhabited subsets of $X$ are totally bounded (such as
      $\mathbb{R}^n$, matching Section 9 of the paper). Moreover, on $\mathbb{Q}$ and
      $\mathbb{Q} \times \mathbb{Q}$, the ring operations satisfy both `IsMetricLocallyUniform` and
      full `IsLocallyUniform`, so all ring cover-map extensions to $\mathbb{R}$ hold without
      modification.

## Source & Attribution

- **Title**: *A Constructive Approach to Complete Spaces*
- **Author(s)**: Valery Isaev
- **Copyright**: Copyright © 2024 Valery Isaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.20835 (`arXiv:2412.20835v1`, 2024-12-30); arXiv `math.GN` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Foundations

This directory formalizes `arXiv:2412.20835v1` (`cover-spaces.tex`, Sections 2–10) in Lean 4 inside
`namespace Papers.arxiv_2412_20835`, exported via `Papers/arxiv-2412.20835.lean`.

- **Axiomatic basis**: All declarations are verified **under standard Lean axioms** (`propext`,
  `Classical.choice`, `Quot.sound`), with zero external literature axioms and zero unproved
  conjecture hypotheses.
- **Constructive definitions and classical bridges**: Although Lean's `Prop` universe includes
  classical principles, every constructive distinction introduced in the paper—`CoverRatherBelow`
  ($\prec$) vs. `CoverStronglyRatherBelow` ($\prec^s$), `IsProperFilter` vs. `IsWeaklyProperFilter`,
  `IsCauchyFilter` vs. `IsWeaklyCauchyFilter`, `IsCoverDense` vs. `IsCoverWeaklyDense`,
  `CoverCompletion` vs. `StrongCoverCompletion`, `IsProperPrecover`, and `PrecoverBase.IsProper` vs.
  `PrecoverBase.IsStronglyProper`—is defined verbatim as in the source and proved along the paper's
  explicit constructive arguments, paired with bridge theorems to Mathlib's `TopologicalSpace`,
  `RegularSpace`, `T2Space`, `QuasiSober`, `UniformSpace`, `PseudoMetricSpace`, `MetricSpace`,
  `Order.Frame`, and `Locale` hierarchies.
- **Source statement discrepancies**: Two secondary statement discrepancies in `arXiv:2412.20835v1`
  are documented in `## Formalization Notes` alongside genuine-carrier counterexamples and the sharp
  positive formulations used in the paper's downstream proofs:
  1. **Lemma 7.2 (`lem:locale-cauchy`, lines 1470–1480)**: A Cauchy cover $D$ of the point
     space $P(M)$ of a locale $M$ need not literally equal $\{ \varepsilon^*(a) \mid a \in C \}$
     when $D$ contains subsets outside $\mathrm{range}(\varepsilon^*)$ (counterexample on
     $M = \mathrm{Locale.of}(\mathcal{O}(\mathbb{R}))$:
     `not_exists_sSup_eq_top_and_eq_image_localeEpsUpper_opens_real`). The backward implication
     (`isCauchyCover_image_localeEpsUpper`), the refinement characterization
     (`isCauchyCover_localePoint_iff_exists_refines`), and the equality characterization when
     $D \subseteq \mathrm{range}(\varepsilon^*)$
     (`isCauchyCover_localePoint_iff_exists_eq_of_subset_range`) all hold unconditionally.
  2. **Proposition 8.19 (lines 2044–2048)**: On general metric spaces with non-totally-bounded balls
     such as $\mathbb{N} \to_b \mathbb{R}$, the single-scale $\varepsilon$-$\delta_1$-$\delta_2$
     open-ball condition (`IsMetricLocallyUniform`) holds for $\mathrm{id}$ while full
     `IsLocallyUniform` quantified over all Cauchy covers fails
     (`not_isLocallyUniform_id_boundedContinuousFunction_nat_real`). The forward implication
     (`IsLocallyUniform.isMetricLocallyUniform`), the cover-map consequence
     (`IsMetricLocallyUniform.isCoverMap`), and full equivalence when codomain Cauchy covers are
     uniform or when bounded inhabited sets in the domain are totally bounded (`ℚ` ring operations
     and $\mathbb{R}^n$) all hold unconditionally.

---

## Module Guide

| Module | Source section (`cover-spaces.tex`) | Mathematical contents |
|:--- |:--- |:--- |
| `Basic.lean` | Section 2 (`sec:top`, lines 125–424) | Set covers, refinements, `CoverSpace`, `PrecoverSpace`, `CoverRatherBelow`, indiscrete/discrete/$T(X)$ cover spaces, induced regular topology $S(X)$, `UniformCoverStructure`, `precoverClosure`, `PrecoverBase`, uniform and metric cover spaces (`ℚ`, `ℝ`, $\mathbb{R}^n$). |
| `Category.lean` | Section 3 (`sec:cat`, lines 425–567) | Cover maps, concrete categories `PrecovCat` and `CovCat`, coreflective adjunction `topRegToCovAdjunction` ($T \dashv S$), initial lifts, products, subspaces, reflector `precovReflectorAdjunction`, `IsCoverEmbedding`, regular monomorphisms in `PrecovCat` and `CovCat`. |
| `Filters.lean` | Section 4 (`sec:filters`, lines 568–693) | `IsProperFilter`, `IsCauchyFilter`, point neighborhood filter `coverNhdsFilter` ($x^\wedge$), subbase and metric characterizations, `IsCauchyMap` and continuity, `CauchyFilterEquiv`, `IsRegularCauchyFilter`, `regularizeCauchyFilter`. |
| `Dedekind.lean` | Section 4 (`sec:filters`, lines 694–770) | Two-sided rational `DedekindCut`, `DedekindFilter`, equivalence `dedekindCutEquivFilter`, characterization as regular Cauchy filters on `ℚ` (`isDedekindFilter_iff_isRegularCauchyFilter`), equivalence with `ℝ`. |
| `Completion.lean` | Section 5 (`sec:completion`, lines 772–1093) | `PointsEquiv` (`separated_char_tfae`), `IsSeparatedCover`, `IsCompleteCover`, `cauchyFilterLim` ($F^\vee$), `IsDenseCoverEmbedding`, `liftCauchyFilter`, `denseLift`, `CoverCompletion` ($C(X)$), reflectiveness `completionAdjunction`, `embedding_injective_tfae`. |
| `StronglyRegular.lean` | Section 6 (`sec:strongly-regular`, lines 1094–1270), Section 7 (line 1568), Section 8 (lines 1895–1925) | `CoverStronglyRatherBelow` ($\prec^s$), `IsStronglyRegularCover`, reflector `strongRegReflectorAdjunction`, `IsStronglyHausdorff`, `IsWeaklyDense`, `IsWeaklyCauchyFilter`, `IsStronglyCauchyMap`, `strongRegularizeWeaklyCauchyFilter`, `IsProperPrecover`, strongly regular and strongly proper bases. |
| `StrongCompletion.lean` | Section 6 (`sec:strongly-regular`, lines 1271–1430), Section 8 (lines 1928–1958) | `IsStronglyCompleteCover`, `IsWeaklyDenseCoverEmbedding`, `weaklyDenseLift`, `StrongCoverCompletion`, reflectiveness `strongCompletionAdjunction`, `IsCompletelyPrimeOpenFilter`, sobriety duality `strongComplCauchyCovEquivStrongRegSoberTop`, metric strong completeness (`MetricCover.isCompleteCover_iff_isStronglyCompleteCover`). |
| `Coverage.lean` | Section 7 (`sec:locales`, lines 1678–1708) | `MeetCoverage` on meet-semilattices, `CoverageClosure`, `CoverageIdeal` frame, `MeetCoverage.toLocale`, principal map `CoverageIdeal.principal`, universal extension `CoverageIdeal.liftFrameHom`. |
| `Locales.lean` | Section 7 (`sec:locales`, lines 1431–1677) | `LocalePoint M` ($P(M)$), $\varepsilon^* \dashv \varepsilon_*$, precover space $P(M)$, Lemma 7.2 analysis and counterexample, `localeToPrecov`, strong completeness of $P(M)$ for regular locales, `IsProperLocale`, full faithfulness `localeHomEquivCoverMap`. |
| `CoverLocale.lean` | Section 7 (lines 1709–1793), Section 8 (lines 1960–2019) | Precover locale `CoverLocale X` ($L(X)$), regularity of $L(X)$, Cauchy-cover and neighborhood lemmas (`lem:locale-cover`, `lem:locale-top-cover`, `lem:locale-point-cover`), `GeneratesCoverSpace`, localic reals `LocalicRealLocale` ($\mathbb{R}_l$), isomorphism `localicRealLocaleIso` ($\mathbb{R}_l \cong L(\mathbb{R})$). |
| `LocaleEquiv.lean` | Section 7 (lines 1797–1867), Section 8 (lines 2021–2030) | Point-evaluation unit `coverLocaleUnit` ($\eta_X : X \to P(L(X))$), categorical equivalence `properRegLocaleEquivProperStrongComplCov`, real equivalence `realCoverEquivLocalePointLocalicReal` ($\mathbb{R} \simeq P(\mathbb{R}_l)$), localic real-valued map bijection `localeHomToLocalicRealEquivCoverMap`. |
| `RealOperations.lean` | Section 8 (`sec:reals`, lines 1868–1890, 2034–2092) | `realCompletionCoverEquiv` ($\mathrm{CoverCompletion}\;\mathbb{Q} \simeq \mathbb{R}$), `IsLocallyUniform`, `IsMetricLocallyUniform` and $\mathbb{N} \to_b \mathbb{R}$ counterexample, `IsDenseCoverEmbedding.prodMap`, cover maps `(+)`, `(-)`, `Neg.neg`, `(*)` on `ℝ`. |
| `OpenSubspaces.lean` | Section 8 (`sec:reals`, lines 2093–2152) | `IteratedCoverRatherBelow`, `CoverSpace.openSubspace` $(S, \overline{\mathcal{B}_S})$, neighborhood agreement, completeness of open subspaces, `RealNonzero` ($\mathbb{R}_*$), incompleteness of subtype `{x : ℝ // x ≠ 0}`. |
| `Compactness.lean` | Section 9 (`sec:compact`, lines 2216–2437) | `IsTotallyBoundedCover`, `IsCompactCover`, finite basic subcovers (`prop:cauchy-fin`, `prop:cauchy-ws-fin`), `cor:tb-cauchy-uni`, Tychonoff's theorem (`instIsCompactCoverPi`), locally uniform characterization on $\mathbb{R}^n$, closed subspaces, constructive Heine–Borel (`isCompactCover_euclideanSpace_subtype_iff_isClosed_and_isBounded`). |
| `DirectedLimits.lean` | Section 10 (`sec:limits`, lines 2438–2736) | `NatCofinalCover`, `ExtendedNat` ($\mathbb{N}_\infty$) and bijection with regular Cauchy filters on `ℕ`, `IsCoverCauchySeq`, `DirectedPrecover`, `DirectedCover`, `ConvergesInCover`, `IsCoverNetLimit`, Cauchy covers of $I \times X$ (`lem:dir-prod-char`), uniform/metric function-family convergence, `SeriesConvergesInCover`. |
| `Limits.lean` | Section 8 (lines 2153–2215), Section 10 (`sec:limits`, lines 2496–2779) | Explicit subbase and reciprocal cover map `isCoverMap_realNonzero_inv` on `RealNonzero`, sequential/directed/product completion extensions, power-series cover maps (`isCoverMap_tsum_pow`, `isCoverMap_real_exp`, `isCoverMap_real_sin`, `isCoverMap_real_cos`), and limit-at-`0` extension equivalence (`exists_isRealNonzeroLimitAtZero_iff_exists_coverMap_extension`). |

## Related formalizations

- **JetBrains/arend-lib Topology.CoverSpace (Arend formalization by Valery Isaev)** ([https://github.com/JetBrains/arend-lib/tree/master/src/Topology/CoverSpace](https://github.com/JetBrains/arend-lib/tree/master/src/Topology/CoverSpace)) — Author's original Arend formalization in arend-lib (src/Topology/CoverSpace.ard and src/Topology/CoverSpace/*) accompanying arXiv:2412.20835 (2024); this Lean 4 package is an independent AI-generated formalization from the paper.
