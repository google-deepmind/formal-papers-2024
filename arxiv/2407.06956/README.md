# Continuous and Algebraic Domains in Univalent Foundations (`arXiv:2407.06956v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Continuous and algebraic domains in univalent foundations* by Tom de Jong
and Martín Hötzel Escardó (`arXiv:2407.06956v5`, *Journal of Pure and Applied Algebra*, 2025).

## Formalization Notes

Source paper: Tom de Jong and Martín Hötzel Escardó, *Continuous and algebraic domains in univalent
foundations*, `arXiv:2407.06956v5` (`submission.tex`), *Journal of
Pure and Applied Algebra* (2025), DOI: https://doi.org/10.1016/j.jpaa.2025.108072.

All discrepancies recorded below concern minor wording slips in `submission.tex`; in each case the
intended mathematical statement is clear from the surrounding proof and is formalized alongside a
counterexample to the literal wording on the paper's carriers.

### 1. Branch order in the introductory WLEM family on `2` (Section 3.1, `submission.tex`, ll. 834–840)

- **Compiled text**: Section 3.1 (lines 834–840) considers the two-element poset $\mathbf{2}$ with
  $0 \sqsubseteq 1$, a proposition $A$, and "the directed family $A + \mathbf{1} \to \mathbf{2}$
  that maps the left component to $0$ and the right component to $1$", concluding by case analysis
  on its supremum that $\neg A$ is decidable ($\neg A \vee \neg\neg A$).
- **Observation and counterexample**: Because $0 \sqsubseteq 1$ in $\mathbf{2}$ and the right
  summand $\mathbf{1}$ is always inhabited, the literal map sending $\mathrm{inl} \mapsto 0$ and
  $\mathrm{inr} \mapsto 1$ constructively has supremum $1$ (`true`) for *every* proposition $A$
  (`Papers.arxiv_2407_06956.two_left_zero_right_one_has_sup_one` in `BasicDomainTheory.lean`).
  In particular, at $A = \mathrm{False}$ its supremum is $1$ while $\neg\neg A$ fails
  (`Papers.arxiv_2407_06956.two_left_zero_right_one_sup_one_not_implies_not_not`).
- **Resolution**: Swapping the two branches so that $\mathrm{inl} \mapsto 1$ and
  $\mathrm{inr} \mapsto 0$ yields a directed family
  (`Papers.arxiv_2407_06956.two_left_one_right_zero_isDirected`) whose supremum implies
  $\neg A \vee \neg\neg A$ (`Papers.arxiv_2407_06956.two_left_one_right_zero_implies_wlem`).

### 2. Omitted strict-order premise in the definition of density (Section 8.2, `submission.tex`, ll. 3699–3700)

- **Compiled text**: In the Definition of order properties in Section 8.2 (lines 3699–3700), a
  binary relation ${<}$ on $X$ is defined to be *dense* "if for every $x, y : X$, there exists some
  $z : X$ such that $x < z < y$", omitting the premise $x < y$; Lemma 8.18
  (line 3708) then states that $(\mathbb{D}, \prec)$ is dense.
- **Observation and counterexample**: For any irreflexive transitive relation on an inhabited type
  — and specifically for $(\mathbb{D}, \prec)$ at $x = y = \mathrm{middle}$ — there is no $z$ with
  $x \prec z \prec x$ (`Papers.arxiv_2407_06956.dyadics_not_dense_unrestricted` in
  `Dyadics.lean`). The proof in `submission.tex` (line 3723) explicitly begins with "Suppose that
  $x \prec y$".
- **Resolution**: `Papers.arxiv_2407_06956.IsDense` includes the standard premise $x < y$, under
  which `Papers.arxiv_2407_06956.dyadics_dense` and
  `Papers.arxiv_2407_06956.dyadics_order_properties` are proved in full.

## Source & Attribution

- **Title**: *Continuous and algebraic domains in univalent foundations*
- **Author(s)**: Tom de Jong, Martín Hötzel Escardó
- **Copyright**: Copyright © 2025 Tom de Jong, Martín Hötzel Escardó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06956 (`arXiv:2407.06956v5`); DOI: https://doi.org/10.1016/j.jpaa.2025.108072; Journal of Pure and Applied Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundational Notes

All declarations across `Papers/arxiv_2407_06956/` are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or megatheorems.

Because the source paper develops predicative and constructive domain theory in univalent
foundations (tracking independent universes $\mathcal{V}$, $\mathcal{U}$, and $\mathcal{T}$ for
directed indexing, carrier elements, and order truth values), the formalization preserves the
three-universe stratification explicitly inside Lean 4's Calculus of Inductive Constructions:

- **Universe-stratified domain structures**: `Preorder.{u, t}`, `Poset.{u, t}`, `DCPO.{v, u, t}`,
  and `PointedDCPO.{v, u, t}` carry explicit universe levels `v` (indexing/smallness universe),
  `u` (carrier universe), and `t` (truth-value universe via `Omega.{t}`), together with explicit
  smallness witnesses (`IsSmall`, `LocalSmall`, `WayBelowSmall`).
- **Data vs. property**: Type-valued structures (`ContinuityData`, `AlgebraicityData`,
  `SmallBasis`, `SmallCompactBasis`, `DecidableOmega`) are distinguished from their
  propositionally truncated counterparts (`PropTrunc`, `IsContinuous`, `IsPseudocontinuous`,
  `IsAlgebraic`, `HasSmallBasis`, `HasSmallCompactBasis`). Non-propositionality of the untruncated
  data types is established explicitly (`continuityData_not_isProp_example`,
  `smallCompactBasis_not_isProp_example`).
- **Foundational principles and Lean 4's `Prop`**: Where the paper states meta-theorems conditioned
  on `PropositionalResizing`, `setReplacement`, or `TypeTheoreticChoice` (e.g., Sections 2.5, 6.2,
  and 7.3), those principles are defined explicitly and passed as hypotheses in the
  corresponding equivalences, alongside separate declarations noting when Lean 4's impredicative
  `Prop` or `Classical.choice` discharges them ambiently. In particular:
  - **Choice-free core vs. `Prop`-to-`Type` bridges**: `bilimitRho`, `bilimitEmb`, and
    `bilimitEPPair` (`Bilimits.lean`) are choice-free via `IsDirectedIndexPreorderTrunc`
    (`DirectedEPDiagram.directedTrunc`), alongside `liftingPoset`, `dcpoExp`, and core
    constructive results (`leftAdjointQuotOfPseudocontinuousTrunc`, `canonicalSmallCompactBasis`,
    `isPseudocontinuous_iff_isContinuous_of_choice`). Because Lean 4's `Prop` cannot eliminate into
    arbitrary `Type`-valued data, `Classical.choice` is still used to bridge `Prop`-level
    `IsDirected`, `IsSmall`, and `LocalSmall` into `PropTrunc` / `IsSmall` in `liftingDCPO`,
    `discreteDCPO`, and `compactElementsSmallOfHasSmallCompactBasisTrunc` /
    `smallCompactBasisOfHasSmallCompactBasisTrunc` (Lemma 7.21 / Section 7.3, where HoTT
    univalence makes `IsSmall` a proposition).
  - **Predicative universe levels**: `liftingPoset`, `liftingDCPO`, `ScottContinuousHom`,
    `dcpoExp`, and `pointedDcpoExp` (`BasicDomainTheory.lean`) carry the exact predicative
    universe levels from Propositions 3.24–3.25 and Remark 3.27 (`liftingPoset`/`liftingDCPO`
    place order truth values in `max u (v + 1)` with `liftingDCPOLocallySmall` establishing
    `LocalSmall.{v, v + 1, v + 1}` for `X : Type v`, and `ScottContinuousHom`/`dcpoExp` place
    carriers in `Type (max (v + 1) u t u' t')`). Predicative local smallness of $D_\infty$ is
    established via `scottDInftyStageZeroLocallySmall` (`ScottDInfty.lean`),
    `scottDInftySmallCompactBasis`, and `scottDInftyLocallySmallPredicative`
    (`ExponentialBases.lean`).
  - **Proposition 6.5 (Section 6.1, `submission.tex:2256-2266`)**: Lean's `Prop`-valued `Eq`
    satisfies uniqueness of identity proofs (`UIP`) and therefore cannot be equivalent to `DCPOIso`
    on domains with nontrivial automorphisms (`dcpoIso_not_isProp_continuous_example`,
    `not_continuousDCPO_eq_equiv_dcpoIso`); the constructive SIP content is formalized via
    `dcpoIsoEquivOrderEquiv`, `continuousDCPO_eq_iff`, and `dcpo_eq_iff_toPoset_eq`.

See `## Formalization Notes` for two minor statement discrepancies in `submission.tex` (Section 3.1
and Section 8.2) together with their formalized counterexamples and repairs.

## Module Map

- `Papers/arxiv_2407_06956/Foundations.lean` — Section 2: finite
  universe-lifted types, `IsProp`, `IsSet`, `PropTrunc`, constant-map factorization through
  truncation, `IsSmall`, `Omega`, `Powerset`, `TotalSpace`, set replacement, and propositional
  resizing.
- `Papers/arxiv_2407_06956/BasicDomainTheory.lean` — Sections 3.1–3.5: `Preorder`, `Poset`,
  `posets_are_sets`, `DCPO`,
  `PointedDCPO`, `LocalSmall`, `omegaDCPO`, `powersetDCPO`, `discreteDCPO`, `ScottContinuous`,
  `SemidirectedComplete`, `DCPOIso`, `ContinuousRetract`, `Lifting` (`liftingPoset`, `liftingDCPO`),
  `dcpoProd`, and `dcpoExp` (`exponential_universal_property`).
- `Papers/arxiv_2407_06956/Bilimits.lean` — Section 3.6: `IsDeflation`,
  `EPPair`, `DirectedEPDiagram`, `bilimitDCPO`, `bilimitProj`, `bilimitKappa`, `bilimitRho`,
  `bilimitEmb`, `bilimitEPPair`, universal limit and colimit theorems (`bilimit_isLimit`,
  `bilimit_isColimit`), and `locallySmallBilimit`.
- `Papers/arxiv_2407_06956/ScottDInfty.lean` — Section 3.7: stages
  `scottDInftyStage`, transition ep-pairs, `scottDInfty`, self-exponential isomorphism
  `scottDInftyIsoSelfExp` ($D_\infty \cong D_\infty^{D_\infty}$), and `scottDInfty_nontrivial`.
- `Papers/arxiv_2407_06956/WayBelow.lean` — Section 4: `WayBelow`,
  `IsCompact`, compact elements in `Omega`, `Lifting`, and `Powerset`, `binaryJoin_isCompact`,
  Kuratowski finiteness and induction, and way-below preservation/reflection along retracts and
  ep-pairs.
- `Papers/arxiv_2407_06956/IndCompletion.lean` — Section 5 (core):
  `IndFam`, `Exceeds`, `indPreorder`, directed completeness of `Ind_v(X)`, `indSupMap`,
  monotonicity, and left-adjunct families.
- `Papers/arxiv_2407_06956/Continuity.lean` — Section 5 (end) and Sections 6.1, 6.3:
  `Approximates`, coincidence with
  left adjoints to `⊔`, `ContinuityData`, `IsContinuous`, nullary/unary/binary interpolation,
  closure under retracts, `WayBelowSmall`, `AlgebraicityData`, and `IsAlgebraic`.
- `Papers/arxiv_2407_06956/Pseudocontinuity.lean` — Section 6.2:
  `PosetReflection`, `indQuotPoset`, `indSupQuotMap`, `IsPseudocontinuous`, comparison with
  `IsContinuous` under `TypeTheoreticChoice`, and unique left adjoint on `Ind_v(D)/≈`.
- `Papers/arxiv_2407_06956/SmallBases.lean` — Section 7: `SmallBasis`,
  `SmallCompactBasis`, basis interpolation, `subbasis_lemma`, retract closure, `dcpoExp_locallySmall`,
  small compact bases for `Omega`, `Lifting`, and `Powerset`, the large algebraic dcpo `ordinalDCPO`
  having no small basis, and the canonical basis of compact elements.
- `Papers/arxiv_2407_06956/Dyadics.lean` — Section 8.2: inductive dyadic
  rationals `Dyadic`, decidable equality, sethood, and order properties (`dyadics_order_properties`).
- `Papers/arxiv_2407_06956/RoundIdealCompletion.lean` — Sections 8–8.2:
  `AbstractBasis`, `RoundIdeal`, `idlDCPO`,
  `principalIdeal`, way-below characterization in `Idl_v(B, ≺)`, reflexive abstract bases,
  `idlMediatingMap`, and `dyadicsAbstractBasis`.
- `Papers/arxiv_2407_06956/IdealPresentations.lean` — Sections 8–8.3:
  bundled small (compact) bases of `idlDCPO`,
  continuous non-algebraicity of `Idl_{U_0}(Dyadic, ≺)`, `SmallBasis.idlWayBelowIso`,
  `SmallBasis.idlLeEPPair`, `SmallCompactBasis.idlLeIso`, and presentation corollaries.
- `Papers/arxiv_2407_06956/ContinuousBilimits.lean` — Section 9.1:
  `bilimitDCPOContinuityData`,
  `bilimitDCPOAlgebraicityData`, `bilimitDCPOSmallBasis`, and `bilimitDCPOSmallCompactBasis`.
- `Papers/arxiv_2407_06956/StepFunctions.lean` — Sections 9.2.1–9.2.2 & Section 10 remark:
  `singleStepFun`, `singleStepHom`, `SupComplete`, `FiniteJoins`, `directification`,
  `dcpoExpSmallCompactBasis`, and `liftingNat_not_isSupComplete`.
- `Papers/arxiv_2407_06956/ExponentialBases.lean` — Section 9.2.3: `FiniteJoinClosedBasis`,
  `SmallBasis.directificationSmallBasis`, `FiniteJoinClosedBasis.idlSupComplete`,
  `dcpoExpSmallBasis`, `scottDInftySmallCompactBasis`, `scottDInftyLocallySmallPredicative`,
  and `scottDInfty_isAlgebraic`.

## Related formalizations

- **TypeTopology DomainTheory.Continuous-and-algebraic-domains (Agda formalization by Tom de Jong and Martin Hoetzel Escardo)** ([https://github.com/martinescardo/TypeTopology/blob/master/source/DomainTheory/Continuous-and-algebraic-domains.lagda](https://github.com/martinescardo/TypeTopology/blob/master/source/DomainTheory/Continuous-and-algebraic-domains.lagda)) — Authors' original Agda formalization in TypeTopology accompanying arXiv:2407.06956 (Journal of Pure and Applied Algebra 229(10), 2025, 108072); this Lean 4 package is an independent AI-generated formalization from the paper.
