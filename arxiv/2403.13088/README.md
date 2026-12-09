# The Functor of Points Approach to Schemes in Cubical Agda (`arXiv:2403.13088v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms of Max Zeuner and Matthias Hutzler, *The Functor of Points Approach to Schemes in Cubical Agda* (`arXiv:2403.13088v1`, 15th International Conference on Interactive Theorem Proving, ITP 2024, LIPIcs Vol. 309, DOI `10.4230/LIPIcs.ITP.2024.38`).

## Scope & Architecture

All paper-specific declarations live in `namespace Papers.arxiv_2403_13088` and are exported via `Papers/arxiv_2403_13088.lean`. Every result is stated on canonical `Mathlib` carriers (`CommRingCat`, `Localization.Away`, `coyoneda`, `CategoryTheory.Coverage`, `Presieve.IsSheaf`, `GrothendieckTopology.Subcanonical`, `BddDistLat`, `IsPullback`, `ObjectProperty.FullSubcategory`) together with the reusable pointfree Zariski lattice `Ring.ZariskiLattice` in `PaperLib.RingTheory.Spectrum.ZariskiLattice`.

In Lean 4's type theory, the paper's proof-relevant propositional truncation $\|A\|$ is represented directly by `Prop` (`Nonempty` / `∃`), set-level types are ordinary `Type u` carriers, and all algebraic constructions (including the pointfree Zariski lattice, the subcanonicity of the Zariski coverage, the Zariski-separatedness of the compact-open classifier $\mathcal{L}$, and the main theorem that compact open subfunctors of affine schemes are qcqs-schemes) are proved directly under standard Lean axioms.

## Module Overview

- `PaperLib/RingTheory/Spectrum/ZariskiLattice.lean`: reusable pointfree Zariski lattice `Ring.ZariskiLattice` over any commutative semiring via Español's list-quotient construction, Joyal supports (`Ring.IsJoyalSupport`, `Ring.JoyalSupport`) and universal property (`Ring.ZariskiLattice.lift`, `Ring.ZariskiLattice.map`), radical/localization/unimodular-cover characterizations, the localization downset order isomorphism `Ring.ZariskiLattice.awayOrderIsoIic` ($\mathcal{L}(R[f^{-1}]) \simeq_o {\downarrow} D(f)$), and comparison with `TopologicalSpace.CompactOpens (PrimeSpectrum R)` (`Ring.ZariskiLattice.orderIsoCompactOpens`).
- `Papers/arxiv_2403_13088/ZFunctors.lean` (Sections 1 & 3): $\mathbb{Z}$-functors (`ZFunctor`), the spectrum functor (`spFunctor`, `spObj`, `spFunctorFullyFaithful`), the affine line (`affineLine`, `spPolynomialIsoAffineLine`, `spULiftPolynomialIsoAffineLine`), affine schemes (`IsAffineZFunctor`), the Demazure–Gabriel universe-lift contrast (`dgSpFunctor`, `not_faithful_dgSpFunctor`), polynomial solution functors (`mvPolyZeroLocusFunctor`, `uliftMvPolyZeroLocusFunctor`, `fermatSolutionFunctor`, `spFermatQuotientIso`), the ring of global functions (`GlobalSections`, `globalSectionsFunctor`), and the relative adjunction $\mathcal{O} \dashv_i \mathsf{Sp}$ with ring-isomorphic counit (`homGlobalSectionsEquiv`, `ospCounitRingEquiv`, `ospRelativeHomEquiv`, `ospRelativeCounitIso`).
- `Papers/arxiv_2403_13088/ZariskiCoverage.lean` (Section 4): unimodular vectors (`IsUnimodular`), localization-away morphisms (`locAwayCat`, `locAwayHom`, `locAwayToMulLeft`, `locAwayToMulRight`, `locAwayMap`), the Zariski coverage (`zariskiCoverPresieve`, `zariskiCoverPresieve_pullback_stability`, `zariskiCoverage`), local and Zariski-separated $\mathbb{Z}$-functors (`IsLocalZFunctor`, `IsZariskiCompatible`, `zariskiRestrictMap`, `isLocalZFunctor_iff_bijective_restrict`, `IsZariskiSeparated`), algebraic gluing for localizations away from unimodular families (`zariskiRingGluingEquiv`), and subcanonicity of the Zariski coverage (`isLocalZFunctor_spObj`, `zariskiCoverage_subcanonical`).
- `Papers/arxiv_2403_13088/CompactOpens.lean` (Section 5): affine compact open subfunctors (`affineCompactOpenSubfunctor`) and bidirectional radical invariance (`ideal_map_eq_top_iff_of_radical_eq`, `radical_eq_of_ideal_map_eq_top_iff`, `affineCompactOpenIsoOfRadicalEq`), the internal Zariski lattice $\mathcal{L}$ (`zarLatFunctor`), compact opens and their realizations (`CompactOpen`, `CompactOpen.realization`, `CompactOpen.incl`, `CompactOpen.IsAffine`), classifying pullback squares (`CompactOpen.isPullback_realization`, `CompactOpen.isPullback_affineCompactOpen`), the distributive lattice functor (`compactOpenFunctor`), affine covers and qcqs-schemes (`AffineCover`, `HasAffineCover`, `IsQcqsScheme`, `QcqsScheme`), and verification that affine schemes are qcqs-schemes (`isQcqsScheme_spObj`, `isQcqsScheme_of_isAffine`).
- `Papers/arxiv_2403_13088/OpenSubschemes.lean` (Section 6): pointfree Zariski-separatedness of $\mathcal{L}$ (`zariskiLattice_separated`, `isZariskiSeparated_zarLatFunctor`), locality of compact opens of local $\mathbb{Z}$-functors (`isLocalZFunctor_realization`), the Yoneda order isomorphism (`compactOpenSpOrderIso`), standard opens and their affineness (`standardOpen`, `realizationStandardOpenIso`, `isAffine_standardOpen`), the main theorem that compact opens of affine schemes are qcqs-schemes (`isQcqsScheme_realization_spObj`, `isQcqsScheme_realization_of_isAffine`), and the punctured affine plane $\mathbb{A}^2_{\mathbb{Z}} \setminus \{0\}$ (`puncturedAffinePlane`, `isQcqsScheme_puncturedAffinePlane`, `globalSectionsPuncturedPlaneEquiv`, `not_isAffineZFunctor_puncturedAffinePlane`) witnessing that qcqs-schemes strictly generalize affine schemes.

## Source Correspondence

| Source item (`arXiv:2403.13088v1`) | Lean declaration(s) |
|:--- |:--- |
| Section 1: Fermat & polynomial solution functors (`introduction.tex:25-55`) | `mvPolyZeroLocusFunctor`, `spQuotientIsoMvPolyZeroLocus`, `uliftMvPolyZeroLocusFunctor`, `spQuotientIsoULiftMvPolyZeroLocus`, `fermatSolutionFunctor`, `spFermatQuotientIso` |
| Section 2.2: Zariski lattice & Joyal supports (`background.tex:150-216`) | `Ring.IsJoyalSupport`, `Ring.ZariskiLattice`, `Ring.ZariskiLattice.lift`, `Ring.ZariskiLattice.map`, `Ring.ZariskiLattice.basic_le_basic_iff_isUnit_algebraMap`, `Ring.ZariskiLattice.basic_eq_top_iff`, `Ring.ZariskiLattice.univ_sup_basic_eq_top_iff` |
| Definition `\label{def: ZFunctors}` (`zfunctors.tex:9-17`) | `ZFunctor`, `spFunctor`, `spObj`, `spFunctorFullyFaithful`, `affineLine`, `IsAffineZFunctor` |
| Remark `\label{rem: diffDemazureGabriel}` (`zfunctors.tex:19-42`) | `dgZFunctor`, `dgSpFunctor`, `not_faithful_dgSpFunctor` |
| Definition `\label{def: globalSectionsFun}` (`zfunctors.tex:51-63`) | `GlobalSections`, `GlobalSections.instCommRing`, `GlobalSections.precomp`, `globalSectionsFunctor` |
| Proposition `\label{prop: OSpAdj}` (`zfunctors.tex:74-85`) | `homGlobalSectionsEquiv`, `homGlobalSectionsEquiv_naturality_ring`, `homGlobalSectionsEquiv_naturality_functor`, `ospCounit`, `ospCounitRingEquiv` |
| Remark `\label{rem: relAdj}` (`zfunctors.tex:87-98`) | `commRingOpLiftFunctor`, `ospRelativeHomEquiv`, `ospRelativeCounit`, `ospRelativeCounitIso` |
| Definitions `\label{def: Coverage}`, `\label{def: subcanonical}` (`coverage.tex:36-90`) | `CategoryTheory.Coverage`, `IsZariskiCompatible`, `isZariskiCompatible_iff_arrows`, `zariskiRestrictMap`, `IsLocalZFunctor`, `isLocalZFunctor_iff_bijective_restrict`, `GrothendieckTopology.Subcanonical` |
| Definition `\label{def: ZariskiCoverage}` (`coverage.tex:101-116`) | `IsUnimodular`, `zariskiCoverPresieve`, `zariskiCoverage`, `IsLocalZFunctor` |
| Lemma `\label{lem: pullbackStability}` (`coverage.tex:118-136`) | `isUnimodular_map`, `zariskiCoverPresieve_pullback_stability` |
| Theorem `\label{thm: subcanonicalZariskiCoverage}` (`coverage.tex:142-164`) | `zariskiRingGluingEquiv`, `isLocalZFunctor_spObj`, `isLocalZFunctor_of_isAffine`, `zariskiCoverage_subcanonical` |
| Section 5: Affine compact opens & radical invariance (`compactopens.tex:10-51`) | `affineCompactOpenSubfunctor`, `ideal_map_eq_top_iff_of_radical_eq`, `radical_eq_of_ideal_map_eq_top_iff`, `affineCompactOpenIsoOfRadicalEq`, `ideal_map_span_range_eq_top_iff_zarLat` |
| Definition `\label{def: ZarLatFun}` (`compactopens.tex:86-97`) | `zarLatFunctor` |
| Definition `\label{def: CompOpens}` (`compactopens.tex:99-111`) | `CompactOpen`, `CompactOpen.realization`, `CompactOpen.incl`, `CompactOpen.IsAffine`, `CompactOpen.isPullback_realization`, `CompactOpen.isPullback_affineCompactOpen` |
| Definition `\label{def: compOpenDistLat}` (`compactopens.tex:138-149`) | `CompactOpen.instDistribLattice`, `CompactOpen.instBoundedOrder`, `CompactOpen.precomp`, `compactOpenFunctor` |
| Definition `\label{def: qcqsScheme}` & Remark `\label{rem: affineCover}` (`compactopens.tex:151-204`) | `AffineCover`, `HasAffineCover`, `IsQcqsScheme`, `QcqsScheme` |
| Proposition `\label{prop: affineIsQcqsScheme}` (`compactopens.tex:159-168`) | `isQcqsScheme_spObj`, `isQcqsScheme_of_isAffine` |
| Lemma `\label{lem: ZarLatSep}` (`opensubschemes.tex:20-87`) | `Ring.ZariskiLattice.awayToIic`, `Ring.ZariskiLattice.coe_awayToIic_map_algebraMap`, `zariskiLattice_separated`, `isZariskiSeparated_zarLatFunctor` |
| Lemma `\label{lem: isLocalCompOpenOfLocal}` (`opensubschemes.tex:89-131`) | `isLocalZFunctor_realization` |
| Definition `\label{def: standardOpen}` (`opensubschemes.tex:138-142`) | `compactOpenSpOrderIso`, `standardOpen` |
| Proposition `\label{prop: isAffineStandardOpen}` (`opensubschemes.tex:144-161`) | `realizationStandardOpenIso`, `isAffine_standardOpen` |
| Main Theorem (`opensubschemes.tex:163-182`) | `isQcqsScheme_realization_spObj`, `isQcqsScheme_realization_of_isAffine` |

## Formalization Notes

Formalized source: Max Zeuner and Matthias Hutzler, *The Functor of Points Approach to Schemes in Cubical Agda*, `arXiv:2403.13088v1` (compiled source `paper.tex`, submitted 2024-03-19, DOI `10.4230/LIPIcs.ITP.2024.38`).

None. All compiled mathematical definitions, lemmas, propositions, and theorems in `arXiv:2403.13088v1` formalized faithfully without requiring repairs to any hypotheses or conclusions.

## Source & Attribution

- **Title**: *The Functor of Points Approach to Schemes in Cubical Agda*
- **Author(s)**: Max Zeuner, Matthias Hutzler
- **Copyright**: Copyright (c) 2024 Max Zeuner and Matthias Hutzler
- **Source**: https://arxiv.org/abs/2403.13088 (`arXiv:2403.13088v1`, submitted 2024-03-19); DOI: https://doi.org/10.4230/LIPIcs.ITP.2024.38; 15th International Conference on Interactive Theorem Proving (ITP 2024), LIPIcs, Volume 309
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Related formalizations

- **Companion Lean/Rocq/Coq formalization (Max Zeuner, Matthias Hutzler)** ([https://github.com/agda/cubical/blob/master/Cubical/Papers/FunctorialQcQsSchemes.agda](https://github.com/agda/cubical/blob/master/Cubical/Papers/FunctorialQcQsSchemes.agda)) — Original Lean/Rocq/Coq formalization referenced in arXiv:2403.13088; this Lean 4 package is an independent AI-generated formalization from the paper.
