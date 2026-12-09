# The Patch Topology in Univalent Foundations (`arXiv:2402.03134`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Igor Arrieta, Martín Hötzel Escardó, and Ayberk Tosun, *The Patch Topology in Univalent
Foundations* (`patch-locale-full.tex`, `arXiv:2402.03134`, Math.
Struct. Comp. Sci. 35 (2025) e18).

### 1. Section 5, Lemma 5.8 (lines 1179–1198)

- **Compiled statement**: Let $X$ and $Y$ be locales and assume that $Y$ has some small basis. A
  continuous map $f : X \to Y$ is perfect if and only if it is spectral.
- **Note**: The converse implication (spectral $\implies$ perfect) does not hold when $Y$
  is only assumed to have a small basis. The proof in `patch-locale-full.tex` (line 1192) invokes
  Lemma 4.8, which requires $Y$ (the domain frame $K = \mathcal{O}(Y)$ of
  $f^* : K \to L$) to be spectral.
- **Counterexample**: Formalized in
  `Papers.arxiv_2402_03134.not_isPerfect_iff_isSpectralMap_of_smallBasis`
  (`Papers/arxiv_2402_03134/PosetalAdjoint.lean`). On the large, locally small frame
  $K = \mathrm{ULift}_{1}(\mathbb{R}_{\ge 0}^\infty)$ equipped with a small extensional basis, the
  only small-compact element is $\bot$, so the small-frame homomorphism $f^* : K \to K$ induced by
  the piecewise-linear monotone map flattening $[1, 2]$ to $1$ is vacuously spectral. However, its
  right adjoint $f_*$ fails to preserve the directed join $\bigvee_{n : \mathbb{N}} (1 - (n+2)^{-1}) = 1$,
  since $2 \le f_*(1)$ while $f_*(1 - (n+2)^{-1}) \le 1$ for every $n$, so $f^*$ is not perfect.
- **Formalized statement**: Formalized in
  `Papers.arxiv_2402_03134.isPerfect_iff_isSpectralMap`
  (`Papers/arxiv_2402_03134/PosetalAdjoint.lean`), assuming
  `[PaperLib.Order.IsSmallSpectral.{v₁, w} K]` on the domain frame $K = \mathcal{O}(Y)$, which
  matches the proof in the paper and all downstream uses (notably Section 8.2).

### 2. Section 8, Lemma 8.2 (Scott continuity of open nuclei, lines 1571–1585)

- **Compiled statement**: For any open $U$ of any locale, the closed nucleus $\mathbf{c}(U)$ is
  Scott continuous, whereas the open nucleus $\mathbf{o}(U)$ is Scott continuous if $U$ is compact.
- **Note**: While $\mathbf{c}(U)$ is indeed Scott continuous on any small-join frame, the
  statement for $\mathbf{o}(U)$ requires stronger hypotheses than mere compactness of $U$ (and a
  small basis so that the Heyting implication defining $\mathbf{o}(U)$ exists predicatively). The
  proof in `patch-locale-full.tex` (lines 1578–1585) invokes Lemma 8.1 and the
  coherence axiom `(SP2)`, both of which require the ambient locale to be spectral.
- **Counterexample**: Formalized in
  `Papers.arxiv_2402_03134.not_openNucleus_isSmallScottContinuous_of_smallBasis`
  (`Papers/arxiv_2402_03134/PatchStone.lean`). Consider the topological space
  $T = \mathbb{N} \oplus \mathrm{Bool}$ where each $\mathrm{inl}\,n$ is isolated and a subset
  containing $\mathrm{inr}\,b$ is open iff it contains a cofinite subset of $\mathbb{N}$ (the
  one-point compactification of $\mathbb{N}$ with a doubled point at infinity). Its lifted frame of
  opens $L = \mathrm{ULift}_{1}(\mathcal{O}(T))$ is a large, locally small frame with a small
  extensional basis, and the open $U = T \setminus \{\mathrm{inr}\,\mathrm{true}\}$ is compact.
  For the increasing sequence $V_n = \{\mathrm{inl}\,m \mid m < n\}$ with join
  $\bigvee_n V_n = \mathrm{range}(\mathrm{inl})$, we have
  $\mathrm{inr}\,\mathrm{true} \in (U \Rightarrow \bigvee_n V_n)$ (witnessed by
  $W = T \setminus \{\mathrm{inr}\,\mathrm{false}\}$), whereas
  $\mathrm{inr}\,\mathrm{true} \notin (U \Rightarrow V_n)$ for every $n$. Hence $\mathbf{o}(U)$ is
  not Scott continuous.
- **Formalized statement**: Formalized in
  `Papers.arxiv_2402_03134.openNucleus_isSmallScottContinuous` and
  `Papers.arxiv_2402_03134.openScottNucleus`
  (`Papers/arxiv_2402_03134/PatchStone.lean`), assuming `[PaperLib.Order.IsSmallSpectral.{v, w} L]`,
  which matches the paper's proof and all downstream applications in Section 8.

## Source & Attribution

- **Title**: *The Patch Topology in Univalent Foundations*
- **Author(s)**: Igor Arrieta, Martín Hötzel Escardó, Ayberk Tosun
- **Copyright**: Copyright © 2024 Igor Arrieta, Martín Hötzel Escardó, Ayberk Tosun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.03134 (`arXiv:2402.03134v2`); DOI: https://doi.org/10.1017/S0960129525000088; Math. Struct. Comp. Sci. 35 (2025) e18
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization develops the predicative theory of large, locally small frames with small bases,
the six-way characterizations of spectral and Stone locales, the predicative posetal Adjoint Functor
Theorem, the frame of small-Scott-continuous nuclei forming the patch locale $\mathsf{Patch}(X)$,
the proof that $\mathsf{Patch}(X)$ is a Stone locale (Theorem 8.8), and the
coreflection universal property exhibiting $\mathbf{Stone}$ as a coreflective subcategory of
$\mathbf{Spec}$ (Theorem 8.10).

All declarations in `Papers/arxiv_2402_03134/` live inside `namespace Papers.arxiv_2402_03134`
and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on
Mathlib's `Nucleus` and `Small` together with the predicative small-join frame infrastructure in
`PaperLib.Order.Frame.SmallJoinFrame.{Basic,Basis,Adjoint}` (`PaperLib.Order`) and prenuclei in
`PaperLib.Order.CompleteLattice.Idiom.Nucleus` (`PaperLib.Idiom.Prenucleus`).

Two compiled statements in `arXiv:2402.03134` require an additional spectrality hypothesis on the
ambient frame (Lemma 5.8 in Section 5 and the open-nucleus clause of Lemma 8.2 in Section 8); both
are documented with formalized counterexamples and sharp amended statements in
`## Formalization Notes`.

Regarding the type-theoretic setting of Section 2, Lemma 2.2 states in
univalent type theory an equivalence between (1) being $\mathcal{V}$-small
($\Sigma_{B : \mathcal{V}} (A \simeq B)$) being a mere proposition and (2) Univalence. In Lean 4,
Mathlib's `Small.{w} A` is `Prop`-valued (`∃ B : Type w, Nonempty (A ≃ B)`), so clause (1) holds
unconditionally via proof irrelevance without Univalence (`subsingleton_small`), whereas Lean 4's
`Prop`-valued equality `Eq` satisfies proof irrelevance (UIP) rather than HoTT Univalence (so
Univalence cannot hold on `Type` in Lean 4 without contradiction). Complementing
`subsingleton_small`, `not_subsingleton_sigma_equiv` and `not_forall_subsingleton_sigma_equiv`
prove that the untruncated HoTT copy type `(B : Type w) × (A ≃ B)` fails to be a `Subsingleton`
in Lean 4.

## Module Map

| Module | Paper sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2402_03134/SpectralAndStone.lean` | Sections 2–4 | Smallness foundations (`subsingleton_small`, `not_subsingleton_sigma_equiv`), embedding families, local smallness, spectral maps, spectral/clopen bases, split support, `isSmallSpectral_tfae`, `isSmallStone_tfae` (building on `PaperLib.Order.Frame.SmallJoinFrame.{Basic,Basis}`) |
| `Papers/arxiv_2402_03134/PosetalAdjoint.lean` | Section 5 | Unspecified-basis posetal Adjoint Functor Theorem, Heyting implication, right adjoints, perfect maps, `isPerfect_iff_isSpectralMap`, `ULift.{1} ℝ≥0∞` counterexample (building on `PaperLib.Order.Frame.SmallJoinFrame.Adjoint`) |
| `Papers/arxiv_2402_03134/ScottNuclei.lean` | Sections 6–7 | `IsSmallScottContinuous`, `prenucleusCompList` (over `PaperLib.Idiom.Prenucleus`), `ScottNucleus`, `PatchFrame`, finite-composition joins over `List I`, distributivity, directed pointwise joins, basic ordering |
| `Papers/arxiv_2402_03134/PatchStone.lean` | Section 8.1 | Closed/open nuclei, Lemma 8.1, `ULift.{1} (Opens (ℕ ⊕ Bool))` counterexample, counit perfectness, compactness, complementation, Johnstone's decomposition, `isSmallStone_patchFrame` |
| `Papers/arxiv_2402_03134/Coreflection.lean` | Section 8.2 | Clopen complements, `patchLift_gc` (Lemma 8.9), `patch_coreflection_existsUnique` (Theorem 8.10), `patchMap` functoriality, Sierpiński/Bool non-vacuity witness |

## Source Correspondence

- **Section 2 (Foundations)**: `Small` (`defn:vsmall`), `subsingleton_small`, `not_subsingleton_sigma_equiv`, & `not_forall_subsingleton_sigma_equiv` (Lemma 2.2: clause (1) on Mathlib's `Prop`-valued `Small`, plus refutation of subsingleton-ness for the untruncated HoTT copy type `(B : Type w) × (A ≃ B)` under UIP; clause (2) Univalence does not hold on `Type` in Lean 4 due to UIP), `IsLocallySmall` (`defn:local-smallness`), `PropResizing` (propositional resizing), `setReplacement` (`defn:sr`, `rmk:sr-special-case`), `PaperLib.Order.Fam` (`defn:family`), `PaperLib.Order.IsEmbedding` (`defn:embedding`), `EmbFam` (`defn:emb-family`).
- **Section 3 (Locales)**: `PaperLib.Order.SmallJoinFrame` (`defn:frame`), `localSmallness_le_iff_eq` & `le_iff_inf_eq_and_eq_iff_le_and_le` (Lemma 3.2), `PaperLib.Order.SmallFrameHom` (`defn:frame-homomorphism`), `Nucleus` & `PaperLib.Idiom.Prenucleus` (`defn:nucleus`), `PaperLib.Order.IsSmallDirected` (`defn:directed`), `PaperLib.Order.SmallBasis` & `PaperLib.Order.SmallIntensionalBasis` (`defn:ext-basis`, `defn:int-basis`, `rmk:directification`), `small_basisRange` (Lemma 3.8).
- **Section 4 (Spectral and Stone Locales)**: `PaperLib.Order.SmallWayBelow` (`defn:way-below`), `subsingleton_smallWayBelow` (Lemma 4.2), `PaperLib.Order.IsSmallCompact`, `PaperLib.Order.IsSmallCompactFrame` (`defn:compact-locale`), `PaperLib.Order.IsSmallSpectral` (`defn:spectral-locale`), `subsingleton_isSmallSpectral` (Lemma 4.6), `IsSpectralMap` (`defn:spectral-map`), `PaperLib.Order.IsSmallSpectral.le_iff_forall_compact` (Lemma 4.8), `IntensionalSpectralBasis` & `ExtensionalSpectralBasis` (`defn:int-spec-basis`), `PaperLib.Order.SmallIntensionalBasis.exists_eq_of_isSmallCompact` (Lemma 4.10), `basisRangeEquivCompact` (Lemma 4.11), `isSmallSpectral_of_intensional` (Lemma 4.12), `extensionalSpectralBasisOfSpectral` (Lemma 4.13), `IntensionalSpectralBasis.extensionalize` (Lemma 4.15), `splitSupportSpectralBasis` (Lemma 4.16), `isSmallSpectral_tfae` & `spectralBasisSpecifiedEquiv` (Theorem 4.17), `PaperLib.Order.SmallWellInside` (`defn:well-inside`), `PaperLib.Order.IsSmallClopen` (`defn:clopen`), `PaperLib.Order.SmallWellInside.mono` (Lemma 4.20), `PaperLib.Order.IsSmallStone` (`defn:stone-locale`), `subsingleton_isSmallStone` (Lemma 4.22), `PaperLib.Order.SmallWellInside.smallWayBelow` (Lemma 4.23), `PaperLib.Order.IsSmallStone.smallWayBelow_implies_wellInside` (Lemma 4.24), `PaperLib.Order.IsSmallStone.compactEquivClopen` & `PaperLib.Order.IsSmallStone.isSmallCompact_iff_isSmallClopen` (Lemma 4.25), `PaperLib.Order.IsSmallStone.toIsSmallSpectral` (Lemma 4.26), `IntensionalClopenBasis` & `ExtensionalClopenBasis` (+ `.extensionalize`, Lemma 4.28), `isSmallStone_of_intensional` (Lemma 4.29), `isSmallStone_tfae` & `stoneBasisSpecifiedEquiv` (Theorem 4.30).
- **Section 5 (Posetal Adjoint Functor Theorem)**: `GaloisConnection`, `posetalAdjointFunctorTheorem_nonempty` (Theorem 5.2), `himpOfNonempty` & `spectralHimp` (`defn:heyting-implication`), `rightAdjointOfNonempty`, `PaperLib.Order.SmallFrameHom.IsPerfect`, `isPerfect_iff_of_nonempty`, & `isPerfect_iff_exists_gc_of_nonempty` (`defn:perfect-map`), `PaperLib.Order.SmallFrameHom.IsPerfect.map_smallWayBelow` (Lemma 5.6), `isSpectralMap_of_isPerfect` (Lemma 5.7), `isPerfect_iff_isSpectralMap` & `not_isPerfect_iff_isSpectralMap_of_smallBasis` (Lemma 5.8, see `## Formalization Notes`).
- **Sections 6–7 (Scott Continuous Nuclei and Joins)**: `Nucleus.instSemilatticeInf` & `Nucleus.instBoundedOrder` (Lemma 6.1), `ScottNucleus.instSemilatticeInf` & `ScottNucleus.instOrderTop` (Lemma 6.2), `ScottNucleus.directed_famSup_apply` (Lemma 7.1), `prenucleusCompList` & `ScottNucleus.compList` (Lemma 7.3), `prenucleusCompList_le_of_le` & `ScottNucleus.compList_le` (Lemma 7.4), `ScottNucleus.compList_isSmallScottContinuous` (Lemma 7.5), `isSmallDirected_prenucleusCompList` & `ScottNucleus.isSmallDirected_compList` (Lemma 7.6), `prenucleusCompList_inf_le` & `ScottNucleus.compList_inf_le` (Lemma 7.7), `ScottNucleus.famSupNucleus` & `ScottNucleus.famSup_apply` (Theorem 7.8), `ScottNucleus.inf_famSupNucleus_eq` (Lemma 7.9), `PatchFrame` & `ScottNucleus.instSmallJoinFrame` (Theorem 7.8), `ScottNucleus.le_iff_forall_compact` & `ScottNucleus.small_le` (Lemma 7.11).
- **Section 8 (Coreflection Property of Patch)**: `closedNucleus`, `closedNucleusHom`, `openNucleus`, `openScottNucleus`, `isSmallScottContinuous_of_compact_factor` (Lemma 8.1), `closedNucleus_isSmallScottContinuous`, `openNucleus_isSmallScottContinuous`, `not_openNucleus_isSmallScottContinuous_of_smallBasis` (Lemma 8.2, see `## Formalization Notes`), `closedNucleusHom_gc` & `closedNucleusHom_rightAdjoint_eq_apply_bot` (Lemma 8.3), `closedNucleusHom_isPerfect` (Lemma 8.4), `isSmallCompactFrame_patchFrame` (Lemma 8.5), `closedNucleus_isCompl_openScottNucleus` (Lemma 8.6), `patchFrame_eq_famSup_compact`, `patchFrame_eq_famSup_pairs_apply`, & `patchFrame_eq_famSup_pairs` (Lemma 8.7), `isSmallStone_patchFrame` (Theorem 8.8), `patchLift_gc` (Lemma 8.9), `patchLiftHom`, `patch_coreflection_existsUnique`, & `patchMap` (Theorem 8.10), `patch_coreflection_nonvacuous` (intended-domain non-vacuity witness).

## Related formalizations

- **TypeTopology Locales.PatchLocale / Locales.UniversalPropertyOfPatch (Agda formalization by Ayberk Tosun, Igor Arrieta, and Martin Hotzel Escardo)** ([https://github.com/martinescardo/TypeTopology](https://github.com/martinescardo/TypeTopology)) — Authors' original Agda formalization in TypeTopology (modules Locales.PatchLocale, Locales.PatchProperties, and Locales.UniversalPropertyOfPatch, indexed at https://martinescardo.github.io/TypeTopology/Locales.index.html) accompanying arXiv:2402.03134 (Math. Struct. Comp. Sci. 35, e18, 2025); this Lean 4 package is an independent AI-generated formalization from the paper.
