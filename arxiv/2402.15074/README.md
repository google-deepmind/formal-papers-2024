# Interpretation of Inaccessible Sets in Martin-Löf Type Theory with One Mahlo Universe

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuta Takahashi, *Interpretation of Inaccessible Sets in Martin-Löf Type Theory with One Mahlo Universe* (`arXiv:2402.15074v5`).

All results in this formalization hold unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero unproved hypotheses. Every compiled definition, example, lemma, proposition, and theorem in Sections 1–3 and Appendices A–B of `mahlo_czf_final.tex` is formalized inside `namespace Papers.arxiv_2402_15074`.

## Source & Attribution

- **Title**: *Interpretation of Inaccessible Sets in Martin-Löf Type Theory with One Mahlo Universe*
- **Author(s)**: Yuta Takahashi
- **Copyright**: Copyright © 2025 Yuta Takahashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15074 (`arXiv:2402.15074v5`); DOI: https://doi.org/10.46298/lmcs-21(4:16)2025; Logical Methods in Computer Science, Volume 21, Issue 4 (October 30, 2025) lmcs:13122
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Highlights

- **Setzer's Mahlo universe and higher-order universe operators (`Universes.lean`, `MahloModel.lean`)**: Universe-polymorphic intensional `TarskiUniverse` and `MahloUniverse` classes (with separate `HasExtensionalId` for Appendix B), canonical `typeTarskiUniverse` / `typeHasExtensionalId` and Mahlo-cardinal `mahloUniverseOfIsMahlo` realizations on `↥(V_ κ.ord)`, Palmgren-style higher-order universe operator `uMahlo : FamOp M → FirstOrderOp M`, and super-universe closure examples (`universeAboveOp`, `superUniverseOp`, `superViaUMahlo`).
- **Set-theoretic $\mathrm{CZF}_\pi$ inside $\mathrm{CZF}_M$ (`CZFMahlo.lean`)**: First-order $\mathrm{CZF}^-$ and $\mathrm{CZF}$ satisfaction (`IsCZFMinusModel`, `IsCZFModel`), regular, set-inaccessible, and $\alpha$-set-inaccessible sets (`IsSetInaccessibleOfOrder`), Mahlo sets (`IsMahloZFSet`), Rathjen's theorem (`isCZFModel_and_satisfiesPiNumbers_of_isMahloZFSet`), and `vonNeumann` / `hereditarilyLT` realizations.
- **Constructive iterative-set hierarchy and `Pi-Numbers` (`IterativeSets.lean`, `AczelCZF.lean`, `AczelInaccessible.lean`, `Hierarchy.lean`, `PiNumbers.lean`)**: Aczel's iterative sets `IterativeSet`, `BisimType` (bridged to `WType.Bisim`), propositions-as-types interpretation of all eight `CZF` axioms and `REA` (`reaSet`, `isRegularV_reaSet`), transfinite hierarchy of subuniverses `SubUni` and iterative sets `inaccSetV`, Main Lemma `exists_memType_inaccSetV_child_of_memType`, and the main theorem `czfPiNumbersV` interpreting `Pi-Numbers` (with set-family form `czfPiNumbersV_setFamily` and concrete Mahlo realization `mahloModel_czfPiNumbers`).
- **Syntactic `MLM` rules and extensional `Acc` construction (`MLMSyntax.lean`, `MLMRules.lean`, `ExtensionalAcc.lean`)**: Full formal syntax, capture-avoiding substitution, $\alpha$-equivalence, and mutual inductive judgement system of $\mathbf{MLM}$, plus the extensional `W`-type construction `ExtAcc`, proof irrelevance `extAcc_eq`, derived rules (`extProg`, `extElimAcc`), equivalence `extAccEquivTcAcc`, and simulation `czfPiNumbersV_via_extAcc`.

## Module Map

- [Papers/arxiv_2402_15074.lean](Papers/arxiv_2402_15074/) — Umbrella module re-exporting all submodules.
- [Universes.lean](Papers/arxiv_2402_15074/Universes.lean) — `TarskiUniverse`, `MahloUniverse`, `uMahlo`, and super-universe examples (Section 2).
- [MahloModel.lean](Papers/arxiv_2402_15074/MahloModel.lean) — Grothendieck-universe and Mahlo-cardinal semantics of `TarskiUniverse` and `MahloUniverse` on `↥(V_ κ.ord)`.
- [CZFMahlo.lean](Papers/arxiv_2402_15074/CZFMahlo.lean) — Set-theoretic $\mathrm{CZF}$, $\alpha$-set-inaccessibility, Mahlo sets, and $\mathrm{CZF}_\pi$ inside $\mathrm{CZF}_M$ (Section 3.1).
- [IterativeSets.lean](Papers/arxiv_2402_15074/IterativeSets.lean) — Aczel's iterative sets, `BisimType`, set operations, `tcV`, `tiTc`, and `TcAcc` (Section 3.2, Appendix B).
- [AczelCZF.lean](Papers/arxiv_2402_15074/AczelCZF.lean) — Constructive `CZF` axioms on `IterativeSet` and subuniverse model transfer `isCZFModelV_uniIterSet`.
- [AczelInaccessible.lean](Papers/arxiv_2402_15074/AczelInaccessible.lean) — Regularity, `REA`, set-inaccessibility, and constructive $\alpha$-set-inaccessibility lemmas.
- [Hierarchy.lean](Papers/arxiv_2402_15074/Hierarchy.lean) — Iterator `phiIter`, subuniverse hierarchy `SubUni`, iterative set hierarchy `inaccSetV`, and reflection lemmas (Section 3.2).
- [ExtensionalAcc.lean](Papers/arxiv_2402_15074/ExtensionalAcc.lean) — Extensional identity/funext rules, `ExtAcc`, proof irrelevance, and `extAccEquivTcAcc` (Appendix B).
- [MLMSyntax.lean](Papers/arxiv_2402_15074/MLMSyntax.lean) — Pre-terms, pre-types, capture-avoiding substitution, contexts, and $\alpha$-equivalence of $\mathbf{MLM}$ (Section 2.1, Appendix A).
- [MLMRules.lean](Papers/arxiv_2402_15074/MLMRules.lean) — Mutual inductive inference rules of $\mathbf{MLM}$, derived $\Sigma$-projections, and sample derivations (Section 2.1, Appendix A).
- [PiNumbers.lean](Papers/arxiv_2402_15074/PiNumbers.lean) — Main `Pi-Numbers` theorem `czfPiNumbersV`, extensional simulation `czfPiNumbersV_via_extAcc`, and `mahloModel_czfPiNumbers` (Section 3.2).

## Formalization Notes

None.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2402_15074'
```

## Related formalizations

- **Companion Agda formalization (Yuta Takahashi)** ([https://github.com/takahashi-yt/czf-in-mahlo](https://github.com/takahashi-yt/czf-in-mahlo)) — Original Agda formalization referenced in arXiv:2402.15074; this Lean 4 package is an independent AI-generated formalization from the paper.
