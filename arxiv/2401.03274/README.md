# Generating Proof Systems for Three-Valued Propositional Logics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Vitor Greati, Giuseppe Greco, Sérgio Marcelino, Alessandra Palmigiano, and Umberto Rivieccio, *"Generating proof systems for three-valued propositional logics"* (`arXiv:2401.03274v1`).

## Scope & Verification Summary

- **Coverage**: Formalizes all compiled mathematical definitions, case studies, calculi, soundness/completeness/analyticity theorems, streamlining procedures, rule/proof translations, and counterexamples across Sections 2–6 of `arXiv:2401.03274v1` (`Preliminaries.tex`, `CaseStudies.tex`, `3LabelledCalculi.tex`, `MultipleConclusionCalculi.tex`, and `ComparisonBetween3labelledAndMultipleConclusionCalculi.tex`).
- **Formalization Notes**: Five compiled-source mathematical discrepancies have formal genuine-carrier counterexamples and sharp repairs in [`Errata.lean`](Papers/arxiv_2401_03274/Errata.lean) and [`ErrataLabelled.lean`](Papers/arxiv_2401_03274/ErrataLabelled.lean) (see `## Formalization Notes` below).

## Source & Attribution

- **Title**: *Generating proof systems for three-valued propositional logics*
- **Author(s)**: Vitor Greati, Giuseppe Greco, Sérgio Marcelino, Alessandra Palmigiano, Umberto Rivieccio
- **Copyright**: Copyright © 2024 Vitor Greati, Giuseppe Greco, Sérgio Marcelino, Alessandra Palmigiano, Umberto Rivieccio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.03274 (`arXiv:2401.03274v1`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers.arxiv_2401_03274`](Papers/arxiv_2401_03274/) | Umbrella module re-exporting all formalization modules |
| [`Defs.lean`](Papers/arxiv_2401_03274/Defs.lean) | Section 2 consequence relations, logical matrices, Figure 1 truth tables, Table 1 signatures |
| [`CaseStudies.lean`](Papers/arxiv_2401_03274/CaseStudies.lean) | Section 3 definability, undefinability, paraconsistency, tautology coincidences, separations |
| [`ThreeLabelled.lean`](Papers/arxiv_2401_03274/ThreeLabelled.lean) | Section 4 3-labelled consequence relations, trivial matrices, generating rules, streamlining `(P1)`–`(P3)` |
| [`ThreeLabelledLukasiewicz.lean`](Papers/arxiv_2401_03274/ThreeLabelledLukasiewicz.lean) | Section 4 Łukasiewicz calculi `ℓ.Ł3` and `sℓ.Ł3`, cut-free completeness, `φ → (ψ → φ)` derivation |
| [`MultipleConclusion.lean`](Papers/arxiv_2401_03274/MultipleConclusion.lean) | Section 5 $\textsc{Set-Set}$ proof trees with discontinuation $\star$, $\Theta$-analyticity, duality |
| [`MultipleConclusionExamples.lean`](Papers/arxiv_2401_03274/MultipleConclusionExamples.lean) | Section 5 calculi $\mathsf{R}^{\to\neg}_{\mathbf{S3}}$, $\mathsf{R}_{\mathbf{BK}}$, $\mathsf{R}_{\mathbf{PK}}$, concrete proof trees |
| [`MonadicThreeValued.lean`](Papers/arxiv_2401_03274/MonadicThreeValued.lean) | Section 5.1 discriminator configurations, monadicity, $\mathsf{R}_{\mathbb{M}}$ completeness, `(S1)`–`(S5')`, two-designated dual |
| [`StreamliningExamples.lean`](Papers/arxiv_2401_03274/StreamliningExamples.lean) | Section 5.1 streamlined calculi (`Ł3`, `K`, `{→_K}`, `¬_G3`, `LP`, `P3`), adequacy of `S3`/`BK`/`PK`, `L7` monadicity |
| [`StreamliningDerivations.lean`](Papers/arxiv_2401_03274/StreamliningDerivations.lean) | Section 5.1 `StreamlinesSetSet` combinators, explicit `(S1)`–`(S5')` derivation for `¬_G3`, and 17 generated rules for `∧` (`ex:minmaxaxiomat`) |
| [`NonMonadicDisj.lean`](Papers/arxiv_2401_03274/NonMonadicDisj.lean) | Section 5.2 non-monadicity (`BK^∨`, `Ł3^→`, `G3^→`), bounded partition lemma, $\mathsf{R}^{\lor}_{\mathbf{BK}}$ completeness |
| [`NonMonadicImp.lean`](Papers/arxiv_2401_03274/NonMonadicImp.lean) | Sections 5.2.2–5.2.3 analytic completeness for $\mathsf{R}^{\to}_{\mathbf{\L_3}}$ and $\mathsf{R}^{\to}_{\mathbf{G3}}$ |
| [`LabelledComparison.lean`](Papers/arxiv_2401_03274/LabelledComparison.lean) | Section 6 rule-generation correspondence, Łukasiewicz examples, `⌊r⌋`, proof translation |
| [`Errata.lean`](Papers/arxiv_2401_03274/Errata.lean) | Counterexamples and sharp repairs for Formalization Notes 1–2 below |
| [`ErrataLabelled.lean`](Papers/arxiv_2401_03274/ErrataLabelled.lean) | Counterexamples for Formalization Notes 3–5 (labelled calculi and translation) below |

### Reusable Foundation Modules (`PaperLib.Logic.MatrixLogic`)

- [`PaperLib/Logic/MatrixLogic/Consequence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/MatrixLogic/Consequence.lean)
- [`PaperLib/Logic/MatrixLogic/Calculi.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/MatrixLogic/Calculi.lean)
- [`Papers/arxiv_2401_03274/Prerequisites/Logic/MatrixLogic/Monadic.lean`](Papers/arxiv_2401_03274/Prerequisites/Logic/MatrixLogic/Monadic.lean)
- [`Papers/arxiv_2401_03274/Prerequisites/Logic/MatrixLogic/FilterDuality.lean`](Papers/arxiv_2401_03274/Prerequisites/Logic/MatrixLogic/FilterDuality.lean)
- [`Papers/arxiv_2401_03274/Prerequisites/Logic/MatrixLogic/Labelled3.lean`](Papers/arxiv_2401_03274/Prerequisites/Logic/MatrixLogic/Labelled3.lean)
- [`Papers/arxiv_2401_03274/Prerequisites/Logic/MatrixLogic/LabelledStreamlining.lean`](Papers/arxiv_2401_03274/Prerequisites/Logic/MatrixLogic/LabelledStreamlining.lean)

## Formalization Notes

During formalization of the compiled source of `arXiv:2401.03274v1`, five statements required minor repairs; each is documented with a compiling genuine-carrier counterexample and sharp repair under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2401_03274/Errata.lean), [`ErrataLabelled.lean`](Papers/arxiv_2401_03274/ErrataLabelled.lean), or the corresponding section module.

1. **Monadicity of Pałasińska's $\mathbf{L_8}$** (`CaseStudies.tex:1224-1228`, `arXiv:2401.03274v1`): The paper remarks that $\mathbf{L_8}$ lacks the monadicity expressiveness requirement for the Section 5.1 recipe ($D = \{\mathbf{t}\}$). While the depth-$1$ unary schema $p \bullet_8 p$ fails to separate $\mathbf{f} = 0$ and $\mathbf{u} = 1$ (`Papers.arxiv_2401_03274.l8_depthOne_not_separator`), the depth-$2$ schema $(p \bullet_8 p) \bullet_8 p$ does separate them, so $\mathbb{M}_{\mathbf{L_8}}$ is monadic (`Papers.arxiv_2401_03274.l8_isMonadic`) and admits a finite, finitary, adequate, $\{p, (p \bullet_8 p) \bullet_8 p\}$-analytic $\textsc{Set-Set}$ calculus via the Section 5.1 recipe (`Papers.arxiv_2401_03274.l8_monadicThreeValCalculus`).
2. **Substitution quantifier in streamlining criterion `(S5)`** (`MultipleConclusionCalculi.tex:1093-1100`, Theorem `\label{the:streamlining}`, `arXiv:2401.03274v1`): Restricting $\sigma$ to $\sigma : P \to \mathrm{subf}(\Delta)$ leaves $\mathsf{t}^\sigma$ unchecked at formulas in $\mathrm{subf}^\Theta(\Delta) \setminus \mathrm{subf}(\Delta)$. On $\mathbb{M}_{\mathbf{K}}^{\neg\land\lor}$ with $\Theta = \{u, \neg u, \neg^2 u, \neg^4 u, \neg^6 u\}$, the 16-rule calculus `s5CounterCalculus` and two-step proof `s5ProofTree` satisfy the literal `(S5)` condition (`Papers.arxiv_2401_03274.s5_literal_quantifier_satisfied`), yet erasing `s5RuleZero` breaks $\Theta$-analyticity on $\{x \land y\} \triangleright \{x\}$ (`Papers.arxiv_2401_03274.s5_erased_not_thetaAnalytic`). Quantifying over arbitrary substitutions $\sigma : P \to \mathcal{L}$ repairs the criterion (`Papers.arxiv_2401_03274.streamlineS5_removeAnalyticDerivable`).
3. **Output label side condition in Theorem `\label{thm:FullMultipleIFFFullLabelledCalcluli}`** (`ComparisonBetween3labelledAndMultipleConclusionCalculi.tex:20-59`, `arXiv:2401.03274v1`): Requiring $\mathbf{V}_3 = \{\bar y_1, \bar y_2, \conn_{\mathbf{A}}(\nu_1, \dots, \nu_n)\}$ leaves the conclusion label $\nu$ unconstrained. On $\mathbb{M}_{\mathbf{\L_3}}$ for unary $\neg$ at $\nu_1 = 0$, taking $\nu = 0, \bar y_1 = 0, \bar y_2 = 1$ puts both generated $\textsc{Set-Set}$ rules in the calculus while the 3-labelled rule with conclusion $0 : \neg p_0$ is neither generated nor valid (`Papers.arxiv_2401_03274.fullMultipleIFF_missing_output_counterexample`). Requiring $\mathbf{V}_3 = \{\bar y_1, \bar y_2, \nu\}$ repairs the equivalence (`Papers.arxiv_2401_03274.baazLogicalRule_iff_ndMonadicOpRule_pair`).
4. **Subformula-closure requirement in $\Theta$-analytic proof translation** (`ComparisonBetween3labelledAndMultipleConclusionCalculi.tex:270-353`, Proof Translation Theorem, `arXiv:2401.03274v1`): Translating a $\Theta$-analytic $\textsc{Set-Set}$ step via Lemma `\label{lem:Derivability-MultipleToLabelledCalculi}` stays inside $\mathrm{subf}^\Theta(\Phi \cup \Psi)$ only when $\mathrm{subf}(\mathrm{subf}^\Theta(\Phi \cup \Psi)) = \mathrm{subf}^\Theta(\Phi \cup \Psi)$. For $\mathbb{M}_{\mathbf{\L_3}}$ with non-subformula-closed $\Theta = \{u, \neg^2 u\}$, the sound two-rule calculus `skipSubfCalculus` has a $\Theta$-analytic proof of $(\{x\}, \{x \lor y\})$ whose translated first step admits no cut-enabled derivation in $s\ell.\mathbf{\L_3}$ bounded by $\mathrm{subf}^\Theta(\{x, x \lor y\})$ (`Papers.arxiv_2401_03274.thetaNonSubfClosed_translation_counterexample`). Either assuming $\Theta$ is subformula-closed modulo $u$ (`Papers.arxiv_2401_03274.setSetProof_to_threeProvable_thetaAnalytic`) or bounding the translated proof by $\mathrm{subf}(\mathrm{subf}^\Theta(\Phi \cup \Psi))$ (`Papers.arxiv_2401_03274.setSetProof_to_threeProvable_setSubtermClosure`) repairs the statement.
5. **Rule-validity and completeness hypotheses in 3-labelled streamlining preservation** (`3LabelledCalculi.tex:463-470`, Section 4 Proposition, `arXiv:2401.03274v1`): Because `(P2)` replaces a rule by any sound rule with strictly fewer premises, both rule-validity and sequent completeness of $G$ are needed: without completeness, equivalence and cut-elimination preservation fail (`Papers.arxiv_2401_03274.threeLabelledStreamlining_without_completeness_counterexample`); without rule-validity, soundness preservation fails (`Papers.arxiv_2401_03274.threeLabelledStreamlining_without_validity_counterexample`). Adding rule-validity (for soundness and forward cut-free rule derivability) and sequent completeness (for backward rule derivability and cut-elimination preservation) yields the sharp statement (`Papers.arxiv_2401_03274.threeLabelledStreamlining_proposition`).
