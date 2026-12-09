# Formalization of `arXiv:2408.11651v4`: Boolean Basis, Formula Size, and Number of Modal Operators

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Boolean basis, formula size, and number of modal operators*
- **Author(s)**: Christoph Berkholz, Dietrich Kuske, Christian Schwarz
- **Copyright**: Copyright © 2025 Christoph Berkholz, Dietrich Kuske, Christian Schwarz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.11651 (`arXiv:2408.11651v4`); DOI: https://doi.org/10.46298/lmcs-21(3:10)2025; Logical Methods in Computer Science, Volume 21, Issue 3 (July 28, 2025) lmcs:14094
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Formalization Scope

This folder formalizes the compiled version `arXiv:2408.11651v4` (`final.tex`, published in *Logical Methods in Computer Science*, Vol. 21, Issue 3, July 28, 2025) completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

All definitions, propositions, lemmas, theorems, corollaries, and examples in the compiled paper are formalized on shared modal-logic and Boolean-basis carriers (`PaperLib.Logic.Modal.{BooleanOp,PropBasis,ModalBasis}`), using the paper's assumption of an infinite variable type (`[Infinite V]`) where completeness or variable-freshness requires arbitrarily many propositional variables:

1. **Succinctness framework & basis reductions** (`Defs.lean`): $\kappa$-translations, polynomial and sub-exponential translations, equal succinctness, equivalence classes, and linear conjunction/constant elimination (`§2`, `§3.4`).
2. **Coordinate representations** (`Representations.lean`): $\mathrm{PL}[G]$-representations of $(f, i)$, majority and bi-implication examples (`Example 3.5`), characterization of $\mathrm{PL}[\mathrm{DMor}]$ vs $\mathrm{PL}[\mathrm{DMor}_\leftrightarrow]$ via local monotonicity (`Proposition 3.11`), and Pelletier--Martin synthesis of $\mathrm{DMor}$ and $\mathrm{DMor}_\leftrightarrow$ in complete bases with $\top, \bot$ (`Theorem 3.12`, `Propositions 3.13–3.15`).
3. **$F$-derivatives and rank bounds** (`DerivativeRank.lean`): linear fragments $N_{F,G}$, $F$-derivatives and $F$-rank, exponential rank lower bounds (`Lemma 3.8`), logarithmic-rank translation bounds (`Lemma 3.9`), and polynomial translations from finite $\mathrm{PL}[G]$-representations (`Proposition 3.10`).
4. **Exponential succinctness separation in $\mathrm{T}$ and $\mathrm{K}$** (`SeparationT.lean`): witness sequence $\varphi_n$, alternating modal sequences, exponential $\lozenge$-count and formula-size lower bounds (`Lemmas 4.1–4.2` and `Appendix`), and non-existence of sub-exponential translations into $\mathrm{ML}[\mathrm{DMor}]$ over `classT` and `classK` (`Theorem 4.3`).
5. **Logarithmic-depth balancing and collapse in $\mathrm{S5}$** (`CollapseS5.lean`): odd-norm counterexample and repaired balanced-tree split, depth $8(1 + \log_2 \|\varphi\|)$ balancing (`Lemma 4.5`, `Remark 4.6`), and polynomial translation of $\mathrm{ML}[\mathrm{DMor}_\leftrightarrow]$ into $\mathrm{ML}[\mathrm{DMor}]$ over `classS5` (`Lemma 4.7`).
6. **Main dichotomy and concrete witnesses** (`SuccinctnessClasses.lean`): polynomial translation dichotomy (`Theorem 3.2`), two-class theorem (`Corollary 3.3`), exact two-class classification over `classK` and `classT`, single-class collapse over `classS5` (`Theorem 4.4`), and concrete completeness and separation/collapse witnesses over `V = ℕ` (`{maj}`, `{nand}`, `{xor, conj, verum}`).

Two small proof-step discrepancies in the proofs of `Proposition 3.11(1)` and `Lemma 4.5` are documented with compiling counterexamples and verified repairs in [Formalization Notes](#formalization-notes); every numbered theorem, proposition, lemma, and corollary holds as stated.

## Module Map

- [`Papers/arxiv_2408_11651.lean`](Papers/arxiv_2408_11651/): root export module re-exporting all six formalization modules.
- [`Defs.lean`](Papers/arxiv_2408_11651/Defs.lean): translation notions (`HasKappaTranslations`, `HasPolyTranslations`, `IsSubexponential`, `HasSubexpTranslations`, `EquallySuccinct`) and linear conjunction/constant eliminations (`§2`, `§3.4`).
- [`Representations.lean`](Papers/arxiv_2408_11651/Representations.lean): `IsPLRepresentationAt`, `HasCoordRepresentation`, `HasOpRepresentations`, `HasRepresentations`, `Example 2.1`, `Example 3.5`, `Proposition 3.11` (with `not_equiv_paper_boole_shannon_display` / `equiv_repaired_boole_shannon_display`), `Theorem 3.12`, and `Propositions 3.13–3.15`.
- [`DerivativeRank.lean`](Papers/arxiv_2408_11651/DerivativeRank.lean): `InLinearFrag`, `derivTree`, `fRank`, `Lemma 3.8` (`two_pow_fRank_sub_one_le_fLeafCount`, `two_pow_fRank_sub_one_le_size`), `Lemma 3.9` (`exists_equivIn_classK_size_le_pow_fRank`, `hasKappaTranslations_of_representations_nat`, `exists_equivIn_classK_size_le_real_logb`), and `Proposition 3.10` (`hasPolyTranslations_of_hasRepresentations`).
- [`SeparationT.lean`](Papers/arxiv_2408_11651/SeparationT.lean): `phiSeq`, `evenModalList`, `oddModalList`, `Lemma 4.1`, `Lemma 4.2`, and `Theorem 4.3` (`not_hasSubexpTranslations_classT`, `not_hasSubexpTranslations_classK`, `not_equallySuccinct_extDeMorgan_deMorgan_classT`).
- [`CollapseS5.lean`](Papers/arxiv_2408_11651/CollapseS5.lean): `not_exists_half_leaf_split_three`, `exists_balanced_leaf_split`, `Lemma 4.5` (`exists_balanced_classS5`), `Remark 4.6` (`exists_balanced_propBasis`), and `Lemma 4.7` (`hasKappaTranslations_extDeMorgan_deMorgan_classS5`, `hasPolyTranslations_extDeMorgan_deMorgan_classS5`).
- [`SuccinctnessClasses.lean`](Papers/arxiv_2408_11651/SuccinctnessClasses.lean): `Theorem 3.2` (`hasPolyTranslations_classK_of_finite`, `hasPolyTranslations_of_finite`), `Corollary 3.3` (`equallySuccinct_deMorgan_or_extDeMorgan_classK`), exact `classK`/`classT` characterization, `Theorem 4.4` (`hasPolyTranslations_deMorgan_classS5_of_finite`, `equallySuccinct_classS5_of_complete`), and concrete `{nand}` / `{xor, conj, verum}` completeness, separation, and collapse witnesses over `V = ℕ`.

### Shared Upstream Carriers

- `Papers.arxiv_2408_11651.Prerequisites.Logic.Modal.BooleanOp`: graded finitary Boolean operations `BooleanOp`, standard bases (`deMorganBasis`, `extDeMorganBasis`), local monotonicity, and $\mathbb{F}_2$-affinity.
- `Papers.arxiv_2408_11651.Prerequisites.Logic.Modal.PropBasis`: propositional syntax `PropBasisFormula`, read-once linearization, truth-table semantics, Boole--Shannon normal form, and completeness equivalence (`isComplete_iff_isFuncComplete`).
- `Papers.arxiv_2408_11651.Prerequisites.Logic.Modal.ModalBasis`: modal syntax `ModalBasisFormula`, pointed Kripke semantics `PointedKripke`, classes `classK`, `classT`, and `classS5`, bounded morphisms, and $\mathrm{S5}$ modal-depth reduction.

## Formalization Notes

**Source**: Christoph Berkholz, Dietrich Kuske, and Christian Schwarz, *Boolean basis, formula size, and number of modal operators*, `arXiv:2408.11651v4` (*Logical Methods in Computer Science*, Vol. 21, Issue 3, July 28, 2025, DOI `10.46298/lmcs-21(3:10)2025`), compiled file `final.tex`.

All numbered theorems, propositions, lemmas, and corollaries in `arXiv:2408.11651v4` hold verbatim. Two intermediate displays/claims inside proofs require small corrections, documented below together with compiling counterexamples and repaired statements in Lean 4 under standard Lean axioms.

---

### 1. Boole--Shannon single-occurrence identity in the proof of Proposition 3.11(1)

- **Compiled location**: `final.tex` (`arXiv:2408.11651v4`), Proposition 3.11, proof of part (1), lines 1218–1222.
- **Discrepancy**: Starting from $(p_k \land \alpha) \lor (\lnot p_k \land \beta)$, the proof displays the formula
  $$(\alpha \land \beta) \lor \bigl(\lnot(\alpha \land \beta) \land (p_k \leftrightarrow (\alpha \land \lnot \beta))\bigr)$$
  as an equivalent $\mathrm{PL}[\mathrm{DMor}_\leftrightarrow]$-formula with at most one occurrence of $p_k$. However, under any valuation $I$ with $I(p_k) = \mathsf{false}$ and $\alpha = \bot$, $\beta = \bot$, the formula $(p_k \land \alpha) \lor (\lnot p_k \land \beta)$ evaluates to $\mathsf{false}$, whereas $(\alpha \land \beta) \lor (\lnot(\alpha \land \beta) \land (p_k \leftrightarrow (\alpha \land \lnot \beta)))$ evaluates to $(\bot \land \bot) \lor (\top \land (\mathsf{false} \leftrightarrow \bot)) = \mathsf{true}$.
- **Counterexample in Lean**: `Papers.arxiv_2408_11651.not_equiv_paper_boole_shannon_display` in `Papers/arxiv_2408_11651/Representations.lean`.
- **Repair**: Replacing the guard $\lnot(\alpha \land \beta)$ by $\alpha \lor \beta$ gives
  $$(\alpha \land \beta) \lor \bigl((\alpha \lor \beta) \land (p_k \leftrightarrow (\alpha \land \lnot \beta))\bigr),$$
  which is verified equivalent to $(p_k \land \alpha) \lor (\lnot p_k \land \beta)$ in `Papers.arxiv_2408_11651.equiv_repaired_boole_shannon_display` and still uses $p_k$ at most once. Proposition 3.11(1) (`hasOpRepresentations_extDeMorganBasis`) holds without change.

---

### 2. Odd-norm leaf-splitting bound in the proof of Lemma 4.5

- **Compiled location**: `final.tex` (`arXiv:2408.11651v4`), Lemma 4.5, lines 2324–2330, 2336–2337, and 2343–2346.
- **Discrepancy**: For a formula $\varphi \in \mathrm{ML}[\mathrm{DMor}_\leftrightarrow]$ with leaf count $m = \|\varphi\| \ge 2$, the proof argues from $\|\alpha\| = m - \|\beta\| + 1 < m - m/2 + 1 = m/2 + 1$ that $\|\alpha\| \le m/2$ (lines 2326 and 2346). Because $\|\alpha\|$ and $m$ are integers, $\|\alpha\| < m/2 + 1$ only implies $\|\alpha\| \le m/2$ when $m$ is even; when $m$ is odd it yields $2\|\alpha\| \le m + 1$. Specifically, for $m = 3$ and $\varphi = (p_1 \land p_2) \land p_3$, any single-occurrence split $\varphi = \alpha(\beta)$ with $\beta = f\langle \beta_1, \beta_2 \rangle$, $f \in \{\land, \lor, \leftrightarrow\}$, $\|\beta\| > 3/2$, and $\|\beta_1\|, \|\beta_2\| \le 3/2$ forces $\|\beta\| = 2$ and $\|\alpha\| = 2 > 3/2$. In addition, line 2336 writes that each child of $\beta$ has strictly fewer than $\|\varphi\|/2$ leaves, whereas at $m = 2$ both children have $1 \le 2/2$ (not $< 2/2$) leaves, and at odd $m \ge 3$ the induction step applies to $\|\alpha\| \le (m + 1)/2$ rather than $m/2$.
- **Counterexample in Lean**: `Papers.arxiv_2408_11651.not_exists_half_leaf_split_three` in `Papers/arxiv_2408_11651/CollapseS5.lean`.
- **Repair**: Using the exact integer bounds $2\|\alpha\| \le \|\varphi\| + 1$, $\|\varphi\| < 2\|\beta\|$, and $2\|\beta_1\|, 2\|\beta_2\| \le \|\varphi\|$ (`Papers.arxiv_2408_11651.exists_balanced_leaf_split`) together with an explicit inductive invariant covering $1 \le m \le 5$ and $(m + 1)^8 \le 4m^8$ for $m \ge 6$ (`exists_balanced_classS5_pow`), Lemma 4.5 (`exists_balanced_classS5`, depth $\le 8(1 + \log_2 \|\varphi\|)$) holds as stated.
