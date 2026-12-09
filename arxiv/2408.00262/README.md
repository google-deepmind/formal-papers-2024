# Semantical Analysis of Intuitionistic Modal Logics between CK and IK (`arXiv:2408.00262v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jim de Groot, Ian Shillito, and Ranald Clouston, *Semantical Analysis of
Intuitionistic Modal Logics between CK and IK* (`arXiv:2408.00262v3`).

## Formalization Notes

**Paper**: Jim de Groot, Ian Shillito, Ranald Clouston, *Semantical Analysis of Intuitionistic Modal Logics between CK and IK*, `arXiv:2408.00262v3` (`LICS2025-revision.tex`).

None.

## Source & Attribution

- **Title**: *Semantical Analysis of Intuitionistic Modal Logics between CK and IK*
- **Author(s)**: Jim de Groot, Ian Shillito, Ranald Clouston
- **Copyright**: Copyright © 2025 Jim de Groot, Ian Shillito, Ranald Clouston (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.00262 (`arXiv:2408.00262v3`); arXiv cs.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, finite countermodel constructions,
and open-question predicates of `arXiv:2408.00262v3` (`LICS2025-revision.tex`) are formalized
inside `namespace Papers.arxiv_2408_00262` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no additional axioms or conditional conjecture hypotheses
assumed on any proved theorem.

Formulas, generalized Hilbert calculi ($\mathsf{CK}_{\Box}$ and $\mathsf{CK} \oplus \mathsf{Ax}$),
prime theories, birelational Kripke frames with a maximal exploding world, persistent valuations,
forcing, and diamond-free fragment predicates are stated on the shared universe-polymorphic
carriers in `PaperLib.Logic.IntuitionisticModal.{Syntax,Semantics,DiamondFree}` (`namespace
IntuitionisticModal`) over an arbitrary propositional variable alphabet `P: Type u` (requiring
only `p ≠ q` where binary axiom schemas $\mathsf{C}_{\Diamond}$, $\mathsf{I}_{\Diamond\Box}$, or
$\mathsf{wCD}$ instantiate two distinct propositional letters, with open-question `Prop`
definitions fixed on the countably infinite variable alphabet `ℕ` at distinct letters `0` and `1`).

## Module Map

- `Papers/arxiv_2408_00262.lean`: top-level umbrella module exporting all paper modules.
- `Papers/arxiv_2408_00262/CanonicalCK.lean` (Sections III–IV): generalized Hilbert rules and
  admissible structural properties (monotonicity, cut, uniform substitution, finitariness,
  deduction–detachment, modal $\mathrm{K}$-rule), deductive and prime theories, the Pair
  Lindenbaum lemma, Kripke persistence and soundness, segments and the canonical segment model
  $\mathfrak{M}_{\mathsf{CK} \oplus \mathsf{Ax}}$, the diamond-existence lemma, the segment truth
  lemma, general strong completeness, and strong completeness for $\mathsf{CK}$ and
  $\mathsf{CK}_{\Box}$.
- `Papers/arxiv_2408_00262/Correspondence.lean` (Section V): sufficient frame conditions
  $(\mathsf{N}_{\Diamond}\text{-suff})$, $(\mathsf{C}_{\Diamond}\text{-suff})$, and
  $(\mathsf{I}_{\Diamond\Box}\text{-suff})$, comparison with forward confluence
  $(\mathsf{C}_{\Diamond}\text{-strong})$ and Fischer Servi confluence
  $(\mathsf{I}_{\Diamond\Box}\text{-weak})$, finite counterexample frames witnessing
  non-necessity of $(\mathsf{N}_{\Diamond}\text{-suff})$ and
  $(\mathsf{I}_{\Diamond\Box}\text{-suff})$, and exact frame correspondence theorems for
  $\mathsf{N}_{\Diamond}$, $\mathsf{C}_{\Diamond}$, and $\mathsf{I}_{\Diamond\Box}$.
- `Papers/arxiv_2408_00262/CanonicalExtensions.lean` (Section VI, part 1): $A$- and $B$-segment
  canonical models $\mathfrak{M}_{AB}$ for $\mathsf{C}_{\Diamond}$ and purposeful-segment
  ($P$-segment) canonical models $\mathfrak{M}_{P}$ for $\mathsf{I}_{\Diamond\Box}$, together with
  their truth lemmas, canonical frame property verifications, and strong completeness theorems for
  $\mathsf{CK} \oplus \mathsf{C}_{\Diamond}$ and $\mathsf{CK} \oplus \mathsf{I}_{\Diamond\Box}$.
- `Papers/arxiv_2408_00262/EightCompleteness.lean` (Section VI, part 2): prime-theory canonical
  models for extensions containing both $\mathsf{C}_{\Diamond}$ and $\mathsf{I}_{\Diamond\Box}$,
  soundness and strong completeness across all eight subsets
  $\mathsf{Ax} \subseteq \{\mathsf{N}_{\Diamond}, \mathsf{C}_{\Diamond},
  \mathsf{I}_{\Diamond\Box}\}$ with respect to sufficient/correspondence frame conditions, and
  individual specializations including $\mathsf{WK}$ and $\mathsf{IK}$.
- `Papers/arxiv_2408_00262/DiamondFree.lean` (Section VII): exploding-top frame transformation for
  conservativity of $\mathsf{CK} \oplus \mathsf{C}_{\Diamond} \oplus \mathsf{I}_{\Diamond\Box}$
  over $\mathsf{CK}_{\Box}$, modal-dead-end twin-world frame transformation for conservativity of
  $\mathsf{CK} \oplus \mathsf{C}_{\Diamond} \oplus \mathsf{N}_{\Diamond}$ over
  $\mathsf{CK}_{\Box}$, Grefe separation via $\neg\neg\Box\bot \to \Box\bot$, the exact subset
  characterization of conservativity over $\mathsf{CK}_{\Box}$, and Open Question 1 predicates.
- `Papers/arxiv_2408_00262/OtherAxioms.lean` (Section VIII): Kojima's weak normality axiom
  $\mathsf{N}_{\Diamond\Box}$ (exact correspondence, conservativity of
  $\mathsf{CK} \oplus \mathsf{N}_{\Diamond\Box}$ and
  $\mathsf{CK} \oplus \mathsf{C}_{\Diamond} \oplus \mathsf{N}_{\Diamond\Box}$, four strong
  completeness results, diamond-free separations via $\neg\neg\Box p \to \Box\neg\neg p$ and
  $\neg\Box\bot \to (\neg\neg\Box p \to \Box\neg\neg p)$, and Open Question 2) and the weak
  constant-domain axiom $\mathsf{wCD}$ (derivability from $\mathsf{I}_{\Diamond\Box}$,
  conservativity of $\mathsf{CK} \oplus \mathsf{wCD}$ and
  $\mathsf{CK} \oplus \mathsf{C}_{\Diamond} \oplus \mathsf{wCD}$, separation of
  $\mathsf{CK} \oplus \mathsf{N}_{\Diamond} \oplus \mathsf{I}_{\Diamond\Box}$ from $\mathsf{FIK}$,
  separation of $\mathsf{CK} \oplus \mathsf{N}_{\Diamond} \oplus \mathsf{wCD}$ from $\mathsf{CK}$
  via $\mathsf{wCD}_{\Box}$, and Open Question 3).

## Related formalizations

- **CK (Rocq mechanization by de Groot, Shillito, and Clouston)** ([https://github.com/ianshil/CK](https://github.com/ianshil/CK)) — Authors' original Rocq/Coq mechanization accompanying arXiv:2408.00262 (LICS 2025, DOI 10.1109/LICS65433.2025.00059); this Lean 4 package is an independent AI-generated formalization from the paper.
