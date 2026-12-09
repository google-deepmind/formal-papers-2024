# Inferentialist Resource Semantics (`arXiv:2402.09217v6`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Inferentialist Resource Semantics* by Alexander V. Gheorghiu, Tao Gu, and
David J. Pym (`arXiv:2402.09217v6`).

## Formalization Notes

The following four compiled-source statement discrepancies in Alexander V. Gheorghiu, Tao Gu, and
David J. Pym, *Inferentialist Resource Semantics* (`arXiv:2402.09217v6`, `mfps.tex`) were
identified during formalization; each is accompanied by a machine-checked counterexample under the
standing assumptions of the paper together with the amended theorem proved under standard Lean
axioms.

1. **Finite vs. arbitrary contexts in Sandqvist's IPL completeness (`mfps.tex`, Section 2.1,
   lines 193 and 262–264)**:
   Line 193 fixes a denumerable set of atomic propositions $\mathbb{A}$ and lets $\Gamma$ denote a
   set of formulas without restricting $\Gamma$ to be finite (unlike Section 2.2, line 319, which
   specifies finite multisets). Over $\mathbb{A} = \mathbb{N}$, the infinite context
   $\Gamma = \{ p \mid p \in \mathbb{A} \}$ (`allAtomsCtx`) satisfies $\Gamma \Vdash \bot$ by
   Figure 1 (`mfps.tex`, lines 237, 239, 241), because supporting every atom in $\mathcal{C}$ is
   definitionally identical to $\Vdash_{\mathcal{C}} \bot$, whereas $\Gamma \not\vdash_{\mathrm{IPL}} \bot$
   since the Boolean valuation sending every atom to $\top$ models $\Gamma$.
   - *Counterexample*: `Papers.arxiv_2402_09217.ipl_infinite_context_counterexample` in
     `Papers/arxiv_2402_09217/BaseExtensionSemantics.lean`.
   - *Amended statement*: Restricting $\Gamma$ to finite sets of formulas (`Finset (IntFormula α)`,
     matching Sandqvist 2015) yields exact soundness and completeness in
     `Papers.arxiv_2402_09217.ipl_provable_iff_baseEntails`.

2. **Consequent base in the Figure 2 $(\otimes)$ support clause (`mfps.tex`, Section 2.2,
   Figure 2 `\label{fig:IMALL}`, line 358)**:
   In Figure 2, the right-hand side of the $(\otimes)$ clause writes
   $\forall \mathcal{X} \supseteq \mathcal{B},\, \forall U,\, \forall p$, if
   $\phi \fatcomma \psi \Vdash_{\mathcal{X}}^U p$ then $\Vdash_{\mathcal{B}}^{S \fatcomma U} p$,
   using the unextended base $\mathcal{B}$ in the consequent rather than the quantified extension
   $\mathcal{X}$ (compare the $(\oplus)$ and $(1)$ clauses on lines 360 and 363, which write
   $\mathcal{X}$). With $\mathcal{B}$ in the consequent, soundness fails for the derivable sequent
   $p_0, p_1 \vdash_{\mathrm{IMALL}} p_0 \otimes p_1$ at $\mathcal{B} = \emptyset$ and
   $S = \{p_0, p_1\}$ over $\mathbb{A} = \mathbb{N}$.
   - *Counterexample*: `Papers.arxiv_2402_09217.imall_printed_tensor_counterexample` in
     `Papers/arxiv_2402_09217/BaseExtensionSemantics.lean`.
   - *Amended statement*: Using the extended base $\mathcal{X}$ in the consequent
     (`Papers.arxiv_2402_09217.imall_baseSupports_tensor_iff`) restores base monotonicity as well
     as soundness and completeness (`Papers.arxiv_2402_09217.imall_deriv_iff_baseEntails`).

3. **Surrounding resource multiset in the Figure 2 $(0)$ support clause (`mfps.tex`, Section 2.2,
   Figure 2 `\label{fig:IMALL}`, line 364)**:
   In Figure 2, the $(0)$ clause writes $\Vdash_{\mathcal{B}}^S 0 \iff S \vdash_{\mathcal{B}} p$
   for all $p \in \mathbb{A}$, omitting quantification over surrounding resource multisets $U$
   ($S \fatcomma U \vdash_{\mathcal{X}} p$, analogous to the $(\bot)$ clause $U(S)$ in Figure 3,
   line 529). Without surrounding resources $U$, soundness fails for the derivable sequent
   $0, p_0 \vdash_{\mathrm{IMALL}} p_1$ over $\mathbb{A} = \mathbb{N}$ on the atomic base consisting
   of all zero-premise atomic axioms $\emptyset \vdash p$.
   - *Counterexample*: `Papers.arxiv_2402_09217.imall_printed_zero_counterexample` in
     `Papers/arxiv_2402_09217/BaseExtensionSemantics.lean`.
   - *Amended statement*: Quantifying over extended bases and surrounding resource multisets $U$
     (`Papers.arxiv_2402_09217.imall_baseSupports_zero_iff`) restores soundness and completeness
     (`Papers.arxiv_2402_09217.imall_deriv_iff_baseEntails`).

4. **Check-in base premise in the Airport Security example (`mfps.tex`, Section 4.1, lines 886
   and 894)**:
   Lines 878–883 require the check-in base $\mathcal{B}_1$ to support
   $\phi_1 = p \mathbin{-\mkern-6mu*} ((p \land t) * h)$ at $\varnothing_\times$, noting in prose on
   line 883 that wherever the resource bunch $h \fatcomma (t \fatsemi p)$ suffices, $p$ suffices.
   However, the displayed atomic rule schemas on lines 886 and 894 write the premise as
   $U(h \fatcomma t) \triangleright x$ instead of $U((p \fatsemi t) \fatcomma h) \triangleright x$.
   The rule schema $U(h \fatcomma t) \triangleright x \implies U(p) \triangleright x$ supports
   $p \mathbin{-\mkern-6mu*} (h * t)$ at $\varnothing_\times$, but does not support
   $p \mathbin{-\mkern-6mu*} ((p \land t) * h)$ when $p, t, h$ are distinct atoms in an ambient
   atom set with a fourth distinct atom (including $\mathbb{A} = \mathbb{N}$).
   - *Counterexample*: `Papers.arxiv_2402_09217.airport_printed_checkin_counterexample` and
     `Papers.arxiv_2402_09217.airport_printed_checkin_counterexample_nat` in
     `Papers/arxiv_2402_09217/Examples.lean`.
   - *Amended statement*: Restoring the shared passport component in the premise
     $U((p \fatsemi t) \fatcomma h) \triangleright x$ yields both the coarse and refined check-in
     bases supporting $\phi_1$ at $\varnothing_\times$
     (`Papers.arxiv_2402_09217.coarseCheckInBase_supports_airportPhi1` and
     `Papers.arxiv_2402_09217.refinedCheckInBase_supports_airportPhi1`).

## Source & Attribution

- **Title**: *Inferentialist Resource Semantics*
- **Author(s)**: Alexander V. Gheorghiu, Tao Gu, David J. Pym
- **Copyright**: Copyright © 2024 Alexander V. Gheorghiu, Tao Gu, David J. Pym (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.09217 (`arXiv:2402.09217v6`); DOI: https://doi.org/10.46298/entics.14727; Electronic Notes in Theoretical Informatics and Computer Science, Volume 4 - Proceedings of MFPS XL (December 11, 2024) entics:14727
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

Every definition, theorem, formal remark, semantic clause, and distributed-system case study in
`arXiv:2402.09217v6` is formalized and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems or unproved hypotheses:

- **Shared `PaperLib` foundations** (`PaperLib.Logic.Intuitionistic.BaseExtension`,
  `Papers.arxiv_2402_09217.Prerequisites.Logic.LinearLogic.BaseExtension`, `PaperLib.Logic.BunchedLogic.Bunch`,
  `PaperLib.Logic.BunchedLogic.BaseExtension`, and
  `PaperLib.Logic.BunchedLogic.Completeness`):
  - Sandqvist's base-extension semantics (`B-eS`), soundness, completeness over infinite atomic
    carriers, and single-atom sharpness for Intuitionistic Propositional Logic (`IPL`).
  - Bierman–Negri grouped atomic bases, resource-indexed base-extension semantics, natural
    deduction soundness, zero-clause surrounding-resource sharpness, and completeness over infinite
    atomic carriers for Intuitionistic Multiplicative-Additive Linear Logic (`IMALL`).
  - Bunches, one-hole contextual bunches and their bijection with single-hole bunches over
    `α ⊕ Unit`, coherent equivalence, bunch extension, `LBI` sequent calculus, sequent-style atomic
    bases, `BI` base-extension semantics, extension-closed derivability refinement, soundness, and
    completeness over infinite atomic carriers for the Logic of Bunched Implications (`BI`).
- **Paper modules** (`namespace Papers.arxiv_2402_09217`, exported via
  `Papers/arxiv_2402_09217.lean`):
  - `Papers/arxiv_2402_09217/BaseExtensionSemantics.lean` (Section 2): `IPL`, `IMALL`, and `BI`
    base-extension soundness and completeness equivalences, occurrence-sensitive sub-bunches,
    Piecha et al.'s incompleteness of naive meta-level disjunction, Prawitz's second-order atomic
    characterization of disjunction, conservative embedding of `IPL` into `BI`, sound embeddings
    of `IMLL` into `IMALL` and `BI`, and counterexamples for the three Section 2 statement
    discrepancies documented in `## Formalization Notes`.
  - `Papers/arxiv_2402_09217/ResourceSemantics.lean` (Sections 1 and 3): the general `(Gen-Inf)`
    inferentialist resource semantics structure (`ResourceSemantics`, `GenInf`, `Entails`) and its
    instantiations on `IPL`, `IMALL`, and `BI` (`inferentialist_unification_thesis`), the vending
    machine models in `IPL`, `IMALL`, ordered-monoid Kripke semantics on `(ℕ, ≤, +, 0)`, and `BI`
    base-extension semantics, `IMALL` tensor-of-atoms reductions and simulation rules, and sharing
    versus separation and modifying (`-*`) versus non-modifying (`→`) implications in `BI`.
  - `Papers/arxiv_2402_09217/Examples.lean` (Sections 4 and 5): the six-location Airport Security
    architecture (Figure 4), end-to-end sequent and base-extension passport-to-flight derivations,
    non-vacuous union bases, the printed check-in rule counterexample and repaired coarse and
    refined check-in bases, the Bunched Money two-of-three multi-factor authentication policy and
    its security-separation guarantees, and general distributed-system compositionality and
    subsystem refinement (Figure 5).

Informal prose commentary on future extensions (such as adding action or epistemic modalities in
Section 6) is outside the theorem-bearing scope of the paper. See `## Formalization Notes`
for formalization notes on four statement discrepancies in `arXiv:2402.09217v6`.
