# Stalnaker's Epistemic Logic (`arXiv:2404.14919v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Stalnaker's Epistemic Logic in Isabelle/HOL* by Laura P. Gamboa Guzman and Kristin Y. Rozier (`arXiv:2404.14919v1` / `arXiv:2404.14919v1`, EPTCS 402, 2024, pp. 4–17).

## Formalization Notes

All numbered propositions, lemmas, and theorems in Laura P. Gamboa Guzman and Kristin Y. Rozier, *Stalnaker's Epistemic Logic in Isabelle/HOL* (`arXiv:2404.14919v1`, EPTCS 402, 2024, pp. 4–17) hold as stated (and several lemmas stated for countable agent types hold for arbitrary agent types). One typographical discrepancy in the background table for topological $\mathrm{S4}$ is recorded below.

### 1. Axiom `T` in Table 2 (`document.tex`, §2.3, line 318)

- **Source location (`arXiv:2404.14919v1`)**: `document.tex`, Section 2.3 (*Topological semantics and its axioms*), Table 2 (`\label{tab_axioms_TopoS4}`, line 318). (Note also the minor variable-name slip on lines 299–303 of the preceding bulleted list, where the right-hand sides print $x \in v(x)$ and $M, x \models \dots$ in place of $w \in v(x)$ and $M, w \models \dots$.)
- **Note**: Table 2 prints Axiom `T` of the topological $\mathrm{S4}$ system as $\square \phi \to \psi$ (with an unconstrained formula $\psi$ in the consequent) rather than the veridicality/interior-deflation schema $\square \phi \to \phi$. In Section 4 (`document.tex`, line 556, `\Snippet{inductive:System-topoS4}`), the authors' formal inductive definition `System_topoS4` gives the intended schema `AT': ⊢_Top (K i p ⟶ p)`.
- **Counterexample on a nonempty topological space (`Papers/arxiv_2404_14919/TopoS4.lean`)**: Instantiating $\square \phi \to \psi$ at $\phi = \top$ and $\psi = \bot$ alongside Axiom `N` ($\square \top$) and Modus Ponens derives $\bot$ (`naiveTable2TopoS4_derives_bot` and `naiveTable2TopoS4_derives_all` for `NaiveTable2TopoS4`). On the nonempty discrete topological space `Bool` (`⊥ : TopologicalSpace Bool`), $K_i \top$ holds at `true : Bool` (`discreteBool_topologicalSatisfies_know_top`) whereas $K_i \top \to \bot$ fails at `true : Bool` (`not_discreteBool_topologicalSatisfies_know_top_imp_bot`), giving a counterexample to topological soundness of `NaiveTable2TopoS4` (`not_naiveTable2TopoS4_topologicalSound`).
- **Formalized statement**: `TopoS4Derives.axT` in `Papers/arxiv_2404_14919/TopoS4.lean` formalizes $K_i \varphi \to \varphi$ (matching `AT'` in `document.tex`, line 556), for which topological soundness (`TopoS4Derives.topologicalSound`), consistency (`not_topoS4Derives_bot`), equivalence with `SystemS4` (`topoS4Derives_iff_systemS4`), and relational and topological completeness (`validS4Frames_iff_topoS4Derives`, `validTopologicalSpaces_iff_topoS4Derives`) are proved.

## Source & Attribution

- **Title**: *Stalnaker's Epistemic Logic in Isabelle/HOL*
- **Author(s)**: Laura P. Gamboa Guzman, Kristin Y. Rozier
- **Copyright**: Copyright © 2024 Laura P. Gamboa Guzman, Kristin Y. Rozier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.14919 (`arXiv:2404.14919v1`, version `arXiv:2404.14919v1`, submitted 2024-04-23); DOI: https://doi.org/10.4204/EPTCS.402.4; EPTCS 402, 2024, pp. 4–17
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

Every definition, proposition, lemma, theorem, and corollary in `arXiv:2404.14919v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms, inside `namespace Papers.arxiv_2404_14919`:

- **Stalnaker's combined knowledge-and-belief logic and `S4.2` reduction (§2.1, Table 1, Proposition 1)**: Full syntax (`KBFormula I Var`), Kripke semantics, and Hilbert system (`StalnakerDerives`) for knowledge $K_i$ and belief $B_i$, proving $B_i \phi \leftrightarrow \neg K_i \neg K_i \phi$ (`stalnakerDerives_believe_iff`), derivability of axiom `.2` (`stalnakerDerives_ax2`), and exact conservativity of Stalnaker's system over multi-agent $\mathrm{S4.2}$ on belief-free formulas (`stalnakerDerives_toKB_iff_systemS42`), alongside completeness of `StalnakerDerives` over weakly directed preorders (`validS42Frames_iff_stalnakerDerives`).
- **Normal modal rewriting rules, Lindenbaum extension, and canonical models (§2.2, §3.1)**: Both `SetRel W W` frames and subcarrier `KripkeModel` structures, finite-list implication/conjunction equivalences (`Derives.conjunct_imp_iff_imply`, `Derives.know_conjunct_iff`), syntactic proofs of `Derives.know_and_imp_factor` and `Derives.know_and_dualKnow` without countability assumptions on agents, Lindenbaum maximal-consistency extensions via Zorn's lemma (`exists_isMCS_superset`) for arbitrary agent and variable types, canonical models (`MCS`, `canonicalFrame`), the Truth Lemma (`satisfies_canonicalFrame_iff`), and soundness and completeness of `SystemK` and `SystemS4`.
- **Axiom `.2`, canonical confluence, countable submodels, and `S4.2` completeness (§1, §3.2–3.3)**: Exact first-order frame correspondence between axiom `.2` and weak directedness (`isWeaklyDirectedFrame_iff_forall_validOnFrame_ax2`), Stalnaker's consistency-of-union proof of canonical weak directedness (`ax2_weakly_directed`, `isWeaklyDirectedFrame_canonicalFrame`) for arbitrary agent and variable cardinalities, downward Löwenheim–Skolem countable submodels (`exists_countable_submodel_of_ax2`) for countable languages, strong and weak completeness of $\mathrm{K}+.2$ and $\mathrm{S4.2}$ over both general and countable Kripke structures (`imply_completeness_systemK2`, `imply_completeness_systemS42`, `imply_completeness_systemS42_countable`, `validS42Frames_iff_systemS42`, `validCountableS42Frames_iff_systemS42`, `validS42Nat_iff_systemS42`), and strict separation $\mathrm{S4} \subsetneq \mathrm{S4.2} \subsetneq \mathrm{S5}$ (`systemS4_ssubset_systemS42`, `systemS42_ssubset_systemS5`).
- **Topological semantics and topological `S4` axiomatization (§2.3, §4)**: Multi-agent topological satisfaction (`Formula.TopologicalSatisfies`) on `I → TopologicalSpace W` and its `interior` characterization (`Formula.topologicalSatisfies_know_iff_mem_interior`), specialization preorders (`specializationFrame`) and Alexandroff topologies (`alexandroffTopology`), the McKinsey–Tarski deductive system `TopoS4Derives`, deductive equivalence `TopoS4Derives φ ↔ SystemS4 φ` (`topoS4Derives_iff_systemS4`) for arbitrary agent types without countability hypotheses, and soundness and completeness of `TopoS4Derives` over both reflexive-transitive Kripke frames (`validS4Frames_iff_topoS4Derives`) and topological spaces (`validTopologicalSpaces_iff_topoS4Derives`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2404.14919v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2.1–2.2: Syntax, Kripke models, Table 1, Proposition 1 | `Papers/arxiv_2404_14919/SyntaxSemantics.lean` | `Formula`, `KBFormula`, `KripkeModel`, `Derives`, `StalnakerDerives`, `stalnakerDerives_believe_iff`, `stalnakerDerives_toKB_iff_systemS42` |
| §2.2, §3.1: Rewriting rules, MCSs, `K` & `S4` completeness | `Papers/arxiv_2404_14919/CanonicalUtility.lean` | `Derives.conjunct_imp_iff_imply`, `Derives.know_conjunct_iff`, `Derives.know_and_imp_factor`, `Derives.know_and_dualKnow`, `IsMCS.conjunct_mem`, `exists_isMCS_superset`, `satisfies_canonicalFrame_iff`, `validS4Frames_iff_systemS4` |
| §1, §3.2–3.3: Axiom `.2`, canonical confluence, `S4.2` completeness | `Papers/arxiv_2404_14919/CompletenessS42.lean` | `ax2_weakly_directed`, `exists_countable_submodel_of_ax2`, `imply_completeness_systemK2`, `imply_completeness_systemS42_countable`, `validS42Frames_iff_systemS42`, `validCountableS42Frames_iff_systemS42`, `systemS4_ssubset_systemS42`, `systemS42_ssubset_systemS5` |
| §2.3, §4: Topological semantics, `topoS4` ↔ `S4` | `Papers/arxiv_2404_14919/TopoS4.lean` | `Formula.TopologicalSatisfies`, `specializationFrame`, `alexandroffTopology`, `TopoS4Derives`, `topoS4_axK_comm`, `topoS4_nec`, `topoS4Derives_iff_systemS4`, `validS4Frames_iff_topoS4Derives`, `validTopologicalSpaces_iff_topoS4Derives` |
| Umbrella export | `Papers/arxiv_2404_14919.lean` | Re-exports all four modules |

Statement notes on typographical discrepancies in §2.3 are recorded in `## Formalization Notes`.

## Related formalizations

- **Original Isabelle/AFP formalization (Laura P. Gamboa Guzman, Kristin Y. Rozier)** — Original Isabelle/AFP formalization described in arXiv:2404.14919; this Lean 4 package is an independent AI-generated formalization from the paper.
