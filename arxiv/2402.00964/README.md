# Formalization of `arXiv:2402.00964v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Logics for Contravariant Simulations** by Ignacio Fábregas, David de Frutos Escrig, and Miguel Palomino.

## Formalization Notes

None.

All theorems, definitions, propositions, algebraic laws, and process-calculus examples in the compiled source `main.tex` (`arXiv:2402.00964v1`, Sections 2–4 up to `\end{document}`) hold as stated and are formally verified in Lean 4 without modification.

## Source & Attribution

- **Title**: Logics for Contravariant Simulations
- **Authors**: Ignacio Fábregas, David de Frutos Escrig (David de Frutos-Escrig), Miguel Palomino
- **Source**: [arXiv:2402.00964v1](https://arxiv.org/abs/2402.00964v1) (`arXiv:2402.00964v1`, `main.tex`, as recorded in `SOURCE_LICENSE.txt`); FMOODS 2010 / FORTE 2010, DOI [`10.1007/978-3-642-13464-7_18`](https://doi.org/10.1007/978-3-642-13464-7_18)
- **Copyright**: Copyright © 2010, 2024 Ignacio Fábregas, David de Frutos Escrig, Miguel Palomino (retained under the source license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [License Deed](https://creativecommons.org/licenses/by/4.0/) | [Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: In accordance with Section 5 of the CC BY 4.0 legal code, the source work and this adapted formalization are provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2402.00964.lean` and `Papers/arxiv-2402.00964/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint.
- **Non-Endorsement**: Neither the original authors nor the licensors endorse this adapted work or its maintainers.

## Scope

This formalization covers all definitions, propositions, algebraic laws, and process-calculus examples in Sections 2–4 of the compiled source `main.tex` (`arXiv:2402.00964v1`, ending at `\end{document}`; the commented `%\section{Conclusions}` line is uncompiled TeX and excluded). It builds on the general labeled transition system combinators (`SetRel.initActions`, `SetRel.IsFinitary`, `SetRel.prefixRel`, `SetRel.choiceRel`), plain simulation preorder (`SetRel.Simulates`), labeled bisimilarity (`SetRel.LabeledBisimilar`), and infinitary/extended simulation logics (`SimFormula`, `ExtSimFormula`) formalized in `PaperLib.Logic.TransitionSystem`.

Every declaration in `Papers.arxiv_2402_00964` and `PaperLib.Logic.TransitionSystem` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses. No statement discrepancies requiring repair were found; see `## Formalization Notes`.

## Module and Source Map

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Plain LTS, simulations, bisimulations, and infinitary logics $\mathcal{L}_S$, $\bar{\mathcal{L}}_S$ (Sections 2 & 3.1 backgrounds) | `PaperLib/Logic/TransitionSystem/Defs.lean`, `Papers/arxiv_2402_00964/Prerequisites/Logic/TransitionSystem/SimulationLogic.lean` | `SetRel.initActions`, `SetRel.prefixRel`, `SetRel.choiceRel`, `SetRel.IsSimulation`, `SetRel.Simulates`, `SetRel.IsLabeledBisimulation`, `SetRel.LabeledBisimilar`, `SimFormula`, `ExtSimFormula`, `SetRel.simulates_iff_simPreorder`, `SetRel.simulates_iff_extSimPreorder`, `ExtSimFormula.satisfies_dia_disj_iff` |
| Section 2 (Definition 1); Section 3.1 (Definition 3, Proposition 1) | `Papers/arxiv-2402.00964/CovariantContravariant.lean` | `SetRel.ActionRole`, `SetRel.IsActionPartition`, `SetRel.IsCoCoSimulation`, `SetRel.CoCoSimulates`, `SetRel.coCoSimulates_univ_empty_empty_iff_simulates`, `SetRel.coCoSimulates_empty_univ_empty_iff_simulates_swap`, `SetRel.coCoSimulates_empty_empty_univ_iff_labeledBisimilar`, `CoCoFormula`, `CoCoFormula.Satisfies`, `CoCoFormula.satisfiedFormulas`, `CoCoFormula.CoCoPreorder`, `SetRel.CoCoSimulates.coCoPreorder`, `CoCoFormula.isCoCoSimulation_coCoPreorder`, `SetRel.coCoSimulates_iff_coCoPreorder`, `exists_nontrivial_coCoSimulates_separation` |
| Section 2 (Definition 2); Section 3.2 (Definition 4, Proposition 2) | `Papers/arxiv-2402.00964/Conformance.lean` | `SetRel.IsConformanceSimulation`, `SetRel.ConformanceSimulates`, `SetRel.ConformanceEquiv`, `ConformanceFormula`, `ConformanceFormula.ff`, `ConformanceFormula.Satisfies`, `ConformanceFormula.satisfies_step_iff_dia_and_box`, `ConformanceFormula.satisfiedFormulas`, `ConformanceFormula.ConformancePreorder`, `SetRel.ConformanceSimulates.conformancePreorder`, `ConformanceFormula.isConformanceSimulation_conformancePreorder`, `SetRel.conformanceSimulates_iff_conformancePreorder`, `SetRel.conformanceEquiv_iff_forall_iff`, `exists_nontrivial_conformanceSimulates_separation` |
| Section 3.2 algebraic laws & Section 4 vending-machine and slot-machine examples | `Papers/arxiv-2402.00964/Examples.lean` | `SetRel.ConformanceSimulates.prefixRel`, `SetRel.conformanceSimulates_choiceRel_prefixRel`, `SetRel.choiceRel_prefixRel_conformanceSimulates`, `SetRel.choiceRel_comm_conformanceSimulates`, `SetRel.prefixRel_conformanceEquiv_choiceRel_prefixRel`, `VendingAction`, `oneCokeRel`, `cokeOrLemonadeRel`, `choiceCokeLemonadeRel`, `deadlockRel`, `vendingAr`, `vendingAl`, `vendingAbi`, `cokeorlemonade_coCoSimulates_onecoke`, `not_onecoke_coCoSimulates_cokeorlemonade`, `choiceCokeLemonade_conformanceSimulates_onecoke`, `zero_conformanceSimulates_onecoke`, `onecoke_conformanceSimulates_cokeorlemonade`, `SlotAction`, `pluffMachineRel`, `slotMachineRel`, `slotMachine_conformanceEquiv_pluffMachine` |

## Verification

- Build: `lake build --no-ansi -q PaperLib.Logic.TransitionSystem 'Papers.arxiv_2402_00964'`
- Lint: `lake exe runLinter --no-build PaperLib.Logic.TransitionSystem 'Papers.arxiv_2402_00964'`
- Module system: `lake exe module-system PaperLib Papers`
- Axiom audit: `lake exe axioms --module PaperLib.Logic.TransitionSystem` and `lake exe axioms --module 'Papers.arxiv_2402_00964'`
