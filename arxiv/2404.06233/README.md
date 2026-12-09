# A Semantic Proof of Generalised Cut Elimination for Deep Inference

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`)
of Robert Atkey and Wen Kokke, *A Semantic Proof of Generalised Cut Elimination for Deep Inference*
(`arXiv:2404.06233`).

## Source & Attribution

- **Title**: *A Semantic Proof of Generalised Cut Elimination for Deep Inference*
- **Author(s)**: Robert Atkey, Wen Kokke
- **Copyright**: Copyright © 2024 Robert Atkey, Wen Kokke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06233 (`arXiv:2404.06233v3`); DOI: https://doi.org/10.46298/entics.14870; Electronic Notes in Theoretical Informatics and Computer Science, Volume 4 - Proceedings of MFPS XL (December 11, 2024) entics:14870
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, propositions, and theorems of **Sections 2–5**
of `arXiv:2404.06233`, together with the motivating normalization example from Section 5 and
the underlying order-theoretic infrastructure (pomonoids, residuated commutative pomonoids,
duoidal relations, $*$-autonomous partial orders, Day convolution on lower sets, $+$-closed lower
sets, and the poset Chu construction) proved under standard Lean axioms across the four reusable
leaf modules [`Basic.lean`](Papers/arxiv_2404_06233/Prerequisites/Order/PartialOrder/Pomonoid/Basic.lean),
[`Day.lean`](Papers/arxiv_2404_06233/Prerequisites/Order/PartialOrder/Pomonoid/Day.lean),
[`ClosedLowerSet.lean`](Papers/arxiv_2404_06233/Prerequisites/Order/PartialOrder/Pomonoid/ClosedLowerSet.lean), and
[`Chu.lean`](Papers/arxiv_2404_06233/Prerequisites/Order/PartialOrder/Pomonoid/Chu.lean).

Notes on scope:
- **Section 6 (`mav-extensions.tex`)**: discusses variants of MAV (BV, MAUV, NEL, MAUVE) and
  prospective research directions (Kleene star, fixpoints, MAV-categories); these extensions are not
  separately formalized here.
- **Computational extraction**: `NormalDerives` is `Prop`-valued, so `cut_elim` proves existence of
  a normal proof `NormalDerives P .unit` whenever `Derives P .unit`, rather than extracting an
  executable Agda-style proof-term witness directly from `cut_elim`. The Section 5 motivating
  example has an explicit five-inference-step (plus three structural-equivalence steps) normal
  derivation witness in `mechanisation_example_normal` (whereas the paper's Agda normalizer
  outputs 9 inference steps among 38 total steps).
- **Errata repairs**: Two statement discrepancies verified in `mav-semantics.tex` (explicit
  commutativity in $*$-autonomous partial orders and a variable typo in item (8) of the
  MAV-algebra consequences) are resolved in the algebraic definitions and documented with compiling
  Lean counterexamples in [Formalization Notes](#formalization-notes).

## Module Overview

- **Umbrella**: [`Papers/arxiv_2404_06233.lean`](Papers/arxiv_2404_06233/)
- **Foundational Order Theory**:
  - [`PaperLib/Order/Pomonoid/Basic.lean`](Papers/arxiv_2404_06233/Prerequisites/Order/PartialOrder/Pomonoid/Basic.lean):
    `Pomonoid`, `CommPomonoid`, `ResiduatedCommPomonoid`, `IsDuoidal`, and `StarAutonomousPoset`
    (`IsMix`, `parr`, `linear_distrib`, `joinOfMeet`, `mul_join_distrib`, `meet_parr_distrib`,
    `seq_duoidal_parr`, `joinOfMeet_duoidal_seq`).
  - [`PaperLib/Order/Pomonoid/Day.lean`](Papers/arxiv_2404_06233/Prerequisites/Order/PartialOrder/Pomonoid/Day.lean):
    principal lower-set embedding `LowerSet.iicOrderEmbedding`, Day convolution pomonoids and
    residuals (`Pomonoid.day`, `CommPomonoid.dayResiduated`), and duoidal lifting (`IsDuoidal.day`).
  - [`PaperLib/Order/Pomonoid/ClosedLowerSet.lean`](Papers/arxiv_2404_06233/Prerequisites/Order/PartialOrder/Pomonoid/ClosedLowerSet.lean):
    $+$-closed lower sets (`LowerSet.IsOpClosed`, `ClosedLowerSet`), inductive binary-tree closure
    (`OpTree`, `ClosedLowerSet.alpha`), complete lattice structure, principal embedding
    (`ClosedLowerSet.eta`), and lifted distributive/duoidal Day pomonoids
    (`ClosedLowerSet.distribDayResiduated`, `ClosedLowerSet.duoidalDay`,
    `ClosedLowerSet.isDuoidal_distribDay_duoidalDay`).
  - [`PaperLib/Order/Pomonoid/Chu.lean`](Papers/arxiv_2404_06233/Prerequisites/Order/PartialOrder/Pomonoid/Chu.lean):
    poset Chu construction (`ChuPoset`, `ChuPoset.eta`, `ChuPoset.starAutonomousPoset`,
    `ChuPoset.instLattice`), duoidal residual inequality (`IsDuoidal.himp_seq_le`), and self-dual
    duoidal lifting (`ChuPoset.liftPomonoidSelf`, `ChuPoset.isDuoidal_liftPomonoidSelf`).
- **MAV Syntax and Deep-Inference Derivations**:
  [`Syntax.lean`](Papers/arxiv_2404_06233/Syntax.lean)
- **MAV-Algebras, Soundness, and MAV-Frames**:
  [`Algebra.lean`](Papers/arxiv_2404_06233/Algebra.lean)
- **Semantic Cut Elimination, Completeness, and Errata Counterexamples**:
  [`CutElim.lean`](Papers/arxiv_2404_06233/CutElim.lean)

## Source-to-Lean Correspondence

| Paper Section / Label | Source Subject | Lean Declarations |
| :--- | :--- | :--- |
| Section 2 (`mav-syntax.tex`) | MAV structures & involution $\overline{P}$ | `MavStructure`, `MavStructure.dual`, `MavStructure.dual_dual` |
| Section 2 (`mav-syntax.tex`) | Structural congruence $\simeq$ | `Equiv`, `MavStructure.setoid` |
| Section 2 (`mav-syntax.tex`) | One-hole contexts $\mathcal{C}\{P\}$ | `MavContext`, `MavContext.plug`, `MavContext.dual`, `MavContext.plug_dual` |
| Section 2 (`mav-syntax.tex`) | Symmetric MAV rules, derivations, duality | `Step`, `Derives`, `InvDerives`, `Step.dual_derives`, `Derives.dual` |
| Section 2 (`defn:normal`) | Normal (analytic) MAV derivations | `NormalStep`, `NormalDerives`, `NormalInvDerives`, `NormalDerives.toDerives` |
| Section 3.1 (`defn:pomonoid`) | Pomonoids and commutative pomonoids | `Pomonoid`, `CommPomonoid` |
| Section 3.1 (`defn:residual`) | Residuated commutative pomonoids | `ResiduatedCommPomonoid` |
| Section 3.1 (`defn:star-autonomous`) | $*$-autonomous partial orders and mix | `StarAutonomousPoset`, `StarAutonomousPoset.IsMix` |
| Section 3.1 (`defn:duoidal`) | Duoidal pomonoids | `IsDuoidal`, `IsDuoidal.of_common_unit` |
| Section 3.2 (`defn:mav-algebra`) | MAV-algebras | `MavAlgebra`, `MavAlgebra.mkOfDuoidal` |
| Section 3.2 (`prop:mav-algebra-consequences`) | Derived operations & interchange laws (1)–(8) | `MavAlgebra.parrCommPomonoid`, `MavAlgebra.linear_distrib`, `MavAlgebra.plus`, `MavAlgebra.mul_plus_distrib`, `MavAlgebra.inf_parr_distrib`, `MavAlgebra.seq_duoidal_parr`, `MavAlgebra.seq_inf_interchange`, `MavAlgebra.plus_seq_interchange` |
| Section 3.2 (`defn:mav-interpretation`, `lem:dual-ok`, `thm:soundness`) | Interpretation, duality, and soundness | `interp`, `interp_dual`, `interp_congr_equiv`, `interp_mono_context`, `soundness_step`, `soundness` |
| Section 3.3 (`defn:mav-frame`, `prop:nmav-frame`) | MAV-frames and normal-proof MAV-frame | `MavFrame`, `NMav`, `nmavFrame` |
| Section 3.4.1 (`defn:lower-set`–`prop:lower-set-duoidal`) | Lower sets, Day pomonoids, duoidality | `LowerSet.iicOrderEmbedding`, `Pomonoid.day`, `CommPomonoid.dayResiduated`, `IsDuoidal.day` |
| Section 3.4.2 (`defn:closed-lower-set`–`prop:closed-monoid-duoidal`) | $+$-closed lower sets and lifted Day pomonoids | `LowerSet.IsOpClosed`, `ClosedLowerSet`, `ClosedLowerSet.alpha`, `ClosedLowerSet.completeLattice`, `ClosedLowerSet.eta`, `ClosedLowerSet.eta_op_le_sup`, `ClosedLowerSet.distribDayResiduated`, `ClosedLowerSet.duoidalDay`, `ClosedLowerSet.isDuoidal_distribDay_duoidalDay` |
| Section 3.4.3 (`defn:chu`–`prop:chu-monoid-duoidal`) | Poset Chu construction & self-dual duoidal lift | `ChuPoset`, `ChuPoset.eta`, `ChuPoset.starAutonomousPoset`, `ChuPoset.instLattice`, `IsDuoidal.himp_seq_le`, `ChuPoset.liftPomonoidSelf`, `ChuPoset.isDuoidal_liftPomonoidSelf` |
| Section 3.4.4 (`thm:algebra-from-frame`, `thm:mavframe-soundness`) | MAV-algebras from MAV-frames & soundness | `MavFrame.ModelCarrier`, `MavFrame.toMavAlgebra`, `MavFrame.embed`, `mavFrame_soundness` |
| Section 4 (`prop:embedding-sem`) | Canonical embedding inequality | `nmavAlg`, `nmavVal`, `closed_switch_tens_right`, `closed_switch_tens_left`, `eta_le_interp_neg`, `interp_pos_le_himp`, `embedding_sem` |
| Section 4 (`thm:cut-elim`) | Generalised cut elimination for MAV | `normalDerives_unit_of_nmav_valid`, `cut_elim`, `derives_unit_iff_normalDerives_unit` |
| Section 4 (`thm:completeness`) | Completeness for MAV-frames and MAV-algebras | `mavFrame_completeness_normal`, `mavFrame_completeness`, `derives_unit_iff_mavFrame_valid`, `mavAlgebra_completeness`, `derives_unit_iff_mavAlgebra_valid` |
| Section 5 (`mav-mechanisation.tex`) | Motivating single-step normalization example | `mechanisation_example_step`, `mechanisation_example_derives`, `mechanisation_example_normal`, `mechanisation_example_cut_elim` |

## Formalization Notes

Formalization notes recording discrepancies identified in the compiled LaTeX source of
Robert Atkey and Wen Kokke, *A Semantic Proof of Generalised Cut Elimination for Deep Inference*
(`arXiv:2404.06233`, MFPS 2024 / ENTICS Vol. 4, DOI `10.46298/entics.14870`).

---

### 1. Omitted Commutativity in Definition `defn:star-autonomous` (`mav-semantics.tex`, lines 52–59)

### Source statement
Definition `defn:star-autonomous` (`mav-semantics.tex`, lines 52–59) reads:

> A $*$-autonomous partial order is a structure $(A, \le, \otimes, I, \neg)$ where $(\otimes, I)$
> is a pomonoid on $(A, \le)$ and $\neg : A^{\mathrm{op}} \to A$ is an anti-monotone and
> involutive operator on $A$, together satisfying $x \otimes y \le \neg z$ iff
> $x \le \neg(y \otimes z)$. A $*$-autonomous partial order satisfies *mix* if $\neg I = I$.

### Discrepancy and analysis
Unlike the preceding paragraph (`mav-semantics.tex`, lines 47–48: "Semantically, duality with
commutativity is captured in the definition of $*$-autonomous category") and Definition
`defn:residual` (which explicitly requires a *commutative* pomonoid), Definition
`defn:star-autonomous` omits the commutativity hypothesis $x \otimes y = y \otimes x$.

The single-sided residuation equivalence $x \otimes y \le \neg z \iff x \le \neg(y \otimes z)$
around a general (possibly non-commutative) pomonoid $(\otimes, I)$ is equivalent to the cyclic
exchange condition $(x \otimes y) \otimes z \le k \iff (y \otimes z) \otimes x \le k$ rather
than commutativity of $\otimes$. Without commutativity of $\otimes$:
1. The dual connective $x \parr y := \neg(\neg x \otimes \neg y)$ need not be commutative,
   contrary to item (1) of Proposition `prop:mav-algebra-consequences`.
2. Linear distributivity $x \otimes (y \parr z) \le (x \otimes y) \parr z$ (item (2) of
   Proposition `prop:mav-algebra-consequences`) need not hold.
3. Soundness (`thm:soundness`) fails because the structural equivalence rule `Equiv.tens_comm`
   ($P \otimes Q \simeq Q \otimes P$) is not preserved by interpretation.

### Formal counterexample and resolution
- **Counterexample (`CutElim.lean`)**: `NonCommStarAutonomousPoset` and `NonCommMavAlgebra`
  formalize the literal printed axioms without commutativity of `mul`. On the 16-element cyclic
  non-commutative Chu model `ChuNonComm4.chuNonComm4MavAlg` (built over the 4-element biresiduated
  non-commutative pomonoid `(Fin 4, mul4, 3)` with `seq` given by coordinatewise `min`):
  - `erratum_starAutonomous_not_comm_mul` shows `mul` is non-commutative;
  - `erratum_starAutonomous_not_comm_parr` refutes commutativity of `parr`;
  - `erratum_starAutonomous_not_linear_distrib` refutes linear distributivity; and
  - `erratum_starAutonomous_unsound` constructs a structure `P` with `Derives P .unit` whose
    interpretation fails `M.one ≤ M.interpNC V P` (and witnesses non-preservation of
    `Equiv.tens_comm`).
- **Resolution**: `StarAutonomousPoset` (`PaperLib/Order/Pomonoid/Basic.lean`) extends
  `CommPomonoid A`, matching the intended commutative semantics of Barr $*$-autonomous posets /
  Troelstra CL algebras used throughout `prop:mav-algebra-consequences` and `thm:soundness`.

---

### 2. Variable Typo in Proposition `prop:mav-algebra-consequences`, item (8) (`mav-semantics.tex`, line 137)

### Source statement
Item (8) of Proposition `prop:mav-algebra-consequences` (`mav-semantics.tex`, lines 136–138) prints:

> $\oplus$ is duoidal over $\lhd$: $(w \lhd x) \oplus (y \lhd z) \le (x \oplus y) \lhd (x \oplus z)$.

### Discrepancy and analysis
In the first factor on the right-hand side, $w$ is misprinted as $x$ (`(x ⊕ y) ◁ (x ⊕ z)` instead
of `(w ⊕ y) ◁ (x ⊕ z)`). Since $\oplus$ is the binary join, the duoidal interchange law for
$(\oplus, \bot)$ over $(\lhd, I)$ is
$(w \lhd x) \oplus (y \lhd z) \le (w \oplus y) \lhd (x \oplus z)$.

### Formal counterexample and resolution
- **Counterexample (`CutElim.lean`)**: `erratum_printed_plus_seq_interchange_false` exhibits a
  4-element MAV-algebra counterexample in `chuBoolMixMavAlgebra` (`Algebra.lean`) with
  `w = (false, false)` and `x = y = z = (false, true)`, where the printed inequality evaluates to
  `false` while the intended inequality holds universally.
- **Resolution**: `MavAlgebra.plus_seq_interchange` (`Algebra.lean`) states and proves the
  intended inequality `M.plus (M.seq.mul w x) (M.seq.mul y z) ≤ M.seq.mul (M.plus w y) (M.plus x z)`
  via `StarAutonomousPoset.joinOfMeet_duoidal_interchange`.

## Related formalizations

- **bobatkey/semantic-cut-elimination (Agda formalization by Robert Atkey and Wen Kokke)** ([https://github.com/bobatkey/semantic-cut-elimination](https://github.com/bobatkey/semantic-cut-elimination)) — Authors' original Agda formalization accompanying arXiv:2404.06233 (MFPS XL / ENTICS Vol. 4, 2024; rendered HTML at https://bobatkey.github.io/semantic-cut-elimination/MFPS/2024/); this Lean 4 package is an independent AI-generated formalization from the paper.
