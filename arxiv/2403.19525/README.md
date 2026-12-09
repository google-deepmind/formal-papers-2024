# Projectivity Meets Uniform Post-Interpolant: Classical and Intuitionistic Logic (`arXiv:2403.19525v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mojtaba Mojtahedi** and **Konstantinos Papafilippou**, *"Projectivity
meets Uniform Post-Interpolant: Classical and Intuitionistic Logic"* (`arXiv:2403.19525v2`,
28 March 2024; `aiml.tex`).

## Formalization Notes

Source: Mojtaba Mojtahedi and Konstantinos Papafilippou, *"Projectivity meets Uniform
Post-Interpolant: Classical and Intuitionistic Logic"*, `arXiv:2403.19525v2` (28 March 2024;
`aiml.tex`).

### Note

#### 1. Boundary condition $1 \leq n$ (or $\mathscr{K} \neq \mathrm{AllModels}$ at $n = 0$) in Lemma 10 (Section 5, `aiml.tex:2318–2324`)

- **Compiled statement (Lemma 10, `aiml.tex:2318–2321`, `arXiv:2403.19525v2`)**:
  *"A class $\mathscr{K}$ of Kripke models is equal to the class of all models of some $A$ with
  $c(A) \leq n$ iff $\mathscr{K}$ is $\leq_n$-downward closed."* (citing S. Ghilardi, *Unification
  in intuitionistic logic*, J. Symbolic Logic 64(2) (1999), 859–880).
- **Discrepancy at $n = 0$**:
  In Section 2 (`aiml.tex:1682–1686`), the primitive connectives of $\mathcal{L}$ are $\bot$,
  $\wedge$, $\vee$, and $\to$, while $\top$ is defined as shorthand for $\bot \to \bot$. In
  Section 5 (`aiml.tex:2242–2247`), the implication complexity $c(A)$ is defined by $c(A) = 0$ for
  $A \in \mathrm{Atom} \cup \{\bot\}$, $c(A \wedge B) = c(A \vee B) = \max\{c(A), c(B)\}$, and
  $c(A \to B) = 1 + \max\{c(A), c(B)\}$. Under these definitions, $c(\top) = c(\bot \to \bot) = 1$,
  and every formula $A$ with $c(A) \leq 0$ is constructed from $\mathrm{Atom} \cup \{\bot\}$ using
  $\wedge$ and $\vee$ alone. Every such formula evaluates to false on the single-world rooted
  Kripke poset with empty valuation (`IntFormula.exists_not_valid_of_impDepth_eq_zero`). The
  universal class `Set.univ` of all finite rooted Kripke models is therefore $\leq_0$-downward
  closed yet is not the model class $\{K \mid K \Vdash A\}$ of any formula $A$ with $c(A) \leq 0$.
  (In Ghilardi (1999), $\top$ is included among atomic/nullary depth-$0$ formulas.)
- **Machine-checked counterexample under all standing Section 5 assumptions**:
  `Papers.arxiv_2403_19525.not_exists_impDepth_zero_and_mod_eq_univ_fin1` (on the finite nonempty
  two-sorted atom set `Fin 1 ⊕ Fin 1`, and polymorphically
  `Papers.arxiv_2403_19525.not_exists_impDepth_zero_and_mod_eq_univ_par` and
  `IntFormula.RootedKripkePoset.not_exists_impDepth_zero_and_mod_eq_univ`).
- **Formalized characterization**:
  For all $1 \leq n$, the exact equivalence holds
  (`Papers.arxiv_2403_19525.exists_impDepth_le_and_mod_eq_iff_par`). At $n = 0$,
  $\{K \mid K \Vdash A\}$ for $c(A) \leq 0$ characterizes precisely the proper
  $\leq_0$-downward-closed classes $\mathscr{K} \neq \mathrm{Set.univ}$
  (`Papers.arxiv_2403_19525.exists_impDepth_zero_and_mod_eq_iff_par`).

---

### Proof-Level Formalization Notes (Theorem Statements Unchanged)

The following proof details were adjusted internally while proving the corresponding theorem
statements in `arXiv:2403.19525v2` without adding hypotheses or altering conclusions:

1. **Pullback formulation in Theorem 4 and Lemma 7 (Section 4, `aiml.tex:2128–2188`)**:
   In the left-to-right induction on Kripke model size/height in Theorem 4 (`aiml.tex:2128–2136`),
   the induction hypothesis on proper generated submodels gives $\mathcal{K} \Vdash^- \theta_A(A)
   \leftrightarrow E$, and hence $\mathcal{K} \Vdash^- \theta_A(A)$ (equivalently
   $\theta_A^*(\mathcal{K}) \Vdash^- A$) when $\mathcal{K} \Vdash E$, rather than
   $\mathcal{K} \Vdash^- A$ directly. Applying $E$-extendability of $A$ to the pullback model
   $\theta_A^*(\mathcal{K})$ produces a $\mathrm{par}$-variant $\mathcal{M}'$ of
   $\theta_A^*(\mathcal{K})$ with $\mathcal{M}' \Vdash A$. In the proof of Lemma 7
   (`aiml.tex:2156–2188`), the opening claim $\theta_A^Y(\mathcal{K}) \Vdash x \iff x \in Y$
   under $\mathcal{K} \nVdash A$ additionally requires that every $x \in Y$ be forced at all
   non-root worlds forcing $A$, with $\theta_A^{j-1}$ at $j = 0$ denoting the identity
   substitution `substId`. Proving the strengthened pullback lemma
   `Papers.arxiv_2403_19525.valid_ghilardiSubst_of_isVariantOn_kripkeSubst` via the
   reverse-inclusion enumeration `ghilardiSubsetList` resolves both steps directly and yields both
   Lemma 7 as stated (`valid_ghilardiSubst_of_isVariantOn_of_weaklyValid`) and Theorem 4 as stated
   (`isEProjective_ipc_iff_isBExtendable`).
2. **Depth choice $n := \max\{c(A), m_1\} + 1$ in Theorem 5 (Section 5, `aiml.tex:2336–2337, 2363–2367`)**:
   The proof text sets $n := \max\{m_0, m_1\}$ where $m_0 = c(A)$ and $m_1$ is the threshold from
   Corollary 3. When $m_0 \leq m_1$, this gives $n = m_1$ (and potentially $n = 0$ when $c(A) = 0$
   and $\Gamma^{\mathrm{par}} = \emptyset$), whereas Corollary 3 requires the strict inequality
   $n > m_1$ and Lemma 10 requires $1 \leq n$. Setting $n := \max\{c(A), m_1\} + 1$ ensures
   $1 \leq n$, $c(A) \leq n$, and $m_1 < n$ simultaneously, proving Theorem 5
   (`exists_finset_gammaProjective_approx`) and Theorem 6 (`hasFinitaryUnification_ipcExt`)
   verbatim.
3. **Minor proof adjustments in Lemma 5 (Section 3, `aiml.tex:1983`) and Lemma 12 (Section 6, `aiml.tex:2632–2638`)**:
   In `(iii) ⇒ (i)` of Lemma 5, the inductive step selects a *non-positive* variable $x$
   occurring in $A$ so that $B := \theta_x^A(A)$ has strictly fewer non-positive variables
   ($n_B \leq n_A - 1$). In `(3) ⇒ (1)` of Lemma 12, to verify $\theta(A) \in \Gamma^{\mathrm{par}}$
   using closure of $\Gamma$ under $\mathrm{par}$-substitutions, we pair $\theta$ with the
   $\mathrm{par}$-substitution agreeing with $\theta$ on all variables of $A$ and sending all
   remaining variables to a parameter, which has the same action on $A$.
4. **Strengthened generality in Lemma 9 and Corollary 3 (Section 5, `aiml.tex:2283–2316`)**:
   Neither finiteness of the atom set (`[Finite (Var ⊕ Par)]`) nor parametricity `IsParametric E`
   is needed for preservation of stability and extendability under downward closure: every finite
   family $M : \iota \to \mathrm{RootedKripkePoset}$ already has finitely many worlds
   $\Sigma\,i,\,(M\,i).\mathrm{World}$, providing a finite family of $(n-1)$-bisimilar
   representatives directly inside $\mathscr{K}$
   (`isClassBExtendable_downwardClosure`, `isClassGammaExtendable_downwardClosure`).
5. **Finite rooted Kripke posets (Section 2, `aiml.tex:1705–1718`)**:
   Although Section 2 introduces frames $(W,\preceq)$ as reflexive and transitive, the paper's own
   conventions—requiring *the* minimum element as root (`aiml.tex:1711`), defining variants by
   changing only the root valuation while keeping all non-root worlds fixed (`aiml.tex:2053–2056`,
   which preserves persistence only when the root forms a singleton cluster), and inducting on
   Kripke-model height over proper generated submodels at non-root worlds (`aiml.tex:2126–2131`)—implicitly
   enforce antisymmetry. Formalizing finite rooted Kripke models as partial orders
   (`IntFormula.RootedKripkePoset`) matches these arguments while preserving exact syntactic
   equivalence for `IntProvable`.

## Source & Attribution

- **Title**: *Projectivity meets Uniform Post-Interpolant: Classical and Intuitionistic Logic*
- **Author(s)**: Mojtaba Mojtahedi, Konstantinos Papafilippou
- **Copyright**: Copyright © 2024 Mojtaba Mojtahedi, Konstantinos Papafilippou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19525 (`arXiv:2403.19525`, formalized version `arXiv:2403.19525v2`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every compiled definition, lemma, theorem, corollary, remark, and counterexample in Sections 1–6 of
`arXiv:2403.19525v2` is formalized and verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorem axioms, and zero
assumed open conjectures.

Reusable paper-independent background required by the paper is proved under standard Lean axioms in
`PaperLib.Logic.Intuitionistic`:
- `PaperLib.Logic.Intuitionistic.G4ip`: Dyckhoff's contraction-free sequent calculus `G4ip` and
  its equivalence with `IntProvable`.
- `Papers.arxiv_2403_19525.Prerequisites.Logic.Intuitionistic.UniformInterpolation`: Pitts's uniform post-interpolation
  theorem for intuitionistic propositional logic (`IntFormula.intUniformPostInterpolant`) and
  classical uniform post-interpolation (`IntFormula.classicUniformPostInterpolant`).
- `Papers.arxiv_2403_19525.Prerequisites.Logic.Intuitionistic.BoundedBisimulation`: finite rooted Kripke posets
  (`IntFormula.RootedKripkePoset`), Aczel cone sums, variants, finite Kripke completeness,
  Ghilardi's depth-bounded bisimulations and sub-bisimulations, finite depth-bounded formula
  representatives, and the characterization of $\leq_n$-downward-closed model classes.

For the $n = 0$ boundary condition in Lemma 10 (arising because $\top := \bot \to \bot$ has
implication depth $1$) and internal proof-level notes, see `## Formalization Notes`.

## Module & Theorem Map (`namespace Papers.arxiv_2403_19525`)

| Module | Source section & items | Key Lean declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Sec. 1–2 (Definitions, Lemma 1) | `IsParametric`, `parSubset`, `substApply`, `kripkeSubst`, `ipcExt`, `cpcExt`, `MoreGeneral`, `IsAIdentity`, `IsEFier`, `IsEProjective`, `IsGammaProjective`, `IsParProjective`, `IsProjective`, `IsCompleteUnifierSet`, `HasUnitaryUnification`, `HasFinitaryUnification`, `projection_unique_ipc`, `projection_unique_cpc`, `parAtom_and_varAtom_witness` |
| `UniformInterpolant.lean` | Sec. 2 (Theorem 1, Lemma 2, Theorem 2) | `IsParPostInterpolant`, `upwardApproxPar`, `upwardApproxParCPC`, `biimp_upwardApproxPar_of_isEProjective`, `biimp_upwardApproxParCPC_of_isEProjective`, `isProjectiveGammaFier_univ_of_isProjectiveEFier_biimp`, `isParProjective_ipc_of_isProjective_biimp_upwardApproxPar`, `isEFier_and_forall_moreGeneral_of_isProjectiveEFier_biimp_ipc`, `isEFier_and_forall_moreGeneral_of_isProjectiveEFier_biimp_cpc` |
| `Classical.lean` | Sec. 3 (Lemmas 3–6, Theorem 3, Corollary 1) | `IsPositiveInVar`, `isPositiveInVar_iff_classicIntProvable_imp_substTop`, `positSubst`, `isPositiveInVar_positSubst`, `isPositiveInVar_positSubst_of_isPositiveInVar`, `tfae_classic_unifiable_projective_uniformPostInterpolant`, `isClassicUniformPostInterpolant_imp_top`, `isParProjective_cpc_all`, `isProjective_classicUniformPostInterpolant_imp_canonical`, `hasUnitaryUnification_cpcExt` |
| `IntuitionisticKripke.lean` | Sec. 4 (Definition 1, Theorem 4, Corollary 2, Lemma 7) | `not_isParProjective_ipc_em`, `IsBExtendable`, `IsGammaExtendable`, `ghilardiStepSubst`, `ghilardiSubst`, `valid_ghilardiSubst_of_isVariantOn_of_weaklyValid`, `isEProjective_ipc_iff_isBExtendable`, `isGammaProjective_ipc_iff_isGammaExtendable`, `isParProjective_ipc_iff_isProjective_postInterpolant` |
| `Unification.lean` | Sec. 5 (Definition 2, Lemmas 8–10, Corollary 3) | `IsParEquiv`, `IsClassBExtendable`, `IsClassGammaExtendable`, `IsClassExtendable`, `kripkeSubstImageValid`, `valid_of_boundedSubBisim_of_impDepth_le`, `isClassBExtendable_downwardClosure`, `isClassGammaExtendable_downwardClosure`, `exists_impDepth_le_and_mod_eq_iff_par`, `exists_impDepth_zero_and_mod_eq_iff_par` |
| `Admissibility.lean` | Sec. 6 (Lemmas 11–12, Corollary 4) | `AdmissibleSet`, `Admissible`, `AdmissibleSetE`, `AdmissibleE`, `admissibleE_iff_admissible_imp`, `GammaAdmissibleSet`, `GammaAdmissible`, `Preserves`, `projSet`, `GammaAdmissible.anti`, `Preserves.anti`, `preserves_projSet_of_gammaAdmissible`, `IsParSubst`, `IsClosedUnderParSubst`, `tfae_gammaAdmissible_of_isClosedUnderParSubst`, `tfae_univAdmissible` |
| `ProjectiveApproximation.lean` | Sec. 2, 5, 6 (Theorems 5–6, Question 3 & Footnote 6) | `isParProjective_ipc_iff_isProjective_biimp_upwardApproxPar`, `isParProjective_cpc_iff_isProjective_biimp_upwardApproxParCPC`, `isClassBExtendable_modelClass_iff_isBExtendable`, `not_exists_impDepth_zero_and_mod_eq_univ_fin1`, `exists_finset_gammaProjective_approx`, `hasFinitaryUnification_ipcExt`, `hasFinitaryUnification_ipc`, `hasFinitaryUnification_and_not_unitary_ipcExt_witness`, `IsWeaklyExtendable`, `IsPrimeFormula`, `IsBExtendable.isPrimeFormula`, `isPrimeFormula_neg_imp_or`, `not_isBExtendable_top_neg_imp_or` |

## Related formalizations

- **rocq-pil (Coq/Rocq formalization of Pitts's uniform interpolation theorem by Férée and van Gool, CPP 2023)** ([https://github.com/hferee/rocq-pil](https://github.com/hferee/rocq-pil)) — Prior Coq/Rocq mechanization of Dyckhoff's G4ip calculus and Pitts's uniform interpolation theorem for intuitionistic propositional logic (Férée and van Gool, CPP 2023, DOI 10.1145/3573105.3575668).
