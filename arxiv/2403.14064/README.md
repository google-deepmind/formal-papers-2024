# Lean4Lean: Towards a Verified Typechecker for Lean, in Lean (`arXiv:2403.14064`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the base type theory, typing and definitional equality judgment,
global environment model, structural metatheory, and conjectured-property corollaries from
Mario Carneiro, *Lean4Lean: Towards a Verified Typechecker for Lean, in Lean* (`arXiv:2403.14064`),
proved strictly under standard Lean axioms.

## Source & Attribution

- **Title**: *Lean4Lean: Towards a Verified Typechecker for Lean, in Lean*
- **Author(s)**: Mario Carneiro
- **Copyright**: Copyright © 2024 Mario Carneiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.14064 (`arXiv:2403.14064v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modules

All formalizable mathematical definitions, lemmas, theorems, open conjecture predicates, and
corollaries in the compiled paper (`main.tex`, Section 2,
together with the local-context and environment structures of Sections 3.1 and 4) are
formalized inside `namespace Papers.arxiv_2403_14064`:

- [`Syntax.lean`](Papers/arxiv_2403_14064/Syntax.lean): `VLevel` (evaluation, well-formedness, extensional equivalence,
  parallel instantiation), `VExpr` (pure de Bruijn lifting, substitution, level instantiation,
  closedness, and commutation laws), `Lookup`, `WeakN`, `InstN`, `CtxClosed`, and
  `VLocalDecl` / `VLCtx` / `VLCtx.toCtx`.
- [`Typing.lean`](Papers/arxiv_2403_14064/Typing.lean): `VConstant`, `VDefEq`, `VEnv`, extension order `VEnv.LE`, the
  13-rule judgment `VEnv.IsDefEq` (`fig:typing`), derived judgments (`HasType`, `IsDefEqU`,
  `IsType`, `OnCtx`), inductively well-formed environments (`VEnv.Ordered`), and core
  declarations `VDecl` (`block`, `axiom`, `opaque`, `def`, `example`) with `VDecl.add_ordered`.
- [`Metatheory.lean`](Papers/arxiv_2403_14064/Metatheory.lean): All Section 2.3 results — Lemma 2.1(1)–(4), Lemma 2.2,
  Lemma 2.3, Lemma 2.4, Theorem 2.5, Lemma 2.6, and the counterexample
  `instDF_fails_without_ctxWF`.
- [`Conjectures.lean`](Papers/arxiv_2403_14064/Conjectures.lean): Section 2.4 open conjectures stated as explicit `Prop`
  predicates (Conjectures 2.7, 2.9, 2.10), all proved consequences (Corollary 2.8(1)–(3) and
  Corollary 2.11(1)–(3)), and unconditional non-degenerate joint-hypothesis witnesses
  (`sampleEnv_ordered`, `joint_nonvacuity_metatheory`, `joint_nonvacuity_instDF`).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Section 2.4 of the source paper
  states three open conjectures of the typing judgment — Unique Typing
  (`UniqueTypingConjecture`, Conjecture 2.7), Definitional Inversion (`DefEqInversionConjecture`,
  Conjecture 2.9), and Strengthening (`StrengtheningConjecture`, Conjecture 2.10). Following the
  paper, these are defined as ordinary `Prop` predicates and passed explicitly as hypotheses to
  the conditional corollaries in Corollary 2.8 (`VEnv.IsDefEqU.trans`, `VEnv.isDefEq_iff`,
  `VEnv.IsDefEqU.defeqDF`) and Corollary 2.11 (`VEnv.IsDefEq.skips`, `VEnv.IsDefEq.weakN_iff`,
  `VEnv.OnCtx.weakN_inv`).

## Declaration Map (`main.tex` to Lean 4)

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2403_14064.*`) | Notes |
| :--- | :--- | :--- |
| `VExpr`, `VLevel` (Sec. 2.1, L149–176) | `VExpr`, `VLevel`, `VLevel.eval`, `VLevel.WF`, `VLevel.Equiv`, `VLevel.inst` | Pure de Bruijn syntax and level semantics |
| `fig:typing` (Sec. 2.2, L187–209) | `Lookup`, `VEnv.IsDefEq`, `VEnv.HasType`, `VEnv.IsDefEqU`, `VEnv.IsType`, `VEnv.OnCtx` | All 13 typing/defeq rules |
| Lemma 2.1(1) (`lem:closedN`, L227) | `VEnv.IsDefEq.closedN` | Double induction via `VEnv.Ordered` |
| Lemma 2.1(2) (`IsDefEq.weakN`, L228) | `VEnv.IsDefEq.weakN` | Context weakening via `WeakN` |
| Lemma 2.1(3) (`IsDefEq.instL`, L229) | `VEnv.IsDefEq.instL` | Unconditional on `E` |
| Lemma 2.1(4) (`IsDefEq.instN`, L230) | `VEnv.IsDefEq.instN`, `VEnv.IsDefEq.instN_zero` | Generalized and depth-`0` forms |
| Lemma 2.2 (`lem:defeqDF_l`, L242) | `VEnv.IsDefEq.defeqDF_l` | Context conversion |
| Lemma 2.3 (`lem:forallE_inv`, L249) | `VEnv.HasType.forallE_inv`, `VEnv.HasType.forallE_isType` | Inversion for `∀` types |
| Lemma 2.4 (`lem:sort_inv`, L261) | `VEnv.HasType.sort_inv`, `VEnv.HasType.sort_self` | Unconditional on `E` |
| Theorem 2.5 (`thm:isType`, L268) | `VEnv.IsDefEq.isType`, `VEnv.HasType.isType` | Regularity in well-formed contexts |
| Lemma 2.6 (`lem:instDF`, L279) | `VEnv.IsDefEq.instDF` (+ `instDF_fails_without_ctxWF`) | Explicit `E.OnCtx n Γ`; see Notes |
| Conjecture 2.7 (`conj:IsDefEq.uniq`, L300) | `UniqueTypingConjecture` | Open conjecture (`Prop` predicate) |
| Corollary 2.8(1) (`IsDefEqU.trans`, L307) | `VEnv.IsDefEqU.trans` | Conditional on `UniqueTypingConjecture` |
| Corollary 2.8(2) (`isDefEq_iff`, L308) | `VEnv.isDefEq_iff` | Conditional on `UniqueTypingConjecture` |
| Corollary 2.8(3) (`IsDefEqU.defeqDF`, L309) | `VEnv.IsDefEqU.defeqDF` | Conditional on `UniqueTypingConjecture` |
| Conjecture 2.9 (`conj:IsDefEqU.forallE_inv`, L314) | `SortDefEqInvConjecture`, `ForallEDefEqInvConjecture`, `SortForallEDefEqInvConjecture`, `DefEqInversionConjecture` | Open conjecture (`Prop` predicates) |
| Conjecture 2.10 (`conj:IsDefEqU.weakN_inv`, L327) | `StrengtheningConjecture` | Open conjecture (`Prop` predicate) |
| Corollary 2.11(1) (`IsDefEq.skips`, L332) | `VEnv.IsDefEq.skips` | Conditional on `StrengtheningConjecture` |
| Corollary 2.11(2) (`IsDefEq.weakN_iff`, L333) | `VEnv.IsDefEq.weakN_iff` | Conditional on Conjectures 2.7 & 2.10 |
| Corollary 2.11(3) (`OnCtx.weakN_inv`, L334) | `VEnv.OnCtx.weakN_inv` | Conditional on Conjectures 2.7 & 2.10 |
| Local contexts (Sec. 3.1, L394–408) | `VLocalDecl`, `VLCtx`, `VLCtx.toCtx` | Let-binding erasure to de Bruijn contexts |
| Global environment (Sec. 4, L537–560) | `VConstant`, `VDefEq`, `VEnv`, `VEnv.Ordered`, `VDecl`, `VDecl.add_ordered` | Core environment declarations |

## Formalization Notes

1. **Context well-formedness in Lemma 2.6 (`lem:instDF`, `main.tex:279-294`, `arXiv:2403.14064`):**
   The proof of Lemma 2.6 in `main.tex:283` explicitly invokes Theorem 2.5 (`thm:isType`) to show
   that `α` and `β` are valid types, which requires the local context `Γ` to be well-formed
   (`⊢ Γ ok`, i.e., `E.OnCtx n Γ`), although this hypothesis is left implicit in the statement at
   `main.tex:280`. We state `VEnv.IsDefEq.instDF` with the explicit hypothesis `E.OnCtx n Γ`, and
   prove `instDF_fails_without_ctxWF` under standard Lean axioms in `VEnv.empty`, exhibiting an
   ill-typed context `Γ` where `Γ, x : α ⊢ f ≡ f' : β` and `Γ ⊢ a ≡ a' : α` hold while
   `Γ ⊢ f[x ↦ a] ≡ f'[x ↦ a'] : β[x ↦ a]` is not derivable.
2. **Environment and context well-formedness hypotheses:**
   As discussed in `main.tex:235` and `main.tex:257`, the structural properties of Section 2.3 and
   Section 2.4 require the global environment `E` to be built sequentially from well-typed
   constants and definitional equalities (`VEnv.Ordered`), and the conjectures/corollaries of
   Section 2.4 assume well-formed contexts (`E.OnCtx n Γ`). Note that Lemma 2.1(3)
   (`VEnv.IsDefEq.instL`) and Lemma 2.4 (`VEnv.HasType.sort_inv` / `VEnv.HasType.sort_self`) hold
   unconditionally for every `VEnv`, without requiring `VEnv.Ordered`.
3. **Architectural and empirical sections (Sections 3, 5, 6, 7):**
   Sections 3.2, 5, 6, and 7 of `arXiv:2403.14064` present the imperative/monadic checker design
   (`inferLambda`, `RecM`, the Coquand–Abel nontermination illustration), prose discussions of
   inductive types and structure eta, runtime benchmarks comparing `lean4checker` and `lean4lean`
   (`fig:comparison`), and related work, without stating formal mathematical theorems. In
   Sections 4–5 (`main.tex:558-560,625`), `VInductDecl` is explicitly noted as unfinished future
   work and `quot` is sketched informally in prose (relying on inductive propositional equality),
   so `VDecl` formalizes the five completely specified core declarations (`block`, `axiom`,
   `opaque`, `def`, `example`), while inductive and quotient extensions are supported at the
   `VEnv.Ordered` level via sequences of `const` and `defeq` additions.

## Related formalizations

- **Lean4Lean (Lean 4 kernel formalization by Mario Carneiro)** ([https://github.com/digama0/lean4lean](https://github.com/digama0/lean4lean)) — Author's original Lean 4 formalization of the Lean 4 typechecker described in arXiv:2403.14064.
