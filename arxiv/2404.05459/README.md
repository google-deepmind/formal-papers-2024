# Formalization of `arXiv:2404.05459`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the unified set, membership, relation-composition, fixed-point, and denotational-semantics library from Qinxiang Cao, Xiwei Wu, and Yalun Liang, *"A Coq Library of Sets for Teaching Denotational Semantics"* (`arXiv:2404.05459`; compiled manuscript title: *"A Coq Library of Sets for Defining Denotational Semantics"*, EPTCS 400, 2024).

## Source & Attribution

- **Title**: *A Coq Library of Sets for Teaching Denotational Semantics*
- **Author(s)**: Qinxiang Cao, Xiwei Wu, Yalun Liang
- **Copyright**: Copyright © 2024 Qinxiang Cao, Xiwei Wu, Yalun Liang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.05459 (`arXiv:2404.05459v1`); DOI: https://doi.org/10.4204/EPTCS.400.6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture and Module Index

All declarations live inside `namespace Papers.arxiv_2404_05459` and are re-exported by `Papers/arxiv_2404_05459.lean`.

| Module | Paper sections | Core definitions and theorems |
| :--- | :--- | :--- |
| `Papers/arxiv_2404_05459/Sets.lean` | §2.1–§2.3, §4.1 | `Sets`, `SetsIndexed`, `IsSetsLawful`, `IsSetsIndexedLawful`, `instSetsProp`, `instSetsPi`, commutativity/associativity/distributivity/congruence laws (`sets_union_comm`, `sets_union_assoc`, `sets_intersect_comm`, `sets_intersect_assoc`, `sets_intersect_nat_indexedUnion_distr`) |
| `Papers/arxiv_2404_05459/SetsEle.lean` | §1, §2.1, §4.3, §5 | `PreSetsEle`, `SetsEle`, `IsSetsEleLawful`, `IsSetsEleIndexedLawful`, definitional (`rfl`) `βιδ`-equivalence of `SetsEle.setTransfer` (`setTransfer_unary_defeq`, `setTransfer_binary_defeq`, `setTransfer_ternary_defeq`, `sets_unfold_included_union_defeq`), zero-overhead `sets_union_comm_included` |
| `Papers/arxiv_2404_05459/Rels.lean` | §1, §2.1–§2.3, §3, §4.2 | `PreRels`, `Rels`, `RelsId`, `IsPreRelsLawful`, `IsPreRelsIndexedLawful`, `IsRelsAssoc`, all 5 composition variants (`mem_rels_concat_*`, `rels_concat_assoc_*`), unified `rels_concat_union_distr_{l,r}`, `rels_concat_indexedUnion_distr_{l,r}`, `rels_concat_mono`, `rels_concat_congr`, unit laws, Mathlib `SetRel` bridge (`toSetRel_concat`, `toSetRel_id`) |
| `Papers/arxiv_2404_05459/FixedPoints.lean` | §3 | `relation_inclusion_antisymm`, `isSetsLUB_generalUnion`, `relation_complete_lattice_lub`, Knaster–Tarski (`knasterTarskiLfp_isFixedPt`, `knasterTarskiLfp_le`, `knasterTarskiGfp_isFixedPt`), Kleene fixed point theorem (`kleeneLfp_isFixedPt`, `kleeneLfp_le`, `kleeneLfp_equiv_knasterTarskiLfp`), bridges to Mathlib `CompleteLattice` and `OrderHom.lfp` |
| `Papers/arxiv_2404_05459/DenotationalSemantics.lean` | §3 | Textbook imperative semantics (`testTrue`, `testFalse`, `Cmd.denote`, `seq_assoc`, `if_seq`, `skip_seq`, `seq_skip`, `while_unfold`), Back's nondeterministic semantics (`NondetDenot`, `NondetCmd.denote`, `nondet_seq_assoc`, `nondet_if_seq`), IO-trace/stream semantics (`TraceDenot`, `TraceCmd.denote`, `trace_seq_assoc`, `trace_if_seq`), intended-domain concrete witnesses (`witness_while_countdown`, `witness_nondet_choice`, `witness_trace_and_stream`) |

## Source Correspondence

- **Unified set operators (§2.1 `main.tex:193-213`, §4.1 `main.tex:558-575`)**: `Sets`, `SetsIndexed`, `instSetsProp`, `instSetsPi`, `IsSetsLawful`, `IsSetsIndexedLawful`, `sets_intersect_nat_indexedUnion_distr`.
- **Set algebra and morphisms (§2.2 `main.tex:285-293`, §2.3 `main.tex:348-350`)**: `sets_union_comm`, `sets_union_assoc`, `sets_intersect_comm`, `sets_intersect_assoc`, `sets_union_mono`, `sets_union_congr`, `sets_intersect_mono`, `sets_intersect_congr`, `sets_included_congr`.
- **Unified membership and `set_transfer` (§2.1 `main.tex:215-221`, §4.3 `main.tex:630-645`, §5 `main.tex:656-718`)**: `PreSetsEle`, `SetsEle`, `mem_unary_iff`, `mem_binary_iff`, `mem_ternary_iff`, `setTransfer_unary_defeq`, `setTransfer_binary_defeq`, `setTransfer_ternary_defeq`, `sets_unfold_included_union_defeq`, `sets_union_comm_included`.
- **Relation composition and identity (§2.1 `main.tex:223-275`, §2.2 `main.tex:298-333`, §3 `main.tex:395-421`, §4.2 `main.tex:585-622`)**: `PreRels`, `Rels`, `RelsId`, `mem_rels_concat_binary`, `mem_rels_concat_unary`, `mem_rels_concat_trace_binary`, `mem_rels_concat_trace_unary`, `mem_rels_concat_stream_unary`, `mem_relsId_binary`, `mem_relsId_trace`, `rels_concat_assoc` (Cases 1–5), `rels_concat_union_distr_r`, `rels_concat_union_distr_l`, `rels_concat_indexedUnion_distr_r`, `rels_concat_indexedUnion_distr_l`, `rels_concat_mono`, `rels_concat_congr`.
- **Denotational semantics and fixed points (§3 `main.tex:430-541`)**: `testTrue`, `testFalse`, `Cmd.denote`, `seq_assoc`, `if_seq`, `while_unfold`, `NondetDenot`, `NondetCmd.denote`, `nondet_seq_assoc`, `nondet_if_seq`, `TraceDenot`, `TraceCmd.denote`, `trace_seq_assoc`, `trace_if_seq`, `relation_inclusion_antisymm`, `relation_complete_lattice_lub`, `knasterTarskiLfp_isFixedPt`, `kleeneLfp_isFixedPt`.

## Formalization Notes

- **Universe polymorphism for indexed unions and intersections**: Because Lean 4 does not permit introducing an unbound universe parameter inside a single class field, `Sets.indexed_union` and `Sets.indexed_intersect` (`main.tex:199-200`) are factored into a companion universe-polymorphic class `SetsIndexed (I : Type v) (T : Type u)`. This allows composing relations across arbitrary independent universes and is proved equivalent to `Sets.generalUnion` / `Sets.generalIntersect` on ranges (`sets_indexedUnion_equiv_generalUnion`, `sets_indexedIntersect_equiv_generalIntersect`).
- **Tuple associativity and Mathlib carriers**: Lean 4 products `A × B × C` associate to the right, so `PreSetsEle` / `SetsEle` maps `A₁ → ... → Aₙ → Prop` to right-associated tuples matching Lean's native `(a, b, c)` syntax. Infinite event streams `Stream E` and finite-prefix prepending `+++` (`main.tex:251-261`) are represented directly by Mathlib's `Stream' E` and `Stream'.appendStream'`. Explicit bridges connect binary `Rels.concat` / `RelsId.id` to Mathlib's `SetRel.comp` / `SetRel.id` and `knasterTarskiLfp` / `kleeneLfp` on `State → State → Prop` to Mathlib's `OrderHom.lfp` and `fixedPoints.lfp_eq_sSup_iterate`.
- **Well-typed formulations of source listing typos**: In `main.tex` (`main.tex:248, 255`), the displayed listings for Cases 4 and 5 omit the trace component in `(a, b) ∈ R /\ b ∈ S` despite the accompanying types `R : A -> list E -> B -> Prop` and `S : B -> list E -> Prop` (resp. `S : B -> Stream E -> Prop`); the formalization states the well-typed characterizations `(a, l₁, b) ∈ R ∧ (b, l₂) ∈ S` (`mem_rels_concat_trace_unary`, `mem_rels_concat_stream_unary`). Likewise, minor typographical slips in `main.tex:470` (comment inside `if_seq`), `main.tex:583` (`Rels.PRE_RELS`), `main.tex:640` (`A → B → Prop`), and `main.tex:745` (`inf`) are formalized with their mathematically intended well-typed forms.
- **Unfolding automation**: Rather than registering custom tactic syntax for Coq's Ltac script `Sets_unfold` (§2.3, §5), the formalization proves its mathematical foundation directly: `SetsEle.setTransfer` is definitionally (`rfl`) equal to both the original relation and its membership-expanded form (`setTransfer_unary_defeq`, `setTransfer_binary_defeq`, `setTransfer_ternary_defeq`, `sets_unfold_included_union_defeq`), and `sets_union_comm_included` exhibits the exact zero-overhead proof term (`main.tex:704-718`).

## Related formalizations

- **Original Rocq/Coq formalization (Qinxiang Cao, Xiwei Wu, Yalun Liang)** — Original Rocq/Coq formalization described in arXiv:2404.05459; this Lean 4 package is an independent AI-generated formalization from the paper.
