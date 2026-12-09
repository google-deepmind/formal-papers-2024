# Intrinsically Correct Sorting in Cubical Agda (`arXiv:2412.08362`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Intrinsically Correct Sorting in Cubical Agda* by Cass Alexandru, Vikraman Choudhury, Jurriaan Rot, and Niels van der Weide (`arXiv:2412.08362`). All definitions, algorithms, lemmas, and theorems are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Intrinsically Correct Sorting in Cubical Agda*
- **Author(s)**: Cass Alexandru, Vikraman Choudhury, Jurriaan Rot, Niels van der Weide
- **Copyright**: Copyright © 2024 Cass Alexandru, Vikraman Choudhury, Jurriaan Rot, Niels van der Weide (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.08362 (`arXiv:2412.08362v1`); DOI: https://doi.org/10.1145/3703595.3705873
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Overview

Every declaration in this package resides in `namespace Papers.arxiv_2412_08362`, exported via `Papers/arxiv_2412_08362.lean`, reusing canonical Mathlib carriers (`Multiset`, `Finsupp`, `List.SortedLE`, `Finset.min`, `CategoryTheory.Over`, `CategoryTheory.Endofunctor.Algebra`, `CategoryTheory.Endofunctor.Coalgebra`, `CategoryTheory.Limits.IsInitial`, and `CategoryTheory.Limits.IsTerminal`).

- **`Papers/arxiv_2412_08362/MultisetAll.lean`** (Sections 3, 4.2, 4.3, 4.4, 5.2):
  - Universal property of finite multisets `Multiset A` as the free commutative monoid (`freeCommMonoidLift`, `freeCommMonoidLift_unique`, `freeAddCommMonoidLift`, `freeAddCommMonoidLift_unique`).
  - Multiset cardinality `multisetLength` (`= Multiset.card`), the inverse-image order `lengthLt`, well-foundedness `wf_lengthLt`, and decrease lemmas `lengthLt_cons` (`<l-::`), `lengthLt_subL` (`sub_l`), and `lengthLt_subR` (`sub_r`).
  - Pointwise family combinators `ProdFam`, `SumFam`, `famPair`, `famCopair`.
  - The `All` predicate transformer with `nilAll`, `consAll`, `unconsAll`, `appendAll`, `mapAll`, its universal property `all_unique`, and transitivity helpers `leToAll` (`≤-to-#`) and `leConsAll` (`≤::#`).
- **`Papers/arxiv_2412_08362/ListSorting.lean`** (Sections 2.4, 4, 8):
  - List base functor `L` (`L₁`), element-indexed lists `EIList`, `inL`, `outL`, `foldL` (`foldL_spec`, `foldL_unique`), `paraL`, `unfoldL` (`unfoldL_spec`, `unfoldL_unique`), transport example `ex1`, and the Section 2.4 non-terminating unindexed coalgebra counterexample `unindexed_const_coalgebra_no_list_hom`.
  - Ordered list base functor `O` (`O₁`), ordered element-indexed lists `OEIList`, `inO`, `outO`, `foldO`, `unfoldO` (`unfoldO_spec`, `unfoldO_unique`), and `apoO` (`apoO_spec`, `apoO_unique`).
  - Distributive law `swap` (`swap_natural`), `ins`, `sel`, `insertStep`, `selectStep`, intrinsically correct `insertSort` and `selectSort`, list conversion `OEIList.toList` (`OEIListToList`), extrinsic correctness (`sort_toList_perm`, `insertSort_correct`, `selectSort_correct`), linear-order uniqueness (`insertSort_eq_selectSort`), and concrete examples (`insertSort_example_two_one`, `selectSort_example_five`).
- **`Papers/arxiv_2412_08362/TreeSorting.lean`** (Section 5 — Binary Search Trees):
  - Search-tree base functor `S` (`S₁`), `STree`, `inS`, `outS`, `foldS`, `paraS`, well-founded `unfoldS` (`unfoldS_spec`, `unfoldS_unique`), `apoS` (`apoS_spec`, `apoS_unique`), and `Cons`.
  - Distributive laws `sprout` (`sprout_natural`) and `wither` (`wither_natural`).
  - Intrinsically correct BST operations `treeInsert` (Section 5.3.1) and `deleteMin` (`deleteMin_spec`, Section 5.3.2).
  - All four two-step bialgebraic search-tree sorting algorithms (`treeSort`, `treeSortUnfold`, `quickSort`, `quickSortUnfold`), correctness theorems, linear-order agreement (`treeSort_eq_quickSort`, `treeSort_eq_insertSort`), and concrete example `quickSort_example_five`.
- **`Papers/arxiv_2412_08362/HeapSorting.lean`** (Section 5 — Min-Heaps):
  - Heap base functor `H` (`H₁`), `HTree`, `inH`, `outH`, `foldH`, `paraH`, well-founded `unfoldH` (`unfoldH_spec`, `unfoldH_unique`), and `apoH` (`apoH_spec`, `apoH_unique`).
  - Distributive laws `pile` (`pile_natural`) and `meld` (`meld_natural`).
  - Intrinsically correct heap operations `heapInsert` and `heapDeleteMin` (`heapDeleteMin_spec`).
  - All four two-step bialgebraic heapsort variants (`heapSort`, `heapSortFold`, `heapSortUnfoldBuild`, `heapSortUnfoldBoth`), correctness theorems, linear-order agreement `heapSort_eq_insertSort`, and concrete example `heapSort_example_six`.
- **`Papers/arxiv_2412_08362/SliceSemantics.lean`** (Section 6 & Appendix A):
  - `listFunctor`, `listAlg`, and **Lemma A.1** (`isInitial_listAlg`).
  - **Notation A.1** (`cataList`), **Definition A.1** (`eltAlg`, `elmtsHom`, `elmts`, `elmts_eq_toFinsupp`).
  - Lifted functor `slicedListFunctor`, the Appendix A.1 category equivalence `algSlicedListEquivOverElt` (`Alg(L̂) ≌ Alg(L) / elt`), **Lemma 6.1** (`isInitial_slicedListAlg`), `finsuppLength` / `wf_finsuppLengthLt`, Lambek inverse `slicedListOut_eq_strInv`, and **Theorem 6.2** (`isTerminal_slicedListCoalg`).
  - **Definition A.2** (`OrderedList`, `sortedLE_iff_adjacent`), **Lemma A.2** (`support_elmts_eq_toFinset`, `min_support_elmts_eq_toFinset_min`, `min'_support_elmts_eq_toFinset_min'`), ordered functor `slicedOrderedFunctor`, and **Theorem 6.3** (`isTerminal_slicedOrderedListCoalg`).
  - Categorical sorting specification (`slice_sort_correct`, `sliceSortOfIndexed`, `sliceSort_unique`) and concrete witness `sliceSort_int_witness` on `ℤ`.

## Paper-to-Lean Correspondence

| Paper Reference | Description | Lean Declaration(s) |
| :--- | :--- | :--- |
| Section 2.4 | Non-terminating unindexed list coalgebra | `unindexed_const_coalgebra_no_list_hom` |
| Section 3.2 | Free commutative monoid universal property & `length` | `freeCommMonoidLift`, `freeCommMonoidLift_unique`, `multisetLength`, `multiset_swap_deep_example` |
| Section 4.1 | `L`, `EIList`, `ex1` | `L`, `L₁`, `EIList`, `inL`, `foldL`, `foldL_unique`, `ex1` |
| Section 4.2 | `All`, `O`, `OEIList`, `≤-to-#`, `≤::#` | `All`, `nilAll`, `consAll`, `unconsAll`, `appendAll`, `mapAll`, `all_unique`, `O`, `OEIList`, `leToAll`, `leConsAll` |
| Section 4.3 | Well-founded `<l` and final `O`-coalgebra `unfoldO` | `lengthLt`, `wf_lengthLt`, `lengthLt_cons`, `unfoldO`, `unfoldO_spec`, `unfoldO_unique` |
| Section 4.4 | `swap`, `insertSort`, `selectSort` | `ProdFam`, `SumFam`, `swap`, `swap_natural`, `ins`, `sel`, `insertSort`, `selectSort`, `insertSort_eq_selectSort` |
| Section 5.1–5.2 | `S`, `STree`, `unfoldS`, `apoS`, `H`, `HTree`, `unfoldH`, `apoH` | `S`, `STree`, `unfoldS`, `unfoldS_unique`, `apoS`, `H`, `HTree`, `unfoldH`, `unfoldH_unique`, `apoH` |
| Section 5.3.1 | `sprout`, `Cons`, `treeSortStep`, `insert` | `sprout`, `sprout_natural`, `Cons`, `treeSortStep`, `treeInsert`, `treeSort`, `quickSort` |
| Section 5.3.2 | `wither`, `deleteMin`, BST flattening | `wither`, `wither_natural`, `deleteMin`, `deleteMin_spec`, `flattenFoldS`, `flattenUnfoldS` |
| Section 5 (Heaps) | Heap distributive laws, `heapInsert`, `heapDeleteMin`, `heapSort` | `pile`, `meld`, `heapInsert`, `heapDeleteMin`, `heapDeleteMin_spec`, `heapSort` |
| Section 6 / Lemma A.1 | `(A*, in)` is the initial `L`-algebra | `listFunctor`, `listAlg`, `isInitial_listAlg` |
| Appendix A.1 / Def. A.1 | `elt` algebra and `elmts : A* → M(A)` | `eltAlg`, `elmtsHom`, `elmts` |
| Section 6 / Lemma 6.1 | `((A*, elmts), in)` is the initial `L̂`-algebra | `slicedListFunctor`, `algSlicedListEquivOverElt`, `slicedListAlg`, `isInitial_slicedListAlg` |
| Section 6 / Theorem 6.2 | `((A*, elmts), in⁻¹)` is the final `L̂`-coalgebra | `finsuppLength`, `wf_finsuppLengthLt`, `slicedListCoalg`, `isTerminal_slicedListCoalg` |
| Appendix A.2 / Def. A.2 | Ordered lists `A_≤^*` | `OrderedList`, `sortedLE_iff_adjacent` |
| Appendix A.2 / Lemma A.2 | `min { b \| elmts(x)(b) ≠ 0 } = min { a₀, ..., a_{n-1} }` | `min_support_elmts_eq_toFinset_min`, `min'_support_elmts_eq_toFinset_min'` |
| Section 6 / Theorem 6.3 | `((A_≤^*, elmts), in⁻¹)` is the final `Ô`-coalgebra | `OrderedPair`, `slicedOrderedFunctor`, `slicedOrderedListCoalg`, `isTerminal_slicedOrderedListCoalg` |
| Section 6 | Slice morphisms `(A*, elmts) ⟶ (A_≤^*, elmts)` | `slice_sort_correct`, `sliceSortOfIndexed`, `sliceSort_unique` |
| Section 8 | `OEIListToList` and concrete evaluation | `OEIList.toList`, `insertSort_example_two_one` |

## Formalization Notes

- **Finite multisets in Lean 4 vs. Cubical Agda**: The paper represents `FMSet A` as a 0-truncated quotient inductive type in cubical Agda. In Lean 4, `Mathlib`'s `Multiset A` is the quotient of `List A` by list permutation (generated by adjacent transpositions `Multiset.cons_swap`), which is a set with propositional equality matching multiset equality and satisfies the identical free commutative monoid universal property (`freeCommMonoidLift_unique`). Similarly, Lean's proof-irrelevant universe `Prop` directly corresponds to `hProp` in Section 4.2, so `All P : Multiset A → Prop` requires no separate `isProp` wrapper.
- **Order hypotheses**: Sections 4 and 5 require only a decidable total preorder (`[Preorder A] [Std.Total (α := A) (· ≤ ·)] [DecidableLE A]`), matching Section 4.4 verbatim without assuming antisymmetry. Results asserting uniqueness of the sorted output (`insertSort_eq_selectSort`, `treeSort_eq_quickSort`, `heapSort_eq_insertSort`, `sliceSort_unique`) and Section 6's `min`-based characterization (`Lemma A.2`, `Theorem 6.3`) assume `[LinearOrder A]`, matching Section 6's standing hypothesis of a totally ordered set.
- **Empty-multiset convention in `A ×_≤ X` (Section 6)**: In the paper's definition $A \times_\le X = \{(a, x) \in A \times X \mid a \le \min \{b \mid f(x)(b) \ne 0\}\}$, the condition holds vacuously when $f(x) = 0$ (required for singleton ordered lists `[a]`). Using Mathlib's `Finset.min : Finset A → WithTop A` (where `Finset.min ∅ = ⊤`), the condition `(a : WithTop A) ≤ (X.hom x).support.min` matches `a ≤ min {b | f(x)(b) ≠ 0}` directly while handling empty multisets cleanly without totalized junk values (`coe_le_min_support_iff`).
- **Transport reduction (Section 8)**: As discussed in Section 8 of the paper for cubical Agda, transports along multiset swap equalities do not reduce to constructors in Lean 4's kernel either, because `Multiset.cons_swap` is proved via `Quot.sound`. Propositionally, `OEIList.toList_cast` erases all transports and `OEIList.toList_eq_insertionSort` yields concrete verified evaluations such as `insertSort_example_two_one`.

## Related formalizations

- **Original Agda formalization (Cass Alexandru, Vikraman Choudhury, Jurriaan Rot et al.)** — Original Agda formalization described in arXiv:2412.08362; this Lean 4 package is an independent AI-generated formalization from the paper.
