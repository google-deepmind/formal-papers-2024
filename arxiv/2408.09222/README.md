# A constructive counterpart of the subdirect representation theorem for reduced rings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

Ryota Kuroki, *A constructive counterpart of the subdirect representation theorem for reduced rings*,
[arXiv:2408.09222v1](https://arxiv.org/abs/2408.09222v1), 17 August 2024.

The paper is distributed under the [arXiv nonexclusive license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/).
The rights holder authorized this contribution. The Lean formalization is released under Apache-2.0.

## Main Results

In a unital ring, let `Nil U` be the least reduced two-sided ideal containing a set `U`.
Theorem 2.4 combines two derivations of membership. If adjoining `a` gives `x` and
adjoining `b` gives `y`, then adjoining just `a * b` gives `x * y`.
Taking `x = y` and applying the square rule gives Corollary 2.5.

For the semiprime radical in Section 3, adjoining all products `a * z * b`
gives every product `x * w * y`. The two middle factors range independently
over the entire ring.

## Section map

All declarations below are in `Papers.arxiv_2408_09222`.

| Paper | Lean file | Declarations |
| --- | --- | --- |
| Definition 2.1 | [Main](Papers/arxiv_2408_09222/Main.lean) | `reduced_iff_square`, `ReducedIdeal`, `reducedIdeal_iff` |
| Lemma 2.2 | [Main](Papers/arxiv_2408_09222/Main.lean) | `ReducedIdeal.perm`, `permutation_lemma` |
| Definition 2.3 | [Main](Papers/arxiv_2408_09222/Main.lean) | `Nil`, `nilIdeal`, `nilIdeal_reduced`, `nilIdeal_le`, `reduced_iff_nil_zero` |
| Theorem 2.4 and Corollary 2.5 | [Main](Papers/arxiv_2408_09222/Main.lean) | `nil_product`, `nil_inter` |
| Remark 2.6 | [Representation](Papers/arxiv_2408_09222/Representation.lean) | `exists_completelyPrime`, `nilIdeal_eq_sInf`, `subdirect_representation` |
| Remark 2.7 | [Entailment](Papers/arxiv_2408_09222/Entailment.lean) | `Single`, `Multi`, `single_iff_nil`, `conservative` |
| Proposition 2.8 and its application | [Commutativity](Papers/arxiv_2408_09222/Commutativity.lean) | `commutator_mem_nil`, `tripotent_central`, `tripotent_mem_center`, `tripotent_commutative` |
| Definitions 3.1 and 3.2 | [Semiprime](Papers/arxiv_2408_09222/Semiprime.lean) | `semiprimeIdeal_iff`, `Radical`, `radicalIdeal`, `radicalIdeal_semiprime`, `radicalIdeal_le`, `semiprime_iff_radical_zero` |
| Theorem 3.3 and Corollary 3.4 | [Semiprime](Papers/arxiv_2408_09222/Semiprime.lean) | `sandwich`, `radical_product`, `radical_inter` |

## Formalization Notes

* Section 1 fixes unital rings. All results use `Ring A`, allowing noncommutative rings
  and the zero ring. We write `insert a U` for adjoining a generator and `{0}` for
  the generating set of the zero ideal.
* The two inductive predicates record derivations. Their associated Mathlib two-sided
  ideals have exactly those elements. PaperLib supplies the quotient criteria for
  completely prime and semiprime ideals.
* The proof of Theorem 2.4 reuses one induction twice by rotating the product.
  Proposition 2.8 applies Corollary 2.5 to the ordered product of a list of factors.
  For the empty list, the product is one. The list of central elements
  `[0, 1, -1]` gives the tripotent case. Stating centrality as an equation
  for every second factor keeps the commutativity proof independent of classical
  choice. `tripotent_mem_center` translates the result to Mathlib's bundled center.
* The classical argument in Remark 2.6 uses Zorn's lemma. It gives an injective map
  to the product of the domain quotients, with each coordinate surjective.
  Remark 2.7 is proved directly by induction on derivations, including cut.
  The proof works for arbitrary premise sets and hence for finite ones.
* [Examples](Papers/arxiv_2408_09222/Examples.lean) checks the membership hypotheses
  with nonzero integer products and the tripotent identity in the ring of integers
  modulo three.

## Build

From this directory, run `lake exe cache get` followed by `lake build --no-ansi -q`.
