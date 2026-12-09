# Formalizing Factorization on Euclidean Domains and Abstract Euclidean Algorithms (`arXiv:2404.14920v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, corollaries, and concrete
algorithmic instantiations of `arXiv:2404.14920v1`, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Formalizing Factorization on Euclidean Domains and Abstract Euclidean Algorithms*
- **Author(s)**: Thaynara Arielly de Lima, Andréia Borges Avelar, André Luiz Galdino, Mauricio Ayala-Rincón
- **Copyright**: Copyright © 2024 Thaynara Arielly de Lima, Andréia Borges Avelar, André Luiz Galdino, Mauricio Ayala-Rincón (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.14920 (`arXiv:2404.14920v1`); DOI: https://doi.org/10.4204/EPTCS.402.5; EPTCS 402, 2024, pp. 18–33
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formal definitions, specifications, auxiliary lemmas, theorems, and corollaries in
`arXiv:2404.14920v1` are formalized inside `namespace Papers.arxiv_2404_14920` in Lean with
standard axioms, with no external axioms or unproved assumptions:

1. **Divisibility, Associates, Primes, and Irreducibles in Rings** (Section 2.1):
   - Nonzero right-multiple divisibility `RingDivides` and mutual divisibility `RingAssociates` on
     not-necessarily-commutative or unital rings (`[NonUnitalRing R]`).
   - Principal-ideal, unit, equivalence-relation, and unit-multiple characterizations of
     divisibility and associates over commutative rings and integral domains (Theorem 2.1).
   - Irreducible (`RingIrreducible`) and prime (`RingPrime`) elements in rings with identity
     (`[Ring R]`), equivalence with Mathlib's `Irreducible` and `Prime`, and explicit verification
     that `2 ∈ ZMod 6` is prime yet not irreducible.
   - Prime-ideal characterization of prime elements, characterization of irreducibles via maximal
     proper principal ideals (`IsProperPrincipalIdeal`), equivalence with maximal ideals in
     principal ideal rings, primality of irreducibles in principal ideal domains, preservation of
     irreducibles and primes under associates, and classification of divisors of irreducibles
     (Theorem 2.2).
2. **Unique Factorization Domains and Principal Ideal Domains** (Section 2.2 & Section 4.1):
   - Polymorphic finite-sequence product `opFseq`, irreducible sequences `IsIrreducibleFinseq`, and
     sequence-based unique factorization domains `IsUniqueFactorizationDomain`, together with the
     equivalence `isUniqueFactorizationDomain_iff_isDomain_and_uniqueFactorizationMonoid`.
   - Union of nonempty chains of two-sided and left ideals (`chain_twoSidedIdeal_union`,
     `chain_ideal_union`), Zorn's-lemma existence of maximal ideals containing any proper ideal
     (`exists_isMaximal_ideal_ge`), stabilization of ascending chains of principal ideals
     (`stable_chain_span`), irreducible divisors of nonzero non-units
     (`exists_ringIrreducible_ringDivides`), recursive ascending-chain construction `nonFactChain`
     on the set `nonFactElSet` of non-factorizable elements, and `nonFactElSet_eq_empty`.
   - Prime divisibility of finite products (`ringPrime_ringDivides_opFseq`), Theorem 2.3 that every
     principal ideal domain is a unique factorization domain
     (`isUniqueFactorizationDomain_of_isPrincipalIdealRing`), and the Section 4.1 theorem that
     irreducible and prime elements coincide in every unique factorization domain
     (`ringIrreducible_iff_ringPrime_of_isUniqueFactorizationDomain`).
3. **Euclidean Rings and the Abstract Euclidean `gcd` Algorithm** (Section 2.3 & Section 3):
   - Euclidean norms `IsEuclideanPair` and Euclidean rings `IsEuclideanRing` over
     not-necessarily-unital commutative rings (`[NonUnitalCommRing R]`), and Euclidean domains
     `IsEuclideanDomain` over commutative unital rings (with bridges to
     `EuclideanDomain.IsEuclideanFunction` and `EuclideanDomain`).
   - Theorem 2.4 (part 1) in full non-unital generality: every Euclidean ring has a two-sided
     multiplicative identity and every two-sided ideal is principal
     (`exists_identity_and_principal_of_isEuclideanRing`), yielding `IsPrincipalIdealRing` over
     commutative unital rings (`isPrincipalIdealRing_of_isEuclideanRing`), plus proofs that
     arbitrary fields and $\mathbb{Z}$ are Euclidean domains (`field_isEuclideanDomain`,
     `int_isEuclideanDomain`).
   - Admissible division-remainder functions `IsEuclideanFPhi`, relational greatest common divisors
     `IsRingGcd` over general rings, the lexicographically terminating recursive algorithm
     `euclideanGcdAlgorithm` with measure `euclideanGcdMeasure` in $\mathbb{N} \times_{\mathrm{lex}}
     \mathbb{N}$, Euclid's remainder invariance theorem `euclid_theorem`, and general correctness
     `euclidean_gcd_alg_correctness`.
4. **Factorization on Euclidean Domains and Instantiations on $\mathbb{Z}$ and $\mathbb{Z}[i]$**
   (Section 2.3 & Section 3):
   - Theorem 2.4 (part 2): every Euclidean domain (and in particular every field) is a unique
     factorization domain (`isUniqueFactorizationDomain_of_isEuclideanDomain`,
     `field_isUniqueFactorizationDomain`).
   - Integer instantiation `(phiZ, fPhiZ)` with admissibility `phiZ_and_fPhiZ_ok`, greatest common
     divisor correctness `euclidean_gcd_alg_correctness_in_Z`, exact agreement in absolute value
     with `Int.gcd` (`natAbs_euclideanGcdAlgorithm_int_eq_gcd`), and concrete evaluation on
     `(-42, -30)`.
   - Nearest-integer division `divRemAppx` with remainder bound
     $\lvert r \rvert \le \lvert b \rvert / 2$ (`div_rem_appx_correctness`,
     `div_rem_appx_abs_real_le`); the complex Gaussian integer subring `ziSubring`
     ($\mathbb{Z}[i] \subseteq \mathbb{C}$) and its canonical ring isomorphism
     `gaussianIntRingEquivZi : GaussianInt ≃+* ziSubring`; multiplicative squared-modulus norms and
     nearest-integer division-remainder functions `(phiZi, fPhiZi)` and
     `(phiGaussianInt, fPhiGaussianInt)`; proofs that $\mathbb{Z}[i]$ is a Euclidean domain and a
     unique factorization domain (`zi_isEuclideanDomain`, `zi_isUniqueFactorizationDomain`,
     `gaussianInt_isEuclideanDomain`, `gaussianInt_isUniqueFactorizationDomain`); and correctness
     and concrete non-real Gaussian integer evaluations (`euclidean_gcd_alg_in_Zi`,
     `euclidean_gcd_alg_in_gaussianInt`, `euclideanGcdAlgorithm_zi_example_associates`,
     `euclideanGcdAlgorithm_gaussianInt_example_eq`).

Narrative sections describing PVS library organization, related formalizations in other proof
assistants, and future-work sketches on quaternions and modular arithmetic (Sections 1, 4.2, and 5)
do not state additional formal theorems beyond the unique-factorization property formalized from
Section 4.1.

## Section-to-Module Mapping

| Source section (`PostProc_LSFA2023Eucl_Domains.tex`) | Lean module | Contents |
|:--- |:--- |:--- |
| Section 2.1 (Specs 1–2, Theorems 2.1–2.2, $\mathbb{Z}/6\mathbb{Z}$ witness) | `Papers/arxiv_2404_14920/Divisibility.lean` | `RingDivides`, `RingAssociates`, `RingIrreducible`, `RingPrime`, principal-ideal and PID characterizations |
| Section 2.2 (Specs 3–4, Theorem 2.3) & Section 4.1 remark | `Papers/arxiv_2404_14920/UniqueFactorization.lean` | `opFseq`, `IsIrreducibleFinseq`, `IsUniqueFactorizationDomain`, ideal chains, PID $\implies$ UFD, UFD irreducible $\iff$ prime |
| Section 2.3 (Spec 5, Theorem 2.4 part 1, fields & $\mathbb{Z}$) & Section 3 (Specs 6–7) | `Papers/arxiv_2404_14920/EuclideanRings.lean` | `IsEuclideanPair`, `IsEuclideanRing`, `IsEuclideanDomain`, principal ideals & identity, `IsEuclideanFPhi`, `IsRingGcd`, `euclideanGcdAlgorithm`, `euclid_theorem`, `euclidean_gcd_alg_correctness` |
| Section 2.3 (Theorem 2.4 part 2) & Section 3 (Specs 8–9) | `Papers/arxiv_2404_14920/EuclideanExamples.lean` | Euclidean domain $\implies$ UFD, `(phiZ, fPhiZ)` on $\mathbb{Z}$, `divRemAppx`, `ziSubring` & `GaussianInt`, `(phiZi, fPhiZi)` on $\mathbb{Z}[i] \subseteq \mathbb{C}$, concrete evaluations |
| Umbrella export | `Papers/arxiv_2404_14920.lean` | Public re-export of all modules |

## Related formalizations

- **Companion Isabelle/AFP/PVS formalization (Thaynara Arielly de Lima, Andréia Borges Avelar, André Luiz Galdino et al.)** ([https://www.isa-afp.org/entries/Quaternions.html](https://www.isa-afp.org/entries/Quaternions.html)) — Original Isabelle/AFP/PVS formalization referenced in arXiv:2404.14920; this Lean 4 package is an independent AI-generated formalization from the paper.
