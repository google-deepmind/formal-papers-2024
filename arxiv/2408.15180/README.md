# Formalizing Mason--Stothers Theorem and its Corollaries in Lean 4

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Two minor compiled-source points in `arXiv:2408.15180v2` require qualification in characteristic
$p > 0$; each is accompanied below by a compiling Lean 4 counterexample on genuine polynomial or
function-field carriers and the corresponding sharp amended statement (all proved under standard
Lean axioms).

### 1. Positive-characteristic example for Theorem 5 (`63davenport.tex`, Section 6.3.1, line 19)

- **Compiled source (`arXiv:2408.15180v2`)**: Immediately after Theorem 5, the paper remarks that characteristic zero is needed
  and cites $(a, b, c) = (t^{p+1}, -t(1 + t)^p, t)$ as a counterexample whenever
  $\mathrm{char}\,k = p > 0$.
- **Note**: For every odd prime $p \ge 3$, this triple indeed violates the strict inequality
  since $\max\{\deg(a), \deg(b), \deg(c)\} = p + 1 \ge 4 = \deg(\mathrm{rad}(a)) +
  \deg(\mathrm{rad}(b)) + \deg(c)$. At $p = 2$, however, $\max\{\deg(a), \deg(b), \deg(c)\} = 3
  < 4 = \deg(\mathrm{rad}(a)) + \deg(\mathrm{rad}(b)) + \deg(c)$, so the triple $(t^3, -t(1+t)^2,
  t)$ still satisfies the Theorem 5 inequality.
- **Lean verification**:
  - `Papers.arxiv_2408_15180.abc'_char_p_counterexample` (`Corollaries.lean`) verifies the exact
    degrees for every prime $p$ and proves violation of the Theorem 5 inequality for every odd
    prime $p \ge 3$.
  - `Papers.arxiv_2408_15180.abc'_char2_claimed_example_satisfies_bound` (`Corollaries.lean`)
    verifies that in characteristic $2$ the triple $(t^3, -t(1 + t)^2, t)$ satisfies
    $\max\{\deg(a), \deg(b), \deg(c)\} + 1 \le \deg(\mathrm{rad}(a)) + \deg(\mathrm{rad}(b)) +
    \deg(c)$.
- **Amended all-primes counterexample**:
  - `Papers.arxiv_2408_15180.abc'_char_p_counterexample_all_primes` (`Corollaries.lean`) shows
    that the non-coprime triple $(t^{p^2 + 1}, -t(1 + t)^{p^2}, t)$ violates the Theorem 5
    inequality for every prime $p \ge 2$ (including $p = 2$), since
    $\max\{\deg(a), \deg(b), \deg(c)\} = p^2 + 1 \ge 5 > 4 = \deg(\mathrm{rad}(a)) +
    \deg(\mathrm{rad}(b)) + \deg(c)$.

### 2. Omitted characteristic-zero / separability hypothesis in Mason's theorem (`8futureworks.tex`, Section 8, lines 15--22)

- **Compiled source (`arXiv:2408.15180v2`)**: In Section 8, the quoted Theorem
  (Mason) states that for an algebraically closed field $k$, a smooth projective curve $C / k$ of
  genus $g$, elements $a, b \in k(C)$ with $a + b = 1$, and a finite set $S \subset C(k)$
  containing all zeros and poles of $a$ and $b$, either $a, b \in k^\times$ or
  $\max\{\deg(a), \deg(b)\} \le 2g - 2 + |S|$. (The reference to zeros and poles of $a$ and $b$
  implicitly takes $a, b \in k(C)^\times$.)
- **Note**: As stated without a characteristic-zero (or separability $da \neq 0$) hypothesis,
  the conclusion fails in positive characteristic even when $k$ is algebraically closed and
  $C = \mathbb{P}^1$ ($g = 0$). Over $k = \overline{\mathbb{F}_p}$ and $F = k(t)$, the units
  $a = -t^p$ and $b = 1 + t^p = (1 + t)^p$ satisfy $a + b = 1$ with $a, b \notin k$ and support
  $S = \{P_0, P_{-1}, P_\infty\}$ of cardinality $|S| = 3$, yet
  $\max\{\deg(a), \deg(b)\} = p > 1 = 2g - 2 + |S|$. (Mason's original theorem [mason83] and
  Silverman's proof [silverman84] assume $\mathrm{char}(k) = 0$.)
- **Lean counterexample**:
  - `Papers.arxiv_2408_15180.mason_function_field_char_p_counterexample` (`FunctionField.lean`)
    constructs this counterexample on $k = \overline{\mathbb{F}_p}$ (`AlgebraicClosure (ZMod p)`)
    and $F = \mathrm{RatFunc}\,k$ for every prime $p$.
- **Amended statements**:
  - `Papers.arxiv_2408_15180.mason_function_field_algClosed_charZero` and
    `Papers.arxiv_2408_15180.mason_function_field_charZero` (`FunctionField.lean`) prove Mason's
    theorem under `[CharZero k]` (matching the $|S|$ form when `[IsAlgClosed k]` and the weighted
    $\sum_{P \in S} \deg(P)$ form over any exact constant field of characteristic zero).
  - `Papers.arxiv_2408_15180.mason_function_field_algClosed` and
    `Papers.arxiv_2408_15180.mason_function_field_perfectField` (`FunctionField.lean`) prove the
    sharp arbitrary-characteristic repair over any algebraically closed (or perfect) field $k$,
    replacing $a, b \in k^\times$ with $da = 0$ in $\Omega^1_{F/k}$.

## Source & Attribution

- **Title**: *Formalizing Mason-Stothers Theorem and its Corollaries in Lean 4*
- **Author(s)**: Jineon Baek, Seewoo Lee
- **Copyright**: Copyright © 2025 Jineon Baek, Seewoo Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.15180 (`arXiv:2408.15180v2`); arXiv cs.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory provides a complete, self-contained Lean 4 formalization of Jineon Baek and Seewoo
Lee, *Formalizing Mason--Stothers Theorem and its Corollaries in Lean 4* (`arXiv:2408.15180v2`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, lemmas, theorems, corollaries, counterexamples, amended statements, and
comparison results across Sections 1 through 8 and the Appendix are formalized inside
`namespace Papers.arxiv_2408_15180` on canonical `Polynomial`, `Polynomial.wronskian`,
`UniqueFactorizationMonoid.radical`, `EuclideanDomain.divRadical`, `RatFunc`,
`FermatLastTheoremWith'`, and `TauCeti` (`AbcConjecture`, `IsFunctionField`, `Place`, `genus`,
`Divisor.globalHeight`) carriers:

1. **The $abc$ Conjecture and Preliminaries on Wronskians and Radicals** (Sections 1, 3, 4, 7.2;
   `Preliminaries.lean`):
   - Equivalence between the canonical `TauCeti.AbcConjecture` proposition and the finiteness of
     pairwise coprime positive integer triples $(a, b, c)$ with $a + b = c$ and
     $c > \mathrm{rad}(a b c)^{1 + \varepsilon}$ (`abcConjecture_iff_forall_finite`).
   - Direct proofs for the polynomial Wronskian $W(a, b) = a b' - a' b$: degree bounds
     $\deg W(a, b) < \deg a + \deg b$ (`WithBot ℕ` and `ℕ`), the alternating bilinear identity
     $B(a, b) = B(b, c)$ for $a + b + c = 0$, the cyclic identity
     $W(a, b) = W(b, c) = W(c, a)$, and the coprime vanishing criterion
     $W(a, b) = 0 \iff a' = 0 \wedge b' = 0$.
   - Prime factors and radical in unique factorization monoids (`UniqueFactorizationMonoid.radical`),
     characterization of prime factors of $f \in k[X]$ as monic irreducible divisors, monicity of
     $\mathrm{rad}(f)$, $\mathrm{rad}(c) = 1$ for every constant $c \in k$,
     $\mathrm{rad}(a^n) = \mathrm{rad}(a)$, $\mathrm{rad}(a) \mid a$, coprime multiplicativity
     $\mathrm{rad}(a b) = \mathrm{rad}(a)\mathrm{rad}(b)$, $\mathrm{rad}(-a) = \mathrm{rad}(a)$,
     prime divisibility equivalence $p \mid \mathrm{rad}(a) \iff p \mid a$, unit equivalence
     $\mathrm{IsUnit}(\mathrm{rad}(a)) \iff \mathrm{IsUnit}(a)$, and degree positivity equivalence
     $\deg(\mathrm{rad}(a)) = 0 \iff \deg(a) = 0$ and $\deg(\mathrm{rad}(a)) \ge 1$ for
     $\deg(a) \ge 1$.
   - Division by the radical `EuclideanDomain.divRadical`, direct coprime-induction proof of
     $a / \mathrm{rad}(a) \mid a'$, Wronskian divisibility
     $a / \mathrm{rad}(a) \mid W(a, b)$ and $a b c / \mathrm{rad}(a b c) \mid W(a, b)$, and
     Wagemaker's gcd-degree bound $\deg(a) \le \deg(\gcd(a, a')) + \deg(\mathrm{rad}(a))$.
2. **The Mason--Stothers Theorem, Fermat--Catalan, and Polynomial FLT** (Sections 1, 2, 5, 6.1,
   7.1, Appendix; `MasonStothers.lean`):
   - Direct proof of the Mason--Stothers theorem over an arbitrary field $k$ (`abc_subcall`, `abc`,
     `mason_stothers`, `mason_stothers_degree`), applying
     `abc_subcall` three times cyclically after proving $a b c / \mathrm{rad}(a b c) \mid W(a, b)$.
   - Characteristic-zero and prime-characteristic characterizations of $f' = 0$
     (`derivative_eq_zero_iff_natDegree_eq_zero`, `derivative_eq_zero_iff_exists_expand`) and the
     positive-characteristic counterexample $(a, b, c) = (-1, -t^p, 1 + t^p) = (-1, -t^p, (1 + t)^p)$
     (`mason_stothers_char_p_counterexample`).
   - Direct two-stage proof of the Fermat--Catalan theorem for polynomials (`flt_catalan_deriv`
     from `abc` → `flt_catalan_aux` by infinite descent → `flt_catalan` →
     `flt_catalan_of_inv_add_le_one`) and Fermat's Last Theorem for
     polynomials (`flt`, `fermatLastTheoremWith'_polynomial`), together with
     zero-sum pairwise coprimality and three-way unit-gcd equivalences
     (`isCoprime_pair_iff_of_add_add_eq_zero`,
     `isUnit_gcd_gcd_iff_pairwise_isCoprime_of_add_add_eq_zero`), Eberl's derivative formulation
     `eberl_fermat_poly`, and the unconditional characteristic-divisibility disjunction
     `flt_char_dvd_or_natDegree_eq_zero`.
3. **Non-Parametrizability of $y^2 = x^3 + 1$ and Davenport's Theorem** (Sections 2, 6.2, 6.3;
   `Corollaries.lean`):
   - Coprime power association in unique factorization monoids (`associated_pow_pow_coprime_of_ufd`,
     `associated_pow_pow_coprime_iff`, `associated_pow_pow_coprime_equiv`).
   - Non-parametrizability of the elliptic curve $y^2 = x^3 + 1$ by non-constant rational functions
     $x, y \in k(t)$ when $\mathrm{char}(k) \nmid 6$ (equivalently $\mathrm{char}(k) \neq 2, 3$:
     `not_ringChar_dvd_six_iff`, `IsConst`, `no_parametrization_y2_x3_1`,
     plus the intended-domain witness `no_parametrization_y2_x3_1_rat_witness`).
   - Stothers' non-coprime characteristic-zero variant of Mason--Stothers (`abc'_char0`), analysis of the characteristic-$p$ example
     $(t^{p+1}, -t(1 + t)^p, t)$ (`abc'_char_p_counterexample`,
     `abc'_char2_claimed_example_satisfies_bound`), and the repaired all-primes counterexample
     $(t^{p^2 + 1}, -t(1 + t)^{p^2}, t)$ (`abc'_char_p_counterexample_all_primes`; see
     `## Formalization Notes`, Item 1).
   - Davenport's theorem in characteristic zero (`davenport`, `davenport_rat_ineq`), the arbitrary-characteristic coprime variant `davenport'`, the
     characteristic-$2$ counterexample $(t^4, t^6 + t)$ (`davenport_zmod2_counterexample`), and
     the sharpness witness $(t^2 + 2, t^3 + 3t) \in \mathbb{Q}[t]^2$ attaining equality
     $\deg(a) + 2 = 4 = 2 \deg(a^3 - b^2)$ (`davenport_rat_sharpness_witness`).
4. **Mason's Theorem for Algebraic Function Fields and $\mathbb{P}^1$ Reduction** (Section 8;
   `FunctionField.lean`):
   - Positive-characteristic counterexample to the stated Section 8 theorem over
     $k = \overline{\mathbb{F}_p}$ and $F = k(t)$ (`mason_function_field_char_p_counterexample`;
     see `## Formalization Notes`, Item 2).
   - Repaired Mason's $S$-unit height theorem in characteristic zero
     (`mason_function_field_algClosed_charZero`, `mason_function_field_charZero`) and in arbitrary
     characteristic over perfect / algebraically closed fields (`mason_function_field_perfectField`,
     `mason_function_field_algClosed`).
   - The $C = \mathbb{P}^1$ reduction (`mason_function_field_p1_reduction`) and intended-domain
     sharpness witness over $\overline{\mathbb{Q}}(t)$
     (`mason_function_field_algClosed_charZero_nonvacuous`).

## Section-to-Module Mapping

| Paper Section | LaTeX File / Labels | Lean Module | Main Declarations |
|:--- |:--- |:--- |:--- |
| §1 Introduction | `1introduction.tex` (Conjecture 1) | `Preliminaries`, `MasonStothers` | `abcConjecture_iff_forall_finite`, `mem_primeFactors_iff_monic_irreducible_dvd`, `monic_radical`, `mason_stothers`, `abc` |
| §2 Statements of the Theorem and its Corollaries | `2statement-informal.tex` | `MasonStothers`, `Corollaries` | `derivative_eq_zero_iff_natDegree_eq_zero`, `derivative_eq_zero_iff_exists_expand`, `mason_stothers_char_p_counterexample`, `flt_catalan_of_inv_add_le_one`, `flt`, `no_parametrization_y2_x3_1`, `davenport`, `davenport_rat_ineq` |
| §3 Mathematical Proof of Mason--Stothers | `3mason-stothers-proof-informal.tex` (`\label{def:wronskian}`, Lemma 2) | `Preliminaries` | `wronskian_def`, `wronskian_eq_of_add_add_eq_zero`, `divRadical_dvd_derivative`, `divRadical_dvd_wronskian_left`, `divRadical_dvd_wronskian_right`, `divRadical_mul_dvd_wronskian` |
| §4 Basic Definitions | `4prelims.tex` | `Preliminaries` | `wronskian_degree_lt_add`, `wronskian_natDegree_lt_add`, `eq_of_add_add_eq_zero`, `primeFactors_def`, `radical_def`, `radical_C`, `radical_pow`, `radical_dvd_self`, `radical_mul`, `radical_neg`, `prime_dvd_radical_iff`, `radical_isUnit_iff`, `natDegree_radical_eq_zero_iff`, `one_le_natDegree_radical`, `divRadical_def`, `eq_divRadical`, `mul_radical_divRadical`, `divRadical_dvd_derivative` |
| §5 Formalization of Mason--Stothers | `5mason-stothers-formal.tex` | `MasonStothers` | `max₃`, `abc_subcall`, `abc`, `mason_stothers`, `mason_stothers_degree` |
| §6.1 Fermat--Catalan Conjecture for Polynomials | `61fermat-catalan.tex` | `MasonStothers` | `flt_catalan_deriv`, `flt_catalan_aux`, `flt_catalan`, `flt` |
| §6.2 Non-parametrizability of $y^2 = x^3 + 1$ | `62elliptic.tex` | `Corollaries` | `IsConst`, `not_ringChar_dvd_six_iff`, `no_parametrization_y2_x3_1`, `associated_pow_pow_coprime_iff`, `associated_pow_pow_coprime_of_ufd` |
| §6.3 Davenport's Theorem | `63davenport.tex` | `Corollaries` | `abc'_char0`, `abc'_char_p_counterexample`, `abc'_char2_claimed_example_satisfies_bound`, `abc'_char_p_counterexample_all_primes`, `davenport`, `davenport'`, `davenport_zmod2_counterexample`, `davenport_rat_sharpness_witness` |
| §7 Comparison with Previous Works | `7comparison.tex` | `Preliminaries`, `MasonStothers` | `isCoprime_pair_iff_of_add_add_eq_zero`, `isUnit_gcd_gcd_iff_pairwise_isCoprime_of_add_add_eq_zero`, `eberl_fermat_poly`, `flt_char_dvd_or_natDegree_eq_zero`, `natDegree_le_natDegree_gcd_derivative_add_natDegree_radical` |
| §8 Future Works | `8futureworks.tex` | `FunctionField` | `mason_function_field_algClosed_charZero`, `mason_function_field_charZero`, `mason_function_field_algClosed`, `mason_function_field_perfectField`, `mason_function_field_char_p_counterexample`, `mason_function_field_p1_reduction` |
| Appendix | `appendix.tex` | `MasonStothers` | `fermatLastTheoremWith'_polynomial` |

## Related formalizations

- **Companion Lean/Rocq/Coq formalization (Jineon Baek, Seewoo Lee)** ([https://github.com/seewoo5/lean-poly-abc](https://github.com/seewoo5/lean-poly-abc)) — Original Lean/Rocq/Coq formalization referenced in arXiv:2408.15180; this Lean 4 package is an independent AI-generated formalization from the paper.
