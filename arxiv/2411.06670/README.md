# A Note on the Macías Topology (`arXiv:2411.06670`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jhixon Macías and Reyes Ortiz, *"A note on the Macías topology"* (`arXiv:2411.06670`, 2025-06-26; source `mtii.tex`).

## Scope & Overview

Every formalizable theorem, proposition, lemma, corollary, and example across Sections 2–5 of `mtii.tex` is formalized and proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on general Golomb/Macías coprime-coset basis infrastructure in `Papers/arxiv_2411_06670/Prerequisites/RingTheory/Ideal/GolombMaciasTopology/CoprimeCosetBasis.lean` and ultraconnected-space infrastructure in `PaperLib/Topology/Connected/Ultraconnected.lean`:

- **Section 2 (`Preliminaries.lean`)**: Construction of the Macías topology on a commutative ring $R$ ($\widetilde{M(R)}$) and on its nonzero elements $R^0$ ($M(R)$), comparison with the Golomb coprime-coset topologies $\widetilde{G(R)}$ and $G(R)$, and all 13 items of Theorem 2.1, including topological semigroup structure, hyperconnectedness (`IrreducibleSpace`), the field indiscreteness criterion, and principal ideal domain properties.
- **Section 3 (`ClosureProperties.lean`)**: Characterization of when $\mathbf{cl}_{\widetilde{M(R)}}(\{x\}) = \langle x \rangle$ (`\ref{th1}`), unit membership in $\sigma_x$ (`\ref{lem}`), singleton closure bounds (`\ref{th2}`), multiplicativity of singleton closures on arbitrary commutative rings (`\ref{cor}`), ultraconnectedness, normality, limit point compactness, pseudocompactness, and path-connectedness of $\widetilde{M(R)}$ and $M(R)$, Gilmer's Jacobson radical $\mathbb{j}(I)$ of an ideal (`\ref{propclausure}` and corollaries), and the characterization of principal ideal domains among unique factorization domains (`\ref{th3}`–`\ref{th5}`, `\ref{corcara}`).
- **Section 4 (`Infinitude.lean`)**: Density of nonzero nonunits $R^\#$ in $M(R)$ when $R^\times$ is not open or $\# R^\times < \# R$ (`\ref{th6}`, `\ref{th7}`, `\ref{lem 1}`), nowhere-density of finite unions (`\ref{lm4}`) and proper ideals (`\ref{lem2}`), topological proofs of the infinitude of maximal ideals (`\ref{pro1}`) and non-associated irreducible elements in Furstenberg domains (`\ref{lemadenso}`, `\ref{pro2}`), and the sharpness witness $\mathbb{Z}_{(2)}$.
- **Section 5 (`Homeomorphisms.lean`)**: Functoriality of $\widetilde{M(R)}$ and $M(R)$ under ring isomorphisms (`\ref{lemaiso1}`, `\ref{thisoI}`), the quotient-range isomorphism corollary, the $(2\;4)$ transposition self-homeomorphism of $M(\mathbb{Z})$ not induced by any ring automorphism, and invariance of unit sets $h(R^\times) = S^\times$ under homeomorphisms.

The open problems posed in `mtii.tex` (`\ref{question1}`, `\ref{pr1}`, `\ref{pr2}`, and the final problem in Section 5) are non-assertive questions and are not formalized as theorems. Five statement discrepancies in Sections 3 and 4 of `mtii.tex` are documented with Lean counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Source section (`mtii.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2411_06670/Preliminaries.lean` | `MaciasSpace`, `NonzeroMaciasSpace`, `GolombRingSpace`, `NonzeroGolombRingSpace`, `comaximalSet`, `nonzeroComaximalSet`, `isTopologicalBasis_maciasBasis`, `isTopologicalBasis_nonzeroMaciasBasis`, `comaximalSet_mul`, `irreducibleSpace_maciasSpace`, `isOpen_golomb_of_isOpen_nonzeroBasis`, `nonzeroMaciasSpace_eq_top_iff_isField`, `closure_singleton_eq_span_of_irreducible_of_pid` |
| Section 3 | `Papers/arxiv_2411_06670/ClosureProperties.lean` | `closure_singleton_eq_span_iff_isClosed`, `mem_comaximalSet_self_iff`, `closure_singleton_bounds_of_nonunit`, `not_isUltraconnectedSpace_nonzeroMaciasSpace_zmod6`, `closure_singleton_mul`, `closure_nonzeroSingleton_mul`, `isUltraconnectedSpace_maciasSpace`, `isUltraconnectedSpace_nonzeroMaciasSpace`, `idealJacobson`, `closure_singleton_eq_idealJacobson`, `radical_span_subset_closure_singleton`, `closure_ideal_eq_idealJacobson`, `compl_comaximalSet_eq_span_of_prime`, `coprimeImpliesComaximal_of_atomic`, `isPrincipalIdealRing_iff_closure_irreducible_of_ufd` |
| Section 4 | `Papers/arxiv_2411_06670/Infinitude.lean` | `dense_nonzeroNonunitsSub_of_not_isOpen_nonzeroUnitSet`, `not_isOpen_nonzeroUnitSet_of_card_units_lt`, `dense_nonzeroNonunitsSub_of_card_units_lt`, `isNowhereDense_biUnion_finset`, `isNowhereDense_ideal`, `isNowhereDense_nonzeroIdeal`, `infinite_maximalIdeals_of_not_isOpen_nonzeroUnitSet`, `infinite_maximalIdeals_of_card_units_lt`, `IsFurstenbergDomain`, `nonzeroNonunitsSub_eq_iUnion_compl_nonzeroComaximalSet`, `infinite_irreducibles_of_not_isOpen_nonzeroUnitSet`, `infinite_irreducibles_of_card_units_lt`, `localizationAtTwo_furstenberg_unique_irreducible` |
| Section 5 | `Papers/arxiv_2411_06670/Homeomorphisms.lean` | `mem_comaximalSet_ringEquiv_iff`, `image_comaximalSet_ringEquiv`, `maciasHomeomorphOfRingEquiv`, `nonzeroMaciasHomeomorphOfRingEquiv`, `maciasHomeomorphQuotientKerRange`, `swapTwoFour`, `swapTwoFour_not_ringEquiv`, `homeomorph_image_unitSet` |
| Umbrella re-export | `Papers/arxiv_2411_06670.lean` | Re-exports all four modules above |

## Formalization Notes

The notes below record five statement discrepancies identified in the compiled LaTeX source `mtii.tex` (`arXiv:2411.06670`, 2025-06-26), together with Lean counterexamples on canonical carriers and the corresponding sharp amended theorems.

### 1. Intersection of singleton closures in $\widetilde{M(\mathbb{Z} \times \mathbb{Z})}$ (Example `\ref{example1}`, `mtii.tex`, lines 155 and 163)

- **Source statement**: For $R = \mathbb{Z} \times \mathbb{Z}$, the paper computes $\mathbf{cl}_{\widetilde{M(R)}}(\{(2,0)\}) = 2\mathbb{Z} \times \{0\}$ and $\mathbf{cl}_{\widetilde{M(R)}}(\{(0,3)\}) = \{0\} \times 3\mathbb{Z}$, and states that their intersection is $\emptyset$ and therefore distinct from $\mathbf{cl}_{\widetilde{M(R)}}(\{(2,0) \cdot (0,3)\}) = \mathbf{cl}_{\widetilde{M(R)}}(\{(0,0)\}) = \{(0,0)\}$.
- **Note**: Because $(0,0)$ lies in both $2\mathbb{Z} \times \{0\}$ and $\{0\} \times 3\mathbb{Z}$, the intersection $(2\mathbb{Z} \times \{0\}) \cap (\{0\} \times 3\mathbb{Z})$ equals $\{(0,0)\}$, not $\emptyset$, and therefore coincides with $\mathbf{cl}_{\widetilde{M(\mathbb{Z} \times \mathbb{Z})}}(\{(2,0) \cdot (0,3)\})$. (In fact, Theorem `\ref{cor}` holds for all $x, y$ in an arbitrary commutative ring, as proved in `closure_singleton_mul`.)
- **Lean formalization (`Papers/arxiv_2411_06670/ClosureProperties.lean`)**:
  - Counterexample: `Papers.arxiv_2411_06670.erratum_example1_disproof`
  - Sharp identity: `Papers.arxiv_2411_06670.example1_prod_closure_inter`

### 2. Closure of a prime element in $\widetilde{M(R)}$ (Third corollary after Proposition `\ref{propclausure}`, `mtii.tex`, line 235)

- **Source statement**: *"If $x$ is prime in $R$, then $\mathbf{cl}_{\widetilde{M(R)}}(\{x\}) = \langle x \rangle$."*
- **Note**: By Proposition `\ref{propclausure}`, $\mathbf{cl}_{\widetilde{M(R)}}(\{x\}) = \mathbb{j}(\langle x \rangle)$ is the intersection of all maximal ideals containing $\langle x \rangle$. When $\langle x \rangle$ is a non-maximal prime ideal, $\mathbb{j}(\langle x \rangle)$ can strictly contain $\langle x \rangle$. For example, in the polynomial ring $R = \mathbb{Z}_{(2)}[X]$ over the localization of $\mathbb{Z}$ at $\langle 2 \rangle$ (an integral domain that is not a field), $X$ is prime, yet every maximal ideal of $\mathbb{Z}_{(2)}[X]$ containing $\langle X \rangle$ corresponds to a maximal ideal of $\mathbb{Z}_{(2)}[X]/\langle X \rangle \cong \mathbb{Z}_{(2)}$ and hence contains $2$; thus $2 \in \mathbf{cl}_{\widetilde{M(R)}}(\{X\}) \setminus \langle X \rangle$.
- **Lean formalization (`Papers/arxiv_2411_06670/ClosureProperties.lean`)**:
  - Counterexample: `Papers.arxiv_2411_06670.erratum_prime_closure_disproof`
  - Adjusted formulation: `Papers.arxiv_2411_06670.closure_singleton_eq_span_of_isMaximal` (equality holds whenever $\langle x \rangle$ is a maximal ideal of $R$).

### 3. Closure of $I^0$ in $M(R)$ for $I = \{0\}$ (Unnumbered proposition on proper ideals, `mtii.tex`, line 239)

- **Source statement**: *"Let $I$ be a proper ideal of $R$. Then $\mathrm{cl}_{\widetilde{M(R)}}(I) = \mathbb{j}(I)$. Similarly, $\mathrm{cl}_{M(R)}(I^0) = \mathbb{j}(I)^0$."*
- **Note**: While $\mathbf{cl}_{\widetilde{M(R)}}(I) = \mathbb{j}(I)$ holds for every proper ideal $I$ (`closure_ideal_eq_idealJacobson`), for the proper zero ideal $I = \{0\}$ one has $\{0\}^0 = \emptyset$ and hence $\mathbf{cl}_{M(R)}(\{0\}^0) = \emptyset$, whereas $\mathbb{j}(\{0\})^0$ is nonempty whenever the Jacobson radical of $R$ is nonzero (for instance, in the discrete valuation ring $R = \mathbb{Z}_{(2)}$, where $2 \in \mathbb{j}(\{0\})^0$).
- **Lean formalization (`Papers/arxiv_2411_06670/ClosureProperties.lean`)**:
  - Counterexample: `Papers.arxiv_2411_06670.erratum_prop_ideal_nonzero_disproof`
  - Adjusted formulation: `Papers.arxiv_2411_06670.closure_nonzeroIdeal_eq_idealJacobson` (equality $\mathbf{cl}_{M(R)}(I^0) = \mathbb{j}(I)^0$ holds for every nonzero proper ideal $I$ of an integral domain $R$).

### 4. Stray negation in the subspace case of Theorem `\ref{th6}` (`mtii.tex`, line 322)

- **Source statement**: *"If the set $R^\times$ is not open in $\widetilde{M(R)}$, then the set $R^\#$ is dense in $\widetilde{M(R)}$. Similarly, $R^\#$ is not dense in $M(R)$."*
- **Note**: The second sentence contains a stray negation: when $R^\times$ is not open in $M(R)$, the set $R^\#$ is dense (not non-dense) in $M(R)$. For $R = \mathbb{Z}$ (an integral domain that is not a field), $\mathbb{Z}^\times = \{\pm 1\}$ is not open in $M(\mathbb{Z})$ and $\mathbb{Z}^\# = \mathbb{Z} \setminus \{0, \pm 1\}$ is dense in $M(\mathbb{Z})$.
- **Lean formalization (`Papers/arxiv_2411_06670/Infinitude.lean`)**:
  - Counterexample: `Papers.arxiv_2411_06670.erratum_th6_disproof`
  - Adjusted formulation: `Papers.arxiv_2411_06670.dense_nonzeroNonunitsSub_of_not_isOpen_nonzeroUnitSet`

### 5. Ambient vs. subspace space in Theorem `\ref{th7}` and Lemma `\ref{lem 1}` (`mtii.tex`, lines 329 and 338)

- **Source statements**:
  - Theorem `\ref{th7}`: *"If $\# R^\times < \# R$, then the set $R^\times$ is not open in $\widetilde{M(R)}$. Similarly, $R^\times$ is not open in $M(R)$."*
  - Lemma `\ref{lem 1}`: *"If $\# R^\times < \# R$, then the set $R^\#$ is dense in $\widetilde{M(R)}$ and in $M(R)$."*
- **Note**: In the ambient space $\widetilde{M(R)}$, the basic open set $\sigma_0 = \{s \in R : \langle 0 \rangle + \langle s \rangle = R\} = R^\times$ is always open (Theorem `\ref{thpropiedades}`, item (10)) and disjoint from $R^\#$, so $R^\#$ is never dense in $\widetilde{M(R)}$. In the proof of Theorem `\ref{th7}` (line 332), the injection $r \mapsto 1 + rk$ into $\sigma_k$ requires $k \in R^0$, where $\sigma_k^0$ is a basic open set of $M(R)$, whereas for $k = 0$ the open set $\sigma_0 = R^\times$ can have strictly smaller cardinality than $R$. For $R = \mathbb{Z}$, $\#\mathbb{Z}^\times = 2 < \aleph_0 = \#\mathbb{Z}$, yet $\mathbb{Z}^\times$ is open in $\widetilde{M(\mathbb{Z})}$ and $\mathbb{Z}^\#$ is not dense in $\widetilde{M(\mathbb{Z})}$. Both conclusions hold in the subspace $M(R)$ under the paper's standing assumption that $R$ is an integral domain that is not a field.
- **Lean formalization (`Papers/arxiv_2411_06670/Infinitude.lean`)**:
  - Counterexample: `Papers.arxiv_2411_06670.erratum_th7_ambient_disproof`
  - Adjusted formulations: `Papers.arxiv_2411_06670.not_isOpen_nonzeroUnitSet_of_card_units_lt` and `Papers.arxiv_2411_06670.dense_nonzeroNonunitsSub_of_card_units_lt`

## Source & Attribution

- **Title**: *A note on the Macías topology*
- **Authors**: Jhixon Macías, Reyes Ortiz
- **Source**: [https://arxiv.org/abs/2411.06670](https://arxiv.org/abs/2411.06670) (`arXiv:2411.06670v2`, 2025-06-26; source file `mtii.tex`)
- **Copyright**: Copyright © 2025 Jhixon Macías, Reyes Ortiz (retained under license).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/); full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of warranties**: In accordance with Section 5 of `CC BY 4.0` ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the original work and this adaptation are provided as-is without warranties of any kind.
- **Adaptation notice**: `Papers/arxiv_2411_06670.lean`, `Papers/arxiv_2411_06670/*.lean`, and `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-endorsement**: No endorsement of this formalization by Jhixon Macías, Reyes Ortiz, or the licensor is implied.
