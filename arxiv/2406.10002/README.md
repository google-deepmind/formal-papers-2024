# Formalization of `arXiv:2406.10002v2` — *An elementary proof of a universal approximation theorem*

Standalone Lean 4 formalization of Chris Monico's *An elementary proof of a universal approximation
theorem* (`arXiv:2406.10002v2`), proving that three-hidden-layer feedforward neural networks
$\mathcal{N}_4$ with a 0-1 squashing activation function $\sigma$ are dense in $C(K, \mathbb{R})$
with respect to the uniform ($\sup$) norm for any compact $K \subset \mathbb{R}^n$, using only
elementary real analysis.

## Source & Attribution

- **Title**: *An elementary proof of a universal approximation theorem*
- **Author(s)**: Chris Monico
- **Copyright**: Copyright © 2024 Chris Monico (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2406.10002> (`arXiv:2406.10002v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Section-to-Lean Correspondence

| Source Location (`arXiv:2406.10002v2`) | Mathematical Content | Lean Declaration(s) |
| :--- | :--- | :--- |
| Section 2 (Notations) | 0-1 squashing function `σ`, standard sigmoid witness, network classes `𝒩_k`, `𝒩_k^σ`, affine closure, continuity, `C(K, ℝ)` embedding | `Papers.arxiv_2406_10002.IsSquashingFunction`, `sigmoid`, `isSquashingFunction_sigmoid`, `NN`, `NNSigmaLayer`, `NN_affine_comb`, `nnSetInCK` (`Definitions.lean`) |
| Section 3, Lemma 3.1 | Separating two distinct real numbers via `σ(s + t x)` with monotone tail bounds | `Papers.arxiv_2406_10002.lemma_ptpt` (`Separation.lean`) |
| Section 3, Lemma 3.2 | Separating a point `x₀ ∈ K \ B` from a closed set `B ⊆ K` using `𝒩_2` | `Papers.arxiv_2406_10002.lemma_ptset` (`Separation.lean`) |
| Section 3, Lemma 3.3 | Separating disjoint closed sets `A, B ⊆ K` using `𝒩_3` (part i) and `𝒩_3^σ` (part ii) | `Papers.arxiv_2406_10002.lemma_setset_i`, `lemma_setset_ii` (`Separation.lean`) |
| Section 3, Theorem 3.4 | Universal approximation in uniform norm and density of `𝒩_4` in `C(K, ℝ)` | `Papers.arxiv_2406_10002.universal_approximation_uniform`, `universal_approximation_CK`, `dense_nn4_CK` (`Theorem.lean`) |
| Non-vacuity witness | Concrete verification for `sigmoid` on `[0, 1]^2` | `Main.lean` |

## Formalization Notes

- **Empty-set base cases**: Empty-set base cases are handled explicitly using the constant zero
  network `0 ∈ 𝒩_k`: in Lemmas 3.2 and 3.3, `B = ∅` and `A = ∅` ensure the finite subcover
  cardinality `N` is strictly positive before dividing by `N`, whereas in Theorem 3.4, `K = ∅`
  ensures `K.Nonempty` so the continuous error attains its maximum (`supErr`) on `K`.
- **Typo in Lemma 3.3 proof**: In the proof of Lemma 3.3(i) in `arXiv:2406.10002v2`, the line
  `σ(s + g_{a_j}(b)) < ε / N` omits the factor `t` from `σ(s + t g_{a_j}(b))`; the formalization
  uses the intended `σ(s + t g_{a_j}(b))`.
- **Verification**: All modules compile `sorry`-free under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
