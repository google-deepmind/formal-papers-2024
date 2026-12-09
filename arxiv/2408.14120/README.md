# Kernels of Paired Operators and Their Adjoints (`arXiv:2408.14120v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of M. Cristina Câmara and Jonathan R. Partington, *Kernels of paired operators and their adjoints* (`arXiv:2408.14120v2`, submitted 2024-08-26).

## Formalization Notes

The Lean 4 formalization of Câmara and Partington (*Kernels of paired operators and their adjoints*, `arXiv:2408.14120v2`, `main.tex`) identifies the following statement discrepancies in the source preprint under its standing assumptions (`(1.12)`, `main.tex:191-193`), each accompanied by a verified counterexample in Lean and a sharpened or repaired formal theorem.

1. **Proposition 2.9 (i) (Section 2, `main.tex:350-354`) — regularity hypothesis placed on $(\tilde a, \tilde b)$ instead of $(a, b)$.**
   The printed statement asks for $\tilde a \in \overline{H^\infty} + \mathcal{C}$ and $\tilde b \in H^\infty + \mathcal{C}$ (respectively $+\mathcal{R}$) and concludes that $\Sigma_{a,b}\Sigma_{\tilde a,\tilde b} - \Sigma_{a\tilde a, b\tilde b}$ is compact (respectively finite rank). However, by Proposition 2.6 (ii), $\Sigma_{a,b}\Sigma_{\tilde a,\tilde b} - \Sigma_{a\tilde a, b\tilde b} = (P^- b P^+ - P^+ a P^-)(\tilde a - \tilde b)I$, whose compactness and finite-rank properties depend on $a \in \overline{H^\infty} + \mathcal{C}$ (resp. $+\mathcal{R}$) and $b \in H^\infty + \mathcal{C}$ (resp. $+\mathcal{R}$), not on $(\tilde a, \tilde b)$.
   - *Counterexample*: `Papers.arxiv_2408_14120.errata_prop_2_9_counterexample` (`Commutators.lean`) constructs nondegenerate pairs $(a, b) = (2, \overline{\mathrm{atomicSingularInner}\,1})$ and $(\tilde a, \tilde b) = (1, 2)$ with $\tilde a \in \overline{H^\infty}$, $\tilde b \in H^\infty$, for which $\Sigma_{a,b}\Sigma_{\tilde a,\tilde b} - \Sigma_{a\tilde a, b\tilde b}$ is not compact.
   - *Amended theorem*: `Papers.arxiv_2408_14120.isCompactOperator_transposedPairedOp_comp_sub_transposedPairedOp_mul` and `hasFiniteRange_transposedPairedOp_comp_sub_transposedPairedOp_mul` (`Commutators.lean`).

2. **Proposition 2.10 (Section 2, `main.tex:365-378`) — omitted constant-multiple case under standing assumption `(1.12)`.**
   Because the standing assumption `(1.12)` allows one symbol pair to satisfy $a = b$ (producing a multiplication operator $S_{\eta,\eta} = M_\eta$), $[S_{a,b}, S_{\tilde a,\tilde b}] = 0$ also holds when one pair is nondegenerate and the other equals a constant multiple of the identity ($a = b \in \mathbb{C}\cdot 1$ or $\tilde a = \tilde b \in \mathbb{C}\cdot 1$). This fourth branch is omitted from the printed equivalence (2.5)–(2.7).
   - *Counterexample*: `Papers.arxiv_2408_14120.errata_prop_2_10_counterexample` (`Commutators.lean`) takes the standing pairs $(a, b) = (\bar z, z)$ and $(\tilde a, \tilde b) = (1, 1)$, where $S_{a,b}$ and $S_{\tilde a,\tilde b} = I$ commute while all three listed conditions fail.
   - *Amended theorem*: `Papers.arxiv_2408_14120.commute_pairedOp_iff_of_isStandingPair` and `commute_transposedPairedOp_iff_of_isStandingPair` (`Commutators.lean`), while `commute_pairedOp_iff_of_isNondegeneratePair` confirms the three-way classification when both pairs are nondegenerate (`Gu (2012), Thm. 4.1`).

3. **Equation (2.8) (Section 2, `main.tex:380-385`) — missing outer conjugation on $(\bar z \overline{f_-})(0)$.**
   The first identity prints $[S_{a,b}, M_z](f) = (a - b)(\bar z \overline{f_-})(0)$. Since $\overline{f_-} = \sum_{n \ge 1} \overline{\widehat{f_-}(-n)}\, z^n$, the Taylor constant term $(\bar z \overline{f_-})(0)$ is $\overline{\widehat{f_-}(-1)}$, whereas $P^+(z f_-) = \widehat{f_-}(-1) \cdot 1$; hence the scalar coefficient requires an outer complex conjugate, $\overline{(\bar z \overline{f_-})(0)}$.
   - *Counterexample*: `Papers.arxiv_2408_14120.errata_eq_2_9_conj_counterexample` (`IntertwiningKernels.lean`) verifies that the un-conjugated expression differs on $(a, b) = (z, 1)$ and $f = i e_{-1}$.
   - *Amended theorem*: `Papers.arxiv_2408_14120.pairedOp_commutator_fourierLp_one_apply` (`IntertwiningKernels.lean`).

4. **Theorem 3.3 (Section 3, `main.tex:586-597`) — omitted analytic/coanalytic and a.e.-nonvanishing hypotheses.**
   The printed statement claims that every $\phi \in L^2(\mathbb{T}) \setminus \{0\}$ belongs to a unique paired kernel $\ker S_{a,b}$ under standing assumption `(1.12)`. Two necessary conditions are omitted:
   1. *Hardy / coanalytic obstruction*: if $\phi \in H^2_+ \setminus \{0\}$ (or $H^2_- \setminus \{0\}$), then $\phi_- = 0$ (or $\phi_+ = 0$), so $\phi$ belongs to no $\ker S_{a,b}$ with $a \ne 0$ a.e. and $b \ne 0$ a.e. (`Papers.arxiv_2408_14120.errata_thm_3_3_analytic_counterexample`, using $\phi = e_0$, `PairedKernels.lean`).
   2. *Vanishing-set obstruction under `(1.12)`*: even for $\phi \notin H^2_+ \cup H^2_-$, if $\phi = 0$ on a set of positive measure, then $a \phi_+ + b \phi_- = 0$ with $\phi_- = -\phi_+$ off the zero set forces $(a - b)\phi_+ = 0$ on that positive-measure set, contradicting $(1.12)$ since $\phi_+ \ne 0$ a.e. (`Papers.arxiv_2408_14120.errata_thm_3_3_vanishing_set_counterexample`, using the half-arc indicator $\mathbf{1}_{[0, 1/2)}$, `PairedKernels.lean`).
   - *Amended theorem*: `Papers.arxiv_2408_14120.existsUnique_standingPairedKer_iff` (sharp iff: $\phi \notin H^2_+$, $\phi \notin H^2_-$, and $\phi \ne 0$ a.e. on $\mathbb{T}$) and `existsUnique_pairedKer_of_not_mem_hardy_or_orthogonal` (`PairedKernels.lean`).

5. **Corollary 4.3 (Section 4, `main.tex:746-753`) — typographic $\ker S_{a,b}$ instead of $\ker \Sigma_{a,b}$.**
   The literal statement writes $\ker S_{a,b} = K_\theta$ for $a \in \overline{H^\infty}$ ($a \ne 0$) and $b \in H^\infty$ outer, where $\theta$ is the inner factor of $\bar a$. Equation (4.8) immediately below clarifies that the intended operator is $\Sigma_{a,b}$, and indeed $\ker S_{a,b}$ need not lie in $H^2_+$.
   - *Counterexample*: `Papers.arxiv_2408_14120.errata_cor_4_3_counterexample` (`TransposedKernels.lean`) exhibits $(a, b) = (\bar z, 1)$ with $1 - \bar z \in \ker S_{a,b} \setminus H^2_+$, so $\ker S_{a,b} \ne K_z$.
   - *Amended theorem*: `Papers.arxiv_2408_14120.ker_transposedPairedOp_eq_orthogonal_range_toeplitz_of_coanalytic` and `ker_transposedPairedOp_star_one_eq_orthogonal_range_toeplitz` (`TransposedKernels.lean`).

6. **Proposition 4.6 (Section 4, `main.tex:785-789`) — omitted $\ker \Sigma_{a,b} \ne \{0\}$ hypothesis in the forward direction.**
   The printed equivalence $\ker \Sigma_{a,b} \subseteq H^2_+ \iff \exists \psi^o_+ \in H^2_+ \text{ outer},\; \psi^o_+/b \in H^2_+$ invokes Lemma 4.5 in the forward proof (`main.tex:801`), which requires $\ker \Sigma_{a,b} \ne \{0\}$. When $\ker \Sigma_{a,b} = \{0\}$, the left-hand side holds vacuously even if $1/b$ has an inner denominator.
   - *Counterexample*: `Papers.arxiv_2408_14120.errata_prop_4_6_counterexample` (`TransposedKernels.lean`) shows that for the nondegenerate standing pair $(a, b) = (z^2, z)$, $\ker \Sigma_{a,b} = \{0\} \subseteq H^2_+$, yet no outer $\psi^o_+ \in H^2_+$ satisfies $\psi^o_+ / z \in H^2_+$.
   - *Amended theorem*: `Papers.arxiv_2408_14120.ker_transposedPairedOp_le_hardySubmodule_iff` (assuming $\ker \Sigma_{a,b} \ne \{0\}$) and `ker_transposedPairedOp_le_hardySubmodule_iff_bot_or` (`TransposedKernels.lean`).

7. **Corollary 5.6 (Section 5, `main.tex:1051-1054`) — minimal defect $0$ rather than $1$ when the kernel is trivial or $a = b$.**
   By Definition 5.3 (`main.tex:1017-1025`), "almost invariant with defect $m$" means that $m$ is the *minimal* dimension of a finite-dimensional complement $\mathcal{F}$ satisfying $X \mathcal{M} \subseteq \mathcal{M} \oplus \mathcal{F}$. Corollary 5.6 states that $\ker S_{a,b}$ and $\ker \Sigma_{a,b}$ are almost invariant for $M_z$ and $M_{\bar z}$ with defect $1$; unconditionally the minimal defect is $\le 1$, and exact defect $1$ requires $\ker \ne \{0\}$ (as well as $a \ne b$).
   - *Counterexample*: `Papers.arxiv_2408_14120.errata_cor_5_6_counterexample` (`Invariance.lean`) shows that for the nondegenerate standing pair $(a, b) = (z, 1)$, $\ker S_{a,b} = \ker \Sigma_{a,b} = \{0\}$, so all four minimal defects equal $0$, not $1$.
   - *Amended theorem*: `Papers.arxiv_2408_14120.ker_pairedOp_almostInvariantWithDefect_le_one_fourierLp_one` (and its three companions for defect $\le 1$) and `ker_pairedOp_almostInvariantWithDefect_one_fourierLp_one_of_isNondegeneratePair` (exact defect $1$ when $a \ne b$ and $\ker \ne \{0\}$) (`Invariance.lean`).

## Source & Attribution

- **Title**: *Kernels of paired operators and their adjoints*
- **Author(s)**: M. Cristina Câmara, Jonathan R. Partington
- **Copyright**: Copyright © 2024 M. Cristina Câmara, Jonathan R. Partington (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.14120 (`arXiv:2408.14120v2`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, theorem, proposition, lemma, and corollary in Sections 1–5 of `main.tex` (`arXiv:2408.14120v2`, 1,419 compiled lines) is proved in Lean 4 with zero `sorry`s and verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); no external `megatheorem`s or open-conjecture hypotheses are used.
- Seven statement discrepancies observed in `arXiv:2408.14120v2` under the paper's standing assumptions are documented with explicit counterexamples and proved in sharpened/amended form; see `## Formalization Notes`.

## Architecture

### Reusable Library Foundations

Built atop Mathlib's `Lp`, Fourier, and inner-product space libraries together with TauCeti's Hardy space, Toeplitz/Hankel operator, and inner-outer factorization modules:

- [`PaperLib/Analysis/Complex/HardySpace/RationalHankel.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/HardySpace/RationalHankel.lean): dual Toeplitz/Hankel operators $\tilde{T}_a, \tilde{H}_a$, circle rational subalgebra $\mathcal{R}$, and Hartman/Kronecker compactness and finite-rank characterizations for $H_\eta$ and $\tilde{H}_\eta$ on $H^\infty + C(\mathbb{T})$, $H^\infty + \mathcal{R}$, and their conjugate symbol spaces ($\overline{a} \in H^\infty + C(\mathbb{T})$ or $H^\infty + \mathcal{R}$).
- [`PaperLib/Analysis/Complex/HardySpace/OuterQuotient.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/HardySpace/OuterQuotient.lean): coanalytic multiplier subalgebra $\overline{H^\infty}$, coanalytic conjugate flip, outer multipliers, coanalytic inner/outer predicates, Smirnoff $H^\infty$-quotient representation for reciprocals of $H^2_+$ outer functions, and inner-outer factorization on the Hardy space.
- [`Papers/arxiv_2408_14120/Prerequisites/Analysis/InvariantSubspace/NearInvariance.lean`](Papers/arxiv_2408_14120/Prerequisites/Analysis/InvariantSubspace/NearInvariance.lean): almost invariance (with defect $m$), near invariance w.r.t. a closed subspace $\mathcal{N}$, $\mathcal{N}$-stability, near backward-shift invariance, near multiplier invariance, and the Hilbert-space finite-rank commutator defect bound.

### Paper Modules (`namespace Papers.arxiv_2408_14120`)

| Module | Source Section | Content |
|:--- |:--- |:--- |
| [`Papers/arxiv_2408_14120.lean`](Papers/arxiv_2408_14120/) | Sections 1–5 | Root module re-exporting all nine paper leaves |
| [`Defs.lean`](Papers/arxiv_2408_14120/Defs.lean) | Section 1 | $S_{a,b}$, $\Sigma_{a,b}$, $S_{\mathbb{T}}$, standing & nondegenerate pairs, quotient Toeplitz $\ker T_{a/b}$, boundary evaluations at $0$ and $\infty$ |
| [`DilationAndBezout.lean`](Papers/arxiv_2408_14120/DilationAndBezout.lean) | Sections 1–2, 4 | Abstract paired operator factorizations, Toeplitz/dual-Toeplitz dilations, adjoints, invertible equivalences, map $\mathcal{J} : \ker \Sigma_{a,b} \to \ker S_{a,b}$ (Prop 2.15), outer witness lemma (Lem 4.5) |
| [`NormsAndProducts.lean`](Papers/arxiv_2408_14120/NormsAndProducts.lean) | Section 2 | Optimal norm bounds (Thm 2.1, Cor 2.2), compactness criterion (Prop 2.3), Gu's product theorem & zero-product criterion (Prop 2.4, Cor 2.5, Prop 2.6), self-adjointness (Prop 2.14) |
| [`Commutators.lean`](Papers/arxiv_2408_14120/Commutators.lean) | Section 2 | Commutator identities (Prop 2.7), compactness/finite-rank criteria (Props 2.8–2.9), Gu's commutant theorem (Prop 2.10), multiplication-commutant corollary (Cor 2.11), and formalization notes counterexamples |
| [`IntertwiningKernels.lean`](Papers/arxiv_2408_14120/IntertwiningKernels.lean) | Section 2 | Rank-one shift commutators $[S_{a,b}, M_z]$, $[S_{a,b}, M_{\bar z}]$, $[\Sigma_{a,b}, M_z]$, $[\Sigma_{a,b}, M_{\bar z}]$ (Eqs (2.8)–(2.9) and conjugation counterexample), intertwining kernels (Props 2.12–2.13) |
| [`PairedKernels.lean`](Papers/arxiv_2408_14120/PairedKernels.lean) | Section 3 | Quotient Toeplitz isomorphism, trivial Hardy intersections & scaling invariance (Prop 3.1, Eq (3.6)), uniqueness (Prop 3.2, Cors 3.4–3.5), Smirnoff theorem (Thm 3.3 & counterexamples), nontriviality (Prop 3.6), Coburn's lemma & dichotomies (Thms 3.7–3.8) |
| [`TransposedKernels.lean`](Papers/arxiv_2408_14120/TransposedKernels.lean) | Section 4 | Division/quotient Toeplitz characterizations (Prop 4.1), outer-multiplier Toeplitz realization (Prop 4.2), model spaces $K_\theta$ (Cor 4.3 & counterexample), Hardy intersections & containment (Props 4.4, 4.6, 4.7, counterexample, Eq (4.9)) |
| [`TransposedClassification.lean`](Papers/arxiv_2408_14120/TransposedClassification.lean) | Section 4 | Nonvanishing on positive-measure sets (Prop 4.8), inclusion/equality/multiplier perturbation classification (Prop 4.9), nontriviality (Prop 4.10), strict paired-vs-transposed contrast (Rem 4.11), non-coverage of $L^2(\mathbb{T})$ (Prop 4.12), Coburn dichotomy (Prop 4.13) |
| [`Invariance.lean`](Papers/arxiv_2408_14120/Invariance.lean) | Section 5 | Invariant subspaces & model spaces (Prop 5.1, Cor 5.2), almost/near invariance and $\mathcal{N}$-stability bridges (Defs 5.3, 5.7–5.11), commutator defect bounds & shift defect $1$ (Props 5.4–5.5, Cor 5.6 & counterexample), Hankel-kernel stability & nonvanishing boundary evaluations (Prop 5.12, Cor 5.13), nontrivial kernel witness |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2408_14120
lake exe axioms --module Papers.arxiv_2408_14120
```
