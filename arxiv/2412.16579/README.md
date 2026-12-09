# Formalization of `arXiv:2412.16579v2`: *A generalisation of bent vectors for Butson Hadamard matrices*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A generalisation of bent vectors for Butson Hadamard matrices*
- **Author(s)**: José Andrés Armario, Ronan Egan, Hadi Kharaghani, Padraig Ó Catháin
- **Copyright**: Copyright © 2025 José Andrés Armario, Ronan Egan, Hadi Kharaghani, Padraig Ó Catháin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.16579 (`arXiv:2412.16579v2`); DOI: https://doi.org/10.1007/s12095-026-00922-x; Cryptogr. Commun. 18 (2026) 2429–2442
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a formalization in Lean 4 of every definition, example, lemma,
proposition, theorem, and corollary in `main.tex` inside
`namespace Papers.arxiv_2412_16579`. All declarations are verified **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axiomatic pillars:
reusable algebraic number theory, Butson Hadamard, circulant matrix, and coding-theoretic
infrastructure sits in canonical `Mathlib`, `TauCeti`, and `PaperLib` modules, while the paper's
open question (Question 3.8, formalized as `RootQuestion`) and Ryser's circulant
Hadamard conjecture (`RyserCirculantConjecture`) are defined as `Prop` predicates and linked
conditionally (`RootQuestion → RyserCirculantConjecture`).

Several minor boundary and sign/transpose discrepancies in the source text are documented with
machine-checked counterexamples and sharp repairs under [Formalization Notes](#formalization-notes).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2412_16579.RootQuestion` (unfolding to `Matrix.AbelianBentRootProperty`, formalizing Question 3.8 at `main.tex:287-289`) and `Papers.arxiv_2412_16579.RyserCirculantConjecture` (unfolding to `Matrix.CirculantHadamardConjecture`, formalizing Ryser's circulant Hadamard conjecture at `main.tex:291`) are defined as `Prop` predicates and linked conditionally in `Papers.arxiv_2412_16579.ryserCirculantConjecture_of_rootQuestion` ([`Nonexistence.lean`](Papers/arxiv_2412_16579/Nonexistence.lean)).

## Module Structure

- **[`Papers/arxiv-2412.16579.lean`](Papers/arxiv_2412_16579/)** — Public umbrella exporting all
  paper modules below.
- **[`Basic.lean`](Papers/arxiv_2412_16579/Basic.lean)** — Sections 1–2: Butson Hadamard matrices `BH(n, k)`, character
  tables `F(G) ∈ BH(|G|, exp G)`, binary Sylvester matrices and `±1` self-dual bent
  characterizations, bent / self-dual / conjugate self-dual predicates, Hadamard equivalence,
  `formaLogMatrix ∈ BH(4, 8)`, Kumar–Scholtz–Welch conjugate self-dual bent vectors, unit-modulus
  cyclotomic integers, cyclotomic prime ideal factorization, Beth–Jungnickel–Lenz stabilizer
  criterion, self-conjugacy, `5 mod 13` (plus odd-`n` / even-`n` matrix behavior for
  `MMᴴ = 5Iₙ`), and determinant valuation parity (plus `n = 2, k = 6, p = 2` and `n = 3, k = 21,
  p = 3` counterexamples).
- **[`Nonexistence.lean`](Papers/arxiv_2412_16579/Nonexistence.lean)** — Section 3: Order obstructions `n = 9m²` (`k = 3`,
  `n ≥ 2`) and `n = 4m²` (`k = 4`, `n ≥ 2`) with `n = 1` counterexamples, unramified
  self-conjugacy squareness obstructions (including `k % 4 = 2`), `teorema_principal`, circulant
  `BH(n, n)` equivalence with `F(Cₙ)`-bent vectors, nonexistence of real circulant Hadamard matrices
  of order `4p²` for primes `p ≡ 3 [MOD 8]`, non-degenerate witnesses, and
  `RootQuestion → RyserCirculantConjecture`.
- **[`Constructions.lean`](Papers/arxiv_2412_16579/Constructions.lean)** — Section 4: Row-major vectorization `Φ`,
  Kronecker closure of conjugate self-dual bent vectors, tensor-product identity
  `(A ⊗ₖ B)ᴴ *ᵥ Φ(M) = Φ(Aᴴ * M * B.map star)` and its corollaries (with sharp `(H ⊗ₖ Hᵀ)ᴴ`
  repair, `B₁ ∈ BH(9, 3)` counterexample, and dephased `BH(4, 8)` counterexample), explicit
  `BH(6, 3)` → `BH(36, 3)` construction, Bush-type `BH(4m², 4)` (`2^(2m)` bent vectors) and
  odd-`k` `BH(n², k)` (`kⁿ` matrices) families, unbiased Butson matrix columns (with non-Hermitian
  `BH(4, 2)` counterexample), Fourier projection blocks `Rₐ`, and conjugate self-bent matrices
  `Bₐ ∈ BH(p², p)` including `B₁ ∈ BH(9, 3)`.
- **[`ButsonCodes.lean`](Papers/arxiv_2412_16579/ButsonCodes.lean)** — Section 5: Parameters `(qᵐ, q^(m+1), (q - 1)q^(m-1))`
  and `ZMod q`-dimension `m + 1` of first-order generalized Reed–Muller codes `R_q(1, m)` (with
  `R_3(1, 1)` minimum-distance counterexample), Schmidt's even-`m` covering radius theorem, explicit
  `(4, 32, 2)` Butson code of `formaLogMatrix`, Leducq's Theorems 6 and 2 (with `m = 0`
  counterexample), ternary phase distance identity, and covering radius bounds for phase-3 Butson
  matrices admitting a bent vector.

### Supporting Canonical Modules

- [`PaperLib/NumberTheory/Cyclotomic/SelfConjugate.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Cyclotomic/SelfConjugate.lean)
- [`PaperLib/LinearAlgebra/Matrix/ButsonHadamard.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/ButsonHadamard.lean)
- [`Papers/arxiv_2412_16579/Prerequisites/LinearAlgebra/Matrix/CirculantHadamard.lean`](Papers/arxiv_2412_16579/Prerequisites/LinearAlgebra/Matrix/CirculantHadamard.lean)
- [`PaperLib/InformationTheory/Coding/ButsonCode.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ButsonCode.lean)

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex`
of `arXiv:2412.16579v2`. Each item below records a minor boundary, normalization, or
sign/transpose discrepancy together with a machine-checked counterexample and a repaired statement
verified under standard Lean axioms.

1. **Section 2 (`main.tex:179`, `arXiv:2412.16579v2`), Matrix solutions to $MM^\ast = 5I_n$ over $\mathbb{Z}[\zeta_{13}]$**:
   - *Compiled text*: After showing that no $x \in \mathbb{Z}[\zeta_{13}]$ satisfies
     $xx^\ast = 5^{2t+1}$, the text states: "One concludes that there are no matrix solutions of
     $MM^\ast = 5I_n$ with entries in $\mathbb{Z}[\zeta_{13}]$."
   - *Clarification*: Taking $\det(MM^\ast) = \det(M)\overline{\det(M)} = 5^n$ precludes solutions
     when $n$ is odd (`2t + 1`), whereas even orders admit solutions already over $\mathbb{Z}$.
   - *Counterexample & repair (`Papers/arxiv-2412.16579/Basic.lean`)*:
     `Papers.arxiv_2412_16579.example_five_mod_thirteen_matrix_even_counterexample` verifies that
     $M = \begin{pmatrix} 1 & 2 \\ -2 & 1 \end{pmatrix}$ has entries in
     $\mathbb{Z} \subset \mathbb{Z}[\zeta_{13}]$ and satisfies $MM^\ast = 5I_2$, while
     `Papers.arxiv_2412_16579.example_five_mod_thirteen_matrix_odd` proves nonexistence for all odd $n$.

2. **Section 2 (`main.tex:181–183`, `arXiv:2412.16579v2`), Determinant prime-ideal divisibility and unramifiedness**:
   - *Compiled text*: Suppose $p$ is self-conjugate modulo $k$, $p \mid n$, and there exists
     $H \in \mathrm{BH}(n, k)$. Writing $x = \det(H)$ with $xx^\ast = n^n$ and $\mathfrak{p}_i$
     for a prime ideal above $p$ fixed by complex conjugation, the text concludes
     "$\mathfrak{p}_i^2$ divides $n$" and "$p$ divides $n^n$ to an even power."
   - *Clarification*: First, $xx^\ast = n^n$ yields $\mathfrak{p}_i^2 \mid n^n$ rather than
     $\mathfrak{p}_i^2 \mid n$ (at $p = 2, n = 2, k = 6$, $2$ is unramified and inert in
     $\mathbb{Z}[\zeta_6]$ and self-conjugate modulo $6$, and $F(C_2) \in \mathrm{BH}(2, 6)$, yet
     $\mathfrak{p}_1^2 = (4) \nmid 2$). Second, deducing that $p$ divides $n^n$ to an even power
     requires $p$ to be unramified in $\mathbb{Z}[\zeta_k]$ ($p \nmid k$ for odd $p$).
   - *Counterexamples & repairs (`Papers/arxiv-2412.16579/Basic.lean`)*:
     `Papers.arxiv_2412_16579.prose_det_primeIdeal_sq_counterexample` verifies at $n = 2, k = 6, p = 2$ and
     $H = F(C_2) \in \mathrm{BH}(2, 6)$ that $\mathfrak{p}^2 \nmid (2)$ for a prime ideal
     $\mathfrak{p}$ above $(2)$; `Papers.arxiv_2412_16579.prose_det_even_factorization_counterexample` verifies at
     $n = 3, k = 21, p = 3$ and $H = F(C_3) \in \mathrm{BH}(3, 21)$ that $3$ is self-conjugate
     modulo $21$ ($3^3 \equiv -1 \pmod 7$) and $3 \mid 3$, yet $(3^3)$ has odd $3$-adic valuation
     $3$. Repaired statements are proved in `Papers.arxiv_2412_16579.butson_det_even_valuation_primesOver`
     ($\mathfrak{p}_i^2 \mid n^n$ and even $\mathfrak{p}_i$-adic valuation) and
     `Papers.arxiv_2412_16579.butson_det_even_factorization_of_not_dvd` (even $p$-adic valuation of $n^n$ assuming
     $\neg p \mid k$).

3. **Section 3.1 (`main.tex:193–220`, `arXiv:2412.16579v2`), Order restrictions for $k = 3$ and $k = 4$**:
   - *Compiled text*: Proposition 3.1 (and the subsequent $\mathrm{BH}(n, 4)$
     proposition cf. `[SCGR21]`) states that if $H \in \mathrm{BH}(n, 3)$ (resp. $\mathrm{BH}(n, 4)$)
     admits an $H$-bent vector $\mathbf{x}$ with $(H\mathbf{x})_i \in \langle \zeta_3 \rangle$
     (resp. $\langle \zeta_4 \rangle$), then $n = 9m^2$ (resp. $n = 4m^2$).
   - *Clarification*: As used in the proof (`main.tex:200`), $(H\mathbf{x})_i$ has norm $\sqrt{n}$,
     so the intended coordinate condition is $(H\mathbf{x})_i = \sqrt{n}\,w$ with
     $w \in \langle \zeta_3 \rangle$ (resp. $\langle \zeta_4 \rangle$). Even with this
     normalization, the conclusion requires $n \ge 2$ (so that $3 \mid n$, resp. $2 \mid n$):
     at $n = 1$, $s_0 = (1 - \sqrt{1})/3 = 0 \in \mathbb{Z}$ does not force $9 \mid 1$.
   - *Counterexamples & repairs (`Papers/arxiv-2412.16579/Nonexistence.lean`)*:
     `Papers.arxiv_2412_16579.neccesaryconditionE3_unnormalized_counterexample`,
     `Papers.arxiv_2412_16579.neccesaryconditionE3_normalized_counterexample`,
     `Papers.arxiv_2412_16579.order_four_bent_unnormalized_counterexample`, and
     `Papers.arxiv_2412_16579.order_four_bent_normalized_counterexample` exhibit $H = [1] \in \mathrm{BH}(1, k)$ and
     $\mathbf{x} = [1]$. Repaired theorems assuming $2 \le n$ and normalized coordinates
     $(H\mathbf{x})_i = \sqrt{n}\,w$ are proved in `Papers.arxiv_2412_16579.neccesaryconditionE3` and
     `Papers.arxiv_2412_16579.order_four_bent_sq`.

4. **Section 4.1 (`main.tex:333`, proof `347–352`, `arXiv:2412.16579v2`), Third part of Corollary 4.3**:
   - *Compiled text*: Claims that if $H$ and $M$ are amicable ($HM^\ast = MH^\ast$) and $M$ is
     symmetric, then $\Phi(M)$ is conjugate self-dual $(H \otimes H^\top)$-bent.
   - *Clarification*: Applying Proposition 4.2 (`(A ⊗ B)* Φ(M) = Φ(A* M \overline{B})`)
     with $A = H, B = H^\top$ computes $(H \otimes H^\top)^\ast \Phi(M) = \Phi(H^\ast M H^\ast)
     = n\Phi(M^\ast) = n\overline{\Phi(M)}$, rather than $(H \otimes H^\top)\Phi(M)$.
   - *Counterexamples & repair (`Papers/arxiv-2412.16579/Constructions.lean`)*:
     `Papers.arxiv_2412_16579.tensors_part3_counterexample` takes $H = M = B_1 \in \mathrm{BH}(9, 3)$ (which is symmetric
     and satisfies $B_1 B_1^\ast = B_1 B_1^\ast$), showing $(B_1 \otimes B_1^\top)\Phi(B_1) =
     \Phi(27 I_9)$ vanishes at coordinate $((0, 0), (0, 1))$; additionally,
     `Papers.arxiv_2412_16579.tensors_part3_dephased_counterexample` exhibits a dephased symmetric matrix
     $H = M \in \mathrm{BH}(4, 8)$ ($H_{1,j} = H_{i,1} = 1$, matching `main.tex:130`) where
     $(H \otimes H^\top)\Phi(H)$ is not conjugate self-dual $(H \otimes H^\top)$-bent.
     The sharp repaired statement for $(H \otimes H^\top)^\ast$ is proved in `Papers.arxiv_2412_16579.tensors_part3`.

5. **Section 4.2 (`main.tex:380–384`, `arXiv:2412.16579v2`), Proof of Proposition 4.6**:
   - *Compiled text*: Defines $H'$ by scaling only the diagonal blocks of a Bush-type matrix
     $H \in \mathrm{BH}(n^2, k)$ ($k$ odd) by $\zeta_k^{u_i}$ and claims that
     $\mathbf{x}^\top = (\zeta_k^{u_1 \alpha}\mathbf{1}, \dots, \zeta_k^{u_n \alpha}\mathbf{1})$
     is self-dual $H'$-bent for $\alpha = (k + 1)/2$ and conjugate self-dual $H'$-bent for
     $\alpha = (k - 1)/2$.
   - *Clarification*: While $\alpha = (k - 1)/2$ does give a conjugate self-dual $H'$-bent vector
     (`Papers.arxiv_2412_16579.bushDiagScale_conjSelfDual`), for $\alpha = (k + 1)/2$ one has
     $(H'\mathbf{x})_{(i,a)} = n \zeta_k^{u_i(\alpha + 1)}$, which is a scalar multiple of
     $\mathbf{x}$ only when $\zeta_k^{u_i}$ is constant in $i$. The theorem statement (`k^n`
     matrices in $\mathrm{BH}(n^2, k)$ each admitting both a self-dual and a conjugate self-dual
     bent vector) holds via the $k^n$ family $\zeta_k^c (D_v H D_v^\ast)$ with constant vector
     $\mathbf{1}$.
   - *Counterexample & repair (`Papers/arxiv-2412.16579/Constructions.lean`)*:
     `Papers.arxiv_2412_16579.bush_oddk_proof_counterexample` refutes self-duality at $k = 3, H = B_1 \in \mathrm{BH}(9, 3),
     u = \mathrm{id}, \alpha = 2$; `Papers.arxiv_2412_16579.bush_oddk` proves the full proposition statement cleanly.

6. **Section 4.2 (`main.tex:390–393`, `arXiv:2412.16579v2`), Columns of unbiased Butson matrices**:
   - *Compiled text*: Following the definition of unbiased $\mathrm{BH}(n, k)$ matrices
     ($HK^\ast = zL$), remarks that for unbiased $\mathrm{BH}(n^2, k)$ matrices $H$ and $K$,
     each column of $K$ is $H$-bent.
   - *Clarification*: Since $HK^\ast = zL$, each column of $K^\ast$ is $H$-bent (and each column of
     $K$ is $H$-bent when $K$ is Hermitian), whereas non-Hermitian $K$ need not have $H$-bent
     columns.
   - *Counterexample & repair (`Papers/arxiv-2412.16579/Constructions.lean`)*:
     `Papers.arxiv_2412_16579.unbiased_col_prose_counterexample` exhibits unbiased $H, K \in \mathrm{BH}(4, 2) \subseteq
     \mathrm{BH}(4, 4)$ ($H = F(C_2^2)$ and $K = H\,\mathrm{diag}(1, 1, 1, -1)$) where column
     $(0, 0)$ of $K$ is the all-ones vector, mapped to $0$ at coordinate $(0, 1)$; the positive
     statements for $K^\ast$ and Hermitian $K$ are `Papers.arxiv_2412_16579.unbiased_col_conjTranspose_isBent` and
     `Papers.arxiv_2412_16579.unbiased_col_isBent_of_isHermitian`.

7. **Section 5 (`main.tex:456, 458`, `arXiv:2412.16579v2`), Minimum distance of $R_q(1, m)$ and boundary $m = 0$ in
   Schmidt's theorem**:
   - *Compiled text*: Describes $R_q(1, m)$ as a $(q^m, q^{m+1}, q^{m-1})$-code (`main.tex:456`),
     and states Schmidt's covering radius formula $\rho_q(m) = q^{m-1}(q - 1) - q^{m/2 - 1}$ for
     even $m$ and prime $q$ (`main.tex:458`).
   - *Clarification*: For prime $q$ and $m \ge 1$, every non-constant affine function over
     $\mathbb{Z}_q^m$ vanishes on $q^{m-1}$ points and therefore has Hamming weight
     $q^m - q^{m-1} = (q - 1)q^{m-1}$ (which equals $q^{m-1}$ only when $q = 2$). Additionally,
     Schmidt's formula requires $m \ge 1$ ($0 < m$): at $m = 0$ and $q = 3$, $R_3(1, 0)$ is the
     full space with $\rho_3(0) = 0$.
   - *Counterexamples & repairs (`Papers/arxiv-2412.16579/ButsonCodes.lean`)*:
     `Papers.arxiv_2412_16579.reedMuller_one_minDist_counterexample` verifies that $R_3(1, 1)$ is a $(3, 9, 2)$-code
     ($2 \ne 3^{1-1}$), `Papers.arxiv_2412_16579.schmidt_m_zero_counterexample` checks $m = 0, q = 3$, and repaired
     statements are proved in `Papers.arxiv_2412_16579.reedMuller_one_hammingMinDist`,
     `Papers.arxiv_2412_16579.reedMuller_one_parameters`, and `Papers.arxiv_2412_16579.schmidt_coveringRadius_reedMuller_even`.

8. **Section 5 (`main.tex:487–490`, `arXiv:2412.16579v2`), Leducq Theorem 2 hypotheses**:
   - *Compiled text*: States for $H = F(C_q^m)$ that
     $\frac{q-1}{q}q^m - \frac{1}{q}q^{\lceil m/2\rceil} \le \rho(C_H) \le
     \frac{q-1}{q}q^m - \frac{1}{q}q^{m/2}$.
   - *Clarification*: The theorem implicitly requires $q$ prime (inherited from the preceding
     discussion) and $m \ge 1$ (since at $m = 0, q \ge 3$, $C_H$ covers the whole single-coordinate
     space with covering radius $0$).
   - *Counterexample & repairs (`Papers/arxiv-2412.16579/ButsonCodes.lean`)*:
     `Papers.arxiv_2412_16579.leducq_thm2_m_zero_counterexample` checks $q = 3, m = 0$ ($\rho = 0 < 1/3$); the repaired
     bounds for prime $q$ and $m \ge 1$ are proved in `Papers.arxiv_2412_16579.thm_Leducq2`,
     `Papers.arxiv_2412_16579.thm_Leducq2_rpow`, and `Papers.arxiv_2412_16579.thm_Leducq2_abelianCharMatrix`.
