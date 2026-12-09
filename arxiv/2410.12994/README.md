# Explainable Binary Classification of Separable Shape Ensembles (`arXiv:2410.12994v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Paper**: *Explainable Binary Classification of Separable Shape Ensembles*
- **Authors**: Zachary Grey, Nicholas Fisher, Andrew Glaws
- **Version formalized**: `arXiv:2410.12994v2`

### 1. Rotated Ellipse Eigenfunctions vs. Polar Preshape Factor (`arXiv:2410.12994v2`, Section 2.2)

- **Source location**: `arXiv:2410.12994v2`, Section 2.2 ("Geometric Interpretation", third example, rotated ellipse $\boldsymbol{c}(s) = R(\theta)(a\cos(2\pi s), b\sin(2\pi s))^{\top}$ on $\mathcal{I} = [0, 1]$).
- **Source statement**: After rotating the axis-aligned ellipse by $R(\theta) \in SO(2)$, the text writes that solving the eigenproblem yields the phase-shifted functions $\widetilde{v}_1(s) = \pm\sqrt{2}\cos(2\pi s + \theta)$ and $\widetilde{v}_2(s) = \pm\sqrt{2}\sin(2\pi s + \theta)$ with eigenvalues $\sigma_1^2 = a^2 / 2$ and $\sigma_2^2 = b^2 / 2$.
- **Mathematical note**: By Lemma 3 (`cloKernel_rigidTransformCurve` and `cloIntegralOp_rigidTransformCurve`), the centered curve kernel $k_{\mathcal{T}}[R(\theta)\boldsymbol{c}_0]\,(s, u) = (R(\theta)\boldsymbol{\tau}_0(s)) \cdot (R(\theta)\boldsymbol{\tau}_0(u)) = \boldsymbol{\tau}_0(s) \cdot \boldsymbol{\tau}_0(u)$ and its Fredholm integral operator $\mathcal{K}_{\mathcal{T}}$ on $L^2([0, 1])$ are invariant under $R(\theta) \in SO(2)$. Equivalently, in the dual eigenproblem $\langle \boldsymbol{\tau} \otimes \boldsymbol{\tau} \rangle = R(\theta)\,\mathrm{diag}(a^2 / 2, b^2 / 2)\,R(\theta)^{\top}$ with eigenvectors $\boldsymbol{\alpha}_j = R(\theta)\boldsymbol{e}_j$, the orthogonal factor cancels in $\widetilde{v}_j(s) = \sigma_j^{-1}\boldsymbol{\alpha}_j \cdot (R(\theta)\boldsymbol{\tau}_0(s)) = \sigma_j^{-1}\boldsymbol{e}_j \cdot \boldsymbol{\tau}_0(s)$, so the normalized eigenfunctions remain $\pm\sqrt{2}\cos(2\pi s)$ and $\pm\sqrt{2}\sin(2\pi s)$ independently of $\theta$. When $a \neq b$ and $\sin(2\theta) \neq 0$, the phase-shifted function $w_1(s) = \sqrt{2}\cos(2\pi s + \theta)$ mixes the two distinct eigenspaces:
  $$(\mathcal{K}_{\mathcal{T}} w_1)[\boldsymbol{c}]\,(s) = \frac{a^2}{\sqrt{2}}\cos\theta \cos(2\pi s) - \frac{b^2}{\sqrt{2}}\sin\theta \sin(2\pi s).$$
  For $(a, b, \theta) = (2, 1, \pi / 4)$, $w_1(s) = \cos(2\pi s) - \sin(2\pi s)$ whereas $(\mathcal{K}_{\mathcal{T}} w_1)[\boldsymbol{c}]\,(s) = 2\cos(2\pi s) - \frac{1}{2}\sin(2\pi s)$, which is not a scalar multiple of $w_1$ either pointwise on $[0, 1]$ or almost everywhere on $[0, 1]$. The phase-shifted pair $\widetilde{\boldsymbol{w}}(s; \theta) = R(\theta)(\sqrt{2}\cos(2\pi s), \sqrt{2}\sin(2\pi s))^{\top} = (\sqrt{2}\cos(2\pi s + \theta), \sqrt{2}\sin(2\pi s + \theta))^{\top}$ arises instead via the polar decomposition $R(\theta)\,\mathrm{diag}(a, b) = (R(\theta)\,\mathrm{diag}(a, b)\,R(\theta)^{\top})R(\theta)$, which writes $\boldsymbol{c}(s) = P(a, b, \theta)\,\widetilde{\boldsymbol{w}}(s; \theta)$ with symmetric positive-definite scale factor $P(a, b, \theta) = R(\theta)\,\mathrm{diag}(a / \sqrt{2}, b / \sqrt{2})\,R(\theta)^{\top} \in S^2_{++}$ (and in the isotropic case $a = b$, where $\sigma_1^2 = \sigma_2^2 = a^2 / 2$ has multiplicity $2$, every rotated pair $\widetilde{\boldsymbol{w}}(s; \theta)$ is also an eigenfunction pair). Thus the geometric conclusion of Section 2.2—that the circle, axis-aligned ellipse, and rotated ellipse share the same undulation structure up to phase shift and $S^2_{++}$ scale variation—remains intact.
- **Lean counterexample and amended statements** (`Papers/arxiv_2410_12994/GeometricExamples.lean`):
  - Counterexamples on `unitIntervalProbMeasure` for $(a, b, \theta) = (2, 1, \pi / 4)$: `cloIntegralOp_phaseShifted_rotatedEllipse_counterexample`, `not_cloEigenfunc_phaseShifted_rotatedEllipse`, and `not_ae_cloEigenfunc_phaseShifted_rotatedEllipse`.
  - Exact $\theta$-invariant CLO eigenfunctions of `rotatedEllipseCurve a b θ`: `normalizedEigenfunc_rotatedEllipseCurve_fst`, `normalizedEigenfunc_rotatedEllipseCurve_snd`, `cloIntegralOp_rotatedEllipseCurve_fst`, and `cloIntegralOp_rotatedEllipseCurve_snd`.
  - Isotropic ($a = b$) phase-shifted eigenfunctions and general polar $S^2_{++}$ factorization: `cloIntegralOp_rotatedEllipseCurve_isotropic_cos`, `cloIntegralOp_rotatedEllipseCurve_isotropic_sin`, `rotatedEllipseScaleMatrix_mem_spdCone`, and `rotatedEllipseCurve_eq_scaleMatrix_mulVec_phaseShifted`.

## Source & Attribution

- **Title**: *Explainable Binary Classification of Separable Shape Ensembles*
- **Author(s)**: Zachary Grey, Nicholas Fisher, Andrew Glaws
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (U.S. Government work not protected by U.S. copyright).
- **Source**: https://arxiv.org/abs/2410.12994 (`arXiv:2410.12994v2`); arXiv cs.CV / math.ST / stat.TH (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory formalizes the mathematical definitions, intermediate lemmas, propositions, theorems,
analytical geometric examples, and statistical decision structures of `arXiv:2410.12994v2` inside
`namespace Papers.arxiv_2410_12994` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Sections 1.4–3.5 and the mathematical decision-ambiguity functional of Section 4.1
are formalized in full on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. Empirical
Electron Backscatter Diffraction (EBSD) and Scanning Electron Microscopy (SEM) experimental image
datasets and numerical plots in Sections 4.1–4.2 and Appendix A are empirical case studies outside
mathematical formalization; their formal hypothesis-testing conjunction (Truth Table 1) and
decision-landscape ambiguity functional are formalized together with concrete probability-measure
witnesses realizing all four conjunction regimes. See `## Formalization Notes` for a mathematical note on the
phase-shifted rotated-ellipse expression in Section 2.2.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| §1.4 Notation | `Papers/arxiv_2410_12994/MatrixManifolds.lean` | Matrix spaces $GL(d,\mathbb{R})$, $GL_+(d,\mathbb{R})$, $O(d)$, $SO(d)$, $S^d_{++}$, Stiefel manifolds $\mathbb{R}^{n\times d}_*$ and $St(d,n)$, Grassmannian quotient $\mathbb{R}^{n\times d}_*/GL(d,\mathbb{R})$ with canonical equivalences to `TauCeti.finiteGrassmannian ℝ d n` and `Module.Grassmannian`, polar scale equivalence $GL_+(d,\mathbb{R})/SO(d) \simeq S^d_{++}$, and $SO(d)$ spectral decomposition on $S^d_{++}$. |
| §1.5 Separable Shape Tensors | `Papers/arxiv_2410_12994/SeparableShapeTensors.lean` | Discrete landmark matrix, right linear deformations, unbiased centering $B(X) = \frac{1}{n}\mathbf{1}_{n,n}X$, thin SVD existence with $U \in SO(d)$, affine and polar standardizations and uniqueness, SST parametrization $X(\boldsymbol{t},\boldsymbol{\ell}) = \widetilde{X}(\boldsymbol{t})P(\boldsymbol{\ell})$, and $4\times 2$ planar witness. |
| §1.6 Preshapes as Boundary Curves | `Papers/arxiv_2410_12994/PreshapeCurves.lean` | Regularized Lipschitz curve spaces $\mathcal{C}_d(\lambda_r)$, Rademacher a.e. differentiability, $L^2$ membership and Lebesgue speed integrability, arc-length pushforward Jacobian, monotone reparametrization invariance, unit-speed normalization, and rigid-motion invariance. |
| §2 Curve FIE | `Papers/arxiv_2410_12994/FredholmOperators.lean` | Symmetric discrete SVD and weighted Riemann sum, curve centering $\mathcal{T}[\boldsymbol{c}]$, Composite Linear Operator (CLO) kernel $k_{\mathcal{T}}[\boldsymbol{c}]$, Lemma 1, Lemma 2 (Eq. (16) on `MeasureTheory.Lp ℝ 2 μ` with finite `TauCeti` Hilbert–Schmidt energy and trace identity), and Lemma 3 (PRRTI invariance, including coordinate permutations in $O(d)$). |
| §2.1 Eigensolutions, §2.1.1 Continuous SST | `Papers/arxiv_2410_12994/FredholmEigensolutions.lean` | Definition 1 (evaluation functionals on vector-valued `RKHS` with continuous bilinear evaluation and converse RKHS construction), Theorem 1 (Eqs. (20)–(21), (31), and (33): dual $d\times d$ eigenproblem equivalence, orthonormal PRRTI eigenfunctions, and unsmuggled existence on non-degenerate curves), continuous SST, and Weierstrass polynomial curve approximation. |
| §2.2 Geometric Interpretation | `Papers/arxiv_2410_12994/GeometricExamples.lean` | Closed-form covariance matrices and orthonormal eigenfunctions on $[0,1]$ for the circle, axis-aligned ellipse, and rotated ellipse, polar $S^2_{++}$ preshape factorization, isotropic ($a=b$) rotated eigenfunctions, and Section 2.2 anisotropic phase-shift counterexamples. |
| §3.1 Nyström's Method, §3.2 Functional Approximation | `Papers/arxiv_2410_12994/NystromSRQD.lean` | Discrete kernel matrix $K = T_n T_n^{\top}$, trapezoid and `Matrix.hadamard` pushforward quadrature weights, Fourier differentiation matrix $D_n$, weighted Nyström eigenproblem equivalences, Nyström evaluation and collocation Gram reduction (Eqs. (44)–(47)), and SRQD existence and weighted polar decomposition. |
| §3.3 Cyclic Procrustes | `Papers/arxiv_2410_12994/CyclicProcrustes.lean` | Cyclic permutation matrices $C(p)$, cross-covariance $\mathcal{L}(p) = Y^{\top} C(p) X$, Umeyama's Lagrangian $\mathcal{U}(p)$, canonical polar orthogonal factor, Theorem 2 (Separable Cyclic Procrustes, in both SVD-explicit and SVD-free $GL(d,\mathbb{R})$ forms), and full-rank $4\times 2$ planar alignment witness across all cyclic shifts. |
| §3.4 Manifold Learning, §3.5 MMD, §4.1 Decision Landscapes | `Papers/arxiv_2410_12994/ManifoldLearningMMD.lean` | Tangent-PCA local Grassmannian sections bridged to `TauCeti.finiteGrassmannian`, 3-stage ensemble projection pipeline and right-inverse reconstruction, $\mathrm{Sym}(2,\mathbb{R}) \cong \mathbb{R}^3$ Mandel isometry, population MMD on both feature-map and native Mathlib `RKHS ℝ H Ω ℝ` unit balls, Product MMD, De Morgan conjunction and Truth Table 1, decision ambiguity $4\mathbb{P}(1-\mathbb{P})$, and 4-case probability-measure witnesses. |
