module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Nonlinear
   Heisenberg-Robertson-Schrodinger Uncertainty Principle", arXiv:2403.17946v3,
   https://arxiv.org/abs/2403.17946v3. Original paper copyright (c) 2024–2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.Comp
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import PaperLib.Topology.MetricSpace.LipschitzSeminorm

import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Hilbert-Space Uncertainty Principles for Unbounded Self-Adjoint Operators

This module formalizes Section 1 of K. Mahesh Krishna, *Nonlinear
Heisenberg-Robertson-Schrodinger Uncertainty Principle* (`arXiv:2403.17946v3`), under standard Lean
axioms.

Given a complex Hilbert space $\mathcal{H}$ and possibly unbounded linear operators
$A : \mathcal{D}(A) \to \mathcal{H}$ and $B : \mathcal{D}(B) \to \mathcal{H}$ modeled as partial
linear maps (`H →ₗ.[ℂ] H`), we formalize:

1. The pointwise Hilbert-space uncertainty $\Delta_h(A) = \|A h - \langle A h, h \rangle h\|$ at a
   vector $h \in \mathcal{D}(A)$, together with its quadratic-form reality properties and variance
   square-root identity $\Delta_h(A) = \sqrt{\|A h\|^2 - \langle A h, h \rangle^2}$ for
   self-adjoint $A$ and unit vectors $\|h\| = 1$.
2. The maximal partial commutator $[A, B] = A B - B A$ and anticommutator $\{A, B\} = A B + B A$
   on $\mathcal{D}(A B) \cap \mathcal{D}(B A)$ via `PaperLib.LinearPMap.pcomp`.
3. The classical Heisenberg--Robertson uncertainty chain and the
   Heisenberg--Robertson--Schrödinger uncertainty inequality and covariance-norm decomposition on
   $\mathcal{D}(A B) \cap \mathcal{D}(B A)$.
4. A concrete infinite-dimensional non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{C})$ pairing
   the genuinely unbounded (non-Lipschitz) self-adjoint number operator
   `MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ (n : ℂ))` with a bounded self-adjoint coordinate-swap
   operator and a unit state achieving strictly positive commutator expectation.

## Inner-product convention

In `HEISENBERG.tex` (see Section 2, $f(u) \coloneqq \langle u, h \rangle \in \mathcal{H}^*$), the
paper's inner product $\langle u, v \rangle_{\mathrm{paper}}$ is complex-linear in the first
argument $u$ and conjugate-linear in the second argument $v$, whereas Mathlib's `inner ℂ x y` is
conjugate-linear in `x` and complex-linear in `y`. Every inner product in this module translates
$\langle u, v \rangle_{\mathrm{paper}}$ faithfully as `inner ℂ v u`.

## Main declarations

* `Papers.arxiv_2403_17946.hilbertUncertainty`: pointwise uncertainty
  $\Delta_h(A) = \|A h - \langle A h, h \rangle_{\mathrm{paper}} h\|$, with
  `hilbertUncertainty_def`, `hilbertUncertainty_nonneg`, `inner_apply_eq_of_isFormalAdjoint`,
  `conj_inner_self_apply_of_isFormalAdjoint`, `inner_apply_eq_of_isSelfAdjoint`,
  `conj_inner_self_apply_of_isSelfAdjoint`, `hilbertUncertainty_sq_eq`,
  `hilbertUncertainty_eq_sqrt`, and `hilbertUncertainty_coe_sq_eq`.
* `Papers.arxiv_2403_17946.commutatorPMap`, `Papers.arxiv_2403_17946.anticommutatorPMap`:
  unbounded commutator $[A, B] = A B - B A$ and anticommutator $\{A, B\} = A B + B A$ on
  `(pcomp A B).domain ⊓ (pcomp B A).domain`, with domain and evaluation `@[simp, grind =]` APIs
  plus `commutatorPMap_apply_mk` and `anticommutatorPMap_apply_mk`.
* `Papers.arxiv_2403_17946.heisenberg_robertson_uncertainty`: the three-step
  Heisenberg--Robertson uncertainty inequality chain for unbounded self-adjoint operators.
* `Papers.arxiv_2403_17946.heisenberg_robertson_schrodinger_ineq`,
  `Papers.arxiv_2403_17946.heisenberg_robertson_schrodinger_rhs_eq`,
  `Papers.arxiv_2403_17946.heisenberg_robertson_schrodinger_uncertainty`: the
  Heisenberg--Robertson--Schrödinger uncertainty principle and covariance identity.
* `Papers.arxiv_2403_17946.witnessUnboundedDiag`,
  `Papers.arxiv_2403_17946.witnessSwapPMap`, `Papers.arxiv_2403_17946.witnessState`,
  `Papers.arxiv_2403_17946.exists_unbounded_selfAdjoint_noncommuting_witness`: genuinely
  unbounded self-adjoint non-commuting witness on `lp (fun _ : ℕ ↦ ℂ) 2`.

## Source correspondence

* `HEISENBERG.tex`, Section 1 (lines 92–117):
  - Uncertainty definition and square-root variance formula, lines 93–96:
    `hilbertUncertainty`, `hilbertUncertainty_sq_eq`, `hilbertUncertainty_eq_sqrt`,
    `hilbertUncertainty_coe_sq_eq`.
  - Unbounded commutator $[A, B]$ and anticommutator $\{A, B\}$, line 97:
    `commutatorPMap`, `anticommutatorPMap`.
  - Theorem 1.1 (Heisenberg--Robertson Uncertainty Principle, Eq. (1), lines 98–103):
    `heisenberg_robertson_quarter_add_sq_le_half_add_sq`,
    `heisenberg_robertson_mul_le_quarter_add_sq`, `heisenberg_robertson_commutator_le`,
    `heisenberg_robertson_uncertainty`.
  - Theorem 1.2 (Heisenberg--Robertson--Schrödinger Uncertainty Principle, lines 105–112):
    `heisenberg_robertson_schrodinger_ineq`, `heisenberg_robertson_schrodinger_rhs_eq`,
    `heisenberg_robertson_schrodinger_sqrt_le`, `heisenberg_robertson_schrodinger_uncertainty`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal LinearPMap

namespace Papers.arxiv_2403_17946

open PaperLib.LinearPMap
  (pcomp pcomp_domain_le apply_mem_domain_of_mem_pcomp_domain pcomp_apply mem_pcomp_domain)

/-! ### 1. Pointwise Hilbert-Space Uncertainty and Symmetric Quadratic Forms -/

section HilbertUncertainty

/-- The pointwise uncertainty $\Delta_h(A) = \|A h - \langle h, A h \rangle_{\mathbb{C}} h\|$ of a
partially defined complex linear operator `A : H →ₗ.[ℂ] H` at a vector `h ∈ A.domain`. Under the
source inner-product convention $\langle u, v \rangle_{\mathrm{paper}} = \langle v, u \rangle$,
the scalar `inner ℂ h (A ⟨h, hh⟩)` equals $\langle A h, h \rangle_{\mathrm{paper}}$. -/
def hilbertUncertainty {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) (h : H) (hh : h ∈ A.domain) : ℝ :=
  ‖A ⟨h, hh⟩ - inner ℂ h (A ⟨h, hh⟩) • h‖

/-- Explicit equational unfolding of `hilbertUncertainty`. -/
theorem hilbertUncertainty_def {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) (h : H) (hh : h ∈ A.domain) :
    hilbertUncertainty A h hh = ‖A ⟨h, hh⟩ - inner ℂ h (A ⟨h, hh⟩) • h‖ :=
  rfl

/-- The pointwise Hilbert-space uncertainty `hilbertUncertainty A h hh` is always nonnegative. -/
theorem hilbertUncertainty_nonneg {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) (h : H) (hh : h ∈ A.domain) :
    0 ≤ hilbertUncertainty A h hh :=
  norm_nonneg _

/-- For any unit vector `h` in `A.domain`, the centered residual
`A ⟨h, hh⟩ - inner ℂ h (A ⟨h, hh⟩) • h` is orthogonal to `h`. -/
theorem inner_centered_self_eq_zero {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) {h : H} (hh : h ∈ A.domain) (hnorm : ‖h‖ = 1) :
    inner ℂ (A ⟨h, hh⟩ - inner ℂ h (A ⟨h, hh⟩) • h) h = 0 := by
  have hhh : inner ℂ h h = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]
    norm_num
  rw [inner_sub_left, inner_smul_left, hhh, mul_one, inner_conj_symm, sub_self]

/-- General Pythagorean identity for `hilbertUncertainty` at a unit vector `‖h‖ = 1` (prior to
assuming symmetry of `A`):
`hilbertUncertainty A h hh ^ 2 + ‖inner ℂ h (A ⟨h, hh⟩)‖ ^ 2 = ‖A ⟨h, hh⟩‖ ^ 2`. -/
theorem hilbertUncertainty_sq_add_norm_inner_sq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →ₗ.[ℂ] H) {h : H} (hh : h ∈ A.domain) (hnorm : ‖h‖ = 1) :
    hilbertUncertainty A h hh ^ 2 + ‖inner ℂ h (A ⟨h, hh⟩)‖ ^ 2 = ‖A ⟨h, hh⟩‖ ^ 2 := by
  set u : H := A ⟨h, hh⟩
  set c : ℂ := inner ℂ h u
  have hc_norm : c.re ^ 2 + c.im ^ 2 = ‖c‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre : RCLike.re (inner ℂ u (c • h)) = ‖c‖ ^ 2 := by
    have hconj : inner ℂ u h = starRingEnd ℂ c := by
      rw [← inner_conj_symm]
    rw [inner_smul_right, hconj]
    change (c * starRingEnd ℂ c).re = ‖c‖ ^ 2
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linarith [hc_norm]
  rw [hilbertUncertainty_def]
  change ‖u - c • h‖ ^ 2 + ‖c‖ ^ 2 = ‖u‖ ^ 2
  rw [@norm_sub_sq ℂ, hre, norm_smul, hnorm, mul_one]
  ring

/-- Symmetry of the inner product for a formally self-adjoint partial linear map `A`. -/
theorem inner_apply_eq_of_isFormalAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {x y : H} (hx : x ∈ A.domain) (hy : y ∈ A.domain) :
    inner ℂ (A ⟨x, hx⟩) y = inner ℂ x (A ⟨y, hy⟩) :=
  hA ⟨x, hx⟩ ⟨y, hy⟩

/-- Symmetry of the inner product `inner ℂ (A ⟨x, hx⟩) y = inner ℂ x (A ⟨y, hy⟩)` for a
self-adjoint partial linear map `A` on a complex Hilbert space. -/
theorem inner_apply_eq_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {x y : H} (hx : x ∈ A.domain) (hy : y ∈ A.domain) :
    inner ℂ (A ⟨x, hx⟩) y = inner ℂ x (A ⟨y, hy⟩) :=
  hA.isFormalAdjoint ⟨x, hx⟩ ⟨y, hy⟩

private theorem im_inner_self_apply_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {h : H} (hh : h ∈ A.domain) :
    (inner ℂ h (A ⟨h, hh⟩)).im = 0 :=
  hA.isFormalAdjoint.im_inner_self_apply ⟨h, hh⟩

/-- For a formally self-adjoint partial linear map `A`, the quadratic form `inner ℂ h (A ⟨h, hh⟩)`
is invariant under complex conjugation. -/
theorem conj_inner_self_apply_of_isFormalAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {h : H} (hh : h ∈ A.domain) :
    starRingEnd ℂ (inner ℂ h (A ⟨h, hh⟩)) = inner ℂ h (A ⟨h, hh⟩) :=
  Complex.conj_eq_iff_im.mpr (hA.im_inner_self_apply ⟨h, hh⟩)

/-- For a self-adjoint partial linear map `A`, the expectation `inner ℂ h (A ⟨h, hh⟩)` is equal to
its complex conjugate and has vanishing imaginary part. -/
theorem conj_inner_self_apply_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {h : H} (hh : h ∈ A.domain) :
    starRingEnd ℂ (inner ℂ h (A ⟨h, hh⟩)) = inner ℂ h (A ⟨h, hh⟩) ∧
      (inner ℂ h (A ⟨h, hh⟩)).im = 0 :=
  ⟨conj_inner_self_apply_of_isFormalAdjoint hA.isFormalAdjoint hh,
    im_inner_self_apply_of_isSelfAdjoint hA hh⟩

private theorem inner_self_apply_eq_re_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {h : H} (hh : h ∈ A.domain) :
    inner ℂ h (A ⟨h, hh⟩) = ((inner ℂ h (A ⟨h, hh⟩)).re : ℂ) :=
  Complex.ext rfl (by simp [im_inner_self_apply_of_isSelfAdjoint hA hh])

private theorem norm_sq_inner_self_apply_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {h : H} (hh : h ∈ A.domain) :
    ‖inner ℂ h (A ⟨h, hh⟩)‖ ^ 2 = (inner ℂ h (A ⟨h, hh⟩)).re ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, im_inner_self_apply_of_isSelfAdjoint hA hh]
  ring

/-- Squared-variance identity for a self-adjoint operator `A` at a unit vector `‖h‖ = 1`:
`hilbertUncertainty A h hh ^ 2 = ‖A ⟨h, hh⟩‖ ^ 2 - (inner ℂ h (A ⟨h, hh⟩)).re ^ 2`. -/
theorem hilbertUncertainty_sq_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {h : H} (hh : h ∈ A.domain) (hnorm : ‖h‖ = 1) :
    hilbertUncertainty A h hh ^ 2 = ‖A ⟨h, hh⟩‖ ^ 2 - (inner ℂ h (A ⟨h, hh⟩)).re ^ 2 := by
  have hpyth := hilbertUncertainty_sq_add_norm_inner_sq A hh hnorm
  rw [norm_sq_inner_self_apply_of_isSelfAdjoint hA hh] at hpyth
  linarith

/-- Nonnegativity guard for the variance radicand `‖A ⟨h, hh⟩‖ ^ 2 - (inner ℂ h (A ⟨h, hh⟩)).re ^ 2`
at a unit vector `‖h‖ = 1`, ensuring `Real.sqrt` is evaluated strictly on `[0, ∞)`. -/
theorem sub_re_inner_sq_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {h : H} (hh : h ∈ A.domain) (hnorm : ‖h‖ = 1) :
    0 ≤ ‖A ⟨h, hh⟩‖ ^ 2 - (inner ℂ h (A ⟨h, hh⟩)).re ^ 2 := by
  rw [← hilbertUncertainty_sq_eq hA hh hnorm]
  exact sq_nonneg _

/-- Square-root variance formula $\Delta_h(A) = \sqrt{\|A h\|^2 - \langle A h, h \rangle^2}$ for a
self-adjoint operator `A` at a unit vector `‖h‖ = 1`. -/
theorem hilbertUncertainty_eq_sqrt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {h : H} (hh : h ∈ A.domain) (hnorm : ‖h‖ = 1) :
    hilbertUncertainty A h hh =
      Real.sqrt (‖A ⟨h, hh⟩‖ ^ 2 - (inner ℂ h (A ⟨h, hh⟩)).re ^ 2) := by
  rw [← hilbertUncertainty_sq_eq hA hh hnorm,
    Real.sqrt_sq (hilbertUncertainty_nonneg A h hh)]

/-- Complex-scalar form of the variance identity for a self-adjoint operator `A` at a unit vector
`‖h‖ = 1`:
`(hilbertUncertainty A h hh : ℂ) ^ 2 = (‖A ⟨h, hh⟩‖ : ℂ) ^ 2 - inner ℂ h (A ⟨h, hh⟩) ^ 2`. -/
theorem hilbertUncertainty_coe_sq_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {h : H} (hh : h ∈ A.domain) (hnorm : ‖h‖ = 1) :
    (hilbertUncertainty A h hh : ℂ) ^ 2 =
      (‖A ⟨h, hh⟩‖ : ℂ) ^ 2 - inner ℂ h (A ⟨h, hh⟩) ^ 2 := by
  rw [inner_self_apply_eq_re_of_isSelfAdjoint hA hh]
  norm_cast
  exact hilbertUncertainty_sq_eq hA hh hnorm

end HilbertUncertainty

/-! ### 2. Unbounded Commutator and Anticommutator Partial Linear Maps -/

section CommutatorAnticommutator

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- The maximal partial commutator `[A, B] = pcomp A B - pcomp B A` of two partially defined linear
operators `A B : E →ₗ.[R] E`, defined on `(pcomp A B).domain ⊓ (pcomp B A).domain`. -/
def commutatorPMap (A B : E →ₗ.[R] E) : E →ₗ.[R] E :=
  pcomp A B - pcomp B A

/-- Explicit equational unfolding of `commutatorPMap`. -/
theorem commutatorPMap_def (A B : E →ₗ.[R] E) :
    commutatorPMap A B = pcomp A B - pcomp B A :=
  rfl

/-- The domain of `commutatorPMap A B` is the intersection `(pcomp A B).domain ⊓ (pcomp B A).domain`
of the maximal composition domains. -/
@[simp, grind =]
theorem commutatorPMap_domain (A B : E →ₗ.[R] E) :
    (commutatorPMap A B).domain = (pcomp A B).domain ⊓ (pcomp B A).domain :=
  rfl

/-- The maximal partial anticommutator `{A, B} = pcomp A B + pcomp B A` of two partially defined
linear operators `A B : E →ₗ.[R] E`, defined on `(pcomp A B).domain ⊓ (pcomp B A).domain`. -/
def anticommutatorPMap (A B : E →ₗ.[R] E) : E →ₗ.[R] E :=
  pcomp A B + pcomp B A

/-- Explicit equational unfolding of `anticommutatorPMap`. -/
theorem anticommutatorPMap_def (A B : E →ₗ.[R] E) :
    anticommutatorPMap A B = pcomp A B + pcomp B A :=
  rfl

/-- The domain of `anticommutatorPMap A B` is the intersection
`(pcomp A B).domain ⊓ (pcomp B A).domain` of the maximal composition domains. -/
@[simp, grind =]
theorem anticommutatorPMap_domain (A B : E →ₗ.[R] E) :
    (anticommutatorPMap A B).domain = (pcomp A B).domain ⊓ (pcomp B A).domain :=
  rfl

/-- Any vector `x` in `(pcomp A B).domain ⊓ (pcomp B A).domain` belongs to `A.domain`. -/
theorem mem_domain_left_of_mem_inter {A B : E →ₗ.[R] E} {x : E}
    (hx : x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) :
    x ∈ A.domain :=
  pcomp_domain_le B A hx.2

/-- Any vector `x` in `(pcomp A B).domain ⊓ (pcomp B A).domain` belongs to `B.domain`. -/
theorem mem_domain_right_of_mem_inter {A B : E →ₗ.[R] E} {x : E}
    (hx : x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) :
    x ∈ B.domain :=
  pcomp_domain_le A B hx.1

/-- For `x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain`, the image `B x` lies in `A.domain`. -/
theorem apply_mem_domain_left_of_mem_inter {A B : E →ₗ.[R] E} {x : E}
    (hx : x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) :
    B ⟨x, pcomp_domain_le A B hx.1⟩ ∈ A.domain :=
  apply_mem_domain_of_mem_pcomp_domain hx.1

/-- For `x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain`, the image `A x` lies in `B.domain`. -/
theorem apply_mem_domain_right_of_mem_inter {A B : E →ₗ.[R] E} {x : E}
    (hx : x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) :
    A ⟨x, pcomp_domain_le B A hx.2⟩ ∈ B.domain :=
  apply_mem_domain_of_mem_pcomp_domain hx.2

/-- Pointwise evaluation of `commutatorPMap A B` on an element `x : (commutatorPMap A B).domain`:
`[A, B] x = A (B x) - B (A x)`. -/
@[simp, grind =]
theorem commutatorPMap_apply (A B : E →ₗ.[R] E) (x : (commutatorPMap A B).domain) :
    commutatorPMap A B x =
      A ⟨B ⟨x, pcomp_domain_le A B x.2.1⟩,
        apply_mem_domain_of_mem_pcomp_domain x.2.1⟩ -
      B ⟨A ⟨x, pcomp_domain_le B A x.2.2⟩,
        apply_mem_domain_of_mem_pcomp_domain x.2.2⟩ := by
  change (pcomp A B) ⟨x, x.2.1⟩ - (pcomp B A) ⟨x, x.2.2⟩ = _
  rw [pcomp_apply, pcomp_apply]

/-- Pointwise evaluation of `anticommutatorPMap A B` on an element
`x : (anticommutatorPMap A B).domain`: `{A, B} x = A (B x) + B (A x)`. -/
@[simp, grind =]
theorem anticommutatorPMap_apply (A B : E →ₗ.[R] E) (x : (anticommutatorPMap A B).domain) :
    anticommutatorPMap A B x =
      A ⟨B ⟨x, pcomp_domain_le A B x.2.1⟩,
        apply_mem_domain_of_mem_pcomp_domain x.2.1⟩ +
      B ⟨A ⟨x, pcomp_domain_le B A x.2.2⟩,
        apply_mem_domain_of_mem_pcomp_domain x.2.2⟩ := by
  change (pcomp A B) ⟨x, x.2.1⟩ + (pcomp B A) ⟨x, x.2.2⟩ = _
  rw [pcomp_apply, pcomp_apply]

/-- Evaluation of `commutatorPMap A B` on a subtype witness `⟨x, hx⟩` with
`hx : x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain`. -/
theorem commutatorPMap_apply_mk (A B : E →ₗ.[R] E) {x : E}
    (hx : x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) :
    commutatorPMap A B ⟨x, hx⟩ =
      A ⟨B ⟨x, pcomp_domain_le A B hx.1⟩,
        apply_mem_domain_of_mem_pcomp_domain hx.1⟩ -
      B ⟨A ⟨x, pcomp_domain_le B A hx.2⟩,
        apply_mem_domain_of_mem_pcomp_domain hx.2⟩ :=
  commutatorPMap_apply A B ⟨x, hx⟩

/-- Evaluation of `anticommutatorPMap A B` on a subtype witness `⟨x, hx⟩` with
`hx : x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain`. -/
theorem anticommutatorPMap_apply_mk (A B : E →ₗ.[R] E) {x : E}
    (hx : x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) :
    anticommutatorPMap A B ⟨x, hx⟩ =
      A ⟨B ⟨x, pcomp_domain_le A B hx.1⟩,
        apply_mem_domain_of_mem_pcomp_domain hx.1⟩ +
      B ⟨A ⟨x, pcomp_domain_le B A hx.2⟩,
        apply_mem_domain_of_mem_pcomp_domain hx.2⟩ :=
  anticommutatorPMap_apply A B ⟨x, hx⟩

end CommutatorAnticommutator

/-! ### 3. Heisenberg–Robertson and Heisenberg–Robertson–Schrödinger Uncertainty Principles -/

section UncertaintyPrinciples

/-- Complex-number decomposition of the modulus of `z : ℂ` in terms of `conj z - z = -2 i Im(z)`
and `conj z + z = 2 Re(z)`. -/
private theorem sqrt_norm_conj_sub_sq_add_norm_conj_add_sq (z : ℂ) :
    Real.sqrt (‖starRingEnd ℂ z - z‖ ^ 2 + ‖starRingEnd ℂ z + z‖ ^ 2) / 2 = ‖z‖ := by
  have hsq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsum : ‖starRingEnd ℂ z - z‖ ^ 2 + ‖starRingEnd ℂ z + z‖ ^ 2 = (2 * ‖z‖) ^ 2 := by
    rw [hsq, hsq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im]
    calc
      (z.re - z.re) ^ 2 + (-z.im - z.im) ^ 2 + ((z.re + z.re) ^ 2 + (-z.im + z.im) ^ 2)
        = 4 * (z.re ^ 2 + z.im ^ 2) := by ring
      _ = 4 * ‖z‖ ^ 2 := by rw [← hsq z]
      _ = (2 * ‖z‖) ^ 2 := by ring
  rw [hsum, Real.sqrt_sq (by positivity : 0 ≤ 2 * ‖z‖)]
  ring

/-- Conjugation symmetry of the commutator expectation modulus:
`‖inner ℂ (commutatorPMap A B ⟨h, hh⟩) h‖ = ‖inner ℂ h (commutatorPMap A B ⟨h, hh⟩)‖`. -/
theorem norm_inner_commutatorPMap_symm {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A B : H →ₗ.[ℂ] H) {h : H}
    (hh : h ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) :
    ‖inner ℂ (commutatorPMap A B ⟨h, hh⟩) h‖ = ‖inner ℂ h (commutatorPMap A B ⟨h, hh⟩)‖ := by
  rw [← inner_conj_symm h (commutatorPMap A B ⟨h, hh⟩), RCLike.norm_conj]

/-- Conjugation symmetry of the covariance modulus for self-adjoint operators `A` and `B`:
swapping `A h` and `B h` inside the inner product preserves the modulus of the covariance. -/
theorem norm_inner_covariance_symm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {h : H}
    (hh : h ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) :
    ‖inner ℂ (A ⟨h, pcomp_domain_le B A hh.2⟩)
        (B ⟨h, pcomp_domain_le A B hh.1⟩) -
      inner ℂ h (A ⟨h, pcomp_domain_le B A hh.2⟩) *
        inner ℂ h (B ⟨h, pcomp_domain_le A B hh.1⟩)‖ =
      ‖inner ℂ (B ⟨h, pcomp_domain_le A B hh.1⟩)
          (A ⟨h, pcomp_domain_le B A hh.2⟩) -
        inner ℂ h (A ⟨h, pcomp_domain_le B A hh.2⟩) *
          inner ℂ h (B ⟨h, pcomp_domain_le A B hh.1⟩)‖ := by
  set ha : h ∈ A.domain := pcomp_domain_le B A hh.2
  set hb : h ∈ B.domain := pcomp_domain_le A B hh.1
  have hconj :
      starRingEnd ℂ (inner ℂ (B ⟨h, hb⟩) (A ⟨h, ha⟩) -
        inner ℂ h (A ⟨h, ha⟩) * inner ℂ h (B ⟨h, hb⟩)) =
      inner ℂ (A ⟨h, ha⟩) (B ⟨h, hb⟩) -
        inner ℂ h (A ⟨h, ha⟩) * inner ℂ h (B ⟨h, hb⟩) := by
    rw [map_sub, map_mul, inner_conj_symm,
      (conj_inner_self_apply_of_isSelfAdjoint hA ha).1,
      (conj_inner_self_apply_of_isSelfAdjoint hB hb).1]
  rw [← hconj, RCLike.norm_conj]

/-- Centered inner-product covariance identity: for self-adjoint `B` and a unit vector `‖h‖ = 1`,
the inner product of the centered vectors `B h - ⟨h, B h⟩ • h` and `A h - ⟨h, A h⟩ • h` equals
`inner ℂ (B h) (A h) - inner ℂ h (A h) * inner ℂ h (B h)`. -/
theorem inner_centered_eq_covariance {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →ₗ.[ℂ] H}
    (hB : IsSelfAdjoint B) {h : H} (ha : h ∈ A.domain) (hb : h ∈ B.domain) (hnorm : ‖h‖ = 1) :
    inner ℂ (B ⟨h, hb⟩ - inner ℂ h (B ⟨h, hb⟩) • h)
        (A ⟨h, ha⟩ - inner ℂ h (A ⟨h, ha⟩) • h) =
      inner ℂ (B ⟨h, hb⟩) (A ⟨h, ha⟩) -
        inner ℂ h (A ⟨h, ha⟩) * inner ℂ h (B ⟨h, hb⟩) := by
  have hhh : inner ℂ h h = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]
    norm_num
  have hBh : inner ℂ (B ⟨h, hb⟩) h = inner ℂ h (B ⟨h, hb⟩) :=
    inner_apply_eq_of_isSelfAdjoint hB hb hb
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hhh, hBh]
  ring

/-- **Heisenberg–Robertson–Schrödinger covariance inequality.** For a self-adjoint operator `B`,
an operator `A`, and a unit vector `h ∈ (pcomp A B).domain ⊓ (pcomp B A).domain`, the modulus of
the quantum covariance is bounded above by the product of the pointwise uncertainties
`hilbertUncertainty A h _ * hilbertUncertainty B h _`. -/
theorem heisenberg_robertson_schrodinger_ineq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →ₗ.[ℂ] H}
    (hB : IsSelfAdjoint B) {h : H} (hh : h ∈ (pcomp A B).domain ⊓ (pcomp B A).domain)
    (hnorm : ‖h‖ = 1) :
    ‖inner ℂ (B ⟨h, pcomp_domain_le A B hh.1⟩)
        (A ⟨h, pcomp_domain_le B A hh.2⟩) -
      inner ℂ h (A ⟨h, pcomp_domain_le B A hh.2⟩) *
        inner ℂ h (B ⟨h, pcomp_domain_le A B hh.1⟩)‖ ≤
      hilbertUncertainty A h (pcomp_domain_le B A hh.2) *
        hilbertUncertainty B h (pcomp_domain_le A B hh.1) := by
  set ha : h ∈ A.domain := pcomp_domain_le B A hh.2
  set hb : h ∈ B.domain := pcomp_domain_le A B hh.1
  rw [← inner_centered_eq_covariance hB ha hb hnorm]
  calc
    ‖inner ℂ (B ⟨h, hb⟩ - inner ℂ h (B ⟨h, hb⟩) • h)
        (A ⟨h, ha⟩ - inner ℂ h (A ⟨h, ha⟩) • h)‖
      ≤ ‖B ⟨h, hb⟩ - inner ℂ h (B ⟨h, hb⟩) • h‖ *
          ‖A ⟨h, ha⟩ - inner ℂ h (A ⟨h, ha⟩) • h‖ :=
      norm_inner_le_norm _ _
    _ = hilbertUncertainty A h ha * hilbertUncertainty B h hb := by
      rw [hilbertUncertainty_def, hilbertUncertainty_def, mul_comm]

/-- **Schrödinger covariance-norm identity.** For self-adjoint operators `A` and `B` and any
`h ∈ (pcomp A B).domain ⊓ (pcomp B A).domain`, the covariance modulus decomposes into orthogonal
commutator and centered-anticommutator squares:
`‖⟨B h, A h⟩ - ⟨h, A h⟩ ⟨h, B h⟩‖ =`
`√(‖⟨h, [A, B] h⟩‖² + ‖⟨h, {A, B} h⟩ - 2 ⟨h, A h⟩ ⟨h, B h⟩‖²) / 2`. -/
theorem heisenberg_robertson_schrodinger_rhs_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {h : H}
    (hh : h ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) :
    ‖inner ℂ (B ⟨h, pcomp_domain_le A B hh.1⟩)
        (A ⟨h, pcomp_domain_le B A hh.2⟩) -
      inner ℂ h (A ⟨h, pcomp_domain_le B A hh.2⟩) *
        inner ℂ h (B ⟨h, pcomp_domain_le A B hh.1⟩)‖ =
      Real.sqrt
        (‖inner ℂ h (commutatorPMap A B ⟨h, hh⟩)‖ ^ 2 +
          ‖inner ℂ h (anticommutatorPMap A B ⟨h, hh⟩) -
            2 * inner ℂ h (A ⟨h, pcomp_domain_le B A hh.2⟩) *
              inner ℂ h (B ⟨h, pcomp_domain_le A B hh.1⟩)‖ ^ 2) / 2 := by
  set ha : h ∈ A.domain := pcomp_domain_le B A hh.2
  set hb : h ∈ B.domain := pcomp_domain_le A B hh.1
  set hBh : B ⟨h, hb⟩ ∈ A.domain := apply_mem_domain_of_mem_pcomp_domain hh.1
  set hAh : A ⟨h, ha⟩ ∈ B.domain := apply_mem_domain_of_mem_pcomp_domain hh.2
  set α : ℂ := inner ℂ h (A ⟨h, ha⟩)
  set β : ℂ := inner ℂ h (B ⟨h, hb⟩)
  set z : ℂ := inner ℂ (B ⟨h, hb⟩) (A ⟨h, ha⟩) - α * β
  have hAB : inner ℂ h (A ⟨B ⟨h, hb⟩, hBh⟩) = inner ℂ (A ⟨h, ha⟩) (B ⟨h, hb⟩) :=
    (inner_apply_eq_of_isSelfAdjoint hA ha hBh).symm
  have hBA : inner ℂ h (B ⟨A ⟨h, ha⟩, hAh⟩) = inner ℂ (B ⟨h, hb⟩) (A ⟨h, ha⟩) :=
    (inner_apply_eq_of_isSelfAdjoint hB hb hAh).symm
  have hconj_z : starRingEnd ℂ z = inner ℂ (A ⟨h, ha⟩) (B ⟨h, hb⟩) - α * β := by
    dsimp [z]
    rw [map_sub, map_mul, inner_conj_symm,
      (conj_inner_self_apply_of_isSelfAdjoint hA ha).1,
      (conj_inner_self_apply_of_isSelfAdjoint hB hb).1]
  have hcomm : inner ℂ h (commutatorPMap A B ⟨h, hh⟩) = starRingEnd ℂ z - z :=
    (congrArg (inner ℂ h) (commutatorPMap_apply A B ⟨h, hh⟩)).trans <| by
      rw [inner_sub_right, hAB, hBA, hconj_z]
      dsimp [z]
      ring
  have hanticomm :
      inner ℂ h (anticommutatorPMap A B ⟨h, hh⟩) - 2 * α * β = starRingEnd ℂ z + z :=
    (congrArg (fun u ↦ inner ℂ h u - 2 * α * β)
      (anticommutatorPMap_apply A B ⟨h, hh⟩)).trans <| by
      rw [inner_add_right, hAB, hBA, hconj_z]
      dsimp [z]
      ring
  have hrad :
      ‖inner ℂ h (commutatorPMap A B ⟨h, hh⟩)‖ ^ 2 +
        ‖inner ℂ h (anticommutatorPMap A B ⟨h, hh⟩) - 2 * α * β‖ ^ 2 =
      ‖starRingEnd ℂ z - z‖ ^ 2 + ‖starRingEnd ℂ z + z‖ ^ 2 :=
    congrArg₂ (· + ·) (congrArg (fun w ↦ ‖w‖ ^ 2) hcomm)
      (congrArg (fun w ↦ ‖w‖ ^ 2) hanticomm)
  exact (sqrt_norm_conj_sub_sq_add_norm_conj_add_sq z).symm.trans
    (congrArg (fun r ↦ Real.sqrt r / 2) hrad.symm)

/-- Direct Schrödinger lower bound in terms of commutator and centered-anticommutator expectations
for self-adjoint operators `A` and `B` at a unit vector `‖h‖ = 1`. -/
theorem heisenberg_robertson_schrodinger_sqrt_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {h : H}
    (hh : h ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) (hnorm : ‖h‖ = 1) :
    Real.sqrt
        (‖inner ℂ h (commutatorPMap A B ⟨h, hh⟩)‖ ^ 2 +
          ‖inner ℂ h (anticommutatorPMap A B ⟨h, hh⟩) -
            2 * inner ℂ h (A ⟨h, pcomp_domain_le B A hh.2⟩) *
              inner ℂ h (B ⟨h, pcomp_domain_le A B hh.1⟩)‖ ^ 2) / 2 ≤
      hilbertUncertainty A h (pcomp_domain_le B A hh.2) *
        hilbertUncertainty B h (pcomp_domain_le A B hh.1) :=
  (heisenberg_robertson_schrodinger_rhs_eq hA hB hh).symm.trans_le
    (heisenberg_robertson_schrodinger_ineq hB hh hnorm)

/-- **Heisenberg–Robertson–Schrödinger Uncertainty Principle.** For self-adjoint operators
`A B : H →ₗ.[ℂ] H` on a complex Hilbert space `H` and any unit vector
`h ∈ (pcomp A B).domain ⊓ (pcomp B A).domain`, the product `Δ_h(A) Δ_h(B)` dominates the covariance
modulus, which equals half the root-sum-square of the commutator and centered-anticommutator
expectations. -/
theorem heisenberg_robertson_schrodinger_uncertainty {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {h : H}
    (hh : h ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) (hnorm : ‖h‖ = 1) :
    ‖inner ℂ (B ⟨h, pcomp_domain_le A B hh.1⟩)
        (A ⟨h, pcomp_domain_le B A hh.2⟩) -
      inner ℂ h (A ⟨h, pcomp_domain_le B A hh.2⟩) *
        inner ℂ h (B ⟨h, pcomp_domain_le A B hh.1⟩)‖ ≤
      hilbertUncertainty A h (pcomp_domain_le B A hh.2) *
        hilbertUncertainty B h (pcomp_domain_le A B hh.1) ∧
    ‖inner ℂ (B ⟨h, pcomp_domain_le A B hh.1⟩)
        (A ⟨h, pcomp_domain_le B A hh.2⟩) -
      inner ℂ h (A ⟨h, pcomp_domain_le B A hh.2⟩) *
        inner ℂ h (B ⟨h, pcomp_domain_le A B hh.1⟩)‖ =
      Real.sqrt
        (‖inner ℂ h (commutatorPMap A B ⟨h, hh⟩)‖ ^ 2 +
          ‖inner ℂ h (anticommutatorPMap A B ⟨h, hh⟩) -
            2 * inner ℂ h (A ⟨h, pcomp_domain_le B A hh.2⟩) *
              inner ℂ h (B ⟨h, pcomp_domain_le A B hh.1⟩)‖ ^ 2) / 2 :=
  ⟨heisenberg_robertson_schrodinger_ineq hB hh hnorm,
    heisenberg_robertson_schrodinger_rhs_eq hA hB hh⟩

/-- Upper quadratic-mean bound in the Heisenberg–Robertson chain:
`(1 / 4) * (Δ_h(A) + Δ_h(B)) ^ 2 ≤ (1 / 2) * (Δ_h(A) ^ 2 + Δ_h(B) ^ 2)`. -/
theorem heisenberg_robertson_quarter_add_sq_le_half_add_sq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A B : H →ₗ.[ℂ] H) (h : H) (ha : h ∈ A.domain) (hb : h ∈ B.domain) :
    (1 / 4 : ℝ) * (hilbertUncertainty A h ha + hilbertUncertainty B h hb) ^ 2 ≤
      (1 / 2 : ℝ) * (hilbertUncertainty A h ha ^ 2 + hilbertUncertainty B h hb ^ 2) := by
  nlinarith [sq_nonneg (hilbertUncertainty A h ha - hilbertUncertainty B h hb)]

/-- Arithmetic–geometric mean bound in the Heisenberg–Robertson chain:
`Δ_h(A) * Δ_h(B) ≤ (1 / 4) * (Δ_h(A) + Δ_h(B)) ^ 2`. -/
theorem heisenberg_robertson_mul_le_quarter_add_sq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A B : H →ₗ.[ℂ] H) (h : H) (ha : h ∈ A.domain) (hb : h ∈ B.domain) :
    hilbertUncertainty A h ha * hilbertUncertainty B h hb ≤
      (1 / 4 : ℝ) * (hilbertUncertainty A h ha + hilbertUncertainty B h hb) ^ 2 := by
  nlinarith [sq_nonneg (hilbertUncertainty A h ha - hilbertUncertainty B h hb)]

/-- **Robertson commutator bound.** For self-adjoint operators `A` and `B` on a complex Hilbert
space `H` and any unit vector `h ∈ (pcomp A B).domain ⊓ (pcomp B A).domain`,
`(1 / 2) * ‖inner ℂ h (commutatorPMap A B ⟨h, hh⟩)‖ ≤ Δ_h(A) * Δ_h(B)`. -/
theorem heisenberg_robertson_commutator_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {h : H}
    (hh : h ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) (hnorm : ‖h‖ = 1) :
    (1 / 2 : ℝ) * ‖inner ℂ h (commutatorPMap A B ⟨h, hh⟩)‖ ≤
      hilbertUncertainty A h (pcomp_domain_le B A hh.2) *
        hilbertUncertainty B h (pcomp_domain_le A B hh.1) := by
  have hle_sqrt :
      ‖inner ℂ h (commutatorPMap A B ⟨h, hh⟩)‖ ≤
        Real.sqrt
          (‖inner ℂ h (commutatorPMap A B ⟨h, hh⟩)‖ ^ 2 +
            ‖inner ℂ h (anticommutatorPMap A B ⟨h, hh⟩) -
              2 * inner ℂ h (A ⟨h, pcomp_domain_le B A hh.2⟩) *
                inner ℂ h (B ⟨h, pcomp_domain_le A B hh.1⟩)‖ ^ 2) :=
    calc
      ‖inner ℂ h (commutatorPMap A B ⟨h, hh⟩)‖
        = Real.sqrt (‖inner ℂ h (commutatorPMap A B ⟨h, hh⟩)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt
            (‖inner ℂ h (commutatorPMap A B ⟨h, hh⟩)‖ ^ 2 +
              ‖inner ℂ h (anticommutatorPMap A B ⟨h, hh⟩) -
                2 * inner ℂ h (A ⟨h, pcomp_domain_le B A hh.2⟩) *
                  inner ℂ h (B ⟨h, pcomp_domain_le A B hh.1⟩)‖ ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hsch := heisenberg_robertson_schrodinger_sqrt_le hA hB hh hnorm
  linarith

/-- **Heisenberg–Robertson Uncertainty Principle.** For self-adjoint operators `A B : H →ₗ.[ℂ] H`
on a complex Hilbert space `H` and any unit vector `h ∈ (pcomp A B).domain ⊓ (pcomp B A).domain`,
we have the complete three-link chain
`1/2 |⟨[A, B] h, h⟩| ≤ Δ_h(A) Δ_h(B) ≤ 1/4 (Δ_h(A) + Δ_h(B))² ≤ 1/2 (Δ_h(A)² + Δ_h(B)²)`. -/
theorem heisenberg_robertson_uncertainty {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {h : H}
    (hh : h ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) (hnorm : ‖h‖ = 1) :
    (1 / 4 : ℝ) *
        (hilbertUncertainty A h (pcomp_domain_le B A hh.2) +
          hilbertUncertainty B h (pcomp_domain_le A B hh.1)) ^ 2 ≤
      (1 / 2 : ℝ) *
        (hilbertUncertainty A h (pcomp_domain_le B A hh.2) ^ 2 +
          hilbertUncertainty B h (pcomp_domain_le A B hh.1) ^ 2) ∧
    hilbertUncertainty A h (pcomp_domain_le B A hh.2) *
        hilbertUncertainty B h (pcomp_domain_le A B hh.1) ≤
      (1 / 4 : ℝ) *
        (hilbertUncertainty A h (pcomp_domain_le B A hh.2) +
          hilbertUncertainty B h (pcomp_domain_le A B hh.1)) ^ 2 ∧
    (1 / 2 : ℝ) * ‖inner ℂ h (commutatorPMap A B ⟨h, hh⟩)‖ ≤
      hilbertUncertainty A h (pcomp_domain_le B A hh.2) *
        hilbertUncertainty B h (pcomp_domain_le A B hh.1) :=
  ⟨heisenberg_robertson_quarter_add_sq_le_half_add_sq A B h
      (pcomp_domain_le B A hh.2) (pcomp_domain_le A B hh.1),
    heisenberg_robertson_mul_le_quarter_add_sq A B h
      (pcomp_domain_le B A hh.2) (pcomp_domain_le A B hh.1),
    heisenberg_robertson_commutator_le hA hB hh hnorm⟩

end UncertaintyPrinciples

/-! ### 4. Non-Degenerate Unbounded Hilbert-Space Witness on $\ell^2(\mathbb{N}, \mathbb{C})$ -/

section UnboundedWitness

/-- Standard basis vector $e_n \in \ell^2(\mathbb{N}, \mathbb{C})$ supported at index `n`. -/
private abbrev witnessBasis (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)

private theorem inner_witnessBasis_left (n : ℕ) (u : lp (fun _ : ℕ ↦ ℂ) 2) :
    inner ℂ (witnessBasis n) u = u n := by
  rw [witnessBasis, lp.inner_single_left]
  simp

private theorem inner_witnessBasis_right (n : ℕ) (u : lp (fun _ : ℕ ↦ ℂ) 2) :
    inner ℂ u (witnessBasis n) = starRingEnd ℂ (u n) := by
  rw [witnessBasis, lp.inner_single_right]
  simp

private theorem inner_witnessBasis (m n : ℕ) :
    inner ℂ (witnessBasis m) (witnessBasis n) = if m = n then 1 else 0 := by
  rw [inner_witnessBasis_left, witnessBasis, lp.single_apply]
  split_ifs with h
  · subst h
    simp
  · exact Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℂ) h (1 : ℂ)

private theorem norm_witnessBasis (n : ℕ) : ‖witnessBasis n‖ = 1 := by
  have hsq : ‖witnessBasis n‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_witnessBasis]
    simp
  have hnn : 0 ≤ ‖witnessBasis n‖ := norm_nonneg _
  nlinarith

/-- The unbounded diagonal number operator $(A u)_n = n u_n$ on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
def witnessUnboundedDiag : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ (n : ℂ))

/-- Explicit equational unfolding of `witnessUnboundedDiag`. -/
theorem witnessUnboundedDiag_def :
    witnessUnboundedDiag = MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ (n : ℂ)) :=
  rfl

/-- The unbounded diagonal number operator `witnessUnboundedDiag` is self-adjoint on
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isSelfAdjoint_witnessUnboundedDiag : IsSelfAdjoint witnessUnboundedDiag :=
  MeasureTheory.isSelfAdjoint_lpDiagonalOp_nat

/-- `witnessUnboundedDiag` is genuinely unbounded: viewed as a map from its normed domain submodule
into `lp (fun _ : ℕ ↦ ℂ) 2`, it is not globally Lipschitz (`¬ Metric.IsLipschitz`). -/
theorem not_isLipschitz_witnessUnboundedDiag : ¬ Metric.IsLipschitz witnessUnboundedDiag := by
  intro hLip
  obtain ⟨L, hL₀, hL⟩ := Metric.isLipschitz_iff_exists_real.mp hLip
  obtain ⟨n, hn⟩ := exists_nat_gt L
  have hmem : witnessBasis n ∈ witnessUnboundedDiag.domain :=
    MeasureTheory.lpDiagonalOp_single_mem (fun k : ℕ ↦ (k : ℂ)) n 1
  set en : witnessUnboundedDiag.domain := ⟨witnessBasis n, hmem⟩
  have hbound := hL en 0
  have hAen : witnessUnboundedDiag en = (n : ℂ) • witnessBasis n :=
    MeasureTheory.lpDiagonalOp_single (fun k : ℕ ↦ (k : ℂ)) n 1
  have hen_norm : ‖en‖ = 1 := norm_witnessBasis n
  rw [witnessUnboundedDiag.map_zero, dist_zero_right, dist_zero_right, hen_norm,
    hAen, norm_smul, Complex.norm_natCast, norm_witnessBasis, mul_one, mul_one] at hbound
  linarith

/-- Bounded continuous linear operator on `lp (fun _ : ℕ ↦ ℂ) 2` swapping coordinates `0` and `1`
and annihilating all coordinates `n ≥ 2`. -/
def witnessSwapCLM : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (innerSL ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))).smulRight
    (lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ)) +
  (innerSL ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ))).smulRight
    (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))

/-- Explicit equational unfolding of `witnessSwapCLM`. -/
theorem witnessSwapCLM_def :
    witnessSwapCLM =
      (innerSL ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))).smulRight
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ)) +
      (innerSL ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ))).smulRight
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) :=
  rfl

private theorem witnessSwapCLM_apply (u : lp (fun _ : ℕ ↦ ℂ) 2) :
    witnessSwapCLM u = u 0 • witnessBasis 1 + u 1 • witnessBasis 0 := by
  change (inner ℂ (witnessBasis 0) u) • witnessBasis 1 +
      (inner ℂ (witnessBasis 1) u) • witnessBasis 0 =
    u 0 • witnessBasis 1 + u 1 • witnessBasis 0
  rw [inner_witnessBasis_left, inner_witnessBasis_left]

private theorem witnessSwapCLM_basis_zero :
    witnessSwapCLM (witnessBasis 0) = witnessBasis 1 := by
  rw [witnessSwapCLM_apply, witnessBasis, lp.single_apply, lp.single_apply]
  simp

private theorem witnessSwapCLM_basis_one :
    witnessSwapCLM (witnessBasis 1) = witnessBasis 0 := by
  rw [witnessSwapCLM_apply, witnessBasis, lp.single_apply, lp.single_apply]
  simp

/-- `witnessSwapCLM` equals its Hilbert-space adjoint. -/
theorem witnessSwapCLM_adjoint : ContinuousLinearMap.adjoint witnessSwapCLM = witnessSwapCLM := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [witnessSwapCLM_apply, witnessSwapCLM_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    inner_witnessBasis_left, inner_witnessBasis_left,
    inner_witnessBasis_right, inner_witnessBasis_right]
  ring

/-- The coordinate-swap partial linear operator `witnessSwapCLM.toLinearMap.toPMap ⊤` defined on
the whole space `⊤ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)`. -/
def witnessSwapPMap : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  witnessSwapCLM.toLinearMap.toPMap ⊤

/-- Explicit equational unfolding of `witnessSwapPMap`. -/
theorem witnessSwapPMap_def : witnessSwapPMap = witnessSwapCLM.toLinearMap.toPMap ⊤ :=
  rfl

/-- The domain of `witnessSwapPMap` is `⊤`. -/
@[simp, grind =]
theorem witnessSwapPMap_domain : witnessSwapPMap.domain = ⊤ :=
  rfl

/-- `witnessSwapPMap` is a self-adjoint partial linear map on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isSelfAdjoint_witnessSwapPMap : IsSelfAdjoint witnessSwapPMap := by
  rw [LinearPMap.isSelfAdjoint_def, witnessSwapPMap_def]
  have hdense : Dense ((⊤ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    simp [dense_univ]
  change (witnessSwapCLM.toPMap ⊤)† = witnessSwapCLM.toPMap ⊤
  rw [witnessSwapCLM.toPMap_adjoint_eq_adjoint_toPMap_of_dense hdense, witnessSwapCLM_adjoint]

/-- Normalized witness state $h = \frac{1}{\sqrt{2}} e_0 + \frac{i}{\sqrt{2}} e_1$ in
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
def witnessState : lp (fun _ : ℕ ↦ ℂ) 2 :=
  (1 / (Real.sqrt 2 : ℂ)) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) +
    (Complex.I / (Real.sqrt 2 : ℂ)) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ)

/-- Explicit equational unfolding of `witnessState`. -/
theorem witnessState_def :
    witnessState =
      (1 / (Real.sqrt 2 : ℂ)) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) +
        (Complex.I / (Real.sqrt 2 : ℂ)) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ) :=
  rfl

/-- `witnessState` has unit norm `‖witnessState‖ = 1` in `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem norm_witnessState : ‖witnessState‖ = 1 := by
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hsqrt_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have h00 : inner ℂ (witnessBasis 0) (witnessBasis 0) = 1 := by
    rw [inner_witnessBasis]; simp
  have h11 : inner ℂ (witnessBasis 1) (witnessBasis 1) = 1 := by
    rw [inner_witnessBasis]; simp
  have h01 : inner ℂ (witnessBasis 0) (witnessBasis 1) = 0 := by
    rw [inner_witnessBasis]; simp
  have h10 : inner ℂ (witnessBasis 1) (witnessBasis 0) = 0 := by
    rw [inner_witnessBasis]; simp
  have hinner : inner ℂ witnessState witnessState = 1 := by
    change inner ℂ
        ((1 / (Real.sqrt 2 : ℂ)) • witnessBasis 0 +
          (Complex.I / (Real.sqrt 2 : ℂ)) • witnessBasis 1)
        ((1 / (Real.sqrt 2 : ℂ)) • witnessBasis 0 +
          (Complex.I / (Real.sqrt 2 : ℂ)) • witnessBasis 1) = 1
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      h00, h11, h01, h10, map_div₀, map_div₀, map_one, Complex.conj_ofReal, Complex.conj_I]
    field_simp [hsqrt_ne]
    rw [hsqrt_sq]
    norm_num
  have hsq : ‖witnessState‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
    norm_num
  have hnn : 0 ≤ ‖witnessState‖ := norm_nonneg _
  nlinarith

/-- `witnessState` belongs to the joint composition domain
`(pcomp witnessUnboundedDiag witnessSwapPMap).domain ⊓
  (pcomp witnessSwapPMap witnessUnboundedDiag).domain`. -/
theorem witnessState_mem_inter_domain :
    witnessState ∈
      (pcomp witnessUnboundedDiag witnessSwapPMap).domain ⊓
        (pcomp witnessSwapPMap witnessUnboundedDiag).domain := by
  have he0 : witnessBasis 0 ∈ witnessUnboundedDiag.domain :=
    MeasureTheory.lpDiagonalOp_single_mem (fun n : ℕ ↦ (n : ℂ)) 0 1
  have he1 : witnessBasis 1 ∈ witnessUnboundedDiag.domain :=
    MeasureTheory.lpDiagonalOp_single_mem (fun n : ℕ ↦ (n : ℂ)) 1 1
  have hhA : witnessState ∈ witnessUnboundedDiag.domain :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1)
  refine ⟨mem_pcomp_domain.mpr ⟨Submodule.mem_top, ?_⟩,
    mem_pcomp_domain.mpr ⟨hhA, Submodule.mem_top⟩⟩
  have hBh :
      witnessSwapPMap ⟨witnessState, Submodule.mem_top⟩ =
        (1 / (Real.sqrt 2 : ℂ)) • witnessBasis 1 +
          (Complex.I / (Real.sqrt 2 : ℂ)) • witnessBasis 0 := by
    change witnessSwapCLM
        ((1 / (Real.sqrt 2 : ℂ)) • witnessBasis 0 +
          (Complex.I / (Real.sqrt 2 : ℂ)) • witnessBasis 1) = _
    rw [map_add, map_smul, map_smul, witnessSwapCLM_basis_zero, witnessSwapCLM_basis_one]
  rw [hBh]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ he1) (Submodule.smul_mem _ _ he0)

/-- Exact commutator expectation on the unbounded witness:
`inner ℂ witnessState (commutatorPMap witnessUnboundedDiag witnessSwapPMap ⟨witnessState, _⟩) = -I`.
-/
theorem inner_witnessState_commutator :
    inner ℂ witnessState
        (commutatorPMap witnessUnboundedDiag witnessSwapPMap
          ⟨witnessState, witnessState_mem_inter_domain⟩) =
      -Complex.I := by
  set c0 : ℂ := 1 / (Real.sqrt 2 : ℂ)
  set c1 : ℂ := Complex.I / (Real.sqrt 2 : ℂ)
  have he0 : witnessBasis 0 ∈ witnessUnboundedDiag.domain :=
    MeasureTheory.lpDiagonalOp_single_mem (fun n : ℕ ↦ (n : ℂ)) 0 1
  have he1 : witnessBasis 1 ∈ witnessUnboundedDiag.domain :=
    MeasureTheory.lpDiagonalOp_single_mem (fun n : ℕ ↦ (n : ℂ)) 1 1
  have hAe0 : witnessUnboundedDiag ⟨witnessBasis 0, he0⟩ = 0 := by
    change MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ (n : ℂ)) ⟨lp.single 2 0 1, he0⟩ = 0
    rw [MeasureTheory.lpDiagonalOp_single]
    simp
  have hAe1 : witnessUnboundedDiag ⟨witnessBasis 1, he1⟩ = witnessBasis 1 := by
    change MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ (n : ℂ)) ⟨lp.single 2 1 1, he1⟩ =
      lp.single 2 1 1
    rw [MeasureTheory.lpDiagonalOp_single]
    simp
  have hBh_eq :
      witnessSwapPMap ⟨witnessState,
          pcomp_domain_le witnessUnboundedDiag witnessSwapPMap
            witnessState_mem_inter_domain.1⟩ =
        c0 • witnessBasis 1 + c1 • witnessBasis 0 := by
    change witnessSwapCLM (c0 • witnessBasis 0 + c1 • witnessBasis 1) = _
    rw [map_add, map_smul, map_smul, witnessSwapCLM_basis_zero, witnessSwapCLM_basis_one]
  have hAh_eq :
      witnessUnboundedDiag ⟨witnessState,
          pcomp_domain_le witnessSwapPMap witnessUnboundedDiag
            witnessState_mem_inter_domain.2⟩ =
        c1 • witnessBasis 1 := by
    have hsub :
        (⟨witnessState,
            pcomp_domain_le witnessSwapPMap witnessUnboundedDiag
              witnessState_mem_inter_domain.2⟩ : witnessUnboundedDiag.domain) =
          c0 • ⟨witnessBasis 0, he0⟩ + c1 • ⟨witnessBasis 1, he1⟩ :=
      Subtype.ext rfl
    rw [hsub, witnessUnboundedDiag.map_add, witnessUnboundedDiag.map_smul,
      witnessUnboundedDiag.map_smul, hAe0, hAe1, smul_zero, zero_add]
  have hABh_eq :
      witnessUnboundedDiag
        ⟨witnessSwapPMap ⟨witnessState,
            pcomp_domain_le witnessUnboundedDiag witnessSwapPMap
              witnessState_mem_inter_domain.1⟩,
          apply_mem_domain_of_mem_pcomp_domain
            witnessState_mem_inter_domain.1⟩ =
        c0 • witnessBasis 1 := by
    have hsub :
        (⟨witnessSwapPMap ⟨witnessState,
              pcomp_domain_le witnessUnboundedDiag witnessSwapPMap
                witnessState_mem_inter_domain.1⟩,
            apply_mem_domain_of_mem_pcomp_domain
              witnessState_mem_inter_domain.1⟩ : witnessUnboundedDiag.domain) =
          c0 • ⟨witnessBasis 1, he1⟩ + c1 • ⟨witnessBasis 0, he0⟩ :=
      Subtype.ext hBh_eq
    rw [hsub, witnessUnboundedDiag.map_add, witnessUnboundedDiag.map_smul,
      witnessUnboundedDiag.map_smul, hAe1, hAe0, smul_zero, add_zero]
  have hBAh_eq :
      witnessSwapPMap
        ⟨witnessUnboundedDiag ⟨witnessState,
            pcomp_domain_le witnessSwapPMap witnessUnboundedDiag
              witnessState_mem_inter_domain.2⟩,
          apply_mem_domain_of_mem_pcomp_domain
            witnessState_mem_inter_domain.2⟩ =
        c1 • witnessBasis 0 := by
    change witnessSwapCLM
        (witnessUnboundedDiag ⟨witnessState,
          pcomp_domain_le witnessSwapPMap witnessUnboundedDiag
            witnessState_mem_inter_domain.2⟩) =
      c1 • witnessBasis 0
    rw [hAh_eq, map_smul, witnessSwapCLM_basis_one]
  have hcomm_eq :
      commutatorPMap witnessUnboundedDiag witnessSwapPMap
          ⟨witnessState, witnessState_mem_inter_domain⟩ =
        c0 • witnessBasis 1 - c1 • witnessBasis 0 :=
    (commutatorPMap_apply witnessUnboundedDiag witnessSwapPMap
      ⟨witnessState, witnessState_mem_inter_domain⟩).trans (by rw [hABh_eq, hBAh_eq])
  refine (congrArg (inner ℂ witnessState) hcomm_eq).trans ?_
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hsqrt_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have h00 : inner ℂ (witnessBasis 0) (witnessBasis 0) = 1 := by
    rw [inner_witnessBasis]; simp
  have h11 : inner ℂ (witnessBasis 1) (witnessBasis 1) = 1 := by
    rw [inner_witnessBasis]; simp
  have h01 : inner ℂ (witnessBasis 0) (witnessBasis 1) = 0 := by
    rw [inner_witnessBasis]; simp
  have h10 : inner ℂ (witnessBasis 1) (witnessBasis 0) = 0 := by
    rw [inner_witnessBasis]; simp
  change inner ℂ (c0 • witnessBasis 0 + c1 • witnessBasis 1)
      (c0 • witnessBasis 1 - c1 • witnessBasis 0) = -Complex.I
  rw [inner_add_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    h00, h11, h01, h10]
  dsimp [c0, c1]
  rw [map_div₀, map_div₀, map_one, Complex.conj_ofReal, Complex.conj_I]
  field_simp [hsqrt_ne]
  rw [hsqrt_sq]
  ring

/-- The commutator expectation at `witnessState` has strictly positive modulus (`= 1 > 0`). -/
theorem norm_inner_witnessState_commutator_pos :
    0 < ‖inner ℂ witnessState
      (commutatorPMap witnessUnboundedDiag witnessSwapPMap
        ⟨witnessState, witnessState_mem_inter_domain⟩)‖ := by
  have hval := congrArg norm inner_witnessState_commutator
  rw [norm_neg, Complex.norm_I] at hval
  exact hval.symm ▸ zero_lt_one

/-- **Non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{C})$.** There exist two self-adjoint
partial linear operators `A, B` on `lp (fun _ : ℕ ↦ ℂ) 2` such that `A` is genuinely unbounded
(`¬ Metric.IsLipschitz A`), together with a unit vector `h` in
`(pcomp A B).domain ⊓ (pcomp B A).domain` where the commutator expectation is strictly nonzero,
witnessing strict positivity of the Heisenberg–Robertson and Heisenberg–Robertson–Schrödinger lower
bounds outside bounded operator theory. -/
theorem exists_unbounded_selfAdjoint_noncommuting_witness :
    ∃ (A B : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (h : lp (fun _ : ℕ ↦ ℂ) 2)
      (hh : h ∈ (pcomp A B).domain ⊓ (pcomp B A).domain),
      IsSelfAdjoint A ∧ ¬ Metric.IsLipschitz A ∧ IsSelfAdjoint B ∧ ‖h‖ = 1 ∧
        0 < ‖inner ℂ h (commutatorPMap A B ⟨h, hh⟩)‖ :=
  ⟨witnessUnboundedDiag, witnessSwapPMap, witnessState, witnessState_mem_inter_domain,
    isSelfAdjoint_witnessUnboundedDiag, not_isLipschitz_witnessUnboundedDiag,
    isSelfAdjoint_witnessSwapPMap, norm_witnessState, norm_inner_witnessState_commutator_pos⟩

end UnboundedWitness

end Papers.arxiv_2403_17946

end
