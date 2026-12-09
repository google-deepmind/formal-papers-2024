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

public import Papers.arxiv_2403_17946.HilbertUncertainty
public import Papers.arxiv_2403_17946.PointedLipschitz

/-!
# Functional Uncertainty Principles on Complex Normed Spaces and Hilbert-Space Reduction

This module formalizes the functional Banach-space uncertainty principles and the reduction to the
Hilbert-space Heisenberg--Robertson--Schrödinger uncertainty principle from Section 2 of
K. Mahesh Krishna, *Nonlinear Heisenberg-Robertson-Schrodinger Uncertainty Principle*
(`arXiv:2403.17946v3`), under standard Lean axioms.

Given a complex normed space $\mathcal{X}$ with continuous dual $\mathcal{X}^*$ (`StrongDual ℂ X`)
and possibly unbounded linear operators $A : \mathcal{D}(A) \to \mathcal{X}$ and
$B : \mathcal{D}(B) \to \mathcal{X}$ (`X →ₗ.[ℂ] X`), we formalize:

1. The primal functional uncertainty $\Delta(A, x, f) = \|A x - f(A x) x\|$
   (`functionalPrimalUncertainty`), including the linear sign-symmetry identity
   $\Delta(A, -x, f) = \Delta(A, x, -f) = \|A x + f(A x) x\|$.
2. Both the finite real-norm dual uncertainty $\nabla(f, A, x) = \|f \circ A - f(A x) f\|$
   (`functionalDualUncertainty`) when $f \circ A$ is continuous on $\mathcal{D}(A)$ (i.e.,
   $f \in \mathcal{D}(A^*)$), together with isometric bridges to Weaver's pointed Lipschitz space
   `PointedLipschitz` (`PointedLipschitz.lean`), and the unconditional extended (`ℝ≥0∞`) dual
   uncertainty `eFunctionalDualUncertainty` and operator-composition norm `eCompDualNorm` valid for
   arbitrary partial linear operators without continuity assumptions.
3. Unconditional `ℝ≥0∞`, finite real-norm `ℝ`, and bounded `ContinuousLinearMap` formulations of
   the functional Heisenberg--Robertson--Schrödinger uncertainty chain, the functional commutator
   uncertainty inequality, and the functional anticommutator uncertainty equality and inequality.
4. The Hilbert-space specialization $f(u) = \langle u, h \rangle_{\mathrm{paper}} =
   \langle h, u \rangle_{\mathbb{C}}$ (`innerSL ℂ h`), proving directly from
   `functional_hrs_uncertainty` that the classical Heisenberg--Robertson--Schrödinger uncertainty
   principle holds for arbitrary unbounded self-adjoint operators, and contrasting
   `¬ Metric.IsLipschitz witnessUnboundedDiag` against continuity of
   `innerSL ℂ witnessState ∘ witnessUnboundedDiag` on $\ell^2(\mathbb{N}, \mathbb{C})$.
5. A concrete non-Hilbert Banach-space witness on $\ell^\infty(\mathrm{Fin}\,2, \mathbb{C})$
   (`Fin 2 → ℂ`) certifying failure of the parallelogram law alongside strict positivity of the
   functional covariance, commutator, and anticommutator lower bounds.

## Main declarations

* `Papers.arxiv_2403_17946.functionalPrimalUncertainty`,
  `Papers.arxiv_2403_17946.functionalPrimalUncertainty_neg_point_eq_neg_functional`: primal
  functional uncertainty $\Delta(A, x, f)$ and linear sign-symmetry identity.
* `Papers.arxiv_2403_17946.compStrongDual`,
  `Papers.arxiv_2403_17946.functionalDualDeviationCLM`,
  `Papers.arxiv_2403_17946.functionalDualUncertainty`,
  `Papers.arxiv_2403_17946.norm_ofContinuousLinearMap_functionalDualDeviationCLM`,
  `Papers.arxiv_2403_17946.functionalPrimalUncertainty_eq_primalUncertainty`,
  `Papers.arxiv_2403_17946.functionalDualUncertainty_eq_dualUncertainty`: finite real-norm dual
  uncertainty and isometric bridges to `PointedLipschitz`.
* `Papers.arxiv_2403_17946.eFunctionalDualUncertainty`,
  `Papers.arxiv_2403_17946.eCompDualNorm`,
  `Papers.arxiv_2403_17946.eFunctionalDualUncertainty_eq_ofReal`,
  `Papers.arxiv_2403_17946.eCompDualNorm_eq_ofReal`: unconditional `ℝ≥0∞` dual uncertainty and
  composition norm and their exact agreement with the real operator norms under continuity.
* `Papers.arxiv_2403_17946.functional_hrs_uncertainty_ennreal`,
  `Papers.arxiv_2403_17946.functional_commutator_uncertainty_ennreal`,
  `Papers.arxiv_2403_17946.functional_anticommutator_uncertainty_ennreal`,
  `Papers.arxiv_2403_17946.functional_hrs_uncertainty`,
  `Papers.arxiv_2403_17946.functional_commutator_uncertainty`,
  `Papers.arxiv_2403_17946.functional_anticommutator_uncertainty`,
  `Papers.arxiv_2403_17946.bounded_functional_hrs_uncertainty`,
  `Papers.arxiv_2403_17946.bounded_functional_commutator_uncertainty`,
  `Papers.arxiv_2403_17946.bounded_functional_anticommutator_uncertainty`: functional
  uncertainty principles in `ℝ≥0∞`, in `ℝ`, and for bounded linear operators.
* `Papers.arxiv_2403_17946.continuous_innerSL_comp_of_isSelfAdjoint`,
  `Papers.arxiv_2403_17946.functionalPrimalUncertainty_innerSL_eq`,
  `Papers.arxiv_2403_17946.functionalDualUncertainty_innerSL_eq`,
  `Papers.arxiv_2403_17946.norm_innerSL_pcomp_sub_eq_covariance`,
  `Papers.arxiv_2403_17946.hrs_from_functional_uncertainty`,
  `Papers.arxiv_2403_17946.continuous_innerSL_witnessState_comp_witnessUnboundedDiag`: deduction
  of the Hilbert-space Heisenberg--Robertson--Schrödinger uncertainty principle from the functional
  uncertainty principle.
* `Papers.arxiv_2403_17946.exists_parallelogram_law_failure_fin2_complex`,
  `Papers.arxiv_2403_17946.exists_nonHilbert_functional_uncertainty_witness`: non-Hilbert
  Banach-space witness on `Fin 2 → ℂ`.

## Source correspondence

* `HEISENBERG.tex`, Section 2 (lines 186–230):
  - Corollary 2.4 (Functional Heisenberg--Robertson--Schrödinger Uncertainty Principle,
    lines 186–193): `functional_hrs_uncertainty_ennreal`, `functional_hrs_uncertainty`,
    `bounded_functional_hrs_uncertainty`.
  - Corollary 2.5 (Functional commutator uncertainty inequality, lines 194–199):
    `functional_commutator_uncertainty_ennreal`, `functional_commutator_uncertainty`,
    `bounded_functional_commutator_uncertainty`.
  - Corollary 2.6 (Functional anticommutator uncertainty equality and inequality, lines 200–206):
    `functionalPrimalUncertainty_neg_point_eq_neg_functional`,
    `functional_anticommutator_uncertainty_ennreal`, `functional_anticommutator_uncertainty`,
    `bounded_functional_anticommutator_uncertainty`.
  - Corollary 2.7 (Deduction of Theorem 1.2, lines 207–230): `innerSL_apply_self_of_norm_eq_one`,
    `continuous_innerSL_comp_of_isSelfAdjoint`, `functionalPrimalUncertainty_innerSL_eq`,
    `functionalDualUncertainty_innerSL_eq`, `norm_innerSL_pcomp_sub_eq_covariance`,
    `hrs_from_functional_uncertainty`.

## Formalization Notes

For possibly unbounded linear operators $A : \mathcal{D}(A) \to \mathcal{X}$ and
$B : \mathcal{D}(B) \to \mathcal{X}$, the real-valued bounds in Corollaries 2.4–2.6 require
continuity of $f \circ A$ (and $f \circ B$) on the operator domains, which is characterized as the
exact finiteness condition of the unconditional `ℝ≥0∞` bounds. In Corollary 2.7, unbounded
self-adjoint operators are not globally Lipschitz (`not_isLipschitz_witnessUnboundedDiag`), so
`hrs_from_functional_uncertainty` deduces Theorem 1.2 directly from Corollary 2.4 via
`continuous_innerSL_comp_of_isSelfAdjoint`. See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped ComplexConjugate ENNReal NNReal LinearPMap

namespace Papers.arxiv_2403_17946

open PaperLib.LinearPMap
  (pcomp pcomp_domain_le apply_mem_domain_of_mem_pcomp_domain pcomp_apply mem_pcomp_domain)

/-! ### 1. Primal and Dual Functional Uncertainties on Complex Normed Spaces -/

section FunctionalUncertainties

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The primal functional uncertainty $\Delta(A, x, f) = \|A x - f(A x) x\|$ of a partially
defined complex linear operator `A : X →ₗ.[ℂ] X` at `x ∈ A.domain` and a continuous linear
functional `f : StrongDual ℂ X`. -/
noncomputable def functionalPrimalUncertainty
    (A : X →ₗ.[ℂ] X) {x : X} (hx : x ∈ A.domain) (f : StrongDual ℂ X) : ℝ :=
  ‖A ⟨x, hx⟩ - f (A ⟨x, hx⟩) • x‖

/-- Explicit equational unfolding of `functionalPrimalUncertainty`. -/
theorem functionalPrimalUncertainty_def
    (A : X →ₗ.[ℂ] X) {x : X} (hx : x ∈ A.domain) (f : StrongDual ℂ X) :
    functionalPrimalUncertainty A hx f = ‖A ⟨x, hx⟩ - f (A ⟨x, hx⟩) • x‖ :=
  rfl

/-- Nonnegativity of `functionalPrimalUncertainty`. -/
theorem functionalPrimalUncertainty_nonneg
    (A : X →ₗ.[ℂ] X) {x : X} (hx : x ∈ A.domain) (f : StrongDual ℂ X) :
    0 ≤ functionalPrimalUncertainty A hx f :=
  norm_nonneg _

/-- Replacing `f` by `-f` in `functionalPrimalUncertainty` gives `‖A ⟨x, hx⟩ + f (A ⟨x, hx⟩) • x‖`.
-/
theorem functionalPrimalUncertainty_neg_functional
    (A : X →ₗ.[ℂ] X) {x : X} (hx : x ∈ A.domain) (f : StrongDual ℂ X) :
    functionalPrimalUncertainty A hx (-f) = ‖A ⟨x, hx⟩ + f (A ⟨x, hx⟩) • x‖ := by
  simp [functionalPrimalUncertainty_def, sub_neg_eq_add]

/-- Evaluating `functionalPrimalUncertainty` at `-x` gives `‖A ⟨x, hx⟩ + f (A ⟨x, hx⟩) • x‖` by
linearity of both `A` and `f`. -/
theorem functionalPrimalUncertainty_neg_point
    (A : X →ₗ.[ℂ] X) {x : X} (hx : x ∈ A.domain) (f : StrongDual ℂ X) :
    functionalPrimalUncertainty A (A.domain.neg_mem hx) f =
      ‖A ⟨x, hx⟩ + f (A ⟨x, hx⟩) • x‖ := by
  have hneg : (⟨-x, A.domain.neg_mem hx⟩ : A.domain) = -(⟨x, hx⟩ : A.domain) := rfl
  rw [functionalPrimalUncertainty_def, hneg, A.map_neg, map_neg, neg_smul, smul_neg, neg_neg]
  calc
    ‖-A ⟨x, hx⟩ - f (A ⟨x, hx⟩) • x‖ = ‖-(A ⟨x, hx⟩ + f (A ⟨x, hx⟩) • x)‖ := by abel_nf
    _ = ‖A ⟨x, hx⟩ + f (A ⟨x, hx⟩) • x‖ := norm_neg _

/-- Linear sign-symmetry of primal functional uncertainty:
$\Delta(A, -x, f) = \Delta(A, x, -f)$. -/
theorem functionalPrimalUncertainty_neg_point_eq_neg_functional
    (A : X →ₗ.[ℂ] X) {x : X} (hx : x ∈ A.domain) (f : StrongDual ℂ X) :
    functionalPrimalUncertainty A (A.domain.neg_mem hx) f =
      functionalPrimalUncertainty A hx (-f) :=
  (functionalPrimalUncertainty_neg_point A hx f).trans
    (functionalPrimalUncertainty_neg_functional A hx f).symm

/-- The continuous linear functional $u \mapsto f(A u)$ on `A.domain` when `f ∘ A` is continuous
(i.e. $f \in \mathcal{D}(A^*)$). -/
def compStrongDual (f : StrongDual ℂ X) (A : X →ₗ.[ℂ] X)
    (hA : Continuous (f.toLinearMap.comp A.toFun)) : StrongDual ℂ A.domain :=
  ⟨f.toLinearMap.comp A.toFun, hA⟩

/-- Explicit equational unfolding of `compStrongDual`. -/
theorem compStrongDual_def (f : StrongDual ℂ X) (A : X →ₗ.[ℂ] X)
    (hA : Continuous (f.toLinearMap.comp A.toFun)) :
    compStrongDual f A hA = ⟨f.toLinearMap.comp A.toFun, hA⟩ :=
  rfl

/-- Pointwise evaluation of `compStrongDual` at `u : A.domain`. -/
@[simp, grind =]
theorem compStrongDual_apply (f : StrongDual ℂ X) (A : X →ₗ.[ℂ] X)
    (hA : Continuous (f.toLinearMap.comp A.toFun)) (u : A.domain) :
    compStrongDual f A hA u = f (A u) :=
  rfl

/-- Operator-norm evaluation bound for `compStrongDual`: `‖f (A u)‖ ≤ ‖compStrongDual f A hA‖ * ‖u‖`
for every `u : A.domain`. -/
theorem norm_compStrongDual_apply_le (f : StrongDual ℂ X) (A : X →ₗ.[ℂ] X)
    (hA : Continuous (f.toLinearMap.comp A.toFun)) (u : A.domain) :
    ‖f (A u)‖ ≤ ‖compStrongDual f A hA‖ * ‖(u : X)‖ :=
  (compStrongDual f A hA).le_opNorm u

/-- The centered continuous linear deviation functional $u \mapsto f(A u) - f(A x) f(u)$ on
`A.domain` when `f ∘ A` is continuous. -/
noncomputable def functionalDualDeviationCLM (f : StrongDual ℂ X) (A : X →ₗ.[ℂ] X)
    (hA : Continuous (f.toLinearMap.comp A.toFun)) {x : X} (hx : x ∈ A.domain) :
    StrongDual ℂ A.domain :=
  compStrongDual f A hA - f (A ⟨x, hx⟩) • f.comp A.domain.subtypeL

/-- Explicit equational unfolding of `functionalDualDeviationCLM`. -/
theorem functionalDualDeviationCLM_def (f : StrongDual ℂ X) (A : X →ₗ.[ℂ] X)
    (hA : Continuous (f.toLinearMap.comp A.toFun)) {x : X} (hx : x ∈ A.domain) :
    functionalDualDeviationCLM f A hA hx =
      compStrongDual f A hA - f (A ⟨x, hx⟩) • f.comp A.domain.subtypeL :=
  rfl

/-- Pointwise evaluation of `functionalDualDeviationCLM` at `u : A.domain`. -/
@[simp, grind =]
theorem functionalDualDeviationCLM_apply (f : StrongDual ℂ X) (A : X →ₗ.[ℂ] X)
    (hA : Continuous (f.toLinearMap.comp A.toFun)) {x : X} (hx : x ∈ A.domain) (u : A.domain) :
    functionalDualDeviationCLM f A hA hx u = f (A u) - f (A ⟨x, hx⟩) * f (u : X) := by
  simp [functionalDualDeviationCLM_def]

/-- The finite real-norm dual functional uncertainty $\nabla(f, A, x) = \|f \circ A - f(A x) f\|$
on `A.domain` when `f ∘ A` is continuous. -/
noncomputable def functionalDualUncertainty (f : StrongDual ℂ X) (A : X →ₗ.[ℂ] X)
    (hA : Continuous (f.toLinearMap.comp A.toFun)) {x : X} (hx : x ∈ A.domain) : ℝ :=
  ‖functionalDualDeviationCLM f A hA hx‖

/-- Explicit equational unfolding of `functionalDualUncertainty`. -/
theorem functionalDualUncertainty_def (f : StrongDual ℂ X) (A : X →ₗ.[ℂ] X)
    (hA : Continuous (f.toLinearMap.comp A.toFun)) {x : X} (hx : x ∈ A.domain) :
    functionalDualUncertainty f A hA hx = ‖functionalDualDeviationCLM f A hA hx‖ :=
  rfl

/-- Nonnegativity of `functionalDualUncertainty`. -/
theorem functionalDualUncertainty_nonneg (f : StrongDual ℂ X) (A : X →ₗ.[ℂ] X)
    (hA : Continuous (f.toLinearMap.comp A.toFun)) {x : X} (hx : x ∈ A.domain) :
    0 ≤ functionalDualUncertainty f A hA hx :=
  norm_nonneg _

/-- Fundamental evaluation bound for `functionalDualUncertainty` on `A.domain`. -/
theorem norm_functionalDualDeviationCLM_apply_le (f : StrongDual ℂ X) (A : X →ₗ.[ℂ] X)
    (hA : Continuous (f.toLinearMap.comp A.toFun)) {x : X} (hx : x ∈ A.domain) (u : A.domain) :
    ‖f (A u) - f (A ⟨x, hx⟩) * f (u : X)‖ ≤
      functionalDualUncertainty f A hA hx * ‖(u : X)‖ := by
  rw [functionalDualUncertainty_def, ← functionalDualDeviationCLM_apply f A hA hx u]
  exact (functionalDualDeviationCLM f A hA hx).le_opNorm u

/-! #### Bridges to Weaver's Pointed Lipschitz Space (`PointedLipschitz`) -/

/-- The pointed Lipschitz norm of `functionalDualDeviationCLM` on `A.domain` coincides with its
continuous dual operator norm `functionalDualUncertainty`. -/
theorem norm_ofContinuousLinearMap_functionalDualDeviationCLM
    (f : StrongDual ℂ X) (A : X →ₗ.[ℂ] X) (hA : Continuous (f.toLinearMap.comp A.toFun))
    {x : X} (hx : x ∈ A.domain) :
    ‖ofContinuousLinearMap (functionalDualDeviationCLM f A hA hx)‖ =
      functionalDualUncertainty f A hA hx := by
  rw [norm_ofContinuousLinearMap, functionalDualUncertainty_def]

/-- When a partial linear operator `A` is Lipschitz on its domain, `f ∘ A` is continuous for every
`f : StrongDual ℂ X`. -/
theorem continuous_comp_of_isLipschitz (f : StrongDual ℂ X) {A : X →ₗ.[ℂ] X}
    (hLipA : Metric.IsLipschitz A) :
    Continuous (f.toLinearMap.comp A.toFun) :=
  f.continuous.comp hLipA.continuous

/-- Bundling a Lipschitz partial linear operator `A : X →ₗ.[ℂ] X` as an element of
`PointedLipschitz (A.domain : Set X) ⟨0, A.domain.zero_mem⟩ X`. -/
def linearPMapToPointedLipschitz (A : X →ₗ.[ℂ] X) (hLipA : Metric.IsLipschitz A) :
    PointedLipschitz (A.domain : Set X) ⟨0, A.domain.zero_mem⟩ X where
  toFun u := A ⟨u.1, u.2⟩
  isLipschitz := by
    obtain ⟨L, hL₀, hL⟩ := Metric.isLipschitz_iff_exists_real.mp hLipA
    exact Metric.isLipschitz_iff_exists_real.mpr ⟨L, hL₀, fun u v ↦ hL ⟨u.1, u.2⟩ ⟨v.1, v.2⟩⟩
  map_basepoint := A.map_zero

/-- Explicit equational unfolding of `linearPMapToPointedLipschitz`. -/
theorem linearPMapToPointedLipschitz_def (A : X →ₗ.[ℂ] X) (hLipA : Metric.IsLipschitz A) :
    linearPMapToPointedLipschitz A hLipA =
      { toFun := fun u ↦ A ⟨u.1, u.2⟩
        isLipschitz := by
          obtain ⟨L, hL₀, hL⟩ := Metric.isLipschitz_iff_exists_real.mp hLipA
          exact Metric.isLipschitz_iff_exists_real.mpr
            ⟨L, hL₀, fun u v ↦ hL ⟨u.1, u.2⟩ ⟨v.1, v.2⟩⟩
        map_basepoint := A.map_zero } :=
  rfl

/-- Pointwise evaluation of `linearPMapToPointedLipschitz`. -/
@[grind =]
theorem linearPMapToPointedLipschitz_apply (A : X →ₗ.[ℂ] X) (hLipA : Metric.IsLipschitz A)
    (u : (A.domain : Set X)) :
    linearPMapToPointedLipschitz A hLipA u = A ⟨u.1, u.2⟩ :=
  rfl

/-- For a Lipschitz partial linear operator `A`, `functionalPrimalUncertainty` agrees with
`primalUncertainty` of `dualToLipZero X f`. -/
theorem functionalPrimalUncertainty_eq_primalUncertainty
    (A : X →ₗ.[ℂ] X) (hLipA : Metric.IsLipschitz A) {x : X} (hx : x ∈ A.domain)
    (f : StrongDual ℂ X) :
    functionalPrimalUncertainty A hx f =
      primalUncertainty (linearPMapToPointedLipschitz A hLipA) hx (dualToLipZero X f) := by
  rw [functionalPrimalUncertainty_def, primalUncertainty_def, linearPMapToPointedLipschitz_apply,
    dualToLipZero_apply]

/-- For a Lipschitz partial linear operator `A`, `functionalDualUncertainty` agrees with
`dualUncertainty` of `dualToLipZero X f`. -/
theorem functionalDualUncertainty_eq_dualUncertainty
    (f : StrongDual ℂ X) (A : X →ₗ.[ℂ] X) (hLipA : Metric.IsLipschitz A)
    {x : X} (hx : x ∈ A.domain) :
    functionalDualUncertainty f A (continuous_comp_of_isLipschitz f hLipA) hx =
      dualUncertainty (dualToLipZero X f) (linearPMapToPointedLipschitz A hLipA) hx := by
  set hA : Continuous (f.toLinearMap.comp A.toFun) := continuous_comp_of_isLipschitz f hLipA
  set devCLM := functionalDualDeviationCLM f A hA hx
  set devLip := dualDeviation (dualToLipZero X f) (linearPMapToPointedLipschitz A hLipA) hx
  rw [← norm_ofContinuousLinearMap_functionalDualDeviationCLM f A hA hx, dualUncertainty_def]
  refine le_antisymm ?_ ?_
  · refine (PointedLipschitz.norm_le_iff (norm_nonneg devLip)).mpr fun u v ↦ ?_
    have hval (w : A.domain) :
        ofContinuousLinearMap devCLM w = devLip ⟨w.1, w.2⟩ := by
      simp only [devCLM, devLip, ofContinuousLinearMap_apply, functionalDualDeviationCLM_apply,
        dualDeviation_apply, linearPMapToPointedLipschitz_apply, dualToLipZero_apply]
    rw [hval u, hval v]
    exact devLip.norm_sub_le ⟨u.1, u.2⟩ ⟨v.1, v.2⟩
  · refine (PointedLipschitz.norm_le_iff (norm_nonneg (ofContinuousLinearMap devCLM))).mpr
      fun u v ↦ ?_
    have hval (w : (A.domain : Set X)) :
        devLip w = ofContinuousLinearMap devCLM ⟨w.1, w.2⟩ := by
      simp only [devCLM, devLip, ofContinuousLinearMap_apply, functionalDualDeviationCLM_apply,
        dualDeviation_apply, linearPMapToPointedLipschitz_apply, dualToLipZero_apply]
    rw [hval u, hval v]
    exact (ofContinuousLinearMap devCLM).norm_sub_le ⟨u.1, u.2⟩ ⟨v.1, v.2⟩

/-- For a bounded linear operator `A : X →L[ℂ] X` and `f : StrongDual ℂ X`,
`globalPrimalUncertainty (ofContinuousLinearMap A) x (dualToLipZero X f)` equals
`‖A x - f (A x) • x‖`. -/
theorem globalPrimalUncertainty_ofContinuousLinearMap_eq
    (A : X →L[ℂ] X) (x : X) (f : StrongDual ℂ X) :
    globalPrimalUncertainty (ofContinuousLinearMap A) x (dualToLipZero X f) =
      ‖A x - f (A x) • x‖ := by
  rw [globalPrimalUncertainty_def, ofContinuousLinearMap_apply, dualToLipZero_apply]

/-- For a bounded linear operator `A : X →L[ℂ] X` and `f : StrongDual ℂ X`,
`globalDualUncertainty (dualToLipZero X f) (ofContinuousLinearMap A) x` equals the operator norm
`‖f.comp A - f (A x) • f‖`. -/
theorem globalDualUncertainty_ofContinuousLinearMap_eq
    (f : StrongDual ℂ X) (A : X →L[ℂ] X) (x : X) :
    globalDualUncertainty (dualToLipZero X f) (ofContinuousLinearMap A) x =
      ‖f.comp A - f (A x) • f‖ := by
  rw [globalDualUncertainty_def, ← norm_ofContinuousLinearMap (f.comp A - f (A x) • f)]
  congr 1

/-! #### Unconditional Extended (`ℝ≥0∞`) Dual Uncertainty and Composition Norm -/

/-- Unconditional extended dual functional uncertainty
$$\nabla_{\mathrm{ext}}(f, A, x) = \sup_{u \in \mathcal{D}(A),\, u \neq 0}
  \frac{\|f(A u) - f(A x) f(u)\|}{\|u\|} \in [0, \infty],$$
defined for every partial linear operator `A : X →ₗ.[ℂ] X` without continuity assumptions. -/
noncomputable def eFunctionalDualUncertainty
    (f : StrongDual ℂ X) (A : X →ₗ.[ℂ] X) {x : X} (hx : x ∈ A.domain) : ℝ≥0∞ :=
  ⨆ (u : A.domain) (_ : (u : X) ≠ 0),
    (‖f (A u) - f (A ⟨x, hx⟩) * f u.1‖₊ : ℝ≥0∞) / (‖(u : X)‖₊ : ℝ≥0∞)

/-- Explicit equational unfolding of `eFunctionalDualUncertainty`. -/
theorem eFunctionalDualUncertainty_def
    (f : StrongDual ℂ X) (A : X →ₗ.[ℂ] X) {x : X} (hx : x ∈ A.domain) :
    eFunctionalDualUncertainty f A hx =
      ⨆ (u : A.domain) (_ : (u : X) ≠ 0),
        (‖f (A u) - f (A ⟨x, hx⟩) * f u.1‖₊ : ℝ≥0∞) / (‖(u : X)‖₊ : ℝ≥0∞) :=
  rfl

/-- Unconditional extended operator-composition norm
$$\|f \circ B\|_{\mathrm{ext}} = \sup_{u \in \mathcal{D}(B),\, u \neq 0}
  \frac{\|f(B u)\|}{\|u\|} \in [0, \infty],$$
defined for every partial linear operator `B : X →ₗ.[ℂ] X` without continuity assumptions. -/
noncomputable def eCompDualNorm (f : StrongDual ℂ X) (B : X →ₗ.[ℂ] X) : ℝ≥0∞ :=
  ⨆ (u : B.domain) (_ : (u : X) ≠ 0), (‖f (B u)‖₊ : ℝ≥0∞) / (‖(u : X)‖₊ : ℝ≥0∞)

/-- Explicit equational unfolding of `eCompDualNorm`. -/
theorem eCompDualNorm_def (f : StrongDual ℂ X) (B : X →ₗ.[ℂ] X) :
    eCompDualNorm f B =
      ⨆ (u : B.domain) (_ : (u : X) ≠ 0), (‖f (B u)‖₊ : ℝ≥0∞) / (‖(u : X)‖₊ : ℝ≥0∞) :=
  rfl

/-- Fundamental evaluation bound for `eFunctionalDualUncertainty` at any `u : A.domain`. -/
theorem ennnorm_sub_le_eFunctionalDualUncertainty_mul
    (f : StrongDual ℂ X) (A : X →ₗ.[ℂ] X) {x : X} (hx : x ∈ A.domain) (u : A.domain) :
    (‖f (A u) - f (A ⟨x, hx⟩) * f u.1‖₊ : ℝ≥0∞) ≤
      eFunctionalDualUncertainty f A hx * (‖(u : X)‖₊ : ℝ≥0∞) := by
  by_cases hu : (u : X) = 0
  · have hu0 : u = 0 := Subtype.ext hu
    simp [hu0]
  · have h0 : (‖(u : X)‖₊ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (nnNorm_ne_zero_iff.mpr hu)
    have htop : (‖(u : X)‖₊ : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    have hdiv :
        (‖f (A u) - f (A ⟨x, hx⟩) * f u.1‖₊ : ℝ≥0∞) / (‖(u : X)‖₊ : ℝ≥0∞) ≤
          eFunctionalDualUncertainty f A hx := by
      rw [eFunctionalDualUncertainty_def]
      exact le_iSup₂_of_le u hu le_rfl
    calc
      (‖f (A u) - f (A ⟨x, hx⟩) * f u.1‖₊ : ℝ≥0∞)
        = ((‖f (A u) - f (A ⟨x, hx⟩) * f u.1‖₊ : ℝ≥0∞) / (‖(u : X)‖₊ : ℝ≥0∞)) *
            (‖(u : X)‖₊ : ℝ≥0∞) := (ENNReal.div_mul_cancel h0 htop).symm
      _ ≤ eFunctionalDualUncertainty f A hx * (‖(u : X)‖₊ : ℝ≥0∞) :=
        mul_le_mul_of_nonneg_right hdiv zero_le

/-- Fundamental evaluation bound for `eCompDualNorm` at any `u : B.domain`. -/
theorem ennnorm_comp_le_eCompDualNorm_mul
    (f : StrongDual ℂ X) (B : X →ₗ.[ℂ] X) (u : B.domain) :
    (‖f (B u)‖₊ : ℝ≥0∞) ≤ eCompDualNorm f B * (‖(u : X)‖₊ : ℝ≥0∞) := by
  by_cases hu : (u : X) = 0
  · have hu0 : u = 0 := Subtype.ext hu
    simp [hu0]
  · have h0 : (‖(u : X)‖₊ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (nnNorm_ne_zero_iff.mpr hu)
    have htop : (‖(u : X)‖₊ : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    have hdiv :
        (‖f (B u)‖₊ : ℝ≥0∞) / (‖(u : X)‖₊ : ℝ≥0∞) ≤ eCompDualNorm f B := by
      rw [eCompDualNorm_def]
      exact le_iSup₂_of_le u hu le_rfl
    calc
      (‖f (B u)‖₊ : ℝ≥0∞)
        = ((‖f (B u)‖₊ : ℝ≥0∞) / (‖(u : X)‖₊ : ℝ≥0∞)) * (‖(u : X)‖₊ : ℝ≥0∞) :=
          (ENNReal.div_mul_cancel h0 htop).symm
      _ ≤ eCompDualNorm f B * (‖(u : X)‖₊ : ℝ≥0∞) :=
        mul_le_mul_of_nonneg_right hdiv zero_le

private theorem iSup_ennnorm_div_eq_ofReal_norm {p : Submodule ℂ X} (φ : StrongDual ℂ p) :
    (⨆ (u : p) (_ : (u : X) ≠ 0), (‖φ u‖₊ : ℝ≥0∞) / (‖(u : X)‖₊ : ℝ≥0∞)) =
      ENNReal.ofReal ‖φ‖ := by
  set S : ℝ≥0∞ := ⨆ (u : p) (_ : (u : X) ≠ 0), (‖φ u‖₊ : ℝ≥0∞) / (‖(u : X)‖₊ : ℝ≥0∞)
  have hle : S ≤ ENNReal.ofReal ‖φ‖ := by
    rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    refine iSup₂_le fun u hu ↦ ?_
    have h0 : (‖(u : X)‖₊ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (nnNorm_ne_zero_iff.mpr hu)
    have htop : (‖(u : X)‖₊ : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    rw [ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl htop), ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact φ.le_opNNNorm u
  refine le_antisymm hle ?_
  have hS_ne_top : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hnorm_le : ‖φ‖ ≤ (S.toNNReal : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound φ S.toNNReal.coe_nonneg fun u ↦ ?_
    by_cases hu : (u : X) = 0
    · have hu0 : u = 0 := Subtype.ext hu
      simp [hu0]
    · have h0 : (‖(u : X)‖₊ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (nnNorm_ne_zero_iff.mpr hu)
      have htop : (‖(u : X)‖₊ : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      have hdiv : (‖φ u‖₊ : ℝ≥0∞) / (‖(u : X)‖₊ : ℝ≥0∞) ≤ S := le_iSup₂_of_le u hu le_rfl
      have hmul : (‖φ u‖₊ : ℝ≥0∞) ≤ (S.toNNReal : ℝ≥0∞) * (‖(u : X)‖₊ : ℝ≥0∞) := by
        rw [ENNReal.coe_toNNReal hS_ne_top]
        calc
          (‖φ u‖₊ : ℝ≥0∞)
            = ((‖φ u‖₊ : ℝ≥0∞) / (‖(u : X)‖₊ : ℝ≥0∞)) * (‖(u : X)‖₊ : ℝ≥0∞) :=
              (ENNReal.div_mul_cancel h0 htop).symm
          _ ≤ S * (‖(u : X)‖₊ : ℝ≥0∞) := mul_le_mul_of_nonneg_right hdiv zero_le
      rw [← ENNReal.coe_mul, ENNReal.coe_le_coe] at hmul
      exact_mod_cast hmul
  calc
    ENNReal.ofReal ‖φ‖ ≤ ENNReal.ofReal (S.toNNReal : ℝ) := ENNReal.ofReal_le_ofReal hnorm_le
    _ = (S.toNNReal : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    _ = S := ENNReal.coe_toNNReal hS_ne_top

/-- When `f ∘ A` is continuous on `A.domain`, `eFunctionalDualUncertainty f A hx` equals
`ENNReal.ofReal (functionalDualUncertainty f A hA hx)`. -/
theorem eFunctionalDualUncertainty_eq_ofReal (f : StrongDual ℂ X) (A : X →ₗ.[ℂ] X)
    (hA : Continuous (f.toLinearMap.comp A.toFun)) {x : X} (hx : x ∈ A.domain) :
    eFunctionalDualUncertainty f A hx = ENNReal.ofReal (functionalDualUncertainty f A hA hx) := by
  rw [eFunctionalDualUncertainty_def, functionalDualUncertainty_def,
    ← iSup_ennnorm_div_eq_ofReal_norm (functionalDualDeviationCLM f A hA hx)]
  rfl

/-- When `f ∘ B` is continuous on `B.domain`, `eCompDualNorm f B` equals
`ENNReal.ofReal ‖compStrongDual f B hB‖`. -/
theorem eCompDualNorm_eq_ofReal (f : StrongDual ℂ X) (B : X →ₗ.[ℂ] X)
    (hB : Continuous (f.toLinearMap.comp B.toFun)) :
    eCompDualNorm f B = ENNReal.ofReal ‖compStrongDual f B hB‖ := by
  rw [eCompDualNorm_def, ← iSup_ennnorm_div_eq_ofReal_norm (compStrongDual f B hB)]
  rfl

/-- Finiteness characterization: `eCompDualNorm f B ≠ ⊤` if and only if `f ∘ B` is continuous on
`B.domain`. -/
theorem eCompDualNorm_ne_top_iff_continuous (f : StrongDual ℂ X) (B : X →ₗ.[ℂ] X) :
    eCompDualNorm f B ≠ ⊤ ↔ Continuous (f.toLinearMap.comp B.toFun) := by
  constructor
  · intro hne
    refine ((f.toLinearMap.comp B.toFun).mkContinuous (eCompDualNorm f B).toNNReal fun u ↦ ?_).cont
    have h := ennnorm_comp_le_eCompDualNorm_mul f B u
    rw [← ENNReal.coe_toNNReal hne, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h
    exact_mod_cast h
  · intro hB
    rw [eCompDualNorm_eq_ofReal f B hB]
    exact ENNReal.ofReal_ne_top

/-- Finiteness characterization: `eFunctionalDualUncertainty f A hx ≠ ⊤` if and only if `f ∘ A` is
continuous on `A.domain`. -/
theorem eFunctionalDualUncertainty_ne_top_iff_continuous
    (f : StrongDual ℂ X) (A : X →ₗ.[ℂ] X) {x : X} (hx : x ∈ A.domain) :
    eFunctionalDualUncertainty f A hx ≠ ⊤ ↔ Continuous (f.toLinearMap.comp A.toFun) := by
  constructor
  · intro hne
    let devLin : A.domain →ₗ[ℂ] ℂ :=
      f.toLinearMap.comp A.toFun - f (A ⟨x, hx⟩) • f.toLinearMap.comp A.domain.subtype
    have hdev : Continuous devLin := by
      refine (devLin.mkContinuous (eFunctionalDualUncertainty f A hx).toNNReal fun u ↦ ?_).cont
      have h := ennnorm_sub_le_eFunctionalDualUncertainty_mul f A hx u
      rw [← ENNReal.coe_toNNReal hne, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h
      simpa [devLin] using (show (‖f (A u) - f (A ⟨x, hx⟩) * f u.1‖ : ℝ) ≤
        (eFunctionalDualUncertainty f A hx).toNNReal * ‖(u : X)‖ by exact_mod_cast h)
    have heq : (f.toLinearMap.comp A.toFun : A.domain → ℂ) =
        devLin + (f (A ⟨x, hx⟩) • f.comp A.domain.subtypeL : StrongDual ℂ A.domain) := by
      ext u
      simp [devLin]
    rw [heq]
    exact hdev.add (f (A ⟨x, hx⟩) • f.comp A.domain.subtypeL).continuous
  · intro hA
    rw [eFunctionalDualUncertainty_eq_ofReal f A hA hx]
    exact ENNReal.ofReal_ne_top

end FunctionalUncertainties

/-! ### 2. Functional Heisenberg–Robertson–Schrödinger, Commutator, and Anticommutator Bounds -/

section FunctionalUncertaintyPrinciples

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private theorem ennreal_quarter_add_sq_le_half_add_sq (a b : ℝ≥0∞) :
    (1 / 4 : ℝ≥0∞) * (a + b) ^ 2 ≤ (1 / 2 : ℝ≥0∞) * (a ^ 2 + b ^ 2) := by
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨one_ne_zero, by norm_num⟩
  by_cases ha : a = ⊤
  · subst ha
    have htop : ((⊤ : ℝ≥0∞) ^ 2 + b ^ 2) = ⊤ := by simp
    rw [htop, ENNReal.mul_top hhalf_ne]
    exact le_top
  · by_cases hb : b = ⊤
    · subst hb
      have htop : (a ^ 2 + (⊤ : ℝ≥0∞) ^ 2) = ⊤ := by simp
      rw [htop, ENNReal.mul_top hhalf_ne]
      exact le_top
    · lift a to ℝ≥0 using ha
      lift b to ℝ≥0 using hb
      have h4 : (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0)]
        simp
      have h2 : (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0)]
        simp
      rw [h4, h2]
      norm_cast
      rw [← NNReal.coe_le_coe]
      push_cast
      nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]

private theorem ennreal_mul_le_quarter_add_sq (a b : ℝ≥0∞) :
    a * b ≤ (1 / 4 : ℝ≥0∞) * (a + b) ^ 2 := by
  have hquarter_ne : (1 / 4 : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨one_ne_zero, by norm_num⟩
  by_cases ha : a = ⊤
  · subst ha
    have htop : ((⊤ : ℝ≥0∞) + b) ^ 2 = ⊤ := by simp
    rw [htop, ENNReal.mul_top hquarter_ne]
    exact le_top
  · by_cases hb : b = ⊤
    · subst hb
      have htop : (a + (⊤ : ℝ≥0∞)) ^ 2 = ⊤ := by simp
      rw [htop, ENNReal.mul_top hquarter_ne]
      exact le_top
    · lift a to ℝ≥0 using ha
      lift b to ℝ≥0 using hb
      have h4 : (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0)]
        simp
      rw [h4]
      norm_cast
      rw [← NNReal.coe_le_coe]
      push_cast
      nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]

private theorem ofReal_norm_eq_coe_nnnorm {E : Type*} [SeminormedAddCommGroup E] (v : E) :
    ENNReal.ofReal ‖v‖ = (‖v‖₊ : ℝ≥0∞) := by
  rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

/-- Linear evaluation identity at the centered vector $v = B x - f(B x) x \in \mathcal{D}(A)$ for
$x \in \mathcal{D}(A B) \cap \mathcal{D}(B A)$ and $f(x) = 1$:
$(f \circ A - f(A x) f)(B x - f(B x) x) = f(A B x) - f(A x) f(B x)$. -/
private theorem apply_centered_eq_pcomp_sub (A B : X →ₗ.[ℂ] X) {x : X}
    (hx : x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) (f : StrongDual ℂ X) (hfx : f x = 1) :
    f (A ⟨B ⟨x, pcomp_domain_le A B hx.1⟩ -
          f (B ⟨x, pcomp_domain_le A B hx.1⟩) • x,
        A.domain.sub_mem (apply_mem_domain_of_mem_pcomp_domain hx.1)
          (A.domain.smul_mem (f (B ⟨x, pcomp_domain_le A B hx.1⟩))
            (pcomp_domain_le B A hx.2))⟩) -
      f (A ⟨x, pcomp_domain_le B A hx.2⟩) *
        f (B ⟨x, pcomp_domain_le A B hx.1⟩ -
          f (B ⟨x, pcomp_domain_le A B hx.1⟩) • x) =
      f (pcomp A B ⟨x, hx.1⟩) -
        f (A ⟨x, pcomp_domain_le B A hx.2⟩) *
          f (B ⟨x, pcomp_domain_le A B hx.1⟩) := by
  set hxA : x ∈ A.domain := pcomp_domain_le B A hx.2
  set hxB : x ∈ B.domain := pcomp_domain_le A B hx.1
  set hBxA : B ⟨x, hxB⟩ ∈ A.domain := apply_mem_domain_of_mem_pcomp_domain hx.1
  set hv : B ⟨x, hxB⟩ - f (B ⟨x, hxB⟩) • x ∈ A.domain :=
    A.domain.sub_mem hBxA (A.domain.smul_mem (f (B ⟨x, hxB⟩)) hxA)
  have hsub :
      (⟨B ⟨x, hxB⟩ - f (B ⟨x, hxB⟩) • x, hv⟩ : A.domain) =
        ⟨B ⟨x, hxB⟩, hBxA⟩ - f (B ⟨x, hxB⟩) • ⟨x, hxA⟩ :=
    rfl
  rw [hsub, A.map_sub, A.map_smul, map_sub, map_smul, map_sub, map_smul, hfx,
    pcomp_apply]
  simp only [smul_eq_mul]
  ring

/-- **Functional Heisenberg–Robertson–Schrödinger Uncertainty Principle (`ℝ≥0∞` form).** For any
complex normed space `X`, arbitrary linear operators `A B : X →ₗ.[ℂ] X`, any
`x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain`, and any `f : StrongDual ℂ X` with `f x = 1`, we have
the unconditional three-link chain in `ℝ≥0∞` bounding `‖f (A B x) - f (A x) f (B x)‖₊` by
`∇ₑ(f, A, x) * Δ(B, x, f)`, `1/4 * (∇ₑ + Δ)²`, and `1/2 * (∇ₑ² + Δ²)`. -/
theorem functional_hrs_uncertainty_ennreal (A B : X →ₗ.[ℂ] X) {x : X}
    (hx : x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) (f : StrongDual ℂ X) (hfx : f x = 1) :
    (1 / 4 : ℝ≥0∞) *
        (eFunctionalDualUncertainty f A (pcomp_domain_le B A hx.2) +
          ENNReal.ofReal
            (functionalPrimalUncertainty B (pcomp_domain_le A B hx.1) f)) ^ 2 ≤
      (1 / 2 : ℝ≥0∞) *
        (eFunctionalDualUncertainty f A (pcomp_domain_le B A hx.2) ^ 2 +
          ENNReal.ofReal
            (functionalPrimalUncertainty B (pcomp_domain_le A B hx.1) f) ^ 2) ∧
    eFunctionalDualUncertainty f A (pcomp_domain_le B A hx.2) *
        ENNReal.ofReal (functionalPrimalUncertainty B (pcomp_domain_le A B hx.1) f) ≤
      (1 / 4 : ℝ≥0∞) *
        (eFunctionalDualUncertainty f A (pcomp_domain_le B A hx.2) +
          ENNReal.ofReal
            (functionalPrimalUncertainty B (pcomp_domain_le A B hx.1) f)) ^ 2 ∧
    (‖f (pcomp A B ⟨x, hx.1⟩) -
        f (A ⟨x, pcomp_domain_le B A hx.2⟩) *
          f (B ⟨x, pcomp_domain_le A B hx.1⟩)‖₊ : ℝ≥0∞) ≤
      eFunctionalDualUncertainty f A (pcomp_domain_le B A hx.2) *
        ENNReal.ofReal (functionalPrimalUncertainty B (pcomp_domain_le A B hx.1) f) := by
  set hxA : x ∈ A.domain := pcomp_domain_le B A hx.2
  set hxB : x ∈ B.domain := pcomp_domain_le A B hx.1
  refine ⟨ennreal_quarter_add_sq_le_half_add_sq _ _, ennreal_mul_le_quarter_add_sq _ _, ?_⟩
  set hBxA : B ⟨x, hxB⟩ ∈ A.domain := apply_mem_domain_of_mem_pcomp_domain hx.1
  set v : X := B ⟨x, hxB⟩ - f (B ⟨x, hxB⟩) • x
  set hv : v ∈ A.domain := A.domain.sub_mem hBxA (A.domain.smul_mem (f (B ⟨x, hxB⟩)) hxA)
  rw [← apply_centered_eq_pcomp_sub A B hx f hfx, functionalPrimalUncertainty_def,
    ofReal_norm_eq_coe_nnnorm]
  exact ennnorm_sub_le_eFunctionalDualUncertainty_mul f A hxA ⟨v, hv⟩

/-- **Functional commutator uncertainty inequality (`ℝ≥0∞` form).** For arbitrary partial linear
operators `A B : X →ₗ.[ℂ] X`, `x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain`, and
`f : StrongDual ℂ X` with `f x = 1`,
`‖f ([A, B] x)‖₊ ≤ ∇ₑ(f, A, x) * Δ(B, x, f) + ‖f ∘ B‖ₑ * Δ(A, x, f)`. -/
theorem functional_commutator_uncertainty_ennreal (A B : X →ₗ.[ℂ] X) {x : X}
    (hx : x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) (f : StrongDual ℂ X) (hfx : f x = 1) :
    (‖f (commutatorPMap A B ⟨x, hx⟩)‖₊ : ℝ≥0∞) ≤
      eFunctionalDualUncertainty f A (pcomp_domain_le B A hx.2) *
        ENNReal.ofReal (functionalPrimalUncertainty B (pcomp_domain_le A B hx.1) f) +
      eCompDualNorm f B *
        ENNReal.ofReal (functionalPrimalUncertainty A (pcomp_domain_le B A hx.2) f) := by
  set hxA : x ∈ A.domain := pcomp_domain_le B A hx.2
  set hxB : x ∈ B.domain := pcomp_domain_le A B hx.1
  set hAxB : A ⟨x, hxA⟩ ∈ B.domain := apply_mem_domain_of_mem_pcomp_domain hx.2
  set w : X := A ⟨x, hxA⟩ - f (A ⟨x, hxA⟩) • x
  set hw : w ∈ B.domain := B.domain.sub_mem hAxB (B.domain.smul_mem (f (A ⟨x, hxA⟩)) hxB)
  have hw_eq : (⟨w, hw⟩ : B.domain) = ⟨A ⟨x, hxA⟩, hAxB⟩ - f (A ⟨x, hxA⟩) • ⟨x, hxB⟩ := rfl
  have hfBw :
      f (B ⟨w, hw⟩) = f (B ⟨A ⟨x, hxA⟩, hAxB⟩) - f (A ⟨x, hxA⟩) * f (B ⟨x, hxB⟩) := by
    rw [hw_eq, B.map_sub, B.map_smul, map_sub, map_smul, smul_eq_mul]
  have hdecomp :
      f (commutatorPMap A B ⟨x, hx⟩) =
        (f (pcomp A B ⟨x, hx.1⟩) - f (A ⟨x, hxA⟩) * f (B ⟨x, hxB⟩)) - f (B ⟨w, hw⟩) := by
    rw [commutatorPMap_apply_mk A B hx, map_sub, pcomp_apply, hfBw]
    ring
  have htri :
      (‖f (commutatorPMap A B ⟨x, hx⟩)‖₊ : ℝ≥0∞) ≤
        (‖f (pcomp A B ⟨x, hx.1⟩) - f (A ⟨x, hxA⟩) * f (B ⟨x, hxB⟩)‖₊ : ℝ≥0∞) +
          (‖f (B ⟨w, hw⟩)‖₊ : ℝ≥0∞) := by
    rw [hdecomp, ← ENNReal.coe_add, ENNReal.coe_le_coe]
    exact nnNorm_sub_le _ _
  have h1 := (functional_hrs_uncertainty_ennreal A B hx f hfx).2.2
  have h2 :
      (‖f (B ⟨w, hw⟩)‖₊ : ℝ≥0∞) ≤
        eCompDualNorm f B * ENNReal.ofReal (functionalPrimalUncertainty A hxA f) := by
    rw [functionalPrimalUncertainty_def, ofReal_norm_eq_coe_nnnorm]
    exact ennnorm_comp_le_eCompDualNorm_mul f B ⟨w, hw⟩
  exact htri.trans (add_le_add h1 h2)

/-- **Functional anticommutator uncertainty equality and inequality (`ℝ≥0∞` form).** For arbitrary
partial linear operators `A B : X →ₗ.[ℂ] X`, `x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain`, and
`f : StrongDual ℂ X` with `f x = 1`, the upper bounds with `Δ(A, -x, f)` and `Δ(A, x, -f)` are
equal and dominate `‖f ({A, B} x)‖₊`. -/
theorem functional_anticommutator_uncertainty_ennreal (A B : X →ₗ.[ℂ] X) {x : X}
    (hx : x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) (f : StrongDual ℂ X) (hfx : f x = 1) :
    eFunctionalDualUncertainty f A (pcomp_domain_le B A hx.2) *
        ENNReal.ofReal (functionalPrimalUncertainty B (pcomp_domain_le A B hx.1) f) +
      eCompDualNorm f B *
        ENNReal.ofReal
          (functionalPrimalUncertainty A
            (A.domain.neg_mem (pcomp_domain_le B A hx.2)) f) =
    eFunctionalDualUncertainty f A (pcomp_domain_le B A hx.2) *
        ENNReal.ofReal (functionalPrimalUncertainty B (pcomp_domain_le A B hx.1) f) +
      eCompDualNorm f B *
        ENNReal.ofReal
          (functionalPrimalUncertainty A (pcomp_domain_le B A hx.2) (-f)) ∧
    (‖f (anticommutatorPMap A B ⟨x, hx⟩)‖₊ : ℝ≥0∞) ≤
      eFunctionalDualUncertainty f A (pcomp_domain_le B A hx.2) *
        ENNReal.ofReal (functionalPrimalUncertainty B (pcomp_domain_le A B hx.1) f) +
      eCompDualNorm f B *
        ENNReal.ofReal
          (functionalPrimalUncertainty A (pcomp_domain_le B A hx.2) (-f)) := by
  set hxA : x ∈ A.domain := pcomp_domain_le B A hx.2
  set hxB : x ∈ B.domain := pcomp_domain_le A B hx.1
  refine ⟨by rw [functionalPrimalUncertainty_neg_point_eq_neg_functional], ?_⟩
  set hAxB : A ⟨x, hxA⟩ ∈ B.domain := apply_mem_domain_of_mem_pcomp_domain hx.2
  set w : X := A ⟨x, hxA⟩ + f (A ⟨x, hxA⟩) • x
  set hw : w ∈ B.domain := B.domain.add_mem hAxB (B.domain.smul_mem (f (A ⟨x, hxA⟩)) hxB)
  have hw_eq : (⟨w, hw⟩ : B.domain) = ⟨A ⟨x, hxA⟩, hAxB⟩ + f (A ⟨x, hxA⟩) • ⟨x, hxB⟩ := rfl
  have hfBw :
      f (B ⟨w, hw⟩) = f (B ⟨A ⟨x, hxA⟩, hAxB⟩) + f (A ⟨x, hxA⟩) * f (B ⟨x, hxB⟩) := by
    rw [hw_eq, B.map_add, B.map_smul, map_add, map_smul, smul_eq_mul]
  have hdecomp :
      f (anticommutatorPMap A B ⟨x, hx⟩) =
        (f (pcomp A B ⟨x, hx.1⟩) - f (A ⟨x, hxA⟩) * f (B ⟨x, hxB⟩)) + f (B ⟨w, hw⟩) := by
    rw [anticommutatorPMap_apply_mk A B hx, map_add, pcomp_apply, hfBw]
    ring
  have htri :
      (‖f (anticommutatorPMap A B ⟨x, hx⟩)‖₊ : ℝ≥0∞) ≤
        (‖f (pcomp A B ⟨x, hx.1⟩) - f (A ⟨x, hxA⟩) * f (B ⟨x, hxB⟩)‖₊ : ℝ≥0∞) +
          (‖f (B ⟨w, hw⟩)‖₊ : ℝ≥0∞) := by
    rw [hdecomp, ← ENNReal.coe_add, ENNReal.coe_le_coe]
    exact nnNorm_add_le _ _
  have h1 := (functional_hrs_uncertainty_ennreal A B hx f hfx).2.2
  have h2 :
      (‖f (B ⟨w, hw⟩)‖₊ : ℝ≥0∞) ≤
        eCompDualNorm f B * ENNReal.ofReal (functionalPrimalUncertainty A hxA (-f)) := by
    rw [functionalPrimalUncertainty_neg_functional, ofReal_norm_eq_coe_nnnorm]
    exact ennnorm_comp_le_eCompDualNorm_mul f B ⟨w, hw⟩
  exact htri.trans (add_le_add h1 h2)

/-- **Functional Heisenberg–Robertson–Schrödinger Uncertainty Principle (real-norm form).** When
`f ∘ A` is continuous on `A.domain` and `f x = 1`, we have the finite real-valued three-link chain
`‖f (A B x) - f (A x) f (B x)‖ ≤ ∇(f, A, x) * Δ(B, x, f) ≤ 1/4 * (∇ + Δ)² ≤ 1/2 * (∇² + Δ²)`. -/
theorem functional_hrs_uncertainty (A B : X →ₗ.[ℂ] X) {x : X}
    (hx : x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) (f : StrongDual ℂ X)
    (hA : Continuous (f.toLinearMap.comp A.toFun)) (hfx : f x = 1) :
    (1 / 4 : ℝ) *
        (functionalDualUncertainty f A hA (pcomp_domain_le B A hx.2) +
          functionalPrimalUncertainty B (pcomp_domain_le A B hx.1) f) ^ 2 ≤
      (1 / 2 : ℝ) *
        (functionalDualUncertainty f A hA (pcomp_domain_le B A hx.2) ^ 2 +
          functionalPrimalUncertainty B (pcomp_domain_le A B hx.1) f ^ 2) ∧
    functionalDualUncertainty f A hA (pcomp_domain_le B A hx.2) *
        functionalPrimalUncertainty B (pcomp_domain_le A B hx.1) f ≤
      (1 / 4 : ℝ) *
        (functionalDualUncertainty f A hA (pcomp_domain_le B A hx.2) +
          functionalPrimalUncertainty B (pcomp_domain_le A B hx.1) f) ^ 2 ∧
    ‖f (pcomp A B ⟨x, hx.1⟩) -
        f (A ⟨x, pcomp_domain_le B A hx.2⟩) *
          f (B ⟨x, pcomp_domain_le A B hx.1⟩)‖ ≤
      functionalDualUncertainty f A hA (pcomp_domain_le B A hx.2) *
        functionalPrimalUncertainty B (pcomp_domain_le A B hx.1) f := by
  set hxA : x ∈ A.domain := pcomp_domain_le B A hx.2
  set hxB : x ∈ B.domain := pcomp_domain_le A B hx.1
  let du : ℝ := functionalDualUncertainty f A hA hxA
  let pu : ℝ := functionalPrimalUncertainty B hxB f
  refine ⟨by nlinarith [sq_nonneg (du - pu)], by nlinarith [sq_nonneg (du - pu)], ?_⟩
  set hBxA : B ⟨x, hxB⟩ ∈ A.domain := apply_mem_domain_of_mem_pcomp_domain hx.1
  set v : X := B ⟨x, hxB⟩ - f (B ⟨x, hxB⟩) • x
  set hv : v ∈ A.domain := A.domain.sub_mem hBxA (A.domain.smul_mem (f (B ⟨x, hxB⟩)) hxA)
  rw [← apply_centered_eq_pcomp_sub A B hx f hfx, functionalPrimalUncertainty_def]
  exact norm_functionalDualDeviationCLM_apply_le f A hA hxA ⟨v, hv⟩

/-- **Functional commutator uncertainty inequality (real-norm form).** When `f ∘ A` and `f ∘ B` are
continuous on `A.domain` and `B.domain` and `f x = 1`,
`‖f ([A, B] x)‖ ≤ ∇(f, A, x) * Δ(B, x, f) + ‖f ∘ B‖ * Δ(A, x, f)`. -/
theorem functional_commutator_uncertainty (A B : X →ₗ.[ℂ] X) {x : X}
    (hx : x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) (f : StrongDual ℂ X)
    (hA : Continuous (f.toLinearMap.comp A.toFun))
    (hB : Continuous (f.toLinearMap.comp B.toFun)) (hfx : f x = 1) :
    ‖f (commutatorPMap A B ⟨x, hx⟩)‖ ≤
      functionalDualUncertainty f A hA (pcomp_domain_le B A hx.2) *
        functionalPrimalUncertainty B (pcomp_domain_le A B hx.1) f +
      ‖compStrongDual f B hB‖ *
        functionalPrimalUncertainty A (pcomp_domain_le B A hx.2) f := by
  set hxA : x ∈ A.domain := pcomp_domain_le B A hx.2
  set hxB : x ∈ B.domain := pcomp_domain_le A B hx.1
  set hAxB : A ⟨x, hxA⟩ ∈ B.domain := apply_mem_domain_of_mem_pcomp_domain hx.2
  set w : X := A ⟨x, hxA⟩ - f (A ⟨x, hxA⟩) • x
  set hw : w ∈ B.domain := B.domain.sub_mem hAxB (B.domain.smul_mem (f (A ⟨x, hxA⟩)) hxB)
  have hw_eq : (⟨w, hw⟩ : B.domain) = ⟨A ⟨x, hxA⟩, hAxB⟩ - f (A ⟨x, hxA⟩) • ⟨x, hxB⟩ := rfl
  have hfBw :
      f (B ⟨w, hw⟩) = f (B ⟨A ⟨x, hxA⟩, hAxB⟩) - f (A ⟨x, hxA⟩) * f (B ⟨x, hxB⟩) := by
    rw [hw_eq, B.map_sub, B.map_smul, map_sub, map_smul, smul_eq_mul]
  have hdecomp :
      f (commutatorPMap A B ⟨x, hx⟩) =
        (f (pcomp A B ⟨x, hx.1⟩) - f (A ⟨x, hxA⟩) * f (B ⟨x, hxB⟩)) - f (B ⟨w, hw⟩) := by
    rw [commutatorPMap_apply_mk A B hx, map_sub, pcomp_apply, hfBw]
    ring
  rw [hdecomp]
  refine (norm_sub_le _ _).trans (add_le_add (functional_hrs_uncertainty A B hx f hA hfx).2.2 ?_)
  rw [functionalPrimalUncertainty_def]
  exact norm_compStrongDual_apply_le f B hB ⟨w, hw⟩

/-- **Functional anticommutator uncertainty equality and inequality (real-norm form).** When `f ∘ A`
and `f ∘ B` are continuous on `A.domain` and `B.domain` and `f x = 1`, the upper bounds with
`Δ(A, -x, f)` and `Δ(A, x, -f)` are equal and dominate `‖f ({A, B} x)‖`. -/
theorem functional_anticommutator_uncertainty (A B : X →ₗ.[ℂ] X) {x : X}
    (hx : x ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) (f : StrongDual ℂ X)
    (hA : Continuous (f.toLinearMap.comp A.toFun))
    (hB : Continuous (f.toLinearMap.comp B.toFun)) (hfx : f x = 1) :
    functionalDualUncertainty f A hA (pcomp_domain_le B A hx.2) *
        functionalPrimalUncertainty B (pcomp_domain_le A B hx.1) f +
      ‖compStrongDual f B hB‖ *
        functionalPrimalUncertainty A
          (A.domain.neg_mem (pcomp_domain_le B A hx.2)) f =
    functionalDualUncertainty f A hA (pcomp_domain_le B A hx.2) *
        functionalPrimalUncertainty B (pcomp_domain_le A B hx.1) f +
      ‖compStrongDual f B hB‖ *
        functionalPrimalUncertainty A (pcomp_domain_le B A hx.2) (-f) ∧
    ‖f (anticommutatorPMap A B ⟨x, hx⟩)‖ ≤
      functionalDualUncertainty f A hA (pcomp_domain_le B A hx.2) *
        functionalPrimalUncertainty B (pcomp_domain_le A B hx.1) f +
      ‖compStrongDual f B hB‖ *
        functionalPrimalUncertainty A (pcomp_domain_le B A hx.2) (-f) := by
  set hxA : x ∈ A.domain := pcomp_domain_le B A hx.2
  set hxB : x ∈ B.domain := pcomp_domain_le A B hx.1
  refine ⟨by rw [functionalPrimalUncertainty_neg_point_eq_neg_functional], ?_⟩
  set hAxB : A ⟨x, hxA⟩ ∈ B.domain := apply_mem_domain_of_mem_pcomp_domain hx.2
  set w : X := A ⟨x, hxA⟩ + f (A ⟨x, hxA⟩) • x
  set hw : w ∈ B.domain := B.domain.add_mem hAxB (B.domain.smul_mem (f (A ⟨x, hxA⟩)) hxB)
  have hw_eq : (⟨w, hw⟩ : B.domain) = ⟨A ⟨x, hxA⟩, hAxB⟩ + f (A ⟨x, hxA⟩) • ⟨x, hxB⟩ := rfl
  have hfBw :
      f (B ⟨w, hw⟩) = f (B ⟨A ⟨x, hxA⟩, hAxB⟩) + f (A ⟨x, hxA⟩) * f (B ⟨x, hxB⟩) := by
    rw [hw_eq, B.map_add, B.map_smul, map_add, map_smul, smul_eq_mul]
  have hdecomp :
      f (anticommutatorPMap A B ⟨x, hx⟩) =
        (f (pcomp A B ⟨x, hx.1⟩) - f (A ⟨x, hxA⟩) * f (B ⟨x, hxB⟩)) + f (B ⟨w, hw⟩) := by
    rw [anticommutatorPMap_apply_mk A B hx, map_add, pcomp_apply, hfBw]
    ring
  rw [hdecomp]
  refine (norm_add_le _ _).trans (add_le_add (functional_hrs_uncertainty A B hx f hA hfx).2.2 ?_)
  rw [functionalPrimalUncertainty_neg_functional]
  exact norm_compStrongDual_apply_le f B hB ⟨w, hw⟩

/-! #### Bounded `ContinuousLinearMap` Specializations -/

private theorem norm_comp_top_subtypeL_eq (ψ : StrongDual ℂ X) :
    ‖ψ.comp (⊤ : Submodule ℂ X).subtypeL‖ = ‖ψ‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ψ) fun u ↦ ?_
    exact ψ.le_opNorm u.1
  · refine ContinuousLinearMap.opNorm_le_bound ψ (norm_nonneg _) fun y ↦ ?_
    exact (ψ.comp (⊤ : Submodule ℂ X).subtypeL).le_opNorm ⟨y, Submodule.mem_top⟩

private theorem continuous_comp_toPMap_top (f : StrongDual ℂ X) (A : X →L[ℂ] X) :
    Continuous (f.toLinearMap.comp (A.toLinearMap.toPMap ⊤).toFun) :=
  (f.comp (A.comp (⊤ : Submodule ℂ X).subtypeL)).continuous

@[simp]
private theorem toPMap_top_apply_mk (A : X →L[ℂ] X) (x : X)
    (hx : x ∈ (A.toLinearMap.toPMap ⊤).domain) :
    (A.toLinearMap.toPMap ⊤) ⟨x, hx⟩ = A x :=
  rfl

private theorem functionalDualUncertainty_toPMap_top_eq
    (f : StrongDual ℂ X) (A : X →L[ℂ] X) {x : X}
    (hx : x ∈ (A.toLinearMap.toPMap ⊤).domain) :
    functionalDualUncertainty f (A.toLinearMap.toPMap ⊤)
        (continuous_comp_toPMap_top f A) hx =
      ‖f.comp A - f (A x) • f‖ := by
  rw [functionalDualUncertainty_def, ← norm_comp_top_subtypeL_eq (f.comp A - f (A x) • f)]
  congr 1

private theorem norm_compStrongDual_toPMap_top_eq (f : StrongDual ℂ X) (B : X →L[ℂ] X) :
    ‖compStrongDual f (B.toLinearMap.toPMap ⊤) (continuous_comp_toPMap_top f B)‖ =
      ‖f.comp B‖ :=
  norm_comp_top_subtypeL_eq (f.comp B)

/-- **Bounded Functional Heisenberg–Robertson–Schrödinger Uncertainty Principle.** For bounded
continuous linear operators `A B : X →L[ℂ] X`, any `x : X`, and any `f : StrongDual ℂ X` with
`f x = 1`, we have the unconditional real-norm three-link chain. -/
theorem bounded_functional_hrs_uncertainty
    (A B : X →L[ℂ] X) (x : X) (f : StrongDual ℂ X) (hfx : f x = 1) :
    (1 / 4 : ℝ) * (‖f.comp A - f (A x) • f‖ + ‖B x - f (B x) • x‖) ^ 2 ≤
      (1 / 2 : ℝ) * (‖f.comp A - f (A x) • f‖ ^ 2 + ‖B x - f (B x) • x‖ ^ 2) ∧
    ‖f.comp A - f (A x) • f‖ * ‖B x - f (B x) • x‖ ≤
      (1 / 4 : ℝ) * (‖f.comp A - f (A x) • f‖ + ‖B x - f (B x) • x‖) ^ 2 ∧
    ‖f (A (B x)) - f (A x) * f (B x)‖ ≤
      ‖f.comp A - f (A x) • f‖ * ‖B x - f (B x) • x‖ := by
  have hx :
      x ∈ (pcomp (A.toLinearMap.toPMap ⊤) (B.toLinearMap.toPMap ⊤)).domain ⊓
        (pcomp (B.toLinearMap.toPMap ⊤) (A.toLinearMap.toPMap ⊤)).domain :=
    ⟨mem_pcomp_domain.mpr ⟨Submodule.mem_top, Submodule.mem_top⟩,
      mem_pcomp_domain.mpr ⟨Submodule.mem_top, Submodule.mem_top⟩⟩
  have h := functional_hrs_uncertainty (A.toLinearMap.toPMap ⊤) (B.toLinearMap.toPMap ⊤)
    hx f (continuous_comp_toPMap_top f A) hfx
  simpa only [functionalDualUncertainty_toPMap_top_eq, functionalPrimalUncertainty_def,
    pcomp_apply, toPMap_top_apply_mk] using h

/-- **Bounded functional commutator uncertainty inequality.** For bounded continuous linear
operators `A B : X →L[ℂ] X`, any `x : X`, and any `f : StrongDual ℂ X` with `f x = 1`,
`‖f (A (B x) - B (A x))‖ ≤
  ‖f ∘ A - f (A x) • f‖ * ‖B x - f (B x) • x‖ + ‖f ∘ B‖ * ‖A x - f (A x) • x‖`. -/
theorem bounded_functional_commutator_uncertainty
    (A B : X →L[ℂ] X) (x : X) (f : StrongDual ℂ X) (hfx : f x = 1) :
    ‖f (A (B x) - B (A x))‖ ≤
      ‖f.comp A - f (A x) • f‖ * ‖B x - f (B x) • x‖ +
      ‖f.comp B‖ * ‖A x - f (A x) • x‖ := by
  have hx :
      x ∈ (pcomp (A.toLinearMap.toPMap ⊤) (B.toLinearMap.toPMap ⊤)).domain ⊓
        (pcomp (B.toLinearMap.toPMap ⊤) (A.toLinearMap.toPMap ⊤)).domain :=
    ⟨mem_pcomp_domain.mpr ⟨Submodule.mem_top, Submodule.mem_top⟩,
      mem_pcomp_domain.mpr ⟨Submodule.mem_top, Submodule.mem_top⟩⟩
  have h := functional_commutator_uncertainty (A.toLinearMap.toPMap ⊤) (B.toLinearMap.toPMap ⊤)
    hx f (continuous_comp_toPMap_top f A) (continuous_comp_toPMap_top f B) hfx
  simpa only [functionalDualUncertainty_toPMap_top_eq, norm_compStrongDual_toPMap_top_eq,
    functionalPrimalUncertainty_def, commutatorPMap_apply_mk, toPMap_top_apply_mk] using h

/-- **Bounded functional anticommutator uncertainty equality and inequality.** For bounded
continuous linear operators `A B : X →L[ℂ] X`, any `x : X`, and any `f : StrongDual ℂ X` with
`f x = 1`, the upper bounds with `-x` and `-f` coincide and dominate `‖f (A (B x) + B (A x))‖`. -/
theorem bounded_functional_anticommutator_uncertainty
    (A B : X →L[ℂ] X) (x : X) (f : StrongDual ℂ X) (hfx : f x = 1) :
    ‖f.comp A - f (A x) • f‖ * ‖B x - f (B x) • x‖ +
      ‖f.comp B‖ * ‖A (-x) - f (A (-x)) • (-x)‖ =
    ‖f.comp A - f (A x) • f‖ * ‖B x - f (B x) • x‖ +
      ‖f.comp B‖ * ‖A x - (-f) (A x) • x‖ ∧
    ‖f (A (B x) + B (A x))‖ ≤
      ‖f.comp A - f (A x) • f‖ * ‖B x - f (B x) • x‖ +
      ‖f.comp B‖ * ‖A x - (-f) (A x) • x‖ := by
  have hx :
      x ∈ (pcomp (A.toLinearMap.toPMap ⊤) (B.toLinearMap.toPMap ⊤)).domain ⊓
        (pcomp (B.toLinearMap.toPMap ⊤) (A.toLinearMap.toPMap ⊤)).domain :=
    ⟨mem_pcomp_domain.mpr ⟨Submodule.mem_top, Submodule.mem_top⟩,
      mem_pcomp_domain.mpr ⟨Submodule.mem_top, Submodule.mem_top⟩⟩
  have h := functional_anticommutator_uncertainty (A.toLinearMap.toPMap ⊤) (B.toLinearMap.toPMap ⊤)
    hx f (continuous_comp_toPMap_top f A) (continuous_comp_toPMap_top f B) hfx
  simpa only [functionalDualUncertainty_toPMap_top_eq, norm_compStrongDual_toPMap_top_eq,
    functionalPrimalUncertainty_def, anticommutatorPMap_apply_mk, toPMap_top_apply_mk] using h

end FunctionalUncertaintyPrinciples

/-! ### 3. Deducing the Hilbert-Space HRS Uncertainty Principle from the Functional Principle -/

section HilbertReduction

/-- For a unit vector `‖h‖ = 1` in a complex inner product space, the Riesz functional
`innerSL ℂ h` evaluates to `1` at `h`. -/
theorem innerSL_apply_self_of_norm_eq_one {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {h : H} (hnorm : ‖h‖ = 1) :
    innerSL ℂ h h = 1 := by
  rw [innerSL_apply_apply, inner_self_eq_norm_sq_to_K, hnorm]
  norm_num

/-- On a complex inner product space, restricting the Riesz functional `innerSL ℂ v` to any dense
submodule `p : Submodule ℂ H` preserves its operator norm:
`‖(innerSL ℂ v).comp p.subtypeL‖ = ‖v‖`. -/
theorem norm_innerSL_comp_subtypeL_of_dense {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {p : Submodule ℂ H} (hp : Dense (p : Set H)) (v : H) :
    ‖(innerSL ℂ v).comp p.subtypeL‖ = ‖v‖ := by
  set φ : StrongDual ℂ p := (innerSL ℂ v).comp p.subtypeL
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound φ (norm_nonneg v) fun u ↦ ?_
    exact norm_inner_le_norm v u.1
  · by_cases hv : v = 0
    · subst hv
      simp [norm_nonneg φ]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hsq_le : ‖v‖ * ‖v‖ ≤ ‖φ‖ * ‖v‖ := by
        by_contra! hlt
        set δ : ℝ := (‖v‖ * ‖v‖ - ‖φ‖ * ‖v‖) / (2 * (‖φ‖ + ‖v‖ + 1))
        have hdenom_pos : 0 < 2 * (‖φ‖ + ‖v‖ + 1) := by positivity
        have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlt) hdenom_pos
        obtain ⟨w, hw_mem, hdist⟩ := Metric.mem_closure_iff.mp (hp.closure_eq ▸ Set.mem_univ v)
          δ hδ_pos
        have hvw : ‖v - w‖ ≤ δ := by
          rw [← dist_eq_norm]
          exact hdist.le
        have hw_norm : ‖w‖ ≤ ‖v‖ + δ := by
          have hsub : ‖w‖ ≤ ‖v‖ + ‖v - w‖ := by
            calc
              ‖w‖ = ‖v - (v - w)‖ := by abel_nf
              _ ≤ ‖v‖ + ‖v - w‖ := norm_sub_le _ _
          linarith
        have hφw : ‖inner ℂ v w‖ ≤ ‖φ‖ * (‖v‖ + δ) := by
          calc
            ‖inner ℂ v w‖ = ‖φ ⟨w, hw_mem⟩‖ := rfl
            _ ≤ ‖φ‖ * ‖(⟨w, hw_mem⟩ : p)‖ := φ.le_opNorm ⟨w, hw_mem⟩
            _ = ‖φ‖ * ‖w‖ := rfl
            _ ≤ ‖φ‖ * (‖v‖ + δ) := mul_le_mul_of_nonneg_left hw_norm (norm_nonneg φ)
        have hv_sq : ‖v‖ * ‖v‖ ≤ ‖φ‖ * (‖v‖ + δ) + ‖v‖ * δ := by
          have hself : ‖inner ℂ v v‖ = ‖v‖ * ‖v‖ := by
            rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
              abs_of_nonneg (norm_nonneg v), sq]
          have hsplit : inner ℂ v v = inner ℂ v w + inner ℂ v (v - w) := by
            rw [← inner_add_right, add_sub_cancel]
          calc
            ‖v‖ * ‖v‖ = ‖inner ℂ v v‖ := hself.symm
            _ = ‖inner ℂ v w + inner ℂ v (v - w)‖ := by rw [hsplit]
            _ ≤ ‖inner ℂ v w‖ + ‖inner ℂ v (v - w)‖ := norm_add_le _ _
            _ ≤ ‖φ‖ * (‖v‖ + δ) + ‖v‖ * ‖v - w‖ := add_le_add hφw (norm_inner_le_norm v (v - w))
            _ ≤ ‖φ‖ * (‖v‖ + δ) + ‖v‖ * δ :=
              add_le_add_right (mul_le_mul_of_nonneg_left hvw (norm_nonneg v)) _
        have hprod : (‖φ‖ + ‖v‖) * δ ≤ (‖v‖ * ‖v‖ - ‖φ‖ * ‖v‖) / 2 := by
          calc
            (‖φ‖ + ‖v‖) * δ
              ≤ (‖φ‖ + ‖v‖ + 1) * δ := by
                refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
                linarith
            _ = (‖v‖ * ‖v‖ - ‖φ‖ * ‖v‖) / 2 := by
              dsimp [δ]
              field_simp [hdenom_pos.ne']
        linarith
      exact le_of_mul_le_mul_right hsq_le hv_pos

/-- For a self-adjoint partial linear map `A : H →ₗ.[ℂ] H` and `h ∈ A.domain`, the composed linear
map `(innerSL ℂ h) ∘ A` is continuous on `A.domain`, even when `A` itself is unbounded. -/
theorem continuous_innerSL_comp_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} {h : H}
    (hA : IsSelfAdjoint A) (hhA : h ∈ A.domain) :
    Continuous ((innerSL ℂ h).toLinearMap.comp A.toFun) := by
  have heq :
      ((innerSL ℂ h).toLinearMap.comp A.toFun : A.domain → ℂ) =
        (innerSL ℂ (A ⟨h, hhA⟩)).comp A.domain.subtypeL := by
    ext u
    change inner ℂ h (A u) = inner ℂ (A ⟨h, hhA⟩) u.1
    exact (inner_apply_eq_of_isSelfAdjoint hA hhA u.2).symm
  rw [heq]
  exact ((innerSL ℂ (A ⟨h, hhA⟩)).comp A.domain.subtypeL).continuous

/-- Primal functional uncertainty of `B` at `h` with respect to `innerSL ℂ h` equals the
Hilbert-space uncertainty `hilbertUncertainty B h hhB`. -/
theorem functionalPrimalUncertainty_innerSL_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (B : H →ₗ.[ℂ] H) {h : H} (hhB : h ∈ B.domain) :
    functionalPrimalUncertainty B hhB (innerSL ℂ h) = hilbertUncertainty B h hhB := by
  rw [functionalPrimalUncertainty_def, hilbertUncertainty_def, innerSL_apply_apply]

/-- For a self-adjoint operator `A` on a complex Hilbert space `H` and `h ∈ A.domain`, the dual
functional uncertainty of `A` with respect to `innerSL ℂ h` equals `hilbertUncertainty A h hhA`. -/
theorem functionalDualUncertainty_innerSL_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {h : H} (hhA : h ∈ A.domain) :
    functionalDualUncertainty (innerSL ℂ h) A
        (continuous_innerSL_comp_of_isSelfAdjoint hA hhA) hhA =
      hilbertUncertainty A h hhA := by
  set v : H := A ⟨h, hhA⟩ - inner ℂ h (A ⟨h, hhA⟩) • h
  have hdev_eq :
      functionalDualDeviationCLM (innerSL ℂ h) A
          (continuous_innerSL_comp_of_isSelfAdjoint hA hhA) hhA =
        (innerSL ℂ v).comp A.domain.subtypeL := by
    ext u
    rw [functionalDualDeviationCLM_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      innerSL_apply_apply, innerSL_apply_apply, innerSL_apply_apply, innerSL_apply_apply]
    dsimp [v]
    rw [inner_sub_left, inner_smul_left, (conj_inner_self_apply_of_isSelfAdjoint hA hhA).1,
      inner_apply_eq_of_isSelfAdjoint hA hhA u.2]
  rw [functionalDualUncertainty_def, hdev_eq, norm_innerSL_comp_subtypeL_of_dense hA.dense_domain,
    hilbertUncertainty_def]

/-- For self-adjoint `A` and `h ∈ (pcomp A B).domain ⊓ (pcomp B A).domain`, evaluating `innerSL ℂ h`
on `A B h` shifts `A` onto `h` to give the inner-product covariance
`⟨A h, B h⟩ - ⟨h, A h⟩ ⟨h, B h⟩`. -/
theorem innerSL_pcomp_sub_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {h : H} (hh : h ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) :
    innerSL ℂ h (pcomp A B ⟨h, hh.1⟩) -
        innerSL ℂ h (A ⟨h, pcomp_domain_le B A hh.2⟩) *
          innerSL ℂ h (B ⟨h, pcomp_domain_le A B hh.1⟩) =
      inner ℂ (A ⟨h, pcomp_domain_le B A hh.2⟩)
          (B ⟨h, pcomp_domain_le A B hh.1⟩) -
        inner ℂ h (A ⟨h, pcomp_domain_le B A hh.2⟩) *
          inner ℂ h (B ⟨h, pcomp_domain_le A B hh.1⟩) := by
  set hhA : h ∈ A.domain := pcomp_domain_le B A hh.2
  set hhB : h ∈ B.domain := pcomp_domain_le A B hh.1
  set hBh : B ⟨h, hhB⟩ ∈ A.domain := apply_mem_domain_of_mem_pcomp_domain hh.1
  rw [innerSL_apply_apply, innerSL_apply_apply, innerSL_apply_apply, pcomp_apply,
    ← inner_apply_eq_of_isSelfAdjoint hA hhA hBh]

/-- For self-adjoint operators `A` and `B` and `h ∈ (pcomp A B).domain ⊓ (pcomp B A).domain`, the
functional covariance modulus for `innerSL ℂ h` equals the Hilbert-space quantum covariance
modulus. -/
theorem norm_innerSL_pcomp_sub_eq_covariance {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {h : H}
    (hh : h ∈ (pcomp A B).domain ⊓ (pcomp B A).domain) :
    ‖innerSL ℂ h (pcomp A B ⟨h, hh.1⟩) -
        innerSL ℂ h (A ⟨h, pcomp_domain_le B A hh.2⟩) *
          innerSL ℂ h (B ⟨h, pcomp_domain_le A B hh.1⟩)‖ =
      ‖inner ℂ (B ⟨h, pcomp_domain_le A B hh.1⟩)
          (A ⟨h, pcomp_domain_le B A hh.2⟩) -
        inner ℂ h (A ⟨h, pcomp_domain_le B A hh.2⟩) *
          inner ℂ h (B ⟨h, pcomp_domain_le A B hh.1⟩)‖ :=
  (congrArg norm (innerSL_pcomp_sub_eq hA hh)).trans (norm_inner_covariance_symm hA hB hh)

/-- **Deduction of the Hilbert-space Heisenberg–Robertson–Schrödinger Uncertainty Principle from
`functional_hrs_uncertainty`.** Specializing the Banach-space functional uncertainty principle to
`f = innerSL ℂ h` recovers the Hilbert-space covariance bound and Schrödinger decomposition for
arbitrary unbounded self-adjoint operators `A B : H →ₗ.[ℂ] H`. -/
theorem hrs_from_functional_uncertainty {H : Type*} [NormedAddCommGroup H]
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
              inner ℂ h (B ⟨h, pcomp_domain_le A B hh.1⟩)‖ ^ 2) / 2 := by
  set hhA : h ∈ A.domain := pcomp_domain_le B A hh.2
  set hhB : h ∈ B.domain := pcomp_domain_le A B hh.1
  have hfh : innerSL ℂ h h = 1 := innerSL_apply_self_of_norm_eq_one hnorm
  have hcontA : Continuous ((innerSL ℂ h).toLinearMap.comp A.toFun) :=
    continuous_innerSL_comp_of_isSelfAdjoint hA hhA
  have hfunc := (functional_hrs_uncertainty A B hh (innerSL ℂ h) hcontA hfh).2.2
  rw [norm_innerSL_pcomp_sub_eq_covariance hA hB hh,
    functionalDualUncertainty_innerSL_eq hA hhA,
    functionalPrimalUncertainty_innerSL_eq B hhB] at hfunc
  exact ⟨hfunc, heisenberg_robertson_schrodinger_rhs_eq hA hB hh⟩

/-! #### Explicit Regularity Contrast on the Unbounded $\ell^2(\mathbb{N}, \mathbb{C})$ Witness -/

/-- `witnessState` belongs to `witnessUnboundedDiag.domain`. -/
theorem witnessState_mem_witnessUnboundedDiag_domain :
    witnessState ∈ witnessUnboundedDiag.domain :=
  pcomp_domain_le witnessSwapPMap witnessUnboundedDiag witnessState_mem_inter_domain.2

/-- Although `witnessUnboundedDiag` is not Lipschitz into `lp (fun _ : ℕ ↦ ℂ) 2`
(`not_isLipschitz_witnessUnboundedDiag`), its composition with `innerSL ℂ witnessState` is
continuous on `witnessUnboundedDiag.domain`. -/
theorem continuous_innerSL_witnessState_comp_witnessUnboundedDiag :
    Continuous ((innerSL ℂ witnessState).toLinearMap.comp witnessUnboundedDiag.toFun) :=
  continuous_innerSL_comp_of_isSelfAdjoint isSelfAdjoint_witnessUnboundedDiag
    witnessState_mem_witnessUnboundedDiag_domain

/-- Moreover, `(innerSL ℂ witnessState) ∘ witnessUnboundedDiag` is globally Lipschitz into `ℂ` on
`witnessUnboundedDiag.domain`, contrasting directly with `not_isLipschitz_witnessUnboundedDiag`. -/
theorem isLipschitz_innerSL_witnessState_comp_witnessUnboundedDiag :
    ¬ Metric.IsLipschitz witnessUnboundedDiag ∧
      Metric.IsLipschitz ((innerSL ℂ witnessState).toLinearMap.comp witnessUnboundedDiag.toFun) :=
  ⟨not_isLipschitz_witnessUnboundedDiag,
    (compStrongDual (innerSL ℂ witnessState) witnessUnboundedDiag
      continuous_innerSL_witnessState_comp_witnessUnboundedDiag).lipschitzWith.isLipschitz⟩

end HilbertReduction

/-! ### 4. Non-Hilbert Banach-Space Witness on $\ell^\infty(\mathrm{Fin}\,2, \mathbb{C})$ -/

section NonHilbertBanachWitness

private theorem norm_fin2_eq_max (w : Fin 2 → ℂ) : ‖w‖ = max ‖w 0‖ ‖w 1‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      match i with
      | ⟨0, _⟩ => exact le_max_left ‖w 0‖ ‖w 1‖
      | ⟨1, _⟩ => exact le_max_right ‖w 0‖ ‖w 1‖)
    (max_le (norm_le_pi_norm w 0) (norm_le_pi_norm w 1))

/-- Failure of the parallelogram identity on `Fin 2 → ℂ` (equipped with the complex $\ell^\infty$
supremum norm), certifying that `Fin 2 → ℂ` is a genuine non-Hilbert complex Banach space whose
norm is not induced by any inner product. -/
theorem exists_parallelogram_law_failure_fin2_complex :
    ∃ u v : Fin 2 → ℂ, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 ≠ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  let u : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  let v : Fin 2 → ℂ := fun i ↦ if i = 0 then 0 else 1
  refine ⟨u, v, ?_⟩
  have hu : ‖u‖ = 1 := by
    rw [norm_fin2_eq_max]
    simp [u]
  have hv : ‖v‖ = 1 := by
    rw [norm_fin2_eq_max]
    simp [v]
  have huv_add : ‖u + v‖ = 1 := by
    rw [norm_fin2_eq_max]
    simp [u, v]
  have huv_sub : ‖u - v‖ = 1 := by
    rw [norm_fin2_eq_max]
    simp [u, v]
  rw [huv_add, huv_sub, hu, hv]
  norm_num

/-- Nilpotent bounded linear operator $A(w_0, w_1) = (w_1, 0)$ on `Fin 2 → ℂ`. -/
noncomputable def fin2NilpotentCLM : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun i : Fin 2 ↦
    if i = 0 then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1 else 0

/-- Explicit equational unfolding of `fin2NilpotentCLM`. -/
theorem fin2NilpotentCLM_def :
    fin2NilpotentCLM =
      ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1 else 0 :=
  rfl

/-- Coordinate-swap bounded linear operator $B(w_0, w_1) = (w_1, w_0)$ on `Fin 2 → ℂ`. -/
noncomputable def fin2SwapCLM : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun i : Fin 2 ↦
    if i = 0 then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1
    else ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0

/-- Explicit equational unfolding of `fin2SwapCLM`. -/
theorem fin2SwapCLM_def :
    fin2SwapCLM =
      ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1
        else ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 :=
  rfl

/-- Distinguished state $x = (1, 0)$ in `Fin 2 → ℂ`. -/
def fin2WitnessVec : Fin 2 → ℂ :=
  fun i ↦ if i = 0 then 1 else 0

/-- Explicit equational unfolding of `fin2WitnessVec`. -/
theorem fin2WitnessVec_def : fin2WitnessVec = fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0 :=
  rfl

/-- Coordinate-zero evaluation functional $f(w) = w_0$ in `StrongDual ℂ (Fin 2 → ℂ)`. -/
noncomputable def fin2WitnessDual : StrongDual ℂ (Fin 2 → ℂ) :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0

/-- Explicit equational unfolding of `fin2WitnessDual`. -/
theorem fin2WitnessDual_def :
    fin2WitnessDual = ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 :=
  rfl

/-- **Non-Hilbert Banach-space intended-domain witness.** On the non-Hilbert Banach space
`Fin 2 → ℂ`, there exist bounded linear operators `A, B`, a vector `x`, and a continuous linear
functional `f` satisfying `f x = 1` with strictly positive functional covariance, commutator, and
anticommutator lower bounds simultaneously. -/
theorem exists_nonHilbert_functional_uncertainty_witness :
    ∃ (A B : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))
      (x : Fin 2 → ℂ) (f : StrongDual ℂ (Fin 2 → ℂ)),
      f x = 1 ∧
      0 < ‖f (A (B x) - B (A x))‖ ∧
      0 < ‖f (A (B x)) - f (A x) * f (B x)‖ ∧
      0 < ‖f (A (B x) + B (A x))‖ := by
  refine ⟨fin2NilpotentCLM, fin2SwapCLM, fin2WitnessVec, fin2WitnessDual, ?_, ?_, ?_, ?_⟩
  · simp [fin2WitnessDual_def, fin2WitnessVec_def]
  · simp [fin2NilpotentCLM_def, fin2SwapCLM_def, fin2WitnessVec_def, fin2WitnessDual_def]
  · simp [fin2NilpotentCLM_def, fin2SwapCLM_def, fin2WitnessVec_def, fin2WitnessDual_def]
  · simp [fin2NilpotentCLM_def, fin2SwapCLM_def, fin2WitnessVec_def, fin2WitnessDual_def]

end NonHilbertBanachWitness

end Papers.arxiv_2403_17946
