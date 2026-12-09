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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2403_17946.PointedLipschitz

import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# Nonlinear Uncertainty Principles, Linear Repairs, and Counterexamples

This module formalizes the nonlinear uncertainty principles, commutator and anticommutator bounds,
submodule-domain linear specializations, and counterexamples corresponding to Section 2 (Theorem
2.1, Corollary 2.2, and Corollary 2.3) of K. Mahesh Krishna, *Nonlinear
Heisenberg-Robertson-Schrodinger Uncertainty Principle* (`arXiv:2403.17946v3`), under standard Lean
axioms.

Given a complex normed space $X$, pointed subsets $M, N \subseteq X$ containing $0$, pointed
Lipschitz maps $A : M \to X$ and $B : N \to X$ with $A(0) = B(0) = 0$, a point $x \in M \cap N$,
and a pointed Lipschitz functional $f \in \mathcal{X}^\# = \mathrm{Lip}_0(X, \mathbb{C})$, we
establish:

1. **Sharp nonlinear deviation uncertainty principles**: For arbitrary pointed Lipschitz maps and
   functionals, whenever the primal deviation vector $u_B \coloneqq B x - f(B x) x$ belongs to $M$,
   the dual uncertainty $\nabla(f, A, x)$ and primal uncertainty $\Delta(B, x, f)$ satisfy the
   three-step inequality chain
   $$\frac{1}{2}\bigl(\nabla(f, A, x)^2 + \Delta(B, x, f)^2\bigr)
     \ge \frac{1}{4}\bigl(\nabla(f, A, x) + \Delta(B, x, f)\bigr)^2
     \ge \nabla(f, A, x)\Delta(B, x, f)
     \ge \bigl|f(A u_B) - f(A x) f(u_B)\bigr|,$$
   together with nonlinear commutator-deviation and anticommutator-deviation bounds when
   $A x \mp f(A x) x \in N$, and unconditional global versions on $X$.
2. **Submodule-domain linear covariance, commutator, and anticommutator forms**:
   - For the exact covariance inequality $|f(A B x) - f(A x) f(B x)| \le \nabla(f, A, x)
     \Delta(B, x, f)$ (`submodule_linear_hrs_uncertainty`), linearity of $A \in \mathcal{L}(M, X)$
     on a submodule $M \le X$ and of $f = \mathrm{dualToLipZero}(\varphi)$ ($\varphi \in X^*$ with
     $\varphi(x) = 1$) suffices: $B : N \to X$ may be an arbitrary nonlinear pointed Lipschitz map
     on any pointed subset $N \subseteq X$ satisfying $x \in M \cap N$ and $B x \in M$.
   - For the exact commutator $|f([A, B] x)|$ and anticommutator $|f(\{A, B\} x)|$ inequalities
     (`submodule_linear_commutator_uncertainty`, `submodule_linear_anticommutator_uncertainty`),
     additivity and $\mathbb{C}$-homogeneity of $B \in \mathcal{L}(N, X)$ on a submodule $N \le X$
     (with $A x \in N$) are additionally required.
3. **Counterexamples on $\mathbb{C}$ and $\mathbb{C}^2$**: Concrete witnesses demonstrating that
   the unexpanded covariance, commutator, and anticommutator lower bounds fail when $A$ is nonlinear
   (even with $B$ and $f$ bounded $\mathbb{C}$-linear and $f(x) = 1$), that the covariance bound
   fails when $f \in \mathbb{C}^\#$ is nonlinear (even with $A, B$ bounded $\mathbb{C}$-linear and
   $f(x) = 1$), that both the commutator and anticommutator bounds fail when $B$ is nonlinear (even
   with $A$ and $f$ bounded $\mathbb{C}$-linear and $f(x) = 1$), and that both $B x$ and
   $B x - f(B x) x$ can escape a proper subset $M \subsetneq \mathbb{C}$ without explicit domain
   invariance.
4. **Non-degenerate intended-domain witnesses on $\mathbb{C}^2$**: Witnesses on
   `EuclideanSpace ℂ (Fin 2)` with $f(x) = 1$ achieving strictly positive lower bounds both in the
   all-nonlinear deviation inequality (`exists_strict_pos_nonlinear_hrs_witness`) and in the
   linear-$A$/nonlinear-$B$ covariance inequality
   (`exists_strict_pos_linear_left_nonlinear_right_hrs_witness`).

## Main declarations

* `Papers.arxiv_2403_17946.nonlinear_hrs_uncertainty_deviation`,
  `Papers.arxiv_2403_17946.global_nonlinear_hrs_uncertainty_deviation`: sharp three-step
  nonlinear deviation uncertainty chains on pointed subsets and globally on $X$.
* `Papers.arxiv_2403_17946.nonlinear_commutator_deviation_uncertainty`,
  `Papers.arxiv_2403_17946.global_nonlinear_commutator_deviation_uncertainty`,
  `Papers.arxiv_2403_17946.nonlinear_anticommutator_deviation_uncertainty`,
  `Papers.arxiv_2403_17946.global_nonlinear_anticommutator_deviation_uncertainty`: sharp
  nonlinear commutator-deviation and anticommutator-deviation bounds (with both sign variants).
* `Papers.arxiv_2403_17946.ofSubmoduleCLM`,
  `Papers.arxiv_2403_17946.submodule_linear_hrs_uncertainty`,
  `Papers.arxiv_2403_17946.submodule_linear_commutator_uncertainty`,
  `Papers.arxiv_2403_17946.submodule_linear_anticommutator_uncertainty`: isometric embedding of
  continuous submodule-domain linear operators, the sharp covariance bound for continuous linear
  $A$ and arbitrary nonlinear pointed Lipschitz $B$, and the recovered commutator and
  anticommutator bounds under $\varphi(x) = 1$.
* `Papers.arxiv_2403_17946.counterexample_nonlinear_map_hrs_commutator_anticommutator`,
  `Papers.arxiv_2403_17946.counterexample_nonlinear_functional_hrs`,
  `Papers.arxiv_2403_17946.counterexample_subset_domain_escape`,
  `Papers.arxiv_2403_17946.counterexample_nonlinear_right_commutator_anticommutator`:
  counterexamples on $\mathbb{C}$ and `EuclideanSpace ℂ (Fin 2)`.
* `Papers.arxiv_2403_17946.exists_strict_pos_nonlinear_hrs_witness`,
  `Papers.arxiv_2403_17946.exists_strict_pos_linear_left_nonlinear_right_hrs_witness`:
  non-degenerate witnesses on `EuclideanSpace ℂ (Fin 2)` with strictly positive lower bounds.

## Source correspondence

* `HEISENBERG.tex`, Section 2, Theorem 2.1 (lines 135–151): `nonlinear_hrs_uncertainty_deviation`,
  `global_nonlinear_hrs_uncertainty_deviation`, `submodule_linear_hrs_uncertainty`,
  `counterexample_nonlinear_map_hrs_commutator_anticommutator`,
  `counterexample_nonlinear_functional_hrs`, `counterexample_subset_domain_escape`.
* `HEISENBERG.tex`, Section 2, Corollary 2.2 (lines 152–168):
  `nonlinear_commutator_deviation_uncertainty`, `nonlinear_commutator_deviation_uncertainty_add`,
  `global_nonlinear_commutator_deviation_uncertainty`,
  `global_nonlinear_commutator_deviation_uncertainty_add`,
  `submodule_linear_commutator_uncertainty`,
  `counterexample_nonlinear_map_hrs_commutator_anticommutator`,
  `counterexample_nonlinear_right_commutator_anticommutator`.
* `HEISENBERG.tex`, Section 2, Corollary 2.3 (lines 169–185):
  `nonlinear_anticommutator_deviation_uncertainty`,
  `nonlinear_anticommutator_deviation_uncertainty_sub`,
  `global_nonlinear_anticommutator_deviation_uncertainty`,
  `global_nonlinear_anticommutator_deviation_uncertainty_sub`,
  `submodule_linear_anticommutator_uncertainty`,
  `counterexample_nonlinear_map_hrs_commutator_anticommutator`,
  `counterexample_nonlinear_right_commutator_anticommutator`.

## Formalization Notes

In `arXiv:2403.17946v3` (`HEISENBERG.tex`, Section 2, lines 146–147, 162–163, and 179–180), the
displayed derivations of Theorem 2.1, Corollary 2.2, and Corollary 2.3 expand
$[f A - f(A x) f][B x - f(B x) x]$ as $f(A B x) - f(B x) f(A x) - f(A x) f(B x) +
f(A x) f(B x) f(x)$ and rewrite $f(A B x \mp B A x) \pm (f B)[A x \mp f(A x) x]$ as
$f(A B x) - f(A x) f(B x)$. For Theorem 2.1, that expansion requires additivity and
$\mathbb{C}$-homogeneity of $f \circ A$ and $f$ together with $B x \in \mathcal{M}$, while $B$ may
remain an arbitrary nonlinear pointed Lipschitz map (`submodule_linear_hrs_uncertainty`); for
Corollaries 2.2 and 2.3, linearity of $f \circ B$ and $A x \in \mathcal{N}$ are also required
(`counterexample_nonlinear_right_commutator_anticommutator`). Meanwhile, the deviation inequalities
formalized in Section 1 hold unconditionally for all pointed Lipschitz maps and functionals. See
`README.md#formalization-notes` for details.
-/

@[expose] public section

namespace Papers.arxiv_2403_17946

/-! ### 1. Sharp Repaired Nonlinear Uncertainty Principles -/

section NonlinearDeviationUncertainty

private lemma quarter_add_sq_le_half_sq_add (a b : ℝ) :
    (1 / 4 : ℝ) * (a + b) ^ 2 ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private lemma mul_le_quarter_add_sq (a b : ℝ) :
    a * b ≤ (1 / 4 : ℝ) * (a + b) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Sharp nonlinear deviation bound on pointed subsets: whenever the primal deviation vector
`B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x` belongs to `M`, evaluating the dual deviation of `A` at this
vector is bounded by `dualUncertainty f A hxM * primalUncertainty B hxN f`. -/
theorem norm_nonlinear_deviation_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M N : Set X} {h0M : (0 : X) ∈ M} {h0N : (0 : X) ∈ N}
    (A : PointedLipschitz M ⟨0, h0M⟩ X) (B : PointedLipschitz N ⟨0, h0N⟩ X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N) (f : LipZeroDual X)
    (hdev : B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x ∈ M) :
    ‖f (A ⟨B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x, hdev⟩) -
        f (A ⟨x, hxM⟩) * f (B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x)‖ ≤
      dualUncertainty f A hxM * primalUncertainty B hxN f := by
  rw [primalUncertainty_def]
  exact norm_dualDeviation_apply_le f A hxM ⟨B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x, hdev⟩

/-- Sharp nonlinear Heisenberg--Robertson--Schrödinger uncertainty chain in deviation form on
pointed subsets `M, N ⊆ X` containing `0`: for arbitrary pointed Lipschitz maps `A` on `M` and `B`
on `N` and any `f : LipZeroDual X`, provided `B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x ∈ M`, the quadratic
mean, arithmetic mean, and product of `dualUncertainty f A hxM` and `primalUncertainty B hxN f`
bound the nonlinear deviation `‖f (A u_B) - f (A x) * f u_B‖`. -/
theorem nonlinear_hrs_uncertainty_deviation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M N : Set X} {h0M : (0 : X) ∈ M} {h0N : (0 : X) ∈ N}
    (A : PointedLipschitz M ⟨0, h0M⟩ X) (B : PointedLipschitz N ⟨0, h0N⟩ X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N) (f : LipZeroDual X)
    (hdev : B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x ∈ M) :
    (1 / 4 : ℝ) * (dualUncertainty f A hxM + primalUncertainty B hxN f) ^ 2 ≤
        (1 / 2 : ℝ) * (dualUncertainty f A hxM ^ 2 + primalUncertainty B hxN f ^ 2) ∧
      dualUncertainty f A hxM * primalUncertainty B hxN f ≤
        (1 / 4 : ℝ) * (dualUncertainty f A hxM + primalUncertainty B hxN f) ^ 2 ∧
      ‖f (A ⟨B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x, hdev⟩) -
          f (A ⟨x, hxM⟩) * f (B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x)‖ ≤
        dualUncertainty f A hxM * primalUncertainty B hxN f :=
  ⟨quarter_add_sq_le_half_sq_add _ _,
    mul_le_quarter_add_sq _ _,
    norm_nonlinear_deviation_le A B hxM hxN f hdev⟩

/-- Global-domain nonlinear deviation bound on `X`: for any pointed Lipschitz self-maps
`A, B : PointedLipschitz X 0 X`, vector `x : X`, and functional `f : LipZeroDual X`, the evaluation
of `f ∘ A - f(A x) f` at `B x - f(B x) • x` is bounded by the product of `globalDualUncertainty`
and `globalPrimalUncertainty`. -/
theorem norm_global_nonlinear_deviation_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A B : PointedLipschitz X 0 X) (x : X) (f : LipZeroDual X) :
    ‖f (A (B x - f (B x) • x)) - f (A x) * f (B x - f (B x) • x)‖ ≤
      globalDualUncertainty f A x * globalPrimalUncertainty B x f := by
  rw [globalPrimalUncertainty_def]
  exact norm_globalDual_apply_le f A x (B x - f (B x) • x)

/-- Global-domain nonlinear Heisenberg--Robertson--Schrödinger uncertainty chain in deviation form
for pointed Lipschitz self-maps `A, B : PointedLipschitz X 0 X`, vector `x : X`, and functional
`f : LipZeroDual X`, requiring no subset-invariance hypotheses. -/
theorem global_nonlinear_hrs_uncertainty_deviation {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (A B : PointedLipschitz X 0 X) (x : X) (f : LipZeroDual X) :
    (1 / 4 : ℝ) * (globalDualUncertainty f A x + globalPrimalUncertainty B x f) ^ 2 ≤
        (1 / 2 : ℝ) * (globalDualUncertainty f A x ^ 2 + globalPrimalUncertainty B x f ^ 2) ∧
      globalDualUncertainty f A x * globalPrimalUncertainty B x f ≤
        (1 / 4 : ℝ) * (globalDualUncertainty f A x + globalPrimalUncertainty B x f) ^ 2 ∧
      ‖f (A (B x - f (B x) • x)) - f (A x) * f (B x - f (B x) • x)‖ ≤
        globalDualUncertainty f A x * globalPrimalUncertainty B x f :=
  ⟨quarter_add_sq_le_half_sq_add _ _,
    mul_le_quarter_add_sq _ _,
    norm_global_nonlinear_deviation_le A B x f⟩

private lemma norm_comp_apply_deviation_sub_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {M N : Set X} {h0M : (0 : X) ∈ M} {h0N : (0 : X) ∈ N}
    (A : PointedLipschitz M ⟨0, h0M⟩ X) (B : PointedLipschitz N ⟨0, h0N⟩ X)
    {x : X} (hxM : x ∈ M) (f : LipZeroDual X)
    (hdevA : A ⟨x, hxM⟩ - f (A ⟨x, hxM⟩) • x ∈ N) :
    ‖f (B ⟨A ⟨x, hxM⟩ - f (A ⟨x, hxM⟩) • x, hdevA⟩)‖ ≤
      ‖f.comp B‖ * primalUncertainty A hxM f := by
  rw [primalUncertainty_def, ← PointedLipschitz.comp_apply f B]
  exact PointedLipschitz.norm_subtype_apply_le_norm (f.comp B)
    ⟨A ⟨x, hxM⟩ - f (A ⟨x, hxM⟩) • x, hdevA⟩

private lemma norm_comp_apply_deviation_add_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {M N : Set X} {h0M : (0 : X) ∈ M} {h0N : (0 : X) ∈ N}
    (A : PointedLipschitz M ⟨0, h0M⟩ X) (B : PointedLipschitz N ⟨0, h0N⟩ X)
    {x : X} (hxM : x ∈ M) (f : LipZeroDual X)
    (hdevA_pos : A ⟨x, hxM⟩ + f (A ⟨x, hxM⟩) • x ∈ N) :
    ‖f (B ⟨A ⟨x, hxM⟩ + f (A ⟨x, hxM⟩) • x, hdevA_pos⟩)‖ ≤
      ‖f.comp B‖ * primalUncertainty A hxM (-f) := by
  rw [primalUncertainty_neg_functional, ← PointedLipschitz.comp_apply f B]
  exact PointedLipschitz.norm_subtype_apply_le_norm (f.comp B)
    ⟨A ⟨x, hxM⟩ + f (A ⟨x, hxM⟩) • x, hdevA_pos⟩

/-- Sharp nonlinear commutator-deviation uncertainty bound on pointed subsets `M, N ⊆ X`: under
`B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x ∈ M` and `A ⟨x, hxM⟩ - f (A ⟨x, hxM⟩) • x ∈ N`, the difference
between the `A`-deviation at `B x - f(B x) • x` and `(f ∘ B)(A x - f(A x) • x)` is bounded by
`dualUncertainty f A hxM * primalUncertainty B hxN f + ‖f.comp B‖ * primalUncertainty A hxM f`. -/
theorem nonlinear_commutator_deviation_uncertainty {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {M N : Set X} {h0M : (0 : X) ∈ M} {h0N : (0 : X) ∈ N}
    (A : PointedLipschitz M ⟨0, h0M⟩ X) (B : PointedLipschitz N ⟨0, h0N⟩ X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N) (f : LipZeroDual X)
    (hdevB : B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x ∈ M)
    (hdevA : A ⟨x, hxM⟩ - f (A ⟨x, hxM⟩) • x ∈ N) :
    ‖(f (A ⟨B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x, hdevB⟩) -
          f (A ⟨x, hxM⟩) * f (B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x)) -
        f (B ⟨A ⟨x, hxM⟩ - f (A ⟨x, hxM⟩) • x, hdevA⟩)‖ ≤
      dualUncertainty f A hxM * primalUncertainty B hxN f +
        ‖f.comp B‖ * primalUncertainty A hxM f :=
  (norm_sub_le _ _).trans (add_le_add
    (norm_nonlinear_deviation_le A B hxM hxN f hdevB)
    (norm_comp_apply_deviation_sub_le A B hxM f hdevA))

/-- Additive sign variant of `nonlinear_commutator_deviation_uncertainty` on pointed subsets
`M, N ⊆ X`. -/
theorem nonlinear_commutator_deviation_uncertainty_add {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {M N : Set X} {h0M : (0 : X) ∈ M} {h0N : (0 : X) ∈ N}
    (A : PointedLipschitz M ⟨0, h0M⟩ X) (B : PointedLipschitz N ⟨0, h0N⟩ X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N) (f : LipZeroDual X)
    (hdevB : B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x ∈ M)
    (hdevA : A ⟨x, hxM⟩ - f (A ⟨x, hxM⟩) • x ∈ N) :
    ‖(f (A ⟨B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x, hdevB⟩) -
          f (A ⟨x, hxM⟩) * f (B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x)) +
        f (B ⟨A ⟨x, hxM⟩ - f (A ⟨x, hxM⟩) • x, hdevA⟩)‖ ≤
      dualUncertainty f A hxM * primalUncertainty B hxN f +
        ‖f.comp B‖ * primalUncertainty A hxM f :=
  (norm_add_le _ _).trans (add_le_add
    (norm_nonlinear_deviation_le A B hxM hxN f hdevB)
    (norm_comp_apply_deviation_sub_le A B hxM f hdevA))

/-- Global-domain nonlinear commutator-deviation uncertainty bound on `X` for pointed Lipschitz
self-maps `A, B : PointedLipschitz X 0 X`. -/
theorem global_nonlinear_commutator_deviation_uncertainty {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (A B : PointedLipschitz X 0 X) (x : X) (f : LipZeroDual X) :
    ‖(f (A (B x - f (B x) • x)) - f (A x) * f (B x - f (B x) • x)) -
        f (B (A x - f (A x) • x))‖ ≤
      globalDualUncertainty f A x * globalPrimalUncertainty B x f +
        ‖f.comp B‖ * globalPrimalUncertainty A x f := by
  refine (norm_sub_le _ _).trans (add_le_add (norm_global_nonlinear_deviation_le A B x f) ?_)
  rw [globalPrimalUncertainty_def, ← PointedLipschitz.comp_apply f B]
  exact (f.comp B).norm_apply_le_norm (A x - f (A x) • x)

/-- Additive sign variant of `global_nonlinear_commutator_deviation_uncertainty` on `X`. -/
theorem global_nonlinear_commutator_deviation_uncertainty_add {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (A B : PointedLipschitz X 0 X) (x : X) (f : LipZeroDual X) :
    ‖(f (A (B x - f (B x) • x)) - f (A x) * f (B x - f (B x) • x)) +
        f (B (A x - f (A x) • x))‖ ≤
      globalDualUncertainty f A x * globalPrimalUncertainty B x f +
        ‖f.comp B‖ * globalPrimalUncertainty A x f := by
  refine (norm_add_le _ _).trans (add_le_add (norm_global_nonlinear_deviation_le A B x f) ?_)
  rw [globalPrimalUncertainty_def, ← PointedLipschitz.comp_apply f B]
  exact (f.comp B).norm_apply_le_norm (A x - f (A x) • x)

/-- Sharp nonlinear anticommutator-deviation uncertainty bound on pointed subsets `M, N ⊆ X`: under
`B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x ∈ M` and `A ⟨x, hxM⟩ + f (A ⟨x, hxM⟩) • x ∈ N`, the sum of the
`A`-deviation at `B x - f(B x) • x` and `(f ∘ B)(A x + f(A x) • x)` is bounded by
`dualUncertainty f A hxM * primalUncertainty B hxN f + ‖f.comp B‖ * primalUncertainty A hxM (-f)`.
-/
theorem nonlinear_anticommutator_deviation_uncertainty {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {M N : Set X} {h0M : (0 : X) ∈ M} {h0N : (0 : X) ∈ N}
    (A : PointedLipschitz M ⟨0, h0M⟩ X) (B : PointedLipschitz N ⟨0, h0N⟩ X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N) (f : LipZeroDual X)
    (hdevB : B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x ∈ M)
    (hdevA_pos : A ⟨x, hxM⟩ + f (A ⟨x, hxM⟩) • x ∈ N) :
    ‖(f (A ⟨B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x, hdevB⟩) -
          f (A ⟨x, hxM⟩) * f (B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x)) +
        f (B ⟨A ⟨x, hxM⟩ + f (A ⟨x, hxM⟩) • x, hdevA_pos⟩)‖ ≤
      dualUncertainty f A hxM * primalUncertainty B hxN f +
        ‖f.comp B‖ * primalUncertainty A hxM (-f) :=
  (norm_add_le _ _).trans (add_le_add
    (norm_nonlinear_deviation_le A B hxM hxN f hdevB)
    (norm_comp_apply_deviation_add_le A B hxM f hdevA_pos))

/-- Subtractive sign variant of `nonlinear_anticommutator_deviation_uncertainty` on pointed subsets
`M, N ⊆ X`. -/
theorem nonlinear_anticommutator_deviation_uncertainty_sub {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {M N : Set X} {h0M : (0 : X) ∈ M} {h0N : (0 : X) ∈ N}
    (A : PointedLipschitz M ⟨0, h0M⟩ X) (B : PointedLipschitz N ⟨0, h0N⟩ X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N) (f : LipZeroDual X)
    (hdevB : B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x ∈ M)
    (hdevA_pos : A ⟨x, hxM⟩ + f (A ⟨x, hxM⟩) • x ∈ N) :
    ‖(f (A ⟨B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x, hdevB⟩) -
          f (A ⟨x, hxM⟩) * f (B ⟨x, hxN⟩ - f (B ⟨x, hxN⟩) • x)) -
        f (B ⟨A ⟨x, hxM⟩ + f (A ⟨x, hxM⟩) • x, hdevA_pos⟩)‖ ≤
      dualUncertainty f A hxM * primalUncertainty B hxN f +
        ‖f.comp B‖ * primalUncertainty A hxM (-f) :=
  (norm_sub_le _ _).trans (add_le_add
    (norm_nonlinear_deviation_le A B hxM hxN f hdevB)
    (norm_comp_apply_deviation_add_le A B hxM f hdevA_pos))

/-- Global-domain nonlinear anticommutator-deviation uncertainty bound on `X` for pointed Lipschitz
self-maps `A, B : PointedLipschitz X 0 X`. -/
theorem global_nonlinear_anticommutator_deviation_uncertainty {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (A B : PointedLipschitz X 0 X) (x : X) (f : LipZeroDual X) :
    ‖(f (A (B x - f (B x) • x)) - f (A x) * f (B x - f (B x) • x)) +
        f (B (A x + f (A x) • x))‖ ≤
      globalDualUncertainty f A x * globalPrimalUncertainty B x f +
        ‖f.comp B‖ * globalPrimalUncertainty A x (-f) := by
  refine (norm_add_le _ _).trans (add_le_add (norm_global_nonlinear_deviation_le A B x f) ?_)
  rw [globalPrimalUncertainty_neg_functional, ← PointedLipschitz.comp_apply f B]
  exact (f.comp B).norm_apply_le_norm (A x + f (A x) • x)

/-- Subtractive sign variant of `global_nonlinear_anticommutator_deviation_uncertainty` on `X`. -/
theorem global_nonlinear_anticommutator_deviation_uncertainty_sub {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (A B : PointedLipschitz X 0 X) (x : X) (f : LipZeroDual X) :
    ‖(f (A (B x - f (B x) • x)) - f (A x) * f (B x - f (B x) • x)) -
        f (B (A x + f (A x) • x))‖ ≤
      globalDualUncertainty f A x * globalPrimalUncertainty B x f +
        ‖f.comp B‖ * globalPrimalUncertainty A x (-f) := by
  refine (norm_sub_le _ _).trans (add_le_add (norm_global_nonlinear_deviation_le A B x f) ?_)
  rw [globalPrimalUncertainty_neg_functional, ← PointedLipschitz.comp_apply f B]
  exact (f.comp B).norm_apply_le_norm (A x + f (A x) • x)

end NonlinearDeviationUncertainty

/-! ### 2. Repaired Covariance, Commutator, and Anticommutator Forms on Submodules -/

section SubmoduleLinearUncertainty

/-- Canonical $\mathbb{C}$-linear isometric embedding of continuous linear maps `M →L[ℂ] X` defined
on a submodule `M : Submodule ℂ X` into `PointedLipschitz (M : Set X) ⟨0, M.zero_mem⟩ X`. -/
noncomputable def ofSubmoduleCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : Submodule ℂ X) :
    (M →L[ℂ] X) →ₗᵢ[ℂ] PointedLipschitz (M : Set X) ⟨0, M.zero_mem⟩ X where
  toFun T :=
    { toFun := fun u ↦ T ⟨u.1, u.2⟩
      isLipschitz := by
        refine Metric.isLipschitz_iff_exists_real.mpr ⟨‖T‖, norm_nonneg T, fun u v ↦ ?_⟩
        calc dist (T ⟨u.1, u.2⟩) (T ⟨v.1, v.2⟩)
          _ = ‖T (⟨u.1, u.2⟩ - ⟨v.1, v.2⟩)‖ := by rw [dist_eq_norm, ← map_sub]
          _ ≤ ‖T‖ * ‖(⟨u.1, u.2⟩ - ⟨v.1, v.2⟩ : M)‖ := T.le_opNorm _
          _ = ‖T‖ * dist u v := by
            rw [Subtype.dist_eq, dist_eq_norm]
            rfl
      map_basepoint := by exact map_zero T }
  map_add' T S := by ext u; rfl
  map_smul' c T := by ext u; rfl
  norm_map' T := by
    let TL : PointedLipschitz (M : Set X) ⟨0, M.zero_mem⟩ X :=
      { toFun := fun u ↦ T ⟨u.1, u.2⟩
        isLipschitz := by
          refine Metric.isLipschitz_iff_exists_real.mpr ⟨‖T‖, norm_nonneg T, fun u v ↦ ?_⟩
          calc dist (T ⟨u.1, u.2⟩) (T ⟨v.1, v.2⟩)
            _ = ‖T (⟨u.1, u.2⟩ - ⟨v.1, v.2⟩)‖ := by rw [dist_eq_norm, ← map_sub]
            _ ≤ ‖T‖ * ‖(⟨u.1, u.2⟩ - ⟨v.1, v.2⟩ : M)‖ := T.le_opNorm _
            _ = ‖T‖ * dist u v := by
              rw [Subtype.dist_eq, dist_eq_norm]
              rfl
        map_basepoint := by exact map_zero T }
    change ‖TL‖ = ‖T‖
    refine le_antisymm ?_ ?_
    · refine (PointedLipschitz.norm_le_iff (norm_nonneg T)).mpr fun u v ↦ ?_
      calc ‖TL u - TL v‖
        _ = ‖T (⟨u.1, u.2⟩ - ⟨v.1, v.2⟩)‖ := by
          change ‖T ⟨u.1, u.2⟩ - T ⟨v.1, v.2⟩‖ = _
          rw [← map_sub]
        _ ≤ ‖T‖ * ‖(⟨u.1, u.2⟩ - ⟨v.1, v.2⟩ : M)‖ := T.le_opNorm _
        _ = ‖T‖ * dist u v := by
          rw [Subtype.dist_eq, dist_eq_norm]
          rfl
    · refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg TL) fun u ↦ ?_
      exact PointedLipschitz.norm_subtype_apply_le_norm TL ⟨u.1, u.2⟩

/-- Pointwise evaluation of `ofSubmoduleCLM`. -/
@[grind =]
lemma ofSubmoduleCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : Submodule ℂ X) (T : M →L[ℂ] X) (u : (M : Set X)) :
    ofSubmoduleCLM M T u = T ⟨u.1, u.2⟩ :=
  rfl

/-- The pointed Lipschitz norm of `ofSubmoduleCLM M T` equals the operator norm `‖T‖`. -/
theorem norm_ofSubmoduleCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : Submodule ℂ X) (T : M →L[ℂ] X) :
    ‖ofSubmoduleCLM M T‖ = ‖T‖ :=
  (ofSubmoduleCLM M).norm_map T

/-- Characterization of the image of `ofSubmoduleCLM M`: a pointed Lipschitz map on `(M : Set X)`
comes from `M →L[ℂ] X` if and only if it is additive and $\mathbb{C}$-homogeneous on `M`. -/
theorem mem_range_ofSubmoduleCLM_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : Submodule ℂ X) (A : PointedLipschitz (M : Set X) ⟨0, M.zero_mem⟩ X) :
    A ∈ Set.range (ofSubmoduleCLM M) ↔
      (∀ u v : M, A ⟨(u + v : M), (u + v).2⟩ = A ⟨u, u.2⟩ + A ⟨v, v.2⟩) ∧
        (∀ (c : ℂ) (u : M), A ⟨(c • u : M), (c • u).2⟩ = c • A ⟨u, u.2⟩) := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨fun u v ↦ map_add T u v, fun c u ↦ map_smul T c u⟩
  · rintro ⟨hadd, hsmul⟩
    let T₀ : M →ₗ[ℂ] X :=
      { toFun := fun u ↦ A ⟨u.1, u.2⟩
        map_add' := hadd
        map_smul' := hsmul }
    have hcont : Continuous T₀ :=
      (map_continuous A).comp (Continuous.subtype_mk continuous_subtype_val fun u ↦ u.2)
    refine ⟨⟨T₀, hcont⟩, ?_⟩
    ext u
    rfl

private lemma submodule_linear_deviation_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M : Submodule ℂ X} {N : Set X} {h0N : (0 : X) ∈ N}
    (A : M →L[ℂ] X) (B : PointedLipschitz N ⟨0, h0N⟩ X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N) (hBxM : B ⟨x, hxN⟩ ∈ M)
    (φ : StrongDual ℂ X) (hφx : φ x = 1) :
    (dualToLipZero X φ)
        (ofSubmoduleCLM M A
          ⟨B ⟨x, hxN⟩ - (dualToLipZero X φ) (B ⟨x, hxN⟩) • x,
            M.sub_mem hBxM (M.smul_mem _ hxM)⟩) -
      (dualToLipZero X φ) (ofSubmoduleCLM M A ⟨x, hxM⟩) *
        (dualToLipZero X φ) (B ⟨x, hxN⟩ - (dualToLipZero X φ) (B ⟨x, hxN⟩) • x) =
      (dualToLipZero X φ) (ofSubmoduleCLM M A ⟨B ⟨x, hxN⟩, hBxM⟩) -
        (dualToLipZero X φ) (ofSubmoduleCLM M A ⟨x, hxM⟩) *
          (dualToLipZero X φ) (B ⟨x, hxN⟩) := by
  have hsub :
      (⟨B ⟨x, hxN⟩ - φ (B ⟨x, hxN⟩) • x, M.sub_mem hBxM (M.smul_mem _ hxM)⟩ : M) =
        ⟨B ⟨x, hxN⟩, hBxM⟩ - φ (B ⟨x, hxN⟩) • ⟨x, hxM⟩ :=
    rfl
  simp only [dualToLipZero_apply, ofSubmoduleCLM_apply]
  rw [hsub, map_sub, map_smul, map_sub, map_smul, map_sub, map_smul, hφx]
  ring

/-- Repaired covariance uncertainty principle with linear left operator and arbitrary nonlinear
right operator: for a continuous $\mathbb{C}$-linear map `A : M →L[ℂ] X` on a submodule
`M : Submodule ℂ X`, an arbitrary (possibly nonlinear) pointed Lipschitz map
`B : PointedLipschitz N ⟨0, h0N⟩ X` on a pointed subset `N ⊆ X`, a continuous linear functional
`φ : StrongDual ℂ X` normalized by `φ x = 1`, and `x ∈ M ∩ N` with `B ⟨x, hxN⟩ ∈ M`, the
three-step nonlinear uncertainty chain recovers the exact covariance lower bound
`‖f (A (B x)) - f (A x) * f (B x)‖` for `f = dualToLipZero X φ`. -/
theorem submodule_linear_hrs_uncertainty {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : Submodule ℂ X) {N : Set X} {h0N : (0 : X) ∈ N}
    (A : M →L[ℂ] X) (B : PointedLipschitz N ⟨0, h0N⟩ X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N) (hBxM : B ⟨x, hxN⟩ ∈ M)
    (φ : StrongDual ℂ X) (hφx : φ x = 1) :
    let A' := ofSubmoduleCLM M A
    let f := dualToLipZero X φ
    (1 / 4 : ℝ) * (dualUncertainty f A' hxM + primalUncertainty B hxN f) ^ 2 ≤
        (1 / 2 : ℝ) * (dualUncertainty f A' hxM ^ 2 + primalUncertainty B hxN f ^ 2) ∧
      dualUncertainty f A' hxM * primalUncertainty B hxN f ≤
        (1 / 4 : ℝ) * (dualUncertainty f A' hxM + primalUncertainty B hxN f) ^ 2 ∧
      ‖f (A' ⟨B ⟨x, hxN⟩, hBxM⟩) - f (A' ⟨x, hxM⟩) * f (B ⟨x, hxN⟩)‖ ≤
        dualUncertainty f A' hxM * primalUncertainty B hxN f := by
  dsimp only
  have hdev :
      B ⟨x, hxN⟩ - (dualToLipZero X φ) (B ⟨x, hxN⟩) • x ∈ (M : Set X) :=
    M.sub_mem hBxM (M.smul_mem _ hxM)
  obtain ⟨h1, h2, h3⟩ :=
    nonlinear_hrs_uncertainty_deviation (ofSubmoduleCLM M A) B hxM hxN (dualToLipZero X φ) hdev
  rw [submodule_linear_deviation_eq A B hxM hxN hBxM φ hφx] at h3
  exact ⟨h1, h2, h3⟩

/-- Repaired commutator uncertainty bound on submodules: for continuous $\mathbb{C}$-linear maps
`A : M →L[ℂ] X` and `B : N →L[ℂ] X` on submodules `M, N : Submodule ℂ X`, `x ∈ M ∩ N` satisfying
`B ⟨x, hxN⟩ ∈ M` and `A ⟨x, hxM⟩ ∈ N`, and `φ : StrongDual ℂ X` normalized by `φ x = 1`, the
nonlinear commutator-deviation inequality recovers `‖f (A (B x) - B (A x))‖`. -/
theorem submodule_linear_commutator_uncertainty {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (M N : Submodule ℂ X) (A : M →L[ℂ] X) (B : N →L[ℂ] X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N)
    (hBxM : B ⟨x, hxN⟩ ∈ M) (hAxN : A ⟨x, hxM⟩ ∈ N)
    (φ : StrongDual ℂ X) (hφx : φ x = 1) :
    let A' := ofSubmoduleCLM M A
    let B' := ofSubmoduleCLM N B
    let f := dualToLipZero X φ
    ‖f (A' ⟨B' ⟨x, hxN⟩, hBxM⟩ - B' ⟨A' ⟨x, hxM⟩, hAxN⟩)‖ ≤
      dualUncertainty f A' hxM * primalUncertainty B' hxN f +
        ‖f.comp B'‖ * primalUncertainty A' hxM f := by
  dsimp only
  have hdevB :
      ofSubmoduleCLM N B ⟨x, hxN⟩ -
          (dualToLipZero X φ) (ofSubmoduleCLM N B ⟨x, hxN⟩) • x ∈ (M : Set X) :=
    M.sub_mem hBxM (M.smul_mem _ hxM)
  have hdevA :
      ofSubmoduleCLM M A ⟨x, hxM⟩ -
          (dualToLipZero X φ) (ofSubmoduleCLM M A ⟨x, hxM⟩) • x ∈ (N : Set X) :=
    N.sub_mem hAxN (N.smul_mem _ hxN)
  have hbound :=
    nonlinear_commutator_deviation_uncertainty (ofSubmoduleCLM M A) (ofSubmoduleCLM N B)
      hxM hxN (dualToLipZero X φ) hdevB hdevA
  rw [submodule_linear_deviation_eq A (ofSubmoduleCLM N B) hxM hxN hBxM φ hφx] at hbound
  have hsubA :
      (⟨A ⟨x, hxM⟩ - φ (A ⟨x, hxM⟩) • x, N.sub_mem hAxN (N.smul_mem _ hxN)⟩ : N) =
        ⟨A ⟨x, hxM⟩, hAxN⟩ - φ (A ⟨x, hxM⟩) • ⟨x, hxN⟩ :=
    rfl
  have hEq :
      ((dualToLipZero X φ)
            (ofSubmoduleCLM M A ⟨ofSubmoduleCLM N B ⟨x, hxN⟩, hBxM⟩) -
          (dualToLipZero X φ) (ofSubmoduleCLM M A ⟨x, hxM⟩) *
            (dualToLipZero X φ) (ofSubmoduleCLM N B ⟨x, hxN⟩)) -
        (dualToLipZero X φ)
          (ofSubmoduleCLM N B
            ⟨ofSubmoduleCLM M A ⟨x, hxM⟩ -
                (dualToLipZero X φ) (ofSubmoduleCLM M A ⟨x, hxM⟩) • x, hdevA⟩) =
        (dualToLipZero X φ)
          (ofSubmoduleCLM M A ⟨ofSubmoduleCLM N B ⟨x, hxN⟩, hBxM⟩ -
            ofSubmoduleCLM N B ⟨ofSubmoduleCLM M A ⟨x, hxM⟩, hAxN⟩) := by
    simp only [dualToLipZero_apply, ofSubmoduleCLM_apply]
    rw [hsubA, map_sub, map_smul, map_sub, map_smul, map_sub]
    ring
  rwa [hEq] at hbound

/-- Repaired anticommutator uncertainty bound on submodules: for continuous $\mathbb{C}$-linear
maps `A : M →L[ℂ] X` and `B : N →L[ℂ] X` on submodules `M, N : Submodule ℂ X`, `x ∈ M ∩ N`
satisfying `B ⟨x, hxN⟩ ∈ M` and `A ⟨x, hxM⟩ ∈ N`, and `φ : StrongDual ℂ X` normalized by
`φ x = 1`, the nonlinear anticommutator-deviation inequality recovers `‖f (A (B x) + B (A x))‖`. -/
theorem submodule_linear_anticommutator_uncertainty {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (M N : Submodule ℂ X) (A : M →L[ℂ] X) (B : N →L[ℂ] X)
    {x : X} (hxM : x ∈ M) (hxN : x ∈ N)
    (hBxM : B ⟨x, hxN⟩ ∈ M) (hAxN : A ⟨x, hxM⟩ ∈ N)
    (φ : StrongDual ℂ X) (hφx : φ x = 1) :
    let A' := ofSubmoduleCLM M A
    let B' := ofSubmoduleCLM N B
    let f := dualToLipZero X φ
    ‖f (A' ⟨B' ⟨x, hxN⟩, hBxM⟩ + B' ⟨A' ⟨x, hxM⟩, hAxN⟩)‖ ≤
      dualUncertainty f A' hxM * primalUncertainty B' hxN f +
        ‖f.comp B'‖ * primalUncertainty A' hxM (-f) := by
  dsimp only
  have hdevB :
      ofSubmoduleCLM N B ⟨x, hxN⟩ -
          (dualToLipZero X φ) (ofSubmoduleCLM N B ⟨x, hxN⟩) • x ∈ (M : Set X) :=
    M.sub_mem hBxM (M.smul_mem _ hxM)
  have hdevA_pos :
      ofSubmoduleCLM M A ⟨x, hxM⟩ +
          (dualToLipZero X φ) (ofSubmoduleCLM M A ⟨x, hxM⟩) • x ∈ (N : Set X) :=
    N.add_mem hAxN (N.smul_mem _ hxN)
  have hbound :=
    nonlinear_anticommutator_deviation_uncertainty (ofSubmoduleCLM M A) (ofSubmoduleCLM N B)
      hxM hxN (dualToLipZero X φ) hdevB hdevA_pos
  rw [submodule_linear_deviation_eq A (ofSubmoduleCLM N B) hxM hxN hBxM φ hφx] at hbound
  have haddA :
      (⟨A ⟨x, hxM⟩ + φ (A ⟨x, hxM⟩) • x, N.add_mem hAxN (N.smul_mem _ hxN)⟩ : N) =
        ⟨A ⟨x, hxM⟩, hAxN⟩ + φ (A ⟨x, hxM⟩) • ⟨x, hxN⟩ :=
    rfl
  have hEq :
      ((dualToLipZero X φ)
            (ofSubmoduleCLM M A ⟨ofSubmoduleCLM N B ⟨x, hxN⟩, hBxM⟩) -
          (dualToLipZero X φ) (ofSubmoduleCLM M A ⟨x, hxM⟩) *
            (dualToLipZero X φ) (ofSubmoduleCLM N B ⟨x, hxN⟩)) +
        (dualToLipZero X φ)
          (ofSubmoduleCLM N B
            ⟨ofSubmoduleCLM M A ⟨x, hxM⟩ +
                (dualToLipZero X φ) (ofSubmoduleCLM M A ⟨x, hxM⟩) • x, hdevA_pos⟩) =
        (dualToLipZero X φ)
          (ofSubmoduleCLM M A ⟨ofSubmoduleCLM N B ⟨x, hxN⟩, hBxM⟩ +
            ofSubmoduleCLM N B ⟨ofSubmoduleCLM M A ⟨x, hxM⟩, hAxN⟩) := by
    simp only [dualToLipZero_apply, ofSubmoduleCLM_apply]
    rw [haddA, map_add, map_smul, map_add, map_smul, map_add]
    ring
  rwa [hEq] at hbound

end SubmoduleLinearUncertainty

/-! ### 3. Counterexample 1: Nonlinear Map on the Complex Banach Space `ℂ` -/

section CounterexampleNonlinearMap

/-- Shifted-norm pointed Lipschitz map `z ↦ ((max (‖z‖ - 1) 0 : ℝ) : ℂ)` on `ℂ`, which is
`1`-Lipschitz and vanishes on the closed unit disk (in particular at `0` and `1`). -/
noncomputable def witnessShiftedNormMap : PointedLipschitz ℂ 0 ℂ where
  toFun z := ((max (‖z‖ - 1) 0 : ℝ) : ℂ)
  isLipschitz := by
    exact (Complex.isometry_ofReal.lipschitzWith.comp
      ((TauCeti.lipschitzWith_max_sub_const_zero 1).comp lipschitzWith_one_norm)).isLipschitz
  map_basepoint := by simp

/-- Pointwise evaluation of `witnessShiftedNormMap`. -/
@[simp, grind =]
lemma witnessShiftedNormMap_apply (z : ℂ) :
    witnessShiftedNormMap z = ((max (‖z‖ - 1) 0 : ℝ) : ℂ) :=
  rfl

/-- `witnessShiftedNormMap` is genuinely nonlinear: it does not lie in the image of
`ofContinuousLinearMap` over `ℂ`. -/
theorem witnessShiftedNormMap_not_mem_range_ofContinuousLinearMap :
    witnessShiftedNormMap ∉ Set.range (ofContinuousLinearMap (𝕜 := ℂ)) := by
  rintro ⟨T, hT⟩
  have h1 : T 1 = 0 := by
    have := DFunLike.congr_fun hT 1
    simpa only [ofContinuousLinearMap_apply, witnessShiftedNormMap_apply, norm_one, sub_self,
      max_self, Complex.ofReal_zero] using this
  have h3 : T 3 = 2 := by
    have := DFunLike.congr_fun hT 3
    have hnorm3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [ofContinuousLinearMap_apply, witnessShiftedNormMap_apply, hnorm3] at this
    norm_num at this
    exact this
  have h3_zero : T 3 = 0 := by
    have hsmul : (3 : ℂ) = (3 : ℂ) • (1 : ℂ) := by norm_num
    rw [hsmul, map_smul, h1, smul_zero]
  rw [h3_zero] at h3
  norm_num at h3

/-- Exact Lipschitz norm evaluation: `‖witnessShiftedNormMap‖ = 1`. -/
@[simp]
theorem norm_witnessShiftedNormMap_eq_one : ‖witnessShiftedNormMap‖ = 1 := by
  refine le_antisymm ?_ ?_
  · have hlip :
        LipschitzWith (1 * (1 * 1))
          (fun z : ℂ ↦ ((max (‖z‖ - 1) 0 : ℝ) : ℂ)) :=
      Complex.isometry_ofReal.lipschitzWith.comp
        ((TauCeti.lipschitzWith_max_sub_const_zero 1).comp lipschitzWith_one_norm)
    rw [PointedLipschitz.norm_def]
    exact (Metric.lipschitzSeminorm_le_coe hlip).trans_eq (by norm_num)
  · have hsub := witnessShiftedNormMap.norm_sub_le 2 1
    have hdist : dist (2 : ℂ) 1 = 1 := by
      rw [dist_eq_norm]
      norm_num
    have hval2 : witnessShiftedNormMap 2 = 1 := by
      rw [witnessShiftedNormMap_apply]
      have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [hnorm2]
      norm_num
    have hval1 : witnessShiftedNormMap 1 = 0 := by simp
    rw [hval2, hval1, sub_zero, norm_one, hdist, mul_one] at hsub
    exact hsub

/-- Bounded $\mathbb{C}$-linear scaling map `z ↦ 3 * z` on `ℂ` as an element of
`PointedLipschitz ℂ 0 ℂ`. -/
noncomputable def witnessTripleMap : PointedLipschitz ℂ 0 ℂ :=
  ofContinuousLinearMap ((3 : ℂ) • ContinuousLinearMap.id ℂ ℂ)

/-- Explicit equational unfolding of `witnessTripleMap`. -/
lemma witnessTripleMap_def :
    witnessTripleMap = ofContinuousLinearMap ((3 : ℂ) • ContinuousLinearMap.id ℂ ℂ) :=
  rfl

/-- Pointwise evaluation of `witnessTripleMap`. -/
@[simp, grind =]
lemma witnessTripleMap_apply (z : ℂ) : witnessTripleMap z = 3 * z := by
  simp [witnessTripleMap_def]

/-- Exact Lipschitz norm evaluation: `‖witnessTripleMap‖ = 3`. -/
@[simp]
theorem norm_witnessTripleMap_eq_three : ‖witnessTripleMap‖ = 3 := by
  rw [witnessTripleMap_def, norm_ofContinuousLinearMap, norm_smul, ContinuousLinearMap.norm_id]
  norm_num

/-- Identity linear functional `z ↦ z` on `ℂ` embedded into `LipZeroDual ℂ`. -/
noncomputable def witnessIdDual : LipZeroDual ℂ :=
  dualToLipZero ℂ (ContinuousLinearMap.id ℂ ℂ)

/-- Explicit equational unfolding of `witnessIdDual`. -/
lemma witnessIdDual_def : witnessIdDual = dualToLipZero ℂ (ContinuousLinearMap.id ℂ ℂ) :=
  rfl

/-- Pointwise evaluation of `witnessIdDual`. -/
@[simp, grind =]
lemma witnessIdDual_apply (z : ℂ) : witnessIdDual z = z :=
  rfl

/-- Normalization check: `witnessIdDual 1 = 1`. -/
lemma witnessIdDual_one : witnessIdDual 1 = 1 :=
  rfl

/-- At `x = 1`, `globalPrimalUncertainty witnessTripleMap 1 witnessIdDual = 0`. -/
@[simp]
theorem globalPrimalUncertainty_witnessTripleMap_one :
    globalPrimalUncertainty witnessTripleMap 1 witnessIdDual = 0 := by
  rw [globalPrimalUncertainty_def]
  simp

/-- At `x = 1`, `globalPrimalUncertainty witnessShiftedNormMap 1 witnessIdDual = 0`. -/
@[simp]
theorem globalPrimalUncertainty_witnessShiftedNormMap_one :
    globalPrimalUncertainty witnessShiftedNormMap 1 witnessIdDual = 0 := by
  rw [globalPrimalUncertainty_def]
  simp

/-- At `x = 1`, `globalPrimalUncertainty witnessShiftedNormMap 1 (-witnessIdDual) = 0`. -/
@[simp]
theorem globalPrimalUncertainty_witnessShiftedNormMap_one_neg :
    globalPrimalUncertainty witnessShiftedNormMap 1 (-witnessIdDual) = 0 := by
  rw [globalPrimalUncertainty_neg_functional]
  simp

/-- At `x = 1`, `globalDualUncertainty witnessIdDual witnessShiftedNormMap 1 = 1`. -/
@[simp]
theorem globalDualUncertainty_witnessIdDual_witnessShiftedNormMap_one :
    globalDualUncertainty witnessIdDual witnessShiftedNormMap 1 = 1 := by
  rw [globalDualUncertainty_def]
  have heq :
      witnessIdDual.comp witnessShiftedNormMap -
          witnessIdDual (witnessShiftedNormMap 1) • witnessIdDual =
        witnessShiftedNormMap := by
    ext z
    simp
  rw [heq, norm_witnessShiftedNormMap_eq_one]

/-- Simultaneous counterexample on the complex Banach space `ℂ` (`M = N = Set.univ`, `x = 1`,
`witnessIdDual 1 = 1`): with the nonlinear `1`-Lipschitz map `witnessShiftedNormMap` and bounded
$\mathbb{C}$-linear `witnessTripleMap` and `witnessIdDual`, all three unexpanded covariance,
commutator, and anticommutator lower bounds fail strictly (`1 / 2 < 2`, `0 < 2`, and `0 < 2`),
both in subset notation on `Set.univ` and in global notation on `ℂ`. -/
theorem counterexample_nonlinear_map_hrs_commutator_anticommutator :
    let h0 : (0 : ℂ) ∈ (Set.univ : Set ℂ) := Set.mem_univ 0
    let hx : (1 : ℂ) ∈ (Set.univ : Set ℂ) := Set.mem_univ 1
    let Asub := witnessShiftedNormMap.restrictSubset h0
    let Bsub := witnessTripleMap.restrictSubset h0
    CompleteSpace ℂ ∧
      witnessIdDual 1 = 1 ∧
      globalPrimalUncertainty witnessTripleMap 1 witnessIdDual = 0 ∧
      globalPrimalUncertainty witnessShiftedNormMap 1 witnessIdDual = 0 ∧
      globalPrimalUncertainty witnessShiftedNormMap 1 (-witnessIdDual) = 0 ∧
      globalDualUncertainty witnessIdDual witnessShiftedNormMap 1 = 1 ∧
      (1 / 2 : ℝ) *
          (dualUncertainty witnessIdDual Asub hx ^ 2 +
            primalUncertainty Bsub hx witnessIdDual ^ 2) <
        ‖witnessIdDual (Asub ⟨Bsub ⟨1, hx⟩, Set.mem_univ _⟩) -
          witnessIdDual (Asub ⟨1, hx⟩) * witnessIdDual (Bsub ⟨1, hx⟩)‖ ∧
      dualUncertainty witnessIdDual Asub hx * primalUncertainty Bsub hx witnessIdDual +
          ‖witnessIdDual.comp Bsub‖ * primalUncertainty Asub hx witnessIdDual <
        ‖witnessIdDual
          (Asub ⟨Bsub ⟨1, hx⟩, Set.mem_univ _⟩ - Bsub ⟨Asub ⟨1, hx⟩, Set.mem_univ _⟩)‖ ∧
      dualUncertainty witnessIdDual Asub hx * primalUncertainty Bsub hx witnessIdDual +
          ‖witnessIdDual.comp Bsub‖ * primalUncertainty Asub hx (-witnessIdDual) <
        ‖witnessIdDual
          (Asub ⟨Bsub ⟨1, hx⟩, Set.mem_univ _⟩ + Bsub ⟨Asub ⟨1, hx⟩, Set.mem_univ _⟩)‖ ∧
      (1 / 2 : ℝ) *
          (globalDualUncertainty witnessIdDual witnessShiftedNormMap 1 ^ 2 +
            globalPrimalUncertainty witnessTripleMap 1 witnessIdDual ^ 2) <
        ‖witnessIdDual (witnessShiftedNormMap (witnessTripleMap 1)) -
          witnessIdDual (witnessShiftedNormMap 1) * witnessIdDual (witnessTripleMap 1)‖ ∧
      globalDualUncertainty witnessIdDual witnessShiftedNormMap 1 *
          globalPrimalUncertainty witnessTripleMap 1 witnessIdDual +
          ‖witnessIdDual.comp witnessTripleMap‖ *
            globalPrimalUncertainty witnessShiftedNormMap 1 witnessIdDual <
        ‖witnessIdDual
          (witnessShiftedNormMap (witnessTripleMap 1) -
            witnessTripleMap (witnessShiftedNormMap 1))‖ ∧
      globalDualUncertainty witnessIdDual witnessShiftedNormMap 1 *
          globalPrimalUncertainty witnessTripleMap 1 witnessIdDual +
          ‖witnessIdDual.comp witnessTripleMap‖ *
            globalPrimalUncertainty witnessShiftedNormMap 1 (-witnessIdDual) <
        ‖witnessIdDual
          (witnessShiftedNormMap (witnessTripleMap 1) +
            witnessTripleMap (witnessShiftedNormMap 1))‖ := by
  dsimp only
  have hnorm3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  have hshift3 : witnessShiftedNormMap 3 = 2 := by
    rw [witnessShiftedNormMap_apply, hnorm3]
    norm_num
  have hshift1 : witnessShiftedNormMap 1 = 0 := by simp
  refine ⟨inferInstance, rfl,
    globalPrimalUncertainty_witnessTripleMap_one,
    globalPrimalUncertainty_witnessShiftedNormMap_one,
    globalPrimalUncertainty_witnessShiftedNormMap_one_neg,
    globalDualUncertainty_witnessIdDual_witnessShiftedNormMap_one,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dualUncertainty_restrictSubset_univ_eq, primalUncertainty_restrictSubset_univ_eq,
      globalDualUncertainty_witnessIdDual_witnessShiftedNormMap_one,
      globalPrimalUncertainty_witnessTripleMap_one]
    simp only [PointedLipschitz.restrictSubset_apply, witnessTripleMap_apply, mul_one,
      witnessIdDual_apply, hshift3, hshift1, zero_mul, sub_zero]
    norm_num
  · rw [dualUncertainty_restrictSubset_univ_eq, primalUncertainty_restrictSubset_univ_eq,
      primalUncertainty_restrictSubset_univ_eq,
      globalDualUncertainty_witnessIdDual_witnessShiftedNormMap_one,
      globalPrimalUncertainty_witnessTripleMap_one,
      globalPrimalUncertainty_witnessShiftedNormMap_one]
    simp only [PointedLipschitz.restrictSubset_apply, witnessTripleMap_apply, mul_one,
      witnessIdDual_apply, hshift3, hshift1, mul_zero, sub_zero, add_zero]
    norm_num
  · rw [dualUncertainty_restrictSubset_univ_eq, primalUncertainty_restrictSubset_univ_eq,
      primalUncertainty_restrictSubset_univ_eq,
      globalDualUncertainty_witnessIdDual_witnessShiftedNormMap_one,
      globalPrimalUncertainty_witnessTripleMap_one,
      globalPrimalUncertainty_witnessShiftedNormMap_one_neg]
    simp only [PointedLipschitz.restrictSubset_apply, witnessTripleMap_apply, mul_one,
      witnessIdDual_apply, hshift3, hshift1, mul_zero, add_zero]
    norm_num
  · rw [globalDualUncertainty_witnessIdDual_witnessShiftedNormMap_one,
      globalPrimalUncertainty_witnessTripleMap_one]
    simp only [witnessTripleMap_apply, mul_one, witnessIdDual_apply, hshift3, hshift1, zero_mul,
      sub_zero]
    norm_num
  · rw [globalDualUncertainty_witnessIdDual_witnessShiftedNormMap_one,
      globalPrimalUncertainty_witnessTripleMap_one,
      globalPrimalUncertainty_witnessShiftedNormMap_one]
    simp only [witnessTripleMap_apply, mul_one, witnessIdDual_apply, hshift3, hshift1, mul_zero,
      sub_zero, add_zero]
    norm_num
  · rw [globalDualUncertainty_witnessIdDual_witnessShiftedNormMap_one,
      globalPrimalUncertainty_witnessTripleMap_one,
      globalPrimalUncertainty_witnessShiftedNormMap_one_neg]
    simp only [witnessTripleMap_apply, mul_one, witnessIdDual_apply, hshift3, hshift1, mul_zero,
      add_zero]
    norm_num

end CounterexampleNonlinearMap

/-! ### 4. Counterexample 2 (Nonlinear Functional) and Subset-Domain Escape on `ℂ` -/

section CounterexampleNonlinearFunctionalAndEscape

/-- Bounded $\mathbb{C}$-linear doubling map `z ↦ 2 * z` on `ℂ` in `PointedLipschitz ℂ 0 ℂ`. -/
noncomputable def witnessDoubleMap : PointedLipschitz ℂ 0 ℂ :=
  ofContinuousLinearMap ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ)

/-- Explicit equational unfolding of `witnessDoubleMap`. -/
lemma witnessDoubleMap_def :
    witnessDoubleMap = ofContinuousLinearMap ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) :=
  rfl

/-- Pointwise evaluation of `witnessDoubleMap`. -/
@[simp, grind =]
lemma witnessDoubleMap_apply (z : ℂ) : witnessDoubleMap z = 2 * z := by
  simp [witnessDoubleMap_def]

/-- Exact Lipschitz norm evaluation: `‖witnessDoubleMap‖ = 2`. -/
@[simp]
theorem norm_witnessDoubleMap_eq_two : ‖witnessDoubleMap‖ = 2 := by
  rw [witnessDoubleMap_def, norm_ofContinuousLinearMap, norm_smul, ContinuousLinearMap.norm_id]
  norm_num

/-- Bounded $\mathbb{C}$-linear decuple map `z ↦ 10 * z` on `ℂ` in `PointedLipschitz ℂ 0 ℂ`. -/
noncomputable def witnessDecaMap : PointedLipschitz ℂ 0 ℂ :=
  ofContinuousLinearMap ((10 : ℂ) • ContinuousLinearMap.id ℂ ℂ)

/-- Explicit equational unfolding of `witnessDecaMap`. -/
lemma witnessDecaMap_def :
    witnessDecaMap = ofContinuousLinearMap ((10 : ℂ) • ContinuousLinearMap.id ℂ ℂ) :=
  rfl

/-- Pointwise evaluation of `witnessDecaMap`. -/
@[simp, grind =]
lemma witnessDecaMap_apply (z : ℂ) : witnessDecaMap z = 10 * z := by
  simp [witnessDecaMap_def]

/-- Nonlinear `1`-Lipschitz functional `z ↦ ((min ‖z‖ 10 : ℝ) : ℂ)` in `LipZeroDual ℂ`, normalized
by `f 0 = 0` and `f 1 = 1`. -/
noncomputable def witnessClampedNormDual : LipZeroDual ℂ where
  toFun z := ((min ‖z‖ 10 : ℝ) : ℂ)
  isLipschitz := by
    exact (Complex.isometry_ofReal.lipschitzWith.comp
      (lipschitzWith_one_norm.min (LipschitzWith.const (10 : ℝ)))).isLipschitz
  map_basepoint := by simp

/-- Pointwise evaluation of `witnessClampedNormDual`. -/
@[simp, grind =]
lemma witnessClampedNormDual_apply (z : ℂ) :
    witnessClampedNormDual z = ((min ‖z‖ 10 : ℝ) : ℂ) :=
  rfl

/-- Normalization check: `witnessClampedNormDual 1 = 1`. -/
lemma witnessClampedNormDual_one : witnessClampedNormDual 1 = 1 := by
  rw [witnessClampedNormDual_apply, norm_one]
  norm_num

/-- The Lipschitz norm of `witnessClampedNormDual` is at most `1`. -/
theorem norm_witnessClampedNormDual_le_one : ‖witnessClampedNormDual‖ ≤ 1 := by
  have hlip :
      LipschitzWith (1 * max 1 0) (fun z : ℂ ↦ ((min ‖z‖ 10 : ℝ) : ℂ)) :=
    Complex.isometry_ofReal.lipschitzWith.comp
      (lipschitzWith_one_norm.min (LipschitzWith.const (10 : ℝ)))
  rw [PointedLipschitz.norm_def]
  exact (Metric.lipschitzSeminorm_le_coe hlip).trans_eq (by norm_num)

/-- `witnessClampedNormDual` does not belong to `Set.range (dualToLipZero ℂ)`. -/
theorem witnessClampedNormDual_not_mem_range_dualToLipZero :
    witnessClampedNormDual ∉ Set.range (dualToLipZero ℂ) := by
  rintro ⟨φ, hφ⟩
  have hpos : φ 1 = 1 := by
    have := DFunLike.congr_fun hφ 1
    simpa only [dualToLipZero_apply, witnessClampedNormDual_one] using this
  have hneg : -φ 1 = 1 := by
    have := DFunLike.congr_fun hφ (-1)
    rw [dualToLipZero_apply, witnessClampedNormDual_apply, norm_neg, norm_one] at this
    norm_num at this
    exact this
  rw [hpos] at hneg
  norm_num at hneg

/-- Counterexample on `ℂ` with bounded $\mathbb{C}$-linear operators `A = witnessDoubleMap` and
`B = witnessDecaMap`, state `x = 1`, and nonlinear `f = witnessClampedNormDual ∈ ℂ^\#` satisfying
`f 1 = 1`: the largest upper bound `(1 / 2) * (∇^2 + Δ^2)` is at most `8`, whereas
`‖f (A (B 1)) - f (A 1) * f (B 1)‖ = 10`, refuting the unexpanded covariance inequality in both
global and `Set.univ` subset notation. -/
theorem counterexample_nonlinear_functional_hrs :
    let h0 : (0 : ℂ) ∈ (Set.univ : Set ℂ) := Set.mem_univ 0
    let hx : (1 : ℂ) ∈ (Set.univ : Set ℂ) := Set.mem_univ 1
    let Asub := witnessDoubleMap.restrictSubset h0
    let Bsub := witnessDecaMap.restrictSubset h0
    witnessDoubleMap ∈ Set.range (ofContinuousLinearMap (𝕜 := ℂ)) ∧
      witnessDecaMap ∈ Set.range (ofContinuousLinearMap (𝕜 := ℂ)) ∧
      witnessClampedNormDual ∉ Set.range (dualToLipZero ℂ) ∧
      witnessClampedNormDual 1 = 1 ∧
      globalPrimalUncertainty witnessDecaMap 1 witnessClampedNormDual = 0 ∧
      globalDualUncertainty witnessClampedNormDual witnessDoubleMap 1 ≤ 4 ∧
      (1 / 2 : ℝ) *
          (globalDualUncertainty witnessClampedNormDual witnessDoubleMap 1 ^ 2 +
            globalPrimalUncertainty witnessDecaMap 1 witnessClampedNormDual ^ 2) <
        ‖witnessClampedNormDual (witnessDoubleMap (witnessDecaMap 1)) -
          witnessClampedNormDual (witnessDoubleMap 1) *
            witnessClampedNormDual (witnessDecaMap 1)‖ ∧
      (1 / 2 : ℝ) *
          (dualUncertainty witnessClampedNormDual Asub hx ^ 2 +
            primalUncertainty Bsub hx witnessClampedNormDual ^ 2) <
        ‖witnessClampedNormDual (Asub ⟨Bsub ⟨1, hx⟩, Set.mem_univ _⟩) -
          witnessClampedNormDual (Asub ⟨1, hx⟩) *
            witnessClampedNormDual (Bsub ⟨1, hx⟩)‖ := by
  dsimp only
  have hf2 : witnessClampedNormDual 2 = 2 := by
    rw [witnessClampedNormDual_apply]
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hnorm2]
    norm_num
  have hf10 : witnessClampedNormDual 10 = 10 := by
    rw [witnessClampedNormDual_apply]
    have hnorm10 : ‖(10 : ℂ)‖ = 10 := by norm_num
    rw [hnorm10]
    norm_num
  have hf20 : witnessClampedNormDual 20 = 10 := by
    rw [witnessClampedNormDual_apply]
    have hnorm20 : ‖(20 : ℂ)‖ = 20 := by norm_num
    rw [hnorm20]
    norm_num
  have hprimal : globalPrimalUncertainty witnessDecaMap 1 witnessClampedNormDual = 0 := by
    rw [globalPrimalUncertainty_def, witnessDecaMap_apply, mul_one, hf10]
    simp
  have hdual : globalDualUncertainty witnessClampedNormDual witnessDoubleMap 1 ≤ 4 := by
    rw [globalDualUncertainty_def]
    calc ‖witnessClampedNormDual.comp witnessDoubleMap -
          witnessClampedNormDual (witnessDoubleMap 1) • witnessClampedNormDual‖
      _ ≤ ‖witnessClampedNormDual.comp witnessDoubleMap‖ +
            ‖witnessClampedNormDual (witnessDoubleMap 1) • witnessClampedNormDual‖ :=
        norm_sub_le _ _
      _ ≤ ‖witnessClampedNormDual‖ * ‖witnessDoubleMap‖ +
            ‖witnessClampedNormDual (witnessDoubleMap 1)‖ * ‖witnessClampedNormDual‖ :=
        add_le_add
          (witnessClampedNormDual.norm_comp_le witnessDoubleMap)
          (PointedLipschitz.norm_smul_eq _ _).le
      _ ≤ 1 * 2 + 2 * 1 := by
        rw [norm_witnessDoubleMap_eq_two, witnessDoubleMap_apply, mul_one, hf2]
        have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [hnorm2]
        gcongr
        · exact norm_witnessClampedNormDual_le_one
        · exact norm_witnessClampedNormDual_le_one
      _ = 4 := by norm_num
  have hdual_nonneg :
      0 ≤ globalDualUncertainty witnessClampedNormDual witnessDoubleMap 1 :=
    globalDualUncertainty_nonneg _ _ _
  have hlt_global :
      (1 / 2 : ℝ) *
          (globalDualUncertainty witnessClampedNormDual witnessDoubleMap 1 ^ 2 +
            globalPrimalUncertainty witnessDecaMap 1 witnessClampedNormDual ^ 2) <
        ‖witnessClampedNormDual (witnessDoubleMap (witnessDecaMap 1)) -
          witnessClampedNormDual (witnessDoubleMap 1) *
            witnessClampedNormDual (witnessDecaMap 1)‖ := by
    rw [hprimal]
    have hprod : witnessDoubleMap (witnessDecaMap 1) = 20 := by
      rw [witnessDecaMap_apply, witnessDoubleMap_apply]
      norm_num
    have hdbl1 : witnessDoubleMap 1 = 2 := by
      rw [witnessDoubleMap_apply]
      norm_num
    have hdeca1 : witnessDecaMap 1 = 10 := by
      rw [witnessDecaMap_apply]
      norm_num
    rw [hprod, hdbl1, hdeca1, hf20, hf2, hf10]
    have hrhs : ‖(10 : ℂ) - 2 * 10‖ = 10 := by norm_num
    rw [hrhs]
    nlinarith
  refine ⟨⟨(2 : ℂ) • ContinuousLinearMap.id ℂ ℂ, rfl⟩,
    ⟨(10 : ℂ) • ContinuousLinearMap.id ℂ ℂ, rfl⟩,
    witnessClampedNormDual_not_mem_range_dualToLipZero,
    witnessClampedNormDual_one,
    hprimal,
    hdual,
    hlt_global,
    ?_⟩
  rw [dualUncertainty_restrictSubset_univ_eq, primalUncertainty_restrictSubset_univ_eq]
  simpa only [PointedLipschitz.restrictSubset_apply] using hlt_global

/-- Unit-clamped norm functional `z ↦ ((min ‖z‖ 1 : ℝ) : ℂ)` in `LipZeroDual ℂ`. -/
noncomputable def witnessUnitClampedDual : LipZeroDual ℂ where
  toFun z := ((min ‖z‖ 1 : ℝ) : ℂ)
  isLipschitz := by
    exact (Complex.isometry_ofReal.lipschitzWith.comp
      (lipschitzWith_one_norm.min (LipschitzWith.const (1 : ℝ)))).isLipschitz
  map_basepoint := by simp

/-- Pointwise evaluation of `witnessUnitClampedDual`. -/
@[simp, grind =]
lemma witnessUnitClampedDual_apply (z : ℂ) :
    witnessUnitClampedDual z = ((min ‖z‖ 1 : ℝ) : ℂ) :=
  rfl

/-- Normalization check: `witnessUnitClampedDual 1 = 1`. -/
lemma witnessUnitClampedDual_one : witnessUnitClampedDual 1 = 1 := by
  rw [witnessUnitClampedDual_apply, norm_one, min_self, Complex.ofReal_one]

/-- Subset-escape witness on `ℂ`: for `M = Metric.closedBall 0 1` and `N = Set.univ`, `0 ∈ M ∩ N`,
`x = 1 ∈ M ∩ N`, pointed Lipschitz maps `A : PointedLipschitz M ⟨0, h0M⟩ ℂ` and
`B : PointedLipschitz N ⟨0, h0N⟩ ℂ`, and `f = witnessUnitClampedDual` with `f 1 = 1`, neither
`B ⟨1, hxN⟩` nor the primal deviation `B ⟨1, hxN⟩ - f (B ⟨1, hxN⟩) • 1` belongs to `M`. -/
theorem counterexample_subset_domain_escape :
    let M : Set ℂ := Metric.closedBall (0 : ℂ) 1
    let N : Set ℂ := Set.univ
    ∃ (h0M : (0 : ℂ) ∈ M) (h0N : (0 : ℂ) ∈ N)
      (hxM : (1 : ℂ) ∈ M) (hxN : (1 : ℂ) ∈ N)
      (A : PointedLipschitz M ⟨0, h0M⟩ ℂ)
      (B : PointedLipschitz N ⟨0, h0N⟩ ℂ)
      (f : LipZeroDual ℂ),
      A ⟨1, hxM⟩ = 1 ∧
        f 1 = 1 ∧
        B ⟨1, hxN⟩ ∉ M ∧
        B ⟨1, hxN⟩ - f (B ⟨1, hxN⟩) • (1 : ℂ) ∉ M := by
  dsimp only
  have h0M : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.mem_closedBall_self zero_le_one
  have h0N : (0 : ℂ) ∈ (Set.univ : Set ℂ) := Set.mem_univ 0
  have hxM : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_one]
  have hxN : (1 : ℂ) ∈ (Set.univ : Set ℂ) := Set.mem_univ 1
  refine ⟨h0M, h0N, hxM, hxN, PointedLipschitz.subtypeVal h0M,
    witnessTripleMap.restrictSubset h0N, witnessUnitClampedDual,
    PointedLipschitz.subtypeVal_apply h0M ⟨1, hxM⟩, witnessUnitClampedDual_one, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, PointedLipschitz.restrictSubset_apply,
      witnessTripleMap_apply, mul_one]
    norm_num
  · rw [Metric.mem_closedBall, dist_zero_right, PointedLipschitz.restrictSubset_apply,
      witnessTripleMap_apply, mul_one, witnessUnitClampedDual_apply]
    have hnorm3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [hnorm3]
    norm_num

end CounterexampleNonlinearFunctionalAndEscape

/-! ### 5. Non-Degenerate Strictly Positive Witness on `EuclideanSpace ℂ (Fin 2)` -/

section StrictPositiveWitness

/-- First nonlinear pointed Lipschitz operator on `EuclideanSpace ℂ (Fin 2)` for the non-vacuity
witness, sending `v ↦ (‖v 1‖ : ℂ) • e₀`. -/
noncomputable def nonlinearHrsWitnessA :
    PointedLipschitz (EuclideanSpace ℂ (Fin 2)) 0 (EuclideanSpace ℂ (Fin 2)) :=
  (ofContinuousLinearMap
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single 0 (1 : ℂ)))).comp
    ((normLipZeroDual ℂ).comp
      (ofContinuousLinearMap
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)))

/-- Explicit equational unfolding of `nonlinearHrsWitnessA`. -/
lemma nonlinearHrsWitnessA_def :
    nonlinearHrsWitnessA =
      (ofContinuousLinearMap
          ((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single 0 (1 : ℂ)))).comp
        ((normLipZeroDual ℂ).comp
          (ofContinuousLinearMap
            (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ))) :=
  rfl

/-- Pointwise evaluation of `nonlinearHrsWitnessA`. -/
@[simp, grind =]
lemma nonlinearHrsWitnessA_apply (v : EuclideanSpace ℂ (Fin 2)) :
    nonlinearHrsWitnessA v = (‖v 1‖ : ℂ) • EuclideanSpace.single 0 (1 : ℂ) := by
  simp [nonlinearHrsWitnessA_def]

/-- Second nonlinear pointed Lipschitz operator on `EuclideanSpace ℂ (Fin 2)` for the non-vacuity
witness, sending `v ↦ (‖v‖ : ℂ) • e₁`. -/
noncomputable def nonlinearHrsWitnessB :
    PointedLipschitz (EuclideanSpace ℂ (Fin 2)) 0 (EuclideanSpace ℂ (Fin 2)) :=
  (ofContinuousLinearMap
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single 1 (1 : ℂ)))).comp
    (normLipZeroDual (EuclideanSpace ℂ (Fin 2)))

/-- Explicit equational unfolding of `nonlinearHrsWitnessB`. -/
lemma nonlinearHrsWitnessB_def :
    nonlinearHrsWitnessB =
      (ofContinuousLinearMap
          ((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single 1 (1 : ℂ)))).comp
        (normLipZeroDual (EuclideanSpace ℂ (Fin 2))) :=
  rfl

/-- Pointwise evaluation of `nonlinearHrsWitnessB`. -/
@[simp, grind =]
lemma nonlinearHrsWitnessB_apply (v : EuclideanSpace ℂ (Fin 2)) :
    nonlinearHrsWitnessB v = (‖v‖ : ℂ) • EuclideanSpace.single 1 (1 : ℂ) := by
  simp [nonlinearHrsWitnessB_def]

/-- `nonlinearHrsWitnessA` is genuinely nonlinear (not in `Set.range ofContinuousLinearMap`). -/
theorem nonlinearHrsWitnessA_not_mem_range_ofContinuousLinearMap :
    nonlinearHrsWitnessA ∉ Set.range (ofContinuousLinearMap (𝕜 := ℂ)) := by
  rintro ⟨T, hT⟩
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  have he₁ : e₁ 1 = 1 := by simp [e₁]
  have h1 : T e₁ = e₀ := by
    have := DFunLike.congr_fun hT e₁
    simpa only [e₀, ofContinuousLinearMap_apply, nonlinearHrsWitnessA_apply, he₁, norm_one,
      Complex.ofReal_one, one_smul] using this
  have hneg : T (-e₁) = e₀ := by
    have := DFunLike.congr_fun hT (-e₁)
    have hnege₁ : (-e₁) 1 = -1 := by
      change -(e₁ 1) = -1
      rw [he₁]
    simpa only [e₀, ofContinuousLinearMap_apply, nonlinearHrsWitnessA_apply, hnege₁, norm_neg,
      norm_one, Complex.ofReal_one, one_smul] using this
  rw [map_neg, h1] at hneg
  have hcoord := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hneg
  have he₀ : e₀ 0 = 1 := by simp [e₀]
  have hnege₀ : (-e₀) 0 = -1 := by
    change -(e₀ 0) = -1
    rw [he₀]
  rw [hnege₀, he₀] at hcoord
  norm_num at hcoord

/-- `nonlinearHrsWitnessB` is genuinely nonlinear (not in `Set.range ofContinuousLinearMap`). -/
theorem nonlinearHrsWitnessB_not_mem_range_ofContinuousLinearMap :
    nonlinearHrsWitnessB ∉ Set.range (ofContinuousLinearMap (𝕜 := ℂ)) := by
  rintro ⟨T, hT⟩
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  have hnorm_e₀ : ‖e₀‖ = 1 := by
    simpa only [norm_one] using PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℂ) (0 : Fin 2) (1 : ℂ)
  have h1 : T e₀ = e₁ := by
    have := DFunLike.congr_fun hT e₀
    simpa only [e₁, ofContinuousLinearMap_apply, nonlinearHrsWitnessB_apply, hnorm_e₀,
      Complex.ofReal_one, one_smul] using this
  have hneg : T (-e₀) = e₁ := by
    have := DFunLike.congr_fun hT (-e₀)
    simpa only [e₁, ofContinuousLinearMap_apply, nonlinearHrsWitnessB_apply, norm_neg, hnorm_e₀,
      Complex.ofReal_one, one_smul] using this
  rw [map_neg, h1] at hneg
  have hcoord := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hneg
  have he₁ : e₁ 1 = 1 := by simp [e₁]
  have hnege₁ : (-e₁) 1 = -1 := by
    change -(e₁ 1) = -1
    rw [he₁]
  rw [hnege₁, he₁] at hcoord
  norm_num at hcoord

/-- Non-degenerate intended-domain witness on the two-dimensional complex Banach space
`EuclideanSpace ℂ (Fin 2)`: there exist genuinely nonlinear pointed Lipschitz operators `A, B`, a
genuinely nonlinear pointed Lipschitz functional `f`, and a state `x` with `f x = 1` for which the
repaired nonlinear deviation lower bound is strictly positive (`= 1 > 0`). -/
theorem exists_strict_pos_nonlinear_hrs_witness :
    ∃ (A B : PointedLipschitz (EuclideanSpace ℂ (Fin 2)) 0 (EuclideanSpace ℂ (Fin 2)))
      (f : LipZeroDual (EuclideanSpace ℂ (Fin 2)))
      (x : EuclideanSpace ℂ (Fin 2)),
      A ∉ Set.range (ofContinuousLinearMap (𝕜 := ℂ)) ∧
        B ∉ Set.range (ofContinuousLinearMap (𝕜 := ℂ)) ∧
        f ∉ Set.range (dualToLipZero (EuclideanSpace ℂ (Fin 2))) ∧
        f x = 1 ∧
        0 < ‖f (A (B x - f (B x) • x)) - f (A x) * f (B x - f (B x) • x)‖ ∧
        ‖f (A (B x - f (B x) • x)) - f (A x) * f (B x - f (B x) • x)‖ ≤
          globalDualUncertainty f A x * globalPrimalUncertainty B x f := by
  let E₂ := EuclideanSpace ℂ (Fin 2)
  let e₀ : E₂ := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : E₂ := EuclideanSpace.single 1 (1 : ℂ)
  let f : LipZeroDual E₂ := normLipZeroDual E₂
  have hnorm_e₀ : ‖e₀‖ = 1 := by
    simpa only [norm_one] using PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℂ) (0 : Fin 2) (1 : ℂ)
  have hnorm_e₁ : ‖e₁‖ = 1 := by
    simpa only [norm_one] using PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℂ) (1 : Fin 2) (1 : ℂ)
  have hfe₀ : f e₀ = 1 := by
    simp [f, normLipZeroDual_apply, hnorm_e₀]
  have hBe₀ : nonlinearHrsWitnessB e₀ = e₁ := by
    simp [e₁, nonlinearHrsWitnessB_apply, hnorm_e₀]
  have hfe₁ : f e₁ = 1 := by
    simp [f, normLipZeroDual_apply, hnorm_e₁]
  have he₀_one : e₀ 1 = 0 := by simp [e₀]
  have he₁_one : e₁ 1 = 1 := by simp [e₁]
  have hAe₀ : nonlinearHrsWitnessA e₀ = 0 := by
    simp [nonlinearHrsWitnessA_apply, he₀_one]
  have hdev_coord : (e₁ - (1 : ℂ) • e₀) 1 = 1 := by
    rw [one_smul]
    change e₁ 1 - e₀ 1 = 1
    rw [he₁_one, he₀_one, sub_zero]
  have hAdev : nonlinearHrsWitnessA (e₁ - (1 : ℂ) • e₀) = e₀ := by
    rw [nonlinearHrsWitnessA_apply, hdev_coord, norm_one, Complex.ofReal_one, one_smul]
  refine ⟨nonlinearHrsWitnessA, nonlinearHrsWitnessB, f, e₀,
    nonlinearHrsWitnessA_not_mem_range_ofContinuousLinearMap,
    nonlinearHrsWitnessB_not_mem_range_ofContinuousLinearMap,
    normLipZeroDual_not_mem_range_dualToLipZero E₂,
    hfe₀, ?_, norm_global_nonlinear_deviation_le nonlinearHrsWitnessA nonlinearHrsWitnessB e₀ f⟩
  rw [hBe₀, hfe₁, hAdev, hfe₀, hAe₀, f.apply_basepoint, zero_mul, sub_zero, norm_one]
  exact zero_lt_one

/-- Non-degenerate intended-domain witness for `submodule_linear_hrs_uncertainty` on
`EuclideanSpace ℂ (Fin 2)`: with `M = ⊤`, continuous $\mathbb{C}$-linear `A`, genuinely nonlinear
pointed Lipschitz `B` (`nonlinearHrsWitnessB`), and continuous linear functional `φ` satisfying
`φ x = 1`, the exact covariance lower bound is strictly positive (`= 1 > 0`). -/
theorem exists_strict_pos_linear_left_nonlinear_right_hrs_witness :
    ∃ (M : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))
      (N : Set (EuclideanSpace ℂ (Fin 2)))
      (h0N : (0 : EuclideanSpace ℂ (Fin 2)) ∈ N)
      (A : M →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (B : PointedLipschitz N ⟨0, h0N⟩ (EuclideanSpace ℂ (Fin 2)))
      (x : EuclideanSpace ℂ (Fin 2)) (hxM : x ∈ M) (hxN : x ∈ N)
      (hBxM : B ⟨x, hxN⟩ ∈ M)
      (φ : StrongDual ℂ (EuclideanSpace ℂ (Fin 2))),
      (∀ S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
          ∃ u : N, B u ≠ S u.1) ∧
        φ x = 1 ∧
        0 < ‖dualToLipZero _ φ (ofSubmoduleCLM M A ⟨B ⟨x, hxN⟩, hBxM⟩) -
            dualToLipZero _ φ (ofSubmoduleCLM M A ⟨x, hxM⟩) *
              dualToLipZero _ φ (B ⟨x, hxN⟩)‖ ∧
        ‖dualToLipZero _ φ (ofSubmoduleCLM M A ⟨B ⟨x, hxN⟩, hBxM⟩) -
            dualToLipZero _ φ (ofSubmoduleCLM M A ⟨x, hxM⟩) *
              dualToLipZero _ φ (B ⟨x, hxN⟩)‖ ≤
          dualUncertainty (dualToLipZero _ φ) (ofSubmoduleCLM M A) hxM *
            primalUncertainty B hxN (dualToLipZero _ φ) := by
  let E₂ := EuclideanSpace ℂ (Fin 2)
  let e₀ : E₂ := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : E₂ := EuclideanSpace.single 1 (1 : ℂ)
  let M : Submodule ℂ E₂ := ⊤
  let N : Set E₂ := Set.univ
  have h0N : (0 : E₂) ∈ N := Set.mem_univ 0
  let A_global : E₂ →L[ℂ] E₂ := (EuclideanSpace.proj (1 : Fin 2) : E₂ →L[ℂ] ℂ).smulRight e₀
  let A : M →L[ℂ] E₂ := A_global.comp M.subtypeL
  let B : PointedLipschitz N ⟨0, h0N⟩ E₂ := nonlinearHrsWitnessB.restrictSubset h0N
  let φ : StrongDual ℂ E₂ := EuclideanSpace.proj (0 : Fin 2)
  have hxM : e₀ ∈ M := Submodule.mem_top
  have hxN : e₀ ∈ N := Set.mem_univ e₀
  have hBxM : B ⟨e₀, hxN⟩ ∈ M := Submodule.mem_top
  have hnorm_e₀ : ‖e₀‖ = 1 := by
    simpa only [norm_one] using PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℂ) (0 : Fin 2) (1 : ℂ)
  have hproj : ∀ (i : Fin 2) (v : E₂), EuclideanSpace.proj i v = v.ofLp i := fun _ _ ↦ rfl
  have hφe₀ : φ e₀ = 1 := by
    simp [φ, e₀, hproj]
  have hB_nonlin : ∀ S : E₂ →L[ℂ] E₂, ∃ u : N, B u ≠ S u.1 := by
    intro S
    by_contra h
    push Not at h
    apply nonlinearHrsWitnessB_not_mem_range_ofContinuousLinearMap
    refine ⟨S, PointedLipschitz.ext_apply fun v ↦ ?_⟩
    exact (h ⟨v, Set.mem_univ v⟩).symm
  have hBe₀ : B ⟨e₀, hxN⟩ = e₁ := by
    rw [PointedLipschitz.restrictSubset_apply, nonlinearHrsWitnessB_apply, hnorm_e₀,
      Complex.ofReal_one, one_smul]
  have hcov :
      dualToLipZero E₂ φ (ofSubmoduleCLM M A ⟨B ⟨e₀, hxN⟩, hBxM⟩) -
        dualToLipZero E₂ φ (ofSubmoduleCLM M A ⟨e₀, hxM⟩) *
          dualToLipZero E₂ φ (B ⟨e₀, hxN⟩) = 1 := by
    simp only [dualToLipZero_apply, ofSubmoduleCLM_apply, hBe₀]
    simp [A, A_global, φ, e₀, e₁, hproj]
  refine ⟨M, N, h0N, A, B, e₀, hxM, hxN, hBxM, φ, hB_nonlin, hφe₀, ?_,
    (submodule_linear_hrs_uncertainty M A B hxM hxN hBxM φ hφe₀).2.2⟩
  rw [hcov, norm_one]
  exact zero_lt_one

/-- Counterexample showing that Corollaries 2.2 and 2.3 (commutator and anticommutator bounds)
both require linearity of `B` even when `A` and `f` are bounded $\mathbb{C}$-linear with `f x = 1`
(a regime where Theorem 2.1's exact covariance bound holds by `submodule_linear_hrs_uncertainty`):
1. On `ℂ` (`x = 1`, `A = witnessTripleMap`, `B = witnessShiftedNormMap`, `f = witnessIdDual`),
   the commutator bound fails strictly (`0 < 2`).
2. On `EuclideanSpace ℂ (Fin 2)` (`x = e₀ + 10 • e₁`, `A(v₀, v₁) = (v₀, -v₁)`,
   `B = nonlinearHrsWitnessA`, `f(v₀, v₁) = v₀`), the anticommutator bound fails strictly
   (`≤ 2 < 20`). -/
theorem counterexample_nonlinear_right_commutator_anticommutator :
    (witnessTripleMap ∈ Set.range (ofContinuousLinearMap (𝕜 := ℂ)) ∧
      witnessShiftedNormMap ∉ Set.range (ofContinuousLinearMap (𝕜 := ℂ)) ∧
      witnessIdDual ∈ Set.range (dualToLipZero ℂ) ∧
      witnessIdDual 1 = 1 ∧
      globalDualUncertainty witnessIdDual witnessTripleMap 1 *
          globalPrimalUncertainty witnessShiftedNormMap 1 witnessIdDual +
        ‖witnessIdDual.comp witnessShiftedNormMap‖ *
          globalPrimalUncertainty witnessTripleMap 1 witnessIdDual <
        ‖witnessIdDual
          (witnessTripleMap (witnessShiftedNormMap 1) -
            witnessShiftedNormMap (witnessTripleMap 1))‖) ∧
    (∃ (A B : PointedLipschitz (EuclideanSpace ℂ (Fin 2)) 0 (EuclideanSpace ℂ (Fin 2)))
      (f : LipZeroDual (EuclideanSpace ℂ (Fin 2)))
      (x : EuclideanSpace ℂ (Fin 2)),
      A ∈ Set.range (ofContinuousLinearMap (𝕜 := ℂ)) ∧
        B ∉ Set.range (ofContinuousLinearMap (𝕜 := ℂ)) ∧
        f ∈ Set.range (dualToLipZero (EuclideanSpace ℂ (Fin 2))) ∧
        f x = 1 ∧
        globalDualUncertainty f A x * globalPrimalUncertainty B x f +
          ‖f.comp B‖ * globalPrimalUncertainty A x (-f) <
          ‖f (A (B x) + B (A x))‖) := by
  refine ⟨?_, ?_⟩
  · have hcomm_dual : globalDualUncertainty witnessIdDual witnessTripleMap 1 = 0 := by
      have hzero :
          witnessIdDual.comp witnessTripleMap -
            witnessIdDual (witnessTripleMap 1) • witnessIdDual = 0 := by
        ext z
        simp
      rw [globalDualUncertainty_def, hzero, norm_zero]
    refine ⟨⟨(3 : ℂ) • ContinuousLinearMap.id ℂ ℂ, rfl⟩,
      witnessShiftedNormMap_not_mem_range_ofContinuousLinearMap,
      ⟨ContinuousLinearMap.id ℂ ℂ, rfl⟩, witnessIdDual_one, ?_⟩
    rw [hcomm_dual, globalPrimalUncertainty_witnessTripleMap_one]
    simp only [zero_mul, mul_zero, add_zero, witnessIdDual_apply, witnessTripleMap_apply,
      witnessShiftedNormMap_apply, norm_one, sub_self, max_self, Complex.ofReal_zero, mul_zero,
      mul_one, zero_sub, norm_neg]
    norm_num
  · let E₂ := EuclideanSpace ℂ (Fin 2)
    let e₀ : E₂ := EuclideanSpace.single 0 (1 : ℂ)
    let e₁ : E₂ := EuclideanSpace.single 1 (1 : ℂ)
    let A_clm : E₂ →L[ℂ] E₂ :=
      (EuclideanSpace.proj (0 : Fin 2) : E₂ →L[ℂ] ℂ).smulRight e₀ -
        (EuclideanSpace.proj (1 : Fin 2) : E₂ →L[ℂ] ℂ).smulRight e₁
    let A : PointedLipschitz E₂ 0 E₂ := ofContinuousLinearMap A_clm
    let φ : StrongDual ℂ E₂ := EuclideanSpace.proj (0 : Fin 2)
    let f : LipZeroDual E₂ := dualToLipZero E₂ φ
    let x : E₂ := e₀ + (10 : ℂ) • e₁
    have hproj : ∀ (i : Fin 2) (v : E₂), EuclideanSpace.proj i v = v.ofLp i := fun _ _ ↦ rfl
    have hnorm_e₀ : ‖e₀‖ = 1 := by
      simpa only [norm_one] using PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℂ) (0 : Fin 2) (1 : ℂ)
    have he₀₀ : e₀.ofLp 0 = 1 := by simp [e₀]
    have he₀₁ : e₀.ofLp 1 = 0 := by simp [e₀]
    have he₁₀ : e₁.ofLp 0 = 0 := by simp [e₁]
    have he₁₁ : e₁.ofLp 1 = 1 := by simp [e₁]
    have hx₀ : x.ofLp 0 = 1 := by
      change e₀.ofLp 0 + (10 : ℂ) * e₁.ofLp 0 = 1
      rw [he₀₀, he₁₀]
      ring
    have hx₁ : x.ofLp 1 = 10 := by
      change e₀.ofLp 1 + (10 : ℂ) * e₁.ofLp 1 = 10
      rw [he₀₁, he₁₁]
      ring
    have hfx : f x = 1 := by
      simpa [f, φ, hproj] using hx₀
    have hA_apply : ∀ v : E₂, A v = v.ofLp 0 • e₀ - v.ofLp 1 • e₁ := by
      intro v
      simp [A, A_clm, ofContinuousLinearMap_apply, hproj]
    have hAx : A x = e₀ - (10 : ℂ) • e₁ := by
      rw [hA_apply, hx₀, hx₁, one_smul]
    have hAx₁ : (A x).ofLp 1 = -10 := by
      rw [hAx]
      change e₀.ofLp 1 - (10 : ℂ) * e₁.ofLp 1 = -10
      rw [he₀₁, he₁₁]
      ring
    have hfAx : f (A x) = 1 := by
      rw [hAx]
      change e₀.ofLp 0 - (10 : ℂ) * e₁.ofLp 0 = 1
      rw [he₀₀, he₁₀]
      ring
    have hdual_zero : globalDualUncertainty f A x = 0 := by
      have hzero : f.comp A - f (A x) • f = 0 := by
        ext v
        simp only [PointedLipschitz.sub_apply, PointedLipschitz.comp_apply,
          PointedLipschitz.zero_apply, hfAx, one_smul]
        rw [hA_apply]
        change (v.ofLp 0 * e₀.ofLp 0 - v.ofLp 1 * e₁.ofLp 0) - v.ofLp 0 = 0
        rw [he₀₀, he₁₀]
        ring
      rw [globalDualUncertainty_def, hzero, norm_zero]
    have hprimalA : globalPrimalUncertainty A x (-f) = 2 := by
      rw [globalPrimalUncertainty_neg_functional, hfAx, hAx, one_smul]
      have hsum : (e₀ - (10 : ℂ) • e₁) + (e₀ + (10 : ℂ) • e₁) = (2 : ℂ) • e₀ := by
        rw [two_smul]
        abel
      rw [hsum, norm_smul, hnorm_e₀, mul_one]
      norm_num
    have hcompB_le : ‖f.comp nonlinearHrsWitnessA‖ ≤ 1 := by
      refine (PointedLipschitz.norm_le_iff zero_le_one).mpr fun u v ↦ ?_
      rw [one_mul, PointedLipschitz.comp_apply, PointedLipschitz.comp_apply,
        nonlinearHrsWitnessA_apply, nonlinearHrsWitnessA_apply]
      have hval : ∀ w : E₂, f ((‖w.ofLp 1‖ : ℂ) • e₀) = (‖w.ofLp 1‖ : ℂ) := by
        intro w
        change (‖w.ofLp 1‖ : ℂ) * e₀.ofLp 0 = (‖w.ofLp 1‖ : ℂ)
        rw [he₀₀, mul_one]
      rw [hval u, hval v, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc |‖u.ofLp 1‖ - ‖v.ofLp 1‖|
        _ ≤ ‖u.ofLp 1 - v.ofLp 1‖ := abs_norm_sub_norm_le (u.ofLp 1) (v.ofLp 1)
        _ = ‖(u - v).ofLp 1‖ := rfl
        _ ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) 1
        _ = dist u v := (dist_eq_norm u v).symm
    have hBx : nonlinearHrsWitnessA x = (10 : ℂ) • e₀ := by
      rw [nonlinearHrsWitnessA_apply, hx₁]
      change ((‖(10 : ℂ)‖ : ℝ) : ℂ) • e₀ = (10 : ℂ) • e₀
      norm_num
    have hBAx : nonlinearHrsWitnessA (A x) = (10 : ℂ) • e₀ := by
      rw [nonlinearHrsWitnessA_apply, hAx₁]
      change ((‖(-10 : ℂ)‖ : ℝ) : ℂ) • e₀ = (10 : ℂ) • e₀
      norm_num
    have hABx : A (nonlinearHrsWitnessA x) = (10 : ℂ) • e₀ := by
      rw [hBx, hA_apply]
      have hc0 : ((10 : ℂ) • e₀).ofLp 0 = 10 := by
        change (10 : ℂ) * e₀.ofLp 0 = 10
        rw [he₀₀, mul_one]
      have hc1 : ((10 : ℂ) • e₀).ofLp 1 = 0 := by
        change (10 : ℂ) * e₀.ofLp 1 = 0
        rw [he₀₁, mul_zero]
      rw [hc0, hc1, zero_smul, sub_zero]
    have hfsum : ‖f (A (nonlinearHrsWitnessA x) + nonlinearHrsWitnessA (A x))‖ = 20 := by
      rw [hABx, hBAx]
      have hval : f ((10 : ℂ) • e₀ + (10 : ℂ) • e₀) = 20 := by
        change (10 : ℂ) * e₀.ofLp 0 + (10 : ℂ) * e₀.ofLp 0 = 20
        rw [he₀₀]
        ring
      rw [hval]
      norm_num
    refine ⟨A, nonlinearHrsWitnessA, f, x,
      ⟨A_clm, rfl⟩,
      nonlinearHrsWitnessA_not_mem_range_ofContinuousLinearMap,
      ⟨φ, rfl⟩,
      hfx, ?_⟩
    rw [hdual_zero, hprimalA, hfsum, zero_mul, zero_add]
    linarith

end StrictPositiveWitness

end Papers.arxiv_2403_17946
