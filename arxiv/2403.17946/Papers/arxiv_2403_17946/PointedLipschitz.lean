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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.ContinuousMap.Basic
public import PaperLib.Topology.MetricSpace.LipschitzSeminorm

/-!
# Pointed Lipschitz Banach Spaces and Nonlinear Uncertainties

This module formalizes the pointed Lipschitz Banach space foundations and the primal and dual
nonlinear uncertainty functionals from Section 2 of K. Mahesh Krishna, *Nonlinear
Heisenberg-Robertson-Schrodinger Uncertainty Principle* (`arXiv:2403.17946v3`), under standard Lean
axioms.

Given a pointed metric space $(M, o)$ and a normed additive commutative group $E$, we construct
Weaver's pointed Lipschitz space `PointedLipschitz M o E` ($\mathrm{Lip}_0(M, E)$) consisting of
all globally Lipschitz maps $f : M \to E$ satisfying $f(o) = 0$, endowed with the optimal Lipschitz
norm $\|f\|_{\mathrm{Lip}_0} = \mathrm{lipschitzSeminorm}(f)$. When $E$ is complete, we prove in
standard Lean axioms that `PointedLipschitz M o E` is a Banach space, and we establish the
difference-quotient supremum formula
$$\|f\|_{\mathrm{Lip}_0} = \sup_{x \neq y} \frac{\|f(x) - f(y)\|}{d(x, y)}.$$

Specializing to $(X, 0)$ and $E = \mathbb{C}$ yields the complex pointed Lipschitz dual
`LipZeroDual X` ($\mathcal{X}^\#$), into which the continuous linear dual `StrongDual ℂ X`
($\mathcal{X}^*$) embeds linear-isometrically via `dualToLipZero`. For a pointed subset
$M \subseteq X$ with $0 \in M$ and a pointed Lipschitz operator $A : M \to X$ with $A(0) = 0$, we
define the primal uncertainty $\Delta(A, x, f)$ (`primalUncertainty`) and dual uncertainty
$\nabla(f, A, x)$ (`dualUncertainty`), together with their global-domain counterparts on $X$.

## Main declarations

* `Papers.arxiv_2403_17946.PointedLipschitz`, `Papers.arxiv_2403_17946.LipZeroDual`: pointed
  Lipschitz space $\mathrm{Lip}_0(M, E)$ and Weaver's complex Lipschitz dual
  $\mathcal{X}^\# = \mathrm{Lip}_0(X, \mathbb{C})$.
* `Papers.arxiv_2403_17946.PointedLipschitz.instNormedAddCommGroup`,
  `Papers.arxiv_2403_17946.PointedLipschitz.instNormedSpace`,
  `Papers.arxiv_2403_17946.PointedLipschitz.instCompleteSpace`: normed vector space and Banach
  space structures under the optimal Lipschitz norm.
* `Papers.arxiv_2403_17946.PointedLipschitz.quotientSet`,
  `Papers.arxiv_2403_17946.PointedLipschitz.norm_eq_sSup_quotientSet`,
  `Papers.arxiv_2403_17946.PointedLipschitz.norm_eq_sSup_norm_sub_div`: Weaver's guarded
  difference-quotient supremum characterization of $\|f\|_{\mathrm{Lip}_0}$.
* `Papers.arxiv_2403_17946.PointedLipschitz.comp`,
  `Papers.arxiv_2403_17946.PointedLipschitz.restrictSubset`,
  `Papers.arxiv_2403_17946.PointedLipschitz.univEquiv`,
  `Papers.arxiv_2403_17946.ofContinuousLinearMap`,
  `Papers.arxiv_2403_17946.dualToLipZero`: pointed composition, subset restriction, `Set.univ`
  linear isometric equivalence, and isometric embedding $\mathcal{X}^* \hookrightarrow
  \mathcal{X}^\#$.
* `Papers.arxiv_2403_17946.normLipZeroDual`,
  `Papers.arxiv_2403_17946.normLipZeroDual_not_mem_range_dualToLipZero`: concrete nonlinear
  unit-norm witness $x \mapsto \|x\|$ showing $\mathcal{X}^* \subsetneq \mathcal{X}^\#$ on any
  nontrivial complex normed space.
* `Papers.arxiv_2403_17946.primalUncertainty`,
  `Papers.arxiv_2403_17946.dualDeviation`,
  `Papers.arxiv_2403_17946.dualUncertainty`,
  `Papers.arxiv_2403_17946.globalPrimalUncertainty`,
  `Papers.arxiv_2403_17946.globalDualUncertainty`: primal uncertainty $\Delta(A, x, f)$ and dual
  uncertainty $\nabla(f, A, x)$ on pointed subsets $M \subseteq X$ and on $X$.

## Source correspondence

* `HEISENBERG.tex`, Section 2, lines 125–128 (Weaver's Banach space $\mathcal{X}^\#$ and norm
  $\|f\|_{\mathrm{Lip}_0}$) — `PointedLipschitz`, `LipZeroDual`,
  `PointedLipschitz.instNormedAddCommGroup`, `PointedLipschitz.instNormedSpace`,
  `PointedLipschitz.instCompleteSpace`, `PointedLipschitz.norm_eq_sSup_norm_sub_div`,
  `ofContinuousLinearMap`, `dualToLipZero`.
* `HEISENBERG.tex`, Section 2, lines 129–134 (primal and dual uncertainties $\Delta(A, x, f)$ and
  $\nabla(f, A, x)$) — `primalUncertainty`, `dualDeviation`, `dualUncertainty`,
  `norm_dualDeviation_apply_le`, `globalPrimalUncertainty`, `globalDualUncertainty`,
  `primalUncertainty_univ_eq`, `dualUncertainty_univ_eq`.

## Formalization Notes

None for the pointed Lipschitz space and uncertainty definitions in Section 2 (lines 125–134).
-/

@[expose] public section

open Filter Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2403_17946

/-- Weaver's pointed Lipschitz space $\mathrm{Lip}_0(M, E)$ of globally Lipschitz maps `f : M → E`
from a pointed metric space `(M, o)` into a normed additive commutative group `E` satisfying
`f o = 0`. -/
@[ext]
structure PointedLipschitz (M : Type*) [MetricSpace M] (o : M)
    (E : Type*) [NormedAddCommGroup E] where
  /-- Underlying function of a pointed Lipschitz map. -/
  toFun : M → E
  /-- Global Lipschitz regularity of `toFun`. -/
  isLipschitz : Metric.IsLipschitz toFun
  /-- Vanishing condition at the distinguished basepoint `o`. -/
  map_basepoint : toFun o = 0

/-- Weaver's complex pointed Lipschitz space $\mathcal{X}^\# = \mathrm{Lip}_0(X, \mathbb{C})$ of
Lipschitz functionals `f : X → ℂ` on a normed additive commutative group `X` vanishing at `0`. -/
abbrev LipZeroDual (X : Type*) [NormedAddCommGroup X] : Type _ :=
  PointedLipschitz X 0 ℂ

namespace PointedLipschitz

section CoercionAndConstructors

variable {M : Type*} [MetricSpace M] {o : M} {E : Type*} [NormedAddCommGroup E]

/-- `FunLike` coercion sending `f : PointedLipschitz M o E` to its underlying map `M → E`. -/
instance instFunLike : FunLike (PointedLipschitz M o E) M E where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Every pointed Lipschitz map is continuous, giving a `ContinuousMapClass` instance. -/
instance instContinuousMapClass : ContinuousMapClass (PointedLipschitz M o E) M E where
  map_continuous f := by exact f.isLipschitz.continuous

/-- Pointwise function extensionality on `PointedLipschitz M o E`. -/
@[ext]
theorem ext_apply {f g : PointedLipschitz M o E} (h : ∀ x : M, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Function coercion of `PointedLipschitz.mk` reduces to the underlying function `f`. -/
@[simp]
lemma coe_mk (f : M → E) (hf : Metric.IsLipschitz f) (h0 : f o = 0) :
    (mk f hf h0 : M → E) = f :=
  rfl

/-- Every `f : PointedLipschitz M o E` vanishes at the distinguished basepoint `o`. -/
@[simp, grind =]
theorem apply_basepoint (f : PointedLipschitz M o E) : f o = 0 :=
  f.map_basepoint

/-- Construct an element of `PointedLipschitz M o E` from a `LipschitzWith K` certificate and
vanishing at the basepoint `o`. -/
def ofLipschitzWith (f : M → E) {K : ℝ≥0} (hf : LipschitzWith K f) (h0 : f o = 0) :
    PointedLipschitz M o E where
  toFun := f
  isLipschitz := by exact hf.isLipschitz
  map_basepoint := by exact h0

/-- Explicit unfolding of `PointedLipschitz.ofLipschitzWith`. -/
lemma ofLipschitzWith_def (f : M → E) {K : ℝ≥0} (hf : LipschitzWith K f) (h0 : f o = 0) :
    ofLipschitzWith f hf h0 = ⟨f, hf.isLipschitz, h0⟩ :=
  rfl

/-- Pointwise evaluation of `PointedLipschitz.ofLipschitzWith`. -/
@[simp, grind =]
lemma ofLipschitzWith_apply (f : M → E) {K : ℝ≥0} (hf : LipschitzWith K f) (h0 : f o = 0)
    (x : M) : (ofLipschitzWith f hf h0 : PointedLipschitz M o E) x = f x :=
  rfl

end CoercionAndConstructors

section AlgebraicStructure

variable {M : Type*} [MetricSpace M] {o : M} {E : Type*} [NormedAddCommGroup E]

private lemma isLipschitz_nsmul (n : ℕ) {f : M → E} (hf : Metric.IsLipschitz f) :
    Metric.IsLipschitz (fun x ↦ n • f x) := by
  induction n with
  | zero =>
    simpa only [zero_nsmul] using (Metric.isLipschitz_const (X := M) (0 : E))
  | succ k ih =>
    have heq : (fun x : M ↦ (k + 1) • f x) = (fun x ↦ k • f x) + f := by
      ext x
      exact succ_nsmul (f x) k
    rw [heq]
    exact ih.add hf

private lemma isLipschitz_zsmul (n : ℤ) {f : M → E} (hf : Metric.IsLipschitz f) :
    Metric.IsLipschitz (fun x ↦ n • f x) := by
  cases n with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using isLipschitz_nsmul k hf
  | negSucc k =>
    have heq : (fun x : M ↦ Int.negSucc k • f x) = -(fun x ↦ (k + 1) • f x) := by
      ext x
      exact negSucc_zsmul (f x) k
    rw [heq]
    exact (isLipschitz_nsmul (k + 1) hf).neg

/-- The zero map in `PointedLipschitz M o E`. -/
instance instZero : Zero (PointedLipschitz M o E) where
  zero :=
    { toFun := 0
      isLipschitz := by exact Metric.isLipschitz_zero
      map_basepoint := by rfl }

/-- Default inhabitant `0` of `PointedLipschitz M o E`. -/
instance instInhabited : Inhabited (PointedLipschitz M o E) where
  default := 0

/-- Pointwise addition on `PointedLipschitz M o E`. -/
instance instAdd : Add (PointedLipschitz M o E) where
  add f g :=
    { toFun := (f : M → E) + (g : M → E)
      isLipschitz := by exact f.isLipschitz.add g.isLipschitz
      map_basepoint := by simp }

/-- Pointwise negation on `PointedLipschitz M o E`. -/
instance instNeg : Neg (PointedLipschitz M o E) where
  neg f :=
    { toFun := -(f : M → E)
      isLipschitz := by exact f.isLipschitz.neg
      map_basepoint := by simp }

/-- Pointwise subtraction on `PointedLipschitz M o E`. -/
instance instSub : Sub (PointedLipschitz M o E) where
  sub f g :=
    { toFun := (f : M → E) - (g : M → E)
      isLipschitz := by exact f.isLipschitz.sub g.isLipschitz
      map_basepoint := by simp }

/-- Pointwise `ℕ`-scalar multiplication on `PointedLipschitz M o E`. -/
instance instSMulNat : SMul ℕ (PointedLipschitz M o E) where
  smul n f :=
    { toFun := fun x ↦ n • f x
      isLipschitz := by exact isLipschitz_nsmul n f.isLipschitz
      map_basepoint := by simp }

/-- Pointwise `ℤ`-scalar multiplication on `PointedLipschitz M o E`. -/
instance instSMulInt : SMul ℤ (PointedLipschitz M o E) where
  smul n f :=
    { toFun := fun x ↦ n • f x
      isLipschitz := by exact isLipschitz_zsmul n f.isLipschitz
      map_basepoint := by simp }

/-- Pointwise evaluation of `0 : PointedLipschitz M o E`. -/
@[simp, grind =]
lemma zero_apply (x : M) : (0 : PointedLipschitz M o E) x = 0 :=
  rfl

/-- Pointwise evaluation of `f + g` in `PointedLipschitz M o E`. -/
@[simp, grind =]
lemma add_apply (f g : PointedLipschitz M o E) (x : M) : (f + g) x = f x + g x :=
  rfl

/-- Pointwise evaluation of `-f` in `PointedLipschitz M o E`. -/
@[simp, grind =]
lemma neg_apply (f : PointedLipschitz M o E) (x : M) : (-f) x = -f x :=
  rfl

/-- Pointwise evaluation of `f - g` in `PointedLipschitz M o E`. -/
@[simp, grind =]
lemma sub_apply (f g : PointedLipschitz M o E) (x : M) : (f - g) x = f x - g x :=
  rfl

/-- Pointwise evaluation of `n • f` (`n : ℕ`) in `PointedLipschitz M o E`. -/
@[simp, grind =]
lemma nsmul_apply (n : ℕ) (f : PointedLipschitz M o E) (x : M) : (n • f) x = n • f x :=
  rfl

/-- Pointwise evaluation of `n • f` (`n : ℤ`) in `PointedLipschitz M o E`. -/
@[simp, grind =]
lemma zsmul_apply (n : ℤ) (f : PointedLipschitz M o E) (x : M) : (n • f) x = n • f x :=
  rfl

private lemma coe_zero : ((0 : PointedLipschitz M o E) : M → E) = 0 :=
  rfl

private lemma coe_add (f g : PointedLipschitz M o E) :
    ((f + g : PointedLipschitz M o E) : M → E) = (f : M → E) + (g : M → E) :=
  rfl

private lemma coe_neg (f : PointedLipschitz M o E) :
    ((-f : PointedLipschitz M o E) : M → E) = -(f : M → E) :=
  rfl

/-- Pointwise additive commutative group structure on `PointedLipschitz M o E`. -/
instance instAddCommGroup : AddCommGroup (PointedLipschitz M o E) where
  nsmul := (· • ·)
  zsmul := (· • ·)
  nsmul_zero f := by ext x; exact zero_nsmul (f x)
  nsmul_succ n f := by ext x; exact succ_nsmul (f x) n
  zsmul_zero' f := by ext x; exact zero_zsmul (f x)
  zsmul_succ' n f := by ext x; exact SubNegMonoid.zsmul_succ' n (f x)
  zsmul_neg' n f := by ext x; exact SubNegMonoid.zsmul_neg' n (f x)
  add_assoc a b c := by ext x; exact add_assoc (a x) (b x) (c x)
  zero_add a := by ext x; exact zero_add (a x)
  add_zero a := by ext x; exact add_zero (a x)
  neg_add_cancel a := by ext x; exact neg_add_cancel (a x)
  add_comm a b := by ext x; exact add_comm (a x) (b x)
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg (a x) (b x)

private lemma isLipschitz_smul_field {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) {f : M → E} (hf : Metric.IsLipschitz f) :
    Metric.IsLipschitz (fun x ↦ c • f x) := by
  obtain ⟨L, hL₀, hL⟩ := Metric.isLipschitz_iff_exists_real.mp hf
  refine Metric.isLipschitz_iff_exists_real.mpr ⟨‖c‖ * L, mul_nonneg (norm_nonneg c) hL₀, ?_⟩
  intro x y
  calc dist (c • f x) (c • f y)
    _ = ‖c • (f x - f y)‖ := by rw [dist_eq_norm, ← smul_sub]
    _ = ‖c‖ * ‖f x - f y‖ := norm_smul c (f x - f y)
    _ = ‖c‖ * dist (f x) (f y) := by rw [dist_eq_norm]
    _ ≤ ‖c‖ * (L * dist x y) := mul_le_mul_of_nonneg_left (hL x y) (norm_nonneg c)
    _ = (‖c‖ * L) * dist x y := (mul_assoc _ _ _).symm

/-- Scalar multiplication on `PointedLipschitz M o E` over any normed field `𝕜` acting on `E`. -/
instance instSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] :
    SMul 𝕜 (PointedLipschitz M o E) where
  smul c f :=
    { toFun := fun x ↦ c • f x
      isLipschitz := by exact isLipschitz_smul_field c f.isLipschitz
      map_basepoint := by simp }

/-- Pointwise evaluation of `c • f` (`c : 𝕜`) in `PointedLipschitz M o E`. -/
@[simp, grind =]
lemma smul_apply {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) (f : PointedLipschitz M o E) (x : M) :
    (c • f) x = c • f x :=
  rfl

/-- Module structure on `PointedLipschitz M o E` over any normed field `𝕜` acting on `E`. -/
instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] :
    Module 𝕜 (PointedLipschitz M o E) where
  one_smul a := by ext x; exact one_smul 𝕜 (a x)
  mul_smul c d a := by ext x; exact mul_smul c d (a x)
  smul_zero c := by ext x; exact smul_zero c
  smul_add c a b := by ext x; exact smul_add c (a x) (b x)
  add_smul c d a := by ext x; exact add_smul c d (a x)
  zero_smul a := by ext x; exact zero_smul 𝕜 (a x)

/-- Scalar tower compatibility on `PointedLipschitz M o E`. -/
instance instIsScalarTower {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂]
    [NormedSpace 𝕜₁ E] [NormedSpace 𝕜₂ E] [SMul 𝕜₁ 𝕜₂] [IsScalarTower 𝕜₁ 𝕜₂ E] :
    IsScalarTower 𝕜₁ 𝕜₂ (PointedLipschitz M o E) where
  smul_assoc c d f := by ext x; exact smul_assoc c d (f x)

end AlgebraicStructure

section NormAndBanachSpace

variable {M : Type*} [MetricSpace M] {o : M} {E : Type*} [NormedAddCommGroup E]

/-- A pointed Lipschitz map whose optimal Lipschitz seminorm vanishes must be identically `0`,
because `f o = 0` and `‖f x‖ = dist (f x) (f o) ≤ lipschitzSeminorm f * dist x o`. -/
theorem eq_zero_of_lipschitzSeminorm_eq_zero {f : PointedLipschitz M o E}
    (h : Metric.lipschitzSeminorm (f : M → E) = 0) : f = 0 := by
  ext x
  have hx : dist (f x) (f o) ≤ Metric.lipschitzSeminorm (f : M → E) * dist x o :=
    Metric.dist_le_lipschitzSeminorm_mul_dist f.isLipschitz x o
  rw [f.apply_basepoint, dist_zero_right, h, zero_mul] at hx
  exact norm_le_zero_iff.mp hx

/-- Normed additive commutative group structure on `PointedLipschitz M o E` with norm given by
`Metric.lipschitzSeminorm`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (PointedLipschitz M o E) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ Metric.lipschitzSeminorm (f : M → E)
      map_zero' := by rw [coe_zero, Metric.lipschitzSeminorm_zero]
      add_le' := fun f g ↦ by
        rw [coe_add]
        exact Metric.lipschitzSeminorm_add_le f.isLipschitz g.isLipschitz
      neg' := fun f ↦ by rw [coe_neg, Metric.lipschitzSeminorm_neg]
      eq_zero_of_map_eq_zero' := fun _ hf ↦ eq_zero_of_lipschitzSeminorm_eq_zero hf }

/-- Explicit unfolding of the norm on `PointedLipschitz M o E` as `Metric.lipschitzSeminorm`. -/
lemma norm_def (f : PointedLipschitz M o E) :
    ‖f‖ = Metric.lipschitzSeminorm (f : M → E) :=
  rfl

/-- Optimal Lipschitz difference bound: `‖f x - f y‖ ≤ ‖f‖ * dist x y` for all `x, y : M`. -/
theorem norm_sub_le (f : PointedLipschitz M o E) (x y : M) :
    ‖f x - f y‖ ≤ ‖f‖ * dist x y := by
  rw [← dist_eq_norm, norm_def]
  exact Metric.dist_le_lipschitzSeminorm_mul_dist f.isLipschitz x y

/-- Pointwise growth bound relative to the basepoint: `‖f x‖ ≤ ‖f‖ * dist x o`. -/
theorem norm_apply_le_dist (f : PointedLipschitz M o E) (x : M) :
    ‖f x‖ ≤ ‖f‖ * dist x o := by
  simpa only [apply_basepoint, sub_zero] using f.norm_sub_le x o

/-- Pointwise norm bound on a normed additive group pointed at `0`: `‖f x‖ ≤ ‖f‖ * ‖x‖`. -/
theorem norm_apply_le_norm {X : Type*} [NormedAddCommGroup X]
    (f : PointedLipschitz X 0 E) (x : X) :
    ‖f x‖ ≤ ‖f‖ * ‖x‖ := by
  simpa only [dist_zero_right] using f.norm_apply_le_dist x

/-- Pointwise norm bound on a subset `S : Set X` containing `0`: `‖f x‖ ≤ ‖f‖ * ‖(x : X)‖`. -/
theorem norm_subtype_apply_le_norm {X : Type*} [NormedAddCommGroup X] {S : Set X}
    {h0 : (0 : X) ∈ S} (f : PointedLipschitz S ⟨0, h0⟩ E) (x : S) :
    ‖f x‖ ≤ ‖f‖ * ‖(x : X)‖ := by
  simpa only [Subtype.dist_eq, dist_zero_right] using f.norm_apply_le_dist x

/-- Order characterization of the Lipschitz norm: for `0 ≤ C`, `‖f‖ ≤ C` if and only if
`‖f x - f y‖ ≤ C * dist x y` for all `x, y : M`. -/
theorem norm_le_iff {f : PointedLipschitz M o E} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x y : M, ‖f x - f y‖ ≤ C * dist x y := by
  have hf : Metric.IsLipschitz (f : M → E) := f.isLipschitz
  rw [norm_def, Metric.lipschitzSeminorm_le_iff hf hC]
  simp only [dist_eq_norm]

/-- Exact norm homogeneity on `PointedLipschitz M o E` over any normed field `𝕜` acting on `E`. -/
theorem norm_smul_eq {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) (f : PointedLipschitz M o E) :
    ‖c • f‖ = ‖c‖ * ‖f‖ := by
  have hle : ∀ (a : 𝕜) (g : PointedLipschitz M o E), ‖a • g‖ ≤ ‖a‖ * ‖g‖ := by
    intro a g
    refine (norm_le_iff (mul_nonneg (norm_nonneg a) (norm_nonneg g))).mpr fun x y ↦ ?_
    calc ‖(a • g) x - (a • g) y‖
      _ = ‖a • (g x - g y)‖ := by rw [smul_apply, smul_apply, ← smul_sub]
      _ = ‖a‖ * ‖g x - g y‖ := norm_smul a (g x - g y)
      _ ≤ ‖a‖ * (‖g‖ * dist x y) :=
        mul_le_mul_of_nonneg_left (g.norm_sub_le x y) (norm_nonneg a)
      _ = (‖a‖ * ‖g‖) * dist x y := (mul_assoc _ _ _).symm
  by_cases hc : c = 0
  · subst hc
    simp
  · refine le_antisymm (hle c f) ?_
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hinv : ‖f‖ ≤ ‖c⁻¹‖ * ‖c • f‖ := by
      simpa only [inv_smul_smul₀ hc] using hle c⁻¹ (c • f)
    rw [norm_inv] at hinv
    calc ‖c‖ * ‖f‖
      _ ≤ ‖c‖ * (‖c‖⁻¹ * ‖c • f‖) := mul_le_mul_of_nonneg_left hinv hcpos.le
      _ = ‖c • f‖ := by field_simp [hcpos.ne']

/-- Normed vector space structure on `PointedLipschitz M o E` over any normed field `𝕜` acting
on `E`. -/
noncomputable instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] :
    NormedSpace 𝕜 (PointedLipschitz M o E) where
  norm_smul_le c f := by exact (norm_smul_eq c f).le

/-- Weaver's Banach-space completeness theorem: whenever `E` is complete, `PointedLipschitz M o E`
is complete under the optimal Lipschitz norm. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (PointedLipschitz M o E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have h_eval_lip : ∀ x : M,
      LipschitzWith ⟨dist x o, dist_nonneg⟩ (fun f : PointedLipschitz M o E ↦ f x) := by
    intro x
    refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
    calc dist (f x) (g x)
      _ = ‖(f - g) x‖ := by rw [dist_eq_norm, sub_apply]
      _ ≤ ‖f - g‖ * dist x o := (f - g).norm_apply_le_dist x
      _ = ↑(⟨dist x o, dist_nonneg⟩ : ℝ≥0) * dist f g := by
        change ‖f - g‖ * dist x o = dist x o * dist f g
        rw [dist_eq_norm, mul_comm]
  have h_pt_cauchy : ∀ x : M, CauchySeq (fun n ↦ u n x) :=
    fun x ↦ (h_eval_lip x).uniformContinuous.comp_cauchySeq hu
  choose lim hlim using fun x ↦ cauchySeq_tendsto_of_complete (h_pt_cauchy x)
  have hlim_o : lim o = 0 :=
    tendsto_nhds_unique (hlim o) (by simpa only [apply_basepoint] using tendsto_const_nhds)
  rw [Metric.cauchySeq_iff] at hu
  have hdiff_bound : ∀ {ε : ℝ} {N : ℕ},
      (∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < ε) →
      ∀ n ≥ N, ∀ x y : M, ‖(u n x - lim x) - (u n y - lim y)‖ ≤ ε * dist x y := by
    intro ε N hN n hn x y
    have h_tendsto :
        Tendsto (fun m ↦ ‖(u n x - u m x) - (u n y - u m y)‖) atTop
          (𝓝 ‖(u n x - lim x) - (u n y - lim y)‖) :=
      (((tendsto_const_nhds.sub (hlim x)).sub (tendsto_const_nhds.sub (hlim y))).norm)
    refine le_of_tendsto h_tendsto (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    have hmn : ‖u n - u m‖ ≤ ε := by
      rw [← dist_eq_norm]
      exact (hN n hn m hm).le
    exact ((u n - u m).norm_sub_le x y).trans (mul_le_mul_of_nonneg_right hmn dist_nonneg)
  obtain ⟨N₁, hN₁⟩ := hu 1 zero_lt_one
  have h_sub_lip : Metric.IsLipschitz (fun x ↦ u N₁ x - lim x) :=
    Metric.isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, fun x y ↦ by
      rw [dist_eq_norm]
      exact hdiff_bound hN₁ N₁ le_rfl x y⟩
  have hlim_lip : Metric.IsLipschitz lim := by
    have heq : lim = (u N₁ : M → E) - (fun x ↦ u N₁ x - lim x) := by
      ext x
      simp [Pi.sub_apply]
    rw [heq]
    exact (u N₁).isLipschitz.sub h_sub_lip
  let g : PointedLipschitz M o E := ⟨lim, hlim_lip, hlim_o⟩
  refine ⟨g, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u n - g‖ ≤ ε / 2 :=
    (norm_le_iff (half_pos hε).le).mpr fun x y ↦ hdiff_bound hN n hn x y
  exact lt_of_le_of_lt hle (half_lt_self hε)

end NormAndBanachSpace

section DifferenceQuotientSupremum

variable {M : Type*} [MetricSpace M] {o : M} {E : Type*} [NormedAddCommGroup E]

/-- The set of difference quotients `‖f x - f y‖ / dist x y` over distinct pairs `x ≠ y` in `M`. -/
def quotientSet (f : PointedLipschitz M o E) : Set ℝ :=
  {r : ℝ | ∃ x y : M, x ≠ y ∧ r = ‖f x - f y‖ / dist x y}

/-- Explicit equational unfolding of `PointedLipschitz.quotientSet`. -/
lemma quotientSet_def (f : PointedLipschitz M o E) :
    quotientSet f = {r : ℝ | ∃ x y : M, x ≠ y ∧ r = ‖f x - f y‖ / dist x y} :=
  rfl

/-- Membership in `PointedLipschitz.quotientSet f` characterizes difference quotients over distinct
pairs of points. -/
@[simp, grind =]
lemma mem_quotientSet_iff {f : PointedLipschitz M o E} {r : ℝ} :
    r ∈ quotientSet f ↔ ∃ x y : M, x ≠ y ∧ r = ‖f x - f y‖ / dist x y :=
  Iff.rfl

/-- Every difference quotient of `f : PointedLipschitz M o E` is bounded above by `‖f‖`, ensuring
`sSup (quotientSet f)` is never evaluated on an unbounded set. -/
theorem bddAbove_quotientSet (f : PointedLipschitz M o E) : BddAbove (quotientSet f) := by
  refine ⟨‖f‖, ?_⟩
  rintro r ⟨x, y, hxy, rfl⟩
  exact (div_le_iff₀ (dist_pos.mpr hxy)).mpr (f.norm_sub_le x y)

/-- On a nontrivial metric space `M`, `quotientSet f` is nonempty. -/
theorem quotientSet_nonempty [Nontrivial M] (f : PointedLipschitz M o E) :
    (quotientSet f).Nonempty := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  exact ⟨‖f x - f y‖ / dist x y, x, y, hxy, rfl⟩

/-- Weaver's difference-quotient supremum formula: the optimal Lipschitz norm of any
`f : PointedLipschitz M o E` equals `sSup (quotientSet f)` (including on subsingleton domains,
where both sides equal `0`). -/
theorem norm_eq_sSup_quotientSet (f : PointedLipschitz M o E) :
    ‖f‖ = sSup (quotientSet f) := by
  by_cases hM : Nontrivial M
  · obtain ⟨x₀, y₀, hne₀⟩ := exists_pair_ne M
    have hmem₀ : ‖f x₀ - f y₀‖ / dist x₀ y₀ ∈ quotientSet f := ⟨x₀, y₀, hne₀, rfl⟩
    have hsSup_nonneg : 0 ≤ sSup (quotientSet f) :=
      (div_nonneg (norm_nonneg _) dist_nonneg).trans (le_csSup (bddAbove_quotientSet f) hmem₀)
    refine le_antisymm ?_ ?_
    · refine (norm_le_iff hsSup_nonneg).mpr fun x y ↦ ?_
      by_cases hxy : x = y
      · subst hxy
        simp
      · have hmem : ‖f x - f y‖ / dist x y ∈ quotientSet f := ⟨x, y, hxy, rfl⟩
        exact (div_le_iff₀ (dist_pos.mpr hxy)).mp (le_csSup (bddAbove_quotientSet f) hmem)
    · refine csSup_le ⟨_, hmem₀⟩ ?_
      rintro r ⟨x, y, hxy, rfl⟩
      exact (div_le_iff₀ (dist_pos.mpr hxy)).mpr (f.norm_sub_le x y)
  · rw [not_nontrivial_iff_subsingleton] at hM
    have hempty : quotientSet f = ∅ := by
      ext r
      simp only [mem_quotientSet_iff, mem_empty_iff_false, iff_false]
      rintro ⟨x, y, hxy, -⟩
      exact hxy (Subsingleton.elim x y)
    have hf0 : ‖f‖ = 0 := by
      refine le_antisymm ((norm_le_iff le_rfl).mpr fun x y ↦ ?_) (norm_nonneg f)
      rw [Subsingleton.elim x y]
      simp
    rw [hf0, hempty, Real.sSup_empty]

/-- Normed-domain difference-quotient supremum formula:
`‖f‖ = sup_{x ≠ y} ‖f x - f y‖ / ‖x - y‖` for `f : PointedLipschitz X 0 E`. -/
theorem norm_eq_sSup_norm_sub_div {X : Type*} [NormedAddCommGroup X]
    (f : PointedLipschitz X 0 E) :
    ‖f‖ = sSup {r : ℝ | ∃ x y : X, x ≠ y ∧ r = ‖f x - f y‖ / ‖x - y‖} := by
  rw [norm_eq_sSup_quotientSet, quotientSet_def]
  simp_rw [dist_eq_norm]

end DifferenceQuotientSupremum

section MorphismsAndRestrictions

/-- Identity map on a normed additive group as an element of `PointedLipschitz X 0 X`. -/
def id (X : Type*) [NormedAddCommGroup X] : PointedLipschitz X 0 X where
  toFun := _root_.id
  isLipschitz := by exact Metric.isLipschitz_id
  map_basepoint := by rfl

/-- Pointwise evaluation of `PointedLipschitz.id`. -/
@[simp, grind =]
lemma id_apply {X : Type*} [NormedAddCommGroup X] (x : X) :
    PointedLipschitz.id X x = x :=
  rfl

/-- On any normed additive commutative group, `‖PointedLipschitz.id X‖ ≤ 1`. -/
theorem norm_id_le_one (X : Type*) [NormedAddCommGroup X] :
    ‖PointedLipschitz.id X‖ ≤ 1 :=
  Metric.lipschitzSeminorm_id_le_one

/-- On a nontrivial normed additive commutative group, `‖PointedLipschitz.id X‖ = 1`. -/
@[simp]
theorem norm_id_eq_one (X : Type*) [NormedAddCommGroup X] [Nontrivial X] :
    ‖PointedLipschitz.id X‖ = 1 :=
  Metric.lipschitzSeminorm_id_eq_one

/-- Pointed subset inclusion `S → X` as an element of `PointedLipschitz S ⟨0, h0⟩ X`. -/
def subtypeVal {X : Type*} [NormedAddCommGroup X] {S : Set X} (h0 : (0 : X) ∈ S) :
    PointedLipschitz S ⟨0, h0⟩ X :=
  ofLipschitzWith Subtype.val (LipschitzWith.subtype_val S) rfl

/-- Pointwise evaluation of `PointedLipschitz.subtypeVal`. -/
@[simp, grind =]
lemma subtypeVal_apply {X : Type*} [NormedAddCommGroup X] {S : Set X} (h0 : (0 : X) ∈ S)
    (u : S) : subtypeVal h0 u = (u : X) :=
  rfl

/-- Subset inclusion `subtypeVal h0` has Lipschitz norm at most `1`. -/
theorem norm_subtypeVal_le_one {X : Type*} [NormedAddCommGroup X] {S : Set X}
    (h0 : (0 : X) ∈ S) : ‖subtypeVal h0‖ ≤ 1 := by
  rw [norm_def]
  exact (Metric.lipschitzSeminorm_le_coe (LipschitzWith.subtype_val S)).trans_eq NNReal.coe_one

/-- Pointed composition `g.comp A : PointedLipschitz M o E` of `g : PointedLipschitz X 0 E` with
`A : PointedLipschitz M o X`. -/
def comp {M : Type*} [MetricSpace M] {o : M} {X : Type*} [NormedAddCommGroup X]
    {E : Type*} [NormedAddCommGroup E]
    (g : PointedLipschitz X 0 E) (A : PointedLipschitz M o X) :
    PointedLipschitz M o E where
  toFun := g ∘ A
  isLipschitz := by exact g.isLipschitz.comp A.isLipschitz
  map_basepoint := by simp

/-- Explicit equational unfolding of `PointedLipschitz.comp`. -/
lemma comp_def {M : Type*} [MetricSpace M] {o : M} {X : Type*} [NormedAddCommGroup X]
    {E : Type*} [NormedAddCommGroup E]
    (g : PointedLipschitz X 0 E) (A : PointedLipschitz M o X) :
    g.comp A = ⟨g ∘ A, g.isLipschitz.comp A.isLipschitz, by simp⟩ :=
  rfl

/-- Pointwise evaluation of `PointedLipschitz.comp`. -/
@[simp, grind =]
lemma comp_apply {M : Type*} [MetricSpace M] {o : M} {X : Type*} [NormedAddCommGroup X]
    {E : Type*} [NormedAddCommGroup E]
    (g : PointedLipschitz X 0 E) (A : PointedLipschitz M o X) (x : M) :
    (g.comp A) x = g (A x) :=
  rfl

/-- Submultiplicativity of the pointed Lipschitz norm under composition:
`‖g.comp A‖ ≤ ‖g‖ * ‖A‖`. -/
theorem norm_comp_le {M : Type*} [MetricSpace M] {o : M} {X : Type*} [NormedAddCommGroup X]
    {E : Type*} [NormedAddCommGroup E]
    (g : PointedLipschitz X 0 E) (A : PointedLipschitz M o X) :
    ‖g.comp A‖ ≤ ‖g‖ * ‖A‖ :=
  Metric.lipschitzSeminorm_comp_le g.isLipschitz A.isLipschitz

/-- Restriction of a pointed Lipschitz map `f : PointedLipschitz X 0 E` to a subset `S : Set X`
containing `0`. -/
def restrictSubset {X : Type*} [NormedAddCommGroup X] {E : Type*} [NormedAddCommGroup E]
    {S : Set X} (h0 : (0 : X) ∈ S) (f : PointedLipschitz X 0 E) :
    PointedLipschitz S ⟨0, h0⟩ E where
  toFun u := f u.1
  isLipschitz := by exact f.isLipschitz.restrict S
  map_basepoint := by simp

/-- Explicit equational unfolding of `PointedLipschitz.restrictSubset`. -/
lemma restrictSubset_def {X : Type*} [NormedAddCommGroup X] {E : Type*} [NormedAddCommGroup E]
    {S : Set X} (h0 : (0 : X) ∈ S) (f : PointedLipschitz X 0 E) :
    f.restrictSubset h0 = ⟨fun u ↦ f u.1, f.isLipschitz.restrict S, by simp⟩ :=
  rfl

/-- Pointwise evaluation of `PointedLipschitz.restrictSubset`. -/
@[simp, grind =]
lemma restrictSubset_apply {X : Type*} [NormedAddCommGroup X] {E : Type*} [NormedAddCommGroup E]
    {S : Set X} (h0 : (0 : X) ∈ S) (f : PointedLipschitz X 0 E) (u : S) :
    (f.restrictSubset h0) u = f u.1 :=
  rfl

/-- Restricting `f : PointedLipschitz X 0 E` to a subset `S` containing `0` does not increase its
Lipschitz norm: `‖f.restrictSubset h0‖ ≤ ‖f‖`. -/
theorem norm_restrictSubset_le {X : Type*} [NormedAddCommGroup X] {E : Type*} [NormedAddCommGroup E]
    {S : Set X} (h0 : (0 : X) ∈ S) (f : PointedLipschitz X 0 E) :
    ‖f.restrictSubset h0‖ ≤ ‖f‖ :=
  Metric.lipschitzSeminorm_restrict_le f.isLipschitz S

/-- Canonical linear isometric equivalence between pointed Lipschitz maps on `Set.univ : Set X`
and pointed Lipschitz maps on `X`. -/
noncomputable def univEquiv {𝕜 : Type*} [NormedField 𝕜]
    {X : Type*} [NormedAddCommGroup X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    PointedLipschitz (Set.univ : Set X) ⟨0, Set.mem_univ 0⟩ E ≃ₗᵢ[𝕜] PointedLipschitz X 0 E where
  toFun f :=
    { toFun := fun x ↦ f ⟨x, Set.mem_univ x⟩
      isLipschitz := by
        obtain ⟨L, hL₀, hL⟩ := Metric.isLipschitz_iff_exists_real.mp f.isLipschitz
        exact Metric.isLipschitz_iff_exists_real.mpr ⟨L, hL₀, fun x y ↦
          (hL ⟨x, Set.mem_univ x⟩ ⟨y, Set.mem_univ y⟩).trans_eq (by rw [Subtype.dist_eq])⟩
      map_basepoint := by exact f.apply_basepoint }
  invFun := restrictSubset (Set.mem_univ 0)
  left_inv f := by ext u; rfl
  right_inv g := by ext x; rfl
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl
  norm_map' f := by
    let fX : PointedLipschitz X 0 E :=
      { toFun := fun x ↦ f ⟨x, Set.mem_univ x⟩
        isLipschitz := by
          obtain ⟨L, hL₀, hL⟩ := Metric.isLipschitz_iff_exists_real.mp f.isLipschitz
          exact Metric.isLipschitz_iff_exists_real.mpr ⟨L, hL₀, fun x y ↦
            (hL ⟨x, Set.mem_univ x⟩ ⟨y, Set.mem_univ y⟩).trans_eq (by rw [Subtype.dist_eq])⟩
        map_basepoint := by exact f.apply_basepoint }
    change ‖fX‖ = ‖f‖
    refine le_antisymm ?_ ?_
    · refine (norm_le_iff (norm_nonneg f)).mpr fun x y ↦ ?_
      change ‖f ⟨x, Set.mem_univ x⟩ - f ⟨y, Set.mem_univ y⟩‖ ≤ ‖f‖ * dist x y
      rw [← Subtype.dist_eq (x := ⟨x, Set.mem_univ x⟩) (y := ⟨y, Set.mem_univ y⟩)]
      exact f.norm_sub_le ⟨x, Set.mem_univ x⟩ ⟨y, Set.mem_univ y⟩
    · refine (norm_le_iff (norm_nonneg fX)).mpr fun u v ↦ ?_
      rw [Subtype.dist_eq]
      exact fX.norm_sub_le u.1 v.1

/-- Forward evaluation of `PointedLipschitz.univEquiv`. -/
@[simp, grind =]
lemma univEquiv_apply {𝕜 : Type*} [NormedField 𝕜]
    {X : Type*} [NormedAddCommGroup X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : PointedLipschitz (Set.univ : Set X) ⟨0, Set.mem_univ 0⟩ E) (x : X) :
    (univEquiv (𝕜 := 𝕜) f) x = f ⟨x, Set.mem_univ x⟩ :=
  rfl

/-- Inverse evaluation of `PointedLipschitz.univEquiv`. -/
@[simp, grind =]
lemma univEquiv_symm_apply {𝕜 : Type*} [NormedField 𝕜]
    {X : Type*} [NormedAddCommGroup X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (g : PointedLipschitz X 0 E) (u : (Set.univ : Set X)) :
    ((univEquiv (𝕜 := 𝕜)).symm g) u = g u.1 :=
  rfl

/-- Applying `univEquiv.symm` to `g` coincides with `g.restrictSubset (Set.mem_univ 0)`. -/
lemma univEquiv_symm_eq_restrictSubset {𝕜 : Type*} [NormedField 𝕜]
    {X : Type*} [NormedAddCommGroup X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (g : PointedLipschitz X 0 E) :
    (univEquiv (𝕜 := 𝕜)).symm g = g.restrictSubset (Set.mem_univ 0) :=
  rfl

end MorphismsAndRestrictions

end PointedLipschitz

section LinearEmbeddingAndWitnesses

/-- Linear isometric embedding of continuous linear operators `X →L[𝕜] E` into the pointed
Lipschitz space `PointedLipschitz X 0 E`: the Lipschitz norm of a continuous linear map coincides
with its operator norm. -/
noncomputable def ofContinuousLinearMap {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    (X →L[𝕜] E) →ₗᵢ[𝕜] PointedLipschitz X 0 E where
  toFun φ := PointedLipschitz.ofLipschitzWith φ φ.lipschitzWith (map_zero φ)
  map_add' φ ψ := by ext x; rfl
  map_smul' c φ := by ext x; rfl
  norm_map' φ := by
    let φL : PointedLipschitz X 0 E :=
      PointedLipschitz.ofLipschitzWith φ φ.lipschitzWith (map_zero φ)
    change ‖φL‖ = ‖φ‖
    refine le_antisymm ?_ ?_
    · refine (PointedLipschitz.norm_le_iff (norm_nonneg φ)).mpr fun x y ↦ ?_
      calc ‖φL x - φL y‖
        _ = ‖φ (x - y)‖ := by
          rw [PointedLipschitz.ofLipschitzWith_apply, PointedLipschitz.ofLipschitzWith_apply,
            ← map_sub]
        _ ≤ ‖φ‖ * ‖x - y‖ := φ.le_opNorm (x - y)
        _ = ‖φ‖ * dist x y := by rw [dist_eq_norm]
    · refine ContinuousLinearMap.opNorm_le_bound φ (norm_nonneg φL) fun x ↦ ?_
      exact φL.norm_apply_le_norm x

/-- Pointwise evaluation of `ofContinuousLinearMap`. -/
@[simp, grind =]
lemma ofContinuousLinearMap_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (φ : X →L[𝕜] E) (x : X) :
    ofContinuousLinearMap φ x = φ x :=
  rfl

/-- The pointed Lipschitz norm of `ofContinuousLinearMap φ` equals the operator norm `‖φ‖`. -/
theorem norm_ofContinuousLinearMap {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (φ : X →L[𝕜] E) :
    ‖ofContinuousLinearMap φ‖ = ‖φ‖ :=
  (ofContinuousLinearMap (𝕜 := 𝕜) (X := X) (E := E)).norm_map φ

/-- Canonical $\mathbb{C}$-linear isometric embedding $\mathcal{X}^* \hookrightarrow \mathcal{X}^\#$
of the continuous dual `StrongDual ℂ X` into Weaver's pointed Lipschitz dual `LipZeroDual X`. -/
noncomputable def dualToLipZero (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    StrongDual ℂ X →ₗᵢ[ℂ] LipZeroDual X :=
  ofContinuousLinearMap

/-- Explicit unfolding of `dualToLipZero`. -/
lemma dualToLipZero_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    dualToLipZero X = ofContinuousLinearMap :=
  rfl

/-- Pointwise evaluation of `dualToLipZero`. -/
@[simp, grind =]
lemma dualToLipZero_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (φ : StrongDual ℂ X) (x : X) :
    dualToLipZero X φ x = φ x :=
  rfl

/-- Concrete nonlinear pointed Lipschitz functional `x ↦ (‖x‖ : ℂ)` in `LipZeroDual X`. -/
noncomputable def normLipZeroDual (X : Type*) [NormedAddCommGroup X] : LipZeroDual X :=
  PointedLipschitz.ofLipschitzWith (fun x : X ↦ (‖x‖ : ℂ))
    (Complex.isometry_ofReal.lipschitzWith.comp lipschitzWith_one_norm)
    (by simp)

/-- Pointwise evaluation of `normLipZeroDual`. -/
@[simp, grind =]
lemma normLipZeroDual_apply {X : Type*} [NormedAddCommGroup X] (x : X) :
    normLipZeroDual X x = (‖x‖ : ℂ) :=
  rfl

/-- On any nontrivial normed additive commutative group `X`, the nonlinear functional
`normLipZeroDual X` has exact Lipschitz norm `1`. -/
@[simp]
theorem norm_normLipZeroDual_eq_one (X : Type*) [NormedAddCommGroup X] [Nontrivial X] :
    ‖normLipZeroDual X‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine (PointedLipschitz.norm_le_iff zero_le_one).mpr fun x y ↦ ?_
    calc ‖normLipZeroDual X x - normLipZeroDual X y‖
      _ = |‖x‖ - ‖y‖| := by
        rw [normLipZeroDual_apply, normLipZeroDual_apply, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
      _ ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
      _ = 1 * dist x y := by rw [one_mul, dist_eq_norm]
  · obtain ⟨v, hv⟩ := exists_ne (0 : X)
    have hvpos : 0 < dist v 0 := dist_pos.mpr hv
    have hf : Metric.IsLipschitz ((normLipZeroDual X : LipZeroDual X) : X → ℂ) :=
      (normLipZeroDual X).isLipschitz
    rw [PointedLipschitz.norm_def]
    refine Metric.le_lipschitzSeminorm_of_mul_dist_le hf hvpos ?_
    rw [one_mul, dist_zero_right, dist_eq_norm, normLipZeroDual_apply, normLipZeroDual_apply,
      norm_zero, Complex.ofReal_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_norm]

/-- On every nontrivial complex normed space `X`, `normLipZeroDual X` does not lie in the image of
`dualToLipZero X`, witnessing that $\mathcal{X}^* \subsetneq \mathcal{X}^\#$. -/
theorem normLipZeroDual_not_mem_range_dualToLipZero (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] :
    normLipZeroDual X ∉ Set.range (dualToLipZero X) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have h1 : dualToLipZero X φ v = (‖v‖ : ℂ) := by rw [hφ, normLipZeroDual_apply]
  have h2 : dualToLipZero X φ (-v) = (‖v‖ : ℂ) := by
    rw [hφ, normLipZeroDual_apply, norm_neg]
  rw [dualToLipZero_apply, map_neg, ← dualToLipZero_apply, h1] at h2
  have hzero : (‖v‖ : ℂ) = 0 := by
    have hadd : (‖v‖ : ℂ) + (‖v‖ : ℂ) = 0 := by
      calc (‖v‖ : ℂ) + (‖v‖ : ℂ)
        _ = -(‖v‖ : ℂ) + (‖v‖ : ℂ) := by rw [h2]
        _ = 0 := neg_add_cancel _
    have hmul : (2 : ℂ) * (‖v‖ : ℂ) = 0 := by rwa [← two_mul] at hadd
    exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero
  exact hv (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hzero))

end LinearEmbeddingAndWitnesses

section Uncertainties

section PrimalUncertainties

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {M : Set X} {h0M : (0 : X) ∈ M}

/-- The primal uncertainty $\Delta(A, x, f) = \|A x - f(A x) x\|$ of a pointed Lipschitz map
`A : PointedLipschitz M ⟨0, h0M⟩ X` at `x ∈ M` and `f : LipZeroDual X`. -/
noncomputable def primalUncertainty
    (A : PointedLipschitz M ⟨0, h0M⟩ X) {x : X} (hx : x ∈ M) (f : LipZeroDual X) : ℝ :=
  ‖A ⟨x, hx⟩ - f (A ⟨x, hx⟩) • x‖

/-- Explicit equational unfolding of `primalUncertainty`. -/
lemma primalUncertainty_def
    (A : PointedLipschitz M ⟨0, h0M⟩ X) {x : X} (hx : x ∈ M) (f : LipZeroDual X) :
    primalUncertainty A hx f = ‖A ⟨x, hx⟩ - f (A ⟨x, hx⟩) • x‖ :=
  rfl

/-- Nonnegativity of `primalUncertainty`. -/
theorem primalUncertainty_nonneg
    (A : PointedLipschitz M ⟨0, h0M⟩ X) {x : X} (hx : x ∈ M) (f : LipZeroDual X) :
    0 ≤ primalUncertainty A hx f :=
  norm_nonneg _

/-- Replacing `f` by `-f` in `primalUncertainty` flips the sign of `f (A ⟨x, hx⟩) • x`, giving
`‖A ⟨x, hx⟩ + f (A ⟨x, hx⟩) • x‖`. -/
theorem primalUncertainty_neg_functional
    (A : PointedLipschitz M ⟨0, h0M⟩ X) {x : X} (hx : x ∈ M) (f : LipZeroDual X) :
    primalUncertainty A hx (-f) = ‖A ⟨x, hx⟩ + f (A ⟨x, hx⟩) • x‖ := by
  simp [primalUncertainty_def, sub_neg_eq_add]

/-- Evaluating `primalUncertainty` at `-x ∈ M` rewrites subtraction against `-x` as addition. -/
theorem primalUncertainty_neg_point
    (A : PointedLipschitz M ⟨0, h0M⟩ X) {x : X} (hnegx : -x ∈ M) (f : LipZeroDual X) :
    primalUncertainty A hnegx f = ‖A ⟨-x, hnegx⟩ + f (A ⟨-x, hnegx⟩) • x‖ := by
  simp [primalUncertainty_def, smul_neg, sub_neg_eq_add]

end PrimalUncertainties

section DualUncertainties

variable {X : Type*} [NormedAddCommGroup X] {M : Set X} {h0M : (0 : X) ∈ M}

/-- The pointed Lipschitz deviation functional $u \mapsto f(A u) - f(A x) f(u)$ on `M`, whose
Lipschitz norm defines the dual uncertainty $\nabla(f, A, x)$. -/
noncomputable def dualDeviation
    (f : LipZeroDual X) (A : PointedLipschitz M ⟨0, h0M⟩ X) {x : X} (hx : x ∈ M) :
    PointedLipschitz M ⟨0, h0M⟩ ℂ :=
  f.comp A - f (A ⟨x, hx⟩) • f.restrictSubset h0M

/-- Explicit equational unfolding of `dualDeviation`. -/
lemma dualDeviation_def
    (f : LipZeroDual X) (A : PointedLipschitz M ⟨0, h0M⟩ X) {x : X} (hx : x ∈ M) :
    dualDeviation f A hx = f.comp A - f (A ⟨x, hx⟩) • f.restrictSubset h0M :=
  rfl

/-- Pointwise evaluation of `dualDeviation` at `u : M`. -/
@[simp, grind =]
lemma dualDeviation_apply
    (f : LipZeroDual X) (A : PointedLipschitz M ⟨0, h0M⟩ X) {x : X} (hx : x ∈ M) (u : M) :
    dualDeviation f A hx u = f (A u) - f (A ⟨x, hx⟩) * f u.1 := by
  simp [dualDeviation_def]

/-- The dual uncertainty $\nabla(f, A, x) = \|f \circ A - f(A x) f|_M\|_{\mathrm{Lip}_0}$ of a
pointed Lipschitz map `A : PointedLipschitz M ⟨0, h0M⟩ X` at `x ∈ M` and `f : LipZeroDual X`. -/
noncomputable def dualUncertainty
    (f : LipZeroDual X) (A : PointedLipschitz M ⟨0, h0M⟩ X) {x : X} (hx : x ∈ M) : ℝ :=
  ‖dualDeviation f A hx‖

/-- Explicit equational unfolding of `dualUncertainty`. -/
lemma dualUncertainty_def
    (f : LipZeroDual X) (A : PointedLipschitz M ⟨0, h0M⟩ X) {x : X} (hx : x ∈ M) :
    dualUncertainty f A hx = ‖dualDeviation f A hx‖ :=
  rfl

/-- Nonnegativity of `dualUncertainty`. -/
theorem dualUncertainty_nonneg
    (f : LipZeroDual X) (A : PointedLipschitz M ⟨0, h0M⟩ X) {x : X} (hx : x ∈ M) :
    0 ≤ dualUncertainty f A hx :=
  norm_nonneg _

/-- Fundamental evaluation bound for `dualUncertainty`: for every `u ∈ M`,
`‖f (A u) - f (A ⟨x, hx⟩) * f u.1‖ ≤ dualUncertainty f A hx * ‖(u : X)‖`. -/
theorem norm_dualDeviation_apply_le
    (f : LipZeroDual X) (A : PointedLipschitz M ⟨0, h0M⟩ X) {x : X} (hx : x ∈ M) (u : M) :
    ‖f (A u) - f (A ⟨x, hx⟩) * f u.1‖ ≤ dualUncertainty f A hx * ‖(u : X)‖ := by
  rw [dualUncertainty_def, ← dualDeviation_apply f A hx u]
  exact PointedLipschitz.norm_subtype_apply_le_norm (dualDeviation f A hx) u

end DualUncertainties

section GlobalPrimalUncertainties

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Global-domain primal uncertainty $\Delta(A, x, f) = \|A x - f(A x) x\|$ for a pointed Lipschitz
self-map `A : PointedLipschitz X 0 X`. -/
noncomputable def globalPrimalUncertainty
    (A : PointedLipschitz X 0 X) (x : X) (f : LipZeroDual X) : ℝ :=
  ‖A x - f (A x) • x‖

/-- Explicit equational unfolding of `globalPrimalUncertainty`. -/
lemma globalPrimalUncertainty_def
    (A : PointedLipschitz X 0 X) (x : X) (f : LipZeroDual X) :
    globalPrimalUncertainty A x f = ‖A x - f (A x) • x‖ :=
  rfl

/-- Nonnegativity of `globalPrimalUncertainty`. -/
theorem globalPrimalUncertainty_nonneg
    (A : PointedLipschitz X 0 X) (x : X) (f : LipZeroDual X) :
    0 ≤ globalPrimalUncertainty A x f :=
  norm_nonneg _

/-- Replacing `f` by `-f` in `globalPrimalUncertainty` gives `‖A x + f (A x) • x‖`. -/
theorem globalPrimalUncertainty_neg_functional
    (A : PointedLipschitz X 0 X) (x : X) (f : LipZeroDual X) :
    globalPrimalUncertainty A x (-f) = ‖A x + f (A x) • x‖ := by
  simp [globalPrimalUncertainty_def, sub_neg_eq_add]

/-- Bridge lemma identifying `primalUncertainty` on `Set.univ` (via `PointedLipschitz.univEquiv`)
with `globalPrimalUncertainty`. -/
@[simp]
theorem primalUncertainty_univ_eq {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X]
    (A : PointedLipschitz X 0 X) (x : X) (f : LipZeroDual X) :
    primalUncertainty ((PointedLipschitz.univEquiv (𝕜 := 𝕜)).symm A) (Set.mem_univ x) f =
      globalPrimalUncertainty A x f :=
  rfl

/-- Bridge lemma identifying `primalUncertainty` of `A.restrictSubset (Set.mem_univ 0)` on
`Set.univ` with `globalPrimalUncertainty`. -/
@[simp]
theorem primalUncertainty_restrictSubset_univ_eq
    (A : PointedLipschitz X 0 X) (x : X) (f : LipZeroDual X) :
    primalUncertainty (A.restrictSubset (Set.mem_univ 0)) (Set.mem_univ x) f =
      globalPrimalUncertainty A x f :=
  rfl

end GlobalPrimalUncertainties

section GlobalDualUncertainties

variable {X : Type*} [NormedAddCommGroup X]

/-- Global-domain dual uncertainty $\nabla(f, A, x) = \|f \circ A - f(A x) f\|_{\mathrm{Lip}_0}$
for a pointed Lipschitz self-map `A : PointedLipschitz X 0 X`. -/
noncomputable def globalDualUncertainty
    (f : LipZeroDual X) (A : PointedLipschitz X 0 X) (x : X) : ℝ :=
  ‖f.comp A - f (A x) • f‖

/-- Explicit equational unfolding of `globalDualUncertainty`. -/
lemma globalDualUncertainty_def
    (f : LipZeroDual X) (A : PointedLipschitz X 0 X) (x : X) :
    globalDualUncertainty f A x = ‖f.comp A - f (A x) • f‖ :=
  rfl

/-- Nonnegativity of `globalDualUncertainty`. -/
theorem globalDualUncertainty_nonneg
    (f : LipZeroDual X) (A : PointedLipschitz X 0 X) (x : X) :
    0 ≤ globalDualUncertainty f A x :=
  norm_nonneg _

/-- Pointwise evaluation bound for `globalDualUncertainty`: for every `u : X`,
`‖f (A u) - f (A x) * f u‖ ≤ globalDualUncertainty f A x * ‖u‖`. -/
theorem norm_globalDual_apply_le
    (f : LipZeroDual X) (A : PointedLipschitz X 0 X) (x u : X) :
    ‖f (A u) - f (A x) * f u‖ ≤ globalDualUncertainty f A x * ‖u‖ := by
  have h := (f.comp A - f (A x) • f).norm_apply_le_norm u
  rw [PointedLipschitz.sub_apply, PointedLipschitz.comp_apply, PointedLipschitz.smul_apply,
    smul_eq_mul, ← globalDualUncertainty_def] at h
  exact h

/-- Bridge lemma identifying `dualUncertainty` on `Set.univ` via `restrictSubset` with
`globalDualUncertainty`. -/
@[simp]
theorem dualUncertainty_restrictSubset_univ_eq
    (f : LipZeroDual X) (A : PointedLipschitz X 0 X) (x : X) :
    dualUncertainty f (A.restrictSubset (Set.mem_univ 0)) (Set.mem_univ x) =
      globalDualUncertainty f A x := by
  rw [dualUncertainty_def, globalDualUncertainty_def,
    ← (PointedLipschitz.univEquiv (𝕜 := ℂ)).norm_map
      (dualDeviation f (A.restrictSubset (Set.mem_univ 0)) (Set.mem_univ x))]
  rfl

/-- Bridge lemma identifying `dualUncertainty` on `Set.univ` (via `PointedLipschitz.univEquiv`)
with `globalDualUncertainty`. -/
@[simp]
theorem dualUncertainty_univ_eq {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X]
    (f : LipZeroDual X) (A : PointedLipschitz X 0 X) (x : X) :
    dualUncertainty f ((PointedLipschitz.univEquiv (𝕜 := 𝕜)).symm A) (Set.mem_univ x) =
      globalDualUncertainty f A x :=
  dualUncertainty_restrictSubset_univ_eq f A x

end GlobalDualUncertainties

end Uncertainties

end Papers.arxiv_2403_17946
