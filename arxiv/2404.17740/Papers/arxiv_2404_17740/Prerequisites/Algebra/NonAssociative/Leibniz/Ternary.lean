module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Ye. Minaiev, O. O. Pypka, "On some
   relationships between the centers and the derived ideal in Leibniz 3-algebras",
   arXiv:2404.17740, https://arxiv.org/abs/2404.17740. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.NambuPoisson.Lie3
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Left Leibniz $3$-Rings and Left Leibniz $3$-Algebras

This module develops the foundational theory of left Leibniz $3$-rings and left Leibniz
$3$-algebras over commutative semirings and commutative rings, extending the ternary bracket
infrastructure of `PaperLib.Algebra.Lie.NambuPoisson.Lie3`:

1. **Core typeclasses and Filippov $3$-Lie bridges**: `IsLeftLeibniz3Ring`,
   `IsLeftLeibniz3Algebra`, triadditive and $R$-trilinear bracket calculus, the canonical
   $\mathbb{Z}$-algebra instance `LeftLeibniz3Ring.instIsLeftLeibniz3AlgebraInt`, bridges
   `IsLie3Ring.toIsLeftLeibniz3Ring` and `IsLie3Algebra.toIsLeftLeibniz3Algebra` from Filippov
   $3$-Lie structures, and the characteristic-away-from-$2$ equivalence between $S_3$-antisymmetry
   and alternating ternary brackets (`isLie3Ring_of_skew`).
2. **Derivations and inner left multiplication operators**: `LeftLeibniz3Derivation`,
   `LeftLeibniz3Algebra.leftMul`, and `LeftLeibniz3Algebra.leftMulDeriv` showing that
   $x \mapsto \llbracket a, b, x \rrbracket$ is a derivation.
3. **One-sided ideals, three-sided ideals, and quotients**: `IsLeftIdeal3`, `IsMiddleIdeal3`,
   `IsRightIdeal3`, bundled `LeftLeibniz3Ideal` with `PaperLib.Lie3Subalgebra` and
   `PaperLib.Lie3Ideal` bridges, and the quotient algebra `LeftLeibniz3Ideal.Quotient` (`L ⧸ I`).
4. **Annihilators, centers, derived ideal, and a $2$-dimensional non-Lie witness**:
   subset and ideal annihilators `LeftLeibniz3Algebra.leftAnnihilator`, `middleAnnihilator`,
   `rightAnnihilator`, `annihilator`, the centers `leftCenter`, `middleCenter`, `rightCenter`,
   `lmCenter`, and `center`, the derived ideal `derivedIdeal`, and the concrete $2$-dimensional
   witness `LeftLeibniz3Witness` separating the $lm$-center and right center and showing
   `rightCenter` need not be a three-sided ideal.

## Main declarations

* `IsLeftLeibniz3Ring`, `IsLeftLeibniz3Algebra`: core left Leibniz $3$-ring and $3$-algebra
  typeclasses on `PaperLib.TernaryBracket`.
* `IsLie3Ring.toIsLeftLeibniz3Ring`, `IsLie3Algebra.toIsLeftLeibniz3Algebra`,
  `isLie3Ring_of_skew`: bridges with Filippov $3$-Lie rings and algebras.
* `LeftLeibniz3Derivation`, `LeftLeibniz3Algebra.leftMul`, `LeftLeibniz3Algebra.leftMulDeriv`:
  ternary derivations and inner left multiplication derivations.
* `IsLeftIdeal3`, `IsMiddleIdeal3`, `IsRightIdeal3`, `LeftLeibniz3Ideal`,
  `LeftLeibniz3Ideal.Quotient`: one-sided ideals, three-sided ideals, and quotient algebras.
* `LeftLeibniz3Algebra.leftAnnihilator`, `LeftLeibniz3Algebra.middleAnnihilator`,
  `LeftLeibniz3Algebra.rightAnnihilator`, `LeftLeibniz3Algebra.annihilator`: annihilator
  subalgebras of an ideal inside a subalgebra.
* `LeftLeibniz3Algebra.leftCenter`, `LeftLeibniz3Algebra.middleCenter`,
  `LeftLeibniz3Algebra.rightCenter`, `LeftLeibniz3Algebra.lmCenter`,
  `LeftLeibniz3Algebra.center`, `LeftLeibniz3Algebra.derivedIdeal`, `LeftLeibniz3Witness`:
  centers, derived ideal, and $2$-dimensional non-Lie witness.
-/

@[expose] public section

open PaperLib
open scoped PaperLib.TernaryBracket

/-! ### 1. Core Typeclasses and Filippov $3$-Lie Bridges -/

/-- A left Leibniz $3$-ring is an additive commutative group `L` equipped with a triadditive
ternary bracket satisfying the left Leibniz $3$-identity
`⁅x, y, ⁅a, b, c⁆⁆ = ⁅⁅x, y, a⁆, b, c⁆ + ⁅a, ⁅x, y, b⁆, c⁆ + ⁅a, b, ⁅x, y, c⁆⁆`. -/
class IsLeftLeibniz3Ring (L : Type*) [AddCommGroup L] [TernaryBracket L] : Prop where
  /-- Additivity of the ternary bracket in the first argument. -/
  protected add_lie3 : ∀ a₁ a₂ b c : L, ⁅a₁ + a₂, b, c⁆ = ⁅a₁, b, c⁆ + ⁅a₂, b, c⁆
  /-- Additivity of the ternary bracket in the middle argument. -/
  protected lie3_add_mid : ∀ a b₁ b₂ c : L, ⁅a, b₁ + b₂, c⁆ = ⁅a, b₁, c⁆ + ⁅a, b₂, c⁆
  /-- Additivity of the ternary bracket in the third argument. -/
  protected lie3_add : ∀ a b c₁ c₂ : L, ⁅a, b, c₁ + c₂⁆ = ⁅a, b, c₁⁆ + ⁅a, b, c₂⁆
  /-- Left multiplication `⁅x, y, ·⁆` acts as a derivation of the ternary bracket. -/
  protected leibniz_lie3 : ∀ x y a b c : L,
    ⁅x, y, ⁅a, b, c⁆⁆ = ⁅⁅x, y, a⁆, b, c⁆ + ⁅a, ⁅x, y, b⁆, c⁆ + ⁅a, b, ⁅x, y, c⁆⁆

/-- A left Leibniz $3$-algebra over a commutative semiring `R` is an `R`-module `L` carrying a
left Leibniz $3$-ring structure whose ternary bracket is `R`-trilinear. -/
class IsLeftLeibniz3Algebra (R : Type*) (L : Type*) [CommSemiring R] [AddCommGroup L]
    [Module R L] [TernaryBracket L] : Prop extends IsLeftLeibniz3Ring L where
  /-- Compatibility of the ternary bracket with scalar multiplication in the first argument. -/
  protected smul_lie3 : ∀ (r : R) (a b c : L), ⁅r • a, b, c⁆ = r • ⁅a, b, c⁆
  /-- Compatibility of the ternary bracket with scalar multiplication in the middle argument. -/
  protected lie3_smul_mid : ∀ (r : R) (a b c : L), ⁅a, r • b, c⁆ = r • ⁅a, b, c⁆
  /-- Compatibility of the ternary bracket with scalar multiplication in the third argument. -/
  protected lie3_smul : ∀ (r : R) (a b c : L), ⁅a, b, r • c⁆ = r • ⁅a, b, c⁆

namespace LeftLeibniz3Ring

section Calculus

variable {L : Type*} [AddCommGroup L] [TernaryBracket L] [IsLeftLeibniz3Ring L]

@[simp, grind =] theorem add_lie3 (a₁ a₂ b c : L) : ⁅a₁ + a₂, b, c⁆ = ⁅a₁, b, c⁆ + ⁅a₂, b, c⁆ :=
  IsLeftLeibniz3Ring.add_lie3 a₁ a₂ b c

@[simp, grind =] theorem lie3_add_mid (a b₁ b₂ c : L) :
    ⁅a, b₁ + b₂, c⁆ = ⁅a, b₁, c⁆ + ⁅a, b₂, c⁆ :=
  IsLeftLeibniz3Ring.lie3_add_mid a b₁ b₂ c

@[simp, grind =] theorem lie3_add (a b c₁ c₂ : L) : ⁅a, b, c₁ + c₂⁆ = ⁅a, b, c₁⁆ + ⁅a, b, c₂⁆ :=
  IsLeftLeibniz3Ring.lie3_add a b c₁ c₂

/-- The left Leibniz $3$-identity. -/
theorem leibniz_lie3 (x y a b c : L) :
    ⁅x, y, ⁅a, b, c⁆⁆ = ⁅⁅x, y, a⁆, b, c⁆ + ⁅a, ⁅x, y, b⁆, c⁆ + ⁅a, b, ⁅x, y, c⁆⁆ :=
  IsLeftLeibniz3Ring.leibniz_lie3 x y a b c

@[simp, grind =] theorem zero_lie3 (b c : L) : ⁅(0 : L), b, c⁆ = 0 :=
  add_left_cancel (by rw [← add_lie3, zero_add, add_zero])

@[simp, grind =] theorem lie3_zero_mid (a c : L) : ⁅a, (0 : L), c⁆ = 0 :=
  add_left_cancel (by rw [← lie3_add_mid, zero_add, add_zero])

@[simp, grind =] theorem lie3_zero (a b : L) : ⁅a, b, (0 : L)⁆ = 0 :=
  add_left_cancel (by rw [← lie3_add, zero_add, add_zero])

@[simp, grind =] theorem neg_lie3 (a b c : L) : ⁅-a, b, c⁆ = -⁅a, b, c⁆ :=
  eq_neg_of_add_eq_zero_left (by rw [← add_lie3, neg_add_cancel, zero_lie3])

@[simp, grind =] theorem lie3_neg_mid (a b c : L) : ⁅a, -b, c⁆ = -⁅a, b, c⁆ :=
  eq_neg_of_add_eq_zero_left (by rw [← lie3_add_mid, neg_add_cancel, lie3_zero_mid])

@[simp, grind =] theorem lie3_neg (a b c : L) : ⁅a, b, -c⁆ = -⁅a, b, c⁆ :=
  eq_neg_of_add_eq_zero_left (by rw [← lie3_add, neg_add_cancel, lie3_zero])

@[simp, grind =] theorem sub_lie3 (a₁ a₂ b c : L) : ⁅a₁ - a₂, b, c⁆ = ⁅a₁, b, c⁆ - ⁅a₂, b, c⁆ := by
  rw [sub_eq_add_neg, add_lie3, neg_lie3, ← sub_eq_add_neg]

@[simp, grind =] theorem lie3_sub_mid (a b₁ b₂ c : L) :
    ⁅a, b₁ - b₂, c⁆ = ⁅a, b₁, c⁆ - ⁅a, b₂, c⁆ := by
  rw [sub_eq_add_neg, lie3_add_mid, lie3_neg_mid, ← sub_eq_add_neg]

@[simp, grind =] theorem lie3_sub (a b c₁ c₂ : L) : ⁅a, b, c₁ - c₂⁆ = ⁅a, b, c₁⁆ - ⁅a, b, c₂⁆ := by
  rw [sub_eq_add_neg, lie3_add, lie3_neg, ← sub_eq_add_neg]

@[simp, grind =] theorem nsmul_lie3 (n : ℕ) (a b c : L) : ⁅n • a, b, c⁆ = n • ⁅a, b, c⁆ :=
  map_nsmul (AddMonoidHom.mk' (fun x ↦ ⁅x, b, c⁆) fun x y ↦ add_lie3 x y b c) n a

@[simp, grind =] theorem lie3_nsmul_mid (n : ℕ) (a b c : L) : ⁅a, n • b, c⁆ = n • ⁅a, b, c⁆ :=
  map_nsmul (AddMonoidHom.mk' (fun x ↦ ⁅a, x, c⁆) fun x y ↦ lie3_add_mid a x y c) n b

@[simp, grind =] theorem lie3_nsmul (n : ℕ) (a b c : L) : ⁅a, b, n • c⁆ = n • ⁅a, b, c⁆ :=
  map_nsmul (AddMonoidHom.mk' (fun x ↦ ⁅a, b, x⁆) fun x y ↦ lie3_add a b x y) n c

/-- Integer scalar multiplication pulls out of the first argument of a left Leibniz $3$-bracket. -/
theorem zsmul_lie3 (n : ℤ) (a b c : L) : ⁅n • a, b, c⁆ = n • ⁅a, b, c⁆ :=
  map_zsmul (AddMonoidHom.mk' (fun x ↦ ⁅x, b, c⁆) fun x y ↦ add_lie3 x y b c) n a

/-- Integer scalar multiplication pulls out of the middle argument of a left Leibniz $3$-bracket. -/
theorem lie3_zsmul_mid (n : ℤ) (a b c : L) : ⁅a, n • b, c⁆ = n • ⁅a, b, c⁆ :=
  map_zsmul (AddMonoidHom.mk' (fun x ↦ ⁅a, x, c⁆) fun x y ↦ lie3_add_mid a x y c) n b

/-- Integer scalar multiplication pulls out of the third argument of a left Leibniz $3$-bracket. -/
theorem lie3_zsmul (n : ℤ) (a b c : L) : ⁅a, b, n • c⁆ = n • ⁅a, b, c⁆ :=
  map_zsmul (AddMonoidHom.mk' (fun x ↦ ⁅a, b, x⁆) fun x y ↦ lie3_add a b x y) n c

/-- Finite sums distribute through the first argument of a left Leibniz $3$-bracket. -/
theorem sum_lie3 {ι : Type*} (s : Finset ι) (f : ι → L) (b c : L) :
    ⁅∑ i ∈ s, f i, b, c⁆ = ∑ i ∈ s, ⁅f i, b, c⁆ :=
  map_sum (AddMonoidHom.mk' (fun x ↦ ⁅x, b, c⁆) fun x y ↦ add_lie3 x y b c) f s

/-- Finite sums distribute through the middle argument of a left Leibniz $3$-bracket. -/
theorem lie3_sum_mid {ι : Type*} (s : Finset ι) (f : ι → L) (a c : L) :
    ⁅a, ∑ i ∈ s, f i, c⁆ = ∑ i ∈ s, ⁅a, f i, c⁆ :=
  map_sum (AddMonoidHom.mk' (fun x ↦ ⁅a, x, c⁆) fun x y ↦ lie3_add_mid a x y c) f s

/-- Finite sums distribute through the third argument of a left Leibniz $3$-bracket. -/
theorem lie3_sum {ι : Type*} (s : Finset ι) (f : ι → L) (a b : L) :
    ⁅a, b, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅a, b, f i⁆ :=
  map_sum (AddMonoidHom.mk' (fun x ↦ ⁅a, b, x⁆) fun x y ↦ lie3_add a b x y) f s

/-- Every left Leibniz $3$-ring is canonically a left Leibniz $3$-algebra over `ℤ`. -/
instance instIsLeftLeibniz3AlgebraInt : IsLeftLeibniz3Algebra ℤ L where
  smul_lie3 := zsmul_lie3
  lie3_smul_mid := lie3_zsmul_mid
  lie3_smul := lie3_zsmul

end Calculus

end LeftLeibniz3Ring

namespace LeftLeibniz3Algebra

section Calculus

variable {R L : Type*} [CommSemiring R] [AddCommGroup L] [Module R L]
  [TernaryBracket L] [IsLeftLeibniz3Algebra R L]

@[simp, grind =] theorem smul_lie3 (r : R) (a b c : L) : ⁅r • a, b, c⁆ = r • ⁅a, b, c⁆ :=
  IsLeftLeibniz3Algebra.smul_lie3 r a b c

@[simp, grind =] theorem lie3_smul_mid (r : R) (a b c : L) : ⁅a, r • b, c⁆ = r • ⁅a, b, c⁆ :=
  IsLeftLeibniz3Algebra.lie3_smul_mid r a b c

@[simp, grind =] theorem lie3_smul (r : R) (a b c : L) : ⁅a, b, r • c⁆ = r • ⁅a, b, c⁆ :=
  IsLeftLeibniz3Algebra.lie3_smul r a b c

end Calculus

end LeftLeibniz3Algebra

/-- Every Filippov $3$-Lie ring is a left Leibniz $3$-ring. -/
instance IsLie3Ring.toIsLeftLeibniz3Ring {L : Type*} [AddCommGroup L] [TernaryBracket L]
    [IsLie3Ring L] : IsLeftLeibniz3Ring L where
  add_lie3 := PaperLib.add_lie3
  lie3_add_mid := PaperLib.lie3_add_mid
  lie3_add := PaperLib.lie3_add
  leibniz_lie3 x y a b c := by
    rw [lie3_cyclic ⁅a, b, c⁆ x y, filippov_lie3, ← lie3_cyclic a x y, ← lie3_cyclic b x y,
      ← lie3_cyclic c x y]

/-- Every Filippov $3$-Lie algebra is a left Leibniz $3$-algebra. -/
instance IsLie3Algebra.toIsLeftLeibniz3Algebra {R L : Type*} [CommSemiring R] [AddCommGroup L]
    [Module R L] [TernaryBracket L] [IsLie3Algebra R L] : IsLeftLeibniz3Algebra R L where
  smul_lie3 := PaperLib.smul_lie3
  lie3_smul_mid := PaperLib.lie3_smul_mid
  lie3_smul := PaperLib.lie3_smul

/-- Over an additive group without $2$-torsion (`∀ z : L, 2 • z = 0 → z = 0`), a triadditive
$S_3$-antisymmetric ternary bracket satisfying the left Leibniz $3$-identity defines a Filippov
$3$-Lie ring (`PaperLib.IsLie3Ring L`). -/
theorem isLie3Ring_of_skew {L : Type*} [AddCommGroup L] [TernaryBracket L]
    [IsLeftLeibniz3Ring L] (h2 : ∀ z : L, 2 • z = 0 → z = 0)
    (hskew : ∀ (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → L),
      ⁅v (σ 0), v (σ 1), v (σ 2)⁆ = Equiv.Perm.sign σ • ⁅v 0, v 1, v 2⁆) :
    IsLie3Ring L where
  add_lie3 := LeftLeibniz3Ring.add_lie3
  lie3_add_mid := LeftLeibniz3Ring.lie3_add_mid
  lie3_add := LeftLeibniz3Ring.lie3_add
  lie3_self_left_mid a c := by
    apply h2
    have h := hskew (Equiv.swap 0 1) ![a, a, c]
    have hl : ⁅(![a, a, c] : Fin 3 → L) ((Equiv.swap (0 : Fin 3) 1) 0),
        (![a, a, c] : Fin 3 → L) ((Equiv.swap (0 : Fin 3) 1) 1),
        (![a, a, c] : Fin 3 → L) ((Equiv.swap (0 : Fin 3) 1) 2)⁆ = ⁅a, a, c⁆ := rfl
    have hr0 : (![a, a, c] : Fin 3 → L) 0 = a := rfl
    have hr1 : (![a, a, c] : Fin 3 → L) 1 = a := rfl
    have hr2 : (![a, a, c] : Fin 3 → L) 2 = c := rfl
    have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
      Equiv.Perm.sign_swap (by decide)
    have hneg : ((-1 : ℤˣ) : ℤ) = -1 := rfl
    rw [hl, hr0, hr1, hr2, hs, Units.smul_def, hneg, neg_smul, one_smul] at h
    rw [two_nsmul, eq_neg_iff_add_eq_zero.mp h]
  lie3_self_left_right a b := by
    apply h2
    have h := hskew (Equiv.swap 0 2) ![a, b, a]
    have hl : ⁅(![a, b, a] : Fin 3 → L) ((Equiv.swap (0 : Fin 3) 2) 0),
        (![a, b, a] : Fin 3 → L) ((Equiv.swap (0 : Fin 3) 2) 1),
        (![a, b, a] : Fin 3 → L) ((Equiv.swap (0 : Fin 3) 2) 2)⁆ = ⁅a, b, a⁆ := rfl
    have hr0 : (![a, b, a] : Fin 3 → L) 0 = a := rfl
    have hr1 : (![a, b, a] : Fin 3 → L) 1 = b := rfl
    have hr2 : (![a, b, a] : Fin 3 → L) 2 = a := rfl
    have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 :=
      Equiv.Perm.sign_swap (by decide)
    have hneg : ((-1 : ℤˣ) : ℤ) = -1 := rfl
    rw [hl, hr0, hr1, hr2, hs, Units.smul_def, hneg, neg_smul, one_smul] at h
    rw [two_nsmul, eq_neg_iff_add_eq_zero.mp h]
  lie3_self_mid_right a b := by
    apply h2
    have h := hskew (Equiv.swap 1 2) ![a, b, b]
    have hl : ⁅(![a, b, b] : Fin 3 → L) ((Equiv.swap (1 : Fin 3) 2) 0),
        (![a, b, b] : Fin 3 → L) ((Equiv.swap (1 : Fin 3) 2) 1),
        (![a, b, b] : Fin 3 → L) ((Equiv.swap (1 : Fin 3) 2) 2)⁆ = ⁅a, b, b⁆ := rfl
    have hr0 : (![a, b, b] : Fin 3 → L) 0 = a := rfl
    have hr1 : (![a, b, b] : Fin 3 → L) 1 = b := rfl
    have hr2 : (![a, b, b] : Fin 3 → L) 2 = b := rfl
    have hs : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 :=
      Equiv.Perm.sign_swap (by decide)
    have hneg : ((-1 : ℤˣ) : ℤ) = -1 := rfl
    rw [hl, hr0, hr1, hr2, hs, Units.smul_def, hneg, neg_smul, one_smul] at h
    rw [two_nsmul, eq_neg_iff_add_eq_zero.mp h]
  filippov_lie3 a₁ a₂ a₃ b c := by
    have cyc : ∀ u v w : L, ⁅v, w, u⁆ = ⁅u, v, w⁆ := fun u v w ↦ by
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
      have h0 : σ 0 = 1 := by decide
      have h1 : σ 1 = 2 := by decide
      have h2' : σ 2 = 0 := by decide
      have hs : Equiv.Perm.sign σ = 1 := by decide
      have h := hskew σ ![u, v, w]
      simpa [h0, h1, h2', hs] using h
    rw [← cyc ⁅a₁, a₂, a₃⁆ b c, LeftLeibniz3Ring.leibniz_lie3, cyc a₁ b c, cyc a₂ b c, cyc a₃ b c]

/-! ### 2. Derivations and Inner Left Multiplication Operators -/

/-- A derivation of an `R`-module `L` equipped with a ternary bracket is an `R`-linear
endomorphism `f : L →ₗ[R] L` satisfying
`f ⁅a, b, c⁆ = ⁅f a, b, c⁆ + ⁅a, f b, c⁆ + ⁅a, b, f c⁆` for all `a, b, c : L`. -/
structure LeftLeibniz3Derivation (R : Type*) (L : Type*) [CommSemiring R] [AddCommGroup L]
    [Module R L] [TernaryBracket L] extends L →ₗ[R] L where
  /-- The ternary Leibniz derivation rule. -/
  map_lie3' : ∀ a b c : L, toFun ⁅a, b, c⁆ = ⁅toFun a, b, c⁆ + ⁅a, toFun b, c⁆ + ⁅a, b, toFun c⁆

namespace LeftLeibniz3Derivation

section Basic

variable {R L : Type*} [CommSemiring R] [AddCommGroup L] [Module R L] [TernaryBracket L]

instance instFunLike : FunLike (LeftLeibniz3Derivation R L) L L where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨⟨⟨_, _⟩, _⟩, _⟩
    rcases g with ⟨⟨⟨_, _⟩, _⟩, _⟩
    congr

instance instLinearMapClass : LinearMapClass (LeftLeibniz3Derivation R L) R L L where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

@[ext] theorem ext {f g : LeftLeibniz3Derivation R L} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of a derivation on a ternary bracket. -/
@[simp, grind =] theorem map_lie3 (f : LeftLeibniz3Derivation R L) (a b c : L) :
    f ⁅a, b, c⁆ = ⁅f a, b, c⁆ + ⁅a, f b, c⁆ + ⁅a, b, f c⁆ :=
  f.map_lie3' a b c

end Basic

end LeftLeibniz3Derivation

namespace LeftLeibniz3Algebra

section LeftMul

variable (R : Type*) {L : Type*} [CommSemiring R] [AddCommGroup L] [Module R L]
  [TernaryBracket L] [IsLeftLeibniz3Algebra R L]

/-- The inner left multiplication `R`-linear endomorphism `l_{a,b}(x) = ⁅a, b, x⁆`. -/
def leftMul (a b : L) : L →ₗ[R] L where
  toFun x := ⁅a, b, x⁆
  map_add' x y := LeftLeibniz3Ring.lie3_add a b x y
  map_smul' r x := lie3_smul r a b x

/-- Definitional unfolding of `LeftLeibniz3Algebra.leftMul`. -/
theorem leftMul_def (a b x : L) : leftMul R a b x = ⁅a, b, x⁆ := rfl

@[simp, grind =] theorem leftMul_apply (a b x : L) : leftMul R a b x = ⁅a, b, x⁆ := rfl

/-- The inner left multiplication operator `l_{a,b}(x) = ⁅a, b, x⁆` as a derivation of `L`. -/
def leftMulDeriv (a b : L) : LeftLeibniz3Derivation R L where
  toLinearMap := leftMul R a b
  map_lie3' x y z := LeftLeibniz3Ring.leibniz_lie3 a b x y z

@[simp, grind =] theorem leftMulDeriv_apply (a b x : L) :
    leftMulDeriv R a b x = ⁅a, b, x⁆ := rfl

end LeftMul

end LeftLeibniz3Algebra

/-! ### 3. One-Sided Ideals, Three-Sided Ideals, and Quotients -/

/-- A submodule `A` of `L` is a *left ideal* of a ternary algebra if `⁅x, y, a⁆ ∈ A` for all
`x, y ∈ L` and `a ∈ A`. -/
def IsLeftIdeal3 (R : Type*) {L : Type*} [CommSemiring R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] (A : Submodule R L) : Prop :=
  ∀ (x y : L) {a : L}, a ∈ A → ⁅x, y, a⁆ ∈ A

/-- A submodule `A` of `L` is a *middle ideal* of a ternary algebra if `⁅x, a, y⁆ ∈ A` for all
`x, y ∈ L` and `a ∈ A`. -/
def IsMiddleIdeal3 (R : Type*) {L : Type*} [CommSemiring R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] (A : Submodule R L) : Prop :=
  ∀ (x y : L) {a : L}, a ∈ A → ⁅x, a, y⁆ ∈ A

/-- A submodule `A` of `L` is a *right ideal* of a ternary algebra if `⁅a, x, y⁆ ∈ A` for all
`x, y ∈ L` and `a ∈ A`. -/
def IsRightIdeal3 (R : Type*) {L : Type*} [CommSemiring R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] (A : Submodule R L) : Prop :=
  ∀ (x y : L) {a : L}, a ∈ A → ⁅a, x, y⁆ ∈ A

/-- A three-sided ideal of an `R`-module `L` equipped with a ternary bracket is an `R`-submodule
absorbing ternary brackets in all three positions. -/
structure LeftLeibniz3Ideal (R : Type*) (L : Type*) [CommSemiring R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] extends Submodule R L where
  /-- Absorption of ternary brackets in the third (left-ideal) slot. -/
  lie3_mem_left' : ∀ (x y : L) {a : L}, a ∈ carrier → ⁅x, y, a⁆ ∈ carrier
  /-- Absorption of ternary brackets in the middle slot. -/
  lie3_mem_mid' : ∀ (x y : L) {a : L}, a ∈ carrier → ⁅x, a, y⁆ ∈ carrier
  /-- Absorption of ternary brackets in the first (right-ideal) slot. -/
  lie3_mem_right' : ∀ (x y : L) {a : L}, a ∈ carrier → ⁅a, x, y⁆ ∈ carrier

namespace LeftLeibniz3Ideal

section Basic

variable {R L : Type*} [CommSemiring R] [AddCommGroup L] [Module R L] [TernaryBracket L]

instance instSetLike : SetLike (LeftLeibniz3Ideal R L) L where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by
    rcases I₁ with ⟨⟨⟩, _, _, _⟩; rcases I₂ with ⟨⟨⟩, _, _, _⟩
    congr; exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (LeftLeibniz3Ideal R L) :=
  .ofSetLike (LeftLeibniz3Ideal R L)

instance instAddSubmonoidClass : AddSubmonoidClass (LeftLeibniz3Ideal R L) L where
  zero_mem I := I.zero_mem'
  add_mem {I} := I.add_mem'

instance instSMulMemClass : SMulMemClass (LeftLeibniz3Ideal R L) R L where
  smul_mem {I} := I.smul_mem'

instance instCoeToSubmodule : Coe (LeftLeibniz3Ideal R L) (Submodule R L) :=
  ⟨LeftLeibniz3Ideal.toSubmodule⟩

@[simp, grind =] theorem mem_toSubmodule (I : LeftLeibniz3Ideal R L) {x : L} :
    x ∈ I.toSubmodule ↔ x ∈ I := Iff.rfl

theorem toSubmodule_injective :
    Function.Injective (toSubmodule : LeftLeibniz3Ideal R L → Submodule R L) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg (SetLike.coe : Submodule R L → Set L) h)

@[simp] theorem toSubmodule_inj {I₁ I₂ : LeftLeibniz3Ideal R L} :
    I₁.toSubmodule = I₂.toSubmodule ↔ I₁ = I₂ := toSubmodule_injective.eq_iff

@[ext] theorem ext {I₁ I₂ : LeftLeibniz3Ideal R L} (h : ∀ x, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

/-- Left-ideal absorption `⁅x, y, a⁆ ∈ I` for `a ∈ I`. -/
theorem lie3_mem_left (I : LeftLeibniz3Ideal R L) (x y : L) {a : L} (ha : a ∈ I) :
    ⁅x, y, a⁆ ∈ I := I.lie3_mem_left' x y ha

/-- Middle-ideal absorption `⁅x, a, y⁆ ∈ I` for `a ∈ I`. -/
theorem lie3_mem_mid (I : LeftLeibniz3Ideal R L) (x y : L) {a : L} (ha : a ∈ I) :
    ⁅x, a, y⁆ ∈ I := I.lie3_mem_mid' x y ha

/-- Right-ideal absorption `⁅a, x, y⁆ ∈ I` for `a ∈ I`. -/
theorem lie3_mem_right (I : LeftLeibniz3Ideal R L) (x y : L) {a : L} (ha : a ∈ I) :
    ⁅a, x, y⁆ ∈ I := I.lie3_mem_right' x y ha

/-- Underlying submodule of a `LeftLeibniz3Ideal` is a left ideal. -/
theorem isLeftIdeal3 (I : LeftLeibniz3Ideal R L) : IsLeftIdeal3 R I.toSubmodule :=
  fun x y _ ha ↦ I.lie3_mem_left x y ha

/-- Underlying submodule of a `LeftLeibniz3Ideal` is a middle ideal. -/
theorem isMiddleIdeal3 (I : LeftLeibniz3Ideal R L) : IsMiddleIdeal3 R I.toSubmodule :=
  fun x y _ ha ↦ I.lie3_mem_mid x y ha

/-- Underlying submodule of a `LeftLeibniz3Ideal` is a right ideal. -/
theorem isRightIdeal3 (I : LeftLeibniz3Ideal R L) : IsRightIdeal3 R I.toSubmodule :=
  fun x y _ ha ↦ I.lie3_mem_right x y ha

/-- Every three-sided ideal is a ternary subalgebra. -/
def toLie3Subalgebra (I : LeftLeibniz3Ideal R L) : Lie3Subalgebra R L where
  toSubmodule := I.toSubmodule
  lie3_mem' ha _ _ := I.lie3_mem_right _ _ ha

@[simp] theorem toLie3Subalgebra_toSubmodule (I : LeftLeibniz3Ideal R L) :
    I.toLie3Subalgebra.toSubmodule = I.toSubmodule := rfl

@[simp] theorem mem_toLie3Subalgebra (I : LeftLeibniz3Ideal R L) {x : L} :
    x ∈ I.toLie3Subalgebra ↔ x ∈ I := Iff.rfl

instance instTop : Top (LeftLeibniz3Ideal R L) where
  top :=
    { (⊤ : Submodule R L) with
      lie3_mem_left' := fun _ _ {_} _ ↦ trivial
      lie3_mem_mid' := fun _ _ {_} _ ↦ trivial
      lie3_mem_right' := fun _ _ {_} _ ↦ trivial }

instance instInhabited : Inhabited (LeftLeibniz3Ideal R L) := ⟨⊤⟩

@[simp] theorem mem_top (x : L) : x ∈ (⊤ : LeftLeibniz3Ideal R L) := trivial

@[simp] theorem top_toSubmodule : (⊤ : LeftLeibniz3Ideal R L).toSubmodule = ⊤ := rfl

instance instMin : Min (LeftLeibniz3Ideal R L) where
  min I₁ I₂ :=
    { I₁.toSubmodule ⊓ I₂.toSubmodule with
      lie3_mem_left' := fun x y {_} ha ↦ ⟨I₁.lie3_mem_left x y ha.1, I₂.lie3_mem_left x y ha.2⟩
      lie3_mem_mid' := fun x y {_} ha ↦ ⟨I₁.lie3_mem_mid x y ha.1, I₂.lie3_mem_mid x y ha.2⟩
      lie3_mem_right' := fun x y {_} ha ↦ ⟨I₁.lie3_mem_right x y ha.1, I₂.lie3_mem_right x y ha.2⟩ }

@[simp, grind =] theorem mem_inf {I₁ I₂ : LeftLeibniz3Ideal R L} {x : L} :
    x ∈ I₁ ⊓ I₂ ↔ x ∈ I₁ ∧ x ∈ I₂ := Iff.rfl

@[simp] theorem inf_toSubmodule (I₁ I₂ : LeftLeibniz3Ideal R L) :
    (I₁ ⊓ I₂).toSubmodule = I₁.toSubmodule ⊓ I₂.toSubmodule := rfl

end Basic

section Quotient

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [TernaryBracket L] [IsLeftLeibniz3Algebra R L]

/-- The quotient `R`-module `L ⧸ I` by a three-sided ideal `I` of a left Leibniz $3$-algebra. -/
def Quotient (I : LeftLeibniz3Ideal R L) : Type _ := L ⧸ I.toSubmodule

instance instHasQuotient : HasQuotient L (LeftLeibniz3Ideal R L) := ⟨Quotient⟩

namespace Quotient

instance instAddCommGroup (I : LeftLeibniz3Ideal R L) : AddCommGroup (L ⧸ I) :=
  Submodule.Quotient.addCommGroup I.toSubmodule

instance instInhabited (I : LeftLeibniz3Ideal R L) : Inhabited (L ⧸ I) := ⟨0⟩

instance instModule (I : LeftLeibniz3Ideal R L) : Module R (L ⧸ I) :=
  Submodule.Quotient.module I.toSubmodule

/-- Canonical projection `L →ₗ[R] L ⧸ I`. -/
def mkQ (I : LeftLeibniz3Ideal R L) : L →ₗ[R] L ⧸ I :=
  Submodule.mkQ I.toSubmodule

omit [IsLeftLeibniz3Algebra R L] in
theorem mkQ_surjective (I : LeftLeibniz3Ideal R L) : Function.Surjective (mkQ I) :=
  Submodule.mkQ_surjective I.toSubmodule

/-- Induced ternary bracket on `L ⧸ I`. -/
instance instTernaryBracket (I : LeftLeibniz3Ideal R L) : TernaryBracket (L ⧸ I) where
  lie3 x y z :=
    _root_.Quotient.liftOn' x
      (fun a ↦ _root_.Quotient.liftOn' y
        (fun b ↦ _root_.Quotient.liftOn' z
          (fun c ↦ mkQ I ⁅a, b, c⁆)
          fun c₁ c₂ hc ↦ (Submodule.Quotient.eq I.toSubmodule).mpr <| by
            rw [← LeftLeibniz3Ring.lie3_sub]
            exact I.lie3_mem_left a b
              ((Submodule.Quotient.eq I.toSubmodule).mp (_root_.Quotient.sound' hc)))
        fun b₁ b₂ hb ↦ by
          induction z using _root_.Quotient.inductionOn' with | _ c =>
          exact (Submodule.Quotient.eq I.toSubmodule).mpr <| by
            rw [← LeftLeibniz3Ring.lie3_sub_mid]
            exact I.lie3_mem_mid a c
              ((Submodule.Quotient.eq I.toSubmodule).mp (_root_.Quotient.sound' hb)))
      fun a₁ a₂ ha ↦ by
        induction y using _root_.Quotient.inductionOn' with | _ b =>
        induction z using _root_.Quotient.inductionOn' with | _ c =>
        exact (Submodule.Quotient.eq I.toSubmodule).mpr <| by
          rw [← LeftLeibniz3Ring.sub_lie3]
          exact I.lie3_mem_right b c
            ((Submodule.Quotient.eq I.toSubmodule).mp (_root_.Quotient.sound' ha))

@[simp] theorem mkQ_lie3 (I : LeftLeibniz3Ideal R L) (a b c : L) :
    ⁅mkQ I a, mkQ I b, mkQ I c⁆ = mkQ I ⁅a, b, c⁆ := rfl

/-- The quotient `L ⧸ I` of a left Leibniz $3$-algebra by a three-sided ideal is a left Leibniz
$3$-ring. -/
instance instIsLeftLeibniz3Ring (I : LeftLeibniz3Ideal R L) : IsLeftLeibniz3Ring (L ⧸ I) where
  add_lie3 x₁ x₂ y z := by
    rcases mkQ_surjective I x₁ with ⟨a₁, rfl⟩
    rcases mkQ_surjective I x₂ with ⟨a₂, rfl⟩
    rcases mkQ_surjective I y with ⟨b, rfl⟩
    rcases mkQ_surjective I z with ⟨c, rfl⟩
    change mkQ I ⁅a₁ + a₂, b, c⁆ = mkQ I ⁅a₁, b, c⁆ + mkQ I ⁅a₂, b, c⁆
    rw [LeftLeibniz3Ring.add_lie3, map_add]
  lie3_add_mid x y₁ y₂ z := by
    rcases mkQ_surjective I x with ⟨a, rfl⟩
    rcases mkQ_surjective I y₁ with ⟨b₁, rfl⟩
    rcases mkQ_surjective I y₂ with ⟨b₂, rfl⟩
    rcases mkQ_surjective I z with ⟨c, rfl⟩
    change mkQ I ⁅a, b₁ + b₂, c⁆ = mkQ I ⁅a, b₁, c⁆ + mkQ I ⁅a, b₂, c⁆
    rw [LeftLeibniz3Ring.lie3_add_mid, map_add]
  lie3_add x y z₁ z₂ := by
    rcases mkQ_surjective I x with ⟨a, rfl⟩
    rcases mkQ_surjective I y with ⟨b, rfl⟩
    rcases mkQ_surjective I z₁ with ⟨c₁, rfl⟩
    rcases mkQ_surjective I z₂ with ⟨c₂, rfl⟩
    change mkQ I ⁅a, b, c₁ + c₂⁆ = mkQ I ⁅a, b, c₁⁆ + mkQ I ⁅a, b, c₂⁆
    rw [LeftLeibniz3Ring.lie3_add, map_add]
  leibniz_lie3 x y a b c := by
    rcases mkQ_surjective I x with ⟨u, rfl⟩
    rcases mkQ_surjective I y with ⟨v, rfl⟩
    rcases mkQ_surjective I a with ⟨p, rfl⟩
    rcases mkQ_surjective I b with ⟨q, rfl⟩
    rcases mkQ_surjective I c with ⟨w, rfl⟩
    change mkQ I ⁅u, v, ⁅p, q, w⁆⁆ =
      mkQ I ⁅⁅u, v, p⁆, q, w⁆ + mkQ I ⁅p, ⁅u, v, q⁆, w⁆ + mkQ I ⁅p, q, ⁅u, v, w⁆⁆
    rw [LeftLeibniz3Ring.leibniz_lie3, map_add, map_add]

/-- The quotient `L ⧸ I` of a left Leibniz $3$-algebra by a three-sided ideal is a left Leibniz
$3$-algebra over `R`. -/
instance instIsLeftLeibniz3Algebra (I : LeftLeibniz3Ideal R L) :
    IsLeftLeibniz3Algebra R (L ⧸ I) where
  smul_lie3 r x y z := by
    rcases mkQ_surjective I x with ⟨a, rfl⟩
    rcases mkQ_surjective I y with ⟨b, rfl⟩
    rcases mkQ_surjective I z with ⟨c, rfl⟩
    change mkQ I ⁅r • a, b, c⁆ = r • mkQ I ⁅a, b, c⁆
    rw [LeftLeibniz3Algebra.smul_lie3, map_smul]
  lie3_smul_mid r x y z := by
    rcases mkQ_surjective I x with ⟨a, rfl⟩
    rcases mkQ_surjective I y with ⟨b, rfl⟩
    rcases mkQ_surjective I z with ⟨c, rfl⟩
    change mkQ I ⁅a, r • b, c⁆ = r • mkQ I ⁅a, b, c⁆
    rw [LeftLeibniz3Algebra.lie3_smul_mid, map_smul]
  lie3_smul r x y z := by
    rcases mkQ_surjective I x with ⟨a, rfl⟩
    rcases mkQ_surjective I y with ⟨b, rfl⟩
    rcases mkQ_surjective I z with ⟨c, rfl⟩
    change mkQ I ⁅a, b, r • c⁆ = r • mkQ I ⁅a, b, c⁆
    rw [LeftLeibniz3Algebra.lie3_smul, map_smul]

end Quotient

end Quotient

end LeftLeibniz3Ideal

/-- Every Filippov $3$-Lie ideal is a three-sided ideal. -/
def Lie3Ideal.toLeftLeibniz3Ideal {R L : Type*} [CommSemiring R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] [IsLie3Ring L] (I : Lie3Ideal R L) : LeftLeibniz3Ideal R L where
  toSubmodule := I.toSubmodule
  lie3_mem_left' x y {_} ha := by
    change ⁅x, y, _⁆ ∈ I
    rw [← lie3_cyclic_twice]
    exact I.lie3_mem' x y ha
  lie3_mem_mid' x y {_} ha := by
    change ⁅x, _, y⁆ ∈ I
    rw [← lie3_cyclic]
    exact I.lie3_mem' y x ha
  lie3_mem_right' x y {_} ha := I.lie3_mem' x y ha

@[simp] theorem Lie3Ideal.toLeftLeibniz3Ideal_toSubmodule {R L : Type*} [CommSemiring R]
    [AddCommGroup L] [Module R L] [TernaryBracket L] [IsLie3Ring L] (I : Lie3Ideal R L) :
    (Lie3Ideal.toLeftLeibniz3Ideal I).toSubmodule = I.toSubmodule := rfl

/-! ### 4. Annihilators, Centers, Derived Ideal, and Non-Lie Witness -/

namespace LeftLeibniz3Algebra

section Annihilators

variable {L : Type*} [Zero L] [TernaryBracket L]

/-- The left annihilator set `{a ∈ H | ∀ x ∈ M, ∀ y ∈ M, ⁅a, x, y⁆ = 0}` of `M` in `H`. -/
def leftAnnihilatorSet (H M : Set L) : Set L :=
  {a ∈ H | ∀ x ∈ M, ∀ y ∈ M, ⁅a, x, y⁆ = 0}

/-- The middle annihilator set `{a ∈ H | ∀ x ∈ M, ∀ y ∈ M, ⁅x, a, y⁆ = 0}` of `M` in `H`. -/
def middleAnnihilatorSet (H M : Set L) : Set L :=
  {a ∈ H | ∀ x ∈ M, ∀ y ∈ M, ⁅x, a, y⁆ = 0}

/-- The right annihilator set `{a ∈ H | ∀ x ∈ M, ∀ y ∈ M, ⁅x, y, a⁆ = 0}` of `M` in `H`. -/
def rightAnnihilatorSet (H M : Set L) : Set L :=
  {a ∈ H | ∀ x ∈ M, ∀ y ∈ M, ⁅x, y, a⁆ = 0}

/-- The two-sided annihilator set `leftAnnihilatorSet H M ∩ middleAnnihilatorSet H M ∩
rightAnnihilatorSet H M` of `M` in `H`. -/
def annihilatorSet (H M : Set L) : Set L :=
  leftAnnihilatorSet H M ∩ middleAnnihilatorSet H M ∩ rightAnnihilatorSet H M

end Annihilators

section IdealAnnihilators

variable (R : Type*) {L : Type*} [CommSemiring R] [AddCommGroup L] [Module R L]
  [TernaryBracket L] [IsLeftLeibniz3Algebra R L]

/-- The left annihilator `Ann_H^l(M)` of a three-sided ideal `M` inside a subalgebra `H`,
bundled as a ternary subalgebra of `L`. -/
def leftAnnihilator (H : Lie3Subalgebra R L) (M : LeftLeibniz3Ideal R L) : Lie3Subalgebra R L where
  carrier := {a : L | a ∈ H ∧ ∀ x ∈ M, ∀ y ∈ M, ⁅a, x, y⁆ = 0}
  zero_mem' := ⟨zero_mem H, fun x _ y _ ↦ LeftLeibniz3Ring.zero_lie3 x y⟩
  add_mem' ha hb :=
    ⟨add_mem ha.1 hb.1, fun x hx y hy ↦ by
      rw [LeftLeibniz3Ring.add_lie3, ha.2 x hx y hy, hb.2 x hx y hy, add_zero]⟩
  smul_mem' r {_} ha :=
    ⟨SMulMemClass.smul_mem r ha.1, fun x hx y hy ↦ by
      rw [smul_lie3, ha.2 x hx y hy, smul_zero]⟩
  lie3_mem' {a b c} ha hb hc :=
    ⟨H.lie3_mem ha.1 hb.1 hc.1, fun x hx y hy ↦ by
      have hid := LeftLeibniz3Ring.leibniz_lie3 a b c x y
      have h1 : ⁅c, x, y⁆ = 0 := hc.2 x hx y hy
      have h2 : ⁅c, ⁅a, b, x⁆, y⁆ = 0 := hc.2 _ (M.lie3_mem_left a b hx) y hy
      have h3 : ⁅c, x, ⁅a, b, y⁆⁆ = 0 := hc.2 x hx _ (M.lie3_mem_left a b hy)
      rw [h1, LeftLeibniz3Ring.lie3_zero, h2, h3, add_zero, add_zero] at hid
      exact hid.symm⟩

/-- The middle annihilator `Ann_H^m(M)` of a three-sided ideal `M` inside a subalgebra `H`,
bundled as a ternary subalgebra of `L`. -/
def middleAnnihilator (H : Lie3Subalgebra R L) (M : LeftLeibniz3Ideal R L) :
    Lie3Subalgebra R L where
  carrier := {a : L | a ∈ H ∧ ∀ x ∈ M, ∀ y ∈ M, ⁅x, a, y⁆ = 0}
  zero_mem' := ⟨zero_mem H, fun x _ y _ ↦ LeftLeibniz3Ring.lie3_zero_mid x y⟩
  add_mem' ha hb :=
    ⟨add_mem ha.1 hb.1, fun x hx y hy ↦ by
      rw [LeftLeibniz3Ring.lie3_add_mid, ha.2 x hx y hy, hb.2 x hx y hy, add_zero]⟩
  smul_mem' r {_} ha :=
    ⟨SMulMemClass.smul_mem r ha.1, fun x hx y hy ↦ by
      rw [lie3_smul_mid, ha.2 x hx y hy, smul_zero]⟩
  lie3_mem' {a b c} ha hb hc :=
    ⟨H.lie3_mem ha.1 hb.1 hc.1, fun x hx y hy ↦ by
      have hid := LeftLeibniz3Ring.leibniz_lie3 a b x c y
      have h1 : ⁅x, c, y⁆ = 0 := hc.2 x hx y hy
      have h2 : ⁅⁅a, b, x⁆, c, y⁆ = 0 := hc.2 _ (M.lie3_mem_left a b hx) y hy
      have h3 : ⁅x, c, ⁅a, b, y⁆⁆ = 0 := hc.2 x hx _ (M.lie3_mem_left a b hy)
      rw [h1, LeftLeibniz3Ring.lie3_zero, h2, h3, zero_add, add_zero] at hid
      exact hid.symm⟩

/-- The right annihilator `Ann_H^r(M)` of a three-sided ideal `M` inside a subalgebra `H`,
bundled as a ternary subalgebra of `L`. -/
def rightAnnihilator (H : Lie3Subalgebra R L) (M : LeftLeibniz3Ideal R L) :
    Lie3Subalgebra R L where
  carrier := {a : L | a ∈ H ∧ ∀ x ∈ M, ∀ y ∈ M, ⁅x, y, a⁆ = 0}
  zero_mem' := ⟨zero_mem H, fun x _ y _ ↦ LeftLeibniz3Ring.lie3_zero x y⟩
  add_mem' ha hb :=
    ⟨add_mem ha.1 hb.1, fun x hx y hy ↦ by
      rw [LeftLeibniz3Ring.lie3_add, ha.2 x hx y hy, hb.2 x hx y hy, add_zero]⟩
  smul_mem' r {_} ha :=
    ⟨SMulMemClass.smul_mem r ha.1, fun x hx y hy ↦ by
      rw [lie3_smul, ha.2 x hx y hy, smul_zero]⟩
  lie3_mem' ha hb hc :=
    ⟨H.lie3_mem ha.1 hb.1 hc.1, fun x hx y hy ↦ by
      rw [LeftLeibniz3Ring.leibniz_lie3, ha.2 x hx y hy, hb.2 x hx y hy, hc.2 x hx y hy,
        LeftLeibniz3Ring.zero_lie3, LeftLeibniz3Ring.lie3_zero_mid, LeftLeibniz3Ring.lie3_zero,
        add_zero, add_zero]⟩

/-- The two-sided annihilator `Ann_H(M)` of a three-sided ideal `M` inside a subalgebra `H`,
bundled as a ternary subalgebra of `L`. -/
def annihilator (H : Lie3Subalgebra R L) (M : LeftLeibniz3Ideal R L) : Lie3Subalgebra R L :=
  leftAnnihilator R H M ⊓ middleAnnihilator R H M ⊓ rightAnnihilator R H M

variable {R}

@[simp, grind =] theorem mem_leftAnnihilator_iff {H : Lie3Subalgebra R L}
    {M : LeftLeibniz3Ideal R L} {a : L} :
    a ∈ leftAnnihilator R H M ↔ a ∈ H ∧ ∀ x ∈ M, ∀ y ∈ M, ⁅a, x, y⁆ = 0 := Iff.rfl

@[simp, grind =] theorem mem_middleAnnihilator_iff {H : Lie3Subalgebra R L}
    {M : LeftLeibniz3Ideal R L} {a : L} :
    a ∈ middleAnnihilator R H M ↔ a ∈ H ∧ ∀ x ∈ M, ∀ y ∈ M, ⁅x, a, y⁆ = 0 := Iff.rfl

@[simp, grind =] theorem mem_rightAnnihilator_iff {H : Lie3Subalgebra R L}
    {M : LeftLeibniz3Ideal R L} {a : L} :
    a ∈ rightAnnihilator R H M ↔ a ∈ H ∧ ∀ x ∈ M, ∀ y ∈ M, ⁅x, y, a⁆ = 0 := Iff.rfl

@[simp, grind =] theorem mem_annihilator_iff {H : Lie3Subalgebra R L}
    {M : LeftLeibniz3Ideal R L} {a : L} :
    a ∈ annihilator R H M ↔
      (a ∈ H ∧ ∀ x ∈ M, ∀ y ∈ M, ⁅a, x, y⁆ = 0) ∧
      (a ∈ H ∧ ∀ x ∈ M, ∀ y ∈ M, ⁅x, a, y⁆ = 0) ∧
      (a ∈ H ∧ ∀ x ∈ M, ∀ y ∈ M, ⁅x, y, a⁆ = 0) :=
  ⟨fun h ↦ ⟨h.1.1, h.1.2, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

end IdealAnnihilators

section CentersAndDerived

variable (R : Type*) (L : Type*) [CommSemiring R] [AddCommGroup L] [Module R L]
  [TernaryBracket L] [IsLeftLeibniz3Algebra R L]

/-- The left center `ζ^l(L) = {a ∈ L | ∀ x y, ⁅a, x, y⁆ = 0}` as a ternary subalgebra of `L`. -/
def leftCenter : Lie3Subalgebra R L where
  toSubmodule := (leftAnnihilator R ⊤ ⊤).toSubmodule
  lie3_mem' ha hb hc := (leftAnnihilator R ⊤ ⊤).lie3_mem ha hb hc

/-- The middle center `ζ^m(L) = {a ∈ L | ∀ x y, ⁅x, a, y⁆ = 0}` as a ternary subalgebra of `L`. -/
def middleCenter : Lie3Subalgebra R L where
  toSubmodule := (middleAnnihilator R ⊤ ⊤).toSubmodule
  lie3_mem' ha hb hc := (middleAnnihilator R ⊤ ⊤).lie3_mem ha hb hc

/-- The right center `ζ^r(L) = {a ∈ L | ∀ x y, ⁅x, y, a⁆ = 0}` as a ternary subalgebra of `L`. -/
def rightCenter : Lie3Subalgebra R L where
  toSubmodule := (rightAnnihilator R ⊤ ⊤).toSubmodule
  lie3_mem' ha hb hc := (rightAnnihilator R ⊤ ⊤).lie3_mem ha hb hc

/-- The $lm$-center `ζ^{lm}(L) = ζ^l(L) ∩ ζ^m(L)` as a three-sided ideal of `L`. -/
def lmCenter : LeftLeibniz3Ideal R L where
  toSubmodule := (leftCenter R L).toSubmodule ⊓ (middleCenter R L).toSubmodule
  lie3_mem_left' x y {v} hv := by
    refine ⟨⟨trivial, fun a _ b _ ↦ ?_⟩, ⟨trivial, fun a _ b _ ↦ ?_⟩⟩
    · have hid := LeftLeibniz3Ring.leibniz_lie3 x y v a b
      rw [hv.1.2 a trivial b trivial, hv.1.2 ⁅x, y, a⁆ trivial b trivial,
        hv.1.2 a trivial ⁅x, y, b⁆ trivial, LeftLeibniz3Ring.lie3_zero, add_zero, add_zero] at hid
      exact hid.symm
    · have hid := LeftLeibniz3Ring.leibniz_lie3 x y a v b
      rw [hv.2.2 a trivial b trivial, hv.2.2 ⁅x, y, a⁆ trivial b trivial,
        hv.2.2 a trivial ⁅x, y, b⁆ trivial, LeftLeibniz3Ring.lie3_zero, zero_add, add_zero] at hid
      exact hid.symm
  lie3_mem_mid' x y {v} hv := by
    refine ⟨⟨trivial, fun a _ b _ ↦ ?_⟩, ⟨trivial, fun a _ b _ ↦ ?_⟩⟩
    · have hid := LeftLeibniz3Ring.leibniz_lie3 x v y a b
      have h1 : ⁅x, v, ⁅y, a, b⁆⁆ = 0 := hv.2.2 x trivial ⁅y, a, b⁆ trivial
      have h2 : ⁅x, v, a⁆ = 0 := hv.2.2 x trivial a trivial
      have h3 : ⁅x, v, b⁆ = 0 := hv.2.2 x trivial b trivial
      rw [h1, h2, h3, LeftLeibniz3Ring.lie3_zero_mid, LeftLeibniz3Ring.lie3_zero,
        add_zero, add_zero] at hid
      exact hid.symm
    · have hid := LeftLeibniz3Ring.leibniz_lie3 x v a y b
      have h1 : ⁅x, v, ⁅a, y, b⁆⁆ = 0 := hv.2.2 x trivial ⁅a, y, b⁆ trivial
      have h2 : ⁅x, v, a⁆ = 0 := hv.2.2 x trivial a trivial
      have h3 : ⁅x, v, b⁆ = 0 := hv.2.2 x trivial b trivial
      rw [h1, h2, h3, LeftLeibniz3Ring.zero_lie3, LeftLeibniz3Ring.lie3_zero,
        zero_add, add_zero] at hid
      exact hid.symm
  lie3_mem_right' x y {v} hv := by
    refine ⟨⟨trivial, fun a _ b _ ↦ ?_⟩, ⟨trivial, fun a _ b _ ↦ ?_⟩⟩
    · have hid := LeftLeibniz3Ring.leibniz_lie3 v x y a b
      have h1 : ⁅v, x, ⁅y, a, b⁆⁆ = 0 := hv.1.2 x trivial ⁅y, a, b⁆ trivial
      have h2 : ⁅v, x, a⁆ = 0 := hv.1.2 x trivial a trivial
      have h3 : ⁅v, x, b⁆ = 0 := hv.1.2 x trivial b trivial
      rw [h1, h2, h3, LeftLeibniz3Ring.lie3_zero_mid, LeftLeibniz3Ring.lie3_zero,
        add_zero, add_zero] at hid
      exact hid.symm
    · have hid := LeftLeibniz3Ring.leibniz_lie3 v x a y b
      have h1 : ⁅v, x, ⁅a, y, b⁆⁆ = 0 := hv.1.2 x trivial ⁅a, y, b⁆ trivial
      have h2 : ⁅v, x, a⁆ = 0 := hv.1.2 x trivial a trivial
      have h3 : ⁅v, x, b⁆ = 0 := hv.1.2 x trivial b trivial
      rw [h1, h2, h3, LeftLeibniz3Ring.zero_lie3, LeftLeibniz3Ring.lie3_zero,
        zero_add, add_zero] at hid
      exact hid.symm

/-- The two-sided center `ζ(L) = ζ^l(L) ∩ ζ^m(L) ∩ ζ^r(L)` as a three-sided ideal of `L`. -/
def center : LeftLeibniz3Ideal R L where
  toSubmodule := (lmCenter R L).toSubmodule ⊓ (rightCenter R L).toSubmodule
  lie3_mem_left' x y {_} hv := by
    rw [hv.2.2 x trivial y trivial]
    exact zero_mem ((lmCenter R L).toSubmodule ⊓ (rightCenter R L).toSubmodule)
  lie3_mem_mid' x y {_} hv := by
    rw [hv.1.2.2 x trivial y trivial]
    exact zero_mem ((lmCenter R L).toSubmodule ⊓ (rightCenter R L).toSubmodule)
  lie3_mem_right' x y {_} hv := by
    rw [hv.1.1.2 x trivial y trivial]
    exact zero_mem ((lmCenter R L).toSubmodule ⊓ (rightCenter R L).toSubmodule)

/-- The derived ideal `⁅L, L, L⁆` of a left Leibniz $3$-algebra, bundled as a three-sided
ideal with underlying submodule `PaperLib.Lie3Algebra.bracketSubmodule R ⊤ ⊤ ⊤`. -/
def derivedIdeal : LeftLeibniz3Ideal R L where
  toSubmodule := Lie3Algebra.bracketSubmodule R ⊤ ⊤ ⊤
  lie3_mem_left' _ _ {_} _ :=
    Lie3Algebra.lie3_mem_bracketSubmodule (R := R) Submodule.mem_top Submodule.mem_top
      Submodule.mem_top
  lie3_mem_mid' _ _ {_} _ :=
    Lie3Algebra.lie3_mem_bracketSubmodule (R := R) Submodule.mem_top Submodule.mem_top
      Submodule.mem_top
  lie3_mem_right' _ _ {_} _ :=
    Lie3Algebra.lie3_mem_bracketSubmodule (R := R) Submodule.mem_top Submodule.mem_top
      Submodule.mem_top

variable {R L}

@[simp, grind =] theorem mem_leftCenter_iff {a : L} :
    a ∈ leftCenter R L ↔ ∀ x y : L, ⁅a, x, y⁆ = 0 :=
  ⟨fun h x y ↦ h.2 x trivial y trivial, fun h ↦ ⟨trivial, fun x _ y _ ↦ h x y⟩⟩

@[simp, grind =] theorem mem_middleCenter_iff {a : L} :
    a ∈ middleCenter R L ↔ ∀ x y : L, ⁅x, a, y⁆ = 0 :=
  ⟨fun h x y ↦ h.2 x trivial y trivial, fun h ↦ ⟨trivial, fun x _ y _ ↦ h x y⟩⟩

@[simp, grind =] theorem mem_rightCenter_iff {a : L} :
    a ∈ rightCenter R L ↔ ∀ x y : L, ⁅x, y, a⁆ = 0 :=
  ⟨fun h x y ↦ h.2 x trivial y trivial, fun h ↦ ⟨trivial, fun x _ y _ ↦ h x y⟩⟩

@[simp, grind =] theorem mem_lmCenter_iff {a : L} :
    a ∈ lmCenter R L ↔ (∀ x y : L, ⁅a, x, y⁆ = 0) ∧ (∀ x y : L, ⁅x, a, y⁆ = 0) :=
  ⟨fun h ↦ ⟨mem_leftCenter_iff.mp h.1, mem_middleCenter_iff.mp h.2⟩,
   fun h ↦ ⟨mem_leftCenter_iff.mpr h.1, mem_middleCenter_iff.mpr h.2⟩⟩

@[simp, grind =] theorem mem_center_iff {a : L} :
    a ∈ center R L ↔
      (∀ x y : L, ⁅a, x, y⁆ = 0) ∧ (∀ x y : L, ⁅x, a, y⁆ = 0) ∧ (∀ x y : L, ⁅x, y, a⁆ = 0) :=
  ⟨fun h ↦ ⟨(mem_lmCenter_iff.mp h.1).1, (mem_lmCenter_iff.mp h.1).2,
    mem_rightCenter_iff.mp h.2⟩,
   fun h ↦ ⟨mem_lmCenter_iff.mpr ⟨h.1, h.2.1⟩, mem_rightCenter_iff.mpr h.2.2⟩⟩

theorem lmCenter_toSubmodule_eq_inf :
    (lmCenter R L).toSubmodule =
      (leftCenter R L).toSubmodule ⊓ (middleCenter R L).toSubmodule := rfl

theorem center_toSubmodule_eq_inf :
    (center R L).toSubmodule = (lmCenter R L).toSubmodule ⊓ (rightCenter R L).toSubmodule := rfl

theorem center_le_lmCenter : center R L ≤ lmCenter R L := fun _ hx ↦ hx.1

theorem center_toSubmodule_le_rightCenter :
    (center R L).toSubmodule ≤ (rightCenter R L).toSubmodule := fun _ hx ↦ hx.2

omit [IsLeftLeibniz3Algebra R L] in
theorem derivedIdeal_def :
    (derivedIdeal R L).toSubmodule = Lie3Algebra.bracketSubmodule R ⊤ ⊤ ⊤ := rfl

omit [IsLeftLeibniz3Algebra R L] in
@[simp] theorem derivedIdeal_toSubmodule :
    (derivedIdeal R L).toSubmodule = Lie3Algebra.bracketSubmodule R ⊤ ⊤ ⊤ := rfl

omit [IsLeftLeibniz3Algebra R L] in
theorem lie3_mem_derivedIdeal (a b c : L) : ⁅a, b, c⁆ ∈ derivedIdeal R L :=
  Lie3Algebra.lie3_mem_bracketSubmodule (R := R) trivial trivial trivial

end CentersAndDerived

section Lie3Bridges

/-- On any Filippov $3$-Lie algebra, `LeftLeibniz3Algebra.center` has the same underlying
submodule as `PaperLib.Lie3Algebra.center`. -/
theorem center_toSubmodule_eq_lie3Center {R L : Type*} [CommSemiring R] [AddCommGroup L]
    [Module R L] [TernaryBracket L] [IsLie3Algebra R L] :
    (center R L).toSubmodule = (Lie3Algebra.center R L).toSubmodule := by
  ext a
  simp only [LeftLeibniz3Ideal.mem_toSubmodule, mem_center_iff, Lie3Ideal.mem_toSubmodule,
    Lie3Algebra.mem_center_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h,
    fun x y ↦ Lie3Algebra.lie3_eq_zero_of_mem_center_mid (R := R) h x y,
    fun x y ↦ Lie3Algebra.lie3_eq_zero_of_mem_center_right (R := R) h x y⟩⟩

/-- On any module with a ternary bracket, `LeftLeibniz3Algebra.derivedIdeal` has the same
underlying submodule as `PaperLib.Lie3Algebra.derivedIdeal`. -/
theorem derivedIdeal_toSubmodule_eq_lie3DerivedIdeal {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [TernaryBracket L] :
    (derivedIdeal R L).toSubmodule = (Lie3Algebra.derivedIdeal R L).toSubmodule := rfl

end Lie3Bridges

end LeftLeibniz3Algebra

/-! ### 5. Two-Dimensional Non-Lie Left Leibniz $3$-Algebra Witness -/

/-- The $2$-dimensional left Leibniz $3$-algebra on `R × R` with ternary bracket
`⁅(a₁, b₁), (a₂, b₂), (a₃, b₃)⁆ = (0, a₁ * a₂ * b₃)`. Over any nontrivial commutative ring `R`,
this $3$-algebra is non-alternating, its `lm`-center and right center are distinct, and its
right center is not a three-sided ideal. -/
def LeftLeibniz3Witness (R : Type*) : Type _ := R × R

namespace LeftLeibniz3Witness

section Basic

variable {R : Type*}

/-- Pair constructor on `LeftLeibniz3Witness R`. -/
def mk (a b : R) : LeftLeibniz3Witness R := (a, b)

@[simp] theorem fst_mk (a b : R) : (mk a b).1 = a := rfl

@[simp] theorem snd_mk (a b : R) : (mk a b).2 = b := rfl

end Basic

section Algebra

variable {R : Type*} [CommRing R]

instance instAddCommGroup : AddCommGroup (LeftLeibniz3Witness R) :=
  inferInstanceAs (AddCommGroup (R × R))

instance instModule : Module R (LeftLeibniz3Witness R) :=
  inferInstanceAs (Module R (R × R))

instance instTernaryBracket : TernaryBracket (LeftLeibniz3Witness R) where
  lie3 x y z := (0, x.1 * y.1 * z.2)

@[simp] theorem fst_lie3 (x y z : LeftLeibniz3Witness R) :
    (⁅x, y, z⁆ : LeftLeibniz3Witness R).1 = 0 := rfl

@[simp] theorem snd_lie3 (x y z : LeftLeibniz3Witness R) :
    (⁅x, y, z⁆ : LeftLeibniz3Witness R).2 = x.1 * y.1 * z.2 := rfl

@[simp] theorem mk_lie3_mk (a₁ b₁ a₂ b₂ a₃ b₃ : R) :
    ⁅mk a₁ b₁, mk a₂ b₂, mk a₃ b₃⁆ = mk 0 (a₁ * a₂ * b₃) := rfl

instance instIsLeftLeibniz3Ring : IsLeftLeibniz3Ring (LeftLeibniz3Witness R) where
  add_lie3 a₁ a₂ b c := Prod.ext (by change (0 : R) = 0 + 0; ring)
    (by change (a₁.1 + a₂.1) * b.1 * c.2 = a₁.1 * b.1 * c.2 + a₂.1 * b.1 * c.2; ring)
  lie3_add_mid a b₁ b₂ c := Prod.ext (by change (0 : R) = 0 + 0; ring)
    (by change a.1 * (b₁.1 + b₂.1) * c.2 = a.1 * b₁.1 * c.2 + a.1 * b₂.1 * c.2; ring)
  lie3_add a b c₁ c₂ := Prod.ext (by change (0 : R) = 0 + 0; ring)
    (by change a.1 * b.1 * (c₁.2 + c₂.2) = a.1 * b.1 * c₁.2 + a.1 * b.1 * c₂.2; ring)
  leibniz_lie3 x y a b c := Prod.ext (by change (0 : R) = 0 + 0 + 0; ring) (by
    change x.1 * y.1 * (a.1 * b.1 * c.2) =
      (0 : R) * b.1 * c.2 + a.1 * (0 : R) * c.2 + a.1 * b.1 * (x.1 * y.1 * c.2)
    ring)

instance instIsLeftLeibniz3Algebra : IsLeftLeibniz3Algebra R (LeftLeibniz3Witness R) where
  smul_lie3 r a b c := Prod.ext (by change (0 : R) = r * 0; ring)
    (by change (r * a.1) * b.1 * c.2 = r * (a.1 * b.1 * c.2); ring)
  lie3_smul_mid r a b c := Prod.ext (by change (0 : R) = r * 0; ring)
    (by change a.1 * (r * b.1) * c.2 = r * (a.1 * b.1 * c.2); ring)
  lie3_smul r a b c := Prod.ext (by change (0 : R) = r * 0; ring)
    (by change a.1 * b.1 * (r * c.2) = r * (a.1 * b.1 * c.2); ring)

/-- Membership in `lmCenter` of `LeftLeibniz3Witness R` is vanishing of the first coordinate. -/
theorem mem_lmCenter_iff {x : LeftLeibniz3Witness R} :
    x ∈ LeftLeibniz3Algebra.lmCenter R (LeftLeibniz3Witness R) ↔ x.1 = 0 := by
  rw [LeftLeibniz3Algebra.mem_lmCenter_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦
    ⟨fun y z ↦ Prod.ext rfl (by change x.1 * y.1 * z.2 = 0; rw [hx, zero_mul, zero_mul]),
     fun y z ↦ Prod.ext rfl (by change y.1 * x.1 * z.2 = 0; rw [hx, mul_zero, zero_mul])⟩⟩
  have h := congrArg Prod.snd (hx.1 (mk 1 0) (mk 0 1))
  change x.1 * 1 * 1 = 0 at h
  simpa using h

/-- Membership in `rightCenter` of `LeftLeibniz3Witness R` is vanishing of the second
coordinate. -/
theorem mem_rightCenter_iff {x : LeftLeibniz3Witness R} :
    x ∈ LeftLeibniz3Algebra.rightCenter R (LeftLeibniz3Witness R) ↔ x.2 = 0 := by
  rw [LeftLeibniz3Algebra.mem_rightCenter_iff]
  refine ⟨fun hx ↦ ?_,
    fun hx y z ↦ Prod.ext rfl (by change y.1 * z.1 * x.2 = 0; rw [hx, mul_zero])⟩
  have h := congrArg Prod.snd (hx (mk 1 0) (mk 1 0))
  change (1 : R) * 1 * x.2 = 0 at h
  simpa using h

/-- Over any nontrivial commutative ring `R`, `LeftLeibniz3Witness R` has a nonzero repeated-slot
bracket and is therefore not a Filippov $3$-Lie ring. -/
theorem exists_lie3_self_ne_zero [Nontrivial R] :
    ∃ x : LeftLeibniz3Witness R, ⁅x, x, x⁆ ≠ 0 := by
  refine ⟨mk 1 1, fun h ↦ one_ne_zero (α := R) ?_⟩
  have h2 := congrArg Prod.snd h
  change (1 : R) * 1 * 1 = 0 at h2
  simp at h2

/-- Over any nontrivial commutative ring `R`, `rightCenter` of `LeftLeibniz3Witness R` is not
closed under right multiplication by ambient elements, hence is not a three-sided ideal. -/
theorem exists_lie3_notMem_rightCenter [Nontrivial R] :
    ∃ x y : LeftLeibniz3Witness R,
      ∃ z ∈ LeftLeibniz3Algebra.rightCenter R (LeftLeibniz3Witness R),
        ⁅z, x, y⁆ ∉ LeftLeibniz3Algebra.rightCenter R (LeftLeibniz3Witness R) := by
  refine ⟨mk 1 0, mk 0 1, mk 1 0, mem_rightCenter_iff.mpr rfl, ?_⟩
  rw [mem_rightCenter_iff]
  change (1 : R) * 1 * 1 ≠ 0
  simp

end Algebra

end LeftLeibniz3Witness
