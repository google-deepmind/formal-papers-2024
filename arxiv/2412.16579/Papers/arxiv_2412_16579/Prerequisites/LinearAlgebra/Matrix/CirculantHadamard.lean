/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Andrés Armario, Ronan Egan, Hadi
   Kharaghani, Padraig Ó Catháin, "A generalisation of bent vectors for Butson Hadamard
   matrices", arXiv:2412.16579v2, https://arxiv.org/abs/2412.16579, DOI:
   https://doi.org/10.1007/s12095-026-00922-x. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Circulant
public import PaperLib.LinearAlgebra.Matrix.ButsonHadamard
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import PaperLib.NumberTheory.Cyclotomic.PrimeAutomorphism
import PaperLib.NumberTheory.Cyclotomic.SelfConjugate
import PaperLib.NumberTheory.DirichletCharacter.RamanujanPrimePower

/-!
# Circulant Butson Hadamard Matrices, Bent Vectors, and the Craigen–Kharaghani Theorem

This module develops the Fourier-analytic and cyclotomic theory of circulant Hadamard and Butson
Hadamard matrices. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **DFT diagonalization and bent equivalence**: `Matrix.fourierButsonMatrix n` diagonalizes
   `Matrix.circulant x` over `ZMod n` with eigenvalues `(fourierButsonMatrix n *ᵥ x) (-a)`.
   Circulant `BH(n, n)` matrices correspond iff to `fourierButsonMatrix n`-bent vectors.
2. **Ramanujan-sum `ℓ¹` norm and Craigen–Kharaghani Lemma 4 (1993)**: closed form
   `∑ r : ZMod n, |c_n(r)| = 2 ^ ω(n) * φ(n)`, bound `2 ^ ω(s) < s` for even `s ≥ 4`, and the
   finite-order obstruction for `(√n)⁻¹ • Matrix.circulant a` when `n > 4`.
3. **Ryser's conjecture and abelian bent roots**: `Matrix.CirculantHadamardConjecture`,
   `Matrix.AbelianBentRootProperty.{u}`, and
   `Matrix.circulantHadamardConjecture_of_abelianBentRootProperty`.
4. **Sharpness and small-order witnesses**: `n = 4` sharpness witness and non-existence of real
   circulant Hadamard matrices of orders `2` and `3`.

## Main definitions

* `Matrix.CirculantHadamardConjecture`: Ryser's circulant Hadamard conjecture for real
  circulant Hadamard matrices.
* `Matrix.AbelianBentRootProperty`: root-of-unity condition on normalized Fourier
  coordinates of abelian bent vectors.

## Main results

* `Matrix.circulant_mulVec_fourierButsonMatrix_col`,
  `Matrix.circulant_mul_fourierButsonMatrix`: discrete Fourier diagonalization of
  circulant matrices.
* `Matrix.isButsonHadamard_circulant_iff_isBentVector`: characterization of circulant
  `BH(n, n)` matrices in terms of `fourierButsonMatrix n`-bent vectors.
* `Matrix.sum_abs_intRamanujanSum_eq_two_pow_omega_mul_totient`: exact `ℓ¹` norm of
  integer Ramanujan sums over `ZMod n`.
* `Matrix.not_isOfFinOrder_inv_sqrt_smul_circulant_butsonTwo`,
  `Matrix.not_isOfFinOrder_inv_sqrt_smul_circulant_fin_butsonTwo`,
  `Matrix.not_isOfFinOrder_inv_sqrt_smul_circulant_real_hadamard`: Craigen–Kharaghani
  finite-order obstruction for order `n > 4`.
* `Matrix.circulantHadamardConjecture_of_abelianBentRootProperty`: reduction of Ryser's
  conjecture to the abelian bent root property.
* `Matrix.not_exists_circulant_hadamard_fin_two`,
  `Matrix.not_exists_circulant_hadamard_fin_three`,
  `Matrix.exists_circulant_butsonTwo_fin_four_isOfFinOrder`: non-existence at orders
  `2, 3` and order-`4` sharpness witness.

## References

* R. Craigen and H. Kharaghani, *On the existence of regular Hadamard matrices*,
  Congr. Numer. **96** (1993).
* K. J. Horadam, *Hadamard Matrices and Their Applications*, Princeton University Press, 2007,
  ISBN 978-1-4008-4290-2, doi:10.1515/9781400842902.
* H. J. Ryser, *Combinatorial Mathematics*, Carus Mathematical Monographs **14**, AMS, 1963,
  ISBN 978-1-61444-014-7, doi:10.5948/upo9781614440147.
* B. Schmidt, *Cyclotomic integers and finite geometry*, J. Amer. Math. Soc. **12** (1999),
  929–952, doi:10.1090/s0894-0347-99-00298-2.
* R. J. Turyn, *Character sums and difference sets*, Pacific J. Math. **15** (1965), 319–346,
  doi:10.2140/pjm.1965.15.319.

## Tags

circulant matrix, Hadamard matrix, Butson Hadamard matrix, bent vector, Ramanujan sum, Ryser
conjecture
-/

public section

namespace Matrix

/-! ### 1. Circulant Matrices, DFT Diagonalization, and Bent Equivalence -/

section DFTDiagonalization

/-- The columns of `fourierButsonMatrix n` are eigenvectors of `Matrix.circulant x` with
eigenvalue `(fourierButsonMatrix n *ᵥ x) (-a)`. -/
theorem circulant_mulVec_fourierButsonMatrix_col {n : ℕ} [NeZero n]
    (x : ZMod n → ℂ) (a : ZMod n) :
    Matrix.circulant x *ᵥ (fun j ↦ fourierButsonMatrix n j a) =
      (fourierButsonMatrix n *ᵥ x) (-a) • (fun j ↦ fourierButsonMatrix n j a) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, fourierButsonMatrix_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_equiv (Equiv.subLeft i)
    (fun j ↦ x (i - j) * ZMod.stdAddChar (j * a))
    (fun k ↦ x k * ZMod.stdAddChar ((i - k) * a)) (fun j ↦ by simp [Equiv.subLeft_apply])]
  have hterm : ∀ k : ZMod n, x k * ZMod.stdAddChar ((i - k) * a) =
      (ZMod.stdAddChar ((-a) * k) * x k) * ZMod.stdAddChar (i * a) := fun k ↦ by
    rw [show (i - k) * a = i * a + (-a) * k by ring, AddChar.map_add_eq_mul]; ring
  simp_rw [hterm, ← Finset.sum_mul]

/-- Discrete Fourier diagonalization of a circulant matrix:
`circulant x * F_n = F_n * diagonal (fun a ↦ (F_n *ᵥ x) (-a))`. -/
theorem circulant_mul_fourierButsonMatrix {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    Matrix.circulant x * fourierButsonMatrix n =
      fourierButsonMatrix n * Matrix.diagonal (fun a ↦ (fourierButsonMatrix n *ᵥ x) (-a)) := by
  ext i a; rw [Matrix.mul_diagonal]
  have hcol := congrFun (circulant_mulVec_fourierButsonMatrix_col x a) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hcol

private lemma fourierButsonMatrix_mul_conjTranspose (n : ℕ) [NeZero n] :
    fourierButsonMatrix n * (fourierButsonMatrix n)ᴴ =
      (n : ℂ) • (1 : Matrix (ZMod n) (ZMod n) ℂ) := by
  simpa [ZMod.card] using (isButsonHadamard_fourierButsonMatrix n).isHadamard.mul_conjTranspose

private lemma conjTranspose_mul_fourierButsonMatrix (n : ℕ) [NeZero n] :
    (fourierButsonMatrix n)ᴴ * fourierButsonMatrix n =
      (n : ℂ) • (1 : Matrix (ZMod n) (ZMod n) ℂ) := by
  simpa [ZMod.card] using (isButsonHadamard_fourierButsonMatrix n).isHadamard.conjTranspose_mul

/-- A circulant matrix with `k`-th root-of-unity generator `x` and constant-modulus DFT
`‖(F_n *ᵥ x) a‖ = √n` is a Butson Hadamard matrix `BH(n, k)`. -/
theorem isButsonHadamard_circulant_of_norm_mulVec {n k : ℕ} [NeZero n] (hk : 0 < k)
    {x : ZMod n → ℂ} (hx : ∀ i, x i ^ k = 1)
    (hnorm : ∀ a, ‖(fourierButsonMatrix n *ᵥ x) a‖ = Real.sqrt n) :
    (Matrix.circulant x).IsButsonHadamard k := by
  refine IsButsonHadamard.of_mul_conjTranspose hk (fun i j ↦ ?_) ?_
  · rw [Matrix.circulant_apply]; exact hx (i - j)
  · let C := Matrix.circulant x; let F := fourierButsonMatrix n
    let D := Matrix.diagonal (fun a ↦ (F *ᵥ x) (-a))
    have hCF : C * F = F * D := circulant_mul_fourierButsonMatrix x
    have hFF₁ : F * Fᴴ = (n : ℂ) • 1 := fourierButsonMatrix_mul_conjTranspose n
    have hFF₂ : Fᴴ * F = (n : ℂ) • 1 := conjTranspose_mul_fourierButsonMatrix n
    have hDD : D * Dᴴ = (n : ℂ) • 1 := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [Pi.star_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one]
        rw [Complex.star_def, Complex.mul_conj', hnorm (-i), ← Complex.ofReal_pow,
          Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
      · simp [hij]
    have hnC : (n : ℂ) • C = F * D * Fᴴ := by
      rw [← Matrix.mul_one C, ← Matrix.mul_smul, ← hFF₁, ← Matrix.mul_assoc, hCF]
    have hprod : ((n : ℂ) * (n : ℂ)) • (C * Cᴴ) =
        ((n : ℂ) * (n : ℂ)) • ((n : ℂ) • (1 : Matrix (ZMod n) (ZMod n) ℂ)) :=
      calc ((n : ℂ) * (n : ℂ)) • (C * Cᴴ)
          = ((n : ℂ) • C) * ((n : ℂ) • C)ᴴ := by
            rw [conjTranspose_smul, star_natCast, smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = (F * D) * (Fᴴ * F) * (Dᴴ * Fᴴ) := by
            rw [hnC]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = (n : ℂ) • (F * (D * Dᴴ) * Fᴴ) := by
            rw [hFF₂, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
        _ = ((n : ℂ) * (n : ℂ)) • ((n : ℂ) • 1) := by
            rw [hDD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul, hFF₁]
    rw [ZMod.card]
    exact (smul_right_inj (mul_ne_zero (NeZero.ne _) (NeZero.ne _))).mp hprod

/-- If `x : ZMod n → ℂ` is `fourierButsonMatrix n`-bent of phase order `m` and its coordinates
are `k`-th roots of unity (`0 < k`), then `Matrix.circulant x` is `BH(n, k)`. -/
theorem isButsonHadamard_circulant_of_isBentVector_of_pow_eq_one {n m k : ℕ} [NeZero n]
    {x : ZMod n → ℂ} (hx : IsBentVector m (fourierButsonMatrix n) x) (hk : 0 < k)
    (hpow : ∀ i, x i ^ k = 1) :
    (Matrix.circulant x).IsButsonHadamard k :=
  isButsonHadamard_circulant_of_norm_mulVec hk hpow
    (fun a ↦ by simpa [ZMod.card] using hx.norm_mulVec a)

/-- If `x : ZMod n → ℂ` is `fourierButsonMatrix n`-bent of phase order `n`, then
`Matrix.circulant x` is `BH(n, n)`. -/
theorem isButsonHadamard_circulant_of_isBentVector {n : ℕ} [NeZero n] {x : ZMod n → ℂ}
    (hx : IsBentVector n (fourierButsonMatrix n) x) :
    (Matrix.circulant x).IsButsonHadamard n :=
  isButsonHadamard_circulant_of_isBentVector_of_pow_eq_one hx (NeZero.pos n) hx.pow_eq_one

/-- Every Hadamard circulant matrix `Matrix.circulant x` over `ZMod n` has DFT coordinates of
constant modulus `√n`. -/
theorem norm_fourierButsonMatrix_mulVec_of_isHadamard_circulant {n : ℕ} [NeZero n]
    {x : ZMod n → ℂ} (hH : (Matrix.circulant x).IsHadamard) (a : ZMod n) :
    ‖(fourierButsonMatrix n *ᵥ x) a‖ = Real.sqrt n := by
  let C := Matrix.circulant x
  let v : ZMod n → ℂ := fun j ↦ fourierButsonMatrix n j (-a)
  let lam : ℂ := (fourierButsonMatrix n *ᵥ x) a
  have hCv : C *ᵥ v = lam • v := by
    simpa only [lam, neg_neg] using circulant_mulVec_fourierButsonMatrix_col x (-a)
  have hvv : star v ⬝ᵥ v = (n : ℂ) := by
    simp only [dotProduct, Pi.star_apply, v, fourierButsonMatrix_apply]
    have h1 : ∀ j : ZMod n,
        star (ZMod.stdAddChar (j * (-a))) * ZMod.stdAddChar (j * (-a)) = 1 := fun j ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', ZMod.stdAddChar_apply, Circle.norm_coe,
        Complex.ofReal_one, one_pow]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have hLHS : star (C *ᵥ v) ⬝ᵥ (C *ᵥ v) = (lam * star lam) * (n : ℂ) := by
    rw [hCv]; simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul]
    rw [← hvv, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Pi.star_apply]; ring
  have hRHS : star (C *ᵥ v) ⬝ᵥ (C *ᵥ v) = (n : ℂ) * (n : ℂ) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hH.conjTranspose_mul, ZMod.card, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hvv]
  have hmul : lam * star lam = (n : ℂ) :=
    mul_right_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0) (hLHS.symm.trans hRHS)
  have hsq : ‖lam‖ ^ 2 = (n : ℝ) := by
    have hre := congrArg Complex.re hmul
    rwa [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.natCast_re] at hre
  rw [← Real.sqrt_sq (norm_nonneg lam), hsq]

/-- If `Matrix.circulant x` is `BH(n, k)` with `k ∣ n`, then `x` is
`fourierButsonMatrix n`-bent of phase order `n`. -/
theorem isBentVector_of_isButsonHadamard_circulant {n k : ℕ} [NeZero n] {x : ZMod n → ℂ}
    (hH : (Matrix.circulant x).IsButsonHadamard k) (hkn : k ∣ n) :
    IsBentVector n (fourierButsonMatrix n) x := by
  refine ⟨isButsonHadamard_fourierButsonMatrix n, fun i ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := hkn
    have hxk : x i ^ k = 1 := by simpa [Matrix.circulant_col_zero_eq] using hH.pow_eq_one i 0
    rw [pow_mul, hxk, one_pow]
  · simpa [ZMod.card] using norm_fourierButsonMatrix_mulVec_of_isHadamard_circulant hH.isHadamard a

/-- A circulant matrix `Matrix.circulant x` over `ZMod n` is `BH(n, n)` if and only if its
generating vector `x` is `fourierButsonMatrix n`-bent of phase order `n`. -/
theorem isButsonHadamard_circulant_iff_isBentVector {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    (Matrix.circulant x).IsButsonHadamard n ↔ IsBentVector n (fourierButsonMatrix n) x :=
  ⟨fun h ↦ isBentVector_of_isButsonHadamard_circulant h dvd_rfl,
   isButsonHadamard_circulant_of_isBentVector⟩

end DFTDiagonalization

/-! ### 2. Sum of `|c_n(r)|` and Craigen–Kharaghani Lemma 4 (1993) -/

section RamanujanAbsAndCraigenKharaghani

/-- For any prime power `p ^ k` (`1 ≤ k`), the `ℓ¹` sum of `ZMod.intRamanujanSum (p ^ k)` over
`ZMod (p ^ k)` equals `2 * φ(p ^ k)`. -/
theorem sum_abs_intRamanujanSum_prime_pow {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime)
    (hk : 1 ≤ k) :
    ∑ r : ZMod (p ^ k), |ZMod.intRamanujanSum (p ^ k) r.val| = 2 * ((p ^ k).totient : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have hterm : ∀ r : ZMod (p ^ (m + 1)),
      |ZMod.intRamanujanSum (p ^ (m + 1)) r.val| =
        (if r = 0 then ((p ^ (m + 1)).totient : ℤ) else 0) +
          (if r ≠ 0 ∧ p ^ m ∣ r.val then (p ^ m : ℤ) else 0) := fun r ↦ by
    rw [ZMod.intRamanujanSum_prime_pow_ite_dvd hp (by omega : 1 ≤ m + 1) (r.val : ℤ)]
    have hpk : ((p ^ (m + 1) : ℕ) : ℤ) ∣ (r.val : ℤ) ↔ r = 0 := by
      rw [Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero,
        Nat.mod_eq_of_lt (ZMod.val_lt r), ZMod.val_eq_zero]
    have hpm : ((p ^ (m + 1 - 1) : ℕ) : ℤ) ∣ (r.val : ℤ) ↔ p ^ m ∣ r.val := by
      simp only [Nat.add_sub_cancel, Int.natCast_dvd_natCast]
    by_cases hr0 : r = 0
    · subst hr0; simp [dvd_zero]
    · rw [ite_eq_right (by simpa [Nat.cast_pow] using mt hpk.mp hr0), ite_eq_right hr0, zero_add]
      by_cases hdiv : p ^ m ∣ r.val
      · rw [ite_eq_left (by simpa [Nat.cast_pow] using hpm.mpr hdiv), ite_eq_left ⟨hr0, hdiv⟩,
          Nat.add_sub_cancel, abs_neg]; simp
      · rw [ite_eq_right (by simpa [Nat.cast_pow] using mt hpm.mp hdiv),
          ite_eq_right (not_and.mpr fun _ ↦ hdiv), abs_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsum1 : ∑ r : ZMod (p ^ (m + 1)),
      (if r = 0 then ((p ^ (m + 1)).totient : ℤ) else 0) = ((p ^ (m + 1)).totient : ℤ) := by
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ _)).elim]
  have hlt : ∀ j < p, j * p ^ m < p ^ (m + 1) := fun j hjp ↦ by
    rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right hjp (pow_pos hp.pos m)
  have hcard : (Finset.univ.filter fun r : ZMod (p ^ (m + 1)) ↦ r ≠ 0 ∧ p ^ m ∣ r.val).card =
      p - 1 := by
    rw [← Nat.card_Ico 1 p]
    refine Finset.card_nbij' (fun r ↦ r.val / p ^ m)
      (fun j ↦ ((j * p ^ m : ℕ) : ZMod (p ^ (m + 1))))
      (fun r hr ↦ ?_) (fun j hj ↦ ?_) (fun r hr ↦ ?_) (fun j hj ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      obtain ⟨q, hq⟩ := hr.2
      have hq0 : 0 < q := Nat.pos_of_ne_zero fun h ↦
        hr.1 ((ZMod.val_eq_zero r).mp (by rw [hq, h, mul_zero]))
      refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
      · dsimp only; rw [hq, Nat.mul_div_right _ (pow_pos hp.pos m)]; exact hq0
      · rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos m), ← pow_succ']; exact ZMod.val_lt r
    · obtain ⟨hj1, hjp⟩ := Finset.mem_coe.mp hj |> Finset.mem_Ico.mp
      have hval : (((j * p ^ m : ℕ) : ZMod (p ^ (m + 1)))).val = j * p ^ m :=
        ZMod.val_natCast_of_lt (hlt j hjp)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [ne_eq, ← ZMod.val_eq_zero, hval]
                exact Nat.mul_ne_zero (by omega) (pow_ne_zero m hp.ne_zero),
        by rw [hval]; exact dvd_mul_left _ _⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      dsimp only; rw [Nat.div_mul_cancel hr.2, ZMod.natCast_zmod_val]
    · obtain ⟨_, hjp⟩ := Finset.mem_coe.mp hj |> Finset.mem_Ico.mp
      dsimp only; rw [ZMod.val_natCast_of_lt (hlt j hjp), Nat.mul_div_cancel _ (pow_pos hp.pos m)]
  have hsum2 : ∑ r : ZMod (p ^ (m + 1)), (if r ≠ 0 ∧ p ^ m ∣ r.val then (p ^ m : ℤ) else 0) =
      ((p ^ (m + 1)).totient : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul,
      Nat.totient_prime_pow_succ hp m, Nat.cast_mul, Nat.cast_pow, mul_comm]
  rw [hsum1, hsum2, two_mul]

private lemma sum_zmod_val_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) [NeZero n]
    (f : ℕ → α) : ∑ r : ZMod n, f r.val = ∑ r ∈ Finset.range n, f r := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => exact Fin.sum_univ_eq_sum_range f (m + 1)

private lemma sum_range_abs_intRamanujanSum_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a.Coprime b) :
    ∑ r ∈ Finset.range (a * b), |ZMod.intRamanujanSum (a * b) r| =
      (∑ r₁ ∈ Finset.range a, |ZMod.intRamanujanSum a r₁|) *
        (∑ r₂ ∈ Finset.range b, |ZMod.intRamanujanSum b r₂|) := by
  have : NeZero a := ⟨ha⟩; have : NeZero b := ⟨hb⟩; have : NeZero (a * b) := ⟨mul_ne_zero ha hb⟩
  rw [← sum_zmod_val_eq_sum_range (a * b) (fun r ↦ |ZMod.intRamanujanSum (a * b) r|),
    ← sum_zmod_val_eq_sum_range a (fun r₁ ↦ |ZMod.intRamanujanSum a r₁|),
    ← sum_zmod_val_eq_sum_range b (fun r₂ ↦ |ZMod.intRamanujanSum b r₂|)]
  let e := (ZMod.chineseRemainder hab).toEquiv
  have hcast : ∀ r : ZMod (a * b), e r = ((r.val : ZMod a), (r.val : ZMod b)) := fun r ↦ by
    change ZMod.chineseRemainder hab r = _
    conv_lhs => rw [← ZMod.natCast_zmod_val r, map_natCast]
    rfl
  have hterm : ∀ r : ZMod (a * b),
      |ZMod.intRamanujanSum (a * b) r.val| =
        |ZMod.intRamanujanSum a (e r).1.val| * |ZMod.intRamanujanSum b (e r).2.val| := fun r ↦ by
    rw [ZMod.intRamanujanSum_mul_of_coprime hab (r.val : ℤ), abs_mul, hcast r]
    dsimp only
    rw [ZMod.val_natCast, Int.natCast_emod, ZMod.intRamanujanSum_emod,
      ZMod.val_natCast, Int.natCast_emod, ZMod.intRamanujanSum_emod]
  simp_rw [hterm]
  rw [Fintype.sum_equiv e
    (fun r ↦ |ZMod.intRamanujanSum a (e r).1.val| * |ZMod.intRamanujanSum b (e r).2.val|)
    (fun p ↦ |ZMod.intRamanujanSum a p.1.val| * |ZMod.intRamanujanSum b p.2.val|) (fun _ ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_mul_sum]

private lemma sum_range_abs_intRamanujanSum_eq :
    ∀ n : ℕ, n ≠ 0 →
      ∑ r ∈ Finset.range n, |ZMod.intRamanujanSum n r| =
        (2 ^ n.primeFactors.card : ℤ) * (n.totient : ℤ) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn0
    by_cases hn1 : n = 1
    · subst hn1; simp
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      let k := n.factorization p
      have hk : 1 ≤ k := (hp.dvd_iff_one_le_factorization hn0).mp (Nat.minFac_dvd n)
      let a := ordProj[p] n; let b := ordCompl[p] n
      have ha0 : a ≠ 0 := pow_ne_zero k hp.ne_zero
      have hb0 : b ≠ 0 := (Nat.ordCompl_pos p hn0).ne'
      have hab : a.Coprime b := (Nat.coprime_ordCompl hp hn0).pow_left k
      have hab_eq : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hb_lt : b < n := by
        have ha_ge : 2 ≤ a :=
          le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos hk)
        rw [← hab_eq]; have := Nat.pos_of_ne_zero hb0; nlinarith
      have : NeZero a := ⟨ha0⟩
      have hsum_a : ∑ r ∈ Finset.range a, |ZMod.intRamanujanSum a r| = 2 * (a.totient : ℤ) := by
        rw [← sum_zmod_val_eq_sum_range a (fun r ↦ |ZMod.intRamanujanSum a r|)]
        exact sum_abs_intRamanujanSum_prime_pow hp hk
      have hpf_card : n.primeFactors.card = b.primeFactors.card + 1 := by
        have hpf : n.primeFactors = insert p b.primeFactors := by
          rw [← hab_eq, Nat.primeFactors_mul ha0 hb0,
            Nat.primeFactors_prime_pow (by omega : k ≠ 0) hp, Finset.singleton_union]
        rw [hpf, Finset.card_insert_of_notMem fun hm ↦
          Nat.not_dvd_ordCompl hp hn0 (Nat.dvd_of_mem_primeFactors hm)]
      rw [← hab_eq, sum_range_abs_intRamanujanSum_mul_of_coprime ha0 hb0 hab,
        hsum_a, ih b hb_lt hb0]
      rw [hab_eq, hpf_card, ← hab_eq, Nat.totient_mul hab, pow_succ]; push_cast; ring

/-- Exact closed form for the `ℓ¹` sum of integer Ramanujan sums over `ZMod n`:
`∑ r : ZMod n, |c_n(r)| = 2 ^ ω(n) * φ(n)`. -/
theorem sum_abs_intRamanujanSum_eq_two_pow_omega_mul_totient {n : ℕ} [NeZero n] :
    ∑ r : ZMod n, |ZMod.intRamanujanSum n r.val| =
      (2 ^ n.primeFactors.card : ℤ) * (n.totient : ℤ) := by
  rw [sum_zmod_val_eq_sum_range n (fun r ↦ |ZMod.intRamanujanSum n r|)]
  exact sum_range_abs_intRamanujanSum_eq n (NeZero.ne n)

private lemma two_pow_card_lt_prod_of_two_lt {s : Finset ℕ} (hs : s.Nonempty)
    (h2 : ∀ p ∈ s, 2 < p) : 2 ^ s.card < ∏ p ∈ s, p := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ']
    have ha2 : 2 < a := h2 a (Finset.mem_insert_self a t)
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using ha2
    · calc 2 * 2 ^ t.card < 2 * ∏ p ∈ t, p :=
            Nat.mul_lt_mul_of_pos_left (ih ht fun p hp ↦ h2 p (Finset.mem_insert_of_mem hp))
              (by decide)
        _ ≤ a * ∏ p ∈ t, p := Nat.mul_le_mul_right _ ha2.le

/-- Elementary prime-factor bound: for every even integer `s ≥ 4`, `2 ^ ω(s) < s`. -/
theorem two_pow_card_primeFactors_lt_of_even_of_four_le {s : ℕ}
    (hs_even : Even s) (hs4 : 4 ≤ s) : 2 ^ s.primeFactors.card < s := by
  have hs0 : s ≠ 0 := by omega
  let k := s.factorization 2; let m := ordCompl[2] s
  have hm0 : m ≠ 0 := (Nat.ordCompl_pos 2 hs0).ne'
  have hk_pos : 1 ≤ k :=
    (Nat.prime_two.dvd_iff_one_le_factorization hs0).mp (even_iff_two_dvd.mp hs_even)
  have hsplit : 2 ^ k * m = s := Nat.ordProj_mul_ordCompl_eq_self s 2
  have hp_not_mem : 2 ∉ m.primeFactors := fun hm ↦
    Nat.not_dvd_ordCompl Nat.prime_two hs0 (Nat.dvd_of_mem_primeFactors hm)
  have hpf_card : s.primeFactors.card = m.primeFactors.card + 1 := by
    have hpf : s.primeFactors = insert 2 m.primeFactors := by
      rw [← hsplit, Nat.primeFactors_mul (pow_ne_zero k two_ne_zero) hm0,
        Nat.primeFactors_prime_pow (by omega : k ≠ 0) Nat.prime_two, Finset.singleton_union]
    rw [hpf, Finset.card_insert_of_notMem hp_not_mem]
  rw [hpf_card]
  rcases m.primeFactors.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.card_empty, zero_add, pow_one]; omega
  · have hlt_prod : 2 ^ m.primeFactors.card < ∏ p ∈ m.primeFactors, p :=
      two_pow_card_lt_prod_of_two_lt hne fun p hp ↦ lt_of_le_of_ne
        (Nat.prime_of_mem_primeFactors hp).two_le (Ne.symm fun (h : p = 2) ↦ hp_not_mem (h ▸ hp))
    have hprod_le : ∏ p ∈ m.primeFactors, p ≤ m :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.prod_primeFactors_dvd m)
    have h2_le : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk_pos
    calc 2 ^ (m.primeFactors.card + 1) = 2 * 2 ^ m.primeFactors.card := by rw [pow_succ']
      _ < 2 * m := Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt_prod hprod_le) (by decide)
      _ ≤ 2 ^ k * m := Nat.mul_le_mul_right m h2_le
      _ = s := hsplit

private lemma exists_stdAddChar_eq_of_cyclotomic_unit_pow_eq_one {n m s : ℕ} [NeZero n]
    (hn_even : Even n) (hm_pos : 0 < m) (aInt : ZMod n → ℤ) (mu1 : ℂ)
    (hmu1_def : mu1 = (s : ℂ)⁻¹ * ∑ j : ZMod n, ZMod.stdAddChar j * (aInt j : ℂ))
    (hmu1_pow : mu1 ^ m = 1) :
    ∃ t1 : ZMod n, mu1 = ZMod.stdAddChar t1 := by
  have hmu1_norm : ‖mu1‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hmu1_pow hm_pos.ne'
  let F := Complex.cyclotomicIntermediateField n
  have : IsCyclotomicExtension {n} ℚ F :=
    Complex.isCyclotomicExtension_cyclotomicIntermediateField n
  have : NumberField F := IsCyclotomicExtension.numberField {n} ℚ F
  have hsum_mem : (∑ j : ZMod n, ZMod.stdAddChar j * (aInt j : ℂ)) ∈ F := by
    refine F.sum_mem fun j _ ↦ F.mul_mem (Complex.mem_cyclotomicIntermediateField_of_pow_eq_one
      (by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
        AddChar.map_zero_eq_one])) (intCast_mem F (aInt j))
  let muF : F := ⟨mu1, by rw [hmu1_def]; exact F.mul_mem (F.inv_mem (natCast_mem F s)) hsum_mem⟩
  have hmuF_pow : muF ^ m = 1 := Subtype.val_injective (by simpa [muF] using hmu1_pow)
  let u0 : NumberField.RingOfIntegers F := ⟨muF, ⟨Polynomial.X ^ m - 1,
    Polynomial.monic_X_pow_sub_C 1 hm_pos.ne', by simp [hmuF_pow]⟩⟩
  have hu0_conj : u0 * (IsCyclotomicExtension.Rat.complexConjAut n F • u0) = 1 := by
    apply FaithfulSMul.algebraMap_injective (NumberField.RingOfIntegers F) F
    apply Subtype.val_injective
    change F.val.toRingHom ((u0 * (IsCyclotomicExtension.Rat.complexConjAut n F • u0) :
        NumberField.RingOfIntegers F) : F) = 1
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap,
      IsCyclotomicExtension.Rat.algebraMap_complexConjAut_smul]
    change mu1 * starRingEnd ℂ mu1 = 1
    rw [Complex.mul_conj', hmu1_norm, Complex.ofReal_one, one_pow]
  let zeta := Complex.zetaRoot n
  have hzeta : IsPrimitiveRoot zeta n := Complex.isPrimitiveRoot_zetaRoot (NeZero.ne n)
  have hzetaF : IsPrimitiveRoot
      (⟨zeta, Complex.mem_cyclotomicIntermediateField_of_pow_eq_one hzeta.pow_eq_one⟩ : F) n :=
    IsPrimitiveRoot.of_map_of_injective (f := F.val) hzeta Subtype.coe_injective
  obtain ⟨t, ht⟩ := IsCyclotomicExtension.Rat.eq_pow_of_mul_complexConjAut_eq_one_of_even hn_even
    (ζ := ⟨_, hzetaF.isIntegral (NeZero.pos n)⟩) hzetaF hu0_conj
  exact ⟨(t : ZMod n), by
    have hval : mu1 = zeta ^ t := congrArg (fun x : NumberField.RingOfIntegers F ↦ (x : F).val) ht
    rw [hval, Complex.zetaRoot_pow_nat_eq_stdAddChar]⟩

private lemma sum_mul_intRamanujanSum_eq_totient_mul {n s : ℕ} [NeZero n]
    (aInt : ZMod n → ℤ) (t1 : ZMod n)
    (hlam1_eq : ∑ j : ZMod n, ZMod.stdAddChar j * (aInt j : ℂ) = (s : ℂ) * ZMod.stdAddChar t1) :
    ∑ j : ZMod n, aInt j * ZMod.intRamanujanSum n (j - t1).val = (n.totient : ℤ) * (s : ℤ) := by
  have hlam_unit : ∀ u : (ZMod n)ˣ,
      ∑ j : ZMod n, ZMod.stdAddChar ((u : ZMod n) * j) * (aInt j : ℂ) =
        (s : ℂ) * ZMod.stdAddChar ((u : ZMod n) * t1) := fun u ↦ by
    have hstd : ∀ x : ZMod n, Complex.cyclotomicRingHom n u (ZMod.stdAddChar x) =
        ZMod.stdAddChar ((u : ZMod n) * x) := fun x ↦ by
      rw [Complex.cyclotomicRingHom_apply_of_pow_eq_one u (by
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
          AddChar.map_zero_eq_one]),
        ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
    simpa [map_sum, map_mul, map_intCast, map_natCast, hstd] using
      congrArg (Complex.cyclotomicRingHom n u) hlam1_eq
  have hsum_units : ∑ j : ZMod n, (aInt j : ℂ) * ZMod.ramanujanSum n (j - t1) =
      (n.totient : ℂ) * (s : ℂ) := by
    have hstep : ∀ u : (ZMod n)ˣ,
        ∑ j : ZMod n, (aInt j : ℂ) * ZMod.stdAddChar ((j - t1) * (u : ZMod n)) = (s : ℂ) :=
      fun u ↦ by
      have hu := congrArg (· * ZMod.stdAddChar (-((u : ZMod n) * t1))) (hlam_unit u)
      rw [mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, mul_one,
        Finset.sum_mul] at hu
      rw [← hu]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (j - t1) * (u : ZMod n) = (u : ZMod n) * j + -((u : ZMod n) * t1) by ring,
        AddChar.map_add_eq_mul]; ring
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [ZMod.ramanujanSum_eq_sum_units, Finset.mul_sum],
      Finset.sum_comm]
    simp_rw [hstep, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
  apply Int.cast_injective (α := ℂ); push_cast
  simpa [ZMod.ramanujanSum_eq_intRamanujanSum_val] using hsum_units

/-- **Craigen–Kharaghani Lemma 4 (1993)**: if `Matrix.circulant a` is a `BH(n, 2)` matrix of
order `n > 4` over `ZMod n`, then `(√n)⁻¹ • Matrix.circulant a` does not have finite
multiplicative order. -/
theorem not_isOfFinOrder_inv_sqrt_smul_circulant_butsonTwo {n : ℕ} [NeZero n]
    (hn4 : 4 < n) {a : ZMod n → ℂ} (hH : (Matrix.circulant a).IsButsonHadamard 2) :
    ¬ IsOfFinOrder (((Real.sqrt n : ℂ)⁻¹) • Matrix.circulant a) := by
  intro hfin
  -- Step 1: Lift `a` to `{±1} ⊂ ℤ` and show `s = |∑ j, aInt j|` satisfies `s^2 = n`, `4 ≤ s`.
  have h4dvd : 4 ∣ n := by
    simpa [ZMod.card] using hH.four_dvd_card_of_two (by rw [ZMod.card]; omega)
  have hn_even : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide) h4dvd)
  have ha_sq : ∀ i : ZMod n, a i ^ 2 = 1 := fun i ↦ by
    simpa [Matrix.circulant_col_zero_eq] using hH.pow_eq_one i 0
  let aInt : ZMod n → ℤ := fun i ↦ if a i = 1 then 1 else -1
  have haInt_cast : ∀ i : ZMod n, (aInt i : ℂ) = a i := fun i ↦ by
    rcases sq_eq_one_iff.mp (ha_sq i) with h | h
    · simp [aInt, h]
    · simp only [aInt, h]; split_ifs with h1
      · norm_num at h1
      · norm_num
  have haInt_abs : ∀ i : ZMod n, |aInt i| = 1 := fun i ↦ by
    dsimp only [aInt]; split_ifs <;> norm_num
  let s0 : ℤ := ∑ j : ZMod n, aInt j; let s : ℕ := s0.natAbs
  have hs_sqrt : (s : ℝ) = Real.sqrt n := by
    have hlam0 : (fourierButsonMatrix n *ᵥ a) 0 = (s0 : ℂ) := by
      simp [Matrix.mulVec, dotProduct, fourierButsonMatrix_apply, s0, haInt_cast]
    rw [← norm_fourierButsonMatrix_mulVec_of_isHadamard_circulant hH.isHadamard 0,
      hlam0, Complex.norm_intCast, show ((s0.natAbs : ℕ) : ℝ) = |(s0 : ℝ)| from by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]]
  have hs_sq : s ^ 2 = n := by
    exact_mod_cast (by rw [hs_sqrt, Real.sq_sqrt (Nat.cast_nonneg n)] : (s : ℝ) ^ 2 = n)
  have hs_ne : s ≠ 0 := fun h ↦ NeZero.ne n (by rw [← hs_sq, h]; norm_num)
  have hs_even : Even s := even_iff_two_dvd.mpr <|
    Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 4) (hs_sq ▸ h4dvd))
  have hs4 : 4 ≤ s := by
    have : 2 < s := by
      by_contra hle; have h4 : s ^ 2 ≤ 4 := by nlinarith
      omega
    obtain ⟨q, hq⟩ := hs_even; omega
  have hpf_eq : s.primeFactors = n.primeFactors := by
    rw [← hs_sq, Nat.primeFactors_pow s (by decide : 2 ≠ 0)]
  -- Step 2: Deduce that the normalized DFT eigenvalue `mu1` is an `m`-th root of unity.
  obtain ⟨m, hm_pos, hm_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  let U : Matrix (ZMod n) (ZMod n) ℂ := ((Real.sqrt n : ℂ)⁻¹) • Matrix.circulant a
  let v1 : ZMod n → ℂ := fun j ↦ fourierButsonMatrix n j (-1)
  let lam1 : ℂ := (fourierButsonMatrix n *ᵥ a) 1; let mu1 : ℂ := (s : ℂ)⁻¹ * lam1
  have hUv1 : U *ᵥ v1 = mu1 • v1 := by
    have hCv : Matrix.circulant a *ᵥ v1 = lam1 • v1 := by
      simpa only [lam1, neg_neg] using circulant_mulVec_fourierButsonMatrix_col a (-1)
    rw [show U = ((s : ℂ)⁻¹) • Matrix.circulant a from by
      dsimp only [U]; rw [← hs_sqrt, Complex.ofReal_natCast], Matrix.smul_mulVec, hCv, smul_smul]
  have hUtv1 : ∀ t : ℕ, (U ^ t) *ᵥ v1 = (mu1 ^ t) • v1 := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hUv1, smul_smul, ← pow_succ]
  have hmu1_pow : mu1 ^ m = 1 := by
    have hmv : v1 = (mu1 ^ m) • v1 := by rw [← hUtv1 m, hm_pow, Matrix.one_mulVec]
    simpa [show v1 0 = 1 from by simp [v1, fourierButsonMatrix_apply]] using (congrFun hmv 0).symm
  -- Step 3: Apply Kronecker's unit-modulus theorem to write `mu1 = ZMod.stdAddChar t1`.
  have hlam1_cast : lam1 = ∑ j : ZMod n, ZMod.stdAddChar j * (aInt j : ℂ) := by
    simp [lam1, Matrix.mulVec, dotProduct, fourierButsonMatrix_apply, haInt_cast]
  obtain ⟨t1, ht1_eq⟩ := exists_stdAddChar_eq_of_cyclotomic_unit_pow_eq_one hn_even hm_pos aInt mu1
    (by rw [← hlam1_cast]) hmu1_pow
  have hlam1_eq : ∑ j : ZMod n, ZMod.stdAddChar j * (aInt j : ℂ) =
      (s : ℂ) * ZMod.stdAddChar t1 := by
    rw [← hlam1_cast, show lam1 = (s : ℂ) * mu1 from by
      dsimp only [mu1]; rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hs_ne), one_mul],
      ht1_eq]
  -- Step 4: Average Galois conjugates to express `φ(n) * s` as a Ramanujan sum and bound by `ℓ¹`.
  have hsum_int := sum_mul_intRamanujanSum_eq_totient_mul aInt t1 hlam1_eq
  have hle_int : (n.totient : ℤ) * (s : ℤ) ≤ (2 ^ n.primeFactors.card : ℤ) * (n.totient : ℤ) :=
    calc (n.totient : ℤ) * (s : ℤ)
        = |∑ j : ZMod n, aInt j * ZMod.intRamanujanSum n (j - t1).val| := by
          rw [hsum_int, abs_of_nonneg (by positivity)]
      _ ≤ ∑ j : ZMod n, |aInt j * ZMod.intRamanujanSum n (j - t1).val| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : ZMod n, |ZMod.intRamanujanSum n r.val| := by
          rw [Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, haInt_abs j, one_mul]]
          exact Fintype.sum_equiv (Equiv.subRight t1) _ _ (fun _ ↦ rfl)
      _ = (2 ^ n.primeFactors.card : ℤ) * (n.totient : ℤ) :=
          sum_abs_intRamanujanSum_eq_two_pow_omega_mul_totient
  have hs_le : s ≤ 2 ^ s.primeFactors.card := by
    rw [hpf_eq]; exact_mod_cast le_of_mul_le_mul_right (by linarith :
      (s : ℤ) * (n.totient : ℤ) ≤ (2 ^ n.primeFactors.card : ℤ) * (n.totient : ℤ))
      (Int.natCast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos n)))
  exact absurd hs_le (not_le_of_gt (two_pow_card_primeFactors_lt_of_even_of_four_le hs_even hs4))

/-- `Fin n` version of the Craigen–Kharaghani obstruction: if `Matrix.circulant a` is `BH(n, 2)`
for `n > 4`, then `(√n)⁻¹ • Matrix.circulant a` does not have finite multiplicative order. -/
theorem not_isOfFinOrder_inv_sqrt_smul_circulant_fin_butsonTwo {n : ℕ} (hn4 : 4 < n)
    {a : Fin n → ℂ} (hH : (Matrix.circulant a).IsButsonHadamard 2) :
    ¬ IsOfFinOrder (((Real.sqrt n : ℂ)⁻¹) • Matrix.circulant a) := by
  have : NeZero n := ⟨by omega⟩
  let e : ZMod n ≃ Fin n := (ZMod.finEquiv n).symm.toEquiv
  have hsub : (Matrix.circulant a).submatrix e e = Matrix.circulant (a ∘ e) := by
    ext i j; simp [e, Matrix.submatrix_apply, Matrix.circulant_apply, map_sub]
  have hBH : (Matrix.circulant (a ∘ e)).IsButsonHadamard 2 := by
    rw [← hsub]; exact (isButsonHadamard_submatrix_equiv_iff e e).mpr hH
  intro hfin
  obtain ⟨m, hm_pos, hm_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  let U : Matrix (Fin n) (Fin n) ℂ := ((Real.sqrt n : ℂ)⁻¹) • Matrix.circulant a
  let U' : Matrix (ZMod n) (ZMod n) ℂ := ((Real.sqrt n : ℂ)⁻¹) • Matrix.circulant (a ∘ e)
  have hU' : U' = U.submatrix e e := by simp [U, U', hsub, Matrix.submatrix_smul]
  have hpow : ∀ t : ℕ, U' ^ t = (U ^ t).submatrix e e := fun t ↦ by
    induction t with
    | zero => simp [Matrix.submatrix_one _ e.injective]
    | succ t ih => rw [pow_succ, pow_succ, ih, hU', Matrix.submatrix_mul_equiv _ _ e e e]
  exact not_isOfFinOrder_inv_sqrt_smul_circulant_butsonTwo hn4 hBH <|
    isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm_pos, by
      rw [hpow, hm_pow, Matrix.submatrix_one _ e.injective]⟩

private lemma map_mul_ofReal {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma isButsonHadamard_two_map_ofReal_of_isHadamard {ι : Type*} [Fintype ι]
    [DecidableEq ι] {H : Matrix ι ι ℝ} (hH : H.IsHadamard) :
    (H.map Complex.ofReal).IsButsonHadamard 2 := by
  refine IsButsonHadamard.of_mul_conjTranspose (by decide) (fun i j ↦ ?_) ?_
  · have hm := hH.apply_mem i j
    rw [Unitary.mem_iff, star_trivial] at hm
    rw [Matrix.map_apply, ← Complex.ofReal_pow, sq, hm.1, Complex.ofReal_one]
  · rw [show (H.map Complex.ofReal)ᴴ = Hᴴ.map Complex.ofReal from by
        ext i j; simp [conjTranspose_apply],
      ← map_mul_ofReal, hH.mul_conjTranspose]
    ext i j; by_cases hij : i = j <;> simp [hij]

/-- Real circulant Hadamard version of the Craigen–Kharaghani obstruction: if `Matrix.circulant a`
is a real Hadamard matrix of order `n > 4`, then `(√n)⁻¹ • Matrix.circulant a` does not have
finite multiplicative order. -/
theorem not_isOfFinOrder_inv_sqrt_smul_circulant_real_hadamard {n : ℕ} (hn4 : 4 < n)
    {a : Fin n → ℝ} (hH : (Matrix.circulant a).IsHadamard) :
    ¬ IsOfFinOrder (((Real.sqrt n)⁻¹) • Matrix.circulant a) := by
  have hBH : (Matrix.circulant (fun i ↦ (a i : ℂ))).IsButsonHadamard 2 := by
    rw [← Matrix.map_circulant a Complex.ofReal]
    exact isButsonHadamard_two_map_ofReal_of_isHadamard hH
  intro hfin
  obtain ⟨m, hm_pos, hm_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  let U : Matrix (Fin n) (Fin n) ℝ := ((Real.sqrt n)⁻¹) • Matrix.circulant a
  let U' : Matrix (Fin n) (Fin n) ℂ :=
    ((Real.sqrt n : ℂ)⁻¹) • Matrix.circulant (fun i ↦ (a i : ℂ))
  have hU' : U' = U.map Complex.ofReal := by
    ext i j; simp [U, U', Matrix.map_apply, Matrix.smul_apply, Matrix.circulant_apply]
  have hpow : ∀ t : ℕ, U' ^ t = (U ^ t).map Complex.ofReal := fun t ↦ by
    induction t with
    | zero => ext i j; by_cases hij : i = j <;> simp [hij]
    | succ t ih => rw [pow_succ, pow_succ, ih, hU', ← map_mul_ofReal]
  exact not_isOfFinOrder_inv_sqrt_smul_circulant_fin_butsonTwo hn4 hBH <|
    isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm_pos, by
      rw [hpow, hm_pow]; ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]⟩

end RamanujanAbsAndCraigenKharaghani

/-! ### 3. Ryser's Conjecture and the Abelian Bent Root Property -/

section RyserAndAbelianBent

/-- **Ryser's circulant Hadamard conjecture**: every real circulant Hadamard matrix of positive
order `n` has order `n = 1` or `n = 4`. -/
def CirculantHadamardConjecture : Prop :=
  ∀ (n : ℕ) [NeZero n] (a : Fin n → ℝ), (Matrix.circulant a).IsHadamard → n = 1 ∨ n = 4

/-- Definitional unfolding of `Matrix.CirculantHadamardConjecture`. -/
theorem circulantHadamardConjecture_def :
    CirculantHadamardConjecture =
      (∀ (n : ℕ) [NeZero n] (a : Fin n → ℝ), (Matrix.circulant a).IsHadamard → n = 1 ∨ n = 4) := by
  rfl

/-- Unfolding equivalence for `Matrix.CirculantHadamardConjecture`. -/
@[simp, grind =]
theorem circulantHadamardConjecture_iff :
    CirculantHadamardConjecture ↔
      ∀ (n : ℕ) [NeZero n] (a : Fin n → ℝ), (Matrix.circulant a).IsHadamard → n = 1 ∨ n = 4 :=
  Iff.rfl

/-- **Abelian bent root property**: for every finite abelian group `G`, bijection
`e : G ≃ AddChar G ℂ`, and `abelianCharMatrixOn e`-bent vector `x` of phase order
`AddMonoid.exponent G`, every normalized DFT coordinate `((abelianCharMatrixOn e *ᵥ x) χ) / √|G|`
is a root of unity (`IsOfFinOrder`). -/
def AbelianBentRootProperty.{u} : Prop :=
  ∀ (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (e : G ≃ AddChar G ℂ) (x : G → ℂ),
    IsBentVector (AddMonoid.exponent G) (abelianCharMatrixOn e) x →
      ∀ χ : G,
        IsOfFinOrder (((abelianCharMatrixOn e *ᵥ x) χ) / (Real.sqrt (Fintype.card G) : ℂ))

/-- Definitional unfolding of `Matrix.AbelianBentRootProperty`. -/
theorem abelianBentRootProperty_def.{u} :
    AbelianBentRootProperty.{u} =
      (∀ (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G]
        (e : G ≃ AddChar G ℂ) (x : G → ℂ),
        IsBentVector (AddMonoid.exponent G) (abelianCharMatrixOn e) x → ∀ χ : G,
          IsOfFinOrder (((abelianCharMatrixOn e *ᵥ x) χ) / (Real.sqrt (Fintype.card G) : ℂ))) := by
  rfl

/-- Unfolding equivalence for `Matrix.AbelianBentRootProperty`. -/
@[simp, grind =]
theorem abelianBentRootProperty_iff.{u} :
    AbelianBentRootProperty.{u} ↔
      ∀ (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G]
        (e : G ≃ AddChar G ℂ) (x : G → ℂ),
        IsBentVector (AddMonoid.exponent G) (abelianCharMatrixOn e) x → ∀ χ : G,
          IsOfFinOrder (((abelianCharMatrixOn e *ᵥ x) χ) / (Real.sqrt (Fintype.card G) : ℂ)) :=
  Iff.rfl

private lemma fin_two_not_circulant_hadamard {a : Fin 2 → ℝ}
    (hH : (Matrix.circulant a).IsHadamard) : False := by
  have h01 : (Matrix.circulant a * (Matrix.circulant a)ᴴ) 0 1 = 0 := by
    simpa [Matrix.smul_apply, Matrix.one_apply] using
      congrFun (congrFun hH.mul_conjTranspose 0) 1
  have hsq : ∀ i : Fin 2, a i * a i = 1 := fun i ↦ by
    have hm := hH.apply_mem i 0
    rw [Matrix.circulant_apply, sub_zero, Unitary.mem_iff, star_trivial] at hm; exact hm.1
  simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, Matrix.circulant_apply,
    Fin.sum_univ_two] at h01
  have hsub : (0 - 0 : Fin 2) = 0 ∧ (1 - 0 : Fin 2) = 1 ∧
      (0 - 1 : Fin 2) = 1 ∧ (1 - 1 : Fin 2) = 0 := ⟨rfl, rfl, rfl, rfl⟩
  rw [hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2] at h01
  rcases mul_self_eq_one_iff.mp (hsq 0) with h0 | h0 <;>
    rcases mul_self_eq_one_iff.mp (hsq 1) with h1 | h1 <;> norm_num [h0, h1] at h01

private lemma fin_three_not_circulant_hadamard {a : Fin 3 → ℝ}
    (hH : (Matrix.circulant a).IsHadamard) : False := by
  have h4 := (isButsonHadamard_two_map_ofReal_of_isHadamard hH).four_dvd_card_of_two (by simp)
  norm_num at h4

private lemma isOfFinOrder_inv_sqrt_smul_circulant_of_forall_isOfFinOrder {n : ℕ} [NeZero n]
    (x : ZMod n → ℂ)
    (hfin : ∀ k : ZMod n,
      IsOfFinOrder (((fourierButsonMatrix n *ᵥ x) k) / (Real.sqrt n : ℂ))) :
    IsOfFinOrder (((Real.sqrt n : ℂ)⁻¹) • Matrix.circulant x) := by
  let U : Matrix (ZMod n) (ZMod n) ℂ := ((Real.sqrt n : ℂ)⁻¹) • Matrix.circulant x
  let F := fourierButsonMatrix n
  let d : ZMod n → ℂ := fun k ↦ (F *ᵥ x) (-k) / (Real.sqrt n : ℂ)
  let D := Matrix.diagonal d
  have hUF : U * F = F * D := by
    rw [Matrix.smul_mul, circulant_mul_fourierButsonMatrix x, ← Matrix.mul_smul]
    congr 1; ext i j; by_cases hij : i = j <;> simp [D, d, F, hij, div_eq_inv_mul]
  let M : ℕ := ∏ k : ZMod n, orderOf (d k)
  have hDM : D ^ M = 1 := by
    have hpow : ∀ t : ℕ, D ^ t = Matrix.diagonal (fun k ↦ d k ^ t) := fun t ↦ by
      induction t with
      | zero => ext i j; by_cases hij : i = j <;> simp [hij]
      | succ t ih => rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]; simp [pow_succ]
    rw [hpow M]; ext i j; by_cases hij : i = j
    · subst hij
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun k ↦ orderOf (d k)) (Finset.mem_univ i)
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [show M = orderOf (d i) * q from hq, pow_mul, pow_orderOf_eq_one, one_pow]
    · simp [hij]
  have hpowF : ∀ t : ℕ, U ^ t * F = F * D ^ t := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, Matrix.mul_assoc, hUF, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
        ← pow_succ]
  have hUM : (n : ℂ) • (U ^ M) = (n : ℂ) • (1 : Matrix (ZMod n) (ZMod n) ℂ) := by
    have hFF : F * Fᴴ = (n : ℂ) • 1 := fourierButsonMatrix_mul_conjTranspose n
    calc (n : ℂ) • (U ^ M) = U ^ M * (F * Fᴴ) := by rw [hFF, Matrix.mul_smul, Matrix.mul_one]
      _ = (U ^ M * F) * Fᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = (n : ℂ) • 1 := by rw [hpowF M, hDM, Matrix.mul_one, hFF]
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨M, Finset.prod_pos fun k _ ↦ (hfin (-k)).orderOf_pos,
    (smul_right_inj (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0)).mp hUM⟩

/-- Conditional implication: the abelian bent root property (in any universe `u`) implies Ryser's
circulant Hadamard conjecture. -/
theorem circulantHadamardConjecture_of_abelianBentRootProperty.{u} :
    AbelianBentRootProperty.{u} → CirculantHadamardConjecture := by
  intro hABR n _ a hH
  -- Step 1: Discharge orders `n ≤ 4` directly (`n = 1, 4` hold; `n = 2, 3` are impossible).
  rcases Nat.lt_trichotomy n 4 with hn4 | rfl | hn4
  · have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 := by have := NeZero.pos n; omega
    rcases hn_cases with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hH fin_two_not_circulant_hadamard
    · exact absurd hH fin_three_not_circulant_hadamard
  · exact Or.inr rfl
  · exfalso
    -- Step 2: Transport `a` to `ZMod n → ℂ` and lift `ZMod n` to universe `u`.
    let eFin : ZMod n ≃+* Fin n := (ZMod.finEquiv n).symm
    let aC : ZMod n → ℂ := fun i ↦ (a (eFin i) : ℂ)
    have hBH : (Matrix.circulant aC).IsButsonHadamard 2 := by
      rw [show Matrix.circulant aC = ((Matrix.circulant a).map Complex.ofReal).submatrix eFin eFin
        from by ext i j; simp [aC, Matrix.submatrix_apply, Matrix.map_apply,
          Matrix.circulant_apply, map_sub]]
      exact (isButsonHadamard_submatrix_equiv_iff eFin.toEquiv eFin.toEquiv).mpr
        (isButsonHadamard_two_map_ofReal_of_isHadamard hH)
    have h4dvd : 4 ∣ n := by
      simpa [ZMod.card] using hBH.four_dvd_card_of_two (by rw [ZMod.card]; omega)
    let f : ZMod n → AddChar (ZMod n) ℂ := fun i ↦ (ZMod.stdAddChar (N := n)).mulShift i
    let eChar : ZMod n ≃ AddChar (ZMod n) ℂ := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fun i j hij ↦ by
        have h1 : ZMod.stdAddChar i = ZMod.stdAddChar j := by
          simpa [f, AddChar.mulShift_apply] using
            congrArg (fun ψ : AddChar (ZMod n) ℂ ↦ ψ 1) hij
        exact ZMod.injective_stdAddChar h1, (AddChar.card_eq (α := ZMod n)).symm⟩)
    have hmat : abelianCharMatrixOn eChar = fourierButsonMatrix n := by
      ext i j; simp [abelianCharMatrixOn_apply, fourierButsonMatrix_apply, eChar, f]
    have hbentC : IsBentVector n (fourierButsonMatrix n) aC :=
      isBentVector_of_isButsonHadamard_circulant hBH (dvd_trans (by decide : 2 ∣ 4) h4dvd)
    let eAdd : ULift.{u} (ZMod n) ≃+ ZMod n :=
      { toFun := ULift.down, invFun := ULift.up,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    let eLift : ULift.{u} (ZMod n) ≃ AddChar (ULift.{u} (ZMod n)) ℂ :=
      { toFun := fun g ↦ (eChar g.down).compAddMonoidHom eAdd.toAddMonoidHom
        invFun := fun ψ ↦ ULift.up (eChar.symm (ψ.compAddMonoidHom eAdd.symm.toAddMonoidHom))
        left_inv := fun g ↦ by
          dsimp only
          have h1 : ((eChar g.down).compAddMonoidHom eAdd.toAddMonoidHom).compAddMonoidHom
              eAdd.symm.toAddMonoidHom = eChar g.down := by
            ext x; simp [eAdd]
          rw [h1, eChar.symm_apply_apply]
        right_inv := fun ψ ↦ by
          dsimp only
          rw [eChar.apply_symm_apply]
          ext x; simp [eAdd] }
    let aLift : ULift.{u} (ZMod n) → ℂ := fun g ↦ aC g.down
    have hexp : AddMonoid.exponent (ULift.{u} (ZMod n)) = n := by
      refine Nat.dvd_antisymm ?_ ?_
      · exact AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun g ↦
          ULift.ext (by change n • g.down = 0; simp)
      · have h0 := AddMonoid.exponent_nsmul_eq_zero (ULift.up (1 : ZMod n) : ULift.{u} (ZMod n))
        have h1 : ((AddMonoid.exponent (ULift.{u} (ZMod n)) : ℕ) : ZMod n) = 0 := by
          simpa [nsmul_eq_mul, mul_one] using congrArg ULift.down h0
        exact (ZMod.natCast_eq_zero_iff _ n).mp h1
    have hmatLift : abelianCharMatrixOn eLift =
        (fourierButsonMatrix n).submatrix ULift.down ULift.down := by
      ext i j
      have he : eChar i.down j.down = fourierButsonMatrix n i.down j.down := by
        simpa [abelianCharMatrixOn_apply] using congrFun (congrFun hmat i.down) j.down
      simpa [abelianCharMatrixOn_apply, eLift, eAdd] using he
    have hmulLift : ∀ g : ULift.{u} (ZMod n),
        (abelianCharMatrixOn eLift *ᵥ aLift) g = (fourierButsonMatrix n *ᵥ aC) g.down := by
      intro g
      simp only [Matrix.mulVec, dotProduct, hmatLift, Matrix.submatrix_apply, aLift]
      exact Equiv.sum_comp Equiv.ulift (fun k ↦ fourierButsonMatrix n g.down k * aC k)
    have hbentG : IsBentVector (AddMonoid.exponent (ULift.{u} (ZMod n)))
        (abelianCharMatrixOn eLift) aLift := by
      rw [hexp]
      refine ⟨?_, fun i ↦ hbentC.pow_eq_one i.down, fun i ↦ ?_⟩
      · rw [hmatLift]
        exact (isButsonHadamard_submatrix_equiv_iff Equiv.ulift Equiv.ulift).mpr
          (isButsonHadamard_fourierButsonMatrix n)
      · rw [hmulLift i, Fintype.card_ulift]; exact hbentC.norm_mulVec i.down
    -- Step 3: Apply `AbelianBentRootProperty.{u}` and contradict Craigen–Kharaghani Lemma 4.
    exact not_isOfFinOrder_inv_sqrt_smul_circulant_butsonTwo hn4 hBH
      (isOfFinOrder_inv_sqrt_smul_circulant_of_forall_isOfFinOrder aC fun k ↦ by
        have hroot := hABR (ULift.{u} (ZMod n)) eLift aLift hbentG (ULift.up k)
        rwa [hmulLift (ULift.up k), Fintype.card_ulift, ZMod.card] at hroot)

end RyserAndAbelianBent

/-! ### 4. Small-Order and Sharpness Witnesses -/

section SmallOrderAndSharpness

/-- No real circulant Hadamard matrix exists of order `2`. -/
theorem not_exists_circulant_hadamard_fin_two :
    ¬ ∃ a : Fin 2 → ℝ, (Matrix.circulant a).IsHadamard :=
  fun ⟨_, hH⟩ ↦ fin_two_not_circulant_hadamard hH

/-- No real circulant Hadamard matrix exists of order `3`. -/
theorem not_exists_circulant_hadamard_fin_three :
    ¬ ∃ a : Fin 3 → ℝ, (Matrix.circulant a).IsHadamard :=
  fun ⟨_, hH⟩ ↦ fin_three_not_circulant_hadamard hH

/-- Sharpness witness for the Craigen–Kharaghani threshold `4 < n`: at order `n = 4`, the
symmetric circulant `BH(4, 2)` matrix generated by `![-1, 1, 1, 1]` satisfies
`((√4)⁻¹ • Matrix.circulant a) ^ 2 = 1`, and hence has finite multiplicative order. -/
theorem exists_circulant_butsonTwo_fin_four_isOfFinOrder :
    ∃ a : Fin 4 → ℂ,
      (Matrix.circulant a).IsButsonHadamard 2 ∧
        ((Real.sqrt 4 : ℂ)⁻¹ • Matrix.circulant a) ^ 2 = 1 ∧
        IsOfFinOrder ((Real.sqrt 4 : ℂ)⁻¹ • Matrix.circulant a) := by
  let a : Fin 4 → ℂ := ![-1, 1, 1, 1]
  have hBH : (Matrix.circulant a).IsButsonHadamard 2 := by
    refine IsButsonHadamard.of_mul_conjTranspose (by decide) (fun i j ↦ ?_) ?_
    · fin_cases i <;> fin_cases j <;> simp [a, Matrix.circulant_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [a, Matrix.mul_apply,
        conjTranspose_apply, Matrix.circulant_apply, Fin.sum_univ_four] <;> norm_num
  have hsq : ((Real.sqrt 4 : ℂ)⁻¹ • Matrix.circulant a) ^ 2 = 1 := by
    rw [show (Real.sqrt 4 : ℂ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, a, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.circulant_apply, Fin.sum_univ_four] <;> norm_num
  exact ⟨a, hBH, hsq, isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hsq⟩⟩

end SmallOrderAndSharpness

end Matrix
