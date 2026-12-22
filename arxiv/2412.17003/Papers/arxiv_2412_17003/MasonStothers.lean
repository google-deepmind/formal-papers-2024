/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Roni Con, arXiv:2412.17003v3 (CC-BY-4.0)
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roni Con, "Anonymous Shamir's
   Secret Sharing via Reed-Solomon Codes Against Permutations, Insertions, and Deletions",
   arXiv:2412.17003v3, 2024. Original paper copyright (c) 2024 Roni Con, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Positive-Characteristic Mason–Stothers Theorem (`thm:abc-poly`)

This module formalizes Theorem 5.5 (`thm:abc-poly`) of Con (arXiv:2412.17003v3), i.e., the
"Moreover part" of Proposition 5.2 in Vaserstein–Wheland (2003), *Vanishing polynomial sums*:

For `m ≥ 2` and `Y_0 = Y_1 + ... + Y_m` in `𝔽_p[X]` with `gcd(Y_0, ..., Y_m) = 1` and
`Y_1, ..., Y_m` linearly independent over `𝔽_p(X^p)`,
`deg(Y_0) + m(m - 1)/2 ≤ (m - 1) ∑_{j=0}^m ν(Y_j)`,
where `ν(Y_j)` is the number of distinct roots of `Y_j` (in `AlgebraicClosure (ZMod p)`)
whose multiplicity is not divisible by `p`.
-/

namespace Papers.arxiv_2412_17003

open Polynomial
open scoped Matrix

public section

/-- Number of distinct roots of `P : Polynomial (ZMod p)` in `AlgebraicClosure (ZMod p)` whose
multiplicity is not divisible by `p`. -/
@[expose] noncomputable def nu {p : ℕ} [Fact p.Prime] (P : Polynomial (ZMod p)) : ℕ :=
  letI := Classical.decEq (AlgebraicClosure (ZMod p))
  let K := AlgebraicClosure (ZMod p)
  let PK := P.map (algebraMap (ZMod p) K)
  (PK.roots.toFinset.filter fun α ↦ ¬ p ∣ PK.rootMultiplicity α).card

/-- Statement of **Theorem 5.5** (`thm:abc-poly`, Vaserstein–Wheland 2003, Prop. 5.2):
for `m ≥ 2` and coprime `Y_0 = Y_1 + ... + Y_m` in `𝔽_p[X]` with `Y_1, ..., Y_m` linearly
independent over `𝔽_p(X^p)`, `deg Y_0 + m(m - 1)/2 ≤ (m - 1) ∑ j, ν(Y_j)`. -/
@[expose] def MasonStothersProp (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∀ (Y : Fin (m + 1) → Polynomial (ZMod p)),
      Y 0 = ∑ j : Fin m, Y j.succ →
      (∀ d : Polynomial (ZMod p), (∀ j, d ∣ Y j) → IsUnit d) →
      (∀ c : Fin m → Polynomial (ZMod p),
        (∑ j : Fin m, (c j).comp (X ^ p) * Y j.succ = 0) → ∀ j, c j = 0) →
      (Y 0).natDegree + m * (m - 1) / 2 ≤ (m - 1) * ∑ j : Fin (m + 1), nu (Y j)

/-- In `(ZMod p)[X]`, `g.comp (X ^ p) = g ^ p`. -/
lemma comp_X_pow_eq_pow {p : ℕ} [Fact p.Prime] (g : Polynomial (ZMod p)) :
    g.comp (X ^ p) = g ^ p := by
  induction g using Polynomial.induction_on' with
  | add f₁ f₂ hf₁ hf₂ =>
    rw [Polynomial.add_comp, hf₁, hf₂, add_pow_char]
  | monomial n a =>
    rw [Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial,
      mul_pow, ← Polynomial.C_pow, ZMod.pow_card, ← pow_mul, ← pow_mul, mul_comm p n]

end

/-! ### Helper lemmas for `thm_abc_poly` -/

private lemma derivative_eq_zero_iff_comp {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) :
    derivative f = 0 ↔ ∃ g : Polynomial (ZMod p), f = g.comp (X ^ p) := by
  constructor
  · intro hderiv
    have hcoeff : ∀ n : ℕ, f.coeff n ≠ 0 → p ∣ n := by
      intro n hn
      cases n with
      | zero => exact dvd_zero p
      | succ k =>
        have hk : (derivative f).coeff k = 0 := by rw [hderiv, coeff_zero]
        rw [coeff_derivative] at hk
        have hcast : ((k + 1 : ℕ) : ZMod p) = 0 := by
          by_contra hnz
          push_cast at hnz
          exact hn (mul_eq_zero.mp hk |>.resolve_right hnz)
        rwa [ZMod.natCast_eq_zero_iff] at hcast
    let g : Polynomial (ZMod p) := ∑ i ∈ f.support, C (f.coeff i) * X ^ (i / p)
    refine ⟨g, ?_⟩
    conv_lhs => rw [as_sum_support_C_mul_X_pow f]
    simp only [g, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hdvd : p ∣ i := hcoeff i (mem_support_iff.mp hi)
    rw [← pow_mul, Nat.mul_div_cancel' hdvd]
  · rintro ⟨g, rfl⟩
    rw [comp_X_pow_eq_pow, derivative_pow]
    simp

/-- Formal derivative on `RatFunc (ZMod p)`. -/
private noncomputable def rfDeriv {p : ℕ} [Fact p.Prime] :
    RatFunc (ZMod p) → RatFunc (ZMod p) :=
  fun x ↦ algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (derivative x.num * x.denom -
    x.num * derivative x.denom) / (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) x.denom) ^ 2

private lemma rfDeriv_div {p : ℕ} [Fact p.Prime] (a b : Polynomial (ZMod p)) (hb : b ≠ 0) :
    rfDeriv (algebraMap _ (RatFunc (ZMod p)) a / algebraMap _ (RatFunc (ZMod p)) b) =
      algebraMap _ (RatFunc (ZMod p)) (derivative a * b - a * derivative b) /
        (algebraMap _ (RatFunc (ZMod p)) b) ^ 2 := by
  let x := algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) a /
    algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) b
  have hx_denom : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) x.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x)
  have hb' : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) b ≠ 0 :=
    RatFunc.algebraMap_ne_zero hb
  have heq : x.num * b = a * x.denom := by
    have h1 : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (x.num * b) =
        algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (a * x.denom) := by
      simp only [map_mul]
      have hx_eq : x = algebraMap _ (RatFunc (ZMod p)) x.num /
          algebraMap _ (RatFunc (ZMod p)) x.denom := (RatFunc.num_div_denom x).symm
      have hx_mul : x * algebraMap _ _ x.denom = algebraMap _ _ x.num := by
        conv_lhs => arg 1; rw [hx_eq]
        rw [div_mul_cancel₀ _ hx_denom]
      calc algebraMap _ _ x.num * algebraMap _ _ b
          = (x * algebraMap _ _ x.denom) * algebraMap _ _ b := by rw [hx_mul]
        _ = (x * algebraMap _ _ b) * algebraMap _ _ x.denom := by ring
        _ = algebraMap _ _ a * algebraMap _ _ x.denom := by
            dsimp [x]; rw [div_mul_cancel₀ _ hb']
    exact RatFunc.algebraMap_injective (K := ZMod p) h1
  have hderiv_eq : derivative (x.num * b) = derivative (a * x.denom) := congrArg derivative heq
  simp only [derivative_mul] at hderiv_eq
  have hpoly :
      (derivative x.num * x.denom - x.num * derivative x.denom) * b ^ 2 =
        (derivative a * b - a * derivative b) * x.denom ^ 2 := by
    linear_combination b * x.denom * hderiv_eq -
      (derivative b * x.denom + b * derivative x.denom) * heq
  rw [rfDeriv, div_eq_div_iff (pow_ne_zero 2 hx_denom) (pow_ne_zero 2 hb')]
  have := congrArg (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) hpoly
  simpa only [map_mul, map_pow] using this

private lemma rfDeriv_algebraMap {p : ℕ} [Fact p.Prime] (a : Polynomial (ZMod p)) :
    rfDeriv (algebraMap _ (RatFunc (ZMod p)) a) =
      algebraMap _ (RatFunc (ZMod p)) (derivative a) := by
  have h := rfDeriv_div a 1 one_ne_zero
  simp only [map_one, div_one, derivative_one, mul_zero, sub_zero, mul_one, one_pow] at h
  exact h

private lemma rfDeriv_zero {p : ℕ} [Fact p.Prime] :
    rfDeriv (0 : RatFunc (ZMod p)) = 0 := by
  simpa [map_zero, derivative_zero] using rfDeriv_algebraMap (p := p) 0

private lemma rfDeriv_add {p : ℕ} [Fact p.Prime] (x y : RatFunc (ZMod p)) :
    rfDeriv (x + y) = rfDeriv x + rfDeriv y := by
  have hx : x = algebraMap _ _ x.num / algebraMap _ _ x.denom := (RatFunc.num_div_denom x).symm
  have hy : y = algebraMap _ _ y.num / algebraMap _ _ y.denom := (RatFunc.num_div_denom y).symm
  have hdx : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  have hdy : y.denom ≠ 0 := RatFunc.denom_ne_zero y
  have hdx' : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) x.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero hdx
  have hdy' : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) y.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero hdy
  conv_lhs => rw [hx, hy, div_add_div _ _ hdx' hdy', ← map_mul, ← map_mul, ← map_add, ← map_mul]
  rw [rfDeriv_div _ _ (mul_ne_zero hdx hdy)]
  conv_rhs => rw [hx, hy, rfDeriv_div x.num x.denom hdx, rfDeriv_div y.num y.denom hdy]
  rw [div_add_div _ _ (pow_ne_zero 2 hdx') (pow_ne_zero 2 hdy'),
    div_eq_div_iff (pow_ne_zero 2 (RatFunc.algebraMap_ne_zero (mul_ne_zero hdx hdy)))
      (mul_ne_zero (pow_ne_zero 2 hdx') (pow_ne_zero 2 hdy'))]
  simp only [← map_pow, ← map_mul, ← map_add]
  congr 1
  simp only [derivative_add, derivative_mul]
  ring

private lemma rfDeriv_mul {p : ℕ} [Fact p.Prime] (x y : RatFunc (ZMod p)) :
    rfDeriv (x * y) = rfDeriv x * y + x * rfDeriv y := by
  have hx : x = algebraMap _ _ x.num / algebraMap _ _ x.denom := (RatFunc.num_div_denom x).symm
  have hy : y = algebraMap _ _ y.num / algebraMap _ _ y.denom := (RatFunc.num_div_denom y).symm
  have hdx : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  have hdy : y.denom ≠ 0 := RatFunc.denom_ne_zero y
  have hdx' : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) x.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero hdx
  have hdy' : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) y.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero hdy
  conv_lhs => rw [hx, hy, div_mul_div_comm, ← map_mul, ← map_mul]
  rw [rfDeriv_div _ _ (mul_ne_zero hdx hdy)]
  conv_rhs => rw [hx, hy, rfDeriv_div x.num x.denom hdx, rfDeriv_div y.num y.denom hdy]
  rw [div_mul_div_comm, div_mul_div_comm, div_add_div _ _
    (mul_ne_zero (pow_ne_zero 2 hdx') hdy') (mul_ne_zero hdx' (pow_ne_zero 2 hdy'))]
  rw [div_eq_div_iff (pow_ne_zero 2 (RatFunc.algebraMap_ne_zero (mul_ne_zero hdx hdy)))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hdx') hdy') (mul_ne_zero hdx' (pow_ne_zero 2 hdy')))]
  simp only [← map_pow, ← map_mul, ← map_add]
  congr 1
  simp only [derivative_mul]
  ring

private lemma rfDeriv_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → RatFunc (ZMod p)) :
    rfDeriv (∑ i ∈ s, f i) = ∑ i ∈ s, rfDeriv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rfDeriv_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, rfDeriv_add, ih]

private lemma rfDeriv_iterate_algebraMap {p : ℕ} [Fact p.Prime] (n : ℕ)
    (a : Polynomial (ZMod p)) :
    rfDeriv^[n] (algebraMap _ (RatFunc (ZMod p)) a) =
      algebraMap _ (RatFunc (ZMod p)) (derivative^[n] a) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply, rfDeriv_algebraMap, ih]

private lemma rfDeriv_eq_zero_imp {p : ℕ} [Fact p.Prime] (x : RatFunc (ZMod p))
    (hx : rfDeriv x = 0) :
    ∃ a b : Polynomial (ZMod p), b ≠ 0 ∧
      x = algebraMap _ (RatFunc (ZMod p)) (a.comp (X ^ p)) /
        algebraMap _ (RatFunc (ZMod p)) (b.comp (X ^ p)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hdx : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  have hnum : x = algebraMap _ (RatFunc (ZMod p)) (x.num * x.denom ^ (p - 1)) /
      algebraMap _ (RatFunc (ZMod p)) (x.denom ^ p) := by
    have hpow : x.denom ^ p = x.denom * x.denom ^ (p - 1) := by
      have h1p : (p - 1) + 1 = p := Nat.sub_add_cancel hp
      calc x.denom ^ p = x.denom ^ ((p - 1) + 1) := by rw [h1p]
        _ = x.denom * x.denom ^ (p - 1) := by rw [pow_succ']
    rw [hpow, map_mul, map_mul,
      mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero (pow_ne_zero _ hdx))]
    exact (RatFunc.num_div_denom x).symm
  have hx' := hx
  rw [hnum, rfDeriv_div _ _ (pow_ne_zero p hdx)] at hx'
  have hdenom_nz : (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (x.denom ^ p)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (RatFunc.algebraMap_ne_zero (pow_ne_zero p hdx))
  rw [div_eq_zero_iff] at hx'
  have hnum_z : derivative (x.num * x.denom ^ (p - 1)) * x.denom ^ p -
      x.num * x.denom ^ (p - 1) * derivative (x.denom ^ p) = 0 :=
    RatFunc.algebraMap_injective (K := ZMod p) (by simpa using hx'.resolve_right hdenom_nz)
  have hdp : derivative (x.denom ^ p) = 0 := by
    rw [derivative_pow]
    simp
  rw [hdp, mul_zero, sub_zero, mul_eq_zero] at hnum_z
  have hderiv_a : derivative (x.num * x.denom ^ (p - 1)) = 0 :=
    hnum_z.resolve_right (pow_ne_zero p hdx)
  obtain ⟨a, ha⟩ := (derivative_eq_zero_iff_comp _).mp hderiv_a
  refine ⟨a, x.denom, hdx, ?_⟩
  conv_rhs => rw [comp_X_pow_eq_pow, comp_X_pow_eq_pow]
  rw [← comp_X_pow_eq_pow a, ← ha]
  exact hnum

/-- Wronskian matrix of `m` rational functions over `ZMod p`. -/
private noncomputable def wronskianMat {p : ℕ} [Fact p.Prime] (m : ℕ)
    (v : Fin m → RatFunc (ZMod p)) : Matrix (Fin m) (Fin m) (RatFunc (ZMod p)) :=
  fun i j ↦ rfDeriv^[i.val] (v j)

/-- Wronskian matrix of `m` polynomials over `ZMod p`. -/
private noncomputable def polyWronskian {p : ℕ} [Fact p.Prime] (m : ℕ)
    (Y : Fin m → Polynomial (ZMod p)) : Matrix (Fin m) (Fin m) (Polynomial (ZMod p)) :=
  fun i j ↦ derivative^[i.val] (Y j)

private lemma wronskian_det_eq_zero_imp_dep {p : ℕ} [Fact p.Prime] :
    ∀ (m : ℕ) (v : Fin m → RatFunc (ZMod p)),
      (wronskianMat m v).det = 0 →
      ∃ c : Fin m → Polynomial (ZMod p), (∃ j, c j ≠ 0) ∧
        ∑ j : Fin m, algebraMap _ (RatFunc (ZMod p)) ((c j).comp (X ^ p)) * v j = 0 := by
  intro m
  induction m with
  | zero =>
    intro v hdet
    simp [Matrix.det_fin_zero] at hdet
  | succ m ih =>
    intro v hdet
    let vsub : Fin m → RatFunc (ZMod p) := fun j ↦ v j.castSucc
    by_cases hsub : (wronskianMat m vsub).det = 0
    · obtain ⟨c, ⟨j0, hj0⟩, hsum⟩ := ih vsub hsub
      refine ⟨Fin.snoc c 0, ⟨j0.castSucc, by simp [hj0]⟩, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Polynomial.zero_comp, map_zero, zero_mul,
        add_zero]
      exact hsum
    · obtain ⟨w, hw_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have hw_last : w (Fin.last m) ≠ 0 := by
        intro hw0
        have hwsub_ne : (fun j : Fin m ↦ w j.castSucc) ≠ 0 := by
          intro h0
          apply hw_ne
          ext j
          induction j using Fin.lastCases with
          | last => simp [hw0]
          | cast k => simpa using congrFun h0 k
        have hmul_sub : (wronskianMat m vsub) *ᵥ (fun j : Fin m ↦ w j.castSucc) = 0 := by
          ext i
          have hi := congrFun hmul i.castSucc
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi ⊢
          rw [Fin.sum_univ_castSucc, hw0, mul_zero, add_zero] at hi
          exact hi
        exact hwsub_ne (Matrix.eq_zero_of_mulVec_eq_zero hsub hmul_sub)
      let u : Fin m → RatFunc (ZMod p) := fun j ↦ w j.castSucc / w (Fin.last m)
      have hu_eq : ∀ i : Fin (m + 1),
          ∑ j : Fin m, rfDeriv^[i.val] (v j.castSucc) * u j +
            rfDeriv^[i.val] (v (Fin.last m)) = 0 := by
        intro i
        have hi := congrFun hmul i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, wronskianMat] at hi
        rw [Fin.sum_univ_castSucc] at hi
        have hdiv := congrArg (· / w (Fin.last m)) hi
        rw [zero_div, add_div, mul_div_cancel_right₀ _ hw_last,
          div_eq_mul_inv, Finset.sum_mul] at hdiv
        simpa only [u, div_eq_mul_inv, mul_assoc] using hdiv
      have hdu : ∀ i : Fin m,
          ∑ j : Fin m, rfDeriv^[i.val] (v j.castSucc) * rfDeriv (u j) = 0 := by
        intro i
        have h1' : rfDeriv (∑ j : Fin m, rfDeriv^[i.val] (v j.castSucc) * u j +
            rfDeriv^[i.val] (v (Fin.last m))) = 0 := by
          simpa [rfDeriv_zero] using congrArg rfDeriv (hu_eq i.castSucc)
        rw [rfDeriv_add, rfDeriv_sum] at h1'
        simp only [rfDeriv_mul, ← Function.iterate_succ_apply'] at h1'
        have h2 := hu_eq i.succ
        simp only [Fin.val_succ] at h2
        rw [Finset.sum_add_distrib] at h1'
        linear_combination h1' - h2
      have hmul_du : (wronskianMat m vsub) *ᵥ (fun j ↦ rfDeriv (u j)) = 0 := by
        ext i
        exact hdu i
      have hdu_zero : ∀ j : Fin m, rfDeriv (u j) = 0 :=
        fun j ↦ congrFun (Matrix.eq_zero_of_mulVec_eq_zero hsub hmul_du) j
      choose a b hb_nz hub using fun j ↦ rfDeriv_eq_zero_imp (u j) (hdu_zero j)
      let B : Polynomial (ZMod p) := ∏ j : Fin m, b j
      have hB_nz : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hb_nz j
      let c : Fin (m + 1) → Polynomial (ZMod p) :=
        Fin.snoc (fun j : Fin m ↦ a j * ∏ k ∈ Finset.univ.erase j, b k) B
      refine ⟨c, ⟨Fin.last m, by simp [c, hB_nz]⟩, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [c, Fin.snoc_castSucc, Fin.snoc_last]
      have hB_comp : B.comp (X ^ p) = ∏ j : Fin m, (b j).comp (X ^ p) := by
        simp [B, comp_X_pow_eq_pow, ← Finset.prod_pow]
      have hterm : ∀ j : Fin m,
          algebraMap _ (RatFunc (ZMod p))
            ((a j * ∏ k ∈ Finset.univ.erase j, b k).comp (X ^ p)) * v j.castSucc =
          algebraMap _ (RatFunc (ZMod p)) (B.comp (X ^ p)) * (v j.castSucc * u j) := by
        intro j
        rw [hub j, Polynomial.mul_comp, map_mul, hB_comp]
        have hprod : (∏ k ∈ Finset.univ.erase j, b k).comp (X ^ p) * (b j).comp (X ^ p) =
            ∏ k : Fin m, (b k).comp (X ^ p) := by
          rw [comp_X_pow_eq_pow, comp_X_pow_eq_pow, ← mul_pow,
            Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
          simp [comp_X_pow_eq_pow, ← Finset.prod_pow]
        have hbj' :
            algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))
              ((b j).comp (X ^ p)) ≠ 0 :=
          RatFunc.algebraMap_ne_zero (by rw [comp_X_pow_eq_pow]; exact pow_ne_zero p (hb_nz j))
        have hprod' :
            algebraMap _ (RatFunc (ZMod p)) ((∏ k ∈ Finset.univ.erase j, b k).comp (X ^ p)) *
              algebraMap _ (RatFunc (ZMod p)) ((b j).comp (X ^ p)) =
            ∏ k : Fin m, algebraMap _ (RatFunc (ZMod p)) ((b k).comp (X ^ p)) := by
          rw [← map_mul, hprod, map_prod]
        calc algebraMap _ _ ((a j).comp (X ^ p)) *
              algebraMap _ _ ((∏ k ∈ Finset.univ.erase j, b k).comp (X ^ p)) * v j.castSucc
            = (algebraMap _ _ ((∏ k ∈ Finset.univ.erase j, b k).comp (X ^ p)) *
                algebraMap _ _ ((b j).comp (X ^ p))) *
              (v j.castSucc * (algebraMap _ _ ((a j).comp (X ^ p)) /
                algebraMap _ _ ((b j).comp (X ^ p)))) := by
                field_simp [hbj']
          _ = algebraMap _ _ (∏ k : Fin m, (b k).comp (X ^ p)) *
              (v j.castSucc * (algebraMap _ _ ((a j).comp (X ^ p)) /
                algebraMap _ _ ((b j).comp (X ^ p)))) := by
                rw [hprod', ← map_prod]
      simp_rw [hterm, ← Finset.mul_sum]
      have h0 := hu_eq 0
      simp only [Fin.val_zero, Function.iterate_zero, id_eq] at h0
      calc algebraMap _ _ (B.comp (X ^ p)) * ∑ j : Fin m, v j.castSucc * u j +
            algebraMap _ _ (B.comp (X ^ p)) * v (Fin.last m)
          = algebraMap _ _ (B.comp (X ^ p)) *
              (∑ j : Fin m, v j.castSucc * u j + v (Fin.last m)) := by ring
        _ = algebraMap _ _ (B.comp (X ^ p)) * 0 := by rw [h0]
        _ = 0 := mul_zero _

private lemma polyWronskian_ne_zero {p : ℕ} [Fact p.Prime] {m : ℕ}
    (Y : Fin m → Polynomial (ZMod p))
    (hind : ∀ c : Fin m → Polynomial (ZMod p),
      (∑ j : Fin m, (c j).comp (X ^ p) * Y j = 0) → ∀ j, c j = 0) :
    (polyWronskian m Y).det ≠ 0 := by
  intro hdet
  let v : Fin m → RatFunc (ZMod p) := fun j ↦ algebraMap _ _ (Y j)
  have hdet' : (wronskianMat m v).det = 0 := by
    have hmat : wronskianMat m v =
        RingHom.mapMatrix (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))
          (polyWronskian m Y) := by
      ext i j
      simp [wronskianMat, polyWronskian, v, rfDeriv_iterate_algebraMap]
    rw [hmat, ← RingHom.map_det, hdet, map_zero]
  obtain ⟨c, ⟨j0, hj0⟩, hsum⟩ := wronskian_det_eq_zero_imp_dep m v hdet'
  have hsum_poly : ∑ j : Fin m, (c j).comp (X ^ p) * Y j = 0 := by
    apply RatFunc.algebraMap_injective (K := ZMod p)
    simpa [v] using hsum
  exact hj0 (hind c hsum_poly j0)

private lemma natDegree_iterate_derivative_le {R : Type*} [CommRing R] (k : ℕ)
    (f : Polynomial R) :
    (derivative^[k] f).natDegree ≤ f.natDegree - k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 := (ih (derivative f)).trans (Nat.sub_le_sub_right (natDegree_derivative_le f) k)
    rwa [Nat.sub_sub, add_comm] at h1

private lemma iterate_derivative_eq_zero_of_natDegree_lt {R : Type*} [CommRing R] {k : ℕ}
    {f : Polynomial R} (hk : f.natDegree < k) :
    derivative^[k] f = 0 := by
  induction k generalizing f with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases hf : f.natDegree = 0
    · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hf
      simp
    · exact ih (by have := natDegree_derivative_le f; omega)

private lemma sum_fin_val (m : ℕ) : ∑ i : Fin m, i.val = m * (m - 1) / 2 := by
  have h2 : 2 * ∑ i : Fin m, i.val = m * (m - 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      cases m with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
  exact (Nat.div_eq_of_eq_mul_right two_pos h2.symm).symm

private lemma polyWronskian_natDegree_le {p : ℕ} [Fact p.Prime] {m : ℕ}
    (Y : Fin m → Polynomial (ZMod p))
    (hdet : (polyWronskian m Y).det ≠ 0) :
    (polyWronskian m Y).det.natDegree + m * (m - 1) / 2 ≤ ∑ j : Fin m, (Y j).natDegree := by
  rw [Matrix.det_apply'] at hdet ⊢
  have hterm_nz : ∃ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : Polynomial (ZMod p)) *
        ∏ i : Fin m, polyWronskian m Y (σ i) i ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hdet (Finset.sum_eq_zero fun σ _ ↦ by simpa [zsmul_eq_mul] using h0 σ)
  obtain ⟨σ₀, hσ₀⟩ := hterm_nz
  have hprod₀ : ∀ i : Fin m, polyWronskian m Y (σ₀ i) i ≠ 0 := by
    intro i hi
    apply hσ₀
    rw [Finset.prod_eq_zero (f := fun j ↦ polyWronskian m Y (σ₀ j) j)
      (Finset.mem_univ i) hi, mul_zero]
  have hle_sum : m * (m - 1) / 2 ≤ ∑ j : Fin m, (Y j).natDegree := by
    have h1 : ∀ i : Fin m, (σ₀ i).val ≤ (Y i).natDegree := by
      intro i
      by_contra hlt
      push Not at hlt
      exact hprod₀ i (iterate_derivative_eq_zero_of_natDegree_lt hlt)
    calc m * (m - 1) / 2 = ∑ i : Fin m, i.val := (sum_fin_val m).symm
      _ = ∑ i : Fin m, (σ₀ i).val := (Equiv.sum_comp σ₀ (fun x : Fin m ↦ x.val)).symm
      _ ≤ ∑ i : Fin m, (Y i).natDegree := Finset.sum_le_sum fun i _ ↦ h1 i
  have hdeg_le : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))),
      (((Equiv.Perm.sign σ : ℤ) : Polynomial (ZMod p)) *
        ∏ i : Fin m, polyWronskian m Y (σ i) i).natDegree ≤
        (∑ j : Fin m, (Y j).natDegree) - m * (m - 1) / 2 := by
    intro σ _
    by_cases hprod : ∏ i : Fin m, polyWronskian m Y (σ i) i = 0
    · simp [hprod]
    · have hfac : ∀ i : Fin m, polyWronskian m Y (σ i) i ≠ 0 := fun i hi ↦
        hprod (Finset.prod_eq_zero (f := fun j ↦ polyWronskian m Y (σ j) j) (Finset.mem_univ i) hi)
      have hle_i : ∀ i : Fin m, (σ i).val ≤ (Y i).natDegree := fun i ↦ by
        by_contra hlt; push Not at hlt
        exact hfac i (iterate_derivative_eq_zero_of_natDegree_lt hlt)
      have hsmul : (((Equiv.Perm.sign σ : ℤ) : Polynomial (ZMod p)) *
            ∏ i : Fin m, polyWronskian m Y (σ i) i).natDegree ≤
          (∏ i : Fin m, polyWronskian m Y (σ i) i).natDegree := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      refine hsmul.trans ((natDegree_prod_le _ _).trans ?_)
      have hsub_sum : ∑ i : Fin m, (polyWronskian m Y (σ i) i).natDegree ≤
          ∑ i : Fin m, ((Y i).natDegree - (σ i).val) :=
        Finset.sum_le_sum fun i _ ↦ natDegree_iterate_derivative_le (σ i).val (Y i)
      refine hsub_sum.trans ?_
      have hadd : ∑ i : Fin m, ((Y i).natDegree - (σ i).val) + ∑ i : Fin m, (σ i).val =
          ∑ i : Fin m, (Y i).natDegree := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle_i i)
      have hσ_sum : ∑ i : Fin m, (σ i).val = m * (m - 1) / 2 := by
        rw [Equiv.sum_comp σ (fun x : Fin m ↦ x.val), sum_fin_val]
      omega
  have hsum_deg := natDegree_sum_le_of_forall_le
    (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
    (f := fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : Polynomial (ZMod p)) *
      ∏ i : Fin m, polyWronskian m Y (σ i) i)
    hdeg_le
  exact Nat.add_le_of_le_sub hle_sum hsum_deg

private lemma polyWronskian_swap_zero {p : ℕ} [Fact p.Prime] {m : ℕ}
    (Y : Fin (m + 1) → Polynomial (ZMod p))
    (hY0 : Y 0 = ∑ j : Fin m, Y j.succ) (j₀ : Fin (m + 1)) :
    ∃ u : (Polynomial (ZMod p))ˣ,
      (polyWronskian m (fun j ↦ Y (j₀.succAbove j))).det =
        u * (polyWronskian m (fun j ↦ Y j.succ)).det := by
  rcases Fin.eq_zero_or_eq_succ j₀ with rfl | ⟨r, rfl⟩
  · refine ⟨1, ?_⟩
    simp
  · let M := polyWronskian m (fun j ↦ Y j.succ)
    have : NeZero m := ⟨by have := r.isLt; omega⟩
    let col0 : Fin m → Polynomial (ZMod p) := fun i ↦ derivative^[i.val] (Y 0)
    have hcol0 : col0 = ∑ j : Fin m, fun i ↦ M i j := by
      funext i
      simp only [col0, M, polyWronskian, hY0, Finset.sum_apply]
      clear hY0
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        clear ih ha
        induction i.val with
        | zero => simp
        | succ k ihk => simp only [Function.iterate_succ_apply', derivative_add, ihk]
    have hdet_update : (M.updateCol r col0).det = M.det := by
      have hsum : col0 = M.col r + ∑ j ∈ Finset.univ.erase r, M.col j := by
        rw [hcol0, Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        rfl
      rw [hsum, Matrix.det_updateCol_add]
      have h0 : ∀ s : Finset (Fin m), r ∉ s →
          (M.updateCol r (∑ j ∈ s, M.col j)).det = 0 := by
        intro s hs
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty, Matrix.det_apply']
          refine Finset.sum_eq_zero fun σ _ ↦ ?_
          rw [Finset.prod_eq_zero (i := r) (Finset.mem_univ r) (by simp), mul_zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Matrix.det_updateCol_add,
            ih (fun h ↦ hs (Finset.mem_insert_of_mem h)), add_zero]
          have har : a ≠ r := fun h ↦ hs (h ▸ Finset.mem_insert_self a s)
          exact Matrix.det_zero_of_column_eq har (fun k ↦ by simp [har])
      rw [h0 _ (Finset.notMem_erase r _), add_zero]
      congr 1
      ext i j
      by_cases h : j = r <;> simp [h]
    let Y' : Fin m → Polynomial (ZMod p) := Function.update (fun j ↦ Y j.succ) r (Y 0)
    have hM' : M.updateCol r col0 = polyWronskian m Y' := by
      ext i j
      by_cases h : j = r <;> simp [M, col0, Y', polyWronskian, h]
    let e : Fin m ≃ Fin m :=
      { toFun := fun j ↦
          if h0 : j.val = 0 then r
          else if hlt : j.val ≤ r.val then ⟨j.val - 1, by omega⟩
          else j
        invFun := fun k ↦
          if hkr : k = r then ⟨0, by omega⟩
          else if hklt : k.val < r.val then ⟨k.val + 1, by omega⟩
          else k
        left_inv := fun j ↦ by
          ext
          by_cases h0 : j.val = 0
          · simp [h0]
          · by_cases hlt : j.val ≤ r.val
            · have hne : (⟨j.val - 1, by omega⟩ : Fin m) ≠ r := by
                intro heq; have h := congrArg Fin.val heq; change j.val - 1 = r.val at h; omega
              have hlt' : (⟨j.val - 1, by omega⟩ : Fin m).val < r.val := by
                change j.val - 1 < r.val; omega
              simp only [h0, hlt, ↓reduceDIte, hne, hlt']
              change j.val - 1 + 1 = j.val
              omega
            · have hne : j ≠ r := by intro heq; subst heq; exact hlt le_rfl
              have hnotlt : ¬ j.val < r.val := by omega
              simp [h0, hlt, hne, hnotlt]
        right_inv := fun k ↦ by
          ext
          by_cases hkr : k = r
          · simp [hkr]
          · have hkr' : k.val ≠ r.val := fun h ↦ hkr (Fin.ext h)
            by_cases hklt : k.val < r.val
            · simp [hkr, hklt, show k.val + 1 ≤ r.val by omega]
            · have hnotle : ¬ k.val ≤ r.val := by omega
              have hne0 : k.val ≠ 0 := by omega
              simp [hkr, hklt, hne0, hnotle] }
    have hY'_eq : ∀ j : Fin m, Y (r.succ.succAbove j) = Y' (e j) := by
      intro j
      dsimp only [e]
      by_cases h0 : j.val = 0
      · have hj0 : j = 0 := Fin.ext h0
        simp only [Equiv.coe_fn_mk, hj0, Fin.val_zero, ↓reduceDIte, Y', Function.update_self]
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]
        rfl
      · by_cases hlt : j.val ≤ r.val
        · have hj_lt : j.castSucc < r.succ := by simp [Fin.lt_def]; omega
          have he_ne : (⟨j.val - 1, by omega⟩ : Fin m) ≠ r := by
            intro heq; have h := congrArg Fin.val heq; change j.val - 1 = r.val at h; omega
          simp only [Equiv.coe_fn_mk, h0, ↓reduceDIte, hlt, Y', Function.update_of_ne he_ne]
          congr 1
          rw [Fin.succAbove_of_castSucc_lt _ _ hj_lt]
          ext
          simp only [Fin.val_castSucc, Fin.val_succ]
          omega
        · have hj_ge : r.succ ≤ j.castSucc := by simp [Fin.le_def]; omega
          have he_ne : j ≠ r := by intro heq; subst heq; exact hlt le_rfl
          simp only [Equiv.coe_fn_mk, h0, ↓reduceDIte, hlt, Y', Function.update_of_ne he_ne]
          congr 1
          rw [Fin.succAbove_of_le_castSucc _ _ hj_ge]
    have hmat_perm : polyWronskian m (fun j ↦ Y (r.succ.succAbove j)) =
        ((polyWronskian m Y')ᵀ.submatrix e id)ᵀ := by
      ext i j
      simp [polyWronskian, hY'_eq]
    refine ⟨Units.map (Int.castRingHom (Polynomial (ZMod p))).toMonoidHom (Equiv.Perm.sign e), ?_⟩
    rw [hmat_perm, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose,
      ← hM', hdet_update]
    simp [M]

private lemma dvd_iterate_derivative_of_char_dvd {p : ℕ}
    {K : Type*} [Field K] [CharP K p] (α : K) (P : Polynomial K)
    (hdvd : p ∣ P.rootMultiplicity α) (k : ℕ) :
    (X - C α) ^ P.rootMultiplicity α ∣ derivative^[k] P := by
  obtain ⟨t, ht⟩ := hdvd
  have hderiv0 : derivative ((X - C α) ^ P.rootMultiplicity α) = 0 := by
    rw [ht, pow_mul', derivative_pow]
    have hp0 : (p : Polynomial K) = 0 := by simp [CharP.cast_eq_zero]
    simp
  induction k with
  | zero => exact pow_rootMultiplicity_dvd P α
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨R, hR⟩ := ih
    rw [hR, derivative_mul, hderiv0, zero_mul, zero_add]
    exact dvd_mul_right _ _

private lemma dvd_iterate_derivative_sub {K : Type*} [Field K] (α : K) (P : Polynomial K)
    (k : ℕ) :
    (X - C α) ^ (P.rootMultiplicity α - k) ∣ derivative^[k] P := by
  induction k with
  | zero => simpa using pow_rootMultiplicity_dvd P α
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨R, hR⟩ := ih
    rw [hR]
    by_cases h0 : P.rootMultiplicity α - k = 0
    · have h0' : P.rootMultiplicity α - (k + 1) = 0 := by omega
      simp [h0']
    · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have ht' : P.rootMultiplicity α - (k + 1) = t := by omega
      rw [ht, ht', derivative_mul, derivative_pow, derivative_X_sub_C, mul_one]
      have hd1 : (X - C α) ^ t ∣
          ((↑(t + 1) : Polynomial K) * (X - C α) ^ t) * R :=
        dvd_mul_of_dvd_left (dvd_mul_left _ _) R
      have hd2 : (X - C α) ^ t ∣ (X - C α) ^ (t + 1) * derivative R :=
        dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ t)) _
      exact dvd_add hd1 hd2

private lemma polyWronskian_rootMultiplicity_ge {p : ℕ} [Fact p.Prime] {m : ℕ}
    (Z : Fin m → Polynomial (ZMod p)) (α : AlgebraicClosure (ZMod p)) :
    (X - C α) ^ (∑ s : Fin m,
        let e := ((Z s).map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).rootMultiplicity α
        if p ∣ e then e else e - (m - 1)) ∣
      ((polyWronskian m Z).det).map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) := by
  let K := AlgebraicClosure (ZMod p)
  let ι := algebraMap (ZMod p) K
  have hchar : CharP K p := charP_of_injective_ringHom (RingHom.injective ι) p
  rw [Matrix.det_apply', Polynomial.map_sum]
  refine Finset.dvd_sum fun σ _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_prod]
  have hfac : ∀ s : Fin m,
      (X - C α) ^ (let e := ((Z s).map ι).rootMultiplicity α
        if p ∣ e then e else e - (m - 1)) ∣
      ((polyWronskian m Z) (σ s) s).map ι := by
    intro s
    simp only [polyWronskian]
    have hcomm : (derivative^[(σ s).val] (Z s)).map ι =
        derivative^[(σ s).val] ((Z s).map ι) := by
      induction (σ s).val with
      | zero => simp
      | succ k ih => simp only [Function.iterate_succ_apply', ← Polynomial.derivative_map, ih]
    rw [hcomm]
    by_cases hdvd : p ∣ ((Z s).map ι).rootMultiplicity α
    · simp only [hdvd, ↓reduceIte]
      exact dvd_iterate_derivative_of_char_dvd α ((Z s).map ι) hdvd (σ s).val
    · simp only [hdvd, ↓reduceIte]
      have hle : ((Z s).map ι).rootMultiplicity α - (m - 1) ≤
          ((Z s).map ι).rootMultiplicity α - (σ s).val := by
        have hlt : (σ s).val < m := (σ s).isLt
        omega
      exact (pow_dvd_pow (X - C α) hle).trans (dvd_iterate_derivative_sub α ((Z s).map ι) (σ s).val)
  have hprod_dvd : (∏ s : Fin m, (X - C α) ^ (let e := ((Z s).map ι).rootMultiplicity α
        if p ∣ e then e else e - (m - 1))) ∣
      ∏ s : Fin m, ((polyWronskian m Z) (σ s) s).map ι :=
    Finset.prod_dvd_prod_of_dvd _ _ (fun s _ ↦ hfac s)
  rw [Finset.prod_pow_eq_pow_sum] at hprod_dvd
  exact dvd_mul_of_dvd_right hprod_dvd _

public section

/-- **Theorem 5.5** (`thm:abc-poly`, Vaserstein–Wheland 2003, Prop. 5.2 "Moreover part"):
Positive-characteristic Mason–Stothers theorem for `m ≥ 2` polynomials over `ZMod p`. -/
theorem thm_abc_poly (p : ℕ) [Fact p.Prime] : MasonStothersProp p := by
  classical
  intro m hm Y hY0 hcop hind
  have hY_ne : ∀ j : Fin (m + 1), Y j ≠ 0 := by
    intro j hj
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨r, rfl⟩
    · have h10 : (1 : (ZMod p)[X]) = 0 := hind (fun _ ↦ 1) (by simp [← hY0, hj]) ⟨0, by omega⟩
      exact one_ne_zero h10
    · have h0 := hind (Pi.single r 1) (by
        rw [Finset.sum_eq_single r]
        · simp [hj]
        · intro s _ hs; simp [Pi.single_eq_of_ne hs]
        · intro h; exact absurd (Finset.mem_univ r) h) r
      simp at h0
  let W := (polyWronskian m (fun j ↦ Y j.succ)).det
  have hW_ne : W ≠ 0 := polyWronskian_ne_zero (fun j ↦ Y j.succ) hind
  have hW_deg : W.natDegree + m * (m - 1) / 2 ≤ ∑ j : Fin m, (Y j.succ).natDegree :=
    polyWronskian_natDegree_le (fun j ↦ Y j.succ) hW_ne
  let K := AlgebraicClosure (ZMod p)
  let ι := algebraMap (ZMod p) K
  have hι_inj : Function.Injective ι := RingHom.injective ι
  have hWK_ne : W.map ι ≠ 0 := Polynomial.map_ne_zero hW_ne
  have hnot_all_root : ∀ α : K, ∃ j₀ : Fin (m + 1), ¬ (X - C α ∣ (Y j₀).map ι) := by
    intro α
    by_contra hall
    push Not at hall
    have hmin_dvd : ∀ j : Fin (m + 1), minpoly (ZMod p) α ∣ Y j := by
      intro j
      refine minpoly.dvd (ZMod p) α ?_
      have hroot : ((Y j).map ι).IsRoot α := (dvd_iff_isRoot.mp (hall j))
      simpa [IsRoot, eval_map, aeval_def] using hroot
    have hunit : IsUnit (minpoly (ZMod p) α) := hcop (minpoly (ZMod p) α) hmin_dvd
    have hirr : Irreducible (minpoly (ZMod p) α) :=
      minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
    exact hirr.not_isUnit hunit
  have hmult_ge : ∀ α : K,
      (∑ j : Fin (m + 1),
        ((((Y j).map ι).rootMultiplicity α : ℤ) -
          (m - 1 : ℤ) * (if p ∣ ((Y j).map ι).rootMultiplicity α then 0 else 1))) ≤
      ((W.map ι).rootMultiplicity α : ℤ) := by
    intro α
    obtain ⟨j₀, hj₀⟩ := hnot_all_root α
    obtain ⟨u, hu⟩ := polyWronskian_swap_zero Y hY0 j₀
    let Z : Fin m → Polynomial (ZMod p) := fun j ↦ Y (j₀.succAbove j)
    have hdvd_Z := polyWronskian_rootMultiplicity_ge Z α
    have hu_map : ((polyWronskian m Z).det).map ι = (u.val.map ι) * (W.map ι) := by
      have := congrArg (Polynomial.map ι) hu
      simpa [Z, W] using this
    have hu_unit : IsUnit (u.val.map ι) := (u.isUnit.map (Polynomial.mapRingHom ι))
    have hdvd_W : (X - C α) ^ (∑ s : Fin m,
        let e := ((Z s).map ι).rootMultiplicity α
        if p ∣ e then e else e - (m - 1)) ∣ W.map ι := by
      rw [← hu_unit.dvd_mul_left]
      change _ ∣ (u.val.map ι) * (W.map ι)
      rw [← hu_map]
      exact hdvd_Z
    have hle_nat : (∑ s : Fin m,
        let e := ((Z s).map ι).rootMultiplicity α
        if p ∣ e then e else e - (m - 1)) ≤ (W.map ι).rootMultiplicity α :=
      (le_rootMultiplicity_iff hWK_ne).mpr hdvd_W
    have hj₀_mult : ((Y j₀).map ι).rootMultiplicity α = 0 := by
      rw [rootMultiplicity_eq_zero_iff]
      intro hroot
      exact absurd (dvd_iff_isRoot.mpr hroot) hj₀
    have hsum_eq :
        ∑ j : Fin (m + 1),
          (let e := ((Y j).map ι).rootMultiplicity α
          if p ∣ e then e else e - (m - 1)) =
        ∑ s : Fin m,
          (let e := ((Z s).map ι).rootMultiplicity α
          if p ∣ e then e else e - (m - 1)) := by
      rw [Fin.sum_univ_succAbove _ j₀]
      simp [hj₀_mult, Z]
    have hle_int : (∑ j : Fin (m + 1),
        ((((Y j).map ι).rootMultiplicity α : ℤ) -
          (m - 1 : ℤ) * (if p ∣ ((Y j).map ι).rootMultiplicity α then 0 else 1))) ≤
        ∑ j : Fin (m + 1),
          ((let e := ((Y j).map ι).rootMultiplicity α
          if p ∣ e then e else e - (m - 1) : ℕ) : ℤ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hp : p ∣ ((Y j).map ι).rootMultiplicity α
      · simp [hp]
      · simp only [hp, ↓reduceIte, mul_one]
        omega
    exact hle_int.trans (by exact_mod_cast hsum_eq ▸ hle_nat)
  let S : Finset K :=
    (W.map ι).roots.toFinset ∪
      Finset.univ.biUnion fun j : Fin (m + 1) ↦ ((Y j).map ι).roots.toFinset
  have hsum_W : ∑ α ∈ S, (W.map ι).rootMultiplicity α = W.natDegree := by
    have hsplits : (W.map ι).Splits := IsAlgClosed.splits (W.map ι)
    have hsub : (W.map ι).roots.toFinset ⊆ S := Finset.subset_union_left
    have hroots : ∑ α ∈ (W.map ι).roots.toFinset, (W.map ι).rootMultiplicity α =
        (W.map ι).natDegree := by
      simp only [← Polynomial.count_roots]
      rw [Multiset.toFinset_sum_count_eq, hsplits.natDegree_eq_card_roots]
    have hzero : ∀ α ∈ S, α ∉ (W.map ι).roots.toFinset → (W.map ι).rootMultiplicity α = 0 := by
      intro α _ hnot
      rw [Multiset.mem_toFinset, mem_roots hWK_ne] at hnot
      exact rootMultiplicity_eq_zero_iff.mpr fun h ↦ absurd h hnot
    rw [← Finset.sum_subset hsub hzero, hroots, natDegree_map_eq_of_injective hι_inj]
  have hsum_Y : ∀ j : Fin (m + 1),
      ∑ α ∈ S, ((Y j).map ι).rootMultiplicity α = (Y j).natDegree := by
    intro j
    have hYjK_ne : (Y j).map ι ≠ 0 := Polynomial.map_ne_zero (hY_ne j)
    have hsplits : ((Y j).map ι).Splits := IsAlgClosed.splits ((Y j).map ι)
    have hsub : ((Y j).map ι).roots.toFinset ⊆ S :=
      Finset.subset_union_right.trans'
        (Finset.subset_biUnion_of_mem (fun j : Fin (m + 1) ↦ ((Y j).map ι).roots.toFinset)
          (Finset.mem_univ j))
    have hroots : ∑ α ∈ ((Y j).map ι).roots.toFinset, ((Y j).map ι).rootMultiplicity α =
        ((Y j).map ι).natDegree := by
      simp only [← Polynomial.count_roots]
      rw [Multiset.toFinset_sum_count_eq, hsplits.natDegree_eq_card_roots]
    have hzero : ∀ α ∈ S, α ∉ ((Y j).map ι).roots.toFinset →
        ((Y j).map ι).rootMultiplicity α = 0 := by
      intro α _ hnot
      rw [Multiset.mem_toFinset, mem_roots hYjK_ne] at hnot
      exact rootMultiplicity_eq_zero_iff.mpr fun h ↦ absurd h hnot
    rw [← Finset.sum_subset hsub hzero, hroots, natDegree_map_eq_of_injective hι_inj]
  have hsum_nu : ∀ j : Fin (m + 1),
      ∑ α ∈ S, (if p ∣ ((Y j).map ι).rootMultiplicity α then (0 : ℤ) else 1) = (nu (Y j) : ℤ) := by
    intro j
    have hYjK_ne : (Y j).map ι ≠ 0 := Polynomial.map_ne_zero (hY_ne j)
    have hsub : ((Y j).map ι).roots.toFinset ⊆ S :=
      Finset.subset_union_right.trans'
        (Finset.subset_biUnion_of_mem (fun j : Fin (m + 1) ↦ ((Y j).map ι).roots.toFinset)
          (Finset.mem_univ j))
    have hzero : ∀ α ∈ S, α ∉ ((Y j).map ι).roots.toFinset →
        (if p ∣ ((Y j).map ι).rootMultiplicity α then (0 : ℤ) else 1) = 0 := by
      intro α _ hnot
      rw [Multiset.mem_toFinset, mem_roots hYjK_ne] at hnot
      have h0 : ((Y j).map ι).rootMultiplicity α = 0 :=
        rootMultiplicity_eq_zero_iff.mpr fun h ↦ absurd h hnot
      simp [h0]
    rw [← Finset.sum_subset hsub hzero]
    simp only [nu, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    dsimp only [K, ι]
    by_cases hp :
        p ∣ ((Y j).map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).rootMultiplicity α <;>
      simp [hp]
  have htotal := Finset.sum_le_sum fun α (_ : α ∈ S) ↦ hmult_ge α
  rw [Finset.sum_comm] at htotal
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_nu] at htotal
  have hsum_Y_int : ∑ j : Fin (m + 1), ∑ α ∈ S, (((Y j).map ι).rootMultiplicity α : ℤ) =
      ∑ j : Fin (m + 1), ((Y j).natDegree : ℤ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact_mod_cast hsum_Y j
  have hsum_W_int : ∑ α ∈ S, ((W.map ι).rootMultiplicity α : ℤ) = (W.natDegree : ℤ) := by
    exact_mod_cast hsum_W
  rw [hsum_Y_int, hsum_W_int] at htotal
  have hsum_succ : ∑ j : Fin (m + 1), ((Y j).natDegree : ℤ) =
      ((Y 0).natDegree : ℤ) + ∑ j : Fin m, ((Y j.succ).natDegree : ℤ) := by
    rw [Fin.sum_univ_succ]
  rw [hsum_succ] at htotal
  have hW_deg_int : (W.natDegree : ℤ) + (m * (m - 1) / 2 : ℕ) ≤
      ∑ j : Fin m, ((Y j.succ).natDegree : ℤ) := by
    exact_mod_cast hW_deg
  have hfin : ((Y 0).natDegree : ℤ) + (m * (m - 1) / 2 : ℕ) ≤
      ((m : ℤ) - (1 : ℕ)) * ∑ j : Fin (m + 1), (nu (Y j) : ℤ) := by
    simp only [Nat.cast_one]
    linarith
  have hm1 : (1 : ℕ) ≤ m := by omega
  rwa [← Nat.cast_sub hm1, ← Nat.cast_sum, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_le] at hfin

end

end Papers.arxiv_2412_17003
