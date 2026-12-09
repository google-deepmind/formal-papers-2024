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

public import Papers.arxiv_2412_16579.Basic
public import Papers.arxiv_2412_16579.Prerequisites.LinearAlgebra.Matrix.CirculantHadamard

import Mathlib.Tactic

/-!
# Nonexistence of Bent Vectors for Butson Matrices

Formalization of Section 3 (`arXiv:2412.16579v2`) on canonical carriers under standard Lean
axioms:

1. **Order restrictions for small phase (`k = 3, 4`)**: `n = 1` counterexamples for the
   unnormalized and `n ≥ 1` forms, and repaired order conditions `n = 9 m ^ 2` (`k = 3`, `n ≥ 2`)
   and `n = 4 m ^ 2` (`k = 4`, `n ≥ 2`).
2. **Self-conjugacy obstructions**: squareness of `ordProj[p] n` when `ordProj[p] k = 1` and
   `p` is self-conjugate modulo `k` (and `p = 2` corollary when `k % 4 = 2`), plus root-of-unity
   quantization of `(1 / √n) • (H *ᵥ x)` when `n` is self-conjugate modulo `k`.
3. **Circulant Butson and Hadamard matrices**: equivalence between `F(Cₙ)`-bent vectors and
   circulant `BH(n, n)` matrices, nonexistence of real circulant Hadamard matrices of order
   `4 * p ^ 2` for primes `p ≡ 3 [MOD 8]`, and the conditional implication from `RootQuestion`
   to `RyserCirculantConjecture`.
-/

public section

namespace Papers.arxiv_2412_16579

open Matrix Complex NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat
open scoped Kronecker Pointwise

/-! ### 1. Order Restrictions for `k = 2, 3, 4` -/

section SmallPhaseRestrictions

private lemma isButsonHadamard_one_one {k : ℕ} (hk : 0 < k) :
    (!![(1 : ℂ)] : Matrix (Fin 1) (Fin 1) ℂ).IsButsonHadamard k := by
  refine IsButsonHadamard.of_mul_conjTranspose hk (fun i j ↦ ?_) ?_
  · fin_cases i; fin_cases j; simp
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma isBent_one_one {k : ℕ} (hk : 0 < k) :
    IsBent k (!![(1 : ℂ)] : Matrix (Fin 1) (Fin 1) ℂ) ![1] := by
  rw [isBent_iff]
  refine ⟨isButsonHadamard_one_one hk, fun i ↦ by fin_cases i; simp, fun i ↦ ?_⟩
  fin_cases i; simp [Matrix.mulVec, dotProduct]

/-- Counterexample to the literal unnormalized `k = 3` proposition: for `n = 1`,
`H = !![(1 : ℂ)] ∈ BH(1, 3)` and `x = ![1]` is `H`-bent with `(H *ᵥ x) 0 ^ 3 = 1`, yet `1` is
not of the form `9 * m ^ 2`. -/
theorem neccesaryconditionE3_unnormalized_counterexample :
    ∃ (H : Matrix (Fin 1) (Fin 1) ℂ) (x : Fin 1 → ℂ),
      IsBent 3 H x ∧ (H *ᵥ x) 0 ^ 3 = 1 ∧ ¬ ∃ m : ℕ, Fintype.card (Fin 1) = 9 * m ^ 2 := by
  refine ⟨!![(1 : ℂ)], ![1], isBent_one_one (by decide), ?_, ?_⟩
  · simp [Matrix.mulVec, dotProduct]
  · rintro ⟨m, hm⟩
    simp only [Fintype.card_fin] at hm
    rcases m with _ | m
    · norm_num at hm
    · have h1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos m)
      omega

/-- Counterexample to the `n = 1` boundary case of the normalized `k = 3` proposition: for
`H = !![(1 : ℂ)] ∈ BH(1, 3)` and `x = ![1]`, `(H *ᵥ x) 0 = √1 * 1`, yet `1 ≠ 9 * m ^ 2`. -/
theorem neccesaryconditionE3_normalized_counterexample :
    ∃ (H : Matrix (Fin 1) (Fin 1) ℂ) (x : Fin 1 → ℂ),
      IsBent 3 H x ∧
        (∃ i : Fin 1, ∃ w : ℂ, w ^ 3 = 1 ∧
          (H *ᵥ x) i = (Real.sqrt (Fintype.card (Fin 1)) : ℂ) * w) ∧
        ¬ ∃ m : ℕ, Fintype.card (Fin 1) = 9 * m ^ 2 := by
  refine ⟨!![(1 : ℂ)], ![1], isBent_one_one (by decide), ⟨0, 1, by simp, ?_⟩, ?_⟩
  · simp [Matrix.mulVec, dotProduct]
  · rintro ⟨m, hm⟩
    simp only [Fintype.card_fin] at hm
    rcases m with _ | m
    · norm_num at hm
    · have h1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos m)
      omega

private lemma eq_one_or_zeta_or_sq_of_pow_three {z : ℂ} (hz : z ^ 3 = 1) :
    z = 1 ∨ z = zetaRoot 3 ∨ z = zetaRoot 3 ^ 2 := by
  let ω := zetaRoot 3
  have hω_prim : IsPrimitiveRoot ω 3 := isPrimitiveRoot_zetaRoot (by decide)
  have hω3 : ω ^ 3 = 1 := hω_prim.pow_eq_one
  have hω_ne1 : ω ≠ 1 := hω_prim.ne_one (by decide)
  have hcyc : 1 + ω + ω ^ 2 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    linear_combination (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne1)
  have hfac : (z - 1) * ((z - ω) * (z - ω ^ 2)) = 0 := by
    calc (z - 1) * ((z - ω) * (z - ω ^ 2))
        = z ^ 3 - 1 + (1 + ω + ω ^ 2) * (-z ^ 2 + z) + (ω ^ 3 - 1) * (z - 1) := by ring
      _ = 0 := by rw [hz, hcyc, hω3]; ring
  rcases mul_eq_zero.mp hfac with h1 | h23
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr ((mul_eq_zero.mp h23).imp sub_eq_zero.mp sub_eq_zero.mp)

private lemma sum_ite_eq_card_mul_complex {ι : Type*} [Fintype ι]
    (v : ι → ℂ) (c : ℂ) :
    ∑ j : ι, (if v j = c then c else 0) =
      ((Finset.univ.filter fun j : ι ↦ v j = c).card : ℂ) * c := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Repaired order-`3` condition: if `H ∈ BH(n, 3)` with `2 ≤ n`, `x` is `H`-bent, and some
coordinate `(H *ᵥ x) i` has the form `√n * w` with `w ^ 3 = 1`, then `n = 9 * m ^ 2` for some
`m : ℕ`. -/
theorem neccesaryconditionE3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {H : Matrix ι ι ℂ} {x : ι → ℂ} (hx : IsBent 3 H x)
    (hi : ∃ i : ι, ∃ w : ℂ, w ^ 3 = 1 ∧
      (H *ᵥ x) i = (Real.sqrt (Fintype.card ι) : ℂ) * w) :
    ∃ m : ℕ, Fintype.card ι = 9 * m ^ 2 := by
  classical
  rw [isBent_iff] at hx
  have h3 : 3 ∣ Fintype.card ι := hx.isButson.three_dvd_card hn
  obtain ⟨i, w, hw, hi_eq⟩ := hi
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  let ω : ℂ := zetaRoot 3
  have hω_prim : IsPrimitiveRoot ω 3 := isPrimitiveRoot_zetaRoot (by decide)
  have hω3 : ω ^ 3 = 1 := hω_prim.pow_eq_one
  have hω_ne1 : ω ≠ 1 := hω_prim.ne_one (by decide)
  have hω2_ne1 : ω ^ 2 ≠ 1 := hω_prim.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have hω_ne_ω2 : ω ≠ ω ^ 2 := fun h ↦ hω_ne1
    (mul_left_cancel₀ (hω_prim.ne_zero (by decide)) (by simpa [pow_two] using h.symm))
  have hcyc : 1 + ω + ω ^ 2 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    linear_combination (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne1)
  have hω_im_pos : 0 < ω.im := by
    have hω_eq : ω = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      dsimp only [ω]; rw [zetaRoot_def]; congr 1; push_cast; ring
    rw [hω_eq, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  let v : ι → ℂ := fun j ↦ (H i j * x j) * w⁻¹
  have hv_mem : ∀ j, v j = 1 ∨ v j = ω ∨ v j = ω ^ 2 := fun j ↦ by
    apply eq_one_or_zeta_or_sq_of_pow_three
    dsimp only [v]
    rw [mul_pow, mul_pow, inv_pow, hx.isButson.pow_eq_one, hx.pow_eq_one, hw,
      inv_one, mul_one, mul_one]
  have hv_sum : ∑ j : ι, v j = (Real.sqrt (Fintype.card ι) : ℂ) := by
    calc ∑ j : ι, v j
        = (∑ j : ι, H i j * x j) * w⁻¹ := by simp [v, Finset.sum_mul]
      _ = (H *ᵥ x) i * w⁻¹ := by simp [Matrix.mulVec, dotProduct]
      _ = (Real.sqrt (Fintype.card ι) : ℂ) := by
          rw [hi_eq, mul_assoc, mul_inv_cancel₀ hw_ne, mul_one]
  let s₀ := (Finset.univ.filter fun j : ι ↦ v j = 1).card
  let s₁ := (Finset.univ.filter fun j : ι ↦ v j = ω).card
  let s₂ := (Finset.univ.filter fun j : ι ↦ v j = ω ^ 2).card
  have hsum : (s₀ : ℂ) + (s₁ : ℂ) * ω + (s₂ : ℂ) * ω ^ 2 =
      (Real.sqrt (Fintype.card ι) : ℂ) := by
    calc (s₀ : ℂ) + (s₁ : ℂ) * ω + (s₂ : ℂ) * ω ^ 2
        = ∑ j : ι, ((if v j = 1 then (1 : ℂ) else 0) + (if v j = ω then ω else 0) +
            (if v j = ω ^ 2 then ω ^ 2 else 0)) := by
          simp only [Finset.sum_add_distrib, sum_ite_eq_card_mul_complex, mul_one, s₀, s₁, s₂]
      _ = ∑ j : ι, v j := Finset.sum_congr rfl fun j _ ↦ by
          rcases hv_mem j with h | h | h <;> rw [h] <;>
            simp [hω_ne1, hω_ne1.symm, hω2_ne1, hω2_ne1.symm, hω_ne_ω2, hω_ne_ω2.symm]
      _ = (Real.sqrt (Fintype.card ι) : ℂ) := hv_sum
  have hlin : ((s₀ : ℂ) - s₂) + ((s₁ : ℂ) - s₂) * ω = (Real.sqrt (Fintype.card ι) : ℂ) := by
    have hω2 : ω ^ 2 = -1 - ω := by linear_combination hcyc
    linear_combination hsum - (s₂ : ℂ) * hω2
  have him := congrArg Complex.im hlin
  simp only [Complex.add_im, Complex.sub_im, Complex.natCast_im, sub_self, zero_add,
    Complex.mul_im, zero_mul, add_zero, Complex.ofReal_im] at him
  have hs12 : s₁ = s₂ :=
    Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp him).resolve_right hω_im_pos.ne'))
  have hre := congrArg Complex.re hlin
  rw [hs12, sub_self, zero_mul, add_zero] at hre
  simp only [Complex.sub_re, Complex.natCast_re, Complex.ofReal_re] at hre
  let d : ℕ := ((s₀ : ℤ) - s₂).natAbs
  have hd_sq : d ^ 2 = Fintype.card ι := by
    apply Nat.cast_injective (R := ℝ)
    have hcast : (d : ℝ) ^ 2 = ((s₀ : ℝ) - s₂) ^ 2 := by
      rw [show (d : ℝ) = |((s₀ : ℝ) - s₂)| from by
        dsimp only [d]
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl]
      exact sq_abs _
    rw [Nat.cast_pow, hcast, hre, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h3d : 3 ∣ d := Nat.Prime.dvd_of_dvd_pow (by decide) (hd_sq ▸ h3)
  obtain ⟨m, hm⟩ := h3d
  exact ⟨m, by rw [← hd_sq, hm]; ring⟩

/-- Non-degenerate joint-hypothesis witness for `neccesaryconditionE3`: for `n = 9`
(`Fin 2 → ZMod 3`) and `k = 3`, `H = sylvesterGenMatrix 3 2` and `x = kswBentVector 3 1` satisfy
`2 ≤ 9`, `IsBent 3 H x`, and `(H *ᵥ x) 0 = √9 * 1`. -/
theorem neccesaryconditionE3_witness :
    ∃ (H : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) (x : (Fin 2 → ZMod 3) → ℂ),
      2 ≤ Fintype.card (Fin 2 → ZMod 3) ∧ IsBent 3 H x ∧
        ∃ i : Fin 2 → ZMod 3, ∃ w : ℂ, w ^ 3 = 1 ∧
          (H *ᵥ x) i = (Real.sqrt (Fintype.card (Fin 2 → ZMod 3)) : ℂ) * w := by
  refine ⟨sylvesterGenMatrix 3 2, kswBentVector 3 1, by decide,
    isBent_iff.mpr (ex_sd_bent 3 1).isBent, 0, 1, by norm_num, ?_⟩
  have hsqrt : Real.sqrt (Fintype.card (Fin 2 → ZMod 3)) = 3 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card,
      show ((3 ^ 2 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h0 : kswBentVector 3 1 0 = 1 := by
    simp [kswBentVector_apply, kswQuadraticForm_apply]
  have hmul := congrFun (ex_sd_bent_mulVec 3 1) 0
  rw [hsqrt]
  simpa [h0] using hmul

/-- Counterexample to the literal unnormalized `k = 4` proposition: for `n = 1`,
`H = !![(1 : ℂ)] ∈ BH(1, 4)` and `x = ![1]` is `H`-bent with `(H *ᵥ x) 0 ^ 4 = 1`, yet `1` is
not of the form `4 * m ^ 2`. -/
theorem order_four_bent_unnormalized_counterexample :
    ∃ (H : Matrix (Fin 1) (Fin 1) ℂ) (x : Fin 1 → ℂ),
      IsBent 4 H x ∧ (H *ᵥ x) 0 ^ 4 = 1 ∧ ¬ ∃ m : ℕ, Fintype.card (Fin 1) = 4 * m ^ 2 := by
  refine ⟨!![(1 : ℂ)], ![1], isBent_one_one (by decide), ?_, ?_⟩
  · simp [Matrix.mulVec, dotProduct]
  · rintro ⟨m, hm⟩
    simp only [Fintype.card_fin] at hm
    rcases m with _ | m
    · norm_num at hm
    · have h1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos m)
      omega

/-- Counterexample to the `n = 1` boundary case of the normalized `k = 4` proposition: for
`H = !![(1 : ℂ)] ∈ BH(1, 4)` and `x = ![1]`, `(H *ᵥ x) 0 = √1 * 1`, yet `1 ≠ 4 * m ^ 2`. -/
theorem order_four_bent_normalized_counterexample :
    ∃ (H : Matrix (Fin 1) (Fin 1) ℂ) (x : Fin 1 → ℂ),
      IsBent 4 H x ∧
        (∃ i : Fin 1, ∃ w : ℂ, w ^ 4 = 1 ∧
          (H *ᵥ x) i = (Real.sqrt (Fintype.card (Fin 1)) : ℂ) * w) ∧
        ¬ ∃ m : ℕ, Fintype.card (Fin 1) = 4 * m ^ 2 := by
  refine ⟨!![(1 : ℂ)], ![1], isBent_one_one (by decide), ⟨0, 1, by simp, ?_⟩, ?_⟩
  · simp [Matrix.mulVec, dotProduct]
  · rintro ⟨m, hm⟩
    simp only [Fintype.card_fin] at hm
    rcases m with _ | m
    · norm_num at hm
    · have h1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos m)
      omega

private lemma eq_one_or_neg_one_or_I_or_neg_I_of_pow_four {z : ℂ} (hz : z ^ 4 = 1) :
    z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
  have hfac : (z - 1) * (z + 1) * ((z - Complex.I) * (z + Complex.I)) = 0 := by
    calc (z - 1) * (z + 1) * ((z - Complex.I) * (z + Complex.I))
        = z ^ 4 - 1 - (z ^ 2 - 1) * (Complex.I ^ 2 + 1) := by ring
      _ = 0 := by rw [hz, Complex.I_sq]; ring
  rcases mul_eq_zero.mp hfac with h12 | h34
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2))
  · exact Or.inr (Or.inr ((mul_eq_zero.mp h34).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left))

/-- Repaired order-`4` condition: if `H ∈ BH(n, 4)` with `2 ≤ n`, `x` is `H`-bent, and some
coordinate `(H *ᵥ x) i` has the form `√n * w` with `w ^ 4 = 1`, then `n = 4 * m ^ 2` for some
`m : ℕ`. -/
theorem order_four_bent_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {H : Matrix ι ι ℂ} {x : ι → ℂ} (hx : IsBent 4 H x)
    (hi : ∃ i : ι, ∃ w : ℂ, w ^ 4 = 1 ∧
      (H *ᵥ x) i = (Real.sqrt (Fintype.card ι) : ℂ) * w) :
    ∃ m : ℕ, Fintype.card ι = 4 * m ^ 2 := by
  classical
  rw [isBent_iff] at hx
  have h2 : 2 ∣ Fintype.card ι := hx.isButson.two_dvd_card_of_four hn
  obtain ⟨i, w, hw, hi_eq⟩ := hi
  let u : ι → ℂ := fun j ↦ H i j * x j
  have hu_mem : ∀ j, u j = 1 ∨ u j = -1 ∨ u j = Complex.I ∨ u j = -Complex.I := fun j ↦
    eq_one_or_neg_one_or_I_or_neg_I_of_pow_four
      (by dsimp [u]; rw [mul_pow, hx.isButson.pow_eq_one, hx.pow_eq_one, mul_one])
  let a : ℤ := ∑ j : ι, if u j = 1 then 1 else if u j = -1 then -1 else 0
  let b : ℤ := ∑ j : ι, if u j = Complex.I then 1 else if u j = -Complex.I then -1 else 0
  have ha_re : (a : ℝ) = ((H *ᵥ x) i).re := by
    rw [Matrix.mulVec, dotProduct, Complex.re_sum]
    push_cast [a]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hu_mem j with h | h | h | h <;> simp [u, h, Complex.ext_iff]; norm_num
  have hb_im : (b : ℝ) = ((H *ᵥ x) i).im := by
    rw [Matrix.mulVec, dotProduct, Complex.im_sum]
    push_cast [b]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hu_mem j with h | h | h | h <;> simp [u, h, Complex.ext_iff]; norm_num
  have hsq : ∃ d : ℕ, d ^ 2 = Fintype.card ι := by
    rcases eq_one_or_neg_one_or_I_or_neg_I_of_pow_four hw with rfl | rfl | rfl | rfl
    · refine ⟨a.natAbs, Nat.cast_injective (R := ℝ) ?_⟩
      have hre : (a : ℝ) = Real.sqrt (Fintype.card ι) := by
        simpa [hi_eq] using ha_re
      rw [Nat.cast_pow, show (a.natAbs : ℝ) = |(a : ℝ)| from by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs], sq_abs, hre,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    · refine ⟨a.natAbs, Nat.cast_injective (R := ℝ) ?_⟩
      have hre : (a : ℝ) = -Real.sqrt (Fintype.card ι) := by
        simpa [hi_eq] using ha_re
      rw [Nat.cast_pow, show (a.natAbs : ℝ) = |(a : ℝ)| from by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs], sq_abs, hre,
        neg_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
    · refine ⟨b.natAbs, Nat.cast_injective (R := ℝ) ?_⟩
      have him : (b : ℝ) = Real.sqrt (Fintype.card ι) := by
        simpa [hi_eq] using hb_im
      rw [Nat.cast_pow, show (b.natAbs : ℝ) = |(b : ℝ)| from by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs], sq_abs, him,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    · refine ⟨b.natAbs, Nat.cast_injective (R := ℝ) ?_⟩
      have him : (b : ℝ) = -Real.sqrt (Fintype.card ι) := by
        simpa [hi_eq] using hb_im
      rw [Nat.cast_pow, show (b.natAbs : ℝ) = |(b : ℝ)| from by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs], sq_abs, him,
        neg_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  obtain ⟨d, hd_sq⟩ := hsq
  obtain ⟨m, hm⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (hd_sq ▸ h2)
  exact ⟨m, by rw [← hd_sq, hm]; ring⟩

/-- Non-degenerate joint-hypothesis witness for `order_four_bent_sq`: for `n = 4`
(`Fin 2 → ZMod 2`) and `k = 4`, `H = sylvesterMatrix 2` and
`x y = if y 0 = 1 ∧ y 1 = 1 then -1 else 1` satisfy `2 ≤ 4`, `IsBent 4 H x`, and
`(H *ᵥ x) 0 = √4 * 1`. -/
theorem order_four_bent_sq_witness :
    ∃ (H : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ) (x : (Fin 2 → ZMod 2) → ℂ),
      2 ≤ Fintype.card (Fin 2 → ZMod 2) ∧ IsBent 4 H x ∧
        ∃ i : Fin 2 → ZMod 2, ∃ w : ℂ, w ^ 4 = 1 ∧
          (H *ᵥ x) i = (Real.sqrt (Fintype.card (Fin 2 → ZMod 2)) : ℂ) * w := by
  let x : (Fin 2 → ZMod 2) → ℂ := fun y ↦ if y 0 = 1 ∧ y 1 = 1 then -1 else 1
  have hH4 : (sylvesterMatrix 2).IsButsonHadamard 4 :=
    (isButsonHadamard_sylvesterMatrix 2).dvd_phase (by decide) (by decide)
  have hcard : Real.sqrt (Fintype.card (Fin 2 → ZMod 2)) = 2 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, show ((2 ^ 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hmul : sylvesterMatrix 2 *ᵥ x =
      (Real.sqrt (Fintype.card (Fin 2 → ZMod 2)) : ℂ) • x := by
    rw [hcard]
    have h0 : ZMod.stdAddChar (0 : ZMod 2) = 1 := AddChar.map_zero_eq_one _
    have h1 : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
      rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by rfl, ZMod.stdAddChar_coe,
        show (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) / ↑(2 : ℕ) : ℂ) = ↑Real.pi * Complex.I by
          push_cast; ring, Complex.exp_pi_mul_I]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    let e : Fin 2 × Fin 2 ≃ (Fin 2 → ZMod 2) :=
      { toFun := fun p ↦ ![ZMod.finEquiv 2 p.1, ZMod.finEquiv 2 p.2]
        invFun := fun f ↦ ((ZMod.finEquiv 2).symm (f 0), (ZMod.finEquiv 2).symm (f 1))
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> simp }
    ext u
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, ← e.sum_comp,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    rcases e.surjective u with ⟨⟨i, j⟩, rfl⟩
    fin_cases i <;> fin_cases j <;>
      simp [e, sylvesterMatrix_apply, Fin.sum_univ_two, x, h0, h1, h11] <;> norm_num
  have hx_bent : IsBent 4 (sylvesterMatrix 2) x :=
    isBent_iff.mpr (IsBentVector.of_mulVec_eq_smul hH4
      (fun y ↦ by dsimp [x]; split_ifs <;> norm_num)
      (fun y ↦ by dsimp [x]; split_ifs <;> norm_num) hmul)
  refine ⟨sylvesterMatrix 2, x, by decide, hx_bent, 0, 1, by norm_num, ?_⟩
  have hmul0 := congrFun hmul 0
  have hx0 : x 0 = 1 := by simp [x]
  rw [Pi.smul_apply, smul_eq_mul, hx0] at hmul0
  exact hmul0

end SmallPhaseRestrictions

/-! ### 2. Self-Conjugacy Nonexistence Results -/

section SelfConjugacyObstructions

private lemma mem_adjoin_zetaRoot_of_pow_eq_one {k : ℕ} [NeZero k] {z : ℂ}
    (hz : z ^ k = 1) : z ∈ Algebra.adjoin ℤ ({zetaRoot k} : Set ℂ) := by
  rw [← zetaRoot_pow_val_rootLog hz]
  exact pow_mem (Algebra.subset_adjoin rfl) _

private lemma mulVec_mem_adjoin_zetaRoot {ι : Type*} [Fintype ι] {k : ℕ}
    {H : Matrix ι ι ℂ} {x : ι → ℂ}
    (hH : ∀ i j, H i j ∈ Algebra.adjoin ℤ ({zetaRoot k} : Set ℂ))
    (hx : ∀ j, x j ∈ Algebra.adjoin ℤ ({zetaRoot k} : Set ℂ)) (i : ι) :
    (H *ᵥ x) i ∈ Algebra.adjoin ℤ ({zetaRoot k} : Set ℂ) := by
  rw [Matrix.mulVec, dotProduct]
  exact sum_mem fun j _ ↦ mul_mem (hH i j) (hx j)

private lemma exists_ringOfIntegers_mul_conj_eq_card {ι : Type*} [Fintype ι]
    {k : ℕ} [NeZero k] {z : ℂ} (hz : z ∈ Algebra.adjoin ℤ ({zetaRoot k} : Set ℂ))
    (hnorm : ‖z‖ = Real.sqrt (Fintype.card ι)) :
    have := isCyclotomicExtension_cyclotomicIntermediateField k
    have := IsCyclotomicExtension.numberField {k} ℚ (cyclotomicIntermediateField k)
    ∃ y : 𝓞 (cyclotomicIntermediateField k),
      y * (complexConjAut k (cyclotomicIntermediateField k) • y) =
        (Fintype.card ι : 𝓞 (cyclotomicIntermediateField k)) := by
  have := isCyclotomicExtension_cyclotomicIntermediateField k
  have := IsCyclotomicExtension.numberField {k} ℚ (cyclotomicIntermediateField k)
  let F := cyclotomicIntermediateField k
  let ζF : F := ⟨zetaRoot k, mem_cyclotomicIntermediateField_of_pow_eq_one
    (zetaRoot_pow_eq_one (NeZero.ne k))⟩
  have hζF : IsIntegral ℤ ζF :=
    ⟨Polynomial.X ^ k - 1, Polynomial.monic_X_pow_sub_C _ (NeZero.ne k),
      by ext; simp [ζF, zetaRoot_pow_eq_one (NeZero.ne k)]⟩
  have hle : Algebra.adjoin ℤ ({zetaRoot k} : Set ℂ) ≤
      (Algebra.adjoin ℤ ({ζF} : Set F)).map (IsScalarTower.toAlgHom ℤ F ℂ) := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨ζF, Algebra.subset_adjoin rfl, rfl⟩
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := hle hz
  have hy₀_int : IsIntegral ℤ y₀ := Algebra.adjoin_induction
    (fun _ hx ↦ hx ▸ hζF) (fun _ ↦ isIntegral_algebraMap)
    (fun _ _ _ _ hx hy ↦ hx.add hy) (fun _ _ _ _ hx hy ↦ hx.mul hy) hy₀_mem
  let y : 𝓞 F := ⟨y₀, hy₀_int⟩
  refine ⟨y, ?_⟩
  apply FaithfulSMul.algebraMap_injective (𝓞 F) F
  apply Subtype.val_injective
  change F.val.toRingHom ((y * (complexConjAut k F • y) : 𝓞 F) : F) =
    F.val.toRingHom (((Fintype.card ι : 𝓞 F) : F))
  rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, ← RingOfIntegers.coe_eq_algebraMap,
    ← RingOfIntegers.coe_eq_algebraMap, algebraMap_complexConjAut_smul]
  have hy_val : F.val.toRingHom (y : F) = z := hy₀_eq
  rw [hy_val, Complex.mul_conj', hnorm, ← Complex.ofReal_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  simp

/-- If `x` is `H`-bent for `H ∈ BH(n, k)`, `ordProj[p] k = 1`, `1 < ordProj[p] n`, and `p` is
self-conjugate modulo `k`, then `ordProj[p] n` is a square. -/
theorem pro_nonexisten_bentsequences {ι : Type*} [Fintype ι] [DecidableEq ι] {k p : ℕ}
    [Fact p.Prime] {H : Matrix ι ι ℂ} {x : ι → ℂ} (hx : IsBent k H x)
    (hk_p : ordProj[p] k = 1) (hn_p : 1 < ordProj[p] (Fintype.card ι))
    (hsc : Nat.PrimeSelfConjugateMod p k) :
    IsSquare (ordProj[p] (Fintype.card ι)) := by
  rw [isBent_iff] at hx
  have : NeZero k := hx.isButson.neZero_phase
  have hpk : ¬ p ∣ k := fun hd ↦ by
    have hpos : 1 ≤ k.factorization p :=
      (Fact.out : p.Prime).dvd_iff_one_le_factorization (NeZero.ne k) |>.mp hd
    have hpow : p ∣ p ^ (k.factorization p) := dvd_pow_self p (by omega)
    rw [show p ^ (k.factorization p) = ordProj[p] k from rfl, hk_p] at hpow
    exact (Fact.out : p.Prime).not_dvd_one hpow
  have hn_ne : Fintype.card ι ≠ 0 := fun h0 ↦ by
    rw [h0, show ordProj[p] 0 = 1 from by simp] at hn_p
    omega
  have : Nonempty ι := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hn_ne)
  let i : ι := Classical.arbitrary ι
  have hz : (H *ᵥ x) i ∈ Algebra.adjoin ℤ ({zetaRoot k} : Set ℂ) :=
    mulVec_mem_adjoin_zetaRoot
      (fun r c ↦ mem_adjoin_zetaRoot_of_pow_eq_one (hx.isButson.pow_eq_one r c))
      (fun c ↦ mem_adjoin_zetaRoot_of_pow_eq_one (hx.pow_eq_one c)) i
  have := isCyclotomicExtension_cyclotomicIntermediateField k
  have := IsCyclotomicExtension.numberField {k} ℚ (cyclotomicIntermediateField k)
  obtain ⟨y, hy⟩ := exists_ringOfIntegers_mul_conj_eq_card hz (hx.norm_mulVec i)
  exact isSquare_ordProj_of_primeSelfConjugateMod_of_not_dvd hn_ne hpk hsc ⟨y, hy⟩

/-- Specialization of the self-conjugacy obstruction to `p = 2` when `k % 4 = 2`: if `x` is
`H`-bent for `H ∈ BH(n, k)` and `2` is self-conjugate modulo `k`, then `ordProj[2] n` is a
square. -/
theorem isSquare_ordProj_two_of_mod_four_eq_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {H : Matrix ι ι ℂ} {x : ι → ℂ} (hx : IsBent k H x) (hk_mod : k % 4 = 2)
    (hsc : Nat.PrimeSelfConjugateMod 2 k) :
    IsSquare (ordProj[2] (Fintype.card ι)) := by
  rw [isBent_iff] at hx
  by_cases hι : IsEmpty ι
  · have hc : Fintype.card ι = 0 := Fintype.card_eq_zero
    rw [hc, show ordProj[2] 0 = 1 from by simp]
    exact IsSquare.one
  · have : Nonempty ι := not_isEmpty_iff.mp hι
    have hn_ne : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
    let k' : ℕ := k / 2
    have hk_eq : k = 2 * k' := by omega
    have hk'_odd : Odd k' := ⟨k' / 2, by omega⟩
    have : NeZero k' := ⟨by omega⟩
    have hk'_not_dvd : ¬ 2 ∣ k' := by omega
    have hsc' : Nat.PrimeSelfConjugateMod 2 k' := hsc.of_dvd ⟨2, by omega⟩
    have hmem_k' : ∀ z : ℂ, z ^ k = 1 → z ∈ Algebra.adjoin ℤ ({zetaRoot k'} : Set ℂ) := by
      intro z hz
      rw [hk_eq, mul_comm 2 k', pow_mul] at hz
      rcases sq_eq_one_iff.mp hz with h | h
      · exact mem_adjoin_zetaRoot_of_pow_eq_one h
      · have hneg : (-z) ^ k' = 1 := by
          rw [neg_pow, hk'_odd.neg_one_pow, h, mul_neg_one, neg_neg]
        simpa using neg_mem (mem_adjoin_zetaRoot_of_pow_eq_one hneg)
    let i : ι := Classical.arbitrary ι
    have hz : (H *ᵥ x) i ∈ Algebra.adjoin ℤ ({zetaRoot k'} : Set ℂ) :=
      mulVec_mem_adjoin_zetaRoot
        (fun r c ↦ hmem_k' (H r c) (hx.isButson.pow_eq_one r c))
        (fun c ↦ hmem_k' (x c) (hx.pow_eq_one c)) i
    have := isCyclotomicExtension_cyclotomicIntermediateField k'
    have := IsCyclotomicExtension.numberField {k'} ℚ (cyclotomicIntermediateField k')
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨y, hy⟩ := exists_ringOfIntegers_mul_conj_eq_card hz (hx.norm_mulVec i)
    exact isSquare_ordProj_of_primeSelfConjugateMod_of_not_dvd hn_ne hk'_not_dvd hsc' ⟨y, hy⟩

/-- Non-degenerate joint-hypothesis witness for `isSquare_ordProj_two_of_mod_four_eq_two`:
for `n = 36` (`Fin 2 → ZMod 6`) and `k = 6`, `H = sylvesterGenMatrix 6 2` and
`x = kswBentVector 6 1` satisfy `2 ≤ 36`, `IsBent 6 H x`, `6 % 4 = 2`, and
`Nat.PrimeSelfConjugateMod 2 6`. -/
theorem isSquare_ordProj_two_of_mod_four_eq_two_witness :
    ∃ (H : Matrix (Fin 2 → ZMod 6) (Fin 2 → ZMod 6) ℂ) (x : (Fin 2 → ZMod 6) → ℂ),
      2 ≤ Fintype.card (Fin 2 → ZMod 6) ∧ IsBent 6 H x ∧ 6 % 4 = 2 ∧
        Nat.PrimeSelfConjugateMod 2 6 := by
  refine ⟨sylvesterGenMatrix 6 2, kswBentVector 6 1, by decide,
    isBent_iff.mpr (ex_sd_bent 6 1).isBent, by decide, ?_⟩
  refine (Nat.primeSelfConjugateMod_iff 2 6).mpr ⟨1, ?_⟩
  have hf6 : (6 : ℕ).factorization 2 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by decide) (by decide),
      Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
  have hoc : ordCompl[2] 6 = 3 := by rw [hf6]; decide
  rw [hoc]; decide

/-- If `H ∈ BH(n, k)`, `x` is `H`-bent, and `n` is self-conjugate modulo `k`, then every entry of
`(1 / √n) • (H *ᵥ x)` is a `(2 * k)`-th root of unity when `k` is even, and a `(4 * k)`-th root
of unity when `k` is odd. -/
theorem teorema_principal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {k : ℕ}
    {H : Matrix ι ι ℂ} {x : ι → ℂ} (hx : IsBent k H x)
    (hsc : Nat.SelfConjugateMod (Fintype.card ι) k) :
    let y := (1 / (Real.sqrt (Fintype.card ι) : ℂ)) • (H *ᵥ x)
    ∀ i : ι, (y i) ^ (if Even k then 2 * k else 4 * k) = 1 := by
  intro y i
  rw [isBent_iff] at hx
  have : NeZero k := hx.isButson.neZero_phase
  have hz : (H *ᵥ x) i ∈ Algebra.adjoin ℤ ({zetaRoot k} : Set ℂ) :=
    mulVec_mem_adjoin_zetaRoot
      (fun r c ↦ mem_adjoin_zetaRoot_of_pow_eq_one (hx.isButson.pow_eq_one r c))
      (fun c ↦ mem_adjoin_zetaRoot_of_pow_eq_one (hx.pow_eq_one c)) i
  have hy_eq : y i = (H *ᵥ x) i / (Real.sqrt (Fintype.card ι) : ℂ) := by
    simp [y, div_eq_inv_mul]
  rw [hy_eq]
  exact div_sqrt_pow_eq_one_of_mem_adjoin_of_norm_eq_sqrt
    (isPrimitiveRoot_zetaRoot (NeZero.ne k)) hz Fintype.card_ne_zero hsc (hx.norm_mulVec i)

/-- Even-phase specialization: every entry of `(1 / √n) • (H *ᵥ x)` satisfies `y i ^ (2 * k) = 1`.
-/
theorem teorema_principal_even {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {k : ℕ}
    {H : Matrix ι ι ℂ} {x : ι → ℂ} (hx : IsBent k H x) (hk : Even k)
    (hsc : Nat.SelfConjugateMod (Fintype.card ι) k) :
    let y := (1 / (Real.sqrt (Fintype.card ι) : ℂ)) • (H *ᵥ x)
    ∀ i : ι, (y i) ^ (2 * k) = 1 := fun i ↦ by
  simpa [hk] using teorema_principal hx hsc i

/-- Odd-phase specialization: every entry of `(1 / √n) • (H *ᵥ x)` satisfies `y i ^ (4 * k) = 1`.
-/
theorem teorema_principal_odd {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {k : ℕ}
    {H : Matrix ι ι ℂ} {x : ι → ℂ} (hx : IsBent k H x) (hk : Odd k)
    (hsc : Nat.SelfConjugateMod (Fintype.card ι) k) :
    let y := (1 / (Real.sqrt (Fintype.card ι) : ℂ)) • (H *ᵥ x)
    ∀ i : ι, (y i) ^ (4 * k) = 1 := fun i ↦ by
  simpa [Nat.not_even_iff_odd.mpr hk] using teorema_principal hx hsc i

/-- Non-degenerate joint-hypothesis witness for `teorema_principal`: for `n = 9`
(`Fin 2 → ZMod 3`) and `k = 3`, `H = sylvesterGenMatrix 3 2` and `x = kswBentVector 3 1` satisfy
`2 ≤ 9`, `IsBent 3 H x`, and `Nat.SelfConjugateMod 9 3`. -/
theorem teorema_principal_witness :
    ∃ (H : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) (x : (Fin 2 → ZMod 3) → ℂ),
      2 ≤ Fintype.card (Fin 2 → ZMod 3) ∧ IsBent 3 H x ∧
        Nat.SelfConjugateMod (Fintype.card (Fin 2 → ZMod 3)) 3 := by
  refine ⟨sylvesterGenMatrix 3 2, kswBentVector 3 1, by decide,
    isBent_iff.mpr (ex_sd_bent 3 1).isBent, ?_⟩
  rw [show Fintype.card (Fin 2 → ZMod 3) = 9 by decide, Nat.selfConjugateMod_iff]
  intro p hp hpd
  have hp3 : p = 3 :=
    ((Nat.Prime.dvd_iff_eq Nat.prime_three hp.ne_one).mp
      (hp.dvd_of_dvd_pow (n := 2) hpd)).symm
  subst hp3
  rw [Nat.primeSelfConjugateMod_iff]
  have hoc : ordCompl[3] 3 = 1 := by
    rw [Nat.Prime.factorization_self (by decide)]
    decide
  refine ⟨0, ?_⟩
  rw [hoc]
  decide

end SelfConjugacyObstructions

/-! ### 3. Nonexistence of Circulant Butson and Hadamard Matrices -/

section CirculantMatrices

/-- Any `F(Cₙ)`-bent vector `x : ZMod n → ℂ` yields a circulant Butson matrix
`Matrix.circulant x ∈ BH(n, n)`. -/
theorem circulant_isButsonHadamard_of_isBent_fourier {n : ℕ} [NeZero n] {x : ZMod n → ℂ}
    (hx : IsBent n (fourierButsonMatrix n) x) :
    (Matrix.circulant x).IsButsonHadamard n := by
  rw [isBent_iff] at hx
  exact Matrix.isButsonHadamard_circulant_of_isBentVector hx

/-- Any `F(Cₙ)`-bent vector `x : ZMod n → ℂ` yields a circulant Hadamard matrix
`Matrix.circulant x`. -/
theorem circulant_isHadamard_of_isBent_fourier {n : ℕ} [NeZero n] {x : ZMod n → ℂ}
    (hx : IsBent n (fourierButsonMatrix n) x) :
    (Matrix.circulant x).IsHadamard :=
  (circulant_isButsonHadamard_of_isBent_fourier hx).isHadamard

/-- Equivalence between `Matrix.circulant x ∈ BH(n, n)` and `F(Cₙ)`-bentness of `x`. -/
theorem circulant_isButsonHadamard_iff_isBent_fourier {n : ℕ} [NeZero n]
    (x : ZMod n → ℂ) :
    (Matrix.circulant x).IsButsonHadamard n ↔ IsBent n (fourierButsonMatrix n) x := by
  rw [isBent_iff]
  exact Matrix.isButsonHadamard_circulant_iff_isBentVector x

/-- Non-degenerate joint-hypothesis witness for `circulant_isButsonHadamard_of_isBent_fourier`
and `circulant_isHadamard_of_isBent_fourier`: `x i = if i = 0 then -1 else 1` on `ZMod 4` is
`F(C₄)`-bent and generates a circulant `BH(4, 4)` Hadamard matrix. -/
theorem circulant_isButsonHadamard_witness :
    ∃ x : ZMod 4 → ℂ, IsBent 4 (fourierButsonMatrix 4) x ∧
      (Matrix.circulant x).IsButsonHadamard 4 ∧ (Matrix.circulant x).IsHadamard := by
  let x : ZMod 4 → ℂ := fun i ↦ if i = 0 then -1 else 1
  have hmul : ∀ i : ZMod 4, (fourierButsonMatrix 4 *ᵥ x) i = if i = 0 then 2 else -2 := by
    intro i
    rw [Matrix.mulVec, dotProduct]
    have hterm : ∀ j : ZMod 4, fourierButsonMatrix 4 i j * x j =
        (ZMod.stdAddChar (N := 4)).mulShift i j - if j = 0 then 2 else 0 := fun j ↦ by
      rw [fourierButsonMatrix_apply, AddChar.mulShift_apply]
      by_cases hj : j = 0
      · subst hj; simp [x]; norm_num
      · simp [x, hj]
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hms : (ZMod.stdAddChar (N := 4)).mulShift i = 0 ↔ i = 0 := by
      rw [AddChar.eq_zero_iff]
      exact ⟨fun h ↦ ZMod.injective_stdAddChar (by simpa using h 1), fun h j ↦ by simp [h]⟩
    simp only [AddChar.sum_eq_ite, hms, ZMod.card]
    split_ifs <;> norm_num
  have hx : IsBent 4 (fourierButsonMatrix 4) x := by
    rw [isBent_iff]
    refine ⟨isButsonHadamard_fourierButsonMatrix 4, fun i ↦ ?_, fun i ↦ ?_⟩
    · dsimp [x]; split_ifs <;> norm_num
    · rw [hmul i, ZMod.card, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      split_ifs <;> simp
  exact ⟨x, hx, circulant_isButsonHadamard_of_isBent_fourier hx,
    circulant_isHadamard_of_isBent_fourier hx⟩

private lemma circulant_real_isButsonHadamard_two {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (hH : (Matrix.circulant a).IsHadamard) :
    (Matrix.circulant fun i : ZMod n ↦ (a ((ZMod.finEquiv n).symm i) : ℂ)).IsButsonHadamard
      2 := by
  let eFin : ZMod n ≃ Fin n := (ZMod.finEquiv n).symm.toEquiv
  let aC : ZMod n → ℂ := fun i ↦ (a (eFin i) : ℂ)
  have hsub : Matrix.circulant aC =
      ((Matrix.circulant a).map Complex.ofReal).submatrix eFin eFin := by
    ext i j; simp [aC, eFin, Matrix.submatrix_apply, Matrix.map_apply, Matrix.circulant_apply,
      map_sub]
  change IsButsonHadamard 2 (Matrix.circulant aC)
  rw [hsub, isButsonHadamard_submatrix_equiv_iff eFin eFin]
  refine IsButsonHadamard.of_mul_conjTranspose (by decide) (fun i j ↦ ?_) ?_
  · have hm := hH.apply_mem i j
    rw [Unitary.mem_iff, star_trivial] at hm
    rw [Matrix.map_apply, ← Complex.ofReal_pow, sq, hm.1, Complex.ofReal_one]
  · have hmap_mul : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
        (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := fun A B ↦ by
      ext r c; simp [Matrix.mul_apply]
    rw [show ((Matrix.circulant a).map Complex.ofReal)ᴴ =
        (Matrix.circulant a)ᴴ.map Complex.ofReal from by ext r c; simp [conjTranspose_apply],
      ← hmap_mul, hH.mul_conjTranspose]
    ext r c; by_cases hrc : r = c <;> simp [hrc]

/-- There does not exist a real circulant Hadamard matrix of order `n = 4 * p ^ 2` for any prime
`p ≡ 3 [MOD 8]`. -/
theorem no_real_circulant_hadamard_four_mul_prime_sq {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 3) :
    ¬ ∃ a : Fin (4 * p ^ 2) → ℝ, (Matrix.circulant a).IsHadamard := by
  rintro ⟨a, ha⟩
  let n : ℕ := 4 * p ^ 2
  have : NeZero n := ⟨mul_ne_zero (by decide) (pow_ne_zero 2 hp.ne_zero)⟩
  have hn4 : 4 < n := by
    have hp3 : 3 ≤ p := by omega
    dsimp only [n]
    nlinarith
  let aC : ZMod n → ℂ := fun i ↦ (a ((ZMod.finEquiv n).symm i) : ℂ)
  let H : Matrix (ZMod n) (ZMod n) ℂ := Matrix.circulant aC
  have hH2 : H.IsButsonHadamard 2 := circulant_real_isButsonHadamard_two ha
  have hHn : H.IsButsonHadamard n :=
    hH2.dvd_phase (NeZero.pos n) ⟨2 * p ^ 2, by dsimp [n]; ring⟩
  let F := fourierButsonMatrix n
  have hcol_bent : ∀ b : ZMod n, IsBent n H (fun j ↦ F j b) := fun b ↦ by
    rw [isBent_iff]
    refine ⟨hHn, fun j ↦ ?_, fun j ↦ ?_⟩
    · simp only [F, fourierButsonMatrix_apply, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
        CharP.cast_eq_zero, zero_mul, AddChar.map_zero_eq_one]
    · have hmul : H *ᵥ (fun j ↦ F j b) = (F *ᵥ aC) (-b) • (fun j ↦ F j b) :=
        Matrix.circulant_mulVec_fourierButsonMatrix_col aC b
      have hnorm_lam : ‖(F *ᵥ aC) (-b)‖ = Real.sqrt n :=
        Matrix.norm_fourierButsonMatrix_mulVec_of_isHadamard_circulant hH2.isHadamard (-b)
      have hnorm_Fj : ‖F j b‖ = 1 := by
        simp only [F, fourierButsonMatrix_apply, ZMod.stdAddChar_apply, Circle.norm_coe]
      rw [hmul, Pi.smul_apply, smul_eq_mul, norm_mul, hnorm_lam, hnorm_Fj, mul_one, ZMod.card]
  have hsc : Nat.SelfConjugateMod (Fintype.card (ZMod n)) n := by
    simpa [ZMod.card, n] using Nat.selfConjugateMod_four_mul_sq_of_mod_eight_eq_three hp hp8
  have hn_even : Even n := ⟨2 * p ^ 2, by dsimp [n]; ring⟩
  let d : ZMod n → ℂ := fun b ↦ (F *ᵥ aC) (-b) / (Real.sqrt n : ℂ)
  have hd_pow : ∀ b : ZMod n, d b ^ (2 * n) = 1 := fun b ↦ by
    have htp := teorema_principal_even (hcol_bent b) hn_even hsc 0
    have hF0 : F 0 b = 1 := by simp [F, fourierButsonMatrix_apply]
    have hmul0 : (H *ᵥ (fun j ↦ F j b)) 0 = (F *ᵥ aC) (-b) := by
      rw [Matrix.circulant_mulVec_fourierButsonMatrix_col aC b, Pi.smul_apply, smul_eq_mul]
      change (F *ᵥ aC) (-b) * F 0 b = (F *ᵥ aC) (-b)
      rw [hF0, mul_one]
    simpa [d, hmul0, ZMod.card, div_eq_inv_mul] using htp
  let U : Matrix (ZMod n) (ZMod n) ℂ := ((Real.sqrt n : ℂ)⁻¹) • H
  let D : Matrix (ZMod n) (ZMod n) ℂ := Matrix.diagonal d
  have hUF : U * F = F * D := by
    rw [Matrix.smul_mul, Matrix.circulant_mul_fourierButsonMatrix aC, ← Matrix.mul_smul]
    congr 1; ext i j; by_cases hij : i = j <;> simp [D, d, F, hij, div_eq_inv_mul]
  have hpowF : ∀ t : ℕ, U ^ t * F = F * D ^ t := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, Matrix.mul_assoc, hUF, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have hD_pow : D ^ (2 * n) = 1 := by
    have hpow : ∀ t : ℕ, D ^ t = Matrix.diagonal (fun b ↦ d b ^ t) := fun t ↦ by
      induction t with
      | zero => ext i j; by_cases hij : i = j <;> simp [hij]
      | succ t ih => rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]; simp [pow_succ]
    rw [hpow (2 * n)]
    ext i j; by_cases hij : i = j
    · subst hij; simp [hd_pow]
    · simp [hij]
  have hFF : F * Fᴴ = (n : ℂ) • (1 : Matrix (ZMod n) (ZMod n) ℂ) := by
    simpa [ZMod.card] using (isButsonHadamard_fourierButsonMatrix n).isHadamard.mul_conjTranspose
  have hU_pow : U ^ (2 * n) = 1 := by
    have hsmul : (n : ℂ) • (U ^ (2 * n)) =
        (n : ℂ) • (1 : Matrix (ZMod n) (ZMod n) ℂ) := by
      calc (n : ℂ) • (U ^ (2 * n))
          = U ^ (2 * n) * (F * Fᴴ) := by rw [hFF, Matrix.mul_smul, Matrix.mul_one]
        _ = (U ^ (2 * n) * F) * Fᴴ := (Matrix.mul_assoc _ _ _).symm
        _ = (n : ℂ) • 1 := by rw [hpowF (2 * n), hD_pow, Matrix.mul_one, hFF]
    exact (smul_right_inj (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0)).mp hsmul
  exact Matrix.not_isOfFinOrder_inv_sqrt_smul_circulant_butsonTwo hn4 hH2
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * n, by positivity, hU_pow⟩)

/-- If `G` is a finite abelian group of order `n` and `x` is `F(G)`-bent, must every entry of
`(1 / √n) • (F(G) *ᵥ x)` be a root of unity? -/
def RootQuestion.{u} : Prop := Matrix.AbelianBentRootProperty.{u}

/-- Definitional unfolding of `RootQuestion`. -/
theorem rootQuestion_def.{u} : RootQuestion.{u} = Matrix.AbelianBentRootProperty.{u} := by rfl

/-- Characterization of `RootQuestion`. -/
@[simp, grind =] theorem rootQuestion_iff.{u} :
    RootQuestion.{u} ↔ Matrix.AbelianBentRootProperty.{u} := Iff.rfl

/-- Ryser's circulant Hadamard conjecture: every real circulant Hadamard matrix of positive
order `n` has `n = 1` or `n = 4`. -/
def RyserCirculantConjecture : Prop := Matrix.CirculantHadamardConjecture

/-- Definitional unfolding of `RyserCirculantConjecture`. -/
theorem ryserCirculantConjecture_def :
    RyserCirculantConjecture = Matrix.CirculantHadamardConjecture := by rfl

/-- Characterization of `RyserCirculantConjecture`. -/
@[simp, grind =] theorem ryserCirculantConjecture_iff :
    RyserCirculantConjecture ↔ Matrix.CirculantHadamardConjecture := Iff.rfl

/-- A positive answer to `RootQuestion` implies Ryser's circulant Hadamard conjecture. -/
theorem ryserCirculantConjecture_of_rootQuestion.{u} :
    RootQuestion.{u} → RyserCirculantConjecture :=
  Matrix.circulantHadamardConjecture_of_abelianBentRootProperty.{u}

end CirculantMatrices

end Papers.arxiv_2412_16579
