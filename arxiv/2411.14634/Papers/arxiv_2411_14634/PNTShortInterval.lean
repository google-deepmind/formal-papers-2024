module

/- Source paper attribution (adapted work):
   Adapted from: Sayok Chakravarty, Dhruv Mubayi, "Combining the theorems of Tur\'an and de
   Bruijn-Erd\H os", arXiv:2411.14634, https://arxiv.org/abs/2411.14634. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: replaces the Dusart short-interval megatheorem dependency of
   `exists_prime_quad_params` with a derivation from PaperLib's classical Prime Number Theorem; no
   endorsement by the original authors is implied. See README.md.
   Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT

/-!
# Eventual primes in short multiplicative intervals, from the classical PNT

`exists_prime_quad_params` (in `TightnessAux`) only needs, for each fixed `η > 0`, a prime
in `(x, x (1 + η)]` for every sufficiently large `x`. It used to take this from Dusart's
explicit short-interval theorem, the megatheorem `PaperLib.Nat.dusart_exists_prime_Icc`.
Here it is derived instead from the classical Prime Number Theorem
`Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log`, which PaperLib proves under the
standard axioms. That removes the paper's only megatheorem dependency.

## Main declarations
- `Papers.arxiv_2411_14634.theta_eq_of_no_prime_Ioc`: no prime in `(x, y]` gives
  `ϑ y = ϑ x`.
- `Papers.arxiv_2411_14634.eventually_exists_prime_Ioc_mul`: for `η > 0` there is
  `X₀ ≥ 2` such that every `x ≥ X₀` has a prime `p` with `x < p ≤ x (1 + η)`.
-/

@[expose] public section

namespace Papers.arxiv_2411_14634

/-- For `c, C, ε > 0`, eventually `C * exp (-c * √(log x)) ≤ ε`. A copy of the private
helper `exists_mul_exp_neg_sqrt_log_le` in
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT`. -/
private lemma pnt_mul_exp_neg_sqrt_log_le {c C ε : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hε : 0 < ε) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      C * Real.exp (-c * Real.sqrt (Real.log x)) ≤ ε := by
  set s₀ : ℝ := max 0 (Real.log (C / ε) / c)
  refine ⟨max 2 (Real.exp (s₀ ^ 2)), le_max_left _ _, fun x hx ↦ ?_⟩
  have hlog : s₀ ^ 2 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (s₀ ^ 2)) ((le_max_right _ _).trans hx)
    rwa [Real.log_exp] at h
  have hs : Real.log (C / ε) / c ≤ Real.sqrt (Real.log x) := by
    calc Real.log (C / ε) / c ≤ s₀ := le_max_right _ _
      _ = Real.sqrt (s₀ ^ 2) := (Real.sqrt_sq (le_max_left _ _)).symm
      _ ≤ Real.sqrt (Real.log x) := Real.sqrt_le_sqrt hlog
  have hmul : Real.log (C / ε) ≤ c * Real.sqrt (Real.log x) := by
    rw [mul_comm]; exact (div_le_iff₀ hc).mp hs
  have hexp : Real.exp (-c * Real.sqrt (Real.log x)) ≤ ε / C := by
    calc Real.exp (-c * Real.sqrt (Real.log x))
        ≤ Real.exp (-Real.log (C / ε)) := Real.exp_le_exp.mpr (by linarith)
      _ = ε / C := by rw [Real.exp_neg, Real.exp_log (div_pos hC hε), inv_div]
  calc C * Real.exp (-c * Real.sqrt (Real.log x))
      ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hexp hC.le
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- With no prime in `(x, y]` (and `0 ≤ x ≤ y`), Chebyshev's `ϑ` agrees at `x` and `y`. -/
theorem theta_eq_of_no_prime_Ioc {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (h : ∀ p : ℕ, p.Prime → x < (p : ℝ) → (p : ℝ) ≤ y → False) :
    Chebyshev.theta y = Chebyshev.theta x := by
  have hy : 0 ≤ y := hx.trans hxy
  unfold Chebyshev.theta
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hp⟩, hpp⟩
    refine ⟨⟨h0, ?_⟩, hpp⟩
    by_contra hlt
    have hlt' : ⌊x⌋₊ < p := not_le.mp hlt
    have hxp : x < (p : ℝ) := by
      have h1 := Nat.lt_floor_add_one x
      have h2 : ((⌊x⌋₊ : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hlt'
      linarith
    have hpy : (p : ℝ) ≤ y := (Nat.cast_le.mpr hp).trans (Nat.floor_le hy)
    exact h p hpp hxp hpy
  · rintro ⟨⟨h0, hp⟩, hpp⟩
    exact ⟨⟨h0, hp.trans (Nat.floor_mono hxy)⟩, hpp⟩

/-- **Eventual primes in `(x, x (1 + η)]`** from the classical Prime Number Theorem
(Hadamard and de la Vallée Poussin, 1896), with no megatheorem: for every `η > 0` there is
`X₀ ≥ 2` such that each `x ≥ X₀` has a prime `p` with `x < p ≤ x (1 + η)`. -/
theorem eventually_exists_prime_Ioc_mul {η : ℝ} (hη : 0 < η) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x * (1 + η) := by
  obtain ⟨c, C, hc, hC, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  set ε : ℝ := η / (2 * (2 + η)) with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨X₀, hX₀, hsmall⟩ := pnt_mul_exp_neg_sqrt_log_le hc hC hε
  refine ⟨X₀, hX₀, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := hX₀.trans hx
  have hx0 : 0 < x := by linarith
  have hxy : x ≤ x * (1 + η) := by nlinarith
  have hy2 : 2 ≤ x * (1 + η) := hx2.trans hxy
  have hθx : Chebyshev.theta x ≤ x + x * ε := by
    have h1 := (abs_le.mp (htheta x hx2)).2
    have h2 : C * x * Real.exp (-c * Real.sqrt (Real.log x)) ≤ x * ε := by
      calc C * x * Real.exp (-c * Real.sqrt (Real.log x))
          = x * (C * Real.exp (-c * Real.sqrt (Real.log x))) := by ring
        _ ≤ x * ε := mul_le_mul_of_nonneg_left (hsmall x hx) hx0.le
    linarith
  have hθy : x * (1 + η) - x * (1 + η) * ε ≤ Chebyshev.theta (x * (1 + η)) := by
    have h1 := (abs_le.mp (htheta (x * (1 + η)) hy2)).1
    have h2 : C * (x * (1 + η)) * Real.exp (-c * Real.sqrt (Real.log (x * (1 + η)))) ≤
        x * (1 + η) * ε := by
      calc C * (x * (1 + η)) * Real.exp (-c * Real.sqrt (Real.log (x * (1 + η))))
          = x * (1 + η) * (C * Real.exp (-c * Real.sqrt (Real.log (x * (1 + η))))) := by
            ring
        _ ≤ x * (1 + η) * ε :=
          mul_le_mul_of_nonneg_left (hsmall _ (hx.trans hxy)) (by positivity)
    linarith
  by_contra hno
  have heq : Chebyshev.theta (x * (1 + η)) = Chebyshev.theta x :=
    theta_eq_of_no_prime_Ioc hx0.le hxy fun p hp hxp hpy ↦ hno ⟨p, hp, hxp, hpy⟩
  have hε2 : ε * (2 + η) = η / 2 := by
    rw [hε_def]
    field_simp
  have h4 : x * (ε * (2 + η)) = x * (η / 2) := by rw [hε2]
  have h5 : 0 < x * η := mul_pos hx0 hη
  nlinarith [hθx, hθy, heq, h4, h5]

end Papers.arxiv_2411_14634
