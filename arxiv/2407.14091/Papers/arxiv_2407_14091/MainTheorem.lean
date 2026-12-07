module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Huang, Yi Zhang, "On a $d$-degree
   Erd\H{o}s-Ko-Rado Theorem", arXiv:2407.14091 (v1), https://arxiv.org/abs/2407.14091v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2407_14091.SpectralInequalities
public import Papers.arxiv_2407_14091.TechnicalInequality

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The $d$-Degree Erdős–Ko–Rado Theorem

This file completes the formalization of `arXiv:2407.14091v1` by proving the
main result (Theorem 1.1): for every finite ground type `α` and integers `2 ≤ d < k` with
`2 * k + 2 * d - 3 ≤ Fintype.card α`, any `k`-uniform intersecting family `ℱ : Finset (Finset α)`
satisfies
$$\delta_d(\mathcal{F}) \le \binom{|\alpha| - d - 1}{k - d - 1}.$$

Combining `spectral_intersecting_ineq` (Lemma 3.2), `spectral_minDegree_ineq_strict`
(Lemma 3.3), `techT_lt_techS_of_two_le` (for even indices `i ≥ 2`), and
`technical_falling_factorial_ineq` (Lemma A.3, for odd indices `i ≥ 3`), the
linear combination eliminating `‖harmonicProj k 1 (sliceIndicator k ℱ)‖ ^ 2` yields the
quadratic inequality (Eq. (1) in the proof of Theorem 1.1):
$$0 < \left(|\mathcal{F}| - \binom{n - 1}{k - 1}\right)
  \left(|\mathcal{F}| - \binom{n - d - 1}{k - d - 1}\frac{\binom{n}{d}}{\binom{k}{d}}\right),$$
contradicting the classical Erdős–Ko–Rado bound (`Finset.card_le_choose_pred_of_sized_intersecting`)
and double counting (`Finset.lt_card_mul_choose_of_lt_minDegreeAt`).

We also formalize:
- Tightness and joint intended-domain non-vacuity (`starFamily_minDegreeAt_eq`,
  `exists_tight_dDegree_ekr_family`): every `1`-star achieves equality
  `\delta_d(\mathcal{F}) = \binom{n - d - 1}{k - d - 1}`.
- Conjecture 4.1 (`MinDegreeEkrConjectureFor`, `MinDegreeEkrConjecture`) formulated
  under standard Lean axioms as `Prop` predicates, together with unconditional verifications for
  `d = 0`, `d = 1`, and `d = 2`.

## Main declarations

- `Papers.arxiv_2407_14091.quadratic_intersecting_lt_minDegree`: the quadratic inequality (Eq. (1))
  derived when `(n - d - 1).choose (k - d - 1) < ℱ.minDegreeAt d`.
- `Papers.arxiv_2407_14091.minDegreeAt_le_choose_of_sized_intersecting`: the main $d$-degree EKR
  theorem (Theorem 1.1).
- `Papers.arxiv_2407_14091.exists_starAt_card_le_choose_of_sized_intersecting`: existential
  `d`-subset reformulation without `Finset.minDegreeAt`.
- `Papers.arxiv_2407_14091.minDegreeAt_le_choose_of_sized_intersecting_fin`: explicit `Fin n`
  specialization.
- `Papers.arxiv_2407_14091.starFamily_minDegreeAt_eq`,
  `Papers.arxiv_2407_14091.exists_tight_dDegree_ekr_family`:
  exact `minDegreeAt` evaluation on `1`-stars and joint intended-domain non-vacuity witness.
- `Papers.arxiv_2407_14091.MinDegreeEkrConjectureFor`,
  `Papers.arxiv_2407_14091.MinDegreeEkrConjecture`: open conjecture (Conjecture 4.1, under standard
  Lean axioms), with `minDegreeEkrConjectureFor_zero`,
  `minDegreeEkrConjectureFor_one`, and `minDegreeEkrConjectureFor_two`.

## Source correspondence

Anchored to `arXiv:2407.14091v1`:

- Claims 1–3 and Eq. (1) (lines 235–264):
  `Papers.arxiv_2407_14091.quadratic_intersecting_lt_minDegree`.
- Theorem 1.1 (lines 128–132, 226–283):
  `Papers.arxiv_2407_14091.minDegreeAt_le_choose_of_sized_intersecting`,
  `Papers.arxiv_2407_14091.exists_starAt_card_le_choose_of_sized_intersecting`,
  `Papers.arxiv_2407_14091.minDegreeAt_le_choose_of_sized_intersecting_fin`.
- Tightness by `1`-stars (lines 73, 122–125, 288):
  `Papers.arxiv_2407_14091.starFamily_minDegreeAt_eq`,
  `Papers.arxiv_2407_14091.exists_tight_dDegree_ekr_family`.
- Conjecture 4.1 and $d \in \{0, 1, 2\}$ cases (lines 291–295):
  `Papers.arxiv_2407_14091.MinDegreeEkrConjectureFor`,
  `Papers.arxiv_2407_14091.MinDegreeEkrConjecture`,
  `Papers.arxiv_2407_14091.minDegreeEkrConjectureFor_zero`,
  `Papers.arxiv_2407_14091.minDegreeEkrConjectureFor_one`,
  `Papers.arxiv_2407_14091.minDegreeEkrConjectureFor_two`.
-/

@[expose] public section

namespace Papers.arxiv_2407_14091

open Finset
open PaperLib

/-! ### 1. Linear-combination coefficients and Claims 1–3 -/

private noncomputable def coeffC (n k d : ℕ) : ℝ :=
  ((k - d : ℝ) / (n - k : ℝ)) * ((n - k).choose k : ℝ)

private noncomputable def coeffA (n k d i : ℕ) : ℝ :=
  coeffC n k d + (-1 : ℝ) ^ i * ((n - k - i).choose (k - i) : ℝ)

private noncomputable def coeffB (n k d i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * ((k - i).choose (d - i) : ℝ) * ((n - d - i).choose (d - i) : ℝ) *
    ((n - d - i).choose (k - d) : ℝ)

private noncomputable def coeffF (n k d : ℕ) : ℝ :=
  2 * ((n - d - 1).choose (k - d - 1) : ℝ) * ((n - d).choose d : ℝ) * (k.choose d : ℝ)

private noncomputable def coeffG (n k d : ℕ) : ℝ :=
  ((n - d - 1).choose (k - d - 1) : ℝ) ^ 2 * (n.choose d : ℝ) * ((n - d).choose d : ℝ)

private lemma descFactorial_mul_sub_factorial_nat {m r : ℕ} (hrm : r ≤ m) :
    m.descFactorial r * (m - r).factorial = m.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm r.factorial _,
    Nat.choose_mul_factorial_mul_factorial hrm]

private lemma choose_sub_mul_descFactorial_nat {m r j : ℕ} (hjr : j ≤ r) (hrm : r ≤ m) :
    (m - j).choose (r - j) * m.descFactorial j = m.choose r * r.descFactorial j := by
  have hpos : 0 < (r - j).factorial * (m - r).factorial := by positivity
  refine Nat.mul_right_cancel hpos ?_
  have hsub : m - j - (r - j) = m - r := by omega
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : r - j ≤ m - j)
  rw [hsub] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial hrm
  have h3 := descFactorial_mul_sub_factorial_nat (by omega : j ≤ m)
  have h4 := descFactorial_mul_sub_factorial_nat hjr
  calc
    (m - j).choose (r - j) * m.descFactorial j * ((r - j).factorial * (m - r).factorial)
        = ((m - j).choose (r - j) * (r - j).factorial * (m - r).factorial) *
            m.descFactorial j := by ring
    _ = (m - j).factorial * m.descFactorial j := by rw [h1]
    _ = m.factorial := by rw [mul_comm, h3]
    _ = (m.choose r * r.factorial * (m - r).factorial) := h2.symm
    _ = m.choose r * (r.descFactorial j * (r - j).factorial) * (m - r).factorial := by
        rw [h4]
    _ = m.choose r * r.descFactorial j * ((r - j).factorial * (m - r).factorial) := by ring

private lemma choose_sub_left_mul_descFactorial_nat {m r j : ℕ} (hjr : j + r ≤ m) :
    (m - j).choose r * m.descFactorial j = m.choose r * (m - r).descFactorial j := by
  have hpos : 0 < r.factorial * (m - r - j).factorial := by positivity
  refine Nat.mul_right_cancel hpos ?_
  have hsub : m - j - r = m - r - j := by omega
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ m - j)
  rw [hsub] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ m)
  have h3 := descFactorial_mul_sub_factorial_nat (by omega : j ≤ m)
  have h4 := descFactorial_mul_sub_factorial_nat (by omega : j ≤ m - r)
  have hsub2 : m - r - j = m - j - r := by omega
  calc
    (m - j).choose r * m.descFactorial j * (r.factorial * (m - r - j).factorial)
        = ((m - j).choose r * r.factorial * (m - r - j).factorial) * m.descFactorial j := by
          ring
    _ = (m - j).factorial * m.descFactorial j := by rw [h1]
    _ = m.factorial := by rw [mul_comm, h3]
    _ = (m.choose r * r.factorial * (m - r).factorial) := h2.symm
    _ = m.choose r * r.factorial * ((m - r).descFactorial j * (m - r - j).factorial) := by
        rw [h4]
    _ = m.choose r * (m - r).descFactorial j * (r.factorial * (m - r - j).factorial) := by
        ring

private lemma choose_nk_pred_eq {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n) :
    ((n - k - 1).choose (k - 1) : ℝ) = ((k : ℝ) / (n - k : ℝ)) * ((n - k).choose k : ℝ) := by
  have hnat := Nat.add_one_mul_choose_eq (n - k - 1) (k - 1)
  rw [show n - k - 1 + 1 = n - k by omega, show k - 1 + 1 = k by omega] at hnat
  have hreal : ((n - k : ℕ) : ℝ) * ((n - k - 1).choose (k - 1) : ℝ) =
      ((n - k).choose k : ℝ) * (k : ℝ) := by
    exact_mod_cast hnat
  have hnk : (n - k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
    linarith [show ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) by rw [Nat.cast_sub (by omega)]]
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by rw [Nat.cast_sub (by omega)]
  rw [hsub] at hreal
  field_simp
  linarith

private lemma coeffA_one_eq {n k d : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n) :
    coeffA n k d 1 = -(((d : ℝ) / (n - k : ℝ)) * ((n - k).choose k : ℝ)) := by
  rw [coeffA, coeffC, pow_one, choose_nk_pred_eq hk h2k]
  ring

private lemma coeffA_one_neg {n k d : ℕ} (hd : 1 ≤ d) (hdk : d < k) (h2k : 2 * k + 1 ≤ n) :
    coeffA n k d 1 < 0 := by
  rw [coeffA_one_eq (by omega) (by omega)]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (2 * k + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
    linarith
  have hc_pos : (0 : ℝ) < ((n - k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n - k)
  exact neg_neg_of_pos (mul_pos (div_pos hd_pos hnk_pos) hc_pos)

private lemma coeffB_one_neg {n k d : ℕ} (hd : 1 ≤ d) (hdk : d < k) (h2k : 2 * k + 1 ≤ n) :
    coeffB n k d 1 < 0 := by
  rw [coeffB, pow_one]
  have hc1 : (0 : ℝ) < ((k - 1).choose (d - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ k - 1)
  have hc2 : (0 : ℝ) < ((n - d - 1).choose (d - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ n - d - 1)
  have hc3 : (0 : ℝ) < ((n - d - 1).choose (k - d) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - d ≤ n - d - 1)
  have hprod : 0 < ((k - 1).choose (d - 1) : ℝ) * ((n - d - 1).choose (d - 1) : ℝ) *
      ((n - d - 1).choose (k - d) : ℝ) := mul_pos (mul_pos hc1 hc2) hc3
  linarith

private lemma coeffB_zero_pos {n k d : ℕ} (hdk : d < k) (h2k : 2 * k + 1 ≤ n) :
    0 < coeffB n k d 0 := by
  rw [coeffB, pow_zero, one_mul]
  simp only [Nat.sub_zero]
  have hc1 : (0 : ℝ) < (k.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hdk.le
  have hc2 : (0 : ℝ) < ((n - d).choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : d ≤ n - d)
  have hc3 : (0 : ℝ) < ((n - d).choose (k - d) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - d ≤ n - d)
  exact mul_pos (mul_pos hc1 hc2) hc3

private lemma choose_pred_relations {n k d : ℕ} (hd : 1 ≤ d) (hdk : d < k)
    (h2k : 2 * k + 1 ≤ n) :
    ((k - 1).choose (d - 1) : ℝ) = ((d : ℝ) / (k : ℝ)) * (k.choose d : ℝ) ∧
      ((n - d - 1).choose (d - 1) : ℝ) = ((d : ℝ) / (n - d : ℝ)) * ((n - d).choose d : ℝ) ∧
      ((n - d - 1).choose (k - d) : ℝ) =
        (((n - k : ℝ)) / (n - d : ℝ)) * ((n - d).choose (k - d) : ℝ) ∧
      ((n - d - 1).choose (k - d) : ℝ) =
        (((n - k : ℝ)) / (k - d : ℝ)) * ((n - d - 1).choose (k - d - 1) : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hnd_ne : (n : ℝ) - (d : ℝ) ≠ 0 := by
    have : (2 * k + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
    have : (d : ℝ) < (k : ℝ) := by exact_mod_cast hdk
    linarith
  have hkd_ne : (k : ℝ) - (d : ℝ) ≠ 0 := by
    have : (d : ℝ) < (k : ℝ) := by exact_mod_cast hdk
    linarith
  have h1 : (k : ℝ) * ((k - 1).choose (d - 1) : ℝ) = (k.choose d : ℝ) * (d : ℝ) := by
    have hn := Nat.add_one_mul_choose_eq (k - 1) (d - 1)
    rw [show k - 1 + 1 = k by omega, show d - 1 + 1 = d by omega] at hn
    exact_mod_cast hn
  have h2 : ((n - d : ℕ) : ℝ) * ((n - d - 1).choose (d - 1) : ℝ) =
      ((n - d).choose d : ℝ) * (d : ℝ) := by
    have hn := Nat.add_one_mul_choose_eq (n - d - 1) (d - 1)
    rw [show n - d - 1 + 1 = n - d by omega, show d - 1 + 1 = d by omega] at hn
    exact_mod_cast hn
  have h3 : ((n - d : ℕ) : ℝ) * ((n - d - 1).choose (k - d) : ℝ) =
      ((n - d).choose (k - d) : ℝ) * ((n - k : ℕ) : ℝ) := by
    have hn := Nat.add_one_mul_choose_eq (n - d - 1) (n - k - 1)
    rw [show n - d - 1 + 1 = n - d by omega, show n - k - 1 + 1 = n - k by omega] at hn
    have hs1 : (n - d - 1).choose (n - k - 1) = (n - d - 1).choose (k - d) := by
      rw [← Nat.choose_symm (by omega : k - d ≤ n - d - 1),
        show n - d - 1 - (k - d) = n - k - 1 by omega]
    have hs2 : (n - d).choose (n - k) = (n - d).choose (k - d) := by
      rw [← Nat.choose_symm (by omega : k - d ≤ n - d), show n - d - (k - d) = n - k by omega]
    rw [hs1, hs2] at hn
    exact_mod_cast hn
  have h4 : ((n - d - 1).choose (k - d) : ℝ) * ((k - d : ℕ) : ℝ) =
      ((n - d - 1).choose (k - d - 1) : ℝ) * ((n - k : ℕ) : ℝ) := by
    have hn := Nat.choose_succ_right_eq (n - d - 1) (k - d - 1)
    rw [show k - d - 1 + 1 = k - d by omega,
      show n - d - 1 - (k - d - 1) = n - k by omega] at hn
    exact_mod_cast hn
  have hnd_cast : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := by rw [Nat.cast_sub (by omega)]
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by rw [Nat.cast_sub (by omega)]
  have hkd_cast : ((k - d : ℕ) : ℝ) = (k : ℝ) - (d : ℝ) := by rw [Nat.cast_sub (by omega)]
  rw [hnd_cast] at h2 h3
  rw [hnk_cast] at h3 h4
  rw [hkd_cast] at h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp; linarith
  · field_simp; linarith
  · field_simp; linarith
  · field_simp; linarith

private lemma claim_zero_coeff_eq {n k d : ℕ} (hd : 1 ≤ d) (hdk : d < k) (h2k : 2 * k + 1 ≤ n) :
    coeffB n k d 0 - coeffA n k d 0 * coeffB n k d 1 / coeffA n k d 1 =
      (((n : ℝ) * ((k : ℝ) - (d : ℝ))) / ((k : ℝ) * ((n : ℝ) - (d : ℝ)))) * coeffB n k d 0 := by
  have ha1_eq := coeffA_one_eq (n := n) (k := k) (d := d) (by omega) (by omega)
  have ha1_ne : coeffA n k d 1 ≠ 0 := (coeffA_one_neg hd hdk h2k).ne
  have hnk_ne : (n : ℝ) - (k : ℝ) ≠ 0 := by
    have : (2 * k + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
    linarith
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hnd_ne : (n : ℝ) - (d : ℝ) ≠ 0 := by
    have : (2 * k + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
    have : (d : ℝ) < (k : ℝ) := by exact_mod_cast hdk
    linarith
  have ha0_eq : coeffA n k d 0 =
      (((n : ℝ) - (d : ℝ)) / ((n : ℝ) - (k : ℝ))) * ((n - k).choose k : ℝ) := by
    rw [coeffA, coeffC, pow_zero, one_mul, Nat.sub_zero, Nat.sub_zero]
    field_simp
    ring
  obtain ⟨hr1, hr2, hr3, -⟩ := choose_pred_relations hd hdk h2k
  have hb1_eq : coeffB n k d 1 =
      -(((d : ℝ) / (k : ℝ)) * ((d : ℝ) / ((n : ℝ) - (d : ℝ))) *
        (((n : ℝ) - (k : ℝ)) / ((n : ℝ) - (d : ℝ))) * coeffB n k d 0) := by
    rw [coeffB, coeffB, pow_one, pow_zero, one_mul, hr1, hr2, hr3]
    simp only [Nat.sub_zero]
    ring
  have hratio_a : coeffA n k d 0 / coeffA n k d 1 = -(((n : ℝ) - (d : ℝ)) / (d : ℝ)) := by
    have hchoose_ne : ((n - k).choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : k ≤ n - k)).ne'
    rw [ha0_eq, ha1_eq]
    field_simp
  have hdiv_eq : coeffA n k d 0 * coeffB n k d 1 / coeffA n k d 1 =
      (coeffA n k d 0 / coeffA n k d 1) * coeffB n k d 1 := by ring
  rw [hdiv_eq, hratio_a, hb1_eq]
  field_simp
  ring

private lemma claim_linear_coeff_eq {n k d : ℕ} (hd : 1 ≤ d) (hdk : d < k) (h2k : 2 * k + 1 ≤ n) :
    coeffF n k d - coeffB n k d 1 * coeffC n k d / coeffA n k d 1 =
      ((2 * (k : ℝ) * (n : ℝ) - (d : ℝ) * (k : ℝ) - (d : ℝ) * (n : ℝ)) /
        ((k : ℝ) * ((n : ℝ) - (d : ℝ)))) *
        (((n - d - 1).choose (k - d - 1) : ℝ) * ((n - d).choose d : ℝ) * (k.choose d : ℝ)) := by
  have ha1_eq := coeffA_one_eq (n := n) (k := k) (d := d) (by omega) (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hnd_ne : (n : ℝ) - (d : ℝ) ≠ 0 := by
    have : (2 * k + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
    have : (d : ℝ) < (k : ℝ) := by exact_mod_cast hdk
    linarith
  have hnk_ne : (n : ℝ) - (k : ℝ) ≠ 0 := by
    have : (2 * k + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
    linarith
  have hkd_ne : (k : ℝ) - (d : ℝ) ≠ 0 := by
    have : (d : ℝ) < (k : ℝ) := by exact_mod_cast hdk
    linarith
  have hchoose_ne : ((n - k).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ n - k)).ne'
  have hca_ratio : coeffC n k d / coeffA n k d 1 = -(((k : ℝ) - (d : ℝ)) / (d : ℝ)) := by
    rw [coeffC, ha1_eq]
    field_simp
  obtain ⟨hr1, hr2, -, hr4⟩ := choose_pred_relations hd hdk h2k
  have hmul : coeffB n k d 1 * coeffC n k d / coeffA n k d 1 =
      coeffB n k d 1 * (coeffC n k d / coeffA n k d 1) := by ring
  rw [hmul, hca_ratio, coeffB, pow_one, hr1, hr2, hr4, coeffF]
  field_simp
  ring

private lemma coeffA_ratio_eq_techS {n k d i : ℕ} (hi : 2 ≤ i) (hid : i ≤ d) (hdk : d < k)
    (h2k : 2 * k + 1 ≤ n) :
    coeffA n k d i / (-coeffA n k d 1) =
      (((k : ℝ) - (d : ℝ)) + (-1 : ℝ) ^ i * (k : ℝ) * techS k i n) / (d : ℝ) := by
  have ha1_eq := coeffA_one_eq (n := n) (k := k) (d := d) (by omega) (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hnk_ne : (n : ℝ) - (k : ℝ) ≠ 0 := by
    have : (2 * k + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
    linarith
  have hchoose_ne : ((n - k).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ n - k)).ne'
  have hdesc_ne : ((n - k - 1).descFactorial (i - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : i - 1 ≤ n - k - 1)).ne'
  have hrel_nat :
      (n - k - i).choose (k - i) * (n - k - 1).descFactorial (i - 1) * (n - k) =
        (n - k).choose k * (k - 1).descFactorial (i - 1) * k := by
    have h1 := choose_sub_left_mul_descFactorial_nat (m := n - k - 1) (r := k - i) (j := i - 1)
      (by omega)
    rw [show n - k - 1 - (i - 1) = n - k - i by omega,
      show n - k - 1 - (k - i) = n - 2 * k + i - 1 by omega] at h1
    have hpos : 0 < (k - i).factorial * (n - 2 * k).factorial := by positivity
    refine Nat.mul_right_cancel hpos ?_
    have hsub1 : n - k - i - (k - i) = n - 2 * k := by omega
    have hsub2 : n - k - k = n - 2 * k := by omega
    have hc1 := Nat.choose_mul_factorial_mul_factorial (by omega : k - i ≤ n - k - i)
    rw [hsub1] at hc1
    have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n - k)
    rw [hsub2] at hc2
    have hd1 := descFactorial_mul_sub_factorial_nat (by omega : i - 1 ≤ n - k - 1)
    rw [show n - k - 1 - (i - 1) = n - k - i by omega] at hd1
    have hd2 := descFactorial_mul_sub_factorial_nat (by omega : i - 1 ≤ k - 1)
    rw [show k - 1 - (i - 1) = k - i by omega] at hd2
    have hk_fac : (k - 1).factorial * k = k.factorial := by
      have hk_pos : 1 ≤ k := by omega
      have hsucc := Nat.factorial_succ (k - 1)
      rw [show k - 1 + 1 = k by omega, mul_comm] at hsucc
      exact hsucc.symm
    have hnk_fac : (n - k - 1).factorial * (n - k) = (n - k).factorial := by
      have hnk_pos : 1 ≤ n - k := by omega
      have hsucc := Nat.factorial_succ (n - k - 1)
      rw [show n - k - 1 + 1 = n - k by omega, mul_comm] at hsucc
      exact hsucc.symm
    calc
      (n - k - i).choose (k - i) * (n - k - 1).descFactorial (i - 1) * (n - k) *
            ((k - i).factorial * (n - 2 * k).factorial)
          = ((n - k - i).choose (k - i) * (k - i).factorial * (n - 2 * k).factorial) *
              (n - k - 1).descFactorial (i - 1) * (n - k) := by ring
      _ = (n - k - i).factorial * (n - k - 1).descFactorial (i - 1) * (n - k) := by rw [hc1]
      _ = (n - k - 1).factorial * (n - k) := by rw [mul_comm _ ((n - k - 1).descFactorial _), hd1]
      _ = (n - k).factorial := hnk_fac
      _ = (n - k).choose k * k.factorial * (n - 2 * k).factorial := hc2.symm
      _ = (n - k).choose k * ((k - 1).factorial * k) * (n - 2 * k).factorial := by rw [hk_fac]
      _ = (n - k).choose k * ((k - 1).descFactorial (i - 1) * (k - i).factorial * k) *
            (n - 2 * k).factorial := by rw [hd2]
      _ = (n - k).choose k * (k - 1).descFactorial (i - 1) * k *
            ((k - i).factorial * (n - 2 * k).factorial) := by ring
  have hrel : ((n - k - i).choose (k - i) : ℝ) * ((n - k - 1).descFactorial (i - 1) : ℝ) *
        ((n : ℝ) - (k : ℝ)) =
      ((n - k).choose k : ℝ) * ((k - 1).descFactorial (i - 1) : ℝ) * (k : ℝ) := by
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by rw [Nat.cast_sub (by omega)]
    rw [← hcast]
    exact_mod_cast hrel_nat
  have hchoose_eq : ((n - k - i).choose (k - i) : ℝ) =
      ((k : ℝ) / ((n : ℝ) - (k : ℝ))) * ((n - k).choose k : ℝ) * techS k i n := by
    rw [techS_def]
    field_simp
    linarith
  rw [coeffA, coeffC, ha1_eq, hchoose_eq]
  field_simp

private lemma coeffB_ratio_eq_techT {n k d i : ℕ} (hi : 2 ≤ i) (hid : i ≤ d) (hdk : d < k)
    (h2k : 2 * k + 1 ≤ n) :
    coeffB n k d i / (-coeffB n k d 1) = (-1 : ℝ) ^ i * techT k d i n := by
  have h1_nat := choose_sub_mul_descFactorial_nat (m := k - 1) (r := d - 1) (j := i - 1)
    (by omega) (by omega)
  rw [show k - 1 - (i - 1) = k - i by omega, show d - 1 - (i - 1) = d - i by omega] at h1_nat
  have h2_nat := choose_sub_mul_descFactorial_nat (m := n - d - 1) (r := d - 1) (j := i - 1)
    (by omega) (by omega)
  rw [show n - d - 1 - (i - 1) = n - d - i by omega,
    show d - 1 - (i - 1) = d - i by omega] at h2_nat
  have h3_nat := choose_sub_left_mul_descFactorial_nat (m := n - d - 1) (r := k - d) (j := i - 1)
    (by omega)
  rw [show n - d - 1 - (i - 1) = n - d - i by omega,
    show n - d - 1 - (k - d) = n - k - 1 by omega] at h3_nat
  have h1 : ((k - i).choose (d - i) : ℝ) * ((k - 1).descFactorial (i - 1) : ℝ) =
      ((k - 1).choose (d - 1) : ℝ) * ((d - 1).descFactorial (i - 1) : ℝ) := by
    exact_mod_cast h1_nat
  have h2 : ((n - d - i).choose (d - i) : ℝ) * ((n - d - 1).descFactorial (i - 1) : ℝ) =
      ((n - d - 1).choose (d - 1) : ℝ) * ((d - 1).descFactorial (i - 1) : ℝ) := by
    exact_mod_cast h2_nat
  have h3 : ((n - d - i).choose (k - d) : ℝ) * ((n - d - 1).descFactorial (i - 1) : ℝ) =
      ((n - d - 1).choose (k - d) : ℝ) * ((n - k - 1).descFactorial (i - 1) : ℝ) := by
    exact_mod_cast h3_nat
  have hc1_ne : ((k - 1).choose (d - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : d - 1 ≤ k - 1)).ne'
  have hc2_ne : ((n - d - 1).choose (d - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : d - 1 ≤ n - d - 1)).ne'
  have hc3_ne : ((n - d - 1).choose (k - d) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k - d ≤ n - d - 1)).ne'
  have hd1_ne : ((k - 1).descFactorial (i - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : i - 1 ≤ k - 1)).ne'
  have hd2_ne : ((n - d - 1).descFactorial (i - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : i - 1 ≤ n - d - 1)).ne'
  rw [coeffB, coeffB, pow_one, techT_def]
  field_simp
  have hmul :
      ((k - i).choose (d - i) : ℝ) * ((n - d - i).choose (d - i) : ℝ) *
          ((n - d - i).choose (k - d) : ℝ) * ((n - d - 1).descFactorial (i - 1) : ℝ) ^ 2 *
          ((k - 1).descFactorial (i - 1) : ℝ) =
        ((k - 1).choose (d - 1) : ℝ) * ((n - d - 1).choose (d - 1) : ℝ) *
          ((n - d - 1).choose (k - d) : ℝ) * ((d - 1).descFactorial (i - 1) : ℝ) ^ 2 *
          ((n - k - 1).descFactorial (i - 1) : ℝ) := by
    calc
      ((k - i).choose (d - i) : ℝ) * ((n - d - i).choose (d - i) : ℝ) *
            ((n - d - i).choose (k - d) : ℝ) * ((n - d - 1).descFactorial (i - 1) : ℝ) ^ 2 *
            ((k - 1).descFactorial (i - 1) : ℝ)
          = (((k - i).choose (d - i) : ℝ) * ((k - 1).descFactorial (i - 1) : ℝ)) *
              (((n - d - i).choose (d - i) : ℝ) * ((n - d - 1).descFactorial (i - 1) : ℝ)) *
              (((n - d - i).choose (k - d) : ℝ) * ((n - d - 1).descFactorial (i - 1) : ℝ)) := by
            ring
      _ = (((k - 1).choose (d - 1) : ℝ) * ((d - 1).descFactorial (i - 1) : ℝ)) *
            (((n - d - 1).choose (d - 1) : ℝ) * ((d - 1).descFactorial (i - 1) : ℝ)) *
            (((n - d - 1).choose (k - d) : ℝ) * ((n - k - 1).descFactorial (i - 1) : ℝ)) := by
          rw [h1, h2, h3]
      _ = ((k - 1).choose (d - 1) : ℝ) * ((n - d - 1).choose (d - 1) : ℝ) *
            ((n - d - 1).choose (k - d) : ℝ) * ((d - 1).descFactorial (i - 1) : ℝ) ^ 2 *
            ((n - k - 1).descFactorial (i - 1) : ℝ) := by ring
  nlinarith [hmul]

private lemma claim_two_coeff_nonpos {n k d i : ℕ} (hi : 2 ≤ i) (hid : i ≤ d) (hdk : d < k)
    (hn : 2 * k + 2 * d - 3 ≤ n) :
    coeffB n k d i - coeffA n k d i * coeffB n k d 1 / coeffA n k d 1 ≤ 0 := by
  have hd : 1 ≤ d := by omega
  have h2k : 2 * k + 1 ≤ n := by omega
  have ha1 : coeffA n k d 1 < 0 := coeffA_one_neg hd hdk h2k
  have hb1 : coeffB n k d 1 < 0 := coeffB_one_neg hd hdk h2k
  have hneg_b1 : 0 < -coeffB n k d 1 := by linarith
  have hneg_a1 : 0 < -coeffA n k d 1 := by linarith
  have hratio : coeffB n k d i / (-coeffB n k d 1) ≤ coeffA n k d i / (-coeffA n k d 1) := by
    rw [coeffB_ratio_eq_techT hi hid hdk h2k, coeffA_ratio_eq_techS hi hid hdk h2k]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    rw [le_div_iff₀ hd_pos]
    rcases Nat.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hpow : (-1 : ℝ) ^ i = 1 := by
        rw [hm, ← two_mul, pow_mul]
        norm_num
      rw [hpow, one_mul]
      have hts : techT k d i n < techS k i n := techT_lt_techS_of_two_le hi hid hdk h2k
      have hdk_r : (d : ℝ) < (k : ℝ) := by exact_mod_cast hdk
      have hts_pos : 0 < techS k i n := techS_pos (by omega) (by omega) (by omega)
      nlinarith
    · have hi3 : 3 ≤ i := by
        by_contra hlt
        have hi2 : i = 2 := by omega
        omega
      have hpow : (-1 : ℝ) ^ i = -1 := by
        rw [hm, pow_add, pow_mul, pow_one]
        norm_num
      rw [hpow]
      have htech := technical_falling_factorial_ineq hi3 hid hdk hn
      linarith
  have hmul : coeffB n k d i ≤ (-coeffB n k d 1) * (coeffA n k d i / (-coeffA n k d 1)) :=
    ((div_le_iff₀ hneg_b1).mp hratio).trans_eq (mul_comm _ _)
  have heq : (-coeffB n k d 1) * (coeffA n k d i / (-coeffA n k d 1)) =
      coeffA n k d i * coeffB n k d 1 / coeffA n k d 1 := by
    field_simp
  linarith

/-! ### 2. Quadratic inequality (`\label{imp_ineq}`) -/

private lemma quadratic_factor_identities {n k d : ℕ} (hd : 1 ≤ d) (hdk : d < k)
    (h2k : 2 * k + 1 ≤ n) :
    let A : ℝ :=
      (((n : ℝ) * ((k : ℝ) - (d : ℝ))) / ((k : ℝ) * ((n : ℝ) - (d : ℝ)))) *
        (coeffB n k d 0 / (n.choose k : ℝ))
    let r₁ : ℝ := ((n - 1).choose (k - 1) : ℝ)
    let r₂ : ℝ := ((n - d - 1).choose (k - d - 1) : ℝ) * ((n.choose d : ℝ) / (k.choose d : ℝ))
    0 < A ∧
      A * (r₁ + r₂) =
        ((2 * (k : ℝ) * (n : ℝ) - (d : ℝ) * (k : ℝ) - (d : ℝ) * (n : ℝ)) /
          ((k : ℝ) * ((n : ℝ) - (d : ℝ)))) *
          (((n - d - 1).choose (k - d - 1) : ℝ) * ((n - d).choose d : ℝ) * (k.choose d : ℝ)) ∧
      A * (r₁ * r₂) = coeffG n k d := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnd_pos : (0 : ℝ) < (n : ℝ) - (d : ℝ) := by
    have : (2 * k + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
    have : (d : ℝ) < (k : ℝ) := by exact_mod_cast hdk
    linarith
  have hkd_pos : (0 : ℝ) < (k : ℝ) - (d : ℝ) := by
    have : (d : ℝ) < (k : ℝ) := by exact_mod_cast hdk
    linarith
  have hnk_pos : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hkd_c_pos : (0 : ℝ) < (k.choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos hdk.le
  have hb0_pos : 0 < coeffB n k d 0 := coeffB_zero_pos hdk h2k
  have hA_pos :
      0 < (((n : ℝ) * ((k : ℝ) - (d : ℝ))) / ((k : ℝ) * ((n : ℝ) - (d : ℝ)))) *
        (coeffB n k d 0 / (n.choose k : ℝ)) := by
    positivity
  have hid1 : (n.choose d : ℝ) * ((n - d).choose (k - d) : ℝ) =
      (n.choose k : ℝ) * (k.choose d : ℝ) := by
    have hnat : n.choose d * (n - d).choose (k - d) = n.choose k * k.choose d := by
      exact (Nat.choose_mul hdk.le).symm
    exact_mod_cast hnat
  have hid2 : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (k : ℝ) * (n.choose k : ℝ) := by
    have hnat := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    rw [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at hnat
    have hnat' : n * (n - 1).choose (k - 1) = k * n.choose k := by
      rw [hnat, mul_comm]
    exact_mod_cast hnat'
  have hid3 : ((n : ℝ) - (d : ℝ)) * ((n - d - 1).choose (k - d - 1) : ℝ) =
      ((k : ℝ) - (d : ℝ)) * ((n - d).choose (k - d) : ℝ) := by
    have hnat := Nat.add_one_mul_choose_eq (n - d - 1) (k - d - 1)
    rw [show n - d - 1 + 1 = n - d by omega, show k - d - 1 + 1 = k - d by omega] at hnat
    have hnat' : (n - d) * (n - d - 1).choose (k - d - 1) =
        (k - d) * (n - d).choose (k - d) := by
      rw [hnat, mul_comm]
    have hnd_c : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := by rw [Nat.cast_sub (by omega)]
    have hkd_c : ((k - d : ℕ) : ℝ) = (k : ℝ) - (d : ℝ) := by rw [Nat.cast_sub (by omega)]
    rw [← hnd_c, ← hkd_c]
    exact_mod_cast hnat'
  refine ⟨hA_pos, ?_, ?_⟩
  · have hnd_choose_ne : (n.choose d : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : d ≤ n)).ne'
    rw [coeffB, pow_zero, one_mul]
    simp only [Nat.sub_zero]
    have hA_simp :
        (((n : ℝ) * ((k : ℝ) - (d : ℝ))) / ((k : ℝ) * ((n : ℝ) - (d : ℝ)))) *
            (((k.choose d : ℝ) * ((n - d).choose d : ℝ) * ((n - d).choose (k - d) : ℝ)) /
              (n.choose k : ℝ)) =
          (((n : ℝ) * ((k : ℝ) - (d : ℝ))) / ((k : ℝ) * ((n : ℝ) - (d : ℝ)))) *
            (((k.choose d : ℝ) ^ 2 * ((n - d).choose d : ℝ)) / (n.choose d : ℝ)) := by
      field_simp
      nlinarith [hid1]
    rw [hA_simp]
    have hterm1 :
        (((n : ℝ) * ((k : ℝ) - (d : ℝ))) / ((k : ℝ) * ((n : ℝ) - (d : ℝ)))) *
            (((k.choose d : ℝ) ^ 2 * ((n - d).choose d : ℝ)) / (n.choose d : ℝ)) *
            ((n - 1).choose (k - 1) : ℝ) =
          ((n - d - 1).choose (k - d - 1) : ℝ) * ((n - d).choose d : ℝ) * (k.choose d : ℝ) := by
      field_simp
      calc
        (n : ℝ) * ((k : ℝ) - (d : ℝ)) * (k.choose d : ℝ) * ((n - d).choose d : ℝ) *
              ((n - 1).choose (k - 1) : ℝ)
            = ((k : ℝ) - (d : ℝ)) * (k.choose d : ℝ) * ((n - d).choose d : ℝ) *
                ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ)) := by ring
        _ = ((k : ℝ) - (d : ℝ)) * ((n.choose k : ℝ) * (k.choose d : ℝ)) *
                ((n - d).choose d : ℝ) * (k : ℝ) := by rw [hid2]; ring
        _ = ((k : ℝ) - (d : ℝ)) * ((n.choose d : ℝ) * ((n - d).choose (k - d) : ℝ)) *
                ((n - d).choose d : ℝ) * (k : ℝ) := by rw [hid1]
        _ = (k : ℝ) * (((k : ℝ) - (d : ℝ)) * ((n - d).choose (k - d) : ℝ)) *
                ((n - d).choose d : ℝ) * (n.choose d : ℝ) := by ring
        _ = (k : ℝ) * (((n : ℝ) - (d : ℝ)) * ((n - d - 1).choose (k - d - 1) : ℝ)) *
                ((n - d).choose d : ℝ) * (n.choose d : ℝ) := by rw [hid3]
        _ = (k : ℝ) * ((n : ℝ) - (d : ℝ)) * ((n - d).choose d : ℝ) * (n.choose d : ℝ) *
                ((n - d - 1).choose (k - d - 1) : ℝ) := by ring
    have hterm2 :
        (((n : ℝ) * ((k : ℝ) - (d : ℝ))) / ((k : ℝ) * ((n : ℝ) - (d : ℝ)))) *
            (((k.choose d : ℝ) ^ 2 * ((n - d).choose d : ℝ)) / (n.choose d : ℝ)) *
            (((n - d - 1).choose (k - d - 1) : ℝ) * ((n.choose d : ℝ) / (k.choose d : ℝ))) =
          (((n : ℝ) * ((k : ℝ) - (d : ℝ))) / ((k : ℝ) * ((n : ℝ) - (d : ℝ)))) *
            (((n - d - 1).choose (k - d - 1) : ℝ) * ((n - d).choose d : ℝ) * (k.choose d : ℝ)) := by
      field_simp
    rw [mul_add, hterm1, hterm2]
    field_simp
    ring
  · rw [coeffB, pow_zero, one_mul, coeffG]
    simp only [Nat.sub_zero]
    field_simp
    calc
      (n : ℝ) * ((k : ℝ) - (d : ℝ)) * ((n - d).choose d : ℝ) * ((n - d).choose (k - d) : ℝ) *
            ((n - 1).choose (k - 1) : ℝ) * ((n - d - 1).choose (k - d - 1) : ℝ) *
            (n.choose d : ℝ)
          = (((k : ℝ) - (d : ℝ)) * ((n - d).choose (k - d) : ℝ)) *
              ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ)) *
              (((n - d).choose d : ℝ) * ((n - d - 1).choose (k - d - 1) : ℝ) *
                (n.choose d : ℝ)) := by ring
      _ = (((n : ℝ) - (d : ℝ)) * ((n - d - 1).choose (k - d - 1) : ℝ)) *
              ((k : ℝ) * (n.choose k : ℝ)) *
              (((n - d).choose d : ℝ) * ((n - d - 1).choose (k - d - 1) : ℝ) *
                (n.choose d : ℝ)) := by rw [hid3, hid2]
      _ = (k : ℝ) * ((n : ℝ) - (d : ℝ)) * ((n - d).choose d : ℝ) * (n.choose k : ℝ) *
              ((n - d - 1).choose (k - d - 1) : ℝ) ^ 2 * (n.choose d : ℝ) := by ring

private theorem quadratic_intersecting_lt_minDegree_aux {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k d : ℕ} (hd1 : 1 ≤ d) (hdk : d < k)
    (h2k : 2 * k + 1 ≤ Fintype.card α) (hn : 2 * k + 2 * d - 3 ≤ Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k)
    (hint : (ℱ : Set (Finset α)).Intersecting)
    (hdeg : (Fintype.card α - d - 1).choose (k - d - 1) < ℱ.minDegreeAt d) :
    0 <
      ((#ℱ : ℝ) - ((Fintype.card α - 1).choose (k - 1) : ℝ)) *
        ((#ℱ : ℝ) - ((Fintype.card α - d - 1).choose (k - d - 1) : ℝ) *
          (((Fintype.card α).choose d : ℝ) / (k.choose d : ℝ))) := by
  set n := Fintype.card α
  set v := Johnson.sliceIndicator k ℱ
  have hspec1 := spectral_intersecting_ineq hd1 hdk h2k hsz hint
  have hspec2 := spectral_minDegree_ineq_strict hdk (by omega) hsz hdeg
  have h1_rew :
      (∑ i ∈ Finset.range (d + 1), coeffA n k d i * ‖Johnson.harmonicProj k i v‖ ^ 2) -
          coeffC n k d * (#ℱ : ℝ) ≤ 0 := by
    simpa [coeffA, coeffC, n, v] using hspec1
  have h2_rew :
      0 < (∑ j ∈ Finset.range (d + 1), coeffB n k d j * ‖Johnson.harmonicProj k j v‖ ^ 2) -
        coeffF n k d * (#ℱ : ℝ) + coeffG n k d := by
    simpa [coeffB, coeffF, coeffG, n, v, mul_assoc] using hspec2
  have ha1_neg : coeffA n k d 1 < 0 := coeffA_one_neg hd1 hdk h2k
  have hb1_neg : coeffB n k d 1 < 0 := coeffB_one_neg hd1 hdk h2k
  have hratio_pos : 0 < coeffB n k d 1 / coeffA n k d 1 := div_pos_of_neg_of_neg hb1_neg ha1_neg
  have hcomb_1 :
      (coeffB n k d 1 / coeffA n k d 1) *
          ((∑ i ∈ Finset.range (d + 1), coeffA n k d i * ‖Johnson.harmonicProj k i v‖ ^ 2) -
            coeffC n k d * (#ℱ : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hratio_pos.le h1_rew
  have hcomb_lt :
      0 <
        (∑ i ∈ Finset.range (d + 1),
            (coeffB n k d i - coeffA n k d i * coeffB n k d 1 / coeffA n k d 1) *
              ‖Johnson.harmonicProj k i v‖ ^ 2) -
          (coeffF n k d - coeffB n k d 1 * coeffC n k d / coeffA n k d 1) * (#ℱ : ℝ) +
          coeffG n k d := by
    have hid :
        (∑ i ∈ Finset.range (d + 1),
              (coeffB n k d i - coeffA n k d i * coeffB n k d 1 / coeffA n k d 1) *
                ‖Johnson.harmonicProj k i v‖ ^ 2) -
            (coeffF n k d - coeffB n k d 1 * coeffC n k d / coeffA n k d 1) * (#ℱ : ℝ) +
            coeffG n k d =
          ((∑ j ∈ Finset.range (d + 1), coeffB n k d j * ‖Johnson.harmonicProj k j v‖ ^ 2) -
            coeffF n k d * (#ℱ : ℝ) + coeffG n k d) -
          (coeffB n k d 1 / coeffA n k d 1) *
            ((∑ i ∈ Finset.range (d + 1), coeffA n k d i * ‖Johnson.harmonicProj k i v‖ ^ 2) -
              coeffC n k d * (#ℱ : ℝ)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      have hterm :
          ∑ i ∈ Finset.range (d + 1),
              (coeffA n k d i * coeffB n k d 1 / coeffA n k d 1) *
                ‖Johnson.harmonicProj k i v‖ ^ 2 =
            ∑ i ∈ Finset.range (d + 1),
              (coeffB n k d 1 / coeffA n k d 1) *
                (coeffA n k d i * ‖Johnson.harmonicProj k i v‖ ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hterm, ← Finset.mul_sum]
      ring
    linarith
  have hsplit :
      ∑ i ∈ Finset.range (d + 1),
          (coeffB n k d i - coeffA n k d i * coeffB n k d 1 / coeffA n k d 1) *
            ‖Johnson.harmonicProj k i v‖ ^ 2 =
        (coeffB n k d 0 - coeffA n k d 0 * coeffB n k d 1 / coeffA n k d 1) *
            ‖Johnson.harmonicProj k 0 v‖ ^ 2 +
          ∑ i ∈ Finset.Ico 2 (d + 1),
            (coeffB n k d i - coeffA n k d i * coeffB n k d 1 / coeffA n k d 1) *
              ‖Johnson.harmonicProj k i v‖ ^ 2 := by
    have hsplit_0 := Finset.sum_range_succ'
      (fun i ↦ (coeffB n k d i - coeffA n k d i * coeffB n k d 1 / coeffA n k d 1) *
        ‖Johnson.harmonicProj k i v‖ ^ 2) d
    have hterm1 :
        (coeffB n k d 1 - coeffA n k d 1 * coeffB n k d 1 / coeffA n k d 1) *
          ‖Johnson.harmonicProj k 1 v‖ ^ 2 = 0 := by
      have ha1_ne : coeffA n k d 1 ≠ 0 := ha1_neg.ne
      field_simp
      ring
    have hsum_Ico :
        ∑ i ∈ Finset.range (d + 1),
            (coeffB n k d i - coeffA n k d i * coeffB n k d 1 / coeffA n k d 1) *
              ‖Johnson.harmonicProj k i v‖ ^ 2 =
          (coeffB n k d 0 - coeffA n k d 0 * coeffB n k d 1 / coeffA n k d 1) *
              ‖Johnson.harmonicProj k 0 v‖ ^ 2 +
            (coeffB n k d 1 - coeffA n k d 1 * coeffB n k d 1 / coeffA n k d 1) *
              ‖Johnson.harmonicProj k 1 v‖ ^ 2 +
            ∑ i ∈ Finset.Ico 2 (d + 1),
              (coeffB n k d i - coeffA n k d i * coeffB n k d 1 / coeffA n k d 1) *
                ‖Johnson.harmonicProj k i v‖ ^ 2 := by
      rw [Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le 2) (by omega : 2 ≤ d + 1)]
      have h02 : Finset.Ico 0 2 = {0, 1} := by decide
      rw [h02, Finset.sum_pair (by decide)]
    rw [hsum_Ico, hterm1, add_zero]
  have htail_nonpos :
      ∑ i ∈ Finset.Ico 2 (d + 1),
          (coeffB n k d i - coeffA n k d i * coeffB n k d 1 / coeffA n k d 1) *
            ‖Johnson.harmonicProj k i v‖ ^ 2 ≤ 0 := by
    refine Finset.sum_nonpos fun i hi ↦ ?_
    have hi_mem := Finset.mem_Ico.mp hi
    exact mul_nonpos_of_nonpos_of_nonneg
      (claim_two_coeff_nonpos hi_mem.1 (by omega) hdk hn) (sq_nonneg _)
  have hnorm0 : ‖Johnson.harmonicProj k 0 v‖ ^ 2 = (#ℱ : ℝ) ^ 2 / (n.choose k : ℝ) := by
    rw [Johnson.norm_sq_harmonicProj_zero (by omega : k ≤ n) v, Johnson.sum_sliceIndicator hsz]
  have h0_pos :
      0 < (coeffB n k d 0 - coeffA n k d 0 * coeffB n k d 1 / coeffA n k d 1) *
        ‖Johnson.harmonicProj k 0 v‖ ^ 2 -
        (coeffF n k d - coeffB n k d 1 * coeffC n k d / coeffA n k d 1) * (#ℱ : ℝ) +
        coeffG n k d := by
    rw [hsplit] at hcomb_lt
    linarith
  rw [claim_zero_coeff_eq hd1 hdk h2k, claim_linear_coeff_eq hd1 hdk h2k, hnorm0] at h0_pos
  obtain ⟨hA_pos, hsum_roots, hprod_roots⟩ := quadratic_factor_identities hd1 hdk h2k
  set A : ℝ :=
    (((n : ℝ) * ((k : ℝ) - (d : ℝ))) / ((k : ℝ) * ((n : ℝ) - (d : ℝ)))) *
      (coeffB n k d 0 / (n.choose k : ℝ))
  set r₁ : ℝ := ((n - 1).choose (k - 1) : ℝ)
  set r₂ : ℝ := ((n - d - 1).choose (k - d - 1) : ℝ) * ((n.choose d : ℝ) / (k.choose d : ℝ))
  have hfactor :
      A * ((#ℱ : ℝ) - r₁) * ((#ℱ : ℝ) - r₂) =
        (((n : ℝ) * ((k : ℝ) - (d : ℝ))) / ((k : ℝ) * ((n : ℝ) - (d : ℝ)))) * coeffB n k d 0 *
            ((#ℱ : ℝ) ^ 2 / (n.choose k : ℝ)) -
          ((2 * (k : ℝ) * (n : ℝ) - (d : ℝ) * (k : ℝ) - (d : ℝ) * (n : ℝ)) /
            ((k : ℝ) * ((n : ℝ) - (d : ℝ)))) *
            (((n - d - 1).choose (k - d - 1) : ℝ) * ((n - d).choose d : ℝ) * (k.choose d : ℝ)) *
            (#ℱ : ℝ) +
          coeffG n k d := by
    have h1 : A * ((#ℱ : ℝ) ^ 2 / 1) =
        (((n : ℝ) * ((k : ℝ) - (d : ℝ))) / ((k : ℝ) * ((n : ℝ) - (d : ℝ)))) * coeffB n k d 0 *
          ((#ℱ : ℝ) ^ 2 / (n.choose k : ℝ)) := by
      simp only [A, div_one]
      ring
    calc
      A * ((#ℱ : ℝ) - r₁) * ((#ℱ : ℝ) - r₂)
          = A * (#ℱ : ℝ) ^ 2 - (A * (r₁ + r₂)) * (#ℱ : ℝ) + A * (r₁ * r₂) := by ring
      _ = (((n : ℝ) * ((k : ℝ) - (d : ℝ))) / ((k : ℝ) * ((n : ℝ) - (d : ℝ)))) * coeffB n k d 0 *
              ((#ℱ : ℝ) ^ 2 / (n.choose k : ℝ)) -
            ((2 * (k : ℝ) * (n : ℝ) - (d : ℝ) * (k : ℝ) - (d : ℝ) * (n : ℝ)) /
              ((k : ℝ) * ((n : ℝ) - (d : ℝ)))) *
              (((n - d - 1).choose (k - d - 1) : ℝ) * ((n - d).choose d : ℝ) *
                (k.choose d : ℝ)) *
              (#ℱ : ℝ) +
            coeffG n k d := by
          rw [hsum_roots, hprod_roots]
          simp only [A]
          ring
  have hprod_pos : 0 < A * (((#ℱ : ℝ) - r₁) * ((#ℱ : ℝ) - r₂)) := by
    nlinarith [hfactor, h0_pos]
  exact (mul_pos_iff_of_pos_left hA_pos).mp hprod_pos

/-- Quadratic inequality `\label{imp_ineq}` derived from `spectral_intersecting_ineq`,
`spectral_minDegree_ineq_strict`, and `technical_falling_factorial_ineq` under the assumption
`(n - d - 1).choose (k - d - 1) < ℱ.minDegreeAt d`. -/
theorem quadratic_intersecting_lt_minDegree {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k d : ℕ} (hd : 2 ≤ d) (hdk : d < k)
    (hn : 2 * k + 2 * d - 3 ≤ Fintype.card α) (hsz : (ℱ : Set (Finset α)).Sized k)
    (hint : (ℱ : Set (Finset α)).Intersecting)
    (hdeg : (Fintype.card α - d - 1).choose (k - d - 1) < ℱ.minDegreeAt d) :
    0 <
      ((#ℱ : ℝ) - ((Fintype.card α - 1).choose (k - 1) : ℝ)) *
        ((#ℱ : ℝ) - ((Fintype.card α - d - 1).choose (k - d - 1) : ℝ) *
          (((Fintype.card α).choose d : ℝ) / (k.choose d : ℝ))) :=
  quadratic_intersecting_lt_minDegree_aux (by omega) hdk (by omega) hn hsz hint hdeg

/-! ### 3. Main $d$-degree Erdős–Ko–Rado theorem (`\label{thm_main}`) -/

private theorem minDegreeAt_le_choose_of_sized_intersecting_aux {α : Type*}
    [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k d : ℕ} (hd1 : 1 ≤ d) (hdk : d < k)
    (h2k : 2 * k + 1 ≤ Fintype.card α) (hn : 2 * k + 2 * d - 3 ≤ Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k)
    (hint : (ℱ : Set (Finset α)).Intersecting) :
    ℱ.minDegreeAt d ≤ (Fintype.card α - d - 1).choose (k - d - 1) := by
  by_contra hlt
  have hdeg : (Fintype.card α - d - 1).choose (k - d - 1) < ℱ.minDegreeAt d := Nat.lt_of_not_le hlt
  have hquad := quadratic_intersecting_lt_minDegree_aux hd1 hdk h2k hn hsz hint hdeg
  have hdc_nat : (Fintype.card α - d - 1).choose (k - d - 1) * (Fintype.card α).choose d <
      k.choose d * #ℱ :=
    Finset.lt_card_mul_choose_of_lt_minDegreeAt (by omega : d ≤ Fintype.card α) hsz hdeg
  have hkd_pos : (0 : ℝ) < (k.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hdk.le
  have hdc_real :
      ((Fintype.card α - d - 1).choose (k - d - 1) : ℝ) *
          (((Fintype.card α).choose d : ℝ) / (k.choose d : ℝ)) <
        (#ℱ : ℝ) := by
    have hnat_r :
        ((Fintype.card α - d - 1).choose (k - d - 1) : ℝ) * ((Fintype.card α).choose d : ℝ) <
          (k.choose d : ℝ) * (#ℱ : ℝ) := by
      exact_mod_cast hdc_nat
    rw [mul_div_assoc', div_lt_iff₀ hkd_pos]
    linarith
  have hekr_nat : #ℱ ≤ (Fintype.card α - 1).choose (k - 1) :=
    Finset.card_le_choose_pred_of_sized_intersecting (by omega : 1 ≤ k)
      (by omega : 2 * k ≤ Fintype.card α) hsz hint
  have hekr_real : (#ℱ : ℝ) ≤ ((Fintype.card α - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast hekr_nat
  have hfactor_le :
      ((#ℱ : ℝ) - ((Fintype.card α - 1).choose (k - 1) : ℝ)) *
          ((#ℱ : ℝ) - ((Fintype.card α - d - 1).choose (k - d - 1) : ℝ) *
            (((Fintype.card α).choose d : ℝ) / (k.choose d : ℝ))) ≤
        0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hekr_real) (sub_nonneg.mpr hdc_real.le)
  linarith

/-- **Main Theorem (`\label{thm_main}`)**: for any finite type `α` and integers `2 ≤ d < k` with
`2 * k + 2 * d - 3 ≤ Fintype.card α`, every `k`-uniform intersecting family `ℱ : Finset (Finset α)`
satisfies `ℱ.minDegreeAt d ≤ (Fintype.card α - d - 1).choose (k - d - 1)`. -/
theorem minDegreeAt_le_choose_of_sized_intersecting {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k d : ℕ} (hd : 2 ≤ d) (hdk : d < k)
    (hn : 2 * k + 2 * d - 3 ≤ Fintype.card α) (hsz : (ℱ : Set (Finset α)).Sized k)
    (hint : (ℱ : Set (Finset α)).Intersecting) :
    ℱ.minDegreeAt d ≤ (Fintype.card α - d - 1).choose (k - d - 1) :=
  minDegreeAt_le_choose_of_sized_intersecting_aux (by omega) hdk (by omega) hn hsz hint

/-- Existential `d`-subset formulation of the main theorem: under `2 ≤ d < k` and
`2 * k + 2 * d - 3 ≤ Fintype.card α`, there exists `S : Finset α` with `#S = d` contained in at
most `(Fintype.card α - d - 1).choose (k - d - 1)` sets of `ℱ`. -/
theorem exists_starAt_card_le_choose_of_sized_intersecting {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k d : ℕ} (hd : 2 ≤ d) (hdk : d < k)
    (hn : 2 * k + 2 * d - 3 ≤ Fintype.card α) (hsz : (ℱ : Set (Finset α)).Sized k)
    (hint : (ℱ : Set (Finset α)).Intersecting) :
    ∃ S : Finset α, #S = d ∧ #(ℱ.starAt S) ≤ (Fintype.card α - d - 1).choose (k - d - 1) := by
  obtain ⟨S, hScard, hSmin⟩ :=
    Finset.exists_card_starAt_eq_minDegreeAt ℱ (by omega : d ≤ Fintype.card α)
  exact ⟨S, hScard,
    hSmin.le.trans (minDegreeAt_le_choose_of_sized_intersecting hd hdk hn hsz hint)⟩

/-- Explicit `[n]` specialization of `minDegreeAt_le_choose_of_sized_intersecting` on `Fin n`. -/
theorem minDegreeAt_le_choose_of_sized_intersecting_fin {n k d : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hd : 2 ≤ d) (hdk : d < k) (hn : 2 * k + 2 * d - 3 ≤ n)
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k) (hint : (ℱ : Set (Finset (Fin n))).Intersecting) :
    ℱ.minDegreeAt d ≤ (n - d - 1).choose (k - d - 1) := by
  simpa only [Fintype.card_fin] using
    minDegreeAt_le_choose_of_sized_intersecting hd hdk (by simpa using hn) hsz hint

/-! ### 4. Tightness by `1`-stars and joint intended-domain non-vacuity -/

private lemma card_starAt_starFamily_notMem {α : Type*} [Fintype α] [DecidableEq α]
    {x₀ : α} {S : Finset α} {k d : ℕ} (hdk : d < k) (hScard : #S = d) (hx₀ : x₀ ∉ S) :
    #((Finset.starFamily x₀ k).starAt S) = (Fintype.card α - d - 1).choose (k - d - 1) := by
  have hbij :
      #((Finset.starFamily x₀ k).starAt S) =
        #((Finset.univ \ insert x₀ S).powersetCard (k - d - 1)) := by
    refine Finset.card_nbij' (fun A ↦ A \ insert x₀ S) (fun T ↦ T ∪ insert x₀ S) ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_coe, Finset.mem_starAt, Finset.mem_starFamily] at hA
      have hins : insert x₀ S ⊆ A := Finset.insert_subset_iff.mpr ⟨hA.1.2, hA.2⟩
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ A) Finset.Subset.rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hins, hA.1.1, Finset.card_insert_of_notMem hx₀, hScard]
      omega
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
      have hdisj : Disjoint T (insert x₀ S) := (Finset.subset_sdiff.mp hT.1).2
      rw [Finset.mem_coe, Finset.mem_starAt, Finset.mem_starFamily]
      refine ⟨⟨?_, Finset.mem_union_right T (Finset.mem_insert_self x₀ S)⟩,
        (Finset.subset_insert x₀ S).trans Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hT.2, Finset.card_insert_of_notMem hx₀, hScard]
      omega
    · intro A hA
      rw [Finset.mem_coe, Finset.mem_starAt, Finset.mem_starFamily] at hA
      exact Finset.sdiff_union_of_subset (Finset.insert_subset_iff.mpr ⟨hA.1.2, hA.2⟩)
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_sdiff] at hT
      exact Finset.union_sdiff_cancel_right hT.1.2
  rw [hbij, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ (insert x₀ S)),
    Finset.card_univ, Finset.card_insert_of_notMem hx₀, hScard]
  congr 1

private lemma card_starAt_starFamily_mem {α : Type*} [Fintype α] [DecidableEq α]
    {x₀ : α} {S : Finset α} {k d : ℕ} (hdk : d < k) (hScard : #S = d) (hx₀ : x₀ ∈ S) :
    #((Finset.starFamily x₀ k).starAt S) = (Fintype.card α - d).choose (k - d) := by
  have hbij :
      #((Finset.starFamily x₀ k).starAt S) =
        #((Finset.univ \ S).powersetCard (k - d)) := by
    refine Finset.card_nbij' (fun A ↦ A \ S) (fun T ↦ T ∪ S) ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_coe, Finset.mem_starAt, Finset.mem_starFamily] at hA
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ A) Finset.Subset.rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hA.2, hA.1.1, hScard]
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
      have hdisj : Disjoint T S := (Finset.subset_sdiff.mp hT.1).2
      rw [Finset.mem_coe, Finset.mem_starAt, Finset.mem_starFamily]
      refine ⟨⟨?_, Finset.mem_union_right T hx₀⟩, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hT.2, hScard]
      omega
    · intro A hA
      rw [Finset.mem_coe, Finset.mem_starAt] at hA
      exact Finset.sdiff_union_of_subset hA.2
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_sdiff] at hT
      exact Finset.union_sdiff_cancel_right hT.1.2
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ, hScard]

/-- Every `1`-star `Finset.starFamily x₀ k` attains exact minimum `d`-degree
`(Fintype.card α - d - 1).choose (k - d - 1)` whenever `d < k` and `d + 1 ≤ Fintype.card α`. -/
theorem starFamily_minDegreeAt_eq {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α)
    {k d : ℕ} (hdk : d < k) (hdn : d + 1 ≤ Fintype.card α) :
    (Finset.starFamily x₀ k).minDegreeAt d =
      (Fintype.card α - d - 1).choose (k - d - 1) := by
  have herase : d ≤ #(Finset.univ.erase x₀) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ]
    omega
  obtain ⟨S₀, hS₀sub, hS₀card⟩ := Finset.exists_subset_card_eq herase
  have hx₀S₀ : x₀ ∉ S₀ := fun hx ↦ (Finset.mem_erase.mp (hS₀sub hx)).1 rfl
  refine le_antisymm ?_ ?_
  · exact (Finset.minDegreeAt_le_card_starAt (Finset.starFamily x₀ k) hS₀card).trans_eq
      (card_starAt_starFamily_notMem hdk hS₀card hx₀S₀)
  · rw [Finset.le_minDegreeAt_iff (by omega : d ≤ Fintype.card α)]
    intro S hScard
    by_cases hx₀S : x₀ ∈ S
    · rw [card_starAt_starFamily_mem hdk hScard hx₀S]
      have hnd : Fintype.card α - d = (Fintype.card α - d - 1) + 1 := by omega
      have hkd : k - d = (k - d - 1) + 1 := by omega
      rw [hnd, hkd, Nat.choose_succ_succ']
      exact Nat.le_add_right _ _
    · exact (card_starAt_starFamily_notMem hdk hScard hx₀S).ge

/-- Joint intended-domain non-vacuity and tightness for the main theorem:
for every `2 ≤ d < k` and `2 * k + 2 * d - 3 ≤ Fintype.card α`, there exists a `k`-sized
intersecting family `ℱ` attaining `ℱ.minDegreeAt d = (Fintype.card α - d - 1).choose (k - d - 1)`.
-/
theorem exists_tight_dDegree_ekr_family {α : Type*} [Fintype α] [DecidableEq α] {k d : ℕ}
    (hd : 2 ≤ d) (hdk : d < k) (hn : 2 * k + 2 * d - 3 ≤ Fintype.card α) :
    ∃ ℱ : Finset (Finset α),
      (ℱ : Set (Finset α)).Sized k ∧
      (ℱ : Set (Finset α)).Intersecting ∧
      ℱ.minDegreeAt d = (Fintype.card α - d - 1).choose (k - d - 1) := by
  have hpos : 0 < Fintype.card α := by omega
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨Finset.starFamily x₀ k, Finset.sized_starFamily x₀ k,
    Finset.intersecting_starFamily x₀ k, starFamily_minDegreeAt_eq x₀ hdk (by omega)⟩

/-! ### 5. Conjecture `\label{main_conj}` and verified cases $d \in \{0, 1, 2\}$ -/

/-- The `d`-degree Erdős–Ko–Rado conjecture (`\label{main_conj}` specialized to fixed `d`):
for every `k > d`, `n ≥ 2 * k + 1`, and intersecting `k`-uniform family `ℱ` on a finite ground
type of cardinality `n`, `ℱ.minDegreeAt d ≤ (n - d - 1).choose (k - d - 1)`. -/
def MinDegreeEkrConjectureFor (d : ℕ) : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)} {k : ℕ},
    d < k → 2 * k + 1 ≤ Fintype.card α → (ℱ : Set (Finset α)).Sized k →
    (ℱ : Set (Finset α)).Intersecting →
    ℱ.minDegreeAt d ≤ (Fintype.card α - d - 1).choose (k - d - 1)

/-- The full `d`-degree Erdős–Ko–Rado conjecture (`\label{main_conj}`):
`MinDegreeEkrConjectureFor d` holds for every `d : ℕ`. -/
def MinDegreeEkrConjecture : Prop :=
  ∀ d : ℕ, MinDegreeEkrConjectureFor d

/-- Unfolding lemma for `MinDegreeEkrConjectureFor`. -/
theorem minDegreeEkrConjectureFor_def (d : ℕ) :
    MinDegreeEkrConjectureFor d ↔
      ∀ {α : Type} [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)} {k : ℕ},
        d < k → 2 * k + 1 ≤ Fintype.card α → (ℱ : Set (Finset α)).Sized k →
        (ℱ : Set (Finset α)).Intersecting →
        ℱ.minDegreeAt d ≤ (Fintype.card α - d - 1).choose (k - d - 1) := Iff.rfl

/-- Unfolding lemma for `MinDegreeEkrConjecture`. -/
theorem minDegreeEkrConjecture_def :
    MinDegreeEkrConjecture ↔ ∀ d : ℕ, MinDegreeEkrConjectureFor d := Iff.rfl

/-- Verification of `\label{main_conj}` for `d = 0` via the classical Erdős–Ko–Rado theorem. -/
theorem minDegreeEkrConjectureFor_zero : MinDegreeEkrConjectureFor 0 := by
  intro α _ _ ℱ k h0k hn hsz hint
  rw [Finset.minDegreeAt_zero, Nat.sub_zero]
  exact Finset.card_le_choose_pred_of_sized_intersecting (by omega) (by omega) hsz hint

/-- Verification of Conjecture 4.1 for $d = 1$ (the Huang–Zhao bound).
The higher harmonic correction has an empty index range in this case. -/
theorem minDegreeEkrConjectureFor_one : MinDegreeEkrConjectureFor 1 := by
  intro α _ _ ℱ k h1k hn hsz hint
  exact minDegreeAt_le_choose_of_sized_intersecting_aux le_rfl h1k hn (by omega) hsz hint

/-- Verification of `\label{main_conj}` for `d = 2` via
`minDegreeAt_le_choose_of_sized_intersecting` and `2 * k + 2 * 2 - 3 = 2 * k + 1`. -/
theorem minDegreeEkrConjectureFor_two : MinDegreeEkrConjectureFor 2 := by
  intro α _ _ ℱ k h2k hn hsz hint
  exact minDegreeAt_le_choose_of_sized_intersecting le_rfl h2k (by omega) hsz hint

end Papers.arxiv_2407_14091
