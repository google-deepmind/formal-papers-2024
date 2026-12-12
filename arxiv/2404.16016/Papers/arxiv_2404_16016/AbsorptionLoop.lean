module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Jacob Fox, Xiaoyu He, Dhruv
   Mubayi, Huy Tuan Pham, Andrew Suk, Jacques Verstraëte, "A question of Erdős and Graham on
   Egyptian fractions", arXiv:2404.16016 (v2), https://arxiv.org/abs/2404.16016. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16016.Defs
public import Papers.arxiv_2404_16016.Entropy
public import Papers.arxiv_2404_16016.EntropyLower
public import Papers.arxiv_2404_16016.Absorption
public import Papers.arxiv_2404_16016.AbsorptionMain

import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Prime-Power Absorption Loop & Bad Set Estimates (Section 4)

Helper lemmas for Section 4 of `arXiv:2404.16016v2`:

* `absorptionInterval`, `badSet`: bad set of prime-power multiples and `o(n)` / `o(log n)` bounds.
* `greedy_fill_Icc`: greedy subset selection to approximate a target harmonic sum.
* `absorb_primePowers`: inductive prime-power denominator absorption loop.
-/

public section

open Filter Finset Real
open scoped BigOperators Topology

namespace Papers.arxiv_2404_16016

/-- Allowed absorption block `I_q ⊆ [q^β, 2 q^β]` of elements coprime to `q`. -/
@[expose] noncomputable def absorptionInterval (β : ℝ) (q : ℕ) : Finset ℕ :=
  (Finset.Icc ⌈(q : ℝ) ^ β⌉₊ ⌊2 * (q : ℝ) ^ β⌋₊).filter
    (Nat.Coprime · q)

/-- Bad elements `q * b` from prime powers `L < q ≤ n^α` and `b ∈ absorptionInterval β q`. -/
@[expose] noncomputable def badSet (α β : ℝ) (L n : ℕ) : Finset ℕ :=
  ((Finset.Icc (L + 1) ⌊(n : ℝ) ^ α⌋₊).filter IsPrimePow).biUnion fun q ↦
    (absorptionInterval β q).image (q * ·)

private lemma absorptionInterval_card_ge {β : ℝ} (_hβ : 0 < β) {q : ℕ}
    (hq15 : (15 : ℝ) ≤ (q : ℝ) ^ β) (hpp : IsPrimePow q) :
    (1 / 3 : ℝ) * (q : ℝ) ^ β ≤ ((absorptionInterval β q).card : ℝ) := by
  rcases hpp with ⟨p, k, hp, hk, rfl⟩
  have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp
  have hq_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (pow_pos hp_nat.pos k)
  let A : ℕ := ⌈((p ^ k : ℕ) : ℝ) ^ β⌉₊
  let B : ℕ := ⌊2 * ((p ^ k : ℕ) : ℝ) ^ β⌋₊
  have h15 : (15 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ β := hq15
  have hAB : A ≤ B := by
    have hA_le : (A : ℝ) < ((p ^ k : ℕ) : ℝ) ^ β + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hB_gt : 2 * ((p ^ k : ℕ) : ℝ) ^ β - 1 < B :=
      Nat.sub_one_lt_floor _
    have hlt : (A : ℝ) < (B : ℝ) + 1 := by linarith
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
  have hsplit : (Finset.Icc A B).card =
      ((Finset.Icc A B).filter (Nat.Coprime · (p ^ k))).card +
        ((Finset.Icc A B).filter (fun b ↦ ¬ Nat.Coprime b (p ^ k))).card := by
    rw [Finset.card_filter_add_card_filter_not]
  have hmult_le : ((Finset.Icc A B).filter (fun b ↦ ¬ Nat.Coprime b (p ^ k))).card ≤
      ((B - A + 1) / p) + 1 := by
    let S := (Finset.Icc A B).filter (fun b ↦ p ∣ b)
    have hsub : (Finset.Icc A B).filter (fun b ↦ ¬ Nat.Coprime b (p ^ k)) ⊆ S := by
      intro b hb
      rw [Finset.mem_filter] at hb ⊢
      refine ⟨hb.1, ?_⟩
      by_contra hndvd
      exact hb.2 ((hp_nat.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k)
    have hinj : S.card ≤ ((B - A) / p + 1) := by
      have hmap : S ⊆ (Finset.range ((B - A) / p + 1)).image
          (fun j ↦ ((A + p - 1) / p + j) * p) := by
        intro b hb
        rw [Finset.mem_filter, Finset.mem_Icc] at hb
        rcases hb.2 with ⟨m, rfl⟩
        rw [Finset.mem_image]
        let m0 := (A + p - 1) / p
        have hm0_le : m0 ≤ m := by
          have hAp : A ≤ m * p := by rw [mul_comm]; exact hb.1.1
          have hp1 : 1 ≤ p := hp_nat.one_lt.le
          have hlt : A + p - 1 < (m + 1) * p := by
            rw [Nat.add_mul, one_mul]
            omega
          exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp_nat.pos).mpr hlt)
        refine ⟨m - m0, Finset.mem_range.mpr ?_, ?_⟩
        · have h1 : m0 * p ≥ A := by
            have hrem := Nat.lt_mul_div_succ (A + p - 1) hp_nat.pos
            rw [Nat.mul_add, mul_one, mul_comm p m0] at hrem
            omega
          have h2 : m * p ≤ B := by rw [mul_comm]; exact hb.1.2
          have h3 : (m - m0) * p ≤ B - A := by
            zify [hm0_le, hAB]
            nlinarith
          exact Nat.lt_succ_iff.mpr (Nat.le_div_iff_mul_le hp_nat.pos |>.mpr h3)
        · rw [Nat.add_sub_cancel' hm0_le, mul_comm]
      calc
        S.card ≤ ((Finset.range ((B - A) / p + 1)).image
            (fun j ↦ ((A + p - 1) / p + j) * p)).card := Finset.card_le_card hmap
        _ ≤ (Finset.range ((B - A) / p + 1)).card := Finset.card_image_le
        _ = (B - A) / p + 1 := Finset.card_range _
    calc
      ((Finset.Icc A B).filter (fun b ↦ ¬ Nat.Coprime b (p ^ k))).card
        ≤ S.card := Finset.card_le_card hsub
      _ ≤ (B - A) / p + 1 := hinj
      _ ≤ (B - A + 1) / p + 1 := by gcongr; omega
  have hdiv_le : (((B - A + 1) / p : ℕ) : ℝ) ≤ ((B - A + 1 : ℕ) : ℝ) / 2 := by
    have h1 : (B - A + 1) / p ≤ (B - A + 1) / 2 := Nat.div_le_div_left hp_nat.two_le (by norm_num)
    have h2 : (((B - A + 1) / 2 : ℕ) : ℝ) ≤ ((B - A + 1 : ℕ) : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast Nat.div_mul_le_self (B - A + 1) 2
    exact le_trans (by exact_mod_cast h1) h2
  have hIcc_card : ((Finset.Icc A B).card : ℝ) = (B - A + 1 : ℕ) := by
    rw [Nat.card_Icc]
    have : B + 1 - A = B - A + 1 := by omega
    rw [this]
  have hBA_ge : ((p ^ k : ℕ) : ℝ) ^ β - 2 ≤ ((B - A + 1 : ℕ) : ℝ) := by
    have hA_le : (A : ℝ) < ((p ^ k : ℕ) : ℝ) ^ β + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hB_gt : 2 * ((p ^ k : ℕ) : ℝ) ^ β - 1 < B :=
      Nat.sub_one_lt_floor _
    have hsub : ((B - A + 1 : ℕ) : ℝ) = (B : ℝ) - (A : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hAB, Nat.cast_one]
    linarith
  have hcop_card : ((absorptionInterval β (p ^ k)).card : ℝ) =
      (((Finset.Icc A B).filter (Nat.Coprime · (p ^ k))).card : ℝ) := rfl
  have hsplit_r : ((Finset.Icc A B).card : ℝ) =
      ((absorptionInterval β (p ^ k)).card : ℝ) +
        (((Finset.Icc A B).filter (fun b ↦ ¬ Nat.Coprime b (p ^ k))).card : ℝ) := by
    exact_mod_cast hsplit
  have hmult_r : (((Finset.Icc A B).filter (fun b ↦ ¬ Nat.Coprime b (p ^ k))).card : ℝ) ≤
      ((B - A + 1 : ℕ) : ℝ) / 2 + 1 := by
    have h1 : (((Finset.Icc A B).filter (fun b ↦ ¬ Nat.Coprime b (p ^ k))).card : ℝ) ≤
        (((B - A + 1) / p : ℕ) : ℝ) + 1 := by exact_mod_cast hmult_le
    linarith
  linarith

/-- Prime powers `q ≤ M` count at most `π(M) + √M * (log₂ M + 1)`. -/
private lemma primePower_count_le (M : ℕ) :
    (((Finset.Icc 1 M).filter IsPrimePow).card : ℝ) ≤
      (Nat.primeCounting M : ℝ) + Real.sqrt M * (Nat.log 2 M + 1) := by
  let P := (Finset.Icc 1 M).filter Nat.Prime
  let H := (Finset.Icc 1 M).filter (fun q ↦ IsPrimePow q ∧ ¬ Nat.Prime q)
  have hsub : (Finset.Icc 1 M).filter IsPrimePow ⊆ P ∪ H := by
    intro q hq
    rw [Finset.mem_filter] at hq
    by_cases hp : Nat.Prime q
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq.1, hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq.1, hq.2, hp⟩)
  have hP_card : P.card ≤ Nat.primeCounting M := by
    have h1 : P ⊆ (Finset.range (M + 1)).filter Nat.Prime := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_Icc] at hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq.2⟩
    have h2 : ((Finset.range (M + 1)).filter Nat.Prime).card = Nat.primeCounting M := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    exact (Finset.card_le_card h1).trans h2.le
  have hH_card : H.card ≤ Nat.sqrt M * (Nat.log 2 M + 1) := by
    let S := (Finset.Icc 2 (Nat.sqrt M)) ×ˢ (Finset.Icc 2 (Nat.log 2 M + 2))
    have hmap : H ⊆ S.image (fun pk ↦ pk.1 ^ pk.2) := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_Icc] at hq
      rcases hq.2.1 with ⟨p, k, hp, hk, rfl⟩
      have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1
        simp only [pow_one] at hq
        exact hq.2.2 hp_nat
      have hp_sq : p ^ 2 ≤ M := le_trans (Nat.pow_le_pow_right hp_nat.pos hk2) hq.1.2
      have hp_le_sqrt : p ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by nlinarith)
      have hk_le_log : k ≤ Nat.log 2 M + 2 := by
        have h2k : 2 ^ k ≤ M := le_trans (Nat.pow_le_pow_left hp_nat.two_le k) hq.1.2
        have : k ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by norm_num) h2k
        omega
      rw [Finset.mem_image]
      exact ⟨(p, k), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp_nat.two_le, hp_le_sqrt⟩, Finset.mem_Icc.mpr ⟨hk2, hk_le_log⟩⟩,
        rfl⟩
    calc
      H.card ≤ (S.image (fun pk ↦ pk.1 ^ pk.2)).card := Finset.card_le_card hmap
      _ ≤ S.card := Finset.card_image_le
      _ = (Finset.Icc 2 (Nat.sqrt M)).card * (Finset.Icc 2 (Nat.log 2 M + 2)).card :=
          Finset.card_product _ _
      _ ≤ Nat.sqrt M * (Nat.log 2 M + 1) := by
          rw [Nat.card_Icc, Nat.card_Icc]
          have hsub1 : Nat.sqrt M + 1 - 2 ≤ Nat.sqrt M := by omega
          have hsub2 : Nat.log 2 M + 2 + 1 - 2 ≤ Nat.log 2 M + 1 := by omega
          exact Nat.mul_le_mul hsub1 hsub2
  have hle_sum : ((Finset.Icc 1 M).filter IsPrimePow).card ≤ P.card + H.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le P H)
  have h1 : (((Finset.Icc 1 M).filter IsPrimePow).card : ℝ) ≤ (P.card : ℝ) + (H.card : ℝ) := by
    exact_mod_cast hle_sum
  have h2 : (P.card : ℝ) ≤ Nat.primeCounting M := by exact_mod_cast hP_card
  have h3 : (H.card : ℝ) ≤ (Nat.sqrt M : ℝ) * ((Nat.log 2 M : ℝ) + 1) := by
    exact_mod_cast hH_card
  have hsqrt : (Nat.sqrt M : ℝ) ≤ Real.sqrt M :=
    Real.le_sqrt_of_sq_le
      (by exact_mod_cast (by rw [sq]; exact Nat.sqrt_le M : (Nat.sqrt M) ^ 2 ≤ M))
  nlinarith [show (0 : ℝ) ≤ (Nat.log 2 M : ℝ) + 1 by positivity]

/-- `badSet α β L n` has cardinality `o(n)` for `0 < α < 1`, `0 < β ≤ 1 / 4`, `α * (1 + β) ≤ 1`. -/
lemma badSet_card_o_n {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (hαβ : α * (1 + β) ≤ 1)
    (L : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((badSet α β L n).card : ℝ) ≤ δ * n := by
  have hcheb := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have htend_r : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop atTop :=
    tendsto_rpow_atTop hα0 |>.comp tendsto_natCast_atTop_atTop
  have hcheb_n : ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting ⌊(n : ℝ) ^ α⌋₊ : ℝ) ≤
        (Real.log 4 + 1) * (n : ℝ) ^ α / Real.log ((n : ℝ) ^ α) :=
    (htend_r.eventually hcheb).mono fun n hn ↦ hn
  have hlog_n : ∀ᶠ n : ℕ in atTop,
      4 * (Real.log 4 + 1) / (α * Real.log n) ≤ δ / 2 ∧
        2 * (n : ℝ) ^ (3 / 4 : ℝ) * (Nat.log 2 ⌊(n : ℝ) ^ α⌋₊ + 1 : ℝ) ≤
          (δ / 2) * n := by
    have htend_log : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : ∀ᶠ n : ℕ in atTop, 4 * (Real.log 4 + 1) / (α * Real.log n) ≤ δ / 2 := by
      filter_upwards [htend_log.eventually_ge_atTop
        (max 1 (4 * (Real.log 4 + 1) / (α * (δ / 2))))] with n hn
      have hlog_pos : 0 < Real.log n := by
        linarith [le_max_left 1 (4 * (Real.log 4 + 1) / (α * (δ / 2)))]
      rw [div_le_iff₀ (by positivity)]
      have := le_trans (le_max_right 1 _) hn
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have h2 : ∀ᶠ n : ℕ in atTop,
        2 * (n : ℝ) ^ (3 / 4 : ℝ) * (Nat.log 2 ⌊(n : ℝ) ^ α⌋₊ + 1 : ℝ) ≤
          (δ / 2) * n := by
      have hlittle := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)
      rw [Asymptotics.isLittleO_iff] at hlittle
      have hlt := tendsto_natCast_atTop_atTop.eventually
        (hlittle (show 0 < δ * Real.log 2 / 8 by positivity))
      have hrpow_large : ∀ᶠ n : ℕ in atTop, 16 / δ ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
          |>.eventually_ge_atTop (16 / δ)
      filter_upwards [hlt, hrpow_large, eventually_ge_atTop 2] with n hn_o hn_r hn2
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hnr : ‖Real.log n‖ ≤ (δ * Real.log 2 / 8) * ‖(n : ℝ) ^ (1 / 4 : ℝ)‖ := hn_o
      rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))),
        Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hnr
      have hlog_div : Real.log n / Real.log 2 ≤ (δ / 8) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [div_le_iff₀ hlog2_pos]
        linarith
      have hnat_log : (Nat.log 2 ⌊(n : ℝ) ^ α⌋₊ : ℝ) ≤ Real.log n / Real.log 2 := by
        by_cases hfl0 : ⌊(n : ℝ) ^ α⌋₊ = 0
        · rw [hfl0, Nat.log_zero_right, Nat.cast_zero]
          positivity
        have hle_fl : (2 : ℝ) ^ (Nat.log 2 ⌊(n : ℝ) ^ α⌋₊) ≤ n := by
          have h1 : 2 ^ Nat.log 2 ⌊(n : ℝ) ^ α⌋₊ ≤ ⌊(n : ℝ) ^ α⌋₊ :=
            Nat.pow_log_le_self 2 hfl0
          have h2 : (⌊(n : ℝ) ^ α⌋₊ : ℝ) ≤ (n : ℝ) ^ α :=
            Nat.floor_le (by positivity)
          have h3 : (n : ℝ) ^ α ≤ (n : ℝ) := by
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
            calc
              (n : ℝ) ^ α ≤ (n : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hn1 hα1.le
              _ = n := Real.rpow_one _
          exact_mod_cast (by exact_mod_cast h1 : ((2 : ℝ) ^ Nat.log 2 _ ≤ _)).trans (h2.trans h3)
        rw [le_div_iff₀ hlog2_pos, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        rw [Real.rpow_natCast]
        exact Real.log_le_log (by positivity) hle_fl
      have h2_le : 2 ≤ (δ / 8) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        calc
          (2 : ℝ) = (δ / 8) * (16 / δ) := by field_simp [hδ.ne']; ring
          _ ≤ (δ / 8) * (n : ℝ) ^ (1 / 4 : ℝ) := by gcongr
      have hmul_le : 2 * ((Nat.log 2 ⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1) ≤
          (δ / 2) * (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
      calc
        2 * (n : ℝ) ^ (3 / 4 : ℝ) * ((Nat.log 2 ⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1)
          = (n : ℝ) ^ (3 / 4 : ℝ) * (2 * ((Nat.log 2 ⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1)) := by ring
        _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * ((δ / 2) * (n : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
        _ = (δ / 2) * ((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = (δ / 2) * n := by
            rw [← Real.rpow_add hn_pos]
            norm_num
    exact h1.and h2
  filter_upwards [hcheb_n, hlog_n, eventually_ge_atTop 2] with n hn_cheb ⟨hlog1, hlog2⟩ hn2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_n_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_rpow : Real.log ((n : ℝ) ^ α) = α * Real.log n :=
    Real.log_rpow hn_pos α
  have hcard_le : ((badSet α β L n).card : ℝ) ≤
      ∑ q ∈ (Finset.Icc (L + 1) ⌊(n : ℝ) ^ α⌋₊).filter IsPrimePow,
        ((absorptionInterval β q).card : ℝ) := by
    have h1 : (badSet α β L n).card ≤
        ∑ q ∈ (Finset.Icc (L + 1) ⌊(n : ℝ) ^ α⌋₊).filter IsPrimePow,
          ((absorptionInterval β q).image (q * ·)).card := Finset.card_biUnion_le
    have h2 : ∑ q ∈ (Finset.Icc (L + 1) ⌊(n : ℝ) ^ α⌋₊).filter IsPrimePow,
          ((absorptionInterval β q).image (q * ·)).card ≤
        ∑ q ∈ (Finset.Icc (L + 1) ⌊(n : ℝ) ^ α⌋₊).filter IsPrimePow,
          (absorptionInterval β q).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    exact_mod_cast h1.trans h2
  have hterm_le : ∀ q ∈ (Finset.Icc (L + 1) ⌊(n : ℝ) ^ α⌋₊).filter IsPrimePow,
      ((absorptionInterval β q).card : ℝ) ≤ 2 * (n : ℝ) ^ (α * β) := by
    intro q hq
    have hq_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hq_le : (q : ℝ) ≤ (n : ℝ) ^ α :=
      (by exact_mod_cast hq_icc.2 : (q : ℝ) ≤ ⌊(n : ℝ) ^ α⌋₊).trans
        (Nat.floor_le (by positivity))
    have hsub : absorptionInterval β q ⊆
        Finset.Icc ⌈(q : ℝ) ^ β⌉₊ ⌊2 * (q : ℝ) ^ β⌋₊ :=
      Finset.filter_subset _ _
    have hcard_icc : ((absorptionInterval β q).card : ℝ) ≤ 2 * (q : ℝ) ^ β := by
      have h1 : (absorptionInterval β q).card ≤
          (Finset.Icc ⌈(q : ℝ) ^ β⌉₊ ⌊2 * (q : ℝ) ^ β⌋₊).card :=
        Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      have h1_ceil : 1 ≤ ⌈(q : ℝ) ^ β⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
      have hsub_le : ⌊2 * (q : ℝ) ^ β⌋₊ + 1 - ⌈(q : ℝ) ^ β⌉₊ ≤
          ⌊2 * (q : ℝ) ^ β⌋₊ := by omega
      have hcast : ((absorptionInterval β q).card : ℝ) ≤
          (⌊2 * (q : ℝ) ^ β⌋₊ : ℝ) := by
        exact_mod_cast h1.trans hsub_le
      have hfl : (⌊2 * (q : ℝ) ^ β⌋₊ : ℝ) ≤ 2 * (q : ℝ) ^ β :=
        Nat.floor_le (by positivity)
      linarith
    calc
      ((absorptionInterval β q).card : ℝ) ≤ 2 * (q : ℝ) ^ β := hcard_icc
      _ ≤ 2 * ((n : ℝ) ^ α) ^ β := by gcongr
      _ = 2 * (n : ℝ) ^ (α * β) := by rw [← Real.rpow_mul hn_pos.le]
  have hpp_sub : (Finset.Icc (L + 1) ⌊(n : ℝ) ^ α⌋₊).filter IsPrimePow ⊆
      (Finset.Icc 1 ⌊(n : ℝ) ^ α⌋₊).filter IsPrimePow := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
  have hpp_count := primePower_count_le ⌊(n : ℝ) ^ α⌋₊
  have hsqrt_le : Real.sqrt ⌊(n : ℝ) ^ α⌋₊ ≤ (n : ℝ) ^ (α / 2) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hfl : (⌊(n : ℝ) ^ α⌋₊ : ℝ) ≤ (n : ℝ) ^ α :=
      Nat.floor_le (by positivity)
    calc
      (⌊(n : ℝ) ^ α⌋₊ : ℝ) ≤ (n : ℝ) ^ α := hfl
      _ = ((n : ℝ) ^ (α / 2)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          ring_nf
  have hsum_pp : (((Finset.Icc 1 ⌊(n : ℝ) ^ α⌋₊).filter IsPrimePow).card : ℝ) *
      (2 * (n : ℝ) ^ (α * β)) ≤ δ * n := by
    have hcheb' : (Nat.primeCounting ⌊(n : ℝ) ^ α⌋₊ : ℝ) ≤
        (Real.log 4 + 1) * (n : ℝ) ^ α / (α * Real.log n) := by
      rwa [hlog_rpow] at hn_cheb
    have h1 : (Nat.primeCounting ⌊(n : ℝ) ^ α⌋₊ : ℝ) * (2 * (n : ℝ) ^ (α * β)) ≤
        (δ / 2) * n := by
      have hmul : (Nat.primeCounting ⌊(n : ℝ) ^ α⌋₊ : ℝ) * (2 * (n : ℝ) ^ (α * β)) ≤
          ((Real.log 4 + 1) * (n : ℝ) ^ α / (α * Real.log n)) *
            (2 * (n : ℝ) ^ (α * β)) := by gcongr
      have hpow_le : (n : ℝ) ^ α * (n : ℝ) ^ (α * β) ≤ n := by
        rw [← Real.rpow_add hn_pos]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        calc
          (n : ℝ) ^ (α + α * β) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
          _ = n := Real.rpow_one _
      calc
        (Nat.primeCounting ⌊(n : ℝ) ^ α⌋₊ : ℝ) * (2 * (n : ℝ) ^ (α * β))
          ≤ (2 * (Real.log 4 + 1) / (α * Real.log n)) *
              ((n : ℝ) ^ α * (n : ℝ) ^ (α * β)) := by
              have hmul' : ((Real.log 4 + 1) * (n : ℝ) ^ α /
                  (α * Real.log n)) * (2 * (n : ℝ) ^ (α * β)) =
                  (2 * (Real.log 4 + 1) / (α * Real.log n)) *
                    ((n : ℝ) ^ α * (n : ℝ) ^ (α * β)) := by ring
              linarith
        _ ≤ (4 * (Real.log 4 + 1) / (α * Real.log n)) * n := by
            have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            have hnum_le : 2 * (Real.log 4 + 1) ≤ 4 * (Real.log 4 + 1) := by linarith
            have hden_pos : 0 < α * Real.log n := by positivity
            have hdiv : 2 * (Real.log 4 + 1) / (α * Real.log n) ≤
                4 * (Real.log 4 + 1) / (α * Real.log n) :=
              div_le_div_of_nonneg_right hnum_le hden_pos.le
            exact mul_le_mul hdiv hpow_le (by positivity) (by positivity)
        _ ≤ (δ / 2) * n := by gcongr
    have h2 : Real.sqrt ⌊(n : ℝ) ^ α⌋₊ *
        ((Nat.log 2 ⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1) * (2 * (n : ℝ) ^ (α * β)) ≤
        (δ / 2) * n := by
      have hpow_le : (n : ℝ) ^ (α / 2) * (n : ℝ) ^ (α * β) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by nlinarith)
      calc
        Real.sqrt ⌊(n : ℝ) ^ α⌋₊ *
            ((Nat.log 2 ⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1) * (2 * (n : ℝ) ^ (α * β))
          ≤ (n : ℝ) ^ (α / 2) * ((Nat.log 2 ⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1) *
              (2 * (n : ℝ) ^ (α * β)) := by gcongr
        _ = 2 * ((n : ℝ) ^ (α / 2) * (n : ℝ) ^ (α * β)) *
              ((Nat.log 2 ⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1) := by ring
        _ ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) * ((Nat.log 2 ⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1) := by
            gcongr
        _ ≤ (δ / 2) * n := hlog2
    have hpp_mul := mul_le_mul_of_nonneg_right hpp_count
      (by positivity : 0 ≤ 2 * (n : ℝ) ^ (α * β))
    linarith
  calc
    ((badSet α β L n).card : ℝ)
      ≤ ∑ q ∈ (Finset.Icc (L + 1) ⌊(n : ℝ) ^ α⌋₊).filter IsPrimePow,
          ((absorptionInterval β q).card : ℝ) := hcard_le
    _ ≤ ∑ _q ∈ (Finset.Icc (L + 1) ⌊(n : ℝ) ^ α⌋₊).filter IsPrimePow,
          (2 * (n : ℝ) ^ (α * β)) := Finset.sum_le_sum hterm_le
    _ = (((Finset.Icc (L + 1) ⌊(n : ℝ) ^ α⌋₊).filter IsPrimePow).card : ℝ) *
          (2 * (n : ℝ) ^ (α * β)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((Finset.Icc 1 ⌊(n : ℝ) ^ α⌋₊).filter IsPrimePow).card : ℝ) *
          (2 * (n : ℝ) ^ (α * β)) := by
          have hcard : ((Finset.Icc (L + 1) ⌊(n : ℝ) ^ α⌋₊).filter IsPrimePow).card ≤
              ((Finset.Icc 1 ⌊(n : ℝ) ^ α⌋₊).filter IsPrimePow).card :=
            Finset.card_le_card hpp_sub
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ δ * n := hsum_pp

/-- Greedy subset of `R ⊆ Finset.Icc M n` approximating `target` within `1 / M`. -/
lemma greedy_fill_Icc {M n : ℕ} (hM : 1 ≤ M) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc M n) {target : ℚ} (ht0 : 0 ≤ target) (ht_le : target ≤ egyptianSumRat R) :
    ∃ S ⊆ R, 0 ≤ target - egyptianSumRat S ∧ target - egyptianSumRat S < (1 : ℚ) / M := by
  induction R using Finset.induction with
  | empty =>
      simp only [egyptianSumRat_def, Finset.sum_empty] at ht_le
      have h0 : target = 0 := le_antisymm ht_le ht0
      subst h0
      have hM_pos : (0 : ℚ) < M := by exact_mod_cast (by omega : 0 < M)
      exact ⟨∅, Finset.Subset.refl _, by simp [egyptianSumRat_def],
        by simpa [egyptianSumRat_def] using div_pos one_pos hM_pos⟩
  | @insert a R' ha ih =>
      have hR' : R' ⊆ Finset.Icc M n := Finset.Subset.trans (Finset.subset_insert a R') hR
      have ha_mem : a ∈ Finset.Icc M n := hR (Finset.mem_insert_self a R')
      have ha_ge : M ≤ a := (Finset.mem_Icc.mp ha_mem).1
      have ha_pos : (0 : ℚ) < a := by exact_mod_cast (by omega : 0 < a)
      have hsum_ins : egyptianSumRat (insert a R') = (1 : ℚ) / a + egyptianSumRat R' := by
        simp only [egyptianSumRat_def]
        exact Finset.sum_insert ha
      by_cases hle_R' : target ≤ egyptianSumRat R'
      · obtain ⟨S, hS_sub, hS0, hS_lt⟩ := ih hR' hle_R'
        exact ⟨S, Finset.Subset.trans hS_sub (Finset.subset_insert a R'), hS0, hS_lt⟩
      · push Not at hle_R'
        have hrem_nn : 0 ≤ target - egyptianSumRat R' := by linarith
        have hrem_le : target - egyptianSumRat R' ≤ (1 : ℚ) / a := by linarith
        have ha_inv_le : (1 : ℚ) / a ≤ (1 : ℚ) / M :=
          one_div_le_one_div_of_le (by exact_mod_cast hM) (by exact_mod_cast ha_ge)
        by_cases heq : target - egyptianSumRat R' = (1 : ℚ) / a
        · refine ⟨insert a R', Finset.Subset.refl _, ?_, ?_⟩
          · rw [hsum_ins]; linarith
          · rw [hsum_ins]; linarith [show (0 : ℚ) < (1 : ℚ) / M by positivity]
        · exact ⟨R', Finset.subset_insert a R', hrem_nn,
            lt_of_lt_of_le (lt_of_le_of_ne hrem_le heq) ha_inv_le⟩

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hsd : ∑ b ∈ (t a ∪ s.biUnion t) \ t a, f b + ∑ b ∈ t a, f b =
          ∑ b ∈ t a ∪ s.biUnion t, f b := Finset.sum_sdiff Finset.subset_union_left
      have hsub : (t a ∪ s.biUnion t) \ t a ⊆ s.biUnion t := fun b hb ↦ by
        rw [Finset.mem_sdiff, Finset.mem_union] at hb
        exact hb.1.resolve_left hb.2
      have hle : ∑ b ∈ (t a ∪ s.biUnion t) \ t a, f b ≤ ∑ b ∈ s.biUnion t, f b :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ hf b
      linarith

/-- Harmonic sum of `badSet α β L n` is at most `(1 / 8) * log n` for all large `n`. -/
lemma badSet_harmonic_o_log_n {α β : ℝ} (_hα0 : 0 ≤ α) (hα1 : α ≤ 1) (_hβ0 : 0 ≤ β)
    (L : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ badSet α β L n, (1 : ℝ) / m ≤ (1 / 8 : ℝ) * Real.log n := by
  have hcheb := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  rw [eventually_atTop] at hcheb
  obtain ⟨X₀, hX₀⟩ := hcheb
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let J₀ : ℕ := max 2 ⌈256 / (Real.log 2) ^ (2 : ℕ)⌉₊
  let X₁ : ℝ := max 4 X₀
  let C_const : ℝ := 2 * X₁ + 2 + (J₀ : ℝ) * (16 / Real.log 2)
  have htend_log : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htend_log.eventually_ge_atTop (16 * C_const), eventually_ge_atTop 2]
    with n hn_log hn2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let M : ℕ := ⌊(n : ℝ) ^ α⌋₊
  have hM_le_n : M ≤ n := by
    have h1 : (M : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) ^ α ≤ (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      calc
        (n : ℝ) ^ α ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 hα1
        _ = n := Real.rpow_one _
    exact_mod_cast h1.trans h2
  have hsum_bad : ∑ m ∈ badSet α β L n, (1 : ℝ) / m ≤
      ∑ q ∈ (Finset.Icc 1 M).filter IsPrimePow, (2 : ℝ) / q := by
    have h1 : ∑ m ∈ badSet α β L n, (1 : ℝ) / m ≤
        ∑ q ∈ (Finset.Icc (L + 1) M).filter IsPrimePow,
          ∑ m ∈ (absorptionInterval β q).image (q * ·), (1 : ℝ) / m :=
      sum_biUnion_le_of_nonneg _ _ fun _ ↦ by positivity
    have h2 : ∀ q ∈ (Finset.Icc (L + 1) M).filter IsPrimePow,
        ∑ m ∈ (absorptionInterval β q).image (q * ·), (1 : ℝ) / m ≤ (2 : ℝ) / q := by
      intro q hq
      have hq_pos_nat : 0 < q := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq_pos_nat
      have hsum_img : ∑ m ∈ (absorptionInterval β q).image (q * ·), (1 : ℝ) / m ≤
          ∑ b ∈ absorptionInterval β q, (1 : ℝ) / (q * b) := by
        rw [Finset.sum_image (fun x _ y _ h ↦ Nat.eq_of_mul_eq_mul_left hq_pos_nat h)]
        exact Finset.sum_le_sum fun b _ ↦ by rw [Nat.cast_mul]
      have hterm : ∀ b ∈ absorptionInterval β q, (1 : ℝ) / (q * b) ≤
          1 / (q * (q : ℝ) ^ β) := by
        intro b hb
        have hb_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
        have hceil : (q : ℝ) ^ β ≤ b :=
          Nat.le_ceil _ |>.trans (by exact_mod_cast hb_mem.1)
        exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hceil hq_pos.le)
      have hcard_le : ((absorptionInterval β q).card : ℝ) ≤ 2 * (q : ℝ) ^ β := by
        have hsub : absorptionInterval β q ⊆
            Finset.Icc ⌈(q : ℝ) ^ β⌉₊ ⌊2 * (q : ℝ) ^ β⌋₊ :=
          Finset.filter_subset _ _
        have hc : (absorptionInterval β q).card ≤
            (Finset.Icc ⌈(q : ℝ) ^ β⌉₊ ⌊2 * (q : ℝ) ^ β⌋₊).card :=
          Finset.card_le_card hsub
        rw [Nat.card_Icc] at hc
        have h1_ceil : 1 ≤ ⌈(q : ℝ) ^ β⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
        have hsub_le : ⌊2 * (q : ℝ) ^ β⌋₊ + 1 - ⌈(q : ℝ) ^ β⌉₊ ≤
            ⌊2 * (q : ℝ) ^ β⌋₊ := by omega
        exact (by exact_mod_cast hc.trans hsub_le : ((absorptionInterval β q).card : ℝ) ≤ _).trans
          (Nat.floor_le (by positivity))
      calc
        ∑ m ∈ (absorptionInterval β q).image (q * ·), (1 : ℝ) / m
          ≤ ∑ b ∈ absorptionInterval β q, (1 : ℝ) / (q * b) := hsum_img
        _ ≤ ∑ _b ∈ absorptionInterval β q, 1 / (q * (q : ℝ) ^ β) :=
            Finset.sum_le_sum hterm
        _ = ((absorptionInterval β q).card : ℝ) * (1 / (q * (q : ℝ) ^ β)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (q : ℝ) ^ β) * (1 / (q * (q : ℝ) ^ β)) := by gcongr
        _ = (2 : ℝ) / q := by
            have hrpos : (0 : ℝ) < (q : ℝ) ^ β := by positivity
            field_simp [hq_pos.ne', hrpos.ne']
    have hsub : (Finset.Icc (L + 1) M).filter IsPrimePow ⊆
        (Finset.Icc 1 M).filter IsPrimePow := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
    exact h1.trans ((Finset.sum_le_sum h2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity))
  -- Split `Icc 1 M` prime powers into primes `P` and higher powers `H`.
  let P := (Finset.Icc 1 M).filter Nat.Prime
  let H := (Finset.Icc 1 M).filter (fun q ↦ IsPrimePow q ∧ ¬ Nat.Prime q)
  have hPH_sum : ∑ q ∈ (Finset.Icc 1 M).filter IsPrimePow, (2 : ℝ) / q ≤
      (∑ p ∈ P, (2 : ℝ) / p) + ∑ q ∈ H, (2 : ℝ) / q := by
    have hsub : (Finset.Icc 1 M).filter IsPrimePow ⊆ P ∪ H := by
      intro q hq
      rw [Finset.mem_filter] at hq
      by_cases hp : Nat.Prime q
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq.1, hp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq.1, hq.2, hp⟩)
    have h1 : ∑ q ∈ (Finset.Icc 1 M).filter IsPrimePow, (2 : ℝ) / q ≤
        ∑ q ∈ P ∪ H, (2 : ℝ) / q :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hsd : ∑ q ∈ (P ∪ H) \ P, (2 : ℝ) / q + ∑ q ∈ P, (2 : ℝ) / q =
        ∑ q ∈ P ∪ H, (2 : ℝ) / q := Finset.sum_sdiff Finset.subset_union_left
    have hsub_H : (P ∪ H) \ P ⊆ H := fun q hq ↦ by
      rw [Finset.mem_sdiff, Finset.mem_union] at hq
      exact hq.1.resolve_left hq.2
    have hle_H : ∑ q ∈ (P ∪ H) \ P, (2 : ℝ) / q ≤ ∑ q ∈ H, (2 : ℝ) / q :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_H fun _ _ _ ↦ by positivity
    linarith
  -- Bound `∑_{q ∈ H} 2 / q ≤ 2` using `∑_{p ≤ M} ∑_{k ≥ 2} 1/p^k ≤ ∑_{m=2}^M 1/(m(m-1)) ≤ 1`.
  have hH_sum : ∑ q ∈ H, (2 : ℝ) / q ≤ 2 := by
    let S := (Finset.Icc 2 M) ×ˢ (Finset.Icc 2 (Nat.log 2 M + 2))
    have hmap : H ⊆ S.image (fun pk ↦ pk.1 ^ pk.2) := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_Icc] at hq
      rcases hq.2.1 with ⟨p, k, hp, hk, rfl⟩
      have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1; simp only [pow_one] at hq; exact hq.2.2 hp_nat
      have hp_le : p ≤ M := le_trans (Nat.le_self_pow hk.ne' p) hq.1.2
      have hk_le : k ≤ Nat.log 2 M + 2 := by
        have h2k : 2 ^ k ≤ M := le_trans (Nat.pow_le_pow_left hp_nat.two_le k) hq.1.2
        have : k ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by norm_num) h2k
        omega
      exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp_nat.two_le, hp_le⟩, Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, rfl⟩
    have h1 : ∑ q ∈ H, (1 : ℝ) / q ≤
        ∑ p ∈ Finset.Icc 2 M, ∑ k ∈ Finset.Icc 2 (Nat.log 2 M + 2), (1 : ℝ) / (p ^ k : ℕ) := by
      calc
        ∑ q ∈ H, (1 : ℝ) / q
          ≤ ∑ q ∈ S.image (fun pk ↦ pk.1 ^ pk.2), (1 : ℝ) / q :=
              Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ ↦ by positivity
        _ ≤ ∑ pk ∈ S, (1 : ℝ) / (pk.1 ^ pk.2 : ℕ) :=
            Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
        _ = ∑ p ∈ Finset.Icc 2 M, ∑ k ∈ Finset.Icc 2 (Nat.log 2 M + 2), (1 : ℝ) / (p ^ k : ℕ) :=
            Finset.sum_product _ _ _
    have hgeo : ∀ p ∈ Finset.Icc 2 M,
        ∑ k ∈ Finset.Icc 2 (Nat.log 2 M + 2), (1 : ℝ) / (p ^ k : ℕ) ≤
          1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
      intro p hp
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      have hp2_r : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hterm : ∀ k ∈ Finset.Icc 2 (Nat.log 2 M + 2),
          (1 : ℝ) / (p ^ k : ℕ) = (1 / (p : ℝ)) ^ k := fun k _ ↦ by
        rw [Nat.cast_pow, one_div, one_div, inv_pow]
      rw [Finset.sum_congr rfl hterm]
      have hlt1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; linarith
      have hgeom : (∑ k ∈ Finset.range (Nat.log 2 M + 3), (1 / (p : ℝ)) ^ k) =
          (1 - (1 / (p : ℝ)) ^ (Nat.log 2 M + 3)) / (1 - 1 / (p : ℝ)) := by
        rw [geom_sum_eq (ne_of_lt hlt1) (Nat.log 2 M + 3), ← neg_div_neg_eq]
        ring_nf
      have hsub_rng : Finset.Icc 2 (Nat.log 2 M + 2) ⊆ Finset.range (Nat.log 2 M + 3) := by
        intro k hk; rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
      have h01 : 0 ∉ Finset.Icc 2 (Nat.log 2 M + 2) := by simp
      have h1_not : 1 ∉ Finset.Icc 2 (Nat.log 2 M + 2) := by simp
      have hsum_le : ∑ k ∈ Finset.Icc 2 (Nat.log 2 M + 2), (1 / (p : ℝ)) ^ k ≤
          (∑ k ∈ Finset.range (Nat.log 2 M + 3), (1 / (p : ℝ)) ^ k) - 1 - 1 / (p : ℝ) := by
        have h01_sub : ({0, 1} : Finset ℕ) ⊆ Finset.range (Nat.log 2 M + 3) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
        have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 (Nat.log 2 M + 2)) := by
          rw [Finset.disjoint_left]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp
        have hunion : ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 (Nat.log 2 M + 2) ⊆
            Finset.range (Nat.log 2 M + 3) := Finset.union_subset h01_sub hsub_rng
        have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦ (1 / (p : ℝ)) ^ k) hunion
          fun _ _ _ ↦ by positivity
        rw [Finset.sum_union hdisj, Finset.sum_pair (by norm_num)] at hs
        simp only [pow_zero, pow_one] at hs
        linarith
      have hgeom_le : (1 - (1 / (p : ℝ)) ^ (Nat.log 2 M + 3)) / (1 - 1 / (p : ℝ)) ≤
          1 / (1 - 1 / (p : ℝ)) :=
        div_le_div_of_nonneg_right
          (by linarith [show (0 : ℝ) ≤ (1 / (p : ℝ)) ^ (Nat.log 2 M + 3) by positivity])
          (by linarith)
      have h_id : 1 / (1 - 1 / (p : ℝ)) - 1 - 1 / (p : ℝ) = 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
        field_simp [hp_pos.ne', hp1_pos.ne']
        ring
      linarith
    have htele : ∑ p ∈ Finset.Icc 2 M, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤ 1 := by
      by_cases hM2 : M < 2
      · have : Finset.Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
        rw [this, Finset.sum_empty]; norm_num
      · push Not at hM2
        let f : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
        have hbij : ∑ p ∈ Finset.Icc 2 M, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) =
            ∑ k ∈ Finset.range (M - 1), (f k - f (k + 1)) := by
          refine Finset.sum_bij (fun p _ ↦ p - 2) ?_ ?_ ?_ ?_
          · intro p hp; rw [Finset.mem_Icc] at hp; exact Finset.mem_range.mpr (by omega)
          · intro p₁ hp₁ p₂ hp₂ h; rw [Finset.mem_Icc] at hp₁ hp₂; omega
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro p hp; rw [Finset.mem_Icc] at hp
            dsimp [f]
            have h1 : ((p - 2 : ℕ) : ℝ) + 1 = (p : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 2 ≤ p)]; ring
            have h2 : ((p - 2 + 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
              have : p - 2 + 1 + 1 = p := by omega
              exact_mod_cast this
            rw [h1, h2]
        rw [hbij, Finset.sum_range_sub' f (M - 1)]
        dsimp [f]
        have hnn : 0 ≤ 1 / (((M - 1 : ℕ) : ℝ) + 1) := by positivity
        have hf0 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
        linarith
    have h2_mul : ∑ q ∈ H, (2 : ℝ) / q = 2 * ∑ q ∈ H, (1 : ℝ) / q := by
      rw [Finset.mul_sum]; congr 1; ext q; ring
    linarith [h1.trans ((Finset.sum_le_sum hgeo).trans htele)]
  -- Bound `∑_{p ∈ P} 2 / p` using dyadic blocks and Chebyshev.
  have hP_sum : ∑ p ∈ P, (2 : ℝ) / p ≤
      2 * X₁ + (J₀ : ℝ) * (16 / Real.log 2) + (1 / 16 : ℝ) * Real.log n := by
    let P_lo : Finset ℕ := P.filter fun p : ℕ ↦ (p : ℝ) < X₁
    let P_hi : Finset ℕ := P.filter fun p : ℕ ↦ X₁ ≤ (p : ℝ)
    have hsplit_P : ∑ p ∈ P, (2 : ℝ) / p ≤
        (∑ p ∈ P_lo, (2 : ℝ) / p) + ∑ p ∈ P_hi, (2 : ℝ) / p := by
      have h1 := Finset.sum_filter_add_sum_filter_not P (fun p : ℕ ↦ (p : ℝ) < X₁)
        (fun p ↦ (2 : ℝ) / p)
      have h_eq : P.filter (fun p : ℕ ↦ ¬ (p : ℝ) < X₁) = P_hi := by
        ext p; simp only [Finset.mem_filter, not_lt, P_hi]
      rw [h_eq] at h1
      exact h1.ge
    have hlo_le : ∑ p ∈ P_lo, (2 : ℝ) / p ≤ 2 * X₁ := by
      have hsub : P_lo ⊆ Finset.Icc 1 ⌊X₁⌋₊ := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hp
        exact Finset.mem_Icc.mpr ⟨hp.1.1.1, Nat.le_floor hp.2.le⟩
      have hterm : ∀ p ∈ P_lo, (2 : ℝ) / p ≤ 2 := fun p hp ↦ by
        have hp1 : 1 ≤ p :=
          (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
        exact div_le_self (by norm_num) (by exact_mod_cast hp1)
      calc
        ∑ p ∈ P_lo, (2 : ℝ) / p ≤ ∑ _p ∈ P_lo, (2 : ℝ) := Finset.sum_le_sum hterm
        _ = (P_lo.card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Finset.Icc 1 ⌊X₁⌋₊).card : ℝ) * 2 := by gcongr
        _ ≤ X₁ * 2 := by
            rw [Nat.card_Icc]
            have : (⌊X₁⌋₊ + 1 - 1 : ℕ) = ⌊X₁⌋₊ := by omega
            rw [this]
            exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by norm_num)
        _ = 2 * X₁ := by ring
    have hhi_le : ∑ p ∈ P_hi, (2 : ℝ) / p ≤
        (J₀ : ℝ) * (16 / Real.log 2) + (1 / 16 : ℝ) * Real.log n := by
      let B : ℕ → Finset ℕ := fun j ↦
        (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter fun p ↦ p ∈ P_hi
      have hsub_hi : P_hi ⊆ (Finset.Icc 2 (Nat.log 2 n)).biUnion B := by
        intro p hp
        have hp_mem := Finset.mem_filter.mp hp
        have hp_P := Finset.mem_filter.mp hp_mem.1
        have hp_le_n : p ≤ n := (Finset.mem_Icc.mp hp_P.1).2.trans hM_le_n
        have hp4 : 4 ≤ p := by
          have : (4 : ℝ) ≤ p := le_trans (le_max_left 4 X₀) hp_mem.2
          exact_mod_cast this
        have hj2 : 2 ≤ Nat.log 2 p := by
          have : 2 ^ 2 ≤ p := by norm_num; exact hp4
          exact Nat.le_log_of_pow_le (by norm_num) this
        have hj_le : Nat.log 2 p ≤ Nat.log 2 n := Nat.log_mono_right hp_le_n
        refine Finset.mem_biUnion.mpr ⟨Nat.log 2 p, Finset.mem_Icc.mpr ⟨hj2, hj_le⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hp⟩
        · exact Nat.pow_log_le_self 2 (by omega)
        · have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
          omega
      have hblock : ∀ j ∈ Finset.Icc 2 (Nat.log 2 n),
          ∑ p ∈ B j, (2 : ℝ) / p ≤ 16 / ((j : ℝ) * Real.log 2) := by
        intro j hj
        by_cases hne : (B j).Nonempty
        · obtain ⟨p₀, hp₀⟩ := hne
          have hp₀_hi := (Finset.mem_filter.mp hp₀).2
          have hp₀_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp₀).1
          have hp₀_ge : X₁ ≤ p₀ := (Finset.mem_filter.mp hp₀_hi).2
          have h2j1_ge : X₀ ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
            have h1 : X₀ ≤ X₁ := le_max_right 4 X₀
            have h2 : p₀ ≤ 2 ^ (j + 1) := le_trans hp₀_icc.2 (Nat.sub_le _ _)
            have h2' : (p₀ : ℝ) ≤ (2 ^ (j + 1) : ℕ) := by exact_mod_cast h2
            linarith
          have hcheb_j := hX₀ ((2 ^ (j + 1) : ℕ) : ℝ) h2j1_ge
          have hfl_eq : ⌊((2 ^ (j + 1) : ℕ) : ℝ)⌋₊ = 2 ^ (j + 1) := by
            exact_mod_cast Nat.floor_natCast (2 ^ (j + 1))
          rw [hfl_eq] at hcheb_j
          have hB_sub : B j ⊆ (Finset.range (2 ^ (j + 1) + 1)).filter Nat.Prime := by
            intro p hp
            have hp1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
            have hp_prime :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2).1).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_prime⟩
          have hB_card : ((B j).card : ℝ) ≤ Nat.primeCounting (2 ^ (j + 1)) := by
            have h1 : (B j).card ≤ ((Finset.range (2 ^ (j + 1) + 1)).filter Nat.Prime).card :=
              Finset.card_le_card hB_sub
            have h2 : ((Finset.range (2 ^ (j + 1) + 1)).filter Nat.Prime).card =
                Nat.primeCounting (2 ^ (j + 1)) := by
              rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
            exact_mod_cast h1.trans h2.le
          have hlog_j : Real.log ((2 ^ (j + 1) : ℕ) : ℝ) = ((j : ℝ) + 1) * Real.log 2 := by
            rw [Nat.cast_pow, Real.log_pow]
            push_cast
            ring
          have hlog4_le : Real.log 4 + 1 ≤ 4 := by
            have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
            have hlog2_lt : Real.log 2 < 1 :=
              (Real.log_lt_iff_lt_exp (by norm_num)).mpr
                (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
            rw [h4, Real.log_pow]
            norm_num
            linarith
          have hj_pos : (0 : ℝ) < j := by
            have := (Finset.mem_Icc.mp hj).1; exact_mod_cast (by omega : 0 < j)
          have hcard_bound : ((B j).card : ℝ) ≤ 4 * (2 : ℝ) ^ (j + 1) / ((j : ℝ) * Real.log 2) := by
            rw [hlog_j] at hcheb_j
            have h1 : (Real.log 4 + 1) * ((2 ^ (j + 1) : ℕ) : ℝ) / (((j : ℝ) + 1) * Real.log 2) ≤
                4 * (2 : ℝ) ^ (j + 1) / ((j : ℝ) * Real.log 2) := by
              have hcast2 : ((2 ^ (j + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (j + 1) := by push_cast; rfl
              rw [hcast2]
              have hnum : (Real.log 4 + 1) * (2 : ℝ) ^ (j + 1) ≤ 4 * (2 : ℝ) ^ (j + 1) := by gcongr
              have hden : (j : ℝ) * Real.log 2 ≤ ((j : ℝ) + 1) * Real.log 2 := by nlinarith
              exact div_le_div₀ (by positivity) hnum (by positivity) hden
            exact hB_card.trans (hcheb_j.trans h1)
          have hterm_j : ∀ p ∈ B j, (2 : ℝ) / p ≤ 2 / (2 : ℝ) ^ j := by
            intro p hp
            have hp_ge : 2 ^ j ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hp_ge)
          calc
            ∑ p ∈ B j, (2 : ℝ) / p ≤ ∑ _p ∈ B j, 2 / (2 : ℝ) ^ j := Finset.sum_le_sum hterm_j
            _ = ((B j).card : ℝ) * (2 / (2 : ℝ) ^ j) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (4 * (2 : ℝ) ^ (j + 1) / ((j : ℝ) * Real.log 2)) * (2 / (2 : ℝ) ^ j) := by gcongr
            _ = 16 / ((j : ℝ) * Real.log 2) := by
                rw [pow_succ]
                field_simp [hj_pos.ne', hlog2_pos.ne', (by positivity : (2 : ℝ) ^ j ≠ 0)]
                ring
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.sum_empty]
          positivity
      have hbi : ∑ p ∈ P_hi, (2 : ℝ) / p ≤
          ∑ j ∈ Finset.Icc 2 (Nat.log 2 n), 16 / ((j : ℝ) * Real.log 2) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_hi fun _ _ _ ↦ by positivity).trans
          ((sum_biUnion_le_of_nonneg _ _ fun _ ↦ by positivity).trans
            (Finset.sum_le_sum hblock))
      let S_lo := (Finset.Icc 2 (Nat.log 2 n)).filter (· < J₀)
      let S_hi := (Finset.Icc 2 (Nat.log 2 n)).filter (J₀ ≤ ·)
      have hsplit_J : ∑ j ∈ Finset.Icc 2 (Nat.log 2 n), 16 / ((j : ℝ) * Real.log 2) =
          (∑ j ∈ S_lo, 16 / ((j : ℝ) * Real.log 2)) +
            ∑ j ∈ S_hi, 16 / ((j : ℝ) * Real.log 2) := by
        have h1 := Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 (Nat.log 2 n))
          (· < J₀) (fun j ↦ 16 / ((j : ℝ) * Real.log 2))
        have h_eq : (Finset.Icc 2 (Nat.log 2 n)).filter (fun j ↦ ¬ j < J₀) = S_hi := by
          ext j; simp only [Finset.mem_filter, not_lt, S_hi]
        rw [h_eq] at h1
        exact h1.symm
      have hS_lo : ∑ j ∈ S_lo, 16 / ((j : ℝ) * Real.log 2) ≤ (J₀ : ℝ) * (16 / Real.log 2) := by
        have hterm : ∀ j ∈ S_lo, 16 / ((j : ℝ) * Real.log 2) ≤ 16 / Real.log 2 := fun j hj ↦ by
          have hj1 : (1 : ℝ) ≤ j := by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
            exact_mod_cast (by omega : 1 ≤ j)
          exact div_le_div_of_nonneg_left (by norm_num) hlog2_pos (by nlinarith)
        have hcard : S_lo.card ≤ J₀ := by
          have hsub : S_lo ⊆ Finset.range J₀ := fun j hj ↦
            Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          exact (Finset.card_le_card hsub).trans (Finset.card_range J₀).le
        calc
          ∑ j ∈ S_lo, 16 / ((j : ℝ) * Real.log 2) ≤ ∑ _j ∈ S_lo, 16 / Real.log 2 :=
              Finset.sum_le_sum hterm
          _ = (S_lo.card : ℝ) * (16 / Real.log 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (J₀ : ℝ) * (16 / Real.log 2) := by gcongr
      have hS_hi : ∑ j ∈ S_hi, 16 / ((j : ℝ) * Real.log 2) ≤ (1 / 16 : ℝ) * Real.log n := by
        have hJ₀_ge : 256 / (Real.log 2) ^ (2 : ℕ) ≤ J₀ :=
          le_trans (Nat.le_ceil _)
            (by exact_mod_cast le_max_right 2 ⌈256 / (Real.log 2) ^ (2 : ℕ)⌉₊)
        have hJ₀_pos : (0 : ℝ) < J₀ := by
          have : 2 ≤ J₀ := le_max_left _ _
          exact_mod_cast (by omega : 0 < J₀)
        have hterm : ∀ j ∈ S_hi, 16 / ((j : ℝ) * Real.log 2) ≤ (1 / 16 : ℝ) * Real.log 2 := by
          intro j hj
          have hj_ge : (J₀ : ℝ) ≤ j := by exact_mod_cast (Finset.mem_filter.mp hj).2
          have h1 : 16 / ((j : ℝ) * Real.log 2) ≤ 16 / ((J₀ : ℝ) * Real.log 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
          have h2 : 16 / ((J₀ : ℝ) * Real.log 2) ≤ (1 / 16 : ℝ) * Real.log 2 := by
            rw [div_le_iff₀ (by positivity)]
            have : 256 ≤ (J₀ : ℝ) * (Real.log 2) ^ 2 := (div_le_iff₀ (by positivity)).mp hJ₀_ge
            nlinarith
          exact h1.trans h2
        have hcard : (S_hi.card : ℝ) ≤ Nat.log 2 n := by
          have hsub : S_hi ⊆ Finset.Icc 1 (Nat.log 2 n) := fun j hj ↦ by
            have hj_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
            exact Finset.mem_Icc.mpr ⟨by omega, hj_icc.2⟩
          have h1 := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega :
            (Finset.Icc 1 (Nat.log 2 n)).card ≤ Nat.log 2 n)
          exact_mod_cast h1
        have hnat_log : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
          rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
          exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
        calc
          ∑ j ∈ S_hi, 16 / ((j : ℝ) * Real.log 2)
            ≤ ∑ _j ∈ S_hi, (1 / 16 : ℝ) * Real.log 2 := Finset.sum_le_sum hterm
          _ = (S_hi.card : ℝ) * ((1 / 16 : ℝ) * Real.log 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Nat.log 2 n : ℝ) * ((1 / 16 : ℝ) * Real.log 2) := by gcongr
          _ = (1 / 16 : ℝ) * ((Nat.log 2 n : ℝ) * Real.log 2) := by ring
          _ ≤ (1 / 16 : ℝ) * Real.log n := by gcongr
      linarith [hbi, hsplit_J, hS_lo, hS_hi]
    linarith [hsplit_P, hlo_le, hhi_le]
  have hfinal : ∑ m ∈ badSet α β L n, (1 : ℝ) / m ≤ C_const + (1 / 16 : ℝ) * Real.log n := by
    dsimp [C_const]
    linarith [hsum_bad, hPH_sum, hH_sum, hP_sum]
  linarith [hn_log, hfinal]

lemma dvd_smoothLcmUpTo_of_isPowersmooth {L x : ℕ} (h : IsPowersmooth L x) :
    x ∣ smoothLcmUpTo L L := by
  have hx1 : 1 ≤ x := h.1
  induction x using Nat.strong_induction_on with
  | ind x ih =>
      by_cases hx_eq1 : x = 1
      · subst hx_eq1; exact one_dvd _
      · let p := x.minFac
        have hp : Nat.Prime p := Nat.minFac_prime hx_eq1
        have hp_dvd : p ∣ x := Nat.minFac_dvd x
        let k := x.factorization p
        have hk_pos : 0 < k := hp.factorization_pos_of_dvd (by omega) hp_dvd
        let y := x / p ^ k
        have hpk_dvd : p ^ k ∣ x := Nat.ordProj_dvd x p
        have hy_pos : 1 ≤ y := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
        have hy_lt : y < x := Nat.div_lt_self (by omega) (Nat.one_lt_pow hk_pos.ne' hp.one_lt)
        have hy_ps : IsPowersmooth L y :=
          ⟨hy_pos, fun q j hq hq_dvd ↦ h.2 q j hq (dvd_trans hq_dvd (Nat.div_dvd_of_dvd hpk_dvd))⟩
        have hy_dvd : y ∣ smoothLcmUpTo L L := ih y hy_lt hy_ps hy_pos
        have hcop_y : Nat.Coprime (p ^ k) y :=
          Nat.Coprime.pow_left k (Nat.coprime_ordCompl hp (by omega))
        have hpk_le : p ^ k ≤ L := by exact_mod_cast h.2 p k hp hpk_dvd
        have hk_le : k ≤ Nat.log p L := Nat.le_log_of_pow_le hp.one_lt hpk_le
        have hL_ge2 : 2 ≤ L := le_trans hp.two_le (le_trans (Nat.le_self_pow hk_pos.ne' p) hpk_le)
        have hp_le_L : p ≤ L := le_trans (Nat.le_self_pow hk_pos.ne' p) hpk_le
        have hp_mem : p ∈ (Finset.Icc 2 L).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le_L⟩, hp⟩
        have hpk_dvd_lcm : p ^ k ∣ smoothLcmUpTo L L :=
          dvd_trans (Nat.pow_dvd_pow p hk_le) (Finset.dvd_prod_of_mem _ hp_mem)
        have hmul_eq : p ^ k * y = x := Nat.mul_div_cancel' hpk_dvd
        rw [← hmul_eq]
        exact hcop_y.mul_dvd_of_dvd_of_dvd hpk_dvd_lcm hy_dvd

private lemma finset_lcm_factorization_lt {p k : ℕ} (hk : 0 < k) (S : Finset ℕ)
    (hS_pos : ∀ b ∈ S, b ≠ 0) (hS_lt : ∀ b ∈ S, b.factorization p < k) :
    (S.lcm id).factorization p < k := by
  induction S using Finset.induction with
  | empty => simp [hk]
  | @insert b S' hb ih =>
      rw [Finset.lcm_insert]
      change (Nat.lcm b (S'.lcm id)).factorization p < k
      by_cases hS' : S' = ∅
      · subst hS'; simp only [Finset.lcm_empty, Nat.lcm_one_right]
        exact hS_lt b (Finset.mem_insert_self _ _)
      · have hS'_pos : S'.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr
          fun x hx ↦ hS_pos x (Finset.mem_insert_of_mem hx)
        rw [Nat.factorization_lcm (hS_pos b (Finset.mem_insert_self _ _)) hS'_pos]
        exact max_lt (hS_lt b (Finset.mem_insert_self _ _))
          (ih (fun x hx ↦ hS_pos x (Finset.mem_insert_of_mem hx))
            (fun x hx ↦ hS_lt x (Finset.mem_insert_of_mem hx)))

/-- Inductive prime-power absorption loop (`L < q ≤ M`): eliminates all prime powers `> L` from
`r.den` using `PrimePowerModInvHyp` and `claim_absorption_step`. -/
lemma absorb_primePowers {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4)
    {L : ℕ} (hL16 : 16 ≤ L) (hL15 : (15 : ℝ) ≤ (L : ℝ) ^ β)
    (hL_2 : (2 : ℝ) * (L : ℝ) ^ β < L)
    (hPP_at : ∀ q : ℕ, L < q → IsPrimePow q →
      ∀ I : Finset ℕ, I ⊆ Finset.Icc ⌈(q : ℝ) ^ β⌉₊ ⌊2 * (q : ℝ) ^ β⌋₊ →
        (∀ i ∈ I, Nat.Coprime i q) → (1 / 3 : ℝ) * (q : ℝ) ^ β ≤ (I.card : ℝ) →
        ∀ r : ZMod q, ∃ B ⊆ I, B.card ≤ ⌊(q : ℝ) ^ (β / 2)⌋₊ ∧
          ∑ b ∈ B, ((b : ZMod q)⁻¹) = r) :
    ∀ M : ℕ, ∀ r : ℚ, 0 ≤ r → IsPowersmooth M r.den →
      ∑ q ∈ (Finset.Icc (L + 1) M).filter IsPrimePow, (q : ℝ) ^ (-1 - β / 2) ≤ (r : ℝ) →
      ∃ Q ⊆ (Finset.Icc (L + 1) M).filter IsPrimePow,
        ∃ B : ℕ → Finset ℕ,
          (∀ q ∈ Q, B q ⊆ absorptionInterval β q ∧ (B q).card ≤ ⌊(q : ℝ) ^ (β / 2)⌋₊) ∧
          (let r' := r - ∑ q ∈ Q, egyptianSumRat ((B q).image (q * ·))
           0 ≤ r' ∧ r' ≤ r ∧ r'.den ∣ smoothLcmUpTo L L ∧
             ((r : ℝ) - (r' : ℝ)) ≤ (2 / β) * (L : ℝ) ^ (-β / 2)) := by
  intro M
  induction M with
  | zero =>
      intro r hr0 hr_ps _
      have hden1 : r.den = 1 := by
        have := hr_ps.1
        by_contra hne
        have hp_le : r.den.minFac ≤ 0 := by
          have := hr_ps.2 r.den.minFac 1 (Nat.minFac_prime hne)
            (by rw [pow_one]; exact Nat.minFac_dvd _)
          simpa using this
        have := (Nat.minFac_prime hne).two_le
        omega
      refine ⟨∅, Finset.empty_subset _, fun _ ↦ ∅, fun _ h ↦ by simp at h, ?_⟩
      simp only [Finset.sum_empty, sub_zero]
      refine ⟨hr0, le_rfl, by rw [hden1]; exact one_dvd _, ?_⟩
      simp only [sub_self]
      positivity
  | succ M ih =>
      intro r hr0 hr_ps hr_sum
      by_cases hML : M + 1 ≤ L
      · have hr_ps_L : IsPowersmooth L r.den :=
          ⟨hr_ps.1, fun p k hp hdvd ↦ (hr_ps.2 p k hp hdvd).trans (by exact_mod_cast hML)⟩
        refine ⟨∅, Finset.empty_subset _, fun _ ↦ ∅, fun _ h ↦ by simp at h, ?_⟩
        simp only [Finset.sum_empty, sub_zero]
        refine ⟨hr0, le_rfl, dvd_smoothLcmUpTo_of_isPowersmooth hr_ps_L, ?_⟩
        simp only [sub_self]
        positivity
      · push Not at hML
        by_cases hstep : IsPrimePow (M + 1) ∧ (M + 1) ∣ r.den
        · -- Absorb `q := M + 1`.
          let q : ℕ := M + 1
          have hq_gt : L < q := hML
          have hq_pp : IsPrimePow q := hstep.1
          have hq_dvd : q ∣ r.den := hstep.2
          have hq15 : (15 : ℝ) ≤ (q : ℝ) ^ β :=
            hL15.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq_gt.le) hβ0.le)
          rcases hq_pp with ⟨p, k, hp, hk, hpk_eq⟩
          have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp
          let D₀ : ℕ := r.den / q
          have hden_eq : r.den = q * D₀ := (Nat.mul_div_cancel' hq_dvd).symm
          have hD₀_pos : 0 < D₀ := Nat.div_pos (Nat.le_of_dvd r.den_pos hq_dvd) (by omega)
          have hcop_q_D₀ : Nat.Coprime q D₀ := by
            rw [← hpk_eq]
            refine Nat.Coprime.pow_left k (hp_nat.coprime_iff_not_dvd.mpr ?_)
            intro hp_D₀
            have hpk1_dvd : p ^ (k + 1) ∣ r.den := by
              rw [hden_eq, ← hpk_eq, pow_succ]
              rcases hp_D₀ with ⟨t, ht⟩
              exact ⟨t, by rw [ht]; ring⟩
            have hpk1_le' : p ^ (k + 1) ≤ M + 1 := by
              exact_mod_cast hr_ps.2 p (k + 1) hp_nat hpk1_dvd
            have hlt : p ^ k < p ^ (k + 1) :=
              Nat.pow_lt_pow_right hp_nat.one_lt (Nat.lt_succ_self k)
            omega
          have hI_sub : absorptionInterval β q ⊆
              Finset.Icc ⌈(q : ℝ) ^ β⌉₊ ⌊2 * (q : ℝ) ^ β⌋₊ :=
            Finset.filter_subset _ _
          have hI_cop : ∀ i ∈ absorptionInterval β q, Nat.Coprime i q := fun i hi ↦
            (Finset.mem_filter.mp hi).2
          have hI_card := absorptionInterval_card_ge hβ0 hq15 hstep.1
          let r_res : ZMod q := (r.num : ZMod q) * (D₀ : ZMod q)⁻¹
          obtain ⟨B₀, hB₀_sub, hB₀_card, hB₀_sum⟩ :=
            hPP_at q hq_gt hstep.1 (absorptionInterval β q) hI_sub hI_cop hI_card r_res
          let r_next : ℚ := r - egyptianSumRat (B₀.image (q * ·))
          have hB₀_icc : B₀ ⊆ Finset.Icc ⌈(q : ℝ) ^ β⌉₊ ⌊2 * (q : ℝ) ^ β⌋₊ :=
            hB₀_sub.trans hI_sub
          have hstep_abs := claim_absorption_step (ε := β) hβ0
            (L := L) (by omega) (Q := {q}) (fun _ h ↦ by rw [Finset.mem_singleton] at h; omega)
            (B := fun _ ↦ B₀)
            (fun q' hq' ↦ by rw [Finset.mem_singleton] at hq'; subst hq'; exact hB₀_icc)
            (fun q' hq' ↦ by rw [Finset.mem_singleton] at hq'; subst hq'; exact hB₀_card)
          have hsum_B₀_le : egyptianSum (B₀.image (q * ·)) ≤ (q : ℝ) ^ (-1 - β / 2) :=
            hstep_abs.1 q (Finset.mem_singleton_self q)
          have hr_next_sum :
              ∑ q' ∈ (Finset.Icc (L + 1) M).filter IsPrimePow, (q' : ℝ) ^ (-1 - β / 2) ≤
                (r_next : ℝ) := by
            have hsplit : (Finset.Icc (L + 1) (M + 1)).filter IsPrimePow =
                insert q ((Finset.Icc (L + 1) M).filter IsPrimePow) := by
              ext q'
              simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
              constructor
              · rintro ⟨⟨h1, h2⟩, hpp⟩
                rcases eq_or_lt_of_le h2 with rfl | hlt
                · exact Or.inl rfl
                · exact Or.inr ⟨⟨h1, by omega⟩, hpp⟩
              · rintro (rfl | ⟨⟨h1, h2⟩, hpp⟩)
                · exact ⟨⟨by omega, le_rfl⟩, hstep.1⟩
                · exact ⟨⟨h1, by omega⟩, hpp⟩
            have hnot : q ∉ (Finset.Icc (L + 1) M).filter IsPrimePow := by
              simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            rw [hsplit, Finset.sum_insert hnot] at hr_sum
            have hcast_eq : (r_next : ℝ) = (r : ℝ) - egyptianSum (B₀.image (q * ·)) := by
              dsimp [r_next]
              rw [Rat.cast_sub, egyptianSum_eq_cast_egyptianSumRat]
            linarith
          have hr_next_nn : 0 ≤ r_next := by
            have hsum_nn : 0 ≤ ∑ q' ∈ (Finset.Icc (L + 1) M).filter IsPrimePow,
                (q' : ℝ) ^ (-1 - β / 2) := Finset.sum_nonneg fun _ _ ↦ by positivity
            exact_mod_cast hsum_nn.trans hr_next_sum
          -- Prove `IsPowersmooth M r_next.den` via `M_B := Nat.lcm D₀ (Finset.lcm B₀ id)`.
          have hr_next_ps : IsPowersmooth M r_next.den := by
            let L_B : ℕ := B₀.lcm id
            have hL_B_pos : 0 < L_B := by
              rw [Nat.pos_iff_ne_zero]
              intro h0
              obtain ⟨b, hb, hb0⟩ : ∃ b ∈ B₀, b = 0 := by
                by_contra hnone
                push Not at hnone
                have : L_B ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun b hb ↦ hnone b hb
                exact this h0
              have hb_icc := Finset.mem_Icc.mp (hB₀_icc hb)
              have h1 : 1 ≤ ⌈(q : ℝ) ^ β⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
              omega
            have hcop_LB_q : Nat.Coprime L_B q := by
              rw [Nat.coprime_iff_gcd_eq_one]
              by_contra hne
              let g := Nat.gcd L_B q
              have hg1 : 1 < g :=
                Nat.lt_of_le_of_ne (Nat.gcd_pos_of_pos_left q hL_B_pos) (Ne.symm hne)
              let r_p := g.minFac
              have hrp : Nat.Prime r_p := Nat.minFac_prime (by omega)
              have hrp_LB : r_p ∣ L_B := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
              have hrp_q : r_p ∣ q := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
              have ⟨b, hb, hrp_b⟩ : ∃ b ∈ B₀, r_p ∣ b := by
                have hrp_prod : r_p ∣ B₀.prod id :=
                  dvd_trans hrp_LB (Finset.lcm_dvd fun b hb ↦ Finset.dvd_prod_of_mem id hb)
                have key : ∀ S : Finset ℕ, r_p ∣ S.prod id → ∃ b ∈ S, r_p ∣ b := by
                  intro S hS
                  induction S using Finset.induction with
                  | empty =>
                    simp only [Finset.prod_empty] at hS
                    exact absurd hS hrp.not_dvd_one
                  | @insert x S' hx ih_s =>
                    rw [Finset.prod_insert hx] at hS
                    rcases hrp.dvd_mul.mp hS with h1 | h2
                    · exact ⟨x, Finset.mem_insert_self _ _, h1⟩
                    · obtain ⟨b, hb, h3⟩ := ih_s h2
                      exact ⟨b, Finset.mem_insert_of_mem hb, h3⟩
                exact key B₀ hrp_prod
              have hcop_bq : Nat.Coprime b q := hI_cop b (hB₀_sub hb)
              exact hrp.not_dvd_one (hcop_bq ▸ Nat.dvd_gcd hrp_b hrp_q)
            let M_B : ℕ := Nat.lcm D₀ L_B
            have hM_B_pos : 0 < M_B := Nat.lcm_pos hD₀_pos hL_B_pos
            have hcop_MB_q : Nat.Coprime M_B q :=
              (Nat.Coprime.mul_left hcop_q_D₀.symm hcop_LB_q).coprime_dvd_left
                (Nat.lcm_dvd (Nat.dvd_mul_right D₀ L_B) (Nat.dvd_mul_left L_B D₀))
            have hD₀_dvd_MB : D₀ ∣ M_B := Nat.dvd_lcm_left _ _
            have hb_dvd_MB : ∀ b ∈ B₀, b ∣ M_B := fun b hb ↦
              dvd_trans (Finset.dvd_lcm hb) (Nat.dvd_lcm_right _ _)
            have hmul_eq : r_next * ((q * M_B : ℕ) : ℚ) =
                (r.num * ((M_B / D₀ : ℕ) : ℤ) - ∑ b ∈ B₀, ((M_B / b : ℕ) : ℤ) : ℤ) := by
              have hB_sum : egyptianSumRat (B₀.image (q * ·)) =
                  ∑ b ∈ B₀, (1 : ℚ) / ((q * b : ℕ) : ℚ) := by
                rw [egyptianSumRat_def, Finset.sum_image]
                intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left (by omega) h
              have hr_eq : r * ((q * M_B : ℕ) : ℚ) = r.num * ((M_B / D₀ : ℕ) : ℚ) := by
                have h1 : r * (r.den : ℚ) = r.num := Rat.mul_den_eq_num r
                have h2 : ((q * M_B : ℕ) : ℚ) = (r.den : ℚ) * ((M_B / D₀ : ℕ) : ℚ) := by
                  rw [Nat.cast_mul, hden_eq, Nat.cast_mul, mul_assoc]
                  congr 1
                  exact_mod_cast (Nat.mul_div_cancel' hD₀_dvd_MB).symm
                rw [h2, ← mul_assoc, h1]
              have hB_mul : (∑ b ∈ B₀, (1 : ℚ) / ((q * b : ℕ) : ℚ)) * ((q * M_B : ℕ) : ℚ) =
                  ∑ b ∈ B₀, ((M_B / b : ℕ) : ℚ) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun b hb ↦ ?_
                have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos (hb_dvd_MB b hb) hM_B_pos
                have h2 : ((q * M_B : ℕ) : ℚ) = ((q * b : ℕ) : ℚ) * ((M_B / b : ℕ) : ℚ) := by
                  rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
                  congr 1
                  exact_mod_cast (Nat.mul_div_cancel' (hb_dvd_MB b hb)).symm
                have hqb_ne : ((q * b : ℕ) : ℚ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) hb_pos.ne')
                rw [h2, one_div, ← mul_assoc, inv_mul_cancel₀ hqb_ne, one_mul]
              dsimp [r_next]
              rw [sub_mul, hr_eq, hB_sum, hB_mul]
              push_cast
              rfl
            have hq_dvd_num : (q : ℤ) ∣
                (r.num * ((M_B / D₀ : ℕ) : ℤ) - ∑ b ∈ B₀, ((M_B / b : ℕ) : ℤ)) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
              have h_b : ∀ b ∈ B₀, ((M_B / b : ℕ) : ZMod q) =
                  (M_B : ZMod q) * (b : ZMod q)⁻¹ := fun b hb ↦ by
                have hmul : (M_B / b) * b = M_B := Nat.div_mul_cancel (hb_dvd_MB b hb)
                have hmul_z : ((M_B / b : ℕ) : ZMod q) * (b : ZMod q) = (M_B : ZMod q) := by
                  rw [← Nat.cast_mul, hmul]
                have hbu : IsUnit (b : ZMod q) :=
                  (ZMod.unitOfCoprime b (hI_cop b (hB₀_sub hb))).isUnit
                calc
                  ((M_B / b : ℕ) : ZMod q)
                    = ((M_B / b : ℕ) : ZMod q) * ((b : ZMod q) * (b : ZMod q)⁻¹) := by
                        rw [ZMod.mul_inv_of_unit _ hbu, mul_one]
                  _ = (((M_B / b : ℕ) : ZMod q) * (b : ZMod q)) * (b : ZMod q)⁻¹ := by ring
                  _ = (M_B : ZMod q) * (b : ZMod q)⁻¹ := by rw [hmul_z]
              have h_D₀ : ((M_B / D₀ : ℕ) : ZMod q) = (M_B : ZMod q) * (D₀ : ZMod q)⁻¹ := by
                have hmul : (M_B / D₀) * D₀ = M_B := Nat.div_mul_cancel hD₀_dvd_MB
                have hmul_z : ((M_B / D₀ : ℕ) : ZMod q) * (D₀ : ZMod q) = (M_B : ZMod q) := by
                  rw [← Nat.cast_mul, hmul]
                have hDu : IsUnit (D₀ : ZMod q) := (ZMod.unitOfCoprime D₀ hcop_q_D₀.symm).isUnit
                calc
                  ((M_B / D₀ : ℕ) : ZMod q)
                    = ((M_B / D₀ : ℕ) : ZMod q) * ((D₀ : ZMod q) * (D₀ : ZMod q)⁻¹) := by
                        rw [ZMod.mul_inv_of_unit _ hDu, mul_one]
                  _ = (((M_B / D₀ : ℕ) : ZMod q) * (D₀ : ZMod q)) * (D₀ : ZMod q)⁻¹ := by ring
                  _ = (M_B : ZMod q) * (D₀ : ZMod q)⁻¹ := by rw [hmul_z]
              rw [Finset.sum_congr rfl h_b, ← Finset.mul_sum, hB₀_sum, h_D₀]
              dsimp [r_res]
              ring
            obtain ⟨num', hnum'⟩ := hq_dvd_num
            have hr_next_eq : r_next = (num' : ℚ) / (M_B : ℚ) := by
              have hq_ne : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
              have hMB_ne : (M_B : ℚ) ≠ 0 := by exact_mod_cast hM_B_pos.ne'
              have hmul' : (q : ℚ) * (r_next * (M_B : ℚ)) = (q : ℚ) * (num' : ℚ) := by
                calc
                  (q : ℚ) * (r_next * (M_B : ℚ)) = r_next * ((q * M_B : ℕ) : ℚ) := by
                      push_cast; ring
                  _ = ((r.num * ((M_B / D₀ : ℕ) : ℤ) - ∑ b ∈ B₀, ((M_B / b : ℕ) : ℤ) : ℤ) : ℚ) :=
                      hmul_eq
                  _ = (q : ℚ) * (num' : ℚ) := by exact_mod_cast hnum'
              have hmul'' : r_next * (M_B : ℚ) = (num' : ℚ) := mul_left_cancel₀ hq_ne hmul'
              exact eq_div_of_mul_eq hMB_ne hmul''
            have hden_dvd : r_next.den ∣ M_B := by
              have hmul : (num' : ℚ) = r_next * (M_B : ℚ) := by
                rw [hr_next_eq, div_mul_cancel₀ _ (by exact_mod_cast hM_B_pos.ne')]
              have hz : (r_next.den : ℤ) ∣ (r_next.den : ℤ) * num' := dvd_mul_right _ _
              have hmul_z : (r_next.den : ℤ) * num' = r_next.num * (M_B : ℤ) := by
                have : ((r_next.den : ℚ) * (num' : ℚ)) = ((r_next.num : ℚ) * (M_B : ℚ)) := by
                  rw [hmul, ← mul_assoc, mul_comm (r_next.den : ℚ) r_next, Rat.mul_den_eq_num]
                exact_mod_cast this
              rw [hmul_z] at hz
              have hcop : IsCoprime (r_next.den : ℤ) r_next.num := by
                have hnat := r_next.reduced.symm.isCoprime
                rwa [← Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr_next_nn)]
              exact_mod_cast hcop.dvd_of_dvd_mul_left hz
            refine ⟨r_next.den_pos, fun p' k' hp' hpk' ↦ ?_⟩
            have hpk'_MB : p' ^ k' ∣ M_B := dvd_trans hpk' hden_dvd
            by_cases hk'0 : k' = 0
            · subst hk'0; simp only [pow_zero]; exact_mod_cast (by omega : 1 ≤ M)
            have hpk'_pp : IsPrimePow (p' ^ k') := hp'.isPrimePow.pow hk'0
            have hfac_le : k' ≤ (Nat.lcm D₀ L_B).factorization p' :=
              (hp'.pow_dvd_iff_le_factorization hM_B_pos.ne').mp hpk'_MB
            rw [Nat.factorization_lcm hD₀_pos.ne' hL_B_pos.ne'] at hfac_le
            rcases le_max_iff.mp hfac_le with h_D₀ | h_LB
            · have hpk'_D₀ : p' ^ k' ∣ D₀ :=
                (hp'.pow_dvd_iff_le_factorization hD₀_pos.ne').mpr h_D₀
              have hpk'_rden : p' ^ k' ∣ r.den :=
                dvd_trans hpk'_D₀ (by rw [hden_eq]; exact dvd_mul_left _ _)
              have hle : p' ^ k' ≤ M + 1 := by exact_mod_cast hr_ps.2 p' k' hp' hpk'_rden
              have hne : p' ^ k' ≠ q := by
                intro heq
                rw [heq] at hpk'_D₀
                have hq1 : 1 < q := by omega
                exact Nat.ne_of_gt hq1
                  (Nat.eq_one_of_dvd_one (hcop_q_D₀ ▸ Nat.dvd_gcd dvd_rfl hpk'_D₀))
              exact_mod_cast (by omega : p' ^ k' ≤ M)
            · have hpk'_LB : p' ^ k' ∣ L_B :=
                (hp'.pow_dvd_iff_le_factorization hL_B_pos.ne').mpr h_LB
              -- Since `p' ^ k'` divides `L_B = B₀.lcm id`, `p' ^ k' ∣ b` for some `b ∈ B₀`.
              have hex_b : ∃ b ∈ B₀, p' ^ k' ∣ b := by
                by_contra hnone
                push Not at hnone
                have hndvd : ¬ p' ^ k' ∣ L_B := by
                  have hfac_b : ∀ b ∈ B₀, b.factorization p' < k' := fun b hb ↦ by
                    have hb_pos : 0 < b := by
                      have hb_icc := Finset.mem_Icc.mp (hB₀_icc hb)
                      have h1 : 1 ≤ ⌈(q : ℝ) ^ β⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
                      omega
                    by_contra hge
                    push Not at hge
                    exact hnone b hb ((hp'.pow_dvd_iff_le_factorization hb_pos.ne').mpr hge)
                  have hlt_lcm := finset_lcm_factorization_lt (by omega : 0 < k') B₀ (fun b hb ↦ by
                    have hb_icc := Finset.mem_Icc.mp (hB₀_icc hb)
                    have h1 : 1 ≤ ⌈(q : ℝ) ^ β⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
                    omega) hfac_b
                  intro hdvd
                  have hge := (hp'.pow_dvd_iff_le_factorization hL_B_pos.ne').mp hdvd
                  dsimp [L_B] at hge
                  omega
                exact hndvd hpk'_LB
              rcases hex_b with ⟨b, hb, hpk'_b⟩
              have hb_icc := Finset.mem_Icc.mp (hB₀_icc hb)
              have hb_pos : 0 < b := by
                have h1 : 1 ≤ ⌈(q : ℝ) ^ β⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
                omega
              have hpk'_le_b : (p' ^ k' : ℝ) ≤ b := by exact_mod_cast Nat.le_of_dvd hb_pos hpk'_b
              have hb_le_r : (b : ℝ) ≤ 2 * (q : ℝ) ^ β :=
                (by exact_mod_cast hb_icc.2 : (b : ℝ) ≤ ⌊2 * (q : ℝ) ^ β⌋₊).trans
                  (Nat.floor_le (by positivity))
              have h2q_lt_q : 2 * (q : ℝ) ^ β < q := by
                have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
                have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
                have h1 : (2 : ℝ) < (L : ℝ) ^ (1 - β) := by
                  calc
                    (2 : ℝ) = 2 * ((L : ℝ) ^ β * (L : ℝ) ^ (-β)) := by
                        rw [← Real.rpow_add hL_pos, add_neg_cancel, Real.rpow_zero, mul_one]
                    _ = (2 * (L : ℝ) ^ β) * (L : ℝ) ^ (-β) := by ring
                    _ < (L : ℝ) * (L : ℝ) ^ (-β) :=
                        mul_lt_mul_of_pos_right hL_2 (Real.rpow_pos_of_pos hL_pos _)
                    _ = (L : ℝ) ^ (1 - β) := by
                        conv_lhs => lhs; rw [← Real.rpow_one (L : ℝ)]
                        rw [← Real.rpow_add hL_pos, sub_eq_add_neg]
                have h2 : (L : ℝ) ^ (1 - β) ≤ (q : ℝ) ^ (1 - β) :=
                  Real.rpow_le_rpow hL_pos.le (by exact_mod_cast hq_gt.le) (by linarith)
                have h3 : (2 : ℝ) < (q : ℝ) ^ (1 - β) := lt_of_lt_of_le h1 h2
                calc
                  2 * (q : ℝ) ^ β < (q : ℝ) ^ (1 - β) * (q : ℝ) ^ β := by gcongr
                  _ = q := by rw [← Real.rpow_add hq_pos, sub_add_cancel, Real.rpow_one]
              have hlt_q : (p' ^ k' : ℝ) < M + 1 := by
                have hq_eq_r : (q : ℝ) = M + 1 := by exact_mod_cast rfl
                linarith
              exact_mod_cast (Nat.lt_succ_iff.mp (by exact_mod_cast hlt_q) : p' ^ k' ≤ M)
          obtain ⟨Q', hQ'_sub, B', hB'_prop, hB'_rem⟩ := ih r_next hr_next_nn hr_next_ps hr_next_sum
          let Q : Finset ℕ := insert q Q'
          let B : ℕ → Finset ℕ := fun q' ↦ if q' = q then B₀ else B' q'
          have hQ_sub : Q ⊆ (Finset.Icc (L + 1) (M + 1)).filter IsPrimePow := by
            intro q' hq'
            rw [Finset.mem_insert] at hq'
            rcases hq' with rfl | hq'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hstep.1⟩
            · have hm := Finset.mem_filter.mp (hQ'_sub hq')
              have hicc := Finset.mem_Icc.mp hm.1
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hicc.1, by omega⟩, hm.2⟩
          have hq_not_Q' : q ∉ Q' := by
            intro hmem
            have := Finset.mem_Icc.mp (Finset.mem_filter.mp (hQ'_sub hmem)).1
            omega
          refine ⟨Q, hQ_sub, B, ?_, ?_⟩
          · intro q' hq'
            rw [Finset.mem_insert] at hq'
            rcases hq' with rfl | hq'
            · simp only [B, ↓reduceIte]
              exact ⟨hB₀_sub, hB₀_card⟩
            · have hne : q' ≠ q := fun heq ↦ hq_not_Q' (heq ▸ hq')
              simp only [B, hne, ↓reduceIte]
              exact hB'_prop q' hq'
          · have hsum_eq : ∑ q' ∈ Q, egyptianSumRat ((B q').image (q' * ·)) =
                egyptianSumRat (B₀.image (q * ·)) +
                  ∑ q' ∈ Q', egyptianSumRat ((B' q').image (q' * ·)) := by
              rw [Finset.sum_insert hq_not_Q']
              congr 1
              · simp [B]
              · refine Finset.sum_congr rfl fun q' hq' ↦ ?_
                have hne : q' ≠ q := fun heq ↦ hq_not_Q' (heq ▸ hq')
                simp [B, hne]
            have hr'_eq : r - ∑ q' ∈ Q, egyptianSumRat ((B q').image (q' * ·)) =
                r_next - ∑ q' ∈ Q', egyptianSumRat ((B' q').image (q' * ·)) := by
              dsimp [r_next]; rw [hsum_eq]; ring
            dsimp only
            rw [hr'_eq]
            refine ⟨hB'_rem.1, hB'_rem.2.1.trans (by
              dsimp [r_next]
              have hnn : 0 ≤ egyptianSumRat (B₀.image (q * ·)) := by
                rw [egyptianSumRat_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
              linarith), hB'_rem.2.2.1, ?_⟩
            have hstep_Q := claim_absorption_step (ε := β) hβ0
              (L := L) (by omega) (Q := Q)
              (fun q' hq' ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp (hQ_sub hq')).1).1)
              (B := B) (fun q' hq' ↦ by
                rw [Finset.mem_insert] at hq'
                rcases hq' with rfl | hq'
                · simp only [B, ↓reduceIte]; exact hB₀_icc
                · have hne : q' ≠ q := fun heq ↦ hq_not_Q' (heq ▸ hq')
                  simp only [B, hne, ↓reduceIte]
                  exact (hB'_prop q' hq').1.trans (Finset.filter_subset _ _))
              (fun q' hq' ↦ by
                rw [Finset.mem_insert] at hq'
                rcases hq' with rfl | hq'
                · simp only [B, ↓reduceIte]; exact hB₀_card
                · have hne : q' ≠ q := fun heq ↦ hq_not_Q' (heq ▸ hq')
                  simp only [B, hne, ↓reduceIte]
                  exact (hB'_prop q' hq').2)
            have hdiff_eq :
                (r : ℝ) - ((r_next - ∑ q' ∈ Q', egyptianSumRat ((B' q').image (q' * ·)) : ℚ) : ℝ) =
                ∑ q' ∈ Q, egyptianSum ((B q').image (q' * ·)) := by
              rw [← hr'_eq, Rat.cast_sub, Rat.cast_sum]
              have hcast : ∀ q' ∈ Q, ((egyptianSumRat ((B q').image (q' * ·)) : ℚ) : ℝ) =
                  egyptianSum ((B q').image (q' * ·)) := fun q' _ ↦
                (egyptianSum_eq_cast_egyptianSumRat _).symm
              rw [Finset.sum_congr rfl hcast]
              ring
            rw [hdiff_eq]
            have h1 : ∑ q' ∈ Q, egyptianSum ((B q').image (q' * ·)) ≤
                ∑ q' ∈ Q, (q' : ℝ) ^ (-1 - β / 2) :=
              Finset.sum_le_sum fun q' hq' ↦ hstep_Q.1 q' hq'
            exact h1.trans hstep_Q.2
        · -- `¬ (IsPrimePow (M + 1) ∧ M + 1 ∣ r.den)`, so `IsPowersmooth M r.den`!
          have hr_ps_M : IsPowersmooth M r.den := by
            refine ⟨hr_ps.1, fun p k hp hpk_dvd ↦ ?_⟩
            have hle : p ^ k ≤ M + 1 := by exact_mod_cast hr_ps.2 p k hp hpk_dvd
            have hne : p ^ k ≠ M + 1 := by
              intro heq
              apply hstep
              refine ⟨?_, ?_⟩
              · rw [← heq]
                by_cases hk0 : k = 0
                · subst hk0; simp at heq; omega
                · exact hp.isPrimePow.pow hk0
              · rwa [← heq]
            exact_mod_cast (by omega : p ^ k ≤ M)
          have hr_sum_M :
              ∑ q ∈ (Finset.Icc (L + 1) M).filter IsPrimePow, (q : ℝ) ^ (-1 - β / 2) ≤
                (r : ℝ) := by
            have hsub : (Finset.Icc (L + 1) M).filter IsPrimePow ⊆
                (Finset.Icc (L + 1) (M + 1)).filter IsPrimePow := by
              intro q hq; rw [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
              exact ⟨⟨hq.1.1, by omega⟩, hq.2⟩
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
              hr_sum
          obtain ⟨Q, hQ_sub, B, hB_prop, hB_rem⟩ := ih r hr0 hr_ps_M hr_sum_M
          refine ⟨Q, Finset.Subset.trans hQ_sub (fun q hq ↦ ?_), B, hB_prop, hB_rem⟩
          rw [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
          exact ⟨⟨hq.1.1, by omega⟩, hq.2⟩

end Papers.arxiv_2404_16016

