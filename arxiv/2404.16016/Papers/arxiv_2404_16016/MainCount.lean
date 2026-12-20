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
public import Papers.arxiv_2404_16016.AbsorptionLoop

import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Main Counting Theorems (Sections 1 & 4)

Formalization of Theorem 4.1 (`thm:main-count-explicit`) and Theorem 1.1 (`thm:main-count`)
of `arXiv:2404.16016v2`:

* `thm_main_count_explicit`: uniform lower bound on `egyptianCountEq n x` for
  `ε ≤ x ≤ ξ * log n` with `(n^(1 - ε) / 2)`-powersmooth denominator `x.den`, assuming
  `HomogeneousAPBuildHyp` (`[CFP]`).
* `thm_main_count`: Theorem 1.1 (`thm:main-count`), matching upper and lower asymptotics for fixed
  `x : ℚ` with `x > 0`.
-/

public section

open Filter Finset Real
open scoped BigOperators Topology

namespace Papers.arxiv_2404_16016

private lemma isPowersmooth_dvd {t : ℝ} {a b : ℕ} (ha : IsPowersmooth t a) (hba : b ∣ a)
    (hb_pos : 0 < b) : IsPowersmooth t b :=
  ⟨hb_pos, fun p k hp hpk ↦ ha.2 p k hp (dvd_trans hpk hba)⟩

private lemma isPowersmooth_lcm {t : ℝ} {a b : ℕ}
    (ha : IsPowersmooth t a) (hb : IsPowersmooth t b) :
    IsPowersmooth t (Nat.lcm a b) := by
  refine ⟨Nat.lcm_pos ha.1 hb.1, fun p k hp hpk ↦ ?_⟩
  have hfac := (hp.pow_dvd_iff_le_factorization (Nat.lcm_pos ha.1 hb.1).ne').mp hpk
  rw [Nat.factorization_lcm ha.1.ne' hb.1.ne'] at hfac
  rcases le_max_iff.mp hfac with ha_f | hb_f
  · exact ha.2 p k hp ((hp.pow_dvd_iff_le_factorization ha.1.ne').mpr ha_f)
  · exact hb.2 p k hp ((hp.pow_dvd_iff_le_factorization hb.1.ne').mpr hb_f)

private lemma isPowersmooth_rat_sub {t : ℝ} {r₁ r₂ : ℚ}
    (h₁ : IsPowersmooth t r₁.den) (h₂ : IsPowersmooth t r₂.den) :
    IsPowersmooth t (r₁ - r₂).den := by
  let L := Nat.lcm r₁.den r₂.den
  have hL_pos : 0 < L := Nat.lcm_pos r₁.den_pos r₂.den_pos
  have h1_dvd : r₁.den ∣ L := Nat.dvd_lcm_left _ _
  have h2_dvd : r₂.den ∣ L := Nat.dvd_lcm_right _ _
  have hmul : (r₁ - r₂) * (L : ℚ) =
      (r₁.num * ((L / r₁.den : ℕ) : ℤ) - r₂.num * ((L / r₂.den : ℕ) : ℤ) : ℤ) := by
    have hr1 : r₁ * (L : ℚ) = r₁.num * ((L / r₁.den : ℕ) : ℚ) := by
      have hL1 : (L : ℚ) = (r₁.den : ℚ) * ((L / r₁.den : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' h1_dvd).symm
      rw [hL1, ← mul_assoc, Rat.mul_den_eq_num]
    have hr2 : r₂ * (L : ℚ) = r₂.num * ((L / r₂.den : ℕ) : ℚ) := by
      have hL2 : (L : ℚ) = (r₂.den : ℚ) * ((L / r₂.den : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' h2_dvd).symm
      rw [hL2, ← mul_assoc, Rat.mul_den_eq_num]
    rw [sub_mul, hr1, hr2]
    push_cast
    rfl
  have hden_dvd : (r₁ - r₂).den ∣ L := by
    let num := r₁.num * ((L / r₁.den : ℕ) : ℤ) - r₂.num * ((L / r₂.den : ℕ) : ℤ)
    have hmul_z : ((r₁ - r₂).den : ℤ) * num = (r₁ - r₂).num * (L : ℤ) := by
      have : (((r₁ - r₂).den : ℚ) * (num : ℚ)) = (((r₁ - r₂).num : ℚ) * (L : ℚ)) := by
        rw [← hmul, ← mul_assoc, mul_comm ((r₁ - r₂).den : ℚ) (r₁ - r₂), Rat.mul_den_eq_num]
      exact_mod_cast this
    have hz : ((r₁ - r₂).den : ℤ) ∣ (r₁ - r₂).num * (L : ℤ) := by
      rw [← hmul_z]; exact dvd_mul_right _ _
    have hcop : IsCoprime ((r₁ - r₂).den : ℤ) (r₁ - r₂).num := by
      rcases Int.natAbs_eq (r₁ - r₂).num with h | h <;> rw [h]
      · exact (r₁ - r₂).reduced.symm.isCoprime
      · exact (r₁ - r₂).reduced.symm.isCoprime.neg_right
    exact_mod_cast hcop.dvd_of_dvd_mul_left hz
  exact isPowersmooth_dvd (isPowersmooth_lcm h₁ h₂) hden_dvd (r₁ - r₂).den_pos

private lemma isPowersmooth_egyptianSumRat {t : ℝ} (ht1 : 1 ≤ t) (S : Finset ℕ)
    (hS : ∀ m ∈ S, IsPowersmooth t m) : IsPowersmooth t (egyptianSumRat S).den := by
  induction S using Finset.induction with
  | empty =>
      simp only [egyptianSumRat_def, Finset.sum_empty, Rat.den_ofNat]
      exact ⟨one_pos, fun p k hp hpk ↦ by
        have : p ^ k = 1 := Nat.eq_one_of_dvd_one hpk
        rw [show (p : ℝ) ^ k = 1 by exact_mod_cast this]
        exact ht1⟩
  | @insert a S' ha ih =>
      rw [egyptianSumRat_def, Finset.sum_insert ha, ← egyptianSumRat_def]
      have ha_ps := hS a (Finset.mem_insert_self _ _)
      have hS'_ps := ih fun m hm ↦ hS m (Finset.mem_insert_of_mem hm)
      have ha_rat : ((1 : ℚ) / a).den = a := by
        rw [one_div, Rat.inv_natCast_den_of_pos ha_ps.1]
      have h_eq : (1 : ℚ) / a + egyptianSumRat S' = (1 : ℚ) / a - (-egyptianSumRat S') := by ring
      rw [h_eq]
      refine isPowersmooth_rat_sub (by rwa [ha_rat]) ?_
      simpa only [Rat.neg_den] using hS'_ps

private lemma absorptionInterval_image_disjoint {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4)
    {L : ℕ} (hL16 : 16 ≤ L) (hL_2 : (2 : ℝ) * (L : ℝ) ^ β < L)
    {q₁ q₂ : ℕ} (hq₁ : L < q₁) (hq₂ : L < q₂) (hne : q₁ ≠ q₂)
    (hpp₁ : IsPrimePow q₁) (hpp₂ : IsPrimePow q₂) :
    Disjoint ((absorptionInterval β q₁).image (q₁ * ·))
      ((absorptionInterval β q₂).image (q₂ * ·)) := by
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  rw [Finset.mem_image] at hm₁ hm₂
  rcases hm₁ with ⟨b₁, hb₁, rfl⟩
  rcases hm₂ with ⟨b₂, hb₂, heq⟩
  have hcop₁ : Nat.Coprime b₁ q₁ := (Finset.mem_filter.mp hb₁).2
  have hcop₂ : Nat.Coprime b₂ q₂ := (Finset.mem_filter.mp hb₂).2
  have hlt_b : ∀ q : ℕ, L < q → ∀ b ∈ absorptionInterval β q, b < q := by
    intro q hq b hb
    have hb_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    have hb_le : (b : ℝ) ≤ 2 * (q : ℝ) ^ β :=
      (by exact_mod_cast hb_icc.2 : (b : ℝ) ≤ ⌊2 * (q : ℝ) ^ β⌋₊).trans
        (Nat.floor_le (by positivity))
    have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have h2q : 2 * (q : ℝ) ^ β < q := by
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
        Real.rpow_le_rpow hL_pos.le (by exact_mod_cast hq.le) (by linarith)
      calc
        2 * (q : ℝ) ^ β < (q : ℝ) ^ (1 - β) * (q : ℝ) ^ β := by gcongr; exact lt_of_lt_of_le h1 h2
        _ = q := by rw [← Real.rpow_add hq_pos, sub_add_cancel, Real.rpow_one]
    exact_mod_cast lt_of_le_of_lt hb_le h2q
  rcases hpp₁ with ⟨p₁, k₁, hp₁, hk₁, rfl⟩
  rcases hpp₂ with ⟨p₂, k₂, hp₂, hk₂, rfl⟩
  have hp₁_nat : Nat.Prime p₁ := Nat.prime_iff.mpr hp₁
  have hp₂_nat : Nat.Prime p₂ := Nat.prime_iff.mpr hp₂
  by_cases hp_eq : p₁ = p₂
  · subst hp_eq
    have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have hdvd : p₁ ∣ b₁ := by
        have h1 : p₁ ^ (k₁ + 1) ∣ p₁ ^ k₂ := Nat.pow_dvd_pow p₁ hlt
        have h2 : p₁ ^ (k₁ + 1) ∣ p₁ ^ k₁ * b₁ := by
          rw [← heq]
          exact dvd_mul_of_dvd_left h1 b₂
        have h3 : p₁ ^ k₁ * p₁ ∣ p₁ ^ k₁ * b₁ := by rwa [← pow_succ]
        exact (Nat.mul_dvd_mul_iff_left (pow_pos hp₁_nat.pos k₁)).mp h3
      have hp_q : p₁ ∣ p₁ ^ k₁ := dvd_pow_self p₁ hk₁.ne'
      exact hp₁_nat.not_dvd_one (hcop₁ ▸ Nat.dvd_gcd hdvd hp_q)
    · have hdvd : p₁ ∣ b₂ := by
        have h1 : p₁ ^ (k₂ + 1) ∣ p₁ ^ k₁ := Nat.pow_dvd_pow p₁ hgt
        have h2 : p₁ ^ (k₂ + 1) ∣ p₁ ^ k₂ * b₂ := by
          rw [heq]
          exact dvd_mul_of_dvd_left h1 b₁
        have h3 : p₁ ^ k₂ * p₁ ∣ p₁ ^ k₂ * b₂ := by rwa [← pow_succ]
        exact (Nat.mul_dvd_mul_iff_left (pow_pos hp₁_nat.pos k₂)).mp h3
      have hp_q : p₁ ∣ p₁ ^ k₂ := dvd_pow_self p₁ hk₂.ne'
      exact hp₁_nat.not_dvd_one (hcop₂ ▸ Nat.dvd_gcd hdvd hp_q)
  · have hcop_q : Nat.Coprime (p₁ ^ k₁) (p₂ ^ k₂) :=
      Nat.Coprime.pow k₁ k₂ ((Nat.coprime_primes hp₁_nat hp₂_nat).mpr hp_eq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd : p₂ ^ k₂ ∣ b₁ := hcop_q.symm.dvd_of_dvd_mul_left ⟨b₂, by linarith⟩
      have hb₁_pos : 0 < b₁ := by
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp hb₁).1
        have h1 : 1 ≤ ⌈((p₁ ^ k₁ : ℕ) : ℝ) ^ β⌉₊ :=
          Nat.one_le_ceil_iff.mpr
            (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (pow_pos hp₁_nat.pos k₁)) _)
        omega
      have hle : p₂ ^ k₂ ≤ b₁ := Nat.le_of_dvd hb₁_pos hdvd
      have := hlt_b (p₁ ^ k₁) hq₁ b₁ hb₁
      omega
    · have hdvd : p₁ ^ k₁ ∣ b₂ := hcop_q.dvd_of_dvd_mul_left ⟨b₁, by linarith⟩
      have hb₂_pos : 0 < b₂ := by
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp hb₂).1
        have h1 : 1 ≤ ⌈((p₂ ^ k₂ : ℕ) : ℝ) ^ β⌉₊ :=
          Nat.one_le_ceil_iff.mpr
            (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (pow_pos hp₂_nat.pos k₂)) _)
        omega
      have hle : p₁ ^ k₁ ≤ b₂ := Nat.le_of_dvd hb₂_pos hdvd
      have := hlt_b (p₂ ^ k₂) hq₂ b₂ hb₂
      omega

private lemma harmonic_Icc_ge_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (((b : ℝ) + 1) / a) ≤ ∑ m ∈ Finset.Icc a b, (1 : ℝ) / m := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hterm : ∀ m ∈ Finset.Icc a b,
      Real.log (((m : ℝ) + 1) / m) ≤ (1 : ℝ) / m := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < m := by
      have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (by omega : 0 < m)
    have h1 : ((m : ℝ) + 1) / m = 1 + 1 / (m : ℝ) := by field_simp [hm_pos.ne']
    rw [h1]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  have htele : ∑ m ∈ Finset.Icc a b, Real.log (((m : ℝ) + 1) / m) =
      Real.log (((b : ℝ) + 1) / a) := by
    let f : ℕ → ℝ := fun k ↦ Real.log ((a : ℝ) + k)
    have hbij : ∑ m ∈ Finset.Icc a b, Real.log (((m : ℝ) + 1) / m) =
        ∑ k ∈ Finset.range (b + 1 - a), (f (k + 1) - f k) := by
      refine Finset.sum_bij (fun m _ ↦ m - a) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨a + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        rw [Finset.mem_Icc] at hm
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        rw [Real.log_div (by positivity) hm_pos.ne']
        dsimp [f]
        have h1 : (a : ℝ) + ((m - a + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
          have : a + (m - a + 1) = m + 1 := by omega
          exact_mod_cast this
        have h2 : (a : ℝ) + ((m - a : ℕ) : ℝ) = (m : ℝ) := by
          have : a + (m - a) = m := by omega
          exact_mod_cast this
        rw [h1, h2]
    rw [hbij, Finset.sum_range_sub f (b + 1 - a)]
    dsimp [f]
    have h1 : (a : ℝ) + ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 := by
      have : a + (b + 1 - a) = b + 1 := by omega
      exact_mod_cast this
    rw [h1, Nat.cast_zero, add_zero, Real.log_div (by positivity) ha_pos.ne']
  exact htele ▸ Finset.sum_le_sum hterm

private lemma badSet_subset_Icc {α β : ℝ} (hβ0 : 0 < β) (hαβ_lt : α * (1 + β) < 1)
    (L : ℕ) : ∀ᶠ n : ℕ in atTop, badSet α β L n ⊆ Finset.Icc 1 n := by
  have hpow_lt : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (α * (1 + β) - 1)) atTop (𝓝 0) := by
    have : (fun n : ℕ ↦ 2 * (n : ℝ) ^ (α * (1 + β) - 1)) =
        fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(1 - α * (1 + β))) := by
      ext n; ring_nf
    rw [this]
    exact (tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by linarith)).comp
      tendsto_natCast_atTop_atTop)).trans (by norm_num)
  rw [Metric.tendsto_atTop] at hpow_lt
  obtain ⟨N0, hN0⟩ := hpow_lt 1 one_pos
  filter_upwards [eventually_ge_atTop N0, eventually_ge_atTop 1] with n hn0 hn1
  intro m hm
  dsimp [badSet] at hm
  rw [Finset.mem_biUnion] at hm
  rcases hm with ⟨q, hq, hm_img⟩
  rw [Finset.mem_image] at hm_img
  rcases hm_img with ⟨b, hb, rfl⟩
  have hq_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
  have hb_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hb_pos : 0 < b := by
    have h1 : 1 ≤ ⌈(q : ℝ) ^ β⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
    omega
  have hq_le : (q : ℝ) ≤ (n : ℝ) ^ α :=
    (by exact_mod_cast hq_icc.2 : (q : ℝ) ≤ ⌊(n : ℝ) ^ α⌋₊).trans (Nat.floor_le (by positivity))
  have hb_le : (b : ℝ) ≤ 2 * (q : ℝ) ^ β :=
    (by exact_mod_cast hb_icc.2 : (b : ℝ) ≤ ⌊2 * (q : ℝ) ^ β⌋₊).trans (Nat.floor_le (by positivity))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hprod_le : ((q * b : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (α * (1 + β)) := by
    rw [Nat.cast_mul]
    calc
      (q : ℝ) * b ≤ (q : ℝ) * (2 * (q : ℝ) ^ β) := by gcongr
      _ ≤ (n : ℝ) ^ α * (2 * ((n : ℝ) ^ α) ^ β) := by gcongr
      _ = 2 * ((n : ℝ) ^ α * (n : ℝ) ^ (α * β)) := by
          rw [← Real.rpow_mul hn_pos.le]; ring
      _ = 2 * (n : ℝ) ^ (α * (1 + β)) := by
          rw [← Real.rpow_add hn_pos]; ring_nf
  have hd := hN0 n hn0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  have h2_le_n : 2 * (n : ℝ) ^ (α * (1 + β)) ≤ n := by
    calc
      2 * (n : ℝ) ^ (α * (1 + β))
        = (2 * (n : ℝ) ^ (α * (1 + β) - 1)) * n := by
            conv_rhs => rhs; rw [← Real.rpow_one (n : ℝ)]
            rw [mul_assoc, ← Real.rpow_add hn_pos]
            ring_nf
      _ ≤ 1 * n := mul_le_mul_of_nonneg_right hd.le hn_pos.le
      _ = n := one_mul _
  exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) hb_pos, by exact_mod_cast hprod_le.trans h2_le_n⟩

private lemma thm_main_count_explicit_ext
    {Q_pp L K_L n : ℕ} {α β η ε lam : ℝ} {x δ_abs' : ℚ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (hα0 : 0 < α) (hα_ge : 1 - ε ≤ α)
    (hη0 : 0 < η) (hη1 : η < 1) (hε : 0 < ε) (hε1 : ε < 1)
    (hL16 : 16 ≤ L) (_hLQ : Q_pp ≤ L) (hL15 : (15 : ℝ) ≤ (L : ℝ) ^ β)
    (hL_2 : (2 : ℝ) * (L : ℝ) ^ β < (L : ℝ)) (hL_inv : (1 : ℝ) / L ≤ (η * ε) / 8)
    (hKL_eq : K_L = smoothLcmUpTo L L)
    (hPP_at : ∀ q : ℕ, L < q → IsPrimePow q →
      ∀ I : Finset ℕ, I ⊆ Finset.Icc ⌈(q : ℝ) ^ β⌉₊ ⌊2 * (q : ℝ) ^ β⌋₊ →
        (∀ i ∈ I, Nat.Coprime i q) → (1 / 3 : ℝ) * (q : ℝ) ^ β ≤ (I.card : ℝ) →
        ∀ r : ZMod q, ∃ B ⊆ I, B.card ≤ ⌊(q : ℝ) ^ (β / 2)⌋₊ ∧
          ∑ b ∈ B, ((b : ZMod q)⁻¹) = r)
    (hδ_abs'_ge : (2 / β) * (L : ℝ) ^ (-β / 2) ≤ (δ_abs' : ℝ))
    (hδ_abs'_le : (δ_abs' : ℝ) ≤ η * ε / 4)
    (hn2 : 2 ≤ n) (hlam_pos : 0 < lam)
    (hlam_ge_min : (n : ℝ) ^ (-(1 / 24 : ℝ)) ≤ lam)
    (h_riem_eq : limitMean lam = (1 - η) * (x : ℝ))
    (hn_riem : 2 / ((n : ℝ) ^ (-(1 / 24 : ℝ)) * Real.exp 1 * n) ≤ (η * ε) / 8)
    (hx_ge : ε ≤ (x : ℝ)) (hx_ps : IsPowersmooth ((n : ℝ) ^ (1 - ε) / 2) x.den)
    {U R : Finset ℕ} (hU_sub : U ⊆ Finset.Icc 1 n)
    (hU_ps : ∀ m ∈ Finset.Icc 1 n, m ∉ U → IsPowersmooth ((n : ℝ) ^ α) m)
    (hU_bad : badSet α β L n ⊆ U)
    (hU_icc : Finset.Icc 1 ⌊(n : ℝ) ^ α⌋₊ ⊆ U)
    (hR_sub_icc : R ⊆ Finset.Icc (K_L + 1) ⌊(n : ℝ) ^ α⌋₊)
    (hR_not_bad : ∀ m ∈ R, m ∉ badSet α β L n)
    (hR_sub_n : R ⊆ Finset.Icc (K_L + 1) n)
    (hR_harm : (x : ℝ) ≤ (egyptianSumRat R : ℝ))
    (hK_le_fl : K_L ≤ ⌊(n : ℝ) ^ α⌋₊)
    {S₁ : Finset ℕ} (hS₁_sub : S₁ ⊆ Finset.Icc 1 n \ U)
    (hS₁_sum : egyptianSum S₁ ≤ ∑ m ∈ Finset.Icc 1 n, optProb lam m n / m) :
    ∃ A ∈ (Finset.Icc 1 n).powerset.filter (fun A ↦ egyptianSumRat A = x),
      A \ U = S₁ := by
  classical
  have hS₁_sub_n : S₁ ⊆ Finset.Icc 1 n := fun m hm ↦ (Finset.mem_sdiff.mp (hS₁_sub hm)).1
  have hS₁_not_U : ∀ m ∈ S₁, m ∉ U := fun m hm ↦ (Finset.mem_sdiff.mp (hS₁_sub hm)).2
  have hS₁_ps : ∀ m ∈ S₁, IsPowersmooth ((n : ℝ) ^ α) m := fun m hm ↦
    hU_ps m (hS₁_sub_n hm) (hS₁_not_U m hm)
  have hR_ps : ∀ m ∈ R, IsPowersmooth ((n : ℝ) ^ α) m := by
    intro m hm
    have hm_icc := Finset.mem_Icc.mp (hR_sub_icc hm)
    have hm_pos : 0 < m := by omega
    refine ⟨hm_pos, fun p k hp hpk ↦ ?_⟩
    have hle : (p ^ k : ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd hm_pos hpk
    have hm_le : (m : ℝ) ≤ (n : ℝ) ^ α :=
      (Nat.cast_le.mpr hm_icc.2).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    exact hle.trans hm_le
  have hriem := limitMean_riemannSum_upper hlam_pos (by omega : 1 ≤ n)
  rw [h_riem_eq] at hriem
  have h_riem_ub : (egyptianSumRat S₁ : ℝ) ≤ (1 - η) * (x : ℝ) + (η * ε) / 8 := by
    have h1 : (egyptianSumRat S₁ : ℝ) ≤
        (1 - η) * (x : ℝ) + 2 / (lam * Real.exp 1 * n) := by
      rw [← egyptianSum_eq_cast_egyptianSumRat]
      exact hS₁_sum.trans hriem
    have h2 : 2 / (lam * Real.exp 1 * n) ≤
        2 / ((n : ℝ) ^ (-(1 / 24 : ℝ)) * Real.exp 1 * n) := by
      gcongr
    linarith [hn_riem]
  let target : ℚ := x - egyptianSumRat S₁ - δ_abs'
  have ht0 : 0 ≤ (target : ℝ) := by
    dsimp [target]
    push_cast
    have hηx : η * ε ≤ η * (x : ℝ) := mul_le_mul_of_nonneg_left hx_ge hη0.le
    linarith [h_riem_ub, hδ_abs'_le, hηx, mul_nonneg hη0.le hε.le]
  have ht_le : target ≤ egyptianSumRat R := by
    have hS₁_nn : 0 ≤ (egyptianSumRat S₁ : ℝ) := by
      rw [← egyptianSum_eq_cast_egyptianSumRat, egyptianSum_def]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    have hδ_nn : 0 ≤ (δ_abs' : ℝ) := by
      have : (0 : ℝ) ≤ (2 / β) * (L : ℝ) ^ (-β / 2) := by positivity
      exact this.trans hδ_abs'_ge
    have hr : (target : ℝ) ≤ (egyptianSumRat R : ℝ) := by
      dsimp [target]; push_cast; linarith [hR_harm]
    exact_mod_cast hr
  obtain ⟨S₀, hS₀_sub, hS₀_0, hS₀_lt⟩ :=
    greedy_fill_Icc (by omega : 1 ≤ K_L + 1) hR_sub_n (by exact_mod_cast ht0) ht_le
  let r₂ : ℚ := x - egyptianSumRat S₁ - egyptianSumRat S₀
  have hr₂_ge : (δ_abs' : ℝ) ≤ (r₂ : ℝ) := by
    have h1 : δ_abs' ≤ r₂ := by dsimp [r₂, target] at hS₀_0 ⊢; linarith
    exact_mod_cast h1
  have hr₂_le : (r₂ : ℝ) ≤ (δ_abs' : ℝ) + (1 : ℝ) / ((K_L : ℝ) + 1) := by
    have h_eq : r₂ = target - egyptianSumRat S₀ + δ_abs' := by dsimp [r₂, target]; ring
    have h1 : r₂ ≤ δ_abs' + (1 : ℚ) / ((K_L + 1 : ℕ) : ℚ) := by
      rw [h_eq]; linarith [hS₀_lt]
    have h2 : (r₂ : ℝ) ≤ ((δ_abs' + (1 : ℚ) / ((K_L + 1 : ℕ) : ℚ) : ℚ) : ℝ) :=
      Rat.cast_le.mpr h1
    push_cast at h2
    exact h2
  have hr₂_sum_bound :
      ∑ q ∈ (Finset.Icc (L + 1) ⌊(n : ℝ) ^ α⌋₊).filter IsPrimePow, (q : ℝ) ^ (-1 - β / 2) ≤
        (r₂ : ℝ) := by
    have hstep_all := claim_absorption_step (ε := β) hβ0 (L := L) (by omega)
      (Q := (Finset.Icc (L + 1) ⌊(n : ℝ) ^ α⌋₊).filter IsPrimePow)
      (fun q hq ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1)
      (B := fun _ ↦ ∅) (fun _ _ ↦ Finset.empty_subset _)
      (fun _ _ ↦ by simp only [Finset.card_empty, Nat.zero_le])
    exact hstep_all.2.trans (hδ_abs'_ge.trans hr₂_ge)
  have hx_ps_α : IsPowersmooth ((n : ℝ) ^ α) x.den := by
    refine ⟨hx_ps.1, fun p k hp hpk ↦ ?_⟩
    have hle := hx_ps.2 p k hp hpk
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have h_half : (n : ℝ) ^ (1 - ε) / 2 ≤ (n : ℝ) ^ (1 - ε) := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (1 - ε) := by positivity
      linarith
    exact hle.trans (h_half.trans (Real.rpow_le_rpow_of_exponent_le hn1 hα_ge))
  have hS₀_ps : ∀ m ∈ S₀, IsPowersmooth ((n : ℝ) ^ α) m := fun m hm ↦ hR_ps m (hS₀_sub hm)
  have hn_α_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ α := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact Real.one_le_rpow hn1 hα0.le
  have hr₂_ps : IsPowersmooth (⌊(n : ℝ) ^ α⌋₊) r₂.den := by
    have hr₂_ps_r : IsPowersmooth ((n : ℝ) ^ α) r₂.den :=
      isPowersmooth_rat_sub
        (isPowersmooth_rat_sub hx_ps_α (isPowersmooth_egyptianSumRat hn_α_ge1 S₁ hS₁_ps))
        (isPowersmooth_egyptianSumRat hn_α_ge1 S₀ hS₀_ps)
    refine ⟨hr₂_ps_r.1, fun p k hp hpk ↦ ?_⟩
    rw [← Nat.cast_pow]
    exact (Nat.cast_le (α := ℝ)).mpr
      (Nat.le_floor (n := p ^ k) (by push_cast; exact hr₂_ps_r.2 p k hp hpk))
  obtain ⟨Q, hQ_sub, B, hB_prop, hr_final⟩ :=
    absorb_primePowers hβ0 hβ1 hL16 hL15 hL_2 hPP_at ⌊(n : ℝ) ^ α⌋₊ r₂
      (by exact_mod_cast ((by positivity : (0 : ℝ) ≤ (2 / β) * (L : ℝ) ^ (-β / 2)).trans
        (hδ_abs'_ge.trans hr₂_ge)))
      hr₂_ps hr₂_sum_bound
  have hr_final_le1 : r₂ - ∑ q ∈ Q, egyptianSumRat ((B q).image (q * ·)) ≤ 1 := by
    have h1 : ((r₂ - ∑ q ∈ Q, egyptianSumRat ((B q).image (q * ·)) : ℚ) : ℝ) ≤ (r₂ : ℝ) := by
      exact_mod_cast hr_final.2.1
    have h2 : (1 : ℝ) / ((K_L : ℝ) + 1) ≤ (1 : ℝ) / L := by
      have hKL_ge_L : L ≤ K_L := by
        have hKL_pos : 0 < K_L := hKL_eq ▸ smoothLcmUpTo_pos L L
        have hL_ps : IsPowersmooth (L : ℝ) L :=
          ⟨by omega, fun p k hp hpk ↦ by exact_mod_cast Nat.le_of_dvd (by omega) hpk⟩
        exact Nat.le_of_dvd hKL_pos (hKL_eq ▸ dvd_smoothLcmUpTo_of_isPowersmooth hL_ps)
      gcongr; exact_mod_cast (by omega : L ≤ K_L + 1)
    have h3 : ((r₂ - ∑ q ∈ Q, egyptianSumRat ((B q).image (q * ·)) : ℚ) : ℝ) ≤
        η * ε / 4 + η * ε / 8 := by linarith [hr₂_le, hδ_abs'_le, h2, hL_inv]
    have h4 : η * ε / 4 + η * ε / 8 ≤ 1 := by nlinarith
    exact_mod_cast h3.trans h4
  obtain ⟨S_rem, hS_rem_sub, hS_rem_ps, hS_rem_sum⟩ :=
    egyptian_of_dvd_smoothLcm (by omega : 1 ≤ L) hr_final.1 hr_final_le1
      (hKL_eq ▸ hr_final.2.2.1)
  let r_final : ℚ := r₂ - ∑ q ∈ Q, egyptianSumRat ((B q).image (q * ·))
  let B_union : Finset ℕ := Q.biUnion fun q ↦ (B q).image (q * ·)
  have hB_disj : Set.PairwiseDisjoint (Q : Set ℕ) fun q ↦ (B q).image (q * ·) := by
    intro q₁ hq₁ q₂ hq₂ hne
    have hm₁ := Finset.mem_filter.mp (hQ_sub hq₁)
    have hm₂ := Finset.mem_filter.mp (hQ_sub hq₂)
    have hdisj := absorptionInterval_image_disjoint hβ0 hβ1 hL16 hL_2
      (Finset.mem_Icc.mp hm₁.1).1 (Finset.mem_Icc.mp hm₂.1).1 hne hm₁.2 hm₂.2
    exact hdisj.mono (Finset.image_mono (q₁ * ·) (hB_prop q₁ hq₁).1)
      (Finset.image_mono (q₂ * ·) (hB_prop q₂ hq₂).1)
  have hB_sum : egyptianSumRat B_union = ∑ q ∈ Q, egyptianSumRat ((B q).image (q * ·)) := by
    simp only [egyptianSumRat_def, B_union]
    exact Finset.sum_biUnion hB_disj
  have hB_bad : B_union ⊆ badSet α β L n := by
    intro m hm
    dsimp [B_union, badSet] at hm ⊢
    rw [Finset.mem_biUnion] at hm ⊢
    rcases hm with ⟨q, hq, hm_img⟩
    exact ⟨q, hQ_sub hq, Finset.image_mono (q * ·) (hB_prop q hq).1 hm_img⟩
  have hB_U : B_union ⊆ U := hB_bad.trans hU_bad
  have hS₀_U : S₀ ⊆ U := fun m hm ↦ by
    have hm1 := Finset.mem_Icc.mp (hR_sub_icc (hS₀_sub hm))
    exact hU_icc (Finset.mem_Icc.mpr ⟨by omega, hm1.2⟩)
  have hS_rem_U : S_rem ⊆ U := fun m hm ↦ by
    have hm1 := Finset.mem_Icc.mp (hS_rem_sub hm)
    exact hU_icc (Finset.mem_Icc.mpr ⟨hm1.1, hm1.2.trans (hKL_eq ▸ hK_le_fl)⟩)
  have h_S₀_B : Disjoint S₀ B_union := by
    rw [Finset.disjoint_left]
    intro m hm₀ hmB
    exact hR_not_bad m (hS₀_sub hm₀) (hB_bad hmB)
  have h_S₀_rem : Disjoint S₀ S_rem := by
    rw [Finset.disjoint_left]
    intro m hm₀ hmR
    have h1 := (Finset.mem_Icc.mp (hR_sub_icc (hS₀_sub hm₀))).1
    have h2 := (Finset.mem_Icc.mp (hS_rem_sub hmR)).2
    omega
  have h_B_rem : Disjoint B_union S_rem := by
    rw [Finset.disjoint_left]
    intro m hmB hmR
    have hm_bad := hB_bad hmB
    dsimp [badSet] at hm_bad
    rw [Finset.mem_biUnion] at hm_bad
    rcases hm_bad with ⟨q, hq, hm_img⟩
    rw [Finset.mem_image] at hm_img
    rcases hm_img with ⟨b, hb, rfl⟩
    have hq_mem := Finset.mem_filter.mp hq
    have hq_gt : L < q := (Finset.mem_Icc.mp hq_mem.1).1
    rcases hq_mem.2 with ⟨p, k, hp, hk, rfl⟩
    have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp
    have hps := hS_rem_ps (p ^ k * b) hmR
    have hle : p ^ k ≤ L := by exact_mod_cast hps.2 p k hp_nat (dvd_mul_right _ _)
    omega
  have h_S₁_rest : Disjoint S₁ (S₀ ∪ B_union ∪ S_rem) := by
    rw [Finset.disjoint_left]
    intro m hm₁ hm_rest
    apply hS₁_not_U m hm₁
    rcases Finset.mem_union.mp hm_rest with h | h
    · rcases Finset.mem_union.mp h with h₀ | hB
      · exact hS₀_U h₀
      · exact hB_U hB
    · exact hS_rem_U h
  let A : Finset ℕ := S₁ ∪ (S₀ ∪ B_union ∪ S_rem)
  refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩
  · refine Finset.union_subset hS₁_sub_n (Finset.union_subset (Finset.union_subset ?_ ?_) ?_)
    · exact fun m hm ↦ hU_sub (hS₀_U hm)
    · exact fun m hm ↦ hU_sub (hB_U hm)
    · exact fun m hm ↦ hU_sub (hS_rem_U hm)
  · rw [egyptianSumRat_def]
    have hsum_A : egyptianSumRat A =
        egyptianSumRat S₁ + egyptianSumRat S₀ + egyptianSumRat B_union + egyptianSumRat S_rem := by
      simp only [egyptianSumRat_def, A]
      rw [Finset.sum_union h_S₁_rest,
        Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h_S₀_rem, h_B_rem⟩),
        Finset.sum_union h_S₀_B]
      ring
    rw [← egyptianSumRat_def, hsum_A, hB_sum, hS_rem_sum]
    dsimp [r_final, r₂]
    ring
  · rw [Finset.union_sdiff_distrib]
    have h1 : S₁ \ U = S₁ := Finset.sdiff_eq_self_iff_disjoint.mpr
      (Finset.disjoint_left.mpr fun m hm ↦ hS₁_not_U m hm)
    have h2 : (S₀ ∪ B_union ∪ S_rem) \ U = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr
      (Finset.union_subset (Finset.union_subset hS₀_U hB_U) hS_rem_U)
    rw [h1, h2, Finset.union_empty]

private lemma card_le_egyptianCountEq_of_ext {n : ℕ} {x : ℚ} (C_S1 : Finset (Finset ℕ))
    (U : Finset ℕ)
    (hex_ext : ∀ S₁ ∈ C_S1,
      ∃ A ∈ (Finset.Icc 1 n).powerset.filter (fun A ↦ egyptianSumRat A = x), A \ U = S₁) :
    C_S1.card ≤ egyptianCountEq n x := by
  classical
  rw [egyptianCountEq_def]
  choose f hf_mem hf_sdiff using hex_ext
  refine Finset.card_le_card_of_injOn (fun S₁ ↦ if h : S₁ ∈ C_S1 then f S₁ h else ∅)
    (fun S₁ hS₁ ↦ by
      have hS₁' : S₁ ∈ C_S1 := hS₁
      change (if h : S₁ ∈ C_S1 then f S₁ h else ∅) ∈ _
      rw [dite_eq_left_of_eq_true (eq_true hS₁')]
      exact hf_mem S₁ hS₁')
    (fun S₁ h₁ S₂ h₂ heq ↦ ?_)
  have h₁' : S₁ ∈ C_S1 := h₁
  have h₂' : S₂ ∈ C_S1 := h₂
  dsimp only at heq
  rw [dite_eq_left_of_eq_true (eq_true h₁'), dite_eq_left_of_eq_true (eq_true h₂')] at heq
  have hs := congrArg (· \ U) heq
  rwa [hf_sdiff S₁ h₁', hf_sdiff S₂ h₂'] at hs

/-- **Theorem 4.1 (`thm:main-count-explicit`)**:
There exists an absolute constant `ξ > 0` such that for any `0 < ε < 1`, assuming
`HomogeneousAPBuildHyp` (`[CFP]`), for all sufficiently large `n` and all `x : ℚ` with
`ε ≤ x ≤ ξ * log n` whose denominator `x.den` is `(n^(1 - ε) / 2)`-powersmooth,
`2 ^ ((c_x - ε) * n) ≤ egyptianCountEq n x`. -/
theorem thm_main_count_explicit (hCFP : HomogeneousAPBuildHyp) :
    ∃ ξ > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ᶠ n : ℕ in atTop, ∀ x : ℚ, ε ≤ (x : ℝ) → (x : ℝ) ≤ ξ * Real.log n →
        IsPowersmooth ((n : ℝ) ^ (1 - ε) / 2) x.den →
        (2 : ℝ) ^ ((limitConst (limitParam x) - ε) * n) ≤ (egyptianCountEq n x : ℝ) := by
  let ξ : ℝ := 1 / (24 * (1 + Real.exp 1))
  refine ⟨ξ, by positivity, fun {ε} hε hε1 ↦ ?_⟩
  classical
  obtain ⟨η, hη0, hη1, h_shift⟩ := limitConst_limitParam_uniform_shift hε hε1
  let δ_pm : ℝ := min (1 / 4) (ε / 16)
  have hδ_pm0 : 0 < δ_pm := by positivity
  have hδ_pm1 : δ_pm ≤ 1 / 4 := min_le_left _ _
  have hδ_pm_eps : δ_pm ≤ ε / 16 := min_le_right _ _
  let α : ℝ := 1 - δ_pm
  let β : ℝ := δ_pm / 2
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα_ge : 1 - ε ≤ α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  have hβ0 : 0 < β := by dsimp [β]; positivity
  have hβ1 : β ≤ 1 / 4 := by dsimp [β]; linarith
  have hαβ_lt : α * (1 + β) < 1 := by
    have : α * (1 + β) = 1 - δ_pm / 2 - δ_pm ^ 2 / 2 := by dsimp [α, β]; ring
    nlinarith [sq_nonneg δ_pm]
  obtain ⟨Q_pp, hQ_pp⟩ := thm_main hCFP (δ := 1 / 3) (ε := β) (by norm_num) hβ0 (by linarith)
  -- Choose `L : ℕ` sufficiently large depending on `ε, η, β, Q_pp`.
  have hL_tend1 : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ0).comp tendsto_natCast_atTop_atTop
  have hL_tend2 : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - β)).comp tendsto_natCast_atTop_atTop
  have hL_tend3 : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ (-β / 2)) atTop (𝓝 0) := by
    have : (fun L : ℕ ↦ (L : ℝ) ^ (-β / 2)) = fun L : ℕ ↦ (L : ℝ) ^ (-(β / 2)) := by
      ext L; ring_nf
    rw [this]
    exact (tendsto_rpow_neg_atTop (by positivity : 0 < β / 2)).comp tendsto_natCast_atTop_atTop
  have hL_ev : ∀ᶠ L : ℕ in atTop,
      16 ≤ L ∧ Q_pp ≤ L ∧ (15 : ℝ) ≤ (L : ℝ) ^ β ∧ (2 : ℝ) * (L : ℝ) ^ β < (L : ℝ) ∧
        (2 / β) * (L : ℝ) ^ (-β / 2) ≤ (η * ε) / 8 ∧ (1 : ℝ) / L ≤ (η * ε) / 8 := by
    have h1 := eventually_ge_atTop (max 16 Q_pp)
    have h2 := hL_tend1.eventually_ge_atTop 15
    have h3 := hL_tend2.eventually_gt_atTop 2
    have h4 : ∀ᶠ L : ℕ in atTop, (2 / β) * (L : ℝ) ^ (-β / 2) ≤ (η * ε) / 8 := by
      rw [Metric.tendsto_atTop] at hL_tend3
      obtain ⟨N0, hN0⟩ := hL_tend3 ((η * ε) / (8 * (2 / β))) (by positivity)
      filter_upwards [eventually_ge_atTop N0, eventually_ge_atTop 1] with L hLN hL1
      have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL1
      have hd := hN0 L hLN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hL_pos.le _)] at hd
      calc
        (2 / β) * (L : ℝ) ^ (-β / 2) ≤ (2 / β) * ((η * ε) / (8 * (2 / β))) :=
            mul_le_mul_of_nonneg_left hd.le (by positivity)
        _ = (η * ε) / 8 := by field_simp [hβ0.ne']
    have h5 : ∀ᶠ L : ℕ in atTop, (1 : ℝ) / L ≤ (η * ε) / 8 := by
      filter_upwards [eventually_ge_atTop (⌈8 / (η * ε)⌉₊ + 1)] with L hL
      have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      rw [one_div, inv_le_comm₀ hL_pos (by positivity), ← one_div, one_div_div]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    filter_upwards [h1, h2, h3, h4, h5] with L hL1 hL2 hL3 hL4 hL5
    refine ⟨le_trans (le_max_left _ _) hL1, le_trans (le_max_right _ _) hL1, hL2, ?_, hL4, hL5⟩
    have hL_pos : (0 : ℝ) < L := by
      have : 16 ≤ L := le_trans (le_max_left _ _) hL1
      exact_mod_cast (by omega : 0 < L)
    calc
      (2 : ℝ) * (L : ℝ) ^ β < (L : ℝ) ^ (1 - β) * (L : ℝ) ^ β := by gcongr
      _ = (L : ℝ) := by rw [← Real.rpow_add hL_pos, sub_add_cancel, Real.rpow_one]
  obtain ⟨L, hL16, hLQ, hL15, hL_2, hL_abs, hL_inv⟩ := hL_ev.exists
  obtain ⟨K_L, hKL_eq⟩ : ∃ K_L : ℕ, K_L = smoothLcmUpTo L L := ⟨_, rfl⟩
  have hKL_pos : 0 < K_L := hKL_eq ▸ smoothLcmUpTo_pos L L
  have hKL_ge_L : L ≤ K_L := by
    have hL_ps : IsPowersmooth (L : ℝ) L :=
      ⟨by omega, fun p k hp hpk ↦ by exact_mod_cast Nat.le_of_dvd (by omega) hpk⟩
    exact Nat.le_of_dvd hKL_pos (hKL_eq ▸ dvd_smoothLcmUpTo_of_isPowersmooth hL_ps)
  -- Pick a rational `δ_abs'` sandwiching `(2 / β) * L ^ (-β / 2) ≤ δ_abs' ≤ η * ε / 4`.
  let M_den : ℕ := ⌈16 / (η * ε)⌉₊ + 1
  let δ_abs' : ℚ := (⌈(η * ε / 8) * (M_den : ℝ)⌉₊ : ℚ) / M_den
  have hM_den_pos : (0 : ℝ) < M_den := by positivity
  have hδ_abs'_ge : (2 / β) * (L : ℝ) ^ (-β / 2) ≤ (δ_abs' : ℝ) := by
    have h1 : (η * ε / 8 : ℝ) ≤ (δ_abs' : ℝ) := by
      dsimp [δ_abs']
      push_cast
      rw [le_div_iff₀ hM_den_pos]
      exact Nat.le_ceil _
    exact hL_abs.trans h1
  have hδ_abs'_le : (δ_abs' : ℝ) ≤ η * ε / 4 := by
    dsimp [δ_abs']
    push_cast
    rw [div_le_iff₀ hM_den_pos]
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (η * ε / 8) * M_den)
    have hM_ge : 16 / (η * ε) ≤ M_den := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h1 : (1 : ℝ) ≤ (η * ε / 16) * M_den := by
      have := mul_le_mul_of_nonneg_left hM_ge (by positivity : 0 ≤ η * ε / 16)
      have heq : (η * ε / 16) * (16 / (η * ε)) = 1 := by field_simp [hη0.ne', hε.ne']
      linarith
    linarith
  -- Combine all `∀ᶠ n in atTop` bounds!
  obtain ⟨N_pm, hN_pm⟩ := lem_powersmooth hδ_pm0 hδ_pm1
  have hev_pm : ∀ᶠ n : ℕ in atTop,
      (((Finset.Icc 1 n).filter (fun m ↦ ¬ IsPowersmooth ((n : ℝ) ^ α) m)).card : ℝ) ≤
        (ε / 8) * n := by
    filter_upwards [eventually_ge_atTop N_pm] with n hn
    have hps := hN_pm n hn
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.Icc 1 n) (IsPowersmooth ((n : ℝ) ^ α))
    rw [Nat.card_Icc] at hsplit
    have hsub1 : (n + 1 - 1 : ℕ) = n := by omega
    rw [hsub1] at hsplit
    have hsplit_r : (n : ℝ) =
        (((Finset.Icc 1 n).filter (IsPowersmooth ((n : ℝ) ^ α))).card : ℝ) +
        (((Finset.Icc 1 n).filter (fun m ↦ ¬ IsPowersmooth ((n : ℝ) ^ α) m)).card : ℝ) := by
      exact_mod_cast hsplit.symm
    have h1 : (((Finset.Icc 1 n).filter (fun m ↦ ¬ IsPowersmooth ((n : ℝ) ^ α) m)).card : ℝ) ≤
        2 * δ_pm * n := by linarith
    have h2 : 2 * δ_pm * n ≤ (ε / 8) * n := by
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [hδ_pm_eps]
    exact h1.trans h2
  have hev_bad_card := badSet_card_o_n hα0 hα1 hβ0 hβ1 hαβ_lt.le L (δ := ε / 16) (by positivity)
  have hev_bad_harm := badSet_harmonic_o_log_n hα0.le hα1.le hβ0.le L
  have hev_bad_sub : ∀ᶠ n : ℕ in atTop, badSet α β L n ⊆ Finset.Icc 1 n :=
    badSet_subset_Icc hβ0 hαβ_lt L
  have hev_alpha_o : ∀ᶠ n : ℕ in atTop, (⌊(n : ℝ) ^ α⌋₊ : ℝ) + K_L ≤ (ε / 16) * n := by
    have hpow_lt : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α - 1)) atTop (𝓝 0) := by
      have : (fun n : ℕ ↦ (n : ℝ) ^ (α - 1)) = fun n : ℕ ↦ (n : ℝ) ^ (-(1 - α)) := by
        ext n; ring_nf
      rw [this]
      exact (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    rw [Metric.tendsto_atTop] at hpow_lt
    obtain ⟨N0, hN0⟩ := hpow_lt (ε / 32) (by positivity)
    filter_upwards [eventually_ge_atTop N0, eventually_ge_atTop (⌈(32 * (K_L : ℝ)) / ε⌉₊ + 1)]
      with n hn0 hnK
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hd := hN0 n hn0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hd
    have h1 : (⌊(n : ℝ) ^ α⌋₊ : ℝ) ≤ (ε / 32) * n := by
      calc
        (⌊(n : ℝ) ^ α⌋₊ : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (by positivity)
        _ = (n : ℝ) ^ (α - 1) * n := by
            conv_rhs => rhs; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; ring_nf
        _ ≤ (ε / 32) * n := mul_le_mul_of_nonneg_right hd.le hn_pos.le
    have h2 : (K_L : ℝ) ≤ (ε / 32) * n := by
      have : (32 * (K_L : ℝ)) / ε ≤ n :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega : ⌈(32 * (K_L : ℝ)) / ε⌉₊ ≤ n))
      rw [div_le_iff₀ hε] at this
      linarith
    linarith
  have hev_harm_large : ∀ᶠ n : ℕ in atTop,
      K_L + 1 ≤ ⌊(n : ℝ) ^ α⌋₊ ∧
      (Real.log ((K_L : ℝ) + 1) + 1) + (1 / 8 : ℝ) * Real.log n + ξ * Real.log n + 1 ≤
        Real.log (((⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1) / ((K_L : ℝ) + 1)) := by
    have htend_log : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have htend_r : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop
    have hcoeff_pos : 0 < α - 1 / 8 - ξ := by
      have hξ_lt : ξ < 1 / 24 := by
        dsimp [ξ]
        have : 1 < 1 + Real.exp 1 := by linarith [Real.exp_pos 1]
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    let C_h : ℝ := 2 * Real.log ((K_L : ℝ) + 1) + 2
    filter_upwards [htend_r.eventually_ge_atTop (K_L + 2),
      htend_log.eventually_ge_atTop (C_h / (α - 1 / 8 - ξ)), eventually_ge_atTop 2]
      with n hn_r hn_log hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hKL1_pos : (0 : ℝ) < (K_L : ℝ) + 1 := by positivity
    have hfl_ge : K_L + 1 ≤ ⌊(n : ℝ) ^ α⌋₊ := by
      have h_kl2 : ((K_L + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ α := by push_cast; linarith
      exact Nat.le_floor h_kl2
    refine ⟨hfl_ge, ?_⟩
    have hna_le : (n : ℝ) ^ α ≤ (⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hlog_div : Real.log (((⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1) / ((K_L : ℝ) + 1)) ≥
        α * Real.log n - Real.log ((K_L : ℝ) + 1) := by
      rw [Real.log_div (by positivity) hKL1_pos.ne']
      have h1 : α * Real.log n ≤ Real.log ((⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1) := by
        rw [← Real.log_rpow hn_pos α]
        exact Real.log_le_log (by positivity) hna_le
      linarith
    have hlog_ineq : C_h ≤ (α - 1 / 8 - ξ) * Real.log n := by
      have := mul_le_mul_of_nonneg_left hn_log hcoeff_pos.le
      have heq : (α - 1 / 8 - ξ) * (C_h / (α - 1 / 8 - ξ)) = C_h :=
        mul_div_cancel₀ _ hcoeff_pos.ne'
      linarith
    dsimp [C_h] at hlog_ineq
    linarith
  have hev_riem :
      ∀ᶠ n : ℕ in atTop, 2 / ((n : ℝ) ^ (-(1 / 24 : ℝ)) * Real.exp 1 * n) ≤ (η * ε) / 8 := by
    have hpow : Tendsto (fun n : ℕ ↦ 2 / (Real.exp 1 * (n : ℝ) ^ (23 / 24 : ℝ))) atTop (𝓝 0) := by
      have : (fun n : ℕ ↦ 2 / (Real.exp 1 * (n : ℝ) ^ (23 / 24 : ℝ))) =
          fun n : ℕ ↦ (2 / Real.exp 1) * (n : ℝ) ^ (-(23 / 24 : ℝ)) := by
        ext n; rw [Real.rpow_neg (Nat.cast_nonneg n)]; ring
      rw [this]
      exact (tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num)).comp
        tendsto_natCast_atTop_atTop)).trans (by norm_num)
    rw [Metric.tendsto_atTop] at hpow
    obtain ⟨N0, hN0⟩ := hpow ((η * ε) / 8) (by positivity)
    filter_upwards [eventually_ge_atTop N0, eventually_ge_atTop 1] with n hn0 hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hd := hN0 n hn0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    have heq :
        (n : ℝ) ^ (-(1 / 24 : ℝ)) * Real.exp 1 * n = Real.exp 1 * (n : ℝ) ^ (23 / 24 : ℝ) := by
      calc
        (n : ℝ) ^ (-(1 / 24 : ℝ)) * Real.exp 1 * n
          = Real.exp 1 * ((n : ℝ) ^ (-(1 / 24 : ℝ)) * (n : ℝ) ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
        _ = Real.exp 1 * (n : ℝ) ^ (23 / 24 : ℝ) := by
              rw [← Real.rpow_add hn_pos]; ring_nf
    rw [heq]
    exact hd.le
  have hev_ent := lem_main_ent_lower_range (c_max := limitParam ((1 - η) * ε))
    (limitParam_pos (by positivity)) (by positivity : 0 < ε / 4)
  filter_upwards [hev_pm, hev_bad_card, hev_bad_harm, hev_bad_sub, hev_alpha_o,
    hev_harm_large, hev_riem, hev_ent, eventually_ge_atTop 2] with
    n hn_pm hn_bad_c hn_bad_h hn_bad_sub hn_ao ⟨hn_fl, hn_harm⟩ hn_riem hn_ent hn2
  intro x hx_ge hx_le hx_ps
  let lam : ℝ := limitParam ((1 - η) * (x : ℝ))
  have h1η_pos : 0 < 1 - η := by linarith
  have hx_pos : (0 : ℝ) < x := by linarith
  have hlam_pos : 0 < lam := limitParam_pos (mul_pos h1η_pos hx_pos)
  have hlam_le_max : lam ≤ limitParam ((1 - η) * ε) := by
    rcases eq_or_lt_of_le hx_ge with heq | hlt
    · simp only [lam, ← heq, le_rfl]
    · exact (limitParam_strictAntiOn (Set.mem_Ioi.mpr (by positivity))
        (Set.mem_Ioi.mpr (by positivity)) (mul_lt_mul_of_pos_left hlt h1η_pos)).le
  have hlam_ge_min : (n : ℝ) ^ (-(1 / 24 : ℝ)) ≤ lam := by
    by_cases hlam1 : 1 ≤ lam
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hle1 : (n : ℝ) ^ (-(1 / 24 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
      exact hle1.trans hlam1
    · push Not at hlam1
      have hlog_inv := limitMean_ge_log_inv hlam_pos hlam1
      rw [limitMean_limitParam (mul_pos h1η_pos hx_pos)] at hlog_inv
      have h_le_log :
          Real.log (1 / lam) / (1 + Real.exp 1) ≤ Real.log n / (24 * (1 + Real.exp 1)) := by
        calc
          Real.log (1 / lam) / (1 + Real.exp 1) ≤ (1 - η) * (x : ℝ) := hlog_inv
          _ ≤ 1 * (x : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hx_pos.le
          _ = (x : ℝ) := one_mul _
          _ ≤ ξ * Real.log n := hx_le
          _ = Real.log n / (24 * (1 + Real.exp 1)) := by dsimp [ξ]; ring
      have h1exp : (0 : ℝ) < 1 + Real.exp 1 := by positivity
      have hlog_le : Real.log (1 / lam) ≤ (1 / 24 : ℝ) * Real.log n := by
        have h2 : Real.log (1 / lam) * (24 * (1 + Real.exp 1)) ≤
            Real.log n * (1 + Real.exp 1) :=
          (div_le_div_iff₀ h1exp (by positivity)).mp h_le_log
        nlinarith [h1exp]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rw [← Real.log_rpow hn_pos (1 / 24)] at hlog_le
      have hinv_le : 1 / lam ≤ (n : ℝ) ^ (1 / 24 : ℝ) :=
        (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
      rw [div_le_iff₀ hlam_pos] at hinv_le
      have hpos : (0 : ℝ) < (n : ℝ) ^ (1 / 24 : ℝ) := by positivity
      rw [Real.rpow_neg hn_pos.le, ← one_div, div_le_iff₀ hpos]
      linarith
  let U : Finset ℕ :=
    ((Finset.Icc 1 n).filter fun m ↦ ¬ IsPowersmooth ((n : ℝ) ^ α) m) ∪
      badSet α β L n ∪ Finset.Icc 1 ⌊(n : ℝ) ^ α⌋₊
  have hU_sub : U ⊆ Finset.Icc 1 n := by
    refine Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) hn_bad_sub) ?_
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    have hfl_le : ⌊(n : ℝ) ^ α⌋₊ ≤ n := by
      have h1 : (⌊(n : ℝ) ^ α⌋₊ : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (by positivity)
      have h2 : (n : ℝ) ^ α ≤ n := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        calc
          (n : ℝ) ^ α ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hα1.le
          _ = n := Real.rpow_one _
      exact_mod_cast h1.trans h2
    exact ⟨hm.1, hm.2.trans hfl_le⟩
  have hU_card : (U.card : ℝ) ≤ (ε / 4) * n := by
    have h1 : U.card ≤ ((Finset.Icc 1 n).filter fun m ↦ ¬ IsPowersmooth ((n : ℝ) ^ α) m).card +
        (badSet α β L n).card + (Finset.Icc 1 ⌊(n : ℝ) ^ α⌋₊).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h2 : ((Finset.Icc 1 ⌊(n : ℝ) ^ α⌋₊).card : ℝ) = (⌊(n : ℝ) ^ α⌋₊ : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : ⌊(n : ℝ) ^ α⌋₊ + 1 - 1 = ⌊(n : ℝ) ^ α⌋₊)
    have hKL_nn : (0 : ℝ) ≤ K_L := Nat.cast_nonneg _
    have hU_r : (U.card : ℝ) ≤
        (((Finset.Icc 1 n).filter fun m ↦ ¬ IsPowersmooth ((n : ℝ) ^ α) m).card : ℝ) +
          ((badSet α β L n).card : ℝ) + ((Finset.Icc 1 ⌊(n : ℝ) ^ α⌋₊).card : ℝ) := by
      exact_mod_cast h1
    linarith [hn_pm, hn_bad_c, hn_ao, h2, hKL_nn]
  have h_ent := hn_ent lam hlam_ge_min hlam_le_max U hU_sub
  let C_S1 : Finset (Finset ℕ) := (Finset.Icc 1 n \ U).powerset.filter fun S₁ ↦
    egyptianSum S₁ ≤ ∑ m ∈ Finset.Icc 1 n, optProb lam m n / m
  -- Show every `S₁ ∈ C_S1` extends injectively to `A ∈ Icc 1 n` with `egyptianSumRat A = x`.
  let R : Finset ℕ := Finset.Icc (K_L + 1) ⌊(n : ℝ) ^ α⌋₊ \ badSet α β L n
  have hR_sub : R ⊆ Finset.Icc (K_L + 1) n := fun m hm ↦ by
    have hm1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hm).1
    have hm2 := hU_sub (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hm1.2⟩))
    exact Finset.mem_Icc.mpr ⟨hm1.1, (Finset.mem_Icc.mp hm2).2⟩
  have hR_harm : (x : ℝ) ≤ (egyptianSumRat R : ℝ) := by
    have h_icc_harm := harmonic_Icc_ge_log (by omega : 1 ≤ K_L + 1) hn_fl
    have h_sub_union : Finset.Icc (K_L + 1) ⌊(n : ℝ) ^ α⌋₊ ⊆ R ∪ badSet α β L n := by
      intro m hm
      by_cases hmb : m ∈ badSet α β L n
      · exact Finset.mem_union_right _ hmb
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hm, hmb⟩)
    have h_sum_le : ∑ m ∈ Finset.Icc (K_L + 1) ⌊(n : ℝ) ^ α⌋₊, (1 : ℝ) / m ≤
        (∑ m ∈ R, (1 : ℝ) / m) + ∑ m ∈ badSet α β L n, (1 : ℝ) / m := by
      have h1 : ∑ m ∈ Finset.Icc (K_L + 1) ⌊(n : ℝ) ^ α⌋₊, (1 : ℝ) / m ≤
          ∑ m ∈ R ∪ badSet α β L n, (1 : ℝ) / m :=
        Finset.sum_le_sum_of_subset_of_nonneg h_sub_union fun _ _ _ ↦ by positivity
      have hsd : ∑ m ∈ (R ∪ badSet α β L n) \ R, (1 : ℝ) / m + ∑ m ∈ R, (1 : ℝ) / m =
          ∑ m ∈ R ∪ badSet α β L n, (1 : ℝ) / m := by
        rw [Finset.sum_sdiff Finset.subset_union_left]
      have hsub_b : (R ∪ badSet α β L n) \ R ⊆ badSet α β L n := fun m hm ↦ by
        rw [Finset.mem_sdiff, Finset.mem_union] at hm; exact hm.1.resolve_left hm.2
      have hle_b : ∑ m ∈ (R ∪ badSet α β L n) \ R, (1 : ℝ) / m ≤
          ∑ m ∈ badSet α β L n, (1 : ℝ) / m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_b fun _ _ _ ↦ by positivity
      linarith
    have hR_eq : (egyptianSumRat R : ℝ) = ∑ m ∈ R, (1 : ℝ) / m := by
      rw [← egyptianSum_eq_cast_egyptianSumRat, egyptianSum_def]
    have h_icc_harm' : Real.log (((⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1) / ((K_L : ℝ) + 1)) ≤
        ∑ m ∈ Finset.Icc (K_L + 1) ⌊(n : ℝ) ^ α⌋₊, (1 : ℝ) / m := by
      have hK : ((K_L + 1 : ℕ) : ℝ) = (K_L : ℝ) + 1 := by push_cast; rfl
      rwa [← hK]
    have hlog_nn : 0 ≤ Real.log ((K_L : ℝ) + 1) + 1 :=
      add_nonneg (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg K_L))) zero_le_one
    have h_sum_R : Real.log (((⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1) / ((K_L : ℝ) + 1)) ≤
        ∑ m ∈ R, (1 : ℝ) / m + (1 / 8 : ℝ) * Real.log n :=
      h_icc_harm'.trans (h_sum_le.trans (add_le_add le_rfl hn_bad_h))
    have h_sub : (1 / 8 : ℝ) * Real.log n + ξ * Real.log n ≤
        (Real.log ((K_L : ℝ) + 1) + 1) + (1 / 8 : ℝ) * Real.log n + ξ * Real.log n + 1 := by
      calc
        (1 / 8 : ℝ) * Real.log n + ξ * Real.log n
          ≤ (Real.log ((K_L : ℝ) + 1) + 1) + ((1 / 8 : ℝ) * Real.log n + ξ * Real.log n) :=
              le_add_of_nonneg_left hlog_nn
        _ = (Real.log ((K_L : ℝ) + 1) + 1) + (1 / 8 : ℝ) * Real.log n + ξ * Real.log n :=
              (add_assoc _ _ _).symm
        _ ≤ (Real.log ((K_L : ℝ) + 1) + 1) + (1 / 8 : ℝ) * Real.log n + ξ * Real.log n + 1 :=
              le_add_of_nonneg_right zero_le_one
    have h_fin : (x : ℝ) + (1 / 8 : ℝ) * Real.log n ≤
        ∑ m ∈ R, (1 : ℝ) / m + (1 / 8 : ℝ) * Real.log n := by
      calc
        (x : ℝ) + (1 / 8 : ℝ) * Real.log n
          ≤ ξ * Real.log n + (1 / 8 : ℝ) * Real.log n := add_le_add hx_le le_rfl
        _ = (1 / 8 : ℝ) * Real.log n + ξ * Real.log n := add_comm _ _
        _ ≤ (Real.log ((K_L : ℝ) + 1) + 1) + (1 / 8 : ℝ) * Real.log n + ξ * Real.log n + 1 := h_sub
        _ ≤ Real.log (((⌊(n : ℝ) ^ α⌋₊ : ℝ) + 1) / ((K_L : ℝ) + 1)) := hn_harm
        _ ≤ ∑ m ∈ R, (1 : ℝ) / m + (1 / 8 : ℝ) * Real.log n := h_sum_R
    rw [hR_eq]
    exact le_of_add_le_add_right h_fin
  have hU_ps : ∀ m ∈ Finset.Icc 1 n, m ∉ U → IsPowersmooth ((n : ℝ) ^ α) m := fun m hm_n hm_U ↦ by
    by_contra hnot
    exact hm_U (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hm_n, hnot⟩)))
  have hU_bad : badSet α β L n ⊆ U := fun m hm ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ hm)
  have hU_icc : Finset.Icc 1 ⌊(n : ℝ) ^ α⌋₊ ⊆ U := fun m hm ↦
    Finset.mem_union_right _ hm
  have hK_le_fl : K_L ≤ ⌊(n : ℝ) ^ α⌋₊ := by omega
  have hex_ext : ∀ S₁ ∈ C_S1, ∃ A ∈ (Finset.Icc 1 n).powerset.filter (fun A ↦ egyptianSumRat A = x),
      A \ U = S₁ := by
    intro S₁ hS₁
    rw [Finset.mem_filter, Finset.mem_powerset] at hS₁
    have hPP_at : ∀ q : ℕ, L < q → IsPrimePow q →
        ∀ I : Finset ℕ, I ⊆ Finset.Icc ⌈(q : ℝ) ^ β⌉₊ ⌊2 * (q : ℝ) ^ β⌋₊ →
          (∀ i ∈ I, Nat.Coprime i q) → (1 / 3 : ℝ) * (q : ℝ) ^ β ≤ (I.card : ℝ) →
          ∀ r : ZMod q, ∃ B ⊆ I, B.card ≤ ⌊(q : ℝ) ^ (β / 2)⌋₊ ∧
            ∑ b ∈ B, ((b : ZMod q)⁻¹) = r :=
      fun q hq hpp I hI hcop hcard r ↦ hQ_pp q (le_trans hLQ hq.le) hpp I hI hcop hcard r
    exact thm_main_count_explicit_ext (U := U) (R := R) (S₁ := S₁)
      hβ0 hβ1 hα0 hα_ge hη0 hη1 hε hε1 hL16 hLQ hL15 hL_2 hL_inv
      hKL_eq hPP_at hδ_abs'_ge hδ_abs'_le hn2 hlam_pos hlam_ge_min
      (limitMean_limitParam (mul_pos h1η_pos hx_pos)) hn_riem hx_ge hx_ps hU_sub
      hU_ps hU_bad hU_icc Finset.sdiff_subset (fun m hm ↦ (Finset.mem_sdiff.mp hm).2)
      hR_sub hR_harm hK_le_fl hS₁.1 hS₁.2
  -- By injectivity of `S₁ ↦ A` (since `A \ U = S₁`), `C_S1.card ≤ egyptianCountEq n x`!
  have hcard_le : C_S1.card ≤ egyptianCountEq n x :=
    card_le_egyptianCountEq_of_ext C_S1 U hex_ext
  have hcard_r : (C_S1.card : ℝ) ≤ (egyptianCountEq n x : ℝ) := by exact_mod_cast hcard_le
  have h_exp_le : (2 : ℝ) ^ ((limitConst (limitParam x) - ε) * n) ≤
      (2 : ℝ) ^ (optEnt lam n - U.card - (ε / 4) * n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hopt := limitConst_optEnt_le hlam_pos (by omega : 1 ≤ n)
    have hsh : limitConst (limitParam x) - ε / 4 ≤ limitConst lam := h_shift (x : ℝ) hx_ge
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (limitConst (limitParam x) - ε / 4) * n ≤ limitConst lam * n :=
      mul_le_mul_of_nonneg_right hsh hn_nn
    have h2 : (1 : ℝ) ≤ (ε / 4) * n := by
      have hKL_le : (K_L : ℝ) ≤ (ε / 16) * n := by
        linarith [hn_ao, (Nat.cast_nonneg ⌊(n : ℝ) ^ α⌋₊ : (0 : ℝ) ≤ ⌊(n : ℝ) ^ α⌋₊)]
      have hKL1 : (1 : ℝ) ≤ K_L := by exact_mod_cast hKL_pos
      linarith
    have h3 : (limitConst (limitParam x) - ε) * n =
        (limitConst (limitParam x) - ε / 4) * n - (ε / 4) * n - (ε / 4) * n - (ε / 4) * n := by
      ring
    linarith [hopt, h1, h2, hU_card, h3]
  exact h_exp_le.trans (h_ent.trans hcard_r)

/-- **Theorem 1.1 (`thm:main-count`)**:
Assuming `HomogeneousAPBuildHyp` (`[CFP]`), for every `x > 0` there is a unique `λ > 0` with
`limitMean λ = x`, `c_x = limitConst λ` is strictly increasing on `(0, ∞)` with `0 < c_x < 1`,
`c_x → 0` as `x → 0⁺`, `c_x → 1` as `x → ∞`, `egyptianCountEq n 0 = 1`, and for every `x : ℚ`
with `x > 0` and `ε > 0`, `2 ^ ((c_x - ε) * n) ≤ egyptianCountEq n x ≤ 2 ^ ((c_x + ε) * n)` for all
sufficiently large `n`. -/
theorem thm_main_count (hCFP : HomogeneousAPBuildHyp) :
    (∀ {x : ℝ}, 0 < x → ∃! lam : ℝ, 0 < lam ∧ limitMean lam = x) ∧
    (∀ {x : ℝ}, 0 < x → 0 < limitConst (limitParam x) ∧ limitConst (limitParam x) < 1) ∧
    StrictMonoOn (fun x ↦ limitConst (limitParam x)) (Set.Ioi 0) ∧
    Tendsto (fun x ↦ limitConst (limitParam x)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x ↦ limitConst (limitParam x)) atTop (𝓝 1) ∧
    (∀ n : ℕ, egyptianCountEq n 0 = 1) ∧
    (∀ {x : ℚ} {ε : ℝ}, 0 < x → 0 < ε → ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((limitConst (limitParam x) - ε) * n) ≤ (egyptianCountEq n x : ℝ) ∧
        (egyptianCountEq n x : ℝ) ≤ (2 : ℝ) ^ ((limitConst (limitParam x) + ε) * n)) := by
  have hup := thm_main_count_upper
  refine ⟨hup.1, hup.2.1, hup.2.2.1, hup.2.2.2.1, hup.2.2.2.2.1, hup.2.2.2.2.2.1,
    fun {x ε} hx hε ↦ ?_⟩
  obtain ⟨ξ, hξ_pos, hexp⟩ := thm_main_count_explicit hCFP
  let ε' : ℝ := min (1 / 2) (min ε ((x : ℝ) / 2))
  have hε'_pos : 0 < ε' := by positivity
  have hε'_lt1 : ε' < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε'_le_eps : ε' ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hε'_le_x : ε' ≤ (x : ℝ) := by
    have h1 : ε' ≤ (x : ℝ) / 2 :=
      (min_le_right (1 / 2 : ℝ) (min ε ((x : ℝ) / 2))).trans (min_le_right ε ((x : ℝ) / 2))
    linarith
  have hev_log : ∀ᶠ n : ℕ in atTop, (x : ℝ) ≤ ξ * Real.log n := by
    have htend : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually_ge_atTop ((x : ℝ) / ξ)] with n hn
    have := mul_le_mul_of_nonneg_left hn hξ_pos.le
    have heq : ξ * ((x : ℝ) / ξ) = (x : ℝ) := by field_simp [hξ_pos.ne']
    linarith
  have hev_ps : ∀ᶠ n : ℕ in atTop, IsPowersmooth ((n : ℝ) ^ (1 - ε') / 2) x.den := by
    have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε')) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually_ge_atTop (2 * (x.den : ℝ))] with n hn
    refine ⟨x.den_pos, fun p k hp hpk ↦ ?_⟩
    have hle : (p ^ k : ℝ) ≤ x.den := by exact_mod_cast Nat.le_of_dvd x.den_pos hpk
    have hdiv : (x.den : ℝ) ≤ (n : ℝ) ^ (1 - ε') / 2 := by linarith
    exact hle.trans hdiv
  filter_upwards [hexp hε'_pos hε'_lt1, hup.2.2.2.2.2.2 hx hε, hev_log, hev_ps] with
    n h_lo h_hi h_log h_ps
  refine ⟨?_, h_hi⟩
  have h1 := h_lo x hε'_le_x h_log h_ps
  have h2 : (2 : ℝ) ^ ((limitConst (limitParam x) - ε) * n) ≤
      (2 : ℝ) ^ ((limitConst (limitParam x) - ε') * n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [hε'_le_eps]
  exact h2.trans h1

end Papers.arxiv_2404_16016
