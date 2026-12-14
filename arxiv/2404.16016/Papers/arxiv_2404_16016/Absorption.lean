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
public import Papers.arxiv_2404_16016.ModularInverses

import PaperLib.NumberTheory.PrimeCounting.ChebyshevMertens.AsymptoticBounds
import PaperLib.NumberTheory.SmoothNumbers.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absorption and Main Counting Theorem (Sections 1 & 4)

Formalization of Sections 1 and 4 of `arXiv:2404.16016v2`:

* `lem_powersmooth`: for `0 < δ ≤ 1 / 4` and `n` sufficiently large, at least `(1 - 2 δ) n`
  positive integers `≤ n` are `n^(1 - δ)`-powersmooth (Lemma 5), proved from `PaperLib`'s
  Dickman smooth-number asymptotic and Chebyshev prime-counting bound.
* `CrootShortIntervalHyp`: Croot's short-interval unit fraction theorem (`[C01]`).
* `claim_absorption_step`: geometric/integral tail bound (`eq:xfx0`) for the prime-power
  absorption steps.
* `egyptianCountEq_zero`, `thm_main_count_upper`: Theorem 1.1 (`thm:main-count`) limiting-rate
  properties (`c_0 = 0`, `0 < c_x < 1`, strict monotonicity, `c_x → 0`, `c_x → 1`) and upper
  asymptotic bound.
-/

public section

open Filter Finset Real
open scoped BigOperators Topology

namespace Papers.arxiv_2404_16016

open Classical in
/-- **Lemma 5 (`lem:powersmooth`)**: for `0 < δ ≤ 1 / 4` and `n` sufficiently large in terms of
`δ`, at least `(1 - 2 δ) n` positive integers in `[1, n]` are `n^(1 - δ)`-powersmooth. -/
theorem lem_powersmooth {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 - 2 * δ) * n ≤
        (((Finset.Icc 1 n).filter (IsPowersmooth ((n : ℝ) ^ (1 - δ)))).card : ℝ) := by
  let u : ℝ := (1 - δ)⁻¹
  have hu1 : 1 ≤ u := by
    rw [one_le_inv₀ (by linarith)]
    linarith
  have hu_sub : u - 1 ≤ (4 / 3 : ℝ) * δ := by
    have h1d : (3 / 4 : ℝ) ≤ 1 - δ := by linarith
    have heq : u - 1 = δ / (1 - δ) := by
      dsimp only [u]
      have hne : 1 - δ ≠ 0 := by linarith
      field_simp
      ring
    rw [heq]
    calc
      δ / (1 - δ) ≤ δ / (3 / 4) := div_le_div_of_nonneg_left hδ0.le (by norm_num) h1d
      _ = (4 / 3 : ℝ) * δ := by ring
  have hrho_lb : 1 - (4 / 3 : ℝ) * δ ≤ dickmanRho u := by
    have h1 := abs_dickmanRho_sub_le u 1
    rw [dickmanRho_one] at h1
    have hle : dickmanRho u - 1 ≥ -(u - 1) := by
      have habs := abs_sub_le_iff.mp h1
      linarith [habs.1, abs_of_nonneg (sub_nonneg.mpr hu1)]
    linarith
  have hsmooth_lim := Nat.tendsto_card_filter_smoothNumbers_div_atTop hu1
  have hdiff_pos : 0 < (1 / 6 : ℝ) * δ := by positivity
  obtain ⟨N₁, hN₁⟩ := ((hsmooth_lim.comp tendsto_natCast_atTop_atTop).eventually
    (lt_mem_nhds (by linarith : 1 - (3 / 2 : ℝ) * δ < dickmanRho u))).exists_forall_of_atTop
  obtain ⟨_a, _ha, b, hb, hcheb⟩ :=
    PaperLib.NumberTheory.PrimeCounting.ChebyshevMertens.primeCounting_twoSidedBounds
  have hlog_lim : Tendsto (fun n : ℕ ↦ b / Real.log ((n : ℝ) ^ (1 - δ))) Filter.atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - δ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < 1 - δ)).comp tendsto_natCast_atTop_atTop
    have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) ^ (1 - δ))) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp hpow
    simpa using tendsto_const_nhds.div_atTop hlog
  obtain ⟨N₂, hN₂⟩ :=
    (hlog_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2))).exists_forall_of_atTop
  have hpow_ge2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - δ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - δ)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₃, hN₃⟩ :=
    (hpow_ge2.eventually (Filter.eventually_ge_atTop (2 : ℝ))).exists_forall_of_atTop
  refine ⟨max (max N₁ N₂) (max N₃ 2), fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_ge2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let t : ℝ := (n : ℝ) ^ (1 - δ)
  have ht2 : 2 ≤ t := hN₃ n hn3
  have ht_pos : 0 < t := by linarith
  have hsm := hN₁ n hn1
  dsimp only [Function.comp_def] at hsm
  rw [Nat.floor_natCast, one_div, inv_inv] at hsm
  have hsm_mul : (1 - (3 / 2 : ℝ) * δ) * n ≤
      (((Finset.Icc 1 n).filter (· ∈ Nat.smoothNumbers (⌊t⌋₊ + 1))).card : ℝ) := by
    have := mul_le_mul_of_nonneg_right hsm.le hn_pos.le
    rwa [div_mul_cancel₀ _ hn_pos.ne'] at this
  -- Every `m ∈ Icc 1 n` that is `t`-smooth but not `t`-powersmooth has a prime `p ≤ ⌊t⌋₊`
  -- such that `p ^ k ∣ m` with `p ^ k > t` (for the minimal `k` with `p ^ k > t`).
  let primes : Finset ℕ := (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime
  have hprimes_card : (primes.card : ℝ) ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
    have hsub : primes ⊆ (Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hp.2⟩
    have hle := Finset.card_le_card hsub
    rw [← Nat.count_eq_card_filter_range, ← Nat.primeCounting', ← Nat.primeCounting] at hle
    exact_mod_cast hle
  -- Bound the set of exceptional smooth numbers by `⋃_{p ∈ primes} {m ∈ Icc 1 n | p ^ k(p) ∣ m}`.
  let exc : Finset ℕ :=
    (Finset.Icc 1 n).filter fun m ↦
      m ∈ Nat.smoothNumbers (⌊t⌋₊ + 1) ∧ ¬ IsPowersmooth t m
  have hexc_sub : exc ⊆ primes.biUnion fun p ↦
      (Finset.Icc 1 n).filter fun m ↦ ∃ k : ℕ, p ^ k ∣ m ∧ t < (p ^ k : ℝ) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨hm_icc, hm_sm, hm_not⟩
    rw [isPowersmooth_iff] at hm_not
    push Not at hm_not
    obtain ⟨p, k, hp, hdvd, hpk⟩ := hm_not (by omega)
    have hp_le : p ≤ ⌊t⌋₊ := by
      have hp_mem : p ∈ m.primeFactorsList := Nat.mem_primeFactors_iff_mem_primeFactorsList.mp
        (Nat.mem_primeFactors.mpr ⟨hp,
          dvd_trans (dvd_pow_self p (by
            rintro rfl
            simp only [pow_zero] at hpk
            linarith)) hdvd, by omega⟩)
      have hp_lt := Nat.mem_smoothNumbers.mp hm_sm |>.2 p hp_mem
      omega
    refine Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hp_le⟩, hp⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hm_icc, k, hdvd, hpk⟩
  have hfiber_le : ∀ p ∈ primes,
      (((Finset.Icc 1 n).filter fun m ↦ ∃ k : ℕ, p ^ k ∣ m ∧ t < (p ^ k : ℝ)).card : ℝ) ≤
        (n : ℝ) / t := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨_, hp_prime⟩
    have hex : ∃ k : ℕ, t < (p ^ k : ℝ) := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt t (by exact_mod_cast hp_prime.one_lt : (1 : ℝ) < p)
      exact ⟨k, hk⟩
    classical
    let k₀ := Nat.find hex
    have hk₀_gt : t < (p ^ k₀ : ℝ) := Nat.find_spec hex
    have hk₀_pos : 0 < p ^ k₀ := pow_pos hp_prime.pos k₀
    have hsub_mult : ((Finset.Icc 1 n).filter fun m ↦ ∃ k : ℕ, p ^ k ∣ m ∧ t < (p ^ k : ℝ)) ⊆
        (Finset.Icc 1 (n / p ^ k₀)).image (p ^ k₀ * ·) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm with ⟨hm_icc, k, hdvd, hpk⟩
      have hk_ge : k₀ ≤ k := Nat.find_min' hex hpk
      have hk₀_dvd : p ^ k₀ ∣ m := dvd_trans (pow_dvd_pow p hk_ge) hdvd
      rcases hk₀_dvd with ⟨q, rfl⟩
      refine Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hq0
        have : q = 0 := by omega
        subst this
        simp at hm_icc
      · exact Nat.le_div_iff_mul_le hk₀_pos |>.mpr (by rw [mul_comm]; exact hm_icc.2)
    have hcard_le : ((Finset.Icc 1 n).filter fun m ↦ ∃ k : ℕ, p ^ k ∣ m ∧ t < (p ^ k : ℝ)).card ≤
        n / p ^ k₀ := by
      calc
        ((Finset.Icc 1 n).filter fun m ↦ ∃ k : ℕ, p ^ k ∣ m ∧ t < (p ^ k : ℝ)).card
          ≤ ((Finset.Icc 1 (n / p ^ k₀)).image (p ^ k₀ * ·)).card := Finset.card_le_card hsub_mult
        _ ≤ (Finset.Icc 1 (n / p ^ k₀)).card := Finset.card_image_le
        _ = n / p ^ k₀ := by simp
    calc
      (((Finset.Icc 1 n).filter fun m ↦ ∃ k : ℕ, p ^ k ∣ m ∧ t < (p ^ k : ℝ)).card : ℝ)
        ≤ (n / p ^ k₀ : ℕ) := by exact_mod_cast hcard_le
      _ ≤ (n : ℝ) / (p ^ k₀ : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hk₀_pos)]
          exact_mod_cast Nat.div_mul_le_self n (p ^ k₀)
      _ ≤ (n : ℝ) / t := by
          gcongr
  have hexc_card : (exc.card : ℝ) ≤ (primes.card : ℝ) * ((n : ℝ) / t) := by
    calc
      (exc.card : ℝ)
        ≤ ((primes.biUnion fun p ↦
            (Finset.Icc 1 n).filter fun m ↦ ∃ k : ℕ, p ^ k ∣ m ∧ t < (p ^ k : ℝ)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hexc_sub
      _ ≤ ∑ p ∈ primes,
            (((Finset.Icc 1 n).filter fun m ↦ ∃ k : ℕ, p ^ k ∣ m ∧ t < (p ^ k : ℝ)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ primes, ((n : ℝ) / t) := Finset.sum_le_sum hfiber_le
      _ = (primes.card : ℝ) * ((n : ℝ) / t) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcheb_t := (hcheb t ht2).2
  have hexc_small : (exc.card : ℝ) ≤ (δ / 2) * n := by
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have hbn := hN₂ n hn2
    have h1 : (primes.card : ℝ) * ((n : ℝ) / t) ≤ (b * t / Real.log t) * ((n : ℝ) / t) := by
      gcongr
      exact hprimes_card.trans hcheb_t
    have h2 : (b * t / Real.log t) * ((n : ℝ) / t) = (b / Real.log t) * n := by
      field_simp [ht_pos.ne']
    have h3 : (b / Real.log t) * n ≤ (δ / 2) * n :=
      mul_le_mul_of_nonneg_right hbn.le hn_pos.le
    exact hexc_card.trans (h1.trans (h2 ▸ h3))
  have hps_sub : (Finset.Icc 1 n).filter (· ∈ Nat.smoothNumbers (⌊t⌋₊ + 1)) ⊆
      ((Finset.Icc 1 n).filter (IsPowersmooth t)) ∪ exc := by
    intro m hm
    rw [Finset.mem_filter] at hm
    by_cases hps : IsPowersmooth t m
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm.1, hps⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm.1, hm.2, hps⟩)
  have hcard_union :
      (((Finset.Icc 1 n).filter (· ∈ Nat.smoothNumbers (⌊t⌋₊ + 1))).card : ℝ) ≤
        (((Finset.Icc 1 n).filter (IsPowersmooth t)).card : ℝ) + (exc.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hps_sub).trans (Finset.card_union_le _ _)
  linarith

/-- **Croot's theorem (`[C01]`)**: for any `η > 0`, for all sufficiently large `t`,
every interval `[t, (Real.exp 1 + η) * t]` contains a finite subset of integers whose
reciprocals sum to `1`. -/
def CrootShortIntervalHyp : Prop :=
  ∀ η > (0 : ℝ), ∃ T : ℝ, ∀ t ≥ T,
    ∃ S : Finset ℕ, (∀ m ∈ S, t ≤ (m : ℝ) ∧ (m : ℝ) ≤ (Real.exp 1 + η) * t) ∧
      egyptianSumRat S = 1

/-- Existence and uniqueness of the limiting parameter `λ > 0` solving `limitMean λ = x`
for every `x > 0` (`thm:main-count`, `conlon_2025.tex:141-144`). -/
def UniqueLimitParam (x lam : ℝ) : Prop :=
  0 < lam ∧ limitMean lam = x

/-- **Claim 2 (`eq:xfx0`)**, absorption step bound (`conlon_2025.tex:436-453`):
for `ε > 0`, `L ≥ 1`, and any finite set `Q` of integers `> L`, if each `q ∈ Q` has a subset
`B q ⊆ Finset.Icc ⌈(q : ℝ) ^ ε⌉₊ ⌊2 * (q : ℝ) ^ ε⌋₊` with `(B q).card ≤ ⌊(q : ℝ) ^ (ε / 2)⌋₊`,
then `egyptianSum ((B q).image (q * ·)) ≤ (q : ℝ) ^ (-1 - ε / 2)` for every `q ∈ Q`, and
`∑ q ∈ Q, (q : ℝ) ^ (-1 - ε / 2) ≤ (2 / ε) * (L : ℝ) ^ (-ε / 2)`. -/
theorem claim_absorption_step {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 1 ≤ L)
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, L < q)
    {B : ℕ → Finset ℕ}
    (hB_sub : ∀ q ∈ Q, B q ⊆ Finset.Icc ⌈(q : ℝ) ^ ε⌉₊ ⌊2 * (q : ℝ) ^ ε⌋₊)
    (hB_card : ∀ q ∈ Q, (B q).card ≤ ⌊(q : ℝ) ^ (ε / 2)⌋₊) :
    (∀ q ∈ Q, egyptianSum ((B q).image (q * ·)) ≤ (q : ℝ) ^ (-1 - ε / 2)) ∧
      ∑ q ∈ Q, (q : ℝ) ^ (-1 - ε / 2) ≤ (2 / ε) * (L : ℝ) ^ (-ε / 2) := by
  constructor
  · intro q hq
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast lt_of_le_of_lt (by omega) (hQ q hq)
    rw [egyptianSum_def]
    have hterm : ∀ m ∈ (B q).image (q * ·), (1 : ℝ) / m ≤ (q : ℝ) ^ (-1 - ε) := by
      intro m hm
      rw [Finset.mem_image] at hm
      rcases hm with ⟨b, hb, rfl⟩
      have hb_icc := Finset.mem_Icc.mp (hB_sub q hq hb)
      have hceil : (q : ℝ) ^ ε ≤ b := le_trans (Nat.le_ceil _) (by exact_mod_cast hb_icc.1)
      have hmul : (q : ℝ) ^ (1 + ε) ≤ (q * b : ℕ) := by
        rw [Real.rpow_add hq_pos, Real.rpow_one, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hceil hq_pos.le
      calc
        (1 : ℝ) / ((q * b : ℕ) : ℝ) ≤ 1 / (q : ℝ) ^ (1 + ε) :=
          one_div_le_one_div_of_le (Real.rpow_pos_of_pos hq_pos _) hmul
        _ = (q : ℝ) ^ (-1 - ε) := by
          rw [one_div, ← Real.rpow_neg hq_pos.le]
          ring_nf
    calc
      ∑ m ∈ (B q).image (q * ·), (1 : ℝ) / m
        ≤ ∑ _m ∈ (B q).image (q * ·), (q : ℝ) ^ (-1 - ε) := Finset.sum_le_sum hterm
      _ = (((B q).image (q * ·)).card : ℝ) * (q : ℝ) ^ (-1 - ε) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((B q).card : ℝ) * (q : ℝ) ^ (-1 - ε) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_image_le)
            (Real.rpow_nonneg hq_pos.le _)
      _ ≤ (q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (-1 - ε) := by
          gcongr
          exact le_trans (by exact_mod_cast hB_card q hq)
            (Nat.floor_le (Real.rpow_nonneg hq_pos.le _))
      _ = (q : ℝ) ^ (-1 - ε / 2) := by
          rw [← Real.rpow_add hq_pos]
          ring_nf
  · let M : ℕ := max L (Q.sup id)
    have hLM : L ≤ M := le_max_left _ _
    have hQ_sub : Q ⊆ Finset.Icc (L + 1) M := by
      intro q hq
      rw [Finset.mem_Icc]
      refine ⟨hQ q hq, le_trans (Finset.le_sup (f := id) hq) (le_max_right _ _)⟩
    have hsum_le : ∑ q ∈ Q, (q : ℝ) ^ (-1 - ε / 2) ≤
        ∑ m ∈ Finset.Icc (L + 1) M, (m : ℝ) ^ (-1 - ε / 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun m _ _ ↦
        Real.rpow_nonneg (Nat.cast_nonneg _) _
    let f : ℕ → ℝ := fun k ↦ (L + k : ℝ)
    let K : ℕ := M - L
    have hIcc_eq : ∑ m ∈ Finset.Icc (L + 1) M, (m : ℝ) ^ (-1 - ε / 2) =
        ∑ k ∈ Finset.range K, ((L + k + 1 : ℕ) : ℝ) ^ (-1 - ε / 2) := by
      refine Finset.sum_bij (fun m _ ↦ m - (L + 1)) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_Icc] at hm
        exact Finset.mem_range.mpr (by omega)
      · intro m₁ hm₁ m₂ hm₂ h
        rw [Finset.mem_Icc] at hm₁ hm₂
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨L + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        rw [Finset.mem_Icc] at hm
        have : L + (m - (L + 1)) + 1 = m := by omega
        rw [this]
    have hint_sub : ∀ k ∈ Finset.range K,
        IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 - ε / 2))
          MeasureTheory.volume (f k) (f (k + 1)) := by
      intro k _
      refine ContinuousOn.intervalIntegrable_of_Icc (by dsimp [f]; push_cast; linarith) ?_
      intro t ht
      have ht_pos : 0 < t := by
        have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
        have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        dsimp [f] at ht
        linarith [ht.1]
      exact (ContinuousAt.rpow continuousAt_id continuousAt_const
        (Or.inl ht_pos.ne')).continuousWithinAt
    have hpiece : ∀ k ∈ Finset.range K,
        ((L + k + 1 : ℕ) : ℝ) ^ (-1 - ε / 2) ≤
          ∫ t in f k..f (k + 1), t ^ (-1 - ε / 2) := by
      intro k hk
      have hfk_le : f k ≤ f (k + 1) := by dsimp [f]; push_cast; linarith
      have hmono : ∀ t ∈ Set.Icc (f k) (f (k + 1)),
          ((L + k + 1 : ℕ) : ℝ) ^ (-1 - ε / 2) ≤ t ^ (-1 - ε / 2) := by
        intro t ht
        have ht_pos : 0 < t := by
          have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
          have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
          dsimp [f] at ht
          linarith [ht.1]
        have htf : t ≤ ((L + k + 1 : ℕ) : ℝ) := by
          dsimp [f] at ht
          have ht2 := ht.2
          push_cast at ht2 ⊢
          linarith
        exact Real.rpow_le_rpow_of_nonpos ht_pos htf (by linarith)
      calc
        ((L + k + 1 : ℕ) : ℝ) ^ (-1 - ε / 2)
          = ∫ _t in f k..f (k + 1), (((L + k + 1 : ℕ) : ℝ) ^ (-1 - ε / 2)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            have hsub : f (k + 1) - f k = 1 := by dsimp [f]; push_cast; ring
            rw [hsub, one_mul]
        _ ≤ ∫ t in f k..f (k + 1), t ^ (-1 - ε / 2) :=
            intervalIntegral.integral_mono_on hfk_le intervalIntegrable_const (hint_sub k hk) hmono
    have hsum_int : ∑ k ∈ Finset.range K, ((L + k + 1 : ℕ) : ℝ) ^ (-1 - ε / 2) ≤
        ∫ t in (L : ℝ)..(M : ℝ), t ^ (-1 - ε / 2) := by
      have hsplit := intervalIntegral.sum_integral_adjacent_intervals (a := f) (n := K)
        fun k hk ↦ hint_sub k (Finset.mem_range.mpr hk)
      have hf0 : f 0 = L := by simp [f]
      have hfK : f K = M := by
        dsimp [f, K]
        exact_mod_cast show L + (M - L) = M by omega
      rw [hf0, hfK] at hsplit
      calc
        ∑ k ∈ Finset.range K, ((L + k + 1 : ℕ) : ℝ) ^ (-1 - ε / 2)
          ≤ ∑ k ∈ Finset.range K, ∫ t in f k..f (k + 1), t ^ (-1 - ε / 2) :=
            Finset.sum_le_sum hpiece
        _ = ∫ t in (L : ℝ)..(M : ℝ), t ^ (-1 - ε / 2) := hsplit
    have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
    have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le hL_pos (by exact_mod_cast hLM)
    have hrpow_int : ∫ t in (L : ℝ)..(M : ℝ), t ^ (-1 - ε / 2) =
        ((M : ℝ) ^ (-ε / 2) - (L : ℝ) ^ (-ε / 2)) / (-ε / 2) := by
      have hne : (-1 - ε / 2 : ℝ) ≠ -1 := by linarith
      have h0 : (0 : ℝ) ∉ Set.uIcc (L : ℝ) (M : ℝ) := by
        rw [Set.uIcc_of_le (by exact_mod_cast hLM)]
        intro hmem
        linarith [hmem.1]
      exact (integral_rpow (Or.inr ⟨hne, h0⟩)).trans (by ring_nf)
    have hM_nn : 0 ≤ (M : ℝ) ^ (-ε / 2) := Real.rpow_nonneg hM_pos.le _
    have hbound_int : ∫ t in (L : ℝ)..(M : ℝ), t ^ (-1 - ε / 2) ≤ (2 / ε) * (L : ℝ) ^ (-ε / 2) := by
      rw [hrpow_int]
      have h_eq : ((M : ℝ) ^ (-ε / 2) - (L : ℝ) ^ (-ε / 2)) / (-ε / 2) =
          (2 / ε) * ((L : ℝ) ^ (-ε / 2) - (M : ℝ) ^ (-ε / 2)) := by
        field_simp [hε.ne']
        ring
      rw [h_eq]
      nlinarith [div_pos two_pos hε]
    exact hsum_le.trans (hIcc_eq.le.trans (hsum_int.trans hbound_int))

/-- For `x = 0`, `egyptianCountEq n 0 = 1` (corresponding to `c_0 = 0`). -/
theorem egyptianCountEq_zero (n : ℕ) : egyptianCountEq n 0 = 1 := by
  rw [egyptianCountEq_def]
  have hfilter : ((Finset.Icc 1 n).powerset.filter fun A ↦ egyptianSumRat A = 0) = {∅} := by
    ext A
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hAsub, hAsum⟩
      by_contra hne
      obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (hAsub hm)).1
      have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr hm1
      have hterm_pos : 0 < (1 : ℚ) / m := div_pos one_pos hm_pos
      have hsum_pos : 0 < egyptianSumRat A := by
        rw [egyptianSumRat_def]
        exact Finset.sum_pos' (fun k _ ↦ by positivity) ⟨m, hm, hterm_pos⟩
      linarith
    · rintro rfl
      refine ⟨Finset.empty_subset _, ?_⟩
      simp [egyptianSumRat_def]
  rw [hfilter, Finset.card_singleton]

/-- **Theorem 1.1 (`thm:main-count`), limiting rate properties & upper asymptotic**:
for every `x > 0`, there is a unique `λ > 0` with `limitMean λ = x`, `c_x = limitConst λ` is
strictly increasing on `(0, ∞)` with `0 < c_x < 1`, `c_x → 0` as `x → 0⁺`, `c_x → 1` as `x → ∞`,
`egyptianCountEq n 0 = 1`, and for every `x : ℚ` with `0 < x` and `ε > 0`,
`egyptianCountEq n x ≤ 2 ^ ((c_x + ε) * n)` for all sufficiently large `n`. -/
theorem thm_main_count_upper :
    (∀ {x : ℝ}, 0 < x → ∃! lam : ℝ, 0 < lam ∧ limitMean lam = x) ∧
    (∀ {x : ℝ}, 0 < x → 0 < limitConst (limitParam x) ∧ limitConst (limitParam x) < 1) ∧
    StrictMonoOn (fun x ↦ limitConst (limitParam x)) (Set.Ioi 0) ∧
    Tendsto (fun x ↦ limitConst (limitParam x)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x ↦ limitConst (limitParam x)) atTop (𝓝 1) ∧
    (∀ n : ℕ, egyptianCountEq n 0 = 1) ∧
    (∀ {x : ℚ} {ε : ℝ}, 0 < x → 0 < ε → ∀ᶠ n : ℕ in atTop,
      (egyptianCountEq n x : ℝ) ≤ (2 : ℝ) ^ ((limitConst (limitParam x) + ε) * n)) := by
  refine ⟨fun hx ↦ exists_unique_limitParam hx,
    fun hx ↦ ⟨limitConst_pos (limitParam_pos hx), limitConst_lt_one (limitParam_pos hx)⟩,
    limitConst_limitParam_strictMonoOn,
    limitConst_limitParam_tendsto_zero,
    limitConst_limitParam_tendsto_one,
    egyptianCountEq_zero,
    fun {x ε} hx hε ↦ ?_⟩
  filter_upwards [egyptianCountLe_upper_asymptotic (Rat.cast_pos.mpr hx) hε] with n hn
  have hle : egyptianCountEq n x ≤ egyptianCountLe n x := by
    rw [egyptianCountEq_def, egyptianCountLe_def]
    refine Finset.card_le_card fun A hA ↦ ?_
    rw [Finset.mem_filter] at hA ⊢
    refine ⟨hA.1, ?_⟩
    rw [egyptianSum_eq_cast_egyptianSumRat, hA.2]
  exact le_trans (by exact_mod_cast hle) hn

end Papers.arxiv_2404_16016
