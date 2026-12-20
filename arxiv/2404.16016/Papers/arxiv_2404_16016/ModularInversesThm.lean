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
public import Papers.arxiv_2404_16016.ModularInverses
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Modular Inverse Subset Sums (Theorem 3.1, Section 3)

Formalization of Theorem 3.1 (`thm:main`, `conlon_2025.tex:317-373`) for prime moduli `q`:

* `thm_main_prime`: given `HomogeneousAPBuildHyp` (`[CFP]`), `δ > 0`, `0 < ε < 1`, and a
  sufficiently large prime `q`, every dense subset `I ⊆ [q^ε, 2 q^ε]` (`|I| ≥ δ q^ε`) has
  `Σ^{[⌊q^{ε/2}⌋]}(I⁻¹) (mod q) = ZMod q`.
-/

public section

open Filter Finset Real Topology
open scoped BigOperators

namespace Papers.arxiv_2404_16016

private lemma zmod_ap_covers {q L : ℕ} (hq : 1 ≤ q) (hL : q ≤ L) (x₀ d : ℤ)
    (hd : IsCoprime d (q : ℤ)) (r : ZMod q) :
    ∃ ℓ : ℕ, ℓ < L ∧ ((x₀ + (ℓ : ℤ) * d : ℤ) : ZMod q) = r := by
  let : NeZero q := ⟨by omega⟩
  have hd_unit : IsUnit (d : ZMod q) := by
    rcases hd with ⟨u, v, huv⟩
    refine ⟨⟨(d : ZMod q), (u : ZMod q), ?_, ?_⟩, rfl⟩
    · have hmod : ((u * d : ℤ) : ZMod q) = (1 : ZMod q) := by
        have h1 : u * d = 1 - v * q := by linarith
        rw [h1]
        push_cast
        simp
      simpa [mul_comm] using hmod
    · have hmod : ((u * d : ℤ) : ZMod q) = (1 : ZMod q) := by
        have h1 : u * d = 1 - v * q := by linarith
        rw [h1]
        push_cast
        simp
      simpa using hmod
  let dInv : ZMod q := hd_unit.unit⁻¹
  let k : ZMod q := (r - (x₀ : ZMod q)) * dInv
  refine ⟨k.val, lt_of_lt_of_le (ZMod.val_lt k) hL, ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val k]
  have hmul : dInv * (d : ZMod q) = 1 := by
    have h1 : ((hd_unit.unit⁻¹ : (ZMod q)ˣ) : ZMod q) * (hd_unit.unit : ZMod q) = 1 :=
      Units.inv_mul hd_unit.unit
    rw [hd_unit.unit_spec] at h1
    simp [dInv, h1]
  calc
    (x₀ : ZMod q) + k * (d : ZMod q)
      = (x₀ : ZMod q) + (r - (x₀ : ZMod q)) * (dInv * (d : ZMod q)) := by ring
    _ = (x₀ : ZMod q) + (r - (x₀ : ZMod q)) * 1 := by rw [hmul]
    _ = r := by ring

private lemma rpow_log_div_log_log_lt_pow {C α : ℝ} (_hC : 0 < C) (hα : 0 < α) :
    ∀ᶠ q : ℕ in atTop,
      Real.exp (C * Real.log q / Real.log (Real.log q)) ≤ (q : ℝ) ^ α := by
  have hlim : Tendsto (fun q : ℕ ↦ C / Real.log (Real.log q)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun q : ℕ ↦ Real.log (q : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hllog : Tendsto (fun q : ℕ ↦ Real.log (Real.log (q : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp hlog
    exact tendsto_const_nhds.div_atTop hllog
  filter_upwards [eventually_ge_atTop 3, hlim.eventually (gt_mem_nhds hα)] with q hq hlt
  have hq_pos : (0 : ℝ) < q := by positivity
  have hlog_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hexp : C * Real.log q / Real.log (Real.log q) ≤ α * Real.log q := by
    have hmul_eq : C * Real.log q / Real.log (Real.log q) =
        (C / Real.log (Real.log q)) * Real.log q := by ring
    rw [hmul_eq]
    exact mul_le_mul_of_nonneg_right hlt.le hlog_pos.le
  calc
    Real.exp (C * Real.log q / Real.log (Real.log q))
      ≤ Real.exp (α * Real.log q) := Real.exp_le_exp.mpr hexp
    _ = (q : ℝ) ^ α := by rw [Real.rpow_def_of_pos hq_pos, mul_comm]

private lemma eventually_rpow_gt_const {α M : ℝ} (hα : 0 < α) :
    ∀ᶠ q : ℕ in atTop, M < (q : ℝ) ^ α :=
  ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop M)

private lemma eventually_log_le_rpow {r C : ℝ} (hr : 0 < r) (hC : 0 < C) :
    ∀ᶠ q : ℕ in atTop, Real.log (q : ℝ) ≤ C * (q : ℝ) ^ r := by
  have h1 : ∀ {x : ℝ}, 1 ≤ x → Real.log x ≤ x ^ (r / 2) / (r / 2) := fun {x} hx ↦ by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < x ^ (r / 2))
    rw [Real.log_rpow (by linarith)] at h
    nlinarith [div_mul_cancel₀ (x ^ (r / 2)) (by positivity : (r / 2) ≠ 0)]
  have hgt := eventually_rpow_gt_const (α := r / 2) (M := (2 / r) / C) (by positivity)
  filter_upwards [eventually_ge_atTop 1, hgt] with q hq hq_gt
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlb := h1 hq1
  have hmul : (2 / r) ≤ C * (q : ℝ) ^ (r / 2) := by
    have := mul_lt_mul_of_pos_left hq_gt hC
    rw [mul_div_cancel₀ _ hC.ne'] at this
    exact this.le
  have hpow : (q : ℝ) ^ (r / 2) * (q : ℝ) ^ (r / 2) = (q : ℝ) ^ r := by
    rw [← Real.rpow_add hq_pos]
    ring_nf
  calc
    Real.log (q : ℝ) ≤ (q : ℝ) ^ (r / 2) / (r / 2) := hlb
    _ = (2 / r) * (q : ℝ) ^ (r / 2) := by ring
    _ ≤ (C * (q : ℝ) ^ (r / 2)) * (q : ℝ) ^ (r / 2) := by gcongr
    _ = C * (q : ℝ) ^ r := by rw [mul_assoc, hpow]

private theorem abs_symmRep_le_of_modEq {q : ℕ} (hq : 0 < q) {m n : ℤ}
    (hmn : m ≡ n [ZMOD q]) : |symmRep q m| ≤ |n| := by
  obtain ⟨hl, hu⟩ := symmRep_bounds hq m
  have hsymm_abs : |symmRep q m| ≤ (q : ℤ) / 2 := by
    rw [abs_le]
    omega
  by_cases hnq : (q : ℤ) / 2 < |n|
  · exact hsymm_abs.trans hnq.le
  · have h_abs : |n| ≤ (q : ℤ) / 2 := not_lt.mp hnq
    have hmod_sym : symmRep q m ≡ n [ZMOD q] := (symmRep_modEq q m).trans hmn
    rcases Int.modEq_iff_dvd.mp hmod_sym.symm with ⟨k, hk⟩
    have hdiff_le : |symmRep q m - n| ≤ (q : ℤ) := by
      have : |symmRep q m - n| ≤ |symmRep q m| + |n| := abs_sub _ _
      omega
    have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 := by
      have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
      have h1 : -(q : ℤ) ≤ (q : ℤ) * k ∧ (q : ℤ) * k ≤ q := by rw [← hk]; exact abs_le.mp hdiff_le
      have hk_le : -1 ≤ k ∧ k ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    have hq_div : 2 * ((q : ℤ) / 2) ≤ (q : ℤ) := by omega
    rw [abs_le] at h_abs
    rcases hk_cases with rfl | rfl | rfl
    · have : symmRep q m = n := by omega
      rw [this]
    · have : symmRep q m = (q : ℤ) / 2 ∧ n = -((q : ℤ) / 2) := by
        have h1 : symmRep q m - n = q := by linarith
        have h2 : symmRep q m = (q : ℤ) / 2 := by omega
        have h3 : n = -((q : ℤ) / 2) := by omega
        exact ⟨h2, h3⟩
      rw [this.1, this.2, abs_neg]
    · exfalso
      have h1 : symmRep q m - n = -q := by linarith
      omega

private lemma thm_main_prime_thresholds {δ ε c C : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hc : 0 < c) (hC : 0 < C) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q →
      3 ≤ q ∧
      Real.exp (C * Real.log q / Real.log (Real.log q)) ≤ (q : ℝ) ^ (ε / 8) ∧
      2 * (q : ℝ) ^ ε < (q : ℝ) / 2 ∧
      (q : ℝ) ≤ (δ * (q : ℝ) ^ ε) ^ (2 / ε + 1) ∧
      ((2 * (q : ℝ) ^ ε) ^ (ε / 3)) ≤ (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) ∧
      (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) * Real.log (2 * (q : ℝ) ^ ε) ≤
        min c (c⁻¹) * (δ * (q : ℝ) ^ ε) / 4 ∧
      2 ≤ c * (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) ∧
      (8 * (k : ℝ) * (2 / c) * (q : ℝ) ^ (ε + ε / 8)) *
          (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) ^ (-(1 / 2 : ℝ)) +
        2 * (q : ℝ) ^ (ε / 8) < δ * (q : ℝ) ^ ε / 2 ∧
      (q : ℝ) ≤ c * (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) *
        ((δ * (q : ℝ) ^ ε / 2 / (q : ℝ) ^ (ε / 8) - 2) * (q : ℝ) / (8 * (q : ℝ) ^ ε)) ∧
      (4 : ℝ) ≤ δ * (q : ℝ) ^ ε ∧
      (16 : ℝ) / c ^ 2 ≤ (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) := by
  let β : ℝ := 2 / ε + 1
  let η : ℝ := ε / 3
  let α : ℝ := ε / 8
  have hα_pos : 0 < α := by positivity
  have h_wig := rpow_log_div_log_log_lt_pow hC hα_pos
  -- Large-`q` asymptotic conditions:
  have h_q_half : ∀ᶠ q : ℕ in atTop, 2 * (q : ℝ) ^ ε < (q : ℝ) / 2 := by
    filter_upwards [eventually_ge_atTop 1,
      eventually_rpow_gt_const (α := 1 - ε) (M := 4) (sub_pos.mpr hε1)] with q hq hgt
    have hq_pos : (0 : ℝ) < q := by positivity
    have hmul : 4 * (q : ℝ) ^ ε < (q : ℝ) ^ (1 - ε) * (q : ℝ) ^ ε := by gcongr
    rw [← Real.rpow_add hq_pos, sub_add_cancel, Real.rpow_one] at hmul
    linarith
  have h_q_beta : ∀ᶠ q : ℕ in atTop, (q : ℝ) ≤ (δ * (q : ℝ) ^ ε) ^ β := by
    filter_upwards [eventually_ge_atTop 1,
      eventually_rpow_gt_const (α := 1 + ε) (M := δ ^ (-β)) (by positivity)] with q hq hgt
    have hq_pos : (0 : ℝ) < q := by positivity
    have h1 : δ ^ (-β) * δ ^ β < (q : ℝ) ^ (1 + ε) * δ ^ β := by gcongr
    rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero] at h1
    have h2 : (q : ℝ) ^ (1 + ε) = (q : ℝ) * (q : ℝ) ^ ε := by
      rw [Real.rpow_add hq_pos, Real.rpow_one]
    have h3 : ((q : ℝ) ^ ε) ^ β = (q : ℝ) ^ (2 + ε) := by
      rw [← Real.rpow_mul hq_pos.le]
      congr 1
      dsimp [β]
      field_simp [hε0.ne']
    have h4 : (q : ℝ) ^ (2 + ε) = (q : ℝ) * (q : ℝ) ^ (1 + ε) := by
      rw [show (2 + ε : ℝ) = 1 + (1 + ε) by ring, Real.rpow_add hq_pos, Real.rpow_one]
    rw [Real.mul_rpow hδ.le (by positivity), h3, h4]
    have h5 : 1 < (q : ℝ) ^ (1 + ε) * δ ^ β := by linarith [h1]
    have h6 : (q : ℝ) * 1 < (q : ℝ) * ((q : ℝ) ^ (1 + ε) * δ ^ β) :=
      mul_lt_mul_of_pos_left h5 hq_pos
    linarith [h6]
  have h_s_lb : ∀ᶠ q : ℕ in atTop,
      ((2 * (q : ℝ) ^ ε) ^ η) ≤ (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) := by
    have hpow : ∀ᶠ q : ℕ in atTop,
        2 * (2 : ℝ) ^ η < (q : ℝ) ^ (ε / 2 - ε * η) :=
      eventually_rpow_gt_const (α := ε / 2 - ε * η) (M := 2 * (2 : ℝ) ^ η)
        (by dsimp [η]; nlinarith)
    filter_upwards [eventually_ge_atTop 1, hpow,
      eventually_rpow_gt_const (α := ε / 2) (M := 2) (by positivity)] with q hq hgt hgt2
    have hq_pos : (0 : ℝ) < q := by positivity
    have hs_ge : (q : ℝ) ^ (ε / 2) / 2 ≤ (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((q : ℝ) ^ (ε / 2))]
    have hmul : 2 * (2 : ℝ) ^ η * (q : ℝ) ^ (ε * η) ≤
        (q : ℝ) ^ (ε / 2 - ε * η) * (q : ℝ) ^ (ε * η) := by
      gcongr
    rw [← Real.rpow_add hq_pos, sub_add_cancel] at hmul
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hq_pos.le]
    linarith
  have h_s_ub : ∀ᶠ q : ℕ in atTop,
      (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) * Real.log (2 * (q : ℝ) ^ ε) ≤
        min c (c⁻¹) * (δ * (q : ℝ) ^ ε) / 4 := by
    have hlog := eventually_log_le_rpow (r := ε / 4) (C := 1) (by positivity) (by positivity)
    have hpow := eventually_rpow_gt_const (α := ε / 4)
      (M := 8 * (1 + ε) / (min c c⁻¹ * δ)) (by positivity)
    filter_upwards [eventually_ge_atTop 2, hlog, hpow] with q hq hlog_q hpow_q
    have hq_pos : (0 : ℝ) < q := by positivity
    have hlog_bound : Real.log (2 * (q : ℝ) ^ ε) ≤ (1 + ε) * (q : ℝ) ^ (ε / 4) := by
      have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have hmul : 2 * (q : ℝ) ^ ε ≤ (q : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add hq_pos, Real.rpow_one]
        gcongr
      calc
        Real.log (2 * (q : ℝ) ^ ε) ≤ Real.log ((q : ℝ) ^ (1 + ε)) :=
          Real.log_le_log (by positivity) hmul
        _ = (1 + ε) * Real.log (q : ℝ) := Real.log_rpow hq_pos (1 + ε)
        _ ≤ (1 + ε) * (1 * (q : ℝ) ^ (ε / 4)) := by gcongr
        _ = (1 + ε) * (q : ℝ) ^ (ε / 4) := by ring
    have hs_le : (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) ≤ (q : ℝ) ^ (ε / 2) := Nat.floor_le (by positivity)
    have hmin_pos : 0 < min c c⁻¹ * δ := mul_pos (lt_min hc (inv_pos.mpr hc)) hδ
    have hdiv : 4 * (1 + ε) * (q : ℝ) ^ (3 * ε / 4) ≤ min c c⁻¹ * δ * (q : ℝ) ^ ε := by
      have h1 : 8 * (1 + ε) < min c c⁻¹ * δ * (q : ℝ) ^ (ε / 4) := by
        have := mul_lt_mul_of_pos_left hpow_q hmin_pos
        rwa [mul_div_cancel₀ _ hmin_pos.ne'] at this
      have h2 : (4 * (1 + ε)) * (q : ℝ) ^ (3 * ε / 4) ≤
          (min c c⁻¹ * δ * (q : ℝ) ^ (ε / 4)) * (q : ℝ) ^ (3 * ε / 4) := by
        exact mul_le_mul_of_nonneg_right (by linarith [h1]) (by positivity)
      rw [mul_assoc (min c c⁻¹ * δ), ← Real.rpow_add hq_pos,
        show ε / 4 + 3 * ε / 4 = ε by ring] at h2
      linarith [h2]
    calc
      (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) * Real.log (2 * (q : ℝ) ^ ε)
        ≤ (q : ℝ) ^ (ε / 2) * ((1 + ε) * (q : ℝ) ^ (ε / 4)) :=
          mul_le_mul hs_le hlog_bound (Real.log_nonneg (by
            have : (1 : ℝ) ≤ (q : ℝ) ^ ε :=
              Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ q)) hε0.le
            linarith)) (by positivity)
      _ = (1 + ε) * (q : ℝ) ^ (3 * ε / 4) := by
          rw [mul_comm ((q : ℝ) ^ (ε / 2)) _, mul_assoc, ← Real.rpow_add hq_pos,
            show ε / 4 + ε / 2 = 3 * ε / 4 by ring]
      _ ≤ min c c⁻¹ * (δ * (q : ℝ) ^ ε) / 4 := by linarith
  have h_cs_ge : ∀ᶠ q : ℕ in atTop, 2 ≤ c * (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) := by
    filter_upwards [eventually_rpow_gt_const (α := ε / 2) (M := 2 / c + 1) (by positivity)]
      with q hgt
    have hs_ge : (q : ℝ) ^ (ε / 2) - 1 < (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((q : ℝ) ^ (ε / 2))]
    have h1 : 2 / c < (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) := by linarith
    have := mul_lt_mul_of_pos_left h1 hc
    rw [mul_div_cancel₀ _ hc.ne'] at this
    exact this.le
  have h_d2_small : ∀ᶠ q : ℕ in atTop,
      (8 * (k : ℝ) * (2 / c) * (q : ℝ) ^ (ε + α)) * (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) ^ (-(1 / 2 : ℝ)) +
        2 * (q : ℝ) ^ α < δ * (q : ℝ) ^ ε / 2 := by
    let M1 : ℝ := 8 * (k : ℝ) * (2 / c) * 2
    have h1 : ∀ᶠ q : ℕ in atTop,
        M1 * (q : ℝ) ^ (7 * ε / 8) < δ * (q : ℝ) ^ ε / 4 := by
      filter_upwards [eventually_rpow_gt_const (α := ε / 8) (M := 4 * M1 / δ) (by positivity),
        eventually_ge_atTop 1] with q hgt hq
      have hq_pos : (0 : ℝ) < q := by positivity
      have hmul : 4 * M1 < δ * (q : ℝ) ^ (ε / 8) := by
        have := mul_lt_mul_of_pos_left hgt hδ
        rwa [mul_div_cancel₀ _ hδ.ne'] at this
      have hmul2 : (4 * M1) * (q : ℝ) ^ (7 * ε / 8) <
          (δ * (q : ℝ) ^ (ε / 8)) * (q : ℝ) ^ (7 * ε / 8) := by gcongr
      rw [mul_assoc δ, ← Real.rpow_add hq_pos, show ε / 8 + 7 * ε / 8 = ε by ring] at hmul2
      linarith
    have h2 : ∀ᶠ q : ℕ in atTop, 2 * (q : ℝ) ^ α < δ * (q : ℝ) ^ ε / 4 := by
      filter_upwards [eventually_rpow_gt_const (α := 7 * ε / 8) (M := 8 / δ) (by positivity),
        eventually_ge_atTop 1] with q hgt hq
      have hq_pos : (0 : ℝ) < q := by positivity
      have hmul : 8 < δ * (q : ℝ) ^ (7 * ε / 8) := by
        have := mul_lt_mul_of_pos_left hgt hδ
        rwa [mul_div_cancel₀ _ hδ.ne'] at this
      have hmul2 : 8 * (q : ℝ) ^ α < (δ * (q : ℝ) ^ (7 * ε / 8)) * (q : ℝ) ^ α := by gcongr
      rw [mul_assoc, ← Real.rpow_add hq_pos, show 7 * ε / 8 + α = ε by dsimp [α]; ring] at hmul2
      linarith
    have h3 : ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ (ε / 2) / 2 ≤ (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) := by
      filter_upwards [eventually_rpow_gt_const (α := ε / 2) (M := 2) (by positivity)] with q hgt
      linarith [Nat.lt_floor_add_one ((q : ℝ) ^ (ε / 2))]
    filter_upwards [eventually_ge_atTop 1, h1, h2, h3] with q hq h1' h2' h3'
    have hq_pos : (0 : ℝ) < q := by positivity
    have hs_pos : 0 < (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) := by
      linarith [show (0 : ℝ) < (q : ℝ) ^ (ε / 2) / 2 by positivity]
    have h_s_inv : (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        2 * (q : ℝ) ^ (-(ε / 4 : ℝ)) := by
      have hle : ((q : ℝ) ^ (ε / 2) / 2) ^ (-(1 / 2 : ℝ)) ≥
          (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h3' (by norm_num)
      have heq : ((q : ℝ) ^ (ε / 2) / 2) ^ (-(1 / 2 : ℝ)) =
          (2 : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(ε / 4 : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hq_pos.le, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
          neg_neg, mul_comm, show ε / 2 * -(1 / 2 : ℝ) = -(ε / 4) by ring]
      have h2_le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      calc
        (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(ε / 4 : ℝ)) := heq ▸ hle
        _ ≤ 2 * (q : ℝ) ^ (-(ε / 4 : ℝ)) := by gcongr
    have h_comb : (8 * (k : ℝ) * (2 / c) * (q : ℝ) ^ (ε + α)) *
        (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M1 * (q : ℝ) ^ (7 * ε / 8) := by
      calc
        (8 * (k : ℝ) * (2 / c) * (q : ℝ) ^ (ε + α)) * (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ (8 * (k : ℝ) * (2 / c) * (q : ℝ) ^ (ε + α)) * (2 * (q : ℝ) ^ (-(ε / 4 : ℝ))) := by
            gcongr
        _ = M1 * ((q : ℝ) ^ (ε + α) * (q : ℝ) ^ (-(ε / 4 : ℝ))) := by dsimp [M1]; ring
        _ = M1 * (q : ℝ) ^ (7 * ε / 8) := by
            rw [← Real.rpow_add hq_pos]
            congr 2
            dsimp [α]; ring
    linarith
  have h_d1_len : ∀ᶠ q : ℕ in atTop,
      (q : ℝ) ≤ c * (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) *
        ((δ * (q : ℝ) ^ ε / 2 / (q : ℝ) ^ α - 2) * (q : ℝ) / (8 * (q : ℝ) ^ ε)) := by
    have h1 : ∀ᶠ q : ℕ in atTop, 2 * (q : ℝ) ^ α ≤ δ * (q : ℝ) ^ ε / 4 := by
      filter_upwards [eventually_rpow_gt_const (α := 7 * ε / 8) (M := 8 / δ) (by positivity),
        eventually_ge_atTop 1] with q hgt hq
      have hq_pos : (0 : ℝ) < q := by positivity
      have hmul : 8 < δ * (q : ℝ) ^ (7 * ε / 8) := by
        have := mul_lt_mul_of_pos_left hgt hδ
        rwa [mul_div_cancel₀ _ hδ.ne'] at this
      have hmul2 : 8 * (q : ℝ) ^ α ≤ (δ * (q : ℝ) ^ (7 * ε / 8)) * (q : ℝ) ^ α := by gcongr
      rw [mul_assoc, ← Real.rpow_add hq_pos, show 7 * ε / 8 + α = ε by dsimp [α]; ring] at hmul2
      linarith
    have h2 : ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ (ε / 2) / 2 ≤ (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) := by
      filter_upwards [eventually_rpow_gt_const (α := ε / 2) (M := 2) (by positivity)] with q hgt
      linarith [Nat.lt_floor_add_one ((q : ℝ) ^ (ε / 2))]
    have h3 : ∀ᶠ q : ℕ in atTop, 64 / (c * δ) ≤ (q : ℝ) ^ (3 * ε / 8) := by
      filter_upwards [eventually_rpow_gt_const (α := 3 * ε / 8) (M := 64 / (c * δ)) (by positivity)]
        with q hgt
      exact hgt.le
    filter_upwards [eventually_ge_atTop 1, h1, h2, h3] with q hq h1' h2' h3'
    have hq_pos : (0 : ℝ) < q := by positivity
    have h_sub : δ * (q : ℝ) ^ ε / 4 / (q : ℝ) ^ α ≤ δ * (q : ℝ) ^ ε / 2 / (q : ℝ) ^ α - 2 := by
      have h := div_le_div_of_nonneg_right h1' (by positivity : 0 ≤ (q : ℝ) ^ α)
      rw [mul_div_cancel_right₀ _ (by positivity)] at h
      have hsplit : δ * (q : ℝ) ^ ε / 2 / (q : ℝ) ^ α - δ * (q : ℝ) ^ ε / 4 / (q : ℝ) ^ α =
          δ * (q : ℝ) ^ ε / 4 / (q : ℝ) ^ α := by ring
      linarith
    have h_pow : 1 ≤ c * ((q : ℝ) ^ (ε / 2) / 2) * (δ / 32 / (q : ℝ) ^ α) := by
      have heq : c * ((q : ℝ) ^ (ε / 2) / 2) * (δ / 32 / (q : ℝ) ^ α) =
          (c * δ / 64) * (q : ℝ) ^ (3 * ε / 8) := by
        rw [div_eq_mul_inv (δ / 32), ← Real.rpow_neg hq_pos.le]
        have he : (q : ℝ) ^ (-α) * (q : ℝ) ^ (ε / 2) = (q : ℝ) ^ (3 * ε / 8) := by
          rw [← Real.rpow_add hq_pos]
          congr 1
          dsimp [α]; ring
        calc
          c * ((q : ℝ) ^ (ε / 2) / 2) * (δ / 32 * (q : ℝ) ^ (-α))
            = (c * δ / 64) * ((q : ℝ) ^ (-α) * (q : ℝ) ^ (ε / 2)) := by ring
          _ = (c * δ / 64) * (q : ℝ) ^ (3 * ε / 8) := by rw [he]
      rw [heq]
      have hcd : 0 < c * δ / 64 := by positivity
      have := mul_le_mul_of_nonneg_left h3' hcd.le
      rwa [show c * δ / 64 * (64 / (c * δ)) = 1 by field_simp [hc.ne', hδ.ne']] at this
    calc
      (q : ℝ) ≤ (c * ((q : ℝ) ^ (ε / 2) / 2) * (δ / 32 / (q : ℝ) ^ α)) * (q : ℝ) :=
          le_mul_of_one_le_left hq_pos.le h_pow
      _ = c * ((q : ℝ) ^ (ε / 2) / 2) * ((δ * (q : ℝ) ^ ε / 4 / (q : ℝ) ^ α) * (q : ℝ) /
            (8 * (q : ℝ) ^ ε)) := by
          field_simp [hq_pos.ne', (Real.rpow_pos_of_pos hq_pos ε).ne']
          ring
      _ ≤ c * (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) *
            ((δ * (q : ℝ) ^ ε / 2 / (q : ℝ) ^ α - 2) * (q : ℝ) / (8 * (q : ℝ) ^ ε)) := by
          gcongr
  -- Combine all `∀ᶠ q in atTop` filters into a single threshold `Q`.
  have h_AZ_ge4 : ∀ᶠ q : ℕ in atTop, (4 : ℝ) ≤ δ * (q : ℝ) ^ ε := by
    filter_upwards [eventually_rpow_gt_const (α := ε) (M := 4 / δ) hε0] with q hgt
    have := mul_lt_mul_of_pos_left hgt hδ
    rw [mul_div_cancel₀ _ hδ.ne'] at this
    exact this.le
  have h_s_ge_cs : ∀ᶠ q : ℕ in atTop,
      (16 : ℝ) / c ^ 2 ≤ (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) := by
    filter_upwards [eventually_rpow_gt_const (α := ε / 2) (M := 16 / c ^ 2 + 1) (by positivity)]
      with q hgt
    linarith [Nat.lt_floor_add_one ((q : ℝ) ^ (ε / 2))]
  have h_all : ∀ᶠ q : ℕ in atTop,
      3 ≤ q ∧
      Real.exp (C * Real.log q / Real.log (Real.log q)) ≤ (q : ℝ) ^ α ∧
      2 * (q : ℝ) ^ ε < (q : ℝ) / 2 ∧
      (q : ℝ) ≤ (δ * (q : ℝ) ^ ε) ^ β ∧
      ((2 * (q : ℝ) ^ ε) ^ η) ≤ (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) ∧
      (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) * Real.log (2 * (q : ℝ) ^ ε) ≤
        min c (c⁻¹) * (δ * (q : ℝ) ^ ε) / 4 ∧
      2 ≤ c * (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) ∧
      (8 * (k : ℝ) * (2 / c) * (q : ℝ) ^ (ε + α)) * (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) ^ (-(1 / 2 : ℝ)) +
        2 * (q : ℝ) ^ α < δ * (q : ℝ) ^ ε / 2 ∧
      (q : ℝ) ≤ c * (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) *
        ((δ * (q : ℝ) ^ ε / 2 / (q : ℝ) ^ α - 2) * (q : ℝ) / (8 * (q : ℝ) ^ ε)) ∧
      (4 : ℝ) ≤ δ * (q : ℝ) ^ ε ∧
      (16 : ℝ) / c ^ 2 ≤ (⌊(q : ℝ) ^ (ε / 2)⌋₊ : ℝ) := by
    filter_upwards [eventually_ge_atTop 3, h_wig, h_q_half, h_q_beta, h_s_lb, h_s_ub,
      h_cs_ge, h_d2_small, h_d1_len, h_AZ_ge4, h_s_ge_cs]
      with q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨Q, hQ⟩ := h_all.exists_forall_of_atTop
  exact ⟨Q, fun q hq ↦ hQ q hq⟩

private lemma thm_main_prime_large_dim
    {q k d s : ℕ} {δ ε c C : ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hc : 0 < c) (hq3 : 3 ≤ q)
    (hwig_q : Real.exp (C * Real.log q / Real.log (Real.log q)) ≤ (q : ℝ) ^ (ε / 8))
    (hhalf_q : 2 * (q : ℝ) ^ ε < (q : ℝ) / 2)
    (hd2_q : (8 * (k : ℝ) * (2 / c) * (q : ℝ) ^ (ε + ε / 8)) *
        (s : ℝ) ^ (-(1 / 2 : ℝ)) + 2 * (q : ℝ) ^ (ε / 8) < δ * (q : ℝ) ^ ε / 2)
    (hs16 : (16 : ℝ) / c ^ 2 ≤ (s : ℝ)) (hs_ge1 : (1 : ℝ) ≤ (s : ℝ))
    (h_sol_unif : ∀ {q T : ℕ}, 3 ≤ q → 0 < T → T < q →
      ∀ {B_I B_J : ℝ}, 0 ≤ B_I → B_I * B_J ≤ (q : ℝ) ^ 2 →
      ∀ {I : Finset ℕ}, (∀ i ∈ I, 1 ≤ i) → (∀ i ∈ I, (i : ℝ) ≤ B_I) →
      ∀ {J : Finset ℤ}, (∀ j₀ ∈ J, 0 ≤ j₀ ∧ j₀ < q) →
        (∀ j₀ ∈ J, ∃ i ∈ I, ((i : ℤ) * j₀ ≡ 1 [ZMOD q])) →
        (∀ j₀ ∈ J, |(symmRep q (T * j₀) : ℝ)| ≤ B_J) →
        (J.card : ℝ) ≤
          ((2 * ⌊B_I * B_J / q⌋₊ + 2 : ℕ) : ℝ) *
            Real.exp (C * Real.log q / Real.log (Real.log q)))
    {I : Finset ℕ} (hI_sub : I ⊆ Finset.Icc ⌈(q : ℝ) ^ ε⌉₊ ⌊2 * (q : ℝ) ^ ε⌋₊)
    (_hI_cop : ∀ i ∈ I, Nat.Coprime i q)
    {A_Z Ahat A' : Finset ℤ} (hAZ_sub : ∀ a ∈ A_Z, 1 ≤ a ∧ a ≤ (q : ℤ))
    (hAZ_lt : ∀ a ∈ A_Z, 0 ≤ a ∧ a < (q : ℤ))
    (hAZ_card_ge : δ * (q : ℝ) ^ ε ≤ (A_Z.card : ℝ))
    (hAZ_card_le : (A_Z.card : ℝ) ≤ 2 * (q : ℝ) ^ ε)
    (hAhat_sub : Ahat ⊆ A_Z)
    (hAhat_ge : 3 * (δ * (q : ℝ) ^ ε) / 4 ≤ (Ahat.card : ℝ))
    (hAhat_inv : ∀ j₀ ∈ Ahat, ∃ i ∈ I, ((i : ℤ) * j₀ ≡ 1 [ZMOD q]))
    {P Q_gap : ProperIntGAP d} (hd_le : d ≤ k)
    (hA'_sub : A' ⊆ Ahat)
    (hQ_hom : Q_gap.isHomogeneousTranslateOf P (c * (s : ℝ)))
    (hQ_sums : ∀ z ∈ Q_gap.toFinset, z ∈ subsetSumsUpTo s A')
    {S : Finset (Fin d)}
    (hS_def : S = Finset.univ.filter fun i ↦ 2 ≤ P.len i ∧ ¬ (q : ℤ) ∣ P.step i)
    (hS_ge2 : 2 ≤ S.card)
    {ℓ₀ : (a : Fin d) → a ∈ Finset.univ → ℕ}
    (hℓ₀_lt : ∀ i : Fin d, ℓ₀ i (Finset.mem_univ i) < P.len i)
    (h_mod_S : ∀ a ∈ Ahat, ∃ ℓ : Fin d → ℕ, (∀ i, ℓ i < P.len i) ∧
      (a ≡ ∑ i ∈ S, ((ℓ i : ℤ) - (ℓ₀ i (Finset.mem_univ i) : ℤ)) * P.step i [ZMOD q])) :
    False := by
  let α : ℝ := ε / 8
  have hα_pos : 0 < α := by positivity
  have hq_pos : (0 : ℝ) < q := by positivity
  have hS_le_k : S.card ≤ k := (Finset.card_le_univ S).trans (by simpa using hd_le)
  let k' := S.card
  let e : Fin k' ≃ S := S.equivFin.symm
  have hQ_prod_le : (∏ i : Fin d, (Q_gap.len i : ℝ)) ≤ 2 * (s : ℝ) * (q : ℝ) := by
    have hsub_Icc : Q_gap.toFinset ⊆ Finset.Icc (0 : ℤ) ((s : ℤ) * (q : ℤ)) := by
      intro z hz
      have hz_sum := hQ_sums z hz
      unfold subsetSumsUpTo at hz_sum
      rcases Finset.mem_image.mp hz_sum with ⟨B_Z, hB_Z, rfl⟩
      rw [Finset.mem_filter, Finset.mem_powerset] at hB_Z
      refine Finset.mem_Icc.mpr ⟨Finset.sum_nonneg fun x hx ↦ ?_, ?_⟩
      · exact (hAZ_lt x (hAhat_sub (hA'_sub (hB_Z.1 hx)))).1
      · calc
          ∑ x ∈ B_Z, x ≤ ∑ _x ∈ B_Z, (q : ℤ) :=
              Finset.sum_le_sum fun x hx ↦ (hAZ_sub x (hAhat_sub (hA'_sub (hB_Z.1 hx)))).2
          _ = (B_Z.card : ℤ) * (q : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (s : ℤ) * (q : ℤ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hB_Z.2) (by omega)
    have hcard_le : Q_gap.toFinset.card ≤ s * q + 1 := by
      calc
        Q_gap.toFinset.card ≤ (Finset.Icc (0 : ℤ) ((s : ℤ) * (q : ℤ))).card :=
            Finset.card_le_card hsub_Icc
        _ = s * q + 1 := by rw [Int.card_Icc]; omega
    have hcard_eq : Q_gap.toFinset.card = ∏ i : Fin d, Q_gap.len i := Q_gap.proper
    have h1 : (∏ i : Fin d, (Q_gap.len i : ℝ)) ≤ (s : ℝ) * (q : ℝ) + 1 := by
      rw [← Nat.cast_prod, ← hcard_eq]
      exact_mod_cast hcard_le
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    nlinarith only [h1, hs_ge1, hq1]
  have hS_prod_le : (∏ u : Fin k', (P.len (e u).1 : ℝ)) ≤
      2 * (s : ℝ) * (q : ℝ) / (c * (s : ℝ)) ^ k' := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith only [hs_ge1]
    have hcs_pos : 0 < c * (s : ℝ) := mul_pos hc hs_pos
    have hP_le_Q : (c * (s : ℝ)) ^ k' * (∏ u : Fin k', (P.len (e u).1 : ℝ)) ≤
        ∏ u : Fin k', (Q_gap.len (e u).1 : ℝ) := by
      calc
        (c * (s : ℝ)) ^ k' * (∏ u : Fin k', (P.len (e u).1 : ℝ))
          = ∏ u : Fin k', (c * (s : ℝ) * (P.len (e u).1 : ℝ)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ u : Fin k', (Q_gap.len (e u).1 : ℝ) := by
            have hprod_le : ∀ (t : Finset (Fin k')),
                ∏ u ∈ t, (c * (s : ℝ) * (P.len (e u).1 : ℝ)) ≤
                  ∏ u ∈ t, (Q_gap.len (e u).1 : ℝ) := by
              intro t
              induction t using Finset.induction with
              | empty => simp
              | insert a t ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                exact mul_le_mul (hQ_hom.2.2 (e a).1) ih
                  (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
            exact hprod_le Finset.univ
    have hQ_S_le : (∏ u : Fin k', (Q_gap.len (e u).1 : ℝ)) ≤ ∏ i : Fin d, (Q_gap.len i : ℝ) := by
      have he_eq : (∏ u : Fin k', (Q_gap.len (e u).1 : ℝ)) = ∏ i ∈ S, (Q_gap.len i : ℝ) := by
        rw [Fintype.prod_equiv e (fun u ↦ (Q_gap.len (e u).1 : ℝ))
          (fun x : S ↦ (Q_gap.len x.1 : ℝ)) (fun _ ↦ rfl)]
        exact (Finset.prod_subtype S (fun _ ↦ Iff.rfl) (fun i ↦ (Q_gap.len i : ℝ))).symm
      rw [he_eq]
      calc
        ∏ i ∈ S, (Q_gap.len i : ℝ)
          ≤ (∏ i ∈ Finset.univ \ S, (Q_gap.len i : ℝ)) * (∏ i ∈ S, (Q_gap.len i : ℝ)) := by
              refine le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) ?_
              refine Finset.prod_induction (fun i ↦ (Q_gap.len i : ℝ)) (fun x ↦ 1 ≤ x)
                (fun x y hx hy ↦ by nlinarith only [hx, hy]) le_rfl fun i _ ↦ ?_
              exact_mod_cast Q_gap.len_pos i
        _ = ∏ i : Fin d, (Q_gap.len i : ℝ) :=
            Finset.prod_sdiff (Finset.subset_univ S)
    exact (le_div_iff₀ (pow_pos hcs_pos k')).mpr
      (by rw [mul_comm]; exact hP_le_Q.trans (hQ_S_le.trans hQ_prod_le))
  have hpow_bound : (((∏ u : Fin k', P.len (e u).1 : ℕ) : ℝ) / (q : ℝ)) ^ (1 / (k' : ℝ)) ≤
      (2 / c) * (s : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hk'_pos : (0 : ℝ) < k' := by exact_mod_cast (by omega : 0 < k')
    have h1 : (((∏ u : Fin k', P.len (e u).1 : ℕ) : ℝ) / (q : ℝ)) ≤
        2 * (s : ℝ) / (c * (s : ℝ)) ^ k' := by
      rw [Nat.cast_prod]
      have := div_le_div_of_nonneg_right hS_prod_le hq_pos.le
      rwa [div_div, mul_comm ((c * (s : ℝ)) ^ k') (q : ℝ), ← div_div,
        mul_div_cancel_right₀ _ hq_pos.ne'] at this
    have h2 : ((((∏ u : Fin k', P.len (e u).1 : ℕ) : ℝ) / (q : ℝ)) ^ (1 / (k' : ℝ))) ≤
        (2 * (s : ℝ) / (c * (s : ℝ)) ^ k') ^ (1 / (k' : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have h3 : (2 * (s : ℝ) / (c * (s : ℝ)) ^ k') ^ (1 / (k' : ℝ)) =
        ((2 : ℝ) ^ (1 / (k' : ℝ)) / c) * (s : ℝ) ^ (1 / (k' : ℝ) - 1) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_natCast (c * (s : ℝ)) k',
        ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hk'_pos.ne', Real.rpow_one]
      have hs_eq : (s : ℝ) ^ (1 / (k' : ℝ)) * (s : ℝ) ^ (-1 : ℝ) =
          (s : ℝ) ^ (1 / (k' : ℝ) - 1) := by
        rw [← Real.rpow_add (by positivity), sub_eq_add_neg]
      calc
        (2 : ℝ) ^ (1 / (k' : ℝ)) * (s : ℝ) ^ (1 / (k' : ℝ)) / (c * (s : ℝ))
          = ((2 : ℝ) ^ (1 / (k' : ℝ)) / c) * ((s : ℝ) ^ (1 / (k' : ℝ)) * (s : ℝ) ^ (-1 : ℝ)) := by
              rw [Real.rpow_neg_one]; ring
        _ = ((2 : ℝ) ^ (1 / (k' : ℝ)) / c) * (s : ℝ) ^ (1 / (k' : ℝ) - 1) := by rw [hs_eq]
    have h2_le : (2 : ℝ) ^ (1 / (k' : ℝ)) ≤ 2 := by
      calc
        (2 : ℝ) ^ (1 / (k' : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              ((div_le_one hk'_pos).mpr (by exact_mod_cast (by omega : 1 ≤ k')))
        _ = 2 := Real.rpow_one 2
    have hs_exp_le : (s : ℝ) ^ (1 / (k' : ℝ) - 1) ≤ (s : ℝ) ^ (-(1 / 2 : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hs_ge1 ?_
      have hk2 : (2 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hS_ge2
      have : 1 / (k' : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
      linarith only [this]
    calc
      (((∏ u : Fin k', P.len (e u).1 : ℕ) : ℝ) / (q : ℝ)) ^ (1 / (k' : ℝ))
        ≤ ((2 : ℝ) ^ (1 / (k' : ℝ)) / c) * (s : ℝ) ^ (1 / (k' : ℝ) - 1) := h3 ▸ h2
      _ ≤ (2 / c) * (s : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
  have hnbh_cond : ∀ u : Fin k',
      2 * ((((∏ v : Fin k', P.len (e v).1 : ℕ) : ℝ) / (q : ℝ)) ^ (1 / (k' : ℝ))) ≤
        (P.len (e u).1 : ℝ) := by
    intro u
    have h_le2 : 2 * ((2 / c) * (s : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 1 := by
      have hs_pos : 0 < (s : ℝ) := by positivity
      have hsqrt : 4 / c ≤ (s : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : (4 / c) ^ 2 ≤ (s : ℝ) := by
          rw [div_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]
          exact hs16
        have h2 : ((4 / c) ^ 2) ^ (1 / 2 : ℝ) ≤ (s : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        rwa [← Real.rpow_natCast (4 / c) 2, ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      have h3 : (s : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (4 / c)⁻¹ := by
        rw [Real.rpow_neg hs_pos.le]
        exact inv_anti₀ (by positivity) hsqrt
      calc
        2 * ((2 / c) * (s : ℝ) ^ (-(1 / 2 : ℝ)))
          ≤ 2 * ((2 / c) * (4 / c)⁻¹) := by gcongr
        _ = 1 := by field_simp [hc.ne']; ring
    have hPu2 : (2 : ℝ) ≤ (P.len (e u).1 : ℝ) := by
      have hmem : (e u).1 ∈ Finset.univ.filter fun i ↦ 2 ≤ P.len i ∧ ¬ (q : ℤ) ∣ P.step i :=
        hS_def ▸ (e u).2
      rw [Finset.mem_filter] at hmem
      exact_mod_cast hmem.2.1
    linarith only [mul_le_mul_of_nonneg_left hpow_bound (by norm_num : (0 : ℝ) ≤ 2), h_le2, hPu2]
  obtain ⟨T, hT0, hTq, d', hd'⟩ := lem_nbh (q := q) (k := k') (by omega) (by omega)
    (fun u ↦ P.step (e u).1) (fun u ↦ P.len (e u).1) (fun u ↦ P.len_pos (e u).1) hnbh_cond
  let B_J : ℝ := 2 * (k' : ℝ) * (q : ℝ) * ((2 / c) * (s : ℝ) ^ (-(1 / 2 : ℝ)))
  have hBI_BJ : (2 * (q : ℝ) ^ ε) * B_J ≤ (q : ℝ) ^ 2 := by
    have h1 : (2 * (q : ℝ) ^ ε) * B_J / (q : ℝ) =
        4 * (k' : ℝ) * (2 / c) * (q : ℝ) ^ ε * (s : ℝ) ^ (-(1 / 2 : ℝ)) := by
      dsimp [B_J]; field_simp [hq_pos.ne']; ring
    have hk'_le : (k' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hS_le_k
    have hqα1 : (1 : ℝ) ≤ (q : ℝ) ^ α :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ q)) hα_pos.le
    have h2 : 4 * (k' : ℝ) * (2 / c) * (q : ℝ) ^ ε * (s : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (8 * (k : ℝ) * (2 / c) * (q : ℝ) ^ (ε + α)) * (s : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hqε_le : (q : ℝ) ^ ε ≤ (q : ℝ) ^ (ε + α) := by
        rw [Real.rpow_add hq_pos]
        exact le_mul_of_one_le_right (by positivity) hqα1
      have hprod : 4 * (k' : ℝ) * (2 / c) * (q : ℝ) ^ ε ≤
          8 * (k : ℝ) * (2 / c) * (q : ℝ) ^ (ε + α) := by
        gcongr
        linarith only [hk'_le]
      exact mul_le_mul_of_nonneg_right hprod (by positivity)
    have h3 : 4 * (k' : ℝ) * (2 / c) * (q : ℝ) ^ ε * (s : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (q : ℝ) := by
      have h_half_q : δ * (q : ℝ) ^ ε / 2 ≤ (q : ℝ) := by
        have h1 := hAZ_card_ge.trans hAZ_card_le
        linarith only [h1, hhalf_q]
      have h_nonneg : 0 ≤ 2 * (q : ℝ) ^ α := by positivity
      linarith only [h2, hd2_q, h_nonneg, h_half_q]
    have h4 : (2 * (q : ℝ) ^ ε) * B_J / (q : ℝ) ≤ (q : ℝ) := h1 ▸ h3
    have h5 := (div_le_iff₀ hq_pos).mp h4
    simpa [sq] using h5
  have h_sol := h_sol_unif hq3 hT0 hTq (B_I := 2 * (q : ℝ) ^ ε) (B_J := B_J)
    (by positivity) hBI_BJ (I := I)
    (fun i hi ↦ by
      have := (Finset.mem_Icc.mp (hI_sub hi)).1
      have : 1 ≤ ⌈(q : ℝ) ^ ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
      omega)
    (fun i hi ↦ le_trans (by exact_mod_cast (Finset.mem_Icc.mp (hI_sub hi)).2)
      (Nat.floor_le (by positivity)))
    (J := Ahat) (fun j₀ hj₀ ↦ hAZ_lt j₀ (hAhat_sub hj₀)) hAhat_inv
    (fun j₀ hj₀ ↦ by
      obtain ⟨ℓ, hℓ_lt, hmod⟩ := h_mod_S j₀ hj₀
      have hT_mod : (T : ℤ) * j₀ ≡
          ∑ u : Fin k',
            ((ℓ (e u).1 : ℤ) - (ℓ₀ (e u).1 (Finset.mem_univ _) : ℤ)) * d' u [ZMOD q] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        have h1 : (((T : ℤ) * j₀ : ℤ) : ZMod q) =
            ((∑ i ∈ S, ((ℓ i : ℤ) - (ℓ₀ i (Finset.mem_univ i) : ℤ)) * P.step i : ℤ) : ZMod q) *
              (T : ZMod q) := by
          have h := (ZMod.intCast_eq_intCast_iff _ _ q).mpr hmod
          push_cast at h ⊢
          rw [h, mul_comm]
        have h2 :
            ((∑ i ∈ S, ((ℓ i : ℤ) - (ℓ₀ i (Finset.mem_univ i) : ℤ)) * P.step i : ℤ) : ZMod q) *
              (T : ZMod q) =
            ∑ i ∈ S, (((ℓ i : ℤ) - (ℓ₀ i (Finset.mem_univ i) : ℤ)) : ZMod q) *
              ((T : ℤ) * P.step i : ZMod q) := by
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        have h3 : (∑ i ∈ S, (((ℓ i : ℤ) - (ℓ₀ i (Finset.mem_univ i) : ℤ)) : ZMod q) *
              ((T : ℤ) * P.step i : ZMod q)) =
            ∑ u : Fin k', (((ℓ (e u).1 : ℤ) - (ℓ₀ (e u).1 (Finset.mem_univ _) : ℤ)) : ZMod q) *
              (d' u : ZMod q) := by
          rw [Finset.sum_subtype S (fun _ ↦ Iff.rfl)
            (fun i ↦ (((ℓ i : ℤ) - (ℓ₀ i (Finset.mem_univ i) : ℤ)) : ZMod q) *
              ((T : ℤ) * P.step i : ZMod q))]
          rw [← Fintype.sum_equiv e (fun u ↦
            (((ℓ (e u).1 : ℤ) - (ℓ₀ (e u).1 (Finset.mem_univ _) : ℤ)) : ZMod q) *
              ((T : ℤ) * P.step (e u).1 : ZMod q)) _ (fun _ ↦ rfl)]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hd_eq : (((T : ℤ) * P.step (e u).1 : ℤ) : ZMod q) = (d' u : ZMod q) :=
            (ZMod.intCast_eq_intCast_iff _ _ q).mpr (hd' u).1
          push_cast at hd_eq ⊢
          rw [hd_eq]
        rw [h1, h2, h3]
        push_cast
        rfl
      have hsymm_le : |symmRep q ((T : ℤ) * j₀)| ≤
          |∑ u : Fin k', ((ℓ (e u).1 : ℤ) - (ℓ₀ (e u).1 (Finset.mem_univ _) : ℤ)) * d' u| :=
        abs_symmRep_le_of_modEq (by omega) hT_mod
      have h_cast : (|symmRep q ((T : ℤ) * j₀)| : ℝ) ≤
          ∑ u : Fin k',
            |(((ℓ (e u).1 : ℤ) - (ℓ₀ (e u).1 (Finset.mem_univ _) : ℤ)) * d' u : ℝ)| := by
        have := (by exact_mod_cast hsymm_le : (|symmRep q ((T : ℤ) * j₀)| : ℝ) ≤
            |∑ u : Fin k', (((ℓ (e u).1 : ℤ) - (ℓ₀ (e u).1 (Finset.mem_univ _) : ℤ)) * d' u : ℝ)|)
        exact this.trans (Finset.abs_sum_le_sum_abs _ _)
      calc
        (|symmRep q ((T : ℤ) * j₀)| : ℝ)
          ≤ ∑ u : Fin k', |(((ℓ (e u).1 : ℤ) - (ℓ₀ (e u).1 (Finset.mem_univ _) : ℤ)) * d' u : ℝ)| :=
              h_cast
        _ ≤ ∑ _u : Fin k', 2 * (q : ℝ) * ((2 / c) * (s : ℝ) ^ (-(1 / 2 : ℝ))) := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            rw [abs_mul]
            have hdiff_abs : |((ℓ (e u).1 : ℤ) - (ℓ₀ (e u).1 (Finset.mem_univ _) : ℤ) : ℝ)| ≤
                P.len (e u).1 := by
              have hZ : |((ℓ (e u).1 : ℤ) - (ℓ₀ (e u).1 (Finset.mem_univ _) : ℤ))| ≤
                  (P.len (e u).1 : ℤ) := by
                have h1 := hℓ_lt (e u).1
                have h2 := hℓ₀_lt (e u).1
                rw [abs_le]; constructor <;> omega
              exact_mod_cast hZ
            have hd'_le : |(d' u : ℝ)| ≤ 2 * ((q : ℝ) / P.len (e u).1) *
                ((2 / c) * (s : ℝ) ^ (-(1 / 2 : ℝ))) :=
              (hd' u).2.trans (mul_le_mul_of_nonneg_left hpow_bound (by positivity))
            have hP_pos : (0 : ℝ) < P.len (e u).1 := by exact_mod_cast P.len_pos (e u).1
            calc
              |((ℓ (e u).1 : ℤ) - (ℓ₀ (e u).1 (Finset.mem_univ _) : ℤ) : ℝ)| * |(d' u : ℝ)|
                ≤ (P.len (e u).1 : ℝ) *
                    (2 * ((q : ℝ) / P.len (e u).1) * ((2 / c) * (s : ℝ) ^ (-(1 / 2 : ℝ)))) :=
                    mul_le_mul hdiff_abs hd'_le (abs_nonneg _) (Nat.cast_nonneg _)
              _ = 2 * (q : ℝ) * ((2 / c) * (s : ℝ) ^ (-(1 / 2 : ℝ))) := by
                    field_simp [hP_pos.ne']
        _ = B_J := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp [B_J]; ring)
  have h_contra : (Ahat.card : ℝ) < δ * (q : ℝ) ^ ε / 2 := by
    have hfl : (⌊(2 * (q : ℝ) ^ ε) * B_J / (q : ℝ)⌋₊ : ℝ) ≤ (2 * (q : ℝ) ^ ε) * B_J / (q : ℝ) :=
      Nat.floor_le (by positivity)
    have h_mul : ((2 * ⌊(2 * (q : ℝ) ^ ε) * B_J / (q : ℝ)⌋₊ + 2 : ℕ) : ℝ) *
        Real.exp (C * Real.log q / Real.log (Real.log q)) ≤
        (8 * (k : ℝ) * (2 / c) * (q : ℝ) ^ (ε + α)) * (s : ℝ) ^ (-(1 / 2 : ℝ)) +
          2 * (q : ℝ) ^ α := by
      have hk'_le : (k' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hS_le_k
      have h2BJ : (2 : ℝ) * ((2 * (q : ℝ) ^ ε) * B_J / (q : ℝ)) ≤
          8 * (k : ℝ) * (2 / c) * (q : ℝ) ^ ε * (s : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have heq : (2 : ℝ) * ((2 * (q : ℝ) ^ ε) * B_J / (q : ℝ)) =
            8 * (k' : ℝ) * (2 / c) * (q : ℝ) ^ ε * (s : ℝ) ^ (-(1 / 2 : ℝ)) := by
          dsimp [B_J]; field_simp [hq_pos.ne']; ring
        rw [heq]
        gcongr
      have h_coeff : ((2 * ⌊(2 * (q : ℝ) ^ ε) * B_J / (q : ℝ)⌋₊ + 2 : ℕ) : ℝ) ≤
          8 * (k : ℝ) * (2 / c) * (q : ℝ) ^ ε * (s : ℝ) ^ (-(1 / 2 : ℝ)) + 2 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        linarith only [hfl, h2BJ]
      calc
        ((2 * ⌊(2 * (q : ℝ) ^ ε) * B_J / (q : ℝ)⌋₊ + 2 : ℕ) : ℝ) *
            Real.exp (C * Real.log q / Real.log (Real.log q))
          ≤ (8 * (k : ℝ) * (2 / c) * (q : ℝ) ^ ε * (s : ℝ) ^ (-(1 / 2 : ℝ)) + 2) *
              (q : ℝ) ^ α := mul_le_mul h_coeff hwig_q (Real.exp_pos _).le (by positivity)
        _ = (8 * (k : ℝ) * (2 / c) * (q : ℝ) ^ (ε + α)) * (s : ℝ) ^ (-(1 / 2 : ℝ)) +
              2 * (q : ℝ) ^ α := by
            rw [add_mul,
              show (8 * (k : ℝ) * (2 / c) * (q : ℝ) ^ ε * (s : ℝ) ^ (-(1 / 2 : ℝ))) *
                  (q : ℝ) ^ α =
                (8 * (k : ℝ) * (2 / c) * ((q : ℝ) ^ ε * (q : ℝ) ^ α)) *
                  (s : ℝ) ^ (-(1 / 2 : ℝ)) by ring,
              ← Real.rpow_add hq_pos]
    linarith only [h_sol, h_mul, hd2_q]
  have hδq : 0 < δ * (q : ℝ) ^ ε := by positivity
  have h_lt : δ * (q : ℝ) ^ ε / 2 < 3 * (δ * (q : ℝ) ^ ε) / 4 := by linarith only [hδq]
  exact absurd (hAhat_ge.trans h_contra.le) (not_le_of_gt h_lt)

/-- **Theorem 3.1 (`thm:main`, `conlon_2025.tex:317-373`)** for prime-power moduli `q`:
given `HomogeneousAPBuildHyp` (`[CFP]`), `δ > 0`, `0 < ε < 1`, and a sufficiently large prime power
`q`, for every subset `I ⊆ [q^ε, 2 q^ε]` of cardinality `≥ δ q^ε` with elements coprime to `q`,
every residue `r : ZMod q` is a sum of inverses of at most `⌊q^{ε/2}⌋` elements of `I`. -/
theorem thm_main (hCFP : HomogeneousAPBuildHyp) {δ ε : ℝ} (hδ : 0 < δ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → IsPrimePow q →
      ∀ I : Finset ℕ, I ⊆ Finset.Icc ⌈(q : ℝ) ^ ε⌉₊ ⌊2 * (q : ℝ) ^ ε⌋₊ →
        (∀ i ∈ I, Nat.Coprime i q) → δ * (q : ℝ) ^ ε ≤ (I.card : ℝ) →
        ∀ r : ZMod q, ∃ B ⊆ I, B.card ≤ ⌊(q : ℝ) ^ (ε / 2)⌋₊ ∧
          ∑ b ∈ B, ((b : ZMod q)⁻¹) = r := by
  let β : ℝ := 2 / ε + 1
  have hβ : 1 < β := by
    have : 0 < 2 / ε := by positivity
    linarith
  let η : ℝ := ε / 3
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by dsimp [η]; linarith
  let α : ℝ := ε / 8
  have hα_pos : 0 < α := by positivity
  obtain ⟨c, k, hc, hk, hCFP_app⟩ := hCFP β η hβ hη0 hη1
  obtain ⟨C, hC, h_sol_unif⟩ := claim_sol_count_uniform
  obtain ⟨Q, hQ⟩ := thm_main_prime_thresholds (k := k) hδ hε0 hε1 hc hC
  refine ⟨Q, fun q hqQ hq_pp I hI_sub hI_cop hI_card r ↦ ?_⟩
  obtain ⟨hq3, hwig_q, hhalf_q, hbeta_q, hslb_q, hsub_q, hcs_q, hd2_q, hd1_q, hAZ4, hs16⟩ :=
    hQ q hqQ
  let : NeZero q := ⟨by omega⟩
  have hq_pos : (0 : ℝ) < q := by positivity
  -- Map `I` to `A ⊆ [1, q - 1]` via modular inverse.
  let invMap : ℕ → ℕ := fun i ↦ ((i : ZMod q)⁻¹).val
  let A : Finset ℕ := I.image invMap
  have hinv_inj : Set.InjOn invMap (I : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ heq
    have hi₁_icc := Finset.mem_Icc.mp (hI_sub hi₁)
    have hi₂_icc := Finset.mem_Icc.mp (hI_sub hi₂)
    have hmod_eq : (i₁ : ZMod q)⁻¹ = (i₂ : ZMod q)⁻¹ := ZMod.val_injective q heq
    have hu₁ : IsUnit (i₁ : ZMod q) := (ZMod.isUnit_iff_coprime i₁ q).mpr (hI_cop i₁ hi₁)
    have hu₂ : IsUnit (i₂ : ZMod q) := (ZMod.isUnit_iff_coprime i₂ q).mpr (hI_cop i₂ hi₂)
    have hinv_inv : (i₁ : ZMod q) = (i₂ : ZMod q) := by
      calc
        (i₁ : ZMod q) = (i₁ : ZMod q) * ((i₂ : ZMod q) * (i₂ : ZMod q)⁻¹) := by
            rw [ZMod.mul_inv_of_unit _ hu₂, mul_one]
        _ = ((i₁ : ZMod q) * (i₁ : ZMod q)⁻¹) * (i₂ : ZMod q) := by
            rw [hmod_eq]; ring
        _ = (i₂ : ZMod q) := by rw [ZMod.mul_inv_of_unit _ hu₁, one_mul]
    have hi₁_lt : i₁ < q := by
      have : (i₁ : ℝ) ≤ 2 * (q : ℝ) ^ ε := le_trans (by exact_mod_cast hi₁_icc.2)
        (Nat.floor_le (by positivity))
      exact_mod_cast show (i₁ : ℝ) < q by linarith
    have hi₂_lt : i₂ < q := by
      have : (i₂ : ℝ) ≤ 2 * (q : ℝ) ^ ε := le_trans (by exact_mod_cast hi₂_icc.2)
        (Nat.floor_le (by positivity))
      exact_mod_cast show (i₂ : ℝ) < q by linarith
    have hv := congrArg ZMod.val hinv_inv
    rwa [ZMod.val_natCast_of_lt hi₁_lt, ZMod.val_natCast_of_lt hi₂_lt] at hv
  have hA_card : A.card = I.card := Finset.card_image_of_injOn hinv_inj
  have hA_sub : ∀ a ∈ A, 1 ≤ a ∧ a < q := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    refine ⟨?_, ZMod.val_lt _⟩
    by_contra h0
    dsimp [invMap] at h0
    have hval0 : ((i : ZMod q)⁻¹).val = 0 := by omega
    have hinv0 : (i : ZMod q)⁻¹ = 0 := by
      rw [← ZMod.natCast_zmod_val ((i : ZMod q)⁻¹), hval0]
      simp
    have hu : IsUnit (i : ZMod q) := (ZMod.isUnit_iff_coprime i q).mpr (hI_cop i hi)
    have h1 : (i : ZMod q) * (i : ZMod q)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
    rw [hinv0, mul_zero] at h1
    let : Fact (1 < q) := ⟨by omega⟩
    have hv := congrArg ZMod.val h1
    rw [ZMod.val_zero, ZMod.val_one] at hv
    omega
  let A_Z : Finset ℤ := A.image (fun m : ℕ ↦ (m : ℤ))
  have hAZ_card : A_Z.card = A.card :=
    Finset.card_image_of_injective A (fun _ _ h ↦ Int.ofNat.inj h)
  have hAZ_sub : ∀ a ∈ A_Z, 1 ≤ a ∧ a ≤ (q : ℤ) := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨m, hm, rfl⟩
    have := hA_sub m hm
    omega
  have hAZ_lt : ∀ a ∈ A_Z, 0 ≤ a ∧ a < (q : ℤ) := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨m, hm, rfl⟩
    have := hA_sub m hm
    omega
  have hAZ_card_ge : δ * (q : ℝ) ^ ε ≤ (A_Z.card : ℝ) := by
    rw [hAZ_card, hA_card]; exact hI_card
  have hAZ_card_le : (A_Z.card : ℝ) ≤ 2 * (q : ℝ) ^ ε := by
    rw [hAZ_card, hA_card]
    have hI_le : I.card ≤ (Finset.Icc ⌈(q : ℝ) ^ ε⌉₊ ⌊2 * (q : ℝ) ^ ε⌋₊).card :=
      Finset.card_le_card hI_sub
    have hIcc_le : (Finset.Icc ⌈(q : ℝ) ^ ε⌉₊ ⌊2 * (q : ℝ) ^ ε⌋₊).card ≤ ⌊2 * (q : ℝ) ^ ε⌋₊ := by
      have hceil : 1 ≤ ⌈(q : ℝ) ^ ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
      rw [Nat.card_Icc]; omega
    exact le_trans (by exact_mod_cast hI_le.trans hIcc_le) (Nat.floor_le (by positivity))
  have hAZ_beta : (q : ℝ) ≤ (A_Z.card : ℝ) ^ β :=
    hbeta_q.trans (Real.rpow_le_rpow (by positivity) hAZ_card_ge (by linarith))
  let s : ℕ := ⌊(q : ℝ) ^ (ε / 2)⌋₊
  have hs_eta : (A_Z.card : ℝ) ^ η ≤ (s : ℝ) := by
    have h1 : (A_Z.card : ℝ) ^ η ≤ (2 * (q : ℝ) ^ ε) ^ η :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hAZ_card_le hη0.le
    exact h1.trans hslb_q
  have hlogAZ_pos : 0 < Real.log (A_Z.card : ℝ) := by
    have h2 : (2 : ℝ) ≤ A_Z.card := by linarith [hAZ4, hAZ_card_ge]
    exact Real.log_pos (by linarith)
  have hs_ub : (s : ℝ) ≤ c * (A_Z.card : ℝ) / Real.log (A_Z.card : ℝ) := by
    rw [le_div_iff₀ hlogAZ_pos]
    have hlog_le : Real.log (A_Z.card : ℝ) ≤ Real.log (2 * (q : ℝ) ^ ε) :=
      Real.log_le_log (by linarith [hAZ4, hAZ_card_ge]) hAZ_card_le
    have hs_nonneg : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have h1 : (s : ℝ) * Real.log (A_Z.card : ℝ) ≤ (s : ℝ) * Real.log (2 * (q : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left hlog_le hs_nonneg
    have hmin_c : min c (c⁻¹) ≤ c := min_le_left _ _
    have h2 : min c (c⁻¹) * (δ * (q : ℝ) ^ ε) / 4 ≤ c * (A_Z.card : ℝ) := by
      have hpos : 0 ≤ δ * (q : ℝ) ^ ε := by positivity
      calc
        min c (c⁻¹) * (δ * (q : ℝ) ^ ε) / 4
          ≤ c * (δ * (q : ℝ) ^ ε) / 4 := by gcongr
        _ ≤ c * (A_Z.card : ℝ) / 4 := by gcongr
        _ ≤ c * (A_Z.card : ℝ) := by linarith [mul_nonneg hc.le (Nat.cast_nonneg A_Z.card)]
    exact h1.trans (hsub_q.trans h2)
  obtain ⟨Ahat, d, P, hd_le, hAhat_sub, hAhat_card, hAhat_in_P, A', Q_gap, hA'_sub, hA'_card,
      hQ_hom, hQ_sums⟩ := hCFP_app q A_Z s hAZ_sub hAZ_beta ⟨hs_eta, hs_ub⟩
  have hAhat_ge : 3 * (δ * (q : ℝ) ^ ε) / 4 ≤ (Ahat.card : ℝ) := by
    have hlog_le : Real.log (A_Z.card : ℝ) ≤ Real.log (2 * (q : ℝ) ^ ε) :=
      Real.log_le_log (by linarith [hAZ4, hAZ_card_ge]) hAZ_card_le
    have h_loss : c⁻¹ * (s : ℝ) * Real.log (A_Z.card : ℝ) ≤ δ * (q : ℝ) ^ ε / 4 := by
      calc
        c⁻¹ * (s : ℝ) * Real.log (A_Z.card : ℝ)
          = c⁻¹ * ((s : ℝ) * Real.log (A_Z.card : ℝ)) := by ring
        _ ≤ c⁻¹ * ((s : ℝ) * Real.log (2 * (q : ℝ) ^ ε)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _))
              (inv_nonneg.mpr hc.le)
        _ ≤ c⁻¹ * (min c (c⁻¹) * (δ * (q : ℝ) ^ ε) / 4) := by gcongr
        _ ≤ c⁻¹ * (c * (δ * (q : ℝ) ^ ε) / 4) := by gcongr; exact min_le_left _ _
        _ = δ * (q : ℝ) ^ ε / 4 := by field_simp [hc.ne']
    linarith
  have hAhat_ge2 : 2 ≤ Ahat.card := by
    have : (2 : ℝ) ≤ (Ahat.card : ℝ) := by linarith
    exact_mod_cast this
  -- Lift any `z ∈ Q_gap.toFinset` with `(z : ZMod q) = r` to `B ⊆ I`.
  have lift_res : (∃ z ∈ Q_gap.toFinset, (z : ZMod q) = r) →
      ∃ B ⊆ I, B.card ≤ s ∧ ∑ b ∈ B, ((b : ZMod q)⁻¹) = r := by
    rintro ⟨z, hzQ, hzr⟩
    have hz_sum := hQ_sums z hzQ
    unfold subsetSumsUpTo at hz_sum
    rcases Finset.mem_image.mp hz_sum with ⟨B_Z, hB_Z_mem, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hB_Z_mem
    rcases hB_Z_mem with ⟨hB_Z_sub, hB_Z_card⟩
    let B : Finset ℕ := I.filter fun i ↦ (invMap i : ℤ) ∈ B_Z
    refine ⟨B, Finset.filter_subset _ _, ?_, ?_⟩
    · have himg : B.image (fun i ↦ (invMap i : ℤ)) = B_Z := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, B]
        constructor
        · rintro ⟨i, ⟨_, hx⟩, rfl⟩; exact hx
        · intro hx
          have hxAZ : x ∈ A_Z := hAhat_sub (hA'_sub (hB_Z_sub hx))
          rcases Finset.mem_image.mp hxAZ with ⟨m, hmA, rfl⟩
          rcases Finset.mem_image.mp hmA with ⟨i, hiI, rfl⟩
          exact ⟨i, ⟨hiI, hx⟩, rfl⟩
      have hinj : Set.InjOn (fun i ↦ (invMap i : ℤ)) (B : Set ℕ) := by
        intro i₁ hi₁ i₂ hi₂ heq
        exact hinv_inj (Finset.filter_subset _ _ hi₁) (Finset.filter_subset _ _ hi₂)
          (Int.ofNat.inj heq)
      rw [← Finset.card_image_of_injOn hinj, himg]
      exact hB_Z_card
    · have himg : B.image (fun i ↦ (invMap i : ℤ)) = B_Z := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, B]
        constructor
        · rintro ⟨i, ⟨_, hx⟩, rfl⟩; exact hx
        · intro hx
          have hxAZ : x ∈ A_Z := hAhat_sub (hA'_sub (hB_Z_sub hx))
          rcases Finset.mem_image.mp hxAZ with ⟨m, hmA, rfl⟩
          rcases Finset.mem_image.mp hmA with ⟨i, hiI, rfl⟩
          exact ⟨i, ⟨hiI, hx⟩, rfl⟩
      have hinj : Set.InjOn (fun i ↦ (invMap i : ℤ)) (B : Set ℕ) := by
        intro i₁ hi₁ i₂ hi₂ heq
        exact hinv_inj (Finset.filter_subset _ _ hi₁) (Finset.filter_subset _ _ hi₂)
          (Int.ofNat.inj heq)
      have hsum_eq : ∑ b ∈ B, ((b : ZMod q)⁻¹) = ((∑ x ∈ B_Z, x : ℤ) : ZMod q) := by
        rw [← himg, Finset.sum_image (fun i₁ hi₁ i₂ hi₂ heq ↦ hinj hi₁ hi₂ heq)]
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [invMap]
        rw [ZMod.natCast_zmod_val]
      rw [hsum_eq, hzr]
  -- Project `P` onto active coordinates `S = {i | 2 ≤ P.len i ∧ ¬ (q : ℤ) ∣ P.step i}`.
  let S : Finset (Fin d) := Finset.univ.filter fun i ↦ 2 ≤ P.len i ∧ ¬ (q : ℤ) ∣ P.step i
  have h_zero_mem : (0 : ℤ) ∈ P.toFinset := hAhat_in_P 0 (Finset.mem_insert_self 0 Ahat)
  rcases Finset.mem_image.mp h_zero_mem with ⟨ℓ₀, hℓ₀_mem, hℓ₀_eq⟩
  have hℓ₀_lt : ∀ i : Fin d, ℓ₀ i (Finset.mem_univ i) < P.len i := fun i ↦
    Finset.mem_range.mp ((Finset.mem_pi.mp hℓ₀_mem) i (Finset.mem_univ i))
  have h_mod_S : ∀ a ∈ Ahat, ∃ ℓ : Fin d → ℕ, (∀ i, ℓ i < P.len i) ∧
      (a ≡ ∑ i ∈ S, ((ℓ i : ℤ) - (ℓ₀ i (Finset.mem_univ i) : ℤ)) * P.step i [ZMOD q]) := by
    intro a ha
    rcases Finset.mem_image.mp (hAhat_in_P a (Finset.mem_insert_of_mem ha)) with ⟨ℓ, hℓ_mem, hℓ_eq⟩
    have hℓ_lt : ∀ i : Fin d, ℓ i (Finset.mem_univ i) < P.len i := fun i ↦
      Finset.mem_range.mp ((Finset.mem_pi.mp hℓ_mem) i (Finset.mem_univ i))
    refine ⟨fun i ↦ ℓ i (Finset.mem_univ i), hℓ_lt, ?_⟩
    have hdiff : a =
        ∑ i : Fin d,
          ((ℓ i (Finset.mem_univ i) : ℤ) - (ℓ₀ i (Finset.mem_univ i) : ℤ)) * P.step i := by
      have := hℓ₀_eq
      simp only [sub_mul, Finset.sum_sub_distrib]
      linarith [hℓ_eq]
    rw [hdiff]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i ↦ 2 ≤ P.len i ∧ ¬ (q : ℤ) ∣ P.step i)]
    have h_zero_rest :
        (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ (2 ≤ P.len i ∧ ¬ (q : ℤ) ∣ P.step i)),
          ((ℓ i (Finset.mem_univ i) : ℤ) -
            (ℓ₀ i (Finset.mem_univ i) : ℤ)) * P.step i) ≡ 0 [ZMOD q] := by
      refine Finset.sum_induction _ (fun x ↦ x ≡ 0 [ZMOD q]) (fun x y hx hy ↦ ?_) rfl fun i hi ↦ ?_
      · simpa using hx.add hy
      · rw [Finset.mem_filter] at hi
        have hlen_or := not_and_or.mp hi.2
        rcases hlen_or with hlen1 | hdvd
        · have h1 : ℓ i (Finset.mem_univ i) = 0 := by have := hℓ_lt i; omega
          have h2 : ℓ₀ i (Finset.mem_univ i) = 0 := by have := hℓ₀_lt i; omega
          simp [h1, h2]
        · push Not at hdvd
          exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdvd _)
    simpa [S, add_zero] using (Int.ModEq.add_left
      (∑ i ∈ Finset.univ.filter (fun i ↦ 2 ≤ P.len i ∧ ¬ (q : ℤ) ∣ P.step i),
        ((ℓ i (Finset.mem_univ i) : ℤ) - (ℓ₀ i (Finset.mem_univ i) : ℤ)) * P.step i)
      h_zero_rest).symm
  -- Rule out `S.card = 0`.
  have hS_pos : 0 < S.card := by
    by_contra hS0
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have h_sub_one : Ahat.card ≤ 1 := by
      have h_all_zero : ∀ a ∈ Ahat, (a : ZMod q) = 0 := by
        intro a ha
        obtain ⟨ℓ, _, hmod⟩ := h_mod_S a ha
        rw [hS_empty, Finset.sum_empty] at hmod
        simpa using (ZMod.intCast_eq_intCast_iff a 0 q).mpr hmod
      have hinj : Set.InjOn (fun a : ℤ ↦ (a : ZMod q)) (Ahat : Set ℤ) := by
        intro a₁ ha₁ a₂ ha₂ heq
        have h1 := hAZ_lt a₁ (hAhat_sub ha₁)
        have h2 := hAZ_lt a₂ (hAhat_sub ha₂)
        have hmod : a₁ ≡ a₂ [ZMOD q] := (ZMod.intCast_eq_intCast_iff a₁ a₂ q).mp heq
        have h1' : a₁ % (q : ℤ) = a₁ := Int.emod_eq_of_lt h1.1 h1.2
        have h2' : a₂ % (q : ℤ) = a₂ := Int.emod_eq_of_lt h2.1 h2.2
        change a₁ % (q : ℤ) = a₂ % (q : ℤ) at hmod
        linarith
      have hcard_img :
          (Ahat.image (fun a : ℤ ↦ (a : ZMod q))).card ≤ ({0} : Finset (ZMod q)).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr fun a ha ↦
          Finset.mem_singleton.mpr (h_all_zero a ha))
      rw [Finset.card_image_of_injOn hinj] at hcard_img
      simpa using hcard_img
    omega
  -- Case split on `S.card = 1` vs `2 ≤ S.card`.
  by_cases hS1 : S.card = 1
  · rcases Finset.card_eq_one.mp hS1 with ⟨i₀, hi₀_eq⟩
    have hi₀_mem : i₀ ∈ S := by rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
    have hi₀_prop : 2 ≤ P.len i₀ ∧ ¬ (q : ℤ) ∣ P.step i₀ := (Finset.mem_filter.mp hi₀_mem).2
    by_cases hlen_big :
        (δ * (q : ℝ) ^ ε / 2 / (q : ℝ) ^ α - 2) * (q : ℝ) / (8 * (q : ℝ) ^ ε) < (P.len i₀ : ℝ)
    · have hQ_len_ge : (q : ℝ) ≤ (Q_gap.len i₀ : ℝ) := by
        have h1 : (q : ℝ) ≤ c * (s : ℝ) * (P.len i₀ : ℝ) :=
          hd1_q.trans (mul_le_mul_of_nonneg_left hlen_big.le (by positivity))
        exact h1.trans (hQ_hom.2.2 i₀)
      have hQ_len_nat : q ≤ Q_gap.len i₀ := by exact_mod_cast hQ_len_ge
      have hQ_cop : IsCoprime (Q_gap.step i₀) (q : ℤ) := by
        rw [hQ_hom.1 i₀]
        rcases hq_pp with ⟨p, r, hp, hr, hpr⟩
        have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp
        have ha_ne : Ahat.Nonempty := Finset.card_pos.mp (by omega)
        rcases ha_ne with ⟨a, ha⟩
        have ha_cop : Nat.Coprime a.natAbs q := by
          obtain ⟨m, hmA, rfl⟩ := Finset.mem_image.mp (hAhat_sub ha)
          obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hmA
          have hu : IsUnit ((invMap i : ℕ) : ZMod q) := by
            refine isUnit_iff_exists_inv.mpr ⟨(i : ZMod q), ?_⟩
            dsimp [invMap]
            rw [ZMod.natCast_zmod_val, mul_comm]
            exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime i q).mpr (hI_cop i hiI))
          simpa using (ZMod.isUnit_iff_coprime (invMap i) q).mp hu
        have hp_ndvd_a : ¬ (p : ℤ) ∣ a := by
          intro hdvd
          have hp_dvd_q : p ∣ q := hpr ▸ dvd_pow_self p (by omega)
          have hp_dvd_a : p ∣ a.natAbs := Int.natCast_dvd.mp (by simpa using hdvd)
          have hp_dvd_1 : p ∣ Nat.gcd a.natAbs q := Nat.dvd_gcd hp_dvd_a hp_dvd_q
          rw [ha_cop] at hp_dvd_1
          exact hp_nat.not_dvd_one hp_dvd_1
        have hp_ndvd_step : ¬ (p : ℤ) ∣ P.step i₀ := by
          intro hdvd
          obtain ⟨ℓ, _, hmod⟩ := h_mod_S a ha
          rw [hi₀_eq, Finset.sum_singleton] at hmod
          have hp_dvd_q : (p : ℤ) ∣ (q : ℤ) := by
            exact_mod_cast (hpr ▸ dvd_pow_self p (by omega) : p ∣ q)
          have hq_dvd_diff :
              (q : ℤ) ∣ a - ((ℓ i₀ : ℤ) - (ℓ₀ i₀ (Finset.mem_univ i₀) : ℤ)) * P.step i₀ :=
            Int.modEq_iff_dvd.mp hmod.symm
          have hp_dvd_diff :
              (p : ℤ) ∣ a - ((ℓ i₀ : ℤ) - (ℓ₀ i₀ (Finset.mem_univ i₀) : ℤ)) * P.step i₀ :=
            dvd_trans hp_dvd_q hq_dvd_diff
          have hp_dvd_mul :
              (p : ℤ) ∣ ((ℓ i₀ : ℤ) - (ℓ₀ i₀ (Finset.mem_univ i₀) : ℤ)) * P.step i₀ :=
            dvd_mul_of_dvd_right hdvd _
          exact hp_ndvd_a ((dvd_sub_left hp_dvd_mul).mp hp_dvd_diff)
        have hcop_nat : Nat.Coprime (P.step i₀).natAbs q := by
          rw [← hpr]
          exact (hp_nat.coprime_iff_not_dvd.mpr fun hdvd ↦
            hp_ndvd_step (Int.natCast_dvd.mpr hdvd)).symm.pow_right r
        exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop_nat)
      obtain ⟨j, hj_lt, hj_eq⟩ :=
        zmod_ap_covers (by omega) hQ_len_nat Q_gap.base (Q_gap.step i₀) hQ_cop r
      refine lift_res ⟨Q_gap.base + (j : ℤ) * Q_gap.step i₀, ?_, hj_eq⟩
      refine Finset.mem_image.mpr ⟨fun i _ ↦ if i = i₀ then j else 0, ?_, ?_⟩
      · refine Finset.mem_pi.mpr fun i _ ↦ Finset.mem_range.mpr ?_
        split_ifs with hi
        · subst hi; exact hj_lt
        · exact Q_gap.len_pos i
      · have hsum_only : (∑ x : Fin d, ((if x = i₀ then j else 0 : ℕ) : ℤ) * Q_gap.step x) =
            (j : ℤ) * Q_gap.step i₀ := by
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro i _ hi; simp [hi]
          · intro hi; exact absurd (Finset.mem_univ i₀) hi
        rw [hsum_only]
    · push Not at hlen_big
      have hPlen_lt_q : P.len i₀ < q := by
        have h1 : (δ * (q : ℝ) ^ ε / 2 / (q : ℝ) ^ α - 2) ≤ (q : ℝ) ^ ε := by
          have hqα1 : (1 : ℝ) ≤ (q : ℝ) ^ α :=
            Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ q)) hα_pos.le
          have hδ_le : δ * (q : ℝ) ^ ε ≤ 2 * (q : ℝ) ^ ε := hAZ_card_ge.trans hAZ_card_le
          have hdiv : δ * (q : ℝ) ^ ε / 2 / (q : ℝ) ^ α ≤ δ * (q : ℝ) ^ ε / 2 :=
            div_le_self (by positivity) hqα1
          linarith
        have h2 : (P.len i₀ : ℝ) ≤ (q : ℝ) ^ ε * (q : ℝ) / (8 * (q : ℝ) ^ ε) :=
          hlen_big.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 hq_pos.le) (by positivity))
        have h3 : (q : ℝ) ^ ε * (q : ℝ) / (8 * (q : ℝ) ^ ε) = (q : ℝ) / 8 := by
          field_simp [(Real.rpow_pos_of_pos hq_pos ε).ne']
        have : (P.len i₀ : ℝ) < q := by linarith
        exact_mod_cast this
      obtain ⟨T, hT0, hTq, d', hd'⟩ := lem_nbh (q := q) (k := 1) (by omega) (by norm_num)
        (fun _ ↦ P.step i₀) (fun _ ↦ P.len i₀) (fun _ ↦ P.len_pos i₀) (fun _ ↦ by
          have hpow1 : ((((∏ _j : Fin 1, P.len i₀ : ℕ) : ℝ) / (q : ℝ)) ^ (1 / ((1 : ℕ) : ℝ))) =
              (P.len i₀ : ℝ) / (q : ℝ) := by simp
          rw [hpow1]
          have h2q : (2 : ℝ) / (q : ℝ) ≤ 1 :=
            (div_le_one hq_pos).mpr (by exact_mod_cast (by omega : 2 ≤ q))
          calc
            2 * ((P.len i₀ : ℝ) / (q : ℝ)) = (P.len i₀ : ℝ) * (2 / (q : ℝ)) := by ring
            _ ≤ (P.len i₀ : ℝ) * 1 := mul_le_mul_of_nonneg_left h2q (Nat.cast_nonneg _)
            _ = (P.len i₀ : ℝ) := mul_one _)
      have hd'_abs : |(d' 0 : ℝ)| ≤ 2 := by
        have h := (hd' 0).2
        simp only [Fin.prod_univ_one, Nat.cast_one, div_one, Real.rpow_one] at h
        have hP_pos : (0 : ℝ) < P.len i₀ := by exact_mod_cast P.len_pos i₀
        have heq : 2 * ((q : ℝ) / (P.len i₀ : ℝ)) * ((P.len i₀ : ℝ) / (q : ℝ)) = 2 := by
          field_simp [hq_pos.ne', hP_pos.ne']
        linarith
      have hBI_BJ : (2 * (q : ℝ) ^ ε) * (2 * (P.len i₀ : ℝ)) ≤ (q : ℝ) ^ 2 := by
        have hP_le : (P.len i₀ : ℝ) ≤ q := by exact_mod_cast hPlen_lt_q.le
        nlinarith [hhalf_q]
      have h_sol := h_sol_unif hq3 hT0 hTq (B_I := 2 * (q : ℝ) ^ ε)
        (B_J := 2 * (P.len i₀ : ℝ)) (by positivity) hBI_BJ (I := I)
        (fun i hi ↦ by
          have := (Finset.mem_Icc.mp (hI_sub hi)).1
          have h1 : (1 : ℝ) ≤ (q : ℝ) ^ ε :=
            Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ q)) hε0.le
          have : 1 ≤ ⌈(q : ℝ) ^ ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
          omega)
        (fun i hi ↦ le_trans (by exact_mod_cast (Finset.mem_Icc.mp (hI_sub hi)).2)
          (Nat.floor_le (by positivity)))
        (J := Ahat) (fun j₀ hj₀ ↦ hAZ_lt j₀ (hAhat_sub hj₀))
        (fun j₀ hj₀ ↦ by
          obtain ⟨m, hmA, rfl⟩ := Finset.mem_image.mp (hAhat_sub hj₀)
          obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hmA
          refine ⟨i, hiI, ?_⟩
          rw [← ZMod.intCast_eq_intCast_iff]
          push_cast
          dsimp [invMap]
          rw [ZMod.natCast_zmod_val]
          exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime i q).mpr (hI_cop i hiI)))
        (fun j₀ hj₀ ↦ by
          obtain ⟨ℓ, hℓ_lt, hmod⟩ := h_mod_S j₀ hj₀
          rw [hi₀_eq, Finset.sum_singleton] at hmod
          have hT_mod : (T : ℤ) * j₀ ≡
              ((ℓ i₀ : ℤ) - (ℓ₀ i₀ (Finset.mem_univ i₀) : ℤ)) * d' 0 [ZMOD q] :=
            (Int.ModEq.mul_left (T : ℤ) hmod).trans
              (by rw [mul_left_comm]; exact Int.ModEq.mul_left _ (hd' 0).1)
          have hsymm_le : |symmRep q ((T : ℤ) * j₀)| ≤
              |((ℓ i₀ : ℤ) - (ℓ₀ i₀ (Finset.mem_univ i₀) : ℤ)) * d' 0| :=
            abs_symmRep_le_of_modEq (by omega) hT_mod
          have h_cast : (|symmRep q ((T : ℤ) * j₀)| : ℝ) ≤
              |(((ℓ i₀ : ℤ) - (ℓ₀ i₀ (Finset.mem_univ i₀) : ℤ)) * d' 0 : ℝ)| := by
            exact_mod_cast hsymm_le
          have hdiff_abs : |((ℓ i₀ : ℤ) - (ℓ₀ i₀ (Finset.mem_univ i₀) : ℤ) : ℝ)| ≤ P.len i₀ := by
            have hZ : |((ℓ i₀ : ℤ) - (ℓ₀ i₀ (Finset.mem_univ i₀) : ℤ))| ≤ (P.len i₀ : ℤ) := by
              have h1 := hℓ_lt i₀
              have h2 := hℓ₀_lt i₀
              rw [abs_le]; constructor <;> omega
            exact_mod_cast hZ
          calc
            (|symmRep q ((T : ℤ) * j₀)| : ℝ)
              ≤ |((ℓ i₀ : ℤ) - (ℓ₀ i₀ (Finset.mem_univ i₀) : ℤ) : ℝ)| * |(d' 0 : ℝ)| := by
                  simpa [abs_mul] using h_cast
            _ ≤ (P.len i₀ : ℝ) * 2 :=
                mul_le_mul hdiff_abs hd'_abs (abs_nonneg _) (Nat.cast_nonneg _)
            _ = 2 * (P.len i₀ : ℝ) := by ring)
      have h_floor_le : ((2 * ⌊(2 * (q : ℝ) ^ ε) * (2 * (P.len i₀ : ℝ)) / (q : ℝ)⌋₊ + 2 : ℕ) : ℝ) ≤
          δ * (q : ℝ) ^ ε / 2 / (q : ℝ) ^ α := by
        have hfl : (⌊(2 * (q : ℝ) ^ ε) * (2 * (P.len i₀ : ℝ)) / (q : ℝ)⌋₊ : ℝ) ≤
            (2 * (q : ℝ) ^ ε) * (2 * (P.len i₀ : ℝ)) / (q : ℝ) := Nat.floor_le (by positivity)
        have hqε_ne : (q : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos hq_pos ε).ne'
        have hmul : (2 * (q : ℝ) ^ ε) * (2 * (P.len i₀ : ℝ)) / (q : ℝ) ≤
            (δ * (q : ℝ) ^ ε / 2 / (q : ℝ) ^ α - 2) / 2 := by
          have h1 : (4 * (q : ℝ) ^ ε / (q : ℝ)) * (P.len i₀ : ℝ) ≤
              (4 * (q : ℝ) ^ ε / (q : ℝ)) *
                ((δ * (q : ℝ) ^ ε / 2 / (q : ℝ) ^ α - 2) * (q : ℝ) / (8 * (q : ℝ) ^ ε)) :=
            mul_le_mul_of_nonneg_left hlen_big (by positivity)
          have heq1 : (4 * (q : ℝ) ^ ε / (q : ℝ)) * (P.len i₀ : ℝ) =
              (2 * (q : ℝ) ^ ε) * (2 * (P.len i₀ : ℝ)) / (q : ℝ) := by ring
          have heq2 : (4 * (q : ℝ) ^ ε / (q : ℝ)) *
              ((δ * (q : ℝ) ^ ε / 2 / (q : ℝ) ^ α - 2) * (q : ℝ) / (8 * (q : ℝ) ^ ε)) =
              (δ * (q : ℝ) ^ ε / 2 / (q : ℝ) ^ α - 2) / 2 := by
            field_simp [hq_pos.ne', hqε_ne]
            ring
          rw [heq1, heq2] at h1
          exact h1
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        calc
          (2 : ℝ) * (⌊(2 * (q : ℝ) ^ ε) * (2 * (P.len i₀ : ℝ)) / (q : ℝ)⌋₊ : ℝ) + 2
            ≤ 2 * ((δ * (q : ℝ) ^ ε / 2 / (q : ℝ) ^ α - 2) / 2) + 2 := by
              gcongr
              exact hfl.trans hmul
          _ = δ * (q : ℝ) ^ ε / 2 / (q : ℝ) ^ α := by ring
      have h_contra : (Ahat.card : ℝ) ≤ δ * (q : ℝ) ^ ε / 2 := by
        have h_nonneg : 0 ≤ δ * (q : ℝ) ^ ε / 2 / (q : ℝ) ^ α := by positivity
        calc
          (Ahat.card : ℝ) ≤
              ((2 * ⌊(2 * (q : ℝ) ^ ε) * (2 * (P.len i₀ : ℝ)) / (q : ℝ)⌋₊ + 2 : ℕ) : ℝ) *
              Real.exp (C * Real.log q / Real.log (Real.log q)) := h_sol
          _ ≤ (δ * (q : ℝ) ^ ε / 2 / (q : ℝ) ^ α) * (q : ℝ) ^ α :=
              mul_le_mul h_floor_le hwig_q (Real.exp_pos _).le h_nonneg
          _ = δ * (q : ℝ) ^ ε / 2 := div_mul_cancel₀ _ (Real.rpow_pos_of_pos hq_pos α).ne'
      have hδq : 0 < δ * (q : ℝ) ^ ε := by positivity
      have h_lt : δ * (q : ℝ) ^ ε / 2 < 3 * (δ * (q : ℝ) ^ ε) / 4 := by linarith only [hδq]
      exact absurd (hAhat_ge.trans h_contra) (not_le_of_gt h_lt)
  · -- Case `2 ≤ S.card`: contradict `hAhat_ge` via `thm_main_prime_large_dim`.
    have hS_ge2 : 2 ≤ S.card := by omega
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by
      have : (1 : ℝ) < (A_Z.card : ℝ) ^ η :=
        Real.one_lt_rpow (by linarith only [hAZ4, hAZ_card_ge]) hη0
      linarith only [hs_eta, this]
    exact False.elim (thm_main_prime_large_dim hδ hε0 hc hq3 hwig_q hhalf_q hd2_q hs16
      hs_ge1
      (fun {q' T'} h1 h2 h3 {BI BJ} h5 h6 {I'} h7 h8 {J'} h9 h10 h11 ↦
        h_sol_unif h1 h2 h3 h5 h6 h7 h8 h9 h10 h11)
      hI_sub hI_cop hAZ_sub hAZ_lt hAZ_card_ge hAZ_card_le hAhat_sub hAhat_ge
      (fun j₀ hj₀ ↦ by
        obtain ⟨m, hmA, rfl⟩ := Finset.mem_image.mp (hAhat_sub hj₀)
        obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hmA
        refine ⟨i, hiI, ?_⟩
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        dsimp [invMap]
        rw [ZMod.natCast_zmod_val]
        exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime i q).mpr (hI_cop i hiI)))
      hd_le hA'_sub hQ_hom hQ_sums rfl hS_ge2 hℓ₀_lt h_mod_S)

/-- **Theorem 3.1 (`thm:main`, `conlon_2025.tex:317-373`)** for prime moduli `q` (special case
of `thm_main`). -/
theorem thm_main_prime (hCFP : HomogeneousAPBuildHyp) {δ ε : ℝ} (hδ : 0 < δ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → Nat.Prime q →
      ∀ I : Finset ℕ, I ⊆ Finset.Icc ⌈(q : ℝ) ^ ε⌉₊ ⌊2 * (q : ℝ) ^ ε⌋₊ →
        (∀ i ∈ I, Nat.Coprime i q) → δ * (q : ℝ) ^ ε ≤ (I.card : ℝ) →
        ∀ r : ZMod q, ∃ B ⊆ I, B.card ≤ ⌊(q : ℝ) ^ (ε / 2)⌋₊ ∧
          ∑ b ∈ B, ((b : ZMod q)⁻¹) = r := by
  obtain ⟨Q, hQ⟩ := thm_main hCFP hδ hε0 hε1
  exact ⟨Q, fun q hq hqp ↦ hQ q hq hqp.isPrimePow⟩

end Papers.arxiv_2404_16016
