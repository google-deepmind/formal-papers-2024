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
public import Papers.arxiv_2404_16016.ModularInverses
public import Papers.arxiv_2404_16016.ModularInversesThm
public import Papers.arxiv_2404_16016.Absorption

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Explicit & Main Counting Theorems (Sections 1 & 4)

Formalization of Theorem 4.1 (`thm:main-count-explicit`) and Theorem 1.1 (`thm:main-count`)
of `arXiv:2404.16016v2`:

* `PrimePowerModInvHyp`: Theorem 3.1 (`thm:main`) for prime-power moduli `q` (the prime case
  `Nat.Prime q` is proved `sorry`-free in `thm_main_prime`).
* `limitConst_optEnt_le`: `limitConst c * n ≤ optEnt c n` for all `c > 0`, `n ≥ 1`.
* `limitMean_riemannSum_upper`: uniform unimodal Riemann-sum upper bound on
  `∑ m ∈ Icc 1 n, optProb c m n / m`.
* `thm_main_count_explicit`: Theorem 4.1 (`thm:main-count-explicit`).
* `thm_main_count`: Theorem 1.1 (`thm:main-count`), matching upper and lower asymptotics.
-/

public section

open Filter Finset Real MeasureTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2404_16016

/-- **Theorem 3.1 (`thm:main`) for prime-power moduli `q`**:
for `δ > 0` and `0 < ε < 1`, there exists `Q` such that for every prime power `q ≥ Q` and every
subset `I ⊆ [q^ε, 2 q^ε]` of cardinality `≥ δ q^ε` with elements coprime to `q`, every residue
`r : ZMod q` is a sum of inverses of at most `⌊q^{ε/2}⌋` elements of `I`.
(The prime case `Nat.Prime q` is proved `sorry`-free from `HomogeneousAPBuildHyp` in
`thm_main_prime`.) -/
@[expose] def PrimePowerModInvHyp : Prop :=
  ∀ {δ ε : ℝ}, 0 < δ → 0 < ε → ε < 1 →
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → IsPrimePow q →
      ∀ I : Finset ℕ, I ⊆ Finset.Icc ⌈(q : ℝ) ^ ε⌉₊ ⌊2 * (q : ℝ) ^ ε⌋₊ →
        (∀ i ∈ I, Nat.Coprime i q) → δ * (q : ℝ) ^ ε ≤ (I.card : ℝ) →
        ∀ r : ZMod q, ∃ B ⊆ I, B.card ≤ ⌊(q : ℝ) ^ (ε / 2)⌋₊ ∧
          ∑ b ∈ B, ((b : ZMod q)⁻¹) = r

/-- For `c > 0` and `n ≥ 1`, the limiting entropy integral `limitConst c * n` is at most
`optEnt c n` (since `y ↦ binEnt2 (1 / (1 + exp (c / y)))` is monotone increasing on `(0, 1]`). -/
theorem limitConst_optEnt_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    limitConst c * n ≤ optEnt c n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let g : ℝ → ℝ := fun y ↦ binEnt2 (1 / (1 + Real.exp (c / y)))
  have hg_mono : MonotoneOn g (Set.Ioc 0 1) := by
    intro y₁ hy₁ y₂ hy₂ hy
    have hdiv : c / y₂ ≤ c / y₁ := div_le_div_of_nonneg_left hc.le hy₁.1 hy
    have hexp : 1 + Real.exp (c / y₂) ≤ 1 + Real.exp (c / y₁) := by gcongr
    have hp_le : 1 / (1 + Real.exp (c / y₁)) ≤ 1 / (1 + Real.exp (c / y₂)) :=
      one_div_le_one_div_of_le (by positivity) hexp
    have hp1_half : 1 / (1 + Real.exp (c / y₁)) ≤ 1 / 2 := by
      rw [one_div_le (by positivity) (by norm_num)]
      have h1 : 1 ≤ Real.exp (c / y₁) := Real.one_le_exp (div_nonneg hc.le hy₁.1.le)
      linarith
    have hp2_half : 1 / (1 + Real.exp (c / y₂)) ≤ 1 / 2 := by
      rw [one_div_le (by positivity) (by norm_num)]
      have h1 : 1 ≤ Real.exp (c / y₂) := Real.one_le_exp (div_nonneg hc.le hy₂.1.le)
      linarith
    exact binEnt2_monoOn_half ⟨by positivity, hp1_half⟩ ⟨by positivity, hp2_half⟩ hp_le
  have hint := limitConst_intervalIntegrable hc
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) / n
  have hint_sub : ∀ k ∈ Finset.range n, IntervalIntegrable g volume (f k) (f (k + 1)) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le (by dsimp [f]; gcongr; linarith), Set.uIcc_of_le zero_le_one]
    refine Set.Icc_subset_Icc (by dsimp [f]; positivity) ?_
    dsimp [f]
    rw [div_le_one hn_pos]
    exact_mod_cast (by omega : k + 1 ≤ n)
  have hpiece : ∀ k ∈ Finset.range n,
      ∫ y in f k..f (k + 1), g y ≤ (1 / (n : ℝ)) * binEnt2 (optProb c (k + 1) n) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hfk_le : f k ≤ f (k + 1) := by dsimp [f]; gcongr; linarith
    have hfk1_mem : f (k + 1) ∈ Set.Ioc (0 : ℝ) 1 := by
      dsimp [f]
      refine ⟨div_pos (by positivity) hn_pos, ?_⟩
      rw [div_le_one hn_pos]
      exact_mod_cast (by omega : k + 1 ≤ n)
    have hle_on : ∀ y ∈ Set.Ioc (f k) (f (k + 1)), g y ≤ g (f (k + 1)) := by
      intro y hy
      have hy_pos : 0 < y := lt_of_le_of_lt (by dsimp [f]; positivity) hy.1
      have hy_le1 : y ≤ 1 := hy.2.trans hfk1_mem.2
      exact hg_mono ⟨hy_pos, hy_le1⟩ hfk1_mem hy.2
    have hconst_eq : g (f (k + 1)) = binEnt2 (optProb c (k + 1) n) := by
      dsimp [g, f]
      rw [optProb_def]
      congr 2
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn_pos.ne', hk1]
    have h_ae : ∀ᵐ y ∂volume.restrict (Set.Ioc (f k) (f (k + 1))), g y ≤ g (f (k + 1)) :=
      (ae_restrict_mem measurableSet_Ioc).mono hle_on
    calc
      ∫ y in f k..f (k + 1), g y
        = ∫ y in Set.Ioc (f k) (f (k + 1)), g y :=
            intervalIntegral.integral_of_le hfk_le
      _ ≤ ∫ _y in Set.Ioc (f k) (f (k + 1)), g (f (k + 1)) :=
            setIntegral_mono_ae_restrict (hint_sub k hk).1
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) h_ae
      _ = ∫ _y in f k..f (k + 1), g (f (k + 1)) :=
            (intervalIntegral.integral_of_le hfk_le).symm
      _ = (f (k + 1) - f k) * g (f (k + 1)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = (1 / (n : ℝ)) * binEnt2 (optProb c (k + 1) n) := by
          rw [hconst_eq]
          dsimp [f]
          push_cast
          ring_nf
  have hsum_int : limitConst c ≤ (1 / (n : ℝ)) * optEnt c n := by
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals (a := f) (n := n)
      fun k hk ↦ hint_sub k (Finset.mem_range.mpr hk)
    have hf0 : f 0 = 0 := by simp [f]
    have hfn : f n = 1 := by simp [f, hn_pos.ne']
    rw [hf0, hfn] at hsplit
    have hsum_ent : (∑ k ∈ Finset.range n, (1 / (n : ℝ)) * binEnt2 (optProb c (k + 1) n)) =
        (1 / (n : ℝ)) * optEnt c n := by
      rw [← Finset.mul_sum, optEnt_def]
      congr 1
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hk⟩
      · intro k₁ _ k₂ _ h; omega
      · intro m hm; rw [Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    calc
      limitConst c = ∫ y in (0 : ℝ)..1, g y := limitConst_def c
      _ = ∑ k ∈ Finset.range n, ∫ y in f k..f (k + 1), g y := hsplit.symm
      _ ≤ ∑ k ∈ Finset.range n, (1 / (n : ℝ)) * binEnt2 (optProb c (k + 1) n) :=
          Finset.sum_le_sum hpiece
      _ = (1 / (n : ℝ)) * optEnt c n := hsum_ent
  have hmul := mul_le_mul_of_nonneg_right hsum_int hn_pos.le
  calc
    limitConst c * n ≤ ((1 / (n : ℝ)) * optEnt c n) * n := hmul
    _ = optEnt c n := by field_simp [hn_pos.ne']

/-- Helper: `φ(t) = t / (1 + exp t)` is unimodal on `[0, ∞)` and bounded by `1 / exp 1`. -/
private lemma phi_unimodal :
    ∃ t₀ ∈ Set.Icc (1 : ℝ) 2,
      MonotoneOn (fun t : ℝ ↦ t / (1 + Real.exp t)) (Set.Icc 0 t₀) ∧
      AntitoneOn (fun t : ℝ ↦ t / (1 + Real.exp t)) (Set.Ici t₀) ∧
      ∀ t ≥ 0, t / (1 + Real.exp t) ≤ 1 / Real.exp 1 := by
  let ψ : ℝ → ℝ := fun t ↦ 1 + (1 - t) * Real.exp t
  have hψ_cont : Continuous ψ := by fun_prop
  have hψ1 : (0 : ℝ) < ψ 1 := by simp [ψ]
  have hψ2 : ψ 2 < 0 := by
    dsimp [ψ]
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2)
    hψ_cont.continuousOn ⟨hψ2.le, hψ1.le⟩
  have hψ_anti : AntitoneOn ψ (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hψ_cont.continuousOn
      (by fun_prop : Differentiable ℝ ψ).differentiableOn
    intro t ht
    have ht0 : 0 ≤ t := (interior_subset ht : 0 ≤ t)
    have hderiv : HasDerivAt ψ (-t * Real.exp t) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have h2 := h1.mul (Real.hasDerivAt_exp t)
      have h3 := (hasDerivAt_const t (1 : ℝ)).add h2
      convert h3 using 1
      ring
    rw [hderiv.deriv]
    nlinarith [Real.exp_pos t]
  refine ⟨t₀, ht₀_mem, ?_, ?_, ?_⟩
  · apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀)
    · exact (continuous_id.div (by fun_prop)
        fun t ↦ (by positivity : (1 + Real.exp t) ≠ 0)).continuousOn
    · exact (differentiable_id.div (by fun_prop)
        fun t ↦ (by positivity : (1 + Real.exp t) ≠ 0)).differentiableOn
    · intro t ht
      have hmem := interior_subset ht
      have ht_le : t ≤ t₀ := hmem.2
      have ht0 : 0 ≤ t := hmem.1
      have hderiv : HasDerivAt (fun x : ℝ ↦ x / (1 + Real.exp x))
          (ψ t / (1 + Real.exp t) ^ 2) t := by
        have h := (hasDerivAt_id t).div ((hasDerivAt_const t 1).add (Real.hasDerivAt_exp t))
          (by positivity : (1 + Real.exp t) ≠ 0)
        convert h using 1
        · ext x; rfl
        · simp only [ψ, id_eq, Pi.add_apply]; ring
      rw [hderiv.deriv]
      have ht₀_nn : (0 : ℝ) ≤ t₀ := by linarith [ht₀_mem.1]
      have hψ_ge : 0 ≤ ψ t := ht₀_eq ▸ hψ_anti ht0 ht₀_nn ht_le
      positivity
  · apply antitoneOn_of_deriv_nonpos (convex_Ici t₀)
    · exact (continuous_id.div (by fun_prop)
        fun t ↦ (by positivity : (1 + Real.exp t) ≠ 0)).continuousOn
    · exact (differentiable_id.div (by fun_prop)
        fun t ↦ (by positivity : (1 + Real.exp t) ≠ 0)).differentiableOn
    · intro t ht
      have ht_ge : t₀ ≤ t := (interior_subset ht : t₀ ≤ t)
      have hderiv : HasDerivAt (fun x : ℝ ↦ x / (1 + Real.exp x))
          (ψ t / (1 + Real.exp t) ^ 2) t := by
        have h := (hasDerivAt_id t).div ((hasDerivAt_const t 1).add (Real.hasDerivAt_exp t))
          (by positivity : (1 + Real.exp t) ≠ 0)
        convert h using 1
        · ext x; rfl
        · simp only [ψ, id_eq, Pi.add_apply]; ring
      rw [hderiv.deriv]
      have ht₀_nn : (0 : ℝ) ≤ t₀ := by linarith [ht₀_mem.1]
      have ht_nn : (0 : ℝ) ≤ t := le_trans ht₀_nn ht_ge
      have hψ_le : ψ t ≤ 0 := ht₀_eq ▸ hψ_anti ht₀_nn ht_nn ht_ge
      exact div_nonpos_of_nonpos_of_nonneg hψ_le (sq_nonneg _)
  · intro t ht
    have h_exp : t ≤ Real.exp (t - 1) := by
      have := Real.add_one_le_exp (t - 1)
      linarith
    have hmul : t * Real.exp 1 ≤ Real.exp t := by
      calc
        t * Real.exp 1 ≤ Real.exp (t - 1) * Real.exp 1 := by gcongr
        _ = Real.exp t := by rw [← Real.exp_add]; ring_nf
    have hexp_le : t * Real.exp 1 ≤ 1 + Real.exp t := by linarith
    rw [div_le_div_iff₀ (by positivity) (Real.exp_pos 1)]
    linarith

/-- Uniform unimodal Riemann-sum upper bound on `∑ m ∈ Icc 1 n, optProb c m n / m`. -/
theorem limitMean_riemannSum_upper {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, optProb c m n / m ≤
      limitMean c + 2 / (c * Real.exp 1 * n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨t₀, ht₀_mem, hmono, hanti, hphi_ub⟩ := phi_unimodal
  have ht₀_pos : 0 < t₀ := by linarith [ht₀_mem.1]
  let g : ℝ → ℝ := fun y ↦ 1 / (y * (1 + Real.exp (c / y)))
  let M : ℝ := 1 / (c * Real.exp 1)
  have hM_nn : 0 ≤ M := by positivity
  have hg_nn : ∀ y, 0 < y → 0 ≤ g y := fun y hy ↦ by dsimp [g]; positivity
  have hg_ub : ∀ y, 0 < y → g y ≤ M := fun y hy ↦ by
    have heq : g y = (1 / c) * ((c / y) / (1 + Real.exp (c / y))) := by
      dsimp [g]; field_simp [hc.ne', hy.ne']
    rw [heq]
    calc
      (1 / c) * ((c / y) / (1 + Real.exp (c / y)))
        ≤ (1 / c) * (1 / Real.exp 1) :=
          mul_le_mul_of_nonneg_left (hphi_ub (c / y) (div_nonneg hc.le hy.le)) (by positivity)
      _ = M := by dsimp [M]; ring
  let a : ℝ := c / t₀
  have ha_pos : 0 < a := div_pos hc ht₀_pos
  have hg_mono : MonotoneOn g (Set.Ioc 0 a) := by
    intro y₁ hy₁ y₂ hy₂ hy
    have heq1 : g y₁ = (1 / c) * ((c / y₁) / (1 + Real.exp (c / y₁))) := by
      dsimp [g]; field_simp [hc.ne', hy₁.1.ne']
    have heq2 : g y₂ = (1 / c) * ((c / y₂) / (1 + Real.exp (c / y₂))) := by
      dsimp [g]; field_simp [hc.ne', hy₂.1.ne']
    rw [heq1, heq2]
    have hdiv : c / y₂ ≤ c / y₁ := div_le_div_of_nonneg_left hc.le hy₁.1 hy
    have h1_ge : t₀ ≤ c / y₁ := by
      rw [le_div_iff₀ hy₁.1]
      have := (le_div_iff₀ ht₀_pos).mp hy₁.2
      linarith
    have h2_ge : t₀ ≤ c / y₂ := by
      rw [le_div_iff₀ hy₂.1]
      have := (le_div_iff₀ ht₀_pos).mp hy₂.2
      linarith
    exact mul_le_mul_of_nonneg_left (hanti h2_ge h1_ge hdiv) (by positivity)
  have hg_anti : AntitoneOn g (Set.Ici a) := by
    intro y₁ hy₁ y₂ hy₂ hy
    have hy₁_pos : 0 < y₁ := lt_of_lt_of_le ha_pos hy₁
    have hy₂_pos : 0 < y₂ := lt_of_lt_of_le ha_pos hy₂
    have heq1 : g y₁ = (1 / c) * ((c / y₁) / (1 + Real.exp (c / y₁))) := by
      dsimp [g]; field_simp [hc.ne', hy₁_pos.ne']
    have heq2 : g y₂ = (1 / c) * ((c / y₂) / (1 + Real.exp (c / y₂))) := by
      dsimp [g]; field_simp [hc.ne', hy₂_pos.ne']
    rw [heq1, heq2]
    have hdiv : c / y₂ ≤ c / y₁ := div_le_div_of_nonneg_left hc.le hy₁_pos hy
    have h1_le : c / y₁ ≤ t₀ := by
      rw [div_le_iff₀ hy₁_pos]
      have := (div_le_iff₀ ht₀_pos).mp hy₁
      linarith
    have h2_le : c / y₂ ≤ t₀ := by
      rw [div_le_iff₀ hy₂_pos]
      have := (div_le_iff₀ ht₀_pos).mp hy₂
      linarith
    exact mul_le_mul_of_nonneg_left
      (hmono ⟨div_nonneg hc.le hy₂_pos.le, h2_le⟩ ⟨div_nonneg hc.le hy₁_pos.le, h1_le⟩ hdiv)
      (by positivity)
  have hint := limitMean_intervalIntegrable hc
  let k₀ : ℕ := min n ⌊a * n⌋₊
  have hk₀_le : k₀ ≤ n := min_le_left _ _
  have hint_sub : ∀ (x y : ℝ), 0 ≤ x → x ≤ y → y ≤ 1 → IntervalIntegrable g volume x y := by
    intro x y hx hxy hy
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le hxy, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc hx hy
  have hsum_eq : ∑ m ∈ Finset.Icc 1 n, optProb c m n / m =
      ∑ m ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * g ((m : ℝ) / n) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
    dsimp [g]
    rw [optProb_def]
    field_simp [hn_pos.ne', hm_pos.ne']
  rw [hsum_eq]
  have h_left : ∑ m ∈ Finset.Icc 1 (k₀ - 1), (1 / (n : ℝ)) * g ((m : ℝ) / n) ≤
      ∫ y in (0 : ℝ)..((k₀ : ℝ) / n), g y := by
    by_cases hk1 : k₀ ≤ 1
    · have : Finset.Icc 1 (k₀ - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty]
      exact intervalIntegral.integral_nonneg (by positivity) fun y hy ↦ by
        by_cases hy0 : y = 0
        · subst hy0; simp [g]
        · exact hg_nn y (lt_of_le_of_ne hy.1 (Ne.symm hy0))
    · have hk_gt1 : 1 < k₀ := not_le.mp hk1
      have hk_a : (k₀ : ℝ) / n ≤ a := by
        rw [div_le_iff₀ hn_pos]
        exact le_trans (by exact_mod_cast min_le_right n ⌊a * n⌋₊) (Nat.floor_le (by positivity))
      have hterm : ∀ m ∈ Finset.Icc 1 (k₀ - 1),
          (1 / (n : ℝ)) * g ((m : ℝ) / n) ≤
            ∫ y in ((m : ℝ) / n)..(((m + 1 : ℕ) : ℝ) / n), g y := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm.1
        have hle_on : ∀ y ∈ Set.Icc ((m : ℝ) / n) (((m + 1 : ℕ) : ℝ) / n),
            g ((m : ℝ) / n) ≤ g y := by
          intro y hy
          have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hm_pos hn_pos) hy.1
          have hy_le_a : y ≤ a := by
            have hm1_le : ((m + 1 : ℕ) : ℝ) / n ≤ (k₀ : ℝ) / n := by
              gcongr; exact_mod_cast (by omega : m + 1 ≤ k₀)
            exact hy.2.trans (hm1_le.trans hk_a)
          exact hg_mono ⟨div_pos hm_pos hn_pos, (div_le_div_of_nonneg_right
            (by exact_mod_cast (by omega : m ≤ k₀)) hn_pos.le).trans hk_a⟩ ⟨hy_pos, hy_le_a⟩ hy.1
        have hint_m : IntervalIntegrable g volume ((m : ℝ) / n) (((m + 1 : ℕ) : ℝ) / n) :=
          hint_sub _ _ (by positivity) (by gcongr; linarith)
            ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : m + 1 ≤ n)))
        calc
          (1 / (n : ℝ)) * g ((m : ℝ) / n)
            = (((m + 1 : ℕ) : ℝ) / n - (m : ℝ) / n) * g ((m : ℝ) / n) := by
                push_cast; ring_nf
          _ = ∫ _y in ((m : ℝ) / n)..(((m + 1 : ℕ) : ℝ) / n), g ((m : ℝ) / n) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ ∫ y in ((m : ℝ) / n)..(((m + 1 : ℕ) : ℝ) / n), g y :=
                intervalIntegral.integral_mono_on (by gcongr; linarith) intervalIntegrable_const
                  hint_m hle_on
      have hsum_adj : ∑ m ∈ Finset.Icc 1 (k₀ - 1),
          ∫ y in ((m : ℝ) / n)..(((m + 1 : ℕ) : ℝ) / n), g y =
          ∫ y in (1 / (n : ℝ))..((k₀ : ℝ) / n), g y := by
        let f : ℕ → ℝ := fun j ↦ ((1 + j : ℕ) : ℝ) / n
        have hbij : ∑ m ∈ Finset.Icc 1 (k₀ - 1),
            ∫ y in ((m : ℝ) / n)..(((m + 1 : ℕ) : ℝ) / n), g y =
            ∑ j ∈ Finset.range (k₀ - 1), ∫ y in f j..f (j + 1), g y := by
          refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
          · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m hm; rw [Finset.mem_Icc] at hm
            dsimp [f]
            congr 2
            · exact_mod_cast (by omega : m = 1 + (m - 1))
            · exact_mod_cast (by omega : m + 1 = 1 + (m - 1 + 1))
        rw [hbij]
        have hsplit := intervalIntegral.sum_integral_adjacent_intervals (a := f) (n := k₀ - 1)
          fun j hj ↦ hint_sub _ _ (by dsimp [f]; positivity)
            (by dsimp [f]; gcongr; linarith)
            (by dsimp [f]; rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 + (j + 1) ≤ n))
        have hf0 : f 0 = 1 / (n : ℝ) := by simp [f]
        have hfk : f (k₀ - 1) = (k₀ : ℝ) / n := by
          dsimp [f]; congr 1; exact_mod_cast (by omega : 1 + (k₀ - 1) = k₀)
        rwa [hf0, hfk] at hsplit
      have hint_0_1n : 0 ≤ ∫ y in (0 : ℝ)..(1 / (n : ℝ)), g y :=
        intervalIntegral.integral_nonneg (by positivity) fun y hy ↦ by
          by_cases hy0 : y = 0
          · subst hy0; simp [g]
          · exact hg_nn y (lt_of_le_of_ne hy.1 (Ne.symm hy0))
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub 0 (1 / n) le_rfl (by positivity) ((div_le_one hn_pos).mpr (by exact_mod_cast hn)))
        (hint_sub (1 / n) ((k₀ : ℝ) / n) (by positivity) (by gcongr; exact_mod_cast hk_gt1.le)
          ((div_le_one hn_pos).mpr (by exact_mod_cast hk₀_le)))
      calc
        ∑ m ∈ Finset.Icc 1 (k₀ - 1), (1 / (n : ℝ)) * g ((m : ℝ) / n)
          ≤ ∑ m ∈ Finset.Icc 1 (k₀ - 1), ∫ y in ((m : ℝ) / n)..(((m + 1 : ℕ) : ℝ) / n), g y :=
              Finset.sum_le_sum hterm
        _ = ∫ y in (1 / (n : ℝ))..((k₀ : ℝ) / n), g y := hsum_adj
        _ ≤ ∫ y in (0 : ℝ)..((k₀ : ℝ) / n), g y := by linarith
  have h_mid : ∀ m ∈ Finset.Icc 1 n,
      (1 / (n : ℝ)) * g ((m : ℝ) / n) ≤ 1 / (c * Real.exp 1 * n) := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
    calc
      (1 / (n : ℝ)) * g ((m : ℝ) / n) ≤ (1 / (n : ℝ)) * M :=
          mul_le_mul_of_nonneg_left (hg_ub _ (div_pos hm_pos hn_pos)) (by positivity)
      _ = 1 / (c * Real.exp 1 * n) := by dsimp [M]; ring
  by_cases hkn : n ≤ k₀ + 1
  · -- Only `Icc 1 (k₀ - 1)` plus at most two terms (`k₀` and `k₀ + 1` intersected with `Icc 1 n`).
    have hsub : Finset.Icc 1 n ⊆
        Finset.Icc 1 (k₀ - 1) ∪ ({k₀, k₀ + 1} : Finset ℕ).filter (· ∈ Finset.Icc 1 n) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      by_cases hm_lt : m ≤ k₀ - 1
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hm.1, hm_lt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨by simp only [Finset.mem_insert, Finset.mem_singleton]; omega, Finset.mem_Icc.mpr hm⟩)
    have hsum_le : ∑ m ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * g ((m : ℝ) / n) ≤
        ∑ m ∈ Finset.Icc 1 (k₀ - 1), (1 / (n : ℝ)) * g ((m : ℝ) / n) +
          ∑ m ∈ ({k₀, k₀ + 1} : Finset ℕ).filter (· ∈ Finset.Icc 1 n),
            (1 / (n : ℝ)) * g ((m : ℝ) / n) := by
      let s₁ := Finset.Icc 1 (k₀ - 1)
      let s₂ := ({k₀, k₀ + 1} : Finset ℕ).filter (· ∈ Finset.Icc 1 n)
      have hsub_s₂ : (s₁ ∪ s₂) \ s₁ ⊆ s₂ := fun m hm ↦ by
        rw [Finset.mem_sdiff, Finset.mem_union] at hm
        exact hm.1.resolve_left hm.2
      have hle_s₂ : ∑ m ∈ (s₁ ∪ s₂) \ s₁, (1 / (n : ℝ)) * g ((m : ℝ) / n) ≤
          ∑ m ∈ s₂, (1 / (n : ℝ)) * g ((m : ℝ) / n) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_s₂ fun m hm _ ↦ by
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).2).1
          exact mul_nonneg (by positivity) (hg_nn _ (div_pos (Nat.cast_pos.mpr hm1) hn_pos))
      calc
        ∑ m ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * g ((m : ℝ) / n)
          ≤ ∑ m ∈ s₁ ∪ s₂, (1 / (n : ℝ)) * g ((m : ℝ) / n) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ by
              by_cases hm0 : m = 0
              · subst hm0; simp [g]
              · exact mul_nonneg (by positivity)
                  (hg_nn _ (div_pos (Nat.cast_pos.mpr (by omega)) hn_pos))
        _ = ∑ m ∈ s₁, (1 / (n : ℝ)) * g ((m : ℝ) / n) +
              ∑ m ∈ (s₁ ∪ s₂) \ s₁, (1 / (n : ℝ)) * g ((m : ℝ) / n) := by
            have hsd : ∑ m ∈ (s₁ ∪ s₂) \ s₁, (1 / (n : ℝ)) * g ((m : ℝ) / n) +
                ∑ m ∈ s₁, (1 / (n : ℝ)) * g ((m : ℝ) / n) =
                ∑ m ∈ s₁ ∪ s₂, (1 / (n : ℝ)) * g ((m : ℝ) / n) :=
              Finset.sum_sdiff Finset.subset_union_left
            linarith
        _ ≤ _ := by linarith [hle_s₂]
    have hrem : ∑ m ∈ ({k₀, k₀ + 1} : Finset ℕ).filter (· ∈ Finset.Icc 1 n),
        (1 / (n : ℝ)) * g ((m : ℝ) / n) ≤ 2 / (c * Real.exp 1 * n) := by
      calc
        ∑ m ∈ ({k₀, k₀ + 1} : Finset ℕ).filter (· ∈ Finset.Icc 1 n),
            (1 / (n : ℝ)) * g ((m : ℝ) / n)
          ≤ ∑ _m ∈ ({k₀, k₀ + 1} : Finset ℕ).filter (· ∈ Finset.Icc 1 n),
              1 / (c * Real.exp 1 * n) :=
            Finset.sum_le_sum fun m hm ↦ h_mid m (Finset.mem_filter.mp hm).2
        _ = ((({k₀, k₀ + 1} : Finset ℕ).filter (· ∈ Finset.Icc 1 n)).card : ℝ) *
              (1 / (c * Real.exp 1 * n)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (1 / (c * Real.exp 1 * n)) := by
            gcongr
            exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_le_two
        _ = 2 / (c * Real.exp 1 * n) := by ring
    have hint_k_1 : 0 ≤ ∫ y in ((k₀ : ℝ) / n)..1, g y :=
      intervalIntegral.integral_nonneg ((div_le_one hn_pos).mpr (by exact_mod_cast hk₀_le))
        fun y hy ↦ by
          by_cases hy0 : y = 0
          · subst hy0; simp [g]
          · exact hg_nn y (lt_of_le_of_ne (le_trans (by positivity) hy.1) (Ne.symm hy0))
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 0 ((k₀ : ℝ) / n) le_rfl (by positivity)
        ((div_le_one hn_pos).mpr (by exact_mod_cast hk₀_le)))
      (hint_sub ((k₀ : ℝ) / n) 1 (by positivity)
        ((div_le_one hn_pos).mpr (by exact_mod_cast hk₀_le)) le_rfl)
    rw [limitMean_def]
    change ∑ m ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * g ((m : ℝ) / n) ≤
      (∫ y in (0 : ℝ)..1, g y) + 2 / (c * Real.exp 1 * n)
    linarith [h_left, hsum_le, hrem, hint_k_1, hadd]
  · have hkn_gt : k₀ + 2 ≤ n := not_le.mp hkn
    have hk_floor : ⌊a * n⌋₊ < n := by omega
    have hk_eq_floor : k₀ = ⌊a * n⌋₊ := min_eq_right (le_of_lt hk_floor)
    have hk1_ge_a : a ≤ ((k₀ + 1 : ℕ) : ℝ) / n := by
      rw [le_div_iff₀ hn_pos, hk_eq_floor]
      push_cast
      exact (Nat.lt_floor_add_one (a * n)).le
    have h_right : ∑ m ∈ Finset.Icc (k₀ + 2) n, (1 / (n : ℝ)) * g ((m : ℝ) / n) ≤
        ∫ y in (((k₀ + 1 : ℕ) : ℝ) / n)..1, g y := by
      have hterm : ∀ m ∈ Finset.Icc (k₀ + 2) n,
          (1 / (n : ℝ)) * g ((m : ℝ) / n) ≤
            ∫ y in (((m - 1 : ℕ) : ℝ) / n)..((m : ℝ) / n), g y := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hm1_ge : (((k₀ + 1 : ℕ) : ℝ) / n) ≤ ((m - 1 : ℕ) : ℝ) / n := by
          gcongr; exact_mod_cast (by omega : k₀ + 1 ≤ m - 1)
        have hle_on : ∀ y ∈ Set.Icc (((m - 1 : ℕ) : ℝ) / n) ((m : ℝ) / n),
            g ((m : ℝ) / n) ≤ g y := by
          intro y hy
          have hy_ge_a : a ≤ y := hk1_ge_a.trans (hm1_ge.trans hy.1)
          exact hg_anti hy_ge_a (hk1_ge_a.trans (hm1_ge.trans (hy.1.trans hy.2))) hy.2
        have hint_m : IntervalIntegrable g volume (((m - 1 : ℕ) : ℝ) / n) ((m : ℝ) / n) :=
          hint_sub _ _ (by positivity) (by gcongr; exact_mod_cast (by omega : m - 1 ≤ m))
            ((div_le_one hn_pos).mpr (by exact_mod_cast hm.2))
        calc
          (1 / (n : ℝ)) * g ((m : ℝ) / n)
            = ((m : ℝ) / n - ((m - 1 : ℕ) : ℝ) / n) * g ((m : ℝ) / n) := by
                have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
                rw [hm_cast]; ring_nf
          _ = ∫ _y in (((m - 1 : ℕ) : ℝ) / n)..((m : ℝ) / n), g ((m : ℝ) / n) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ ∫ y in (((m - 1 : ℕ) : ℝ) / n)..((m : ℝ) / n), g y :=
                intervalIntegral.integral_mono_on (by gcongr; exact_mod_cast (by omega : m - 1 ≤ m))
                  intervalIntegrable_const hint_m hle_on
      have hsum_adj : ∑ m ∈ Finset.Icc (k₀ + 2) n,
          ∫ y in (((m - 1 : ℕ) : ℝ) / n)..((m : ℝ) / n), g y =
          ∫ y in (((k₀ + 1 : ℕ) : ℝ) / n)..1, g y := by
        let f : ℕ → ℝ := fun j ↦ ((k₀ + 1 + j : ℕ) : ℝ) / n
        have hbij : ∑ m ∈ Finset.Icc (k₀ + 2) n,
            ∫ y in (((m - 1 : ℕ) : ℝ) / n)..((m : ℝ) / n), g y =
            ∑ j ∈ Finset.range (n - (k₀ + 1)), ∫ y in f j..f (j + 1), g y := by
          refine Finset.sum_bij (fun m _ ↦ m - (k₀ + 2)) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
          · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨k₀ + 2 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m hm; rw [Finset.mem_Icc] at hm
            dsimp [f]
            congr 2
            · exact_mod_cast (by omega : m - 1 = k₀ + 1 + (m - (k₀ + 2)))
            · exact_mod_cast (by omega : m = k₀ + 1 + (m - (k₀ + 2) + 1))
        rw [hbij]
        have hsplit := intervalIntegral.sum_integral_adjacent_intervals (a := f)
          (n := n - (k₀ + 1)) fun j hj ↦ hint_sub _ _ (by dsimp [f]; positivity)
            (by dsimp [f]; gcongr; linarith)
            (by dsimp [f]; rw [div_le_one hn_pos]; exact_mod_cast (by omega : k₀ + 1 + (j + 1) ≤ n))
        have hf0 : f 0 = ((k₀ + 1 : ℕ) : ℝ) / n := by simp [f]
        have hfn : f (n - (k₀ + 1)) = 1 := by
          dsimp [f]
          have : k₀ + 1 + (n - (k₀ + 1)) = n := by omega
          rw [this, div_self hn_pos.ne']
        rwa [hf0, hfn] at hsplit
      exact (Finset.sum_le_sum hterm).trans hsum_adj.le
    have hpart : ∑ m ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * g ((m : ℝ) / n) ≤
        ∑ m ∈ Finset.Icc 1 (k₀ - 1), (1 / (n : ℝ)) * g ((m : ℝ) / n) +
          ∑ m ∈ ({k₀, k₀ + 1} : Finset ℕ).filter (· ∈ Finset.Icc 1 n),
            (1 / (n : ℝ)) * g ((m : ℝ) / n) +
          ∑ m ∈ Finset.Icc (k₀ + 2) n, (1 / (n : ℝ)) * g ((m : ℝ) / n) := by
      have hsub : Finset.Icc 1 n ⊆
          (Finset.Icc 1 (k₀ - 1) ∪ ({k₀, k₀ + 1} : Finset ℕ).filter (· ∈ Finset.Icc 1 n)) ∪
            Finset.Icc (k₀ + 2) n := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        by_cases h1 : m ≤ k₀ - 1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hm.1, h1⟩))
        · by_cases h2 : m ≤ k₀ + 1
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨by simp only [Finset.mem_insert, Finset.mem_singleton]; omega,
                Finset.mem_Icc.mpr hm⟩))
          · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hm.2⟩)
      have hnn : ∀ m ∈
          (Finset.Icc 1 (k₀ - 1) ∪
            ({k₀, k₀ + 1} : Finset ℕ).filter (· ∈ Finset.Icc 1 n)) ∪
          Finset.Icc (k₀ + 2) n,
          m ∉ Finset.Icc 1 n → 0 ≤ (1 / (n : ℝ)) * g ((m : ℝ) / n) := fun m hm _ ↦ by
        have hm1 : 1 ≤ m := by
          rcases Finset.mem_union.mp hm with h | h
          · rcases Finset.mem_union.mp h with h' | h'
            · exact (Finset.mem_Icc.mp h').1
            · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h').2).1
          · exact le_trans (by omega : 1 ≤ k₀ + 2) (Finset.mem_Icc.mp h).1
        exact mul_nonneg (by positivity) (hg_nn _ (div_pos (Nat.cast_pos.mpr hm1) hn_pos))
      have h_union_le : ∀ (s t : Finset ℕ), (∀ m ∈ s ∪ t, 0 ≤ (1 / (n : ℝ)) * g ((m : ℝ) / n)) →
          ∑ m ∈ s ∪ t, (1 / (n : ℝ)) * g ((m : ℝ) / n) ≤
            ∑ m ∈ s, (1 / (n : ℝ)) * g ((m : ℝ) / n) +
              ∑ m ∈ t, (1 / (n : ℝ)) * g ((m : ℝ) / n) := by
        intro s t hst
        have hsd : ∑ m ∈ (s ∪ t) \ s, (1 / (n : ℝ)) * g ((m : ℝ) / n) +
            ∑ m ∈ s, (1 / (n : ℝ)) * g ((m : ℝ) / n) =
            ∑ m ∈ s ∪ t, (1 / (n : ℝ)) * g ((m : ℝ) / n) :=
          Finset.sum_sdiff Finset.subset_union_left
        have hsub_t : (s ∪ t) \ s ⊆ t := fun m hm ↦ by
          rw [Finset.mem_sdiff, Finset.mem_union] at hm
          exact hm.1.resolve_left hm.2
        have hle_t : ∑ m ∈ (s ∪ t) \ s, (1 / (n : ℝ)) * g ((m : ℝ) / n) ≤
            ∑ m ∈ t, (1 / (n : ℝ)) * g ((m : ℝ) / n) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_t fun m hm _ ↦
            hst m (Finset.mem_union_right _ hm)
        linarith
      calc
        ∑ m ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * g ((m : ℝ) / n)
          ≤ ∑ m ∈ (Finset.Icc 1 (k₀ - 1) ∪
                ({k₀, k₀ + 1} : Finset ℕ).filter (· ∈ Finset.Icc 1 n)) ∪ Finset.Icc (k₀ + 2) n,
              (1 / (n : ℝ)) * g ((m : ℝ) / n) := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
        _ ≤ ∑ m ∈ Finset.Icc 1 (k₀ - 1) ∪
                ({k₀, k₀ + 1} : Finset ℕ).filter (· ∈ Finset.Icc 1 n),
              (1 / (n : ℝ)) * g ((m : ℝ) / n) +
              ∑ m ∈ Finset.Icc (k₀ + 2) n, (1 / (n : ℝ)) * g ((m : ℝ) / n) := by
            refine h_union_le _ _ fun m hm ↦ ?_
            have hm1 : 1 ≤ m := by
              rcases Finset.mem_union.mp hm with h | h
              · rcases Finset.mem_union.mp h with h' | h'
                · exact (Finset.mem_Icc.mp h').1
                · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h').2).1
              · exact le_trans (by omega : 1 ≤ k₀ + 2) (Finset.mem_Icc.mp h).1
            exact mul_nonneg (by positivity) (hg_nn _ (div_pos (Nat.cast_pos.mpr hm1) hn_pos))
        _ ≤ _ := by
            gcongr
            refine h_union_le _ _ fun m hm ↦ ?_
            have hm1 : 1 ≤ m := by
              rcases Finset.mem_union.mp hm with h' | h'
              · exact (Finset.mem_Icc.mp h').1
              · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h').2).1
            exact mul_nonneg (by positivity) (hg_nn _ (div_pos (Nat.cast_pos.mpr hm1) hn_pos))
    have hrem : ∑ m ∈ ({k₀, k₀ + 1} : Finset ℕ).filter (· ∈ Finset.Icc 1 n),
        (1 / (n : ℝ)) * g ((m : ℝ) / n) ≤ 2 / (c * Real.exp 1 * n) := by
      calc
        ∑ m ∈ ({k₀, k₀ + 1} : Finset ℕ).filter (· ∈ Finset.Icc 1 n),
            (1 / (n : ℝ)) * g ((m : ℝ) / n)
          ≤ ∑ _m ∈ ({k₀, k₀ + 1} : Finset ℕ).filter (· ∈ Finset.Icc 1 n),
              1 / (c * Real.exp 1 * n) :=
            Finset.sum_le_sum fun m hm ↦ h_mid m (Finset.mem_filter.mp hm).2
        _ = ((({k₀, k₀ + 1} : Finset ℕ).filter (· ∈ Finset.Icc 1 n)).card : ℝ) *
              (1 / (c * Real.exp 1 * n)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (1 / (c * Real.exp 1 * n)) := by
            gcongr
            exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_le_two
        _ = 2 / (c * Real.exp 1 * n) := by ring
    have hint_mid : 0 ≤ ∫ y in ((k₀ : ℝ) / n)..(((k₀ + 1 : ℕ) : ℝ) / n), g y :=
      intervalIntegral.integral_nonneg (by gcongr; linarith) fun y hy ↦ by
        by_cases hy0 : y = 0
        · subst hy0; simp [g]
        · exact hg_nn y (lt_of_le_of_ne (le_trans (by positivity) hy.1) (Ne.symm hy0))
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 0 ((k₀ : ℝ) / n) le_rfl (by positivity)
        ((div_le_one hn_pos).mpr (by exact_mod_cast hk₀_le)))
      (hint_sub ((k₀ : ℝ) / n) (((k₀ + 1 : ℕ) : ℝ) / n) (by positivity) (by gcongr; linarith)
        ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : k₀ + 1 ≤ n))))
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 0 (((k₀ + 1 : ℕ) : ℝ) / n) le_rfl (by positivity)
        ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : k₀ + 1 ≤ n))))
      (hint_sub (((k₀ + 1 : ℕ) : ℝ) / n) 1 (by positivity)
        ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : k₀ + 1 ≤ n))) le_rfl)
    rw [limitMean_def]
    change ∑ m ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * g ((m : ℝ) / n) ≤
      (∫ y in (0 : ℝ)..1, g y) + 2 / (c * Real.exp 1 * n)
    linarith [hpart, h_left, h_right, hrem, hint_mid, hadd1, hadd2]

/-- Lower bound `log (1 / c) / (1 + exp 1) ≤ limitMean c` for `0 < c < 1`. -/
theorem limitMean_ge_log_inv {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Real.log (1 / c) / (1 + Real.exp 1) ≤ limitMean c := by
  let g : ℝ → ℝ := fun y ↦ 1 / (y * (1 + Real.exp (c / y)))
  let h : ℝ → ℝ := fun y ↦ 1 / (y * (1 + Real.exp 1))
  have hg_nn : ∀ y, 0 < y → 0 ≤ g y := fun y hy ↦ by dsimp [g]; positivity
  have hg_ub : ∀ y, 0 < y → g y ≤ 1 / (c * Real.exp 1) := fun y hy ↦ by
    have heq : g y = (1 / c) * ((c / y) / (1 + Real.exp (c / y))) := by
      dsimp [g]; field_simp [hc0.ne', hy.ne']
    rw [heq]
    have hphi := (phi_unimodal).choose_spec.2.2.2 (c / y) (div_nonneg hc0.le hy.le)
    calc
      (1 / c) * ((c / y) / (1 + Real.exp (c / y)))
        ≤ (1 / c) * (1 / Real.exp 1) := mul_le_mul_of_nonneg_left hphi (by positivity)
      _ = 1 / (c * Real.exp 1) := by ring
  have hcont_g : ContinuousOn g (Set.Ioc 0 1) := by
    intro y hy
    have hy0 : y ≠ 0 := hy.1.ne'
    have hden : y * (1 + Real.exp (c / y)) ≠ 0 := by
      have : 0 < y := hy.1
      positivity
    exact (continuousAt_const.div (continuousAt_id.mul
      (continuousAt_const.add ((continuousAt_const.div continuousAt_id hy0).rexp))) hden)
      |>.continuousWithinAt
  have hint_0c : IntervalIntegrable g volume 0 c := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc0.le]
    have haesm : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 c)) :=
      (hcont_g.mono (Set.Ioc_subset_Ioc_right hc1.le)).aestronglyMeasurable measurableSet_Ioc
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 1 / (c * Real.exp 1))).mono'
      haesm ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ ?_
    rw [Real.norm_of_nonneg (hg_nn y hy.1)]
    exact hg_ub y hy.1
  have hint_c1_g : IntervalIntegrable g volume c 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc1.le]
    have hcont_icc : ContinuousOn g (Set.Icc c 1) :=
      hcont_g.mono fun y hy ↦ ⟨lt_of_lt_of_le hc0 hy.1, hy.2⟩
    exact hcont_icc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_c1_h : IntervalIntegrable h volume c 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc hc1.le fun y hy ↦ ?_
    have hy0 : 0 < y := lt_of_lt_of_le hc0 hy.1
    have hden : y * (1 + Real.exp 1) ≠ 0 := by positivity
    exact (continuousAt_const.div (continuousAt_id.mul continuousAt_const) hden).continuousWithinAt
  have hle_on : ∀ y ∈ Set.Icc c 1, h y ≤ g y := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hc0 hy.1
    have hdiv : c / y ≤ 1 := (div_le_one hy0).mpr hy.1
    dsimp [h, g]
    gcongr
  have hint_0c_nn : 0 ≤ ∫ y in (0 : ℝ)..c, g y :=
    intervalIntegral.integral_nonneg hc0.le fun y hy ↦ by
      by_cases hy0 : y = 0
      · subst hy0; simp [g]
      · exact hg_nn y (lt_of_le_of_ne hy.1 (Ne.symm hy0))
  have hint_c1_le : ∫ y in c..1, h y ≤ ∫ y in c..1, g y :=
    intervalIntegral.integral_mono_on hc1.le hint_c1_h hint_c1_g hle_on
  have hint_h_eq : ∫ y in c..1, h y = Real.log (1 / c) / (1 + Real.exp 1) := by
    have h1 : (fun y : ℝ ↦ h y) = fun y ↦ (1 / (1 + Real.exp 1)) * y⁻¹ := by
      ext y; dsimp [h]; rw [div_eq_mul_inv, mul_inv]; ring
    rw [h1, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hc0 zero_lt_one, one_div]
    ring
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint_0c hint_c1_g
  rw [limitMean_def]
  change Real.log (1 / c) / (1 + Real.exp 1) ≤ ∫ y in (0 : ℝ)..1, g y
  linarith

/-- A natural number `N` is practical if every `a ≤ N` is a sum of distinct divisors of `N`. -/
private def IsPractical (N : ℕ) : Prop :=
  ∀ a ≤ N, ∃ D ⊆ N.divisors, ∑ d ∈ D, d = a

private lemma isPractical_one : IsPractical 1 := by
  intro a ha
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, rfl⟩
  · exact ⟨{1}, Finset.singleton_subset_iff.mpr (by simp), by simp⟩

private lemma isPractical_pow_mul {p N : ℕ} (hp : Nat.Prime p) (hcop : Nat.Coprime p N)
    (hN_pos : 0 < N) (hle : p ≤ N + 1) (hN : IsPractical N) :
    ∀ e : ℕ, IsPractical (p ^ e * N) := by
  intro e
  induction e with
  | zero => simpa using hN
  | succ e ih =>
      intro a ha
      let r : ℕ := a % p
      let q : ℕ := a / p
      have hr_lt : r < p := Nat.mod_lt a hp.pos
      have hr_le : r ≤ N := by omega
      have hq_le : q ≤ p ^ e * N := by
        have hmul : p * q + r = a := Nat.div_add_mod a p
        have : p * q ≤ p * (p ^ e * N) := by
          calc
            p * q ≤ p * q + r := Nat.le_add_right _ _
            _ = a := hmul
            _ ≤ p ^ (e + 1) * N := ha
            _ = p * (p ^ e * N) := by ring
        exact Nat.le_of_mul_le_mul_left this hp.pos
      obtain ⟨D₁, hD₁_sub, hD₁_sum⟩ := hN r hr_le
      obtain ⟨D₂, hD₂_sub, hD₂_sum⟩ := ih q hq_le
      have hdisj : Disjoint D₁ (D₂.image (p * ·)) := by
        rw [Finset.disjoint_left]
        intro d hd₁ hd₂
        rw [Finset.mem_image] at hd₂
        rcases hd₂ with ⟨d₂, _, hd_eq⟩
        subst hd_eq
        have hd₁_dvd : p * d₂ ∣ N := (Nat.mem_divisors.mp (hD₁_sub hd₁)).1
        have hp_dvd : p ∣ N := dvd_trans (dvd_mul_right p d₂) hd₁_dvd
        exact hp.not_dvd_one (Nat.dvd_gcd (dvd_refl p) hp_dvd |>.trans (by rw [hcop]))
      refine ⟨D₁ ∪ D₂.image (p * ·), ?_, ?_⟩
      · intro d hd
        rw [Finset.mem_union] at hd
        rcases hd with hd | hd
        · have hdvd : d ∣ N := (Nat.mem_divisors.mp (hD₁_sub hd)).1
          exact Nat.mem_divisors.mpr
            ⟨dvd_mul_of_dvd_right hdvd _, mul_ne_zero (pow_ne_zero _ hp.ne_zero) hN_pos.ne'⟩
        · rw [Finset.mem_image] at hd
          rcases hd with ⟨d₂, hd₂, rfl⟩
          have hdvd : d₂ ∣ p ^ e * N := (Nat.mem_divisors.mp (hD₂_sub hd₂)).1
          have hmul_dvd : p * d₂ ∣ p ^ (e + 1) * N := by
            calc
              p * d₂ ∣ p * (p ^ e * N) := mul_dvd_mul_left p hdvd
              _ = p ^ (e + 1) * N := by ring
          exact Nat.mem_divisors.mpr
            ⟨hmul_dvd, mul_ne_zero (pow_ne_zero _ hp.ne_zero) hN_pos.ne'⟩
      · rw [Finset.sum_union hdisj,
          Finset.sum_image (fun x _ y _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h),
          ← Finset.mul_sum, hD₁_sum, hD₂_sum, add_comm]
        exact Nat.div_add_mod a p

/-- Canonical practical `L`-smooth multiple `K_L(m, L) = ∏_{p ≤ m, p prime} p ^ (Nat.log p L)`. -/
@[expose] def smoothLcmUpTo (m L : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 2 m).filter Nat.Prime, p ^ (Nat.log p L)

lemma smoothLcmUpTo_pos (m L : ℕ) : 0 < smoothLcmUpTo m L := by
  dsimp [smoothLcmUpTo]
  exact Finset.prod_pos fun p hp ↦ pow_pos (Finset.mem_filter.mp hp).2.pos _

lemma smoothLcmUpTo_powersmooth {m L : ℕ} (_hm : m ≤ L) (hL : 1 ≤ L) :
    IsPowersmooth L (smoothLcmUpTo m L) := by
  refine ⟨smoothLcmUpTo_pos m L, fun p k hp hqdvd ↦ ?_⟩
  by_cases hk0 : k = 0
  · subst hk0; simp only [pow_zero, Nat.one_le_cast]; exact hL
  have hp_dvd : p ∣ smoothLcmUpTo m L := dvd_trans (dvd_pow_self p hk0) hqdvd
  rw [smoothLcmUpTo] at hp_dvd
  have hp_mem_ex : ∃ p' ∈ (Finset.Icc 2 m).filter Nat.Prime, p ∣ p' ^ Nat.log p' L := by
    by_contra hnone
    push Not at hnone
    have hcop_all : Nat.Coprime p
        (∏ p' ∈ (Finset.Icc 2 m).filter Nat.Prime, p' ^ Nat.log p' L) := by
      refine Nat.Coprime.prod_right fun p' hp' ↦ ?_
      by_cases hlog : Nat.log p' L = 0
      · simp [hlog]
      · refine Nat.Coprime.pow_right _
          ((Nat.coprime_primes hp (Finset.mem_filter.mp hp').2).mpr ?_)
        rintro rfl
        exact hnone p hp' (dvd_pow_self p hlog)
    exact hp.not_dvd_one (Nat.dvd_gcd (dvd_refl p) hp_dvd |>.trans (by rw [hcop_all]))
  rcases hp_mem_ex with ⟨p', hp', hp_dvd'⟩
  have hp'_prime := (Finset.mem_filter.mp hp').2
  have hp_eq : p = p' := (Nat.prime_dvd_prime_iff_eq hp hp'_prime).mp (hp.dvd_of_dvd_pow hp_dvd')
  subst hp_eq
  have hcop : ∀ r ∈ (Finset.Icc 2 m).filter Nat.Prime, r ≠ p →
      Nat.Coprime (p ^ k) (r ^ Nat.log r L) := fun r hr hrp ↦
    Nat.Coprime.pow k (Nat.log r L)
      ((Nat.coprime_primes hp (Finset.mem_filter.mp hr).2).mpr hrp.symm)
  have hpk_dvd : p ^ k ∣ p ^ Nat.log p L := by
    have heq := Finset.mul_prod_erase ((Finset.Icc 2 m).filter Nat.Prime)
      (fun r ↦ r ^ Nat.log r L) hp'
    rw [smoothLcmUpTo, ← heq] at hqdvd
    exact (Nat.Coprime.prod_right fun r hr ↦
      hcop r (Finset.mem_erase.mp hr).2 (Finset.mem_erase.mp hr).1).dvd_of_dvd_mul_right hqdvd
  have hk_le : k ≤ Nat.log p L := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpk_dvd
  have hpow_le : p ^ k ≤ p ^ Nat.log p L := Nat.pow_le_pow_right hp.pos hk_le
  exact_mod_cast le_trans hpow_le (Nat.pow_log_le_self p (by omega))

private lemma smoothLcmUpTo_dvd_of_lt {m L : ℕ} (hmL : m ≤ L) :
    ∀ x, 1 ≤ x → x ≤ m → x ∣ smoothLcmUpTo m L := by
  intro x hx1 hxm
  induction x using Nat.strong_induction_on with
  | ind x ih =>
      by_cases hx1' : x = 1
      · subst hx1'; exact one_dvd _
      · let p := x.minFac
        have hp : Nat.Prime p := Nat.minFac_prime hx1'
        have hp_le_x : p ≤ x := Nat.minFac_le hx1
        have hp_le_m : p ≤ m := hp_le_x.trans hxm
        let k := x.factorization p
        have hk_pos : 0 < k := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd x)
        let y := x / p ^ k
        have hpk_dvd : p ^ k ∣ x := Nat.ordProj_dvd x p
        have hy_pos : 1 ≤ y := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
        have hy_lt : y < x := Nat.div_lt_self (by omega) (Nat.one_lt_pow hk_pos.ne' hp.one_lt)
        have hy_dvd : y ∣ smoothLcmUpTo m L := ih y hy_lt hy_pos (le_trans hy_lt.le hxm)
        have hcop_y : Nat.Coprime (p ^ k) y :=
          Nat.Coprime.pow_left k (Nat.coprime_ordCompl hp (by omega))
        have hpk_le : p ^ k ≤ L := le_trans (Nat.le_of_dvd (by omega) hpk_dvd) (hxm.trans hmL)
        have hk_le : k ≤ Nat.log p L := Nat.le_log_of_pow_le hp.one_lt hpk_le
        have hp_mem : p ∈ (Finset.Icc 2 m).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le_m⟩, hp⟩
        have hpk_dvd_lcm : p ^ k ∣ smoothLcmUpTo m L := by
          dsimp [smoothLcmUpTo]
          exact dvd_trans (Nat.pow_dvd_pow p hk_le) (Finset.dvd_prod_of_mem _ hp_mem)
        have hmul_eq : p ^ k * y = x := Nat.mul_div_cancel' hpk_dvd
        rw [← hmul_eq]
        exact hcop_y.mul_dvd_of_dvd_of_dvd hpk_dvd_lcm hy_dvd

private lemma isPractical_smoothLcmUpTo (m L : ℕ) (hmL : m ≤ L) :
    IsPractical (smoothLcmUpTo m L) := by
  induction m with
  | zero =>
      have : smoothLcmUpTo 0 L = 1 := by simp [smoothLcmUpTo]
      rw [this]; exact isPractical_one
  | succ m ih =>
      have hmL' : m ≤ L := by omega
      have ih' := ih hmL'
      by_cases hp : Nat.Prime (m + 1)
      · have hsplit : smoothLcmUpTo (m + 1) L =
            (m + 1) ^ Nat.log (m + 1) L * smoothLcmUpTo m L := by
          dsimp [smoothLcmUpTo]
          have hfilt : (Finset.Icc 2 (m + 1)).filter Nat.Prime =
              insert (m + 1) ((Finset.Icc 2 m).filter Nat.Prime) := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
            constructor
            · rintro ⟨⟨h2, hle⟩, hq⟩
              rcases eq_or_lt_of_le hle with rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr ⟨⟨h2, by omega⟩, hq⟩
            · rintro (rfl | ⟨⟨h2, hle⟩, hq⟩)
              · exact ⟨⟨hp.two_le, le_rfl⟩, hp⟩
              · exact ⟨⟨h2, by omega⟩, hq⟩
          have hnot : m + 1 ∉ (Finset.Icc 2 m).filter Nat.Prime := by
            simp only [Finset.mem_filter, Finset.mem_Icc]
            omega
          rw [hfilt, Finset.prod_insert hnot]
        rw [hsplit]
        have hcop : Nat.Coprime (m + 1) (smoothLcmUpTo m L) := by
          dsimp [smoothLcmUpTo]
          refine Nat.Coprime.prod_right fun q hq ↦ Nat.Coprime.pow_right _ ?_
          have hq_mem := Finset.mem_filter.mp hq
          have hqm : q ≤ m := (Finset.mem_Icc.mp hq_mem.1).2
          exact (Nat.coprime_primes hp hq_mem.2).mpr (by omega)
        have hle : m + 1 ≤ smoothLcmUpTo m L + 1 := by
          by_cases hm0 : m = 0
          · subst hm0; omega
          · have hdvd : m ∣ smoothLcmUpTo m L :=
              smoothLcmUpTo_dvd_of_lt hmL' m (by omega) le_rfl
            have hm_le := Nat.le_of_dvd (smoothLcmUpTo_pos m L) hdvd
            omega
        exact isPractical_pow_mul hp hcop (smoothLcmUpTo_pos m L) hle ih' _
      · have hfilt : (Finset.Icc 2 (m + 1)).filter Nat.Prime =
            (Finset.Icc 2 m).filter Nat.Prime := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h2, hle⟩, hq⟩
            have hne : q ≠ m + 1 := by rintro rfl; exact hp hq
            exact ⟨⟨h2, by omega⟩, hq⟩
          · rintro ⟨⟨h2, hle⟩, hq⟩
            exact ⟨⟨h2, by omega⟩, hq⟩
        simpa [smoothLcmUpTo, hfilt] using ih'

/-- Any nonnegative rational `r ≤ 1` whose denominator divides `smoothLcmUpTo L L` is an
`egyptianSumRat` of a subset `S ⊆ Icc 1 (smoothLcmUpTo L L)` of `L`-smooth numbers. -/
lemma egyptian_of_dvd_smoothLcm {L : ℕ} (hL : 1 ≤ L) {r : ℚ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hdvd : r.den ∣ smoothLcmUpTo L L) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (smoothLcmUpTo L L) ∧
      (∀ m ∈ S, IsPowersmooth L m) ∧ egyptianSumRat S = r := by
  let K := smoothLcmUpTo L L
  have hK_pos : 0 < K := smoothLcmUpTo_pos L L
  obtain ⟨k, hk⟩ := hdvd
  have hnum_nn : 0 ≤ r.num := Rat.num_nonneg.mpr hr0
  let a : ℕ := r.num.natAbs * k
  have ha_cast : (a : ℚ) = r * K := by
    have hnum_eq : (r.num.natAbs : ℚ) = r.num := by
      simpa only [Int.cast_natCast] using congrArg ((↑) : ℤ → ℚ) (Int.natAbs_of_nonneg hnum_nn)
    have hK_eq : (K : ℚ) = (r.den : ℚ) * k := by exact_mod_cast hk
    dsimp [a]
    rw [Nat.cast_mul, hnum_eq, hK_eq, ← mul_assoc, Rat.mul_den_eq_num]
  have ha_le : a ≤ K := by
    have h1 : (a : ℚ) ≤ K := by
      rw [ha_cast]
      exact mul_le_of_le_one_left (by positivity) hr1
    exact_mod_cast h1
  obtain ⟨D, hD_sub, hD_sum⟩ := isPractical_smoothLcmUpTo L L le_rfl a ha_le
  let S : Finset ℕ := D.image (fun d ↦ K / d)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨d, hd, rfl⟩
    have hd_mem := Nat.mem_divisors.mp (hD_sub hd)
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_mem.1 hK_pos
    have hd_le : d ≤ K := Nat.le_of_dvd hK_pos hd_mem.1
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos hd_le hd_pos, Nat.div_le_self K d⟩
  · intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨d, hd, rfl⟩
    have hd_mem := Nat.mem_divisors.mp (hD_sub hd)
    have hm_dvd : K / d ∣ K := Nat.div_dvd_of_dvd hd_mem.1
    refine ⟨Nat.div_pos (Nat.le_of_dvd hK_pos hd_mem.1)
        (Nat.pos_of_dvd_of_pos hd_mem.1 hK_pos),
      fun p k hp hqdvd ↦ (smoothLcmUpTo_powersmooth le_rfl hL).2 p k hp (dvd_trans hqdvd hm_dvd)⟩
  · rw [egyptianSumRat_def]
    have hinj : ∀ d₁ ∈ D, ∀ d₂ ∈ D, K / d₁ = K / d₂ → d₁ = d₂ := by
      intro d₁ hd₁ d₂ hd₂ heq
      have h1 := (Nat.mem_divisors.mp (hD_sub hd₁)).1
      have h2 := (Nat.mem_divisors.mp (hD_sub hd₂)).1
      have hm1 : (K / d₁) * d₁ = K := Nat.div_mul_cancel h1
      have hm2 : (K / d₂) * d₂ = K := Nat.div_mul_cancel h2
      rw [heq] at hm1
      have hpos : 0 < K / d₂ :=
        Nat.div_pos (Nat.le_of_dvd hK_pos h2) (Nat.pos_of_dvd_of_pos h2 hK_pos)
      exact Nat.eq_of_mul_eq_mul_left hpos (hm1.trans hm2.symm)
    rw [Finset.sum_image hinj]
    have hterm : ∀ d ∈ D, (1 : ℚ) / ((K / d : ℕ) : ℚ) = (d : ℚ) / K := by
      intro d hd
      have hdvd := (Nat.mem_divisors.mp (hD_sub hd)).1
      have hd_pos : (0 : ℚ) < d := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hdvd hK_pos)
      have hmul : ((K / d : ℕ) : ℚ) * d = K := by exact_mod_cast Nat.div_mul_cancel hdvd
      have hm_pos : (0 : ℚ) < (K / d : ℕ) := Nat.cast_pos.mpr
        (Nat.div_pos (Nat.le_of_dvd hK_pos hdvd) (Nat.pos_of_dvd_of_pos hdvd hK_pos))
      field_simp [hm_pos.ne', hK_pos.ne']
      linarith [hmul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    have hsum_cast : (∑ d ∈ D, (d : ℚ)) = a := by
      simpa only [Nat.cast_sum] using congrArg ((↑) : ℕ → ℚ) hD_sum
    rw [hsum_cast, ha_cast, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hK_pos.ne')]

/-- Uniform shift bound for `x ↦ limitConst (limitParam x)` on `[ε, ∞)`. -/
theorem limitConst_limitParam_uniform_shift {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ x : ℝ, ε ≤ x →
        limitConst (limitParam x) - ε / 4 ≤ limitConst (limitParam ((1 - η) * x)) := by
  have htend := limitConst_limitParam_tendsto_one
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨X0, hX0⟩ := htend (ε / 8) (by positivity)
  let X : ℝ := max 1 X0
  have hX_pos : 0 < X := by positivity
  have hX_ge : ∀ y, X ≤ y → 1 - ε / 8 ≤ limitConst (limitParam y) := by
    intro y hy
    have hd := hX0 y (le_trans (le_max_right _ _) hy)
    rw [Real.dist_eq, abs_sub_lt_iff] at hd
    linarith
  let c₀ : ℝ := limitParam (2 * X + 1)
  let c₁ : ℝ := limitParam (ε / 2)
  have hc₀_pos : 0 < c₀ := limitParam_pos (by positivity)
  have hc₀_le_c₁ : c₀ ≤ c₁ :=
    (limitParam_strictAntiOn (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by positivity)) (by linarith)).le
  obtain ⟨δ_c, hδ_c, huc_const⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := c₀) (b := c₁)).uniformContinuousOn_of_continuous
      (limitConst_continuousOn.mono fun c hc ↦ lt_of_lt_of_le hc₀_pos hc.1))
    (ε / 4) (by positivity)
  have hex_dx : ∃ δ_x : ℝ, 0 < δ_x ∧
      ∀ a ∈ Set.Icc c₀ c₁, ∀ b ∈ Set.Icc c₀ c₁,
        |limitMean a - limitMean b| < δ_x → |a - b| < δ_c := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ p : ℝ × ℝ,
        p ∈ Set.Icc c₀ c₁ ×ˢ Set.Icc c₀ c₁ ∧
          |limitMean p.1 - limitMean p.2| < 1 / ((n : ℝ) + 1) ∧ δ_c ≤ |p.1 - p.2| := by
      intro n
      obtain ⟨a, ha, b, hb, h1, h2⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨(a, b), ⟨ha, hb⟩, h1, h2⟩
    choose p hp_mem hp_m hp_c using hseq
    have hcomp : IsCompact (Set.Icc c₀ c₁ ×ˢ Set.Icc c₀ c₁) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨p₀, hp₀_mem, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hp_mem
    have hcont_m : ContinuousOn limitMean (Set.Icc c₀ c₁) :=
      limitMean_continuousOn.mono fun c hc ↦ lt_of_lt_of_le hc₀_pos hc.1
    have h1_lim : Tendsto (fun k ↦ (p (φ k)).1) atTop (𝓝 p₀.1) :=
      continuous_fst.continuousAt.tendsto.comp hφ_lim
    have h2_lim : Tendsto (fun k ↦ (p (φ k)).2) atTop (𝓝 p₀.2) :=
      continuous_snd.continuousAt.tendsto.comp hφ_lim
    have hm1_lim : Tendsto (fun k ↦ limitMean (p (φ k)).1) atTop (𝓝 (limitMean p₀.1)) :=
      (hcont_m.continuousWithinAt hp₀_mem.1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1_lim
          (Eventually.of_forall fun k ↦ (hp_mem (φ k)).1))
    have hm2_lim : Tendsto (fun k ↦ limitMean (p (φ k)).2) atTop (𝓝 (limitMean p₀.2)) :=
      (hcont_m.continuousWithinAt hp₀_mem.2).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2_lim
          (Eventually.of_forall fun k ↦ (hp_mem (φ k)).2))
    have hdiff_lim : Tendsto (fun k ↦ |limitMean (p (φ k)).1 - limitMean (p (φ k)).2|)
        atTop (𝓝 |limitMean p₀.1 - limitMean p₀.2|) :=
      (hm1_lim.sub hm2_lim).abs
    have hzero_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hm_zero : |limitMean p₀.1 - limitMean p₀.2| = 0 := by
      have hle : |limitMean p₀.1 - limitMean p₀.2| ≤ 0 :=
        le_of_tendsto_of_tendsto hdiff_lim hzero_lim
          (Eventually.of_forall fun k ↦ (hp_m (φ k)).le)
      exact le_antisymm hle (abs_nonneg _)
    have hm_eq : limitMean p₀.1 = limitMean p₀.2 := sub_eq_zero.mp (abs_eq_zero.mp hm_zero)
    have hp₀_eq : p₀.1 = p₀.2 := by
      rcases lt_trichotomy p₀.1 p₀.2 with hlt | heq | hgt
      · exfalso
        have : limitMean p₀.2 < limitMean p₀.1 :=
          limitMean_strictAntiOn (lt_of_lt_of_le hc₀_pos hp₀_mem.1.1)
            (lt_of_lt_of_le hc₀_pos hp₀_mem.2.1) hlt
        linarith
      · exact heq
      · exfalso
        have : limitMean p₀.1 < limitMean p₀.2 :=
          limitMean_strictAntiOn (lt_of_lt_of_le hc₀_pos hp₀_mem.2.1)
            (lt_of_lt_of_le hc₀_pos hp₀_mem.1.1) hgt
        linarith
    have hdiff_c : Tendsto (fun k ↦ |(p (φ k)).1 - (p (φ k)).2|) atTop (𝓝 |p₀.1 - p₀.2|) :=
      (h1_lim.sub h2_lim).abs
    have hge_dc : δ_c ≤ |p₀.1 - p₀.2| :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hdiff_c
        (Eventually.of_forall fun k ↦ hp_c (φ k))
    rw [hp₀_eq, sub_self, abs_zero] at hge_dc
    linarith
  obtain ⟨δ_x, hδ_x_pos, hdx⟩ := hex_dx
  let η : ℝ := min (1 / 4) (δ_x / (4 * X + 2))
  refine ⟨η, by positivity, (min_le_left _ _).trans_lt (by norm_num), fun x hx ↦ ?_⟩
  by_cases h2X : 2 * X ≤ x
  · have hy_ge : X ≤ (1 - η) * x := by
      have hη_le : η ≤ 1 / 4 := min_le_left _ _
      nlinarith
    have h1 := hX_ge ((1 - η) * x) hy_ge
    have h2 : limitConst (limitParam x) < 1 := limitConst_lt_one (limitParam_pos (by linarith))
    linarith
  · push Not at h2X
    have hx_pos : 0 < x := by linarith
    have h1η_pos : 0 < 1 - η := by linarith [min_le_left (1 / 4) (δ_x / (4 * X + 2))]
    have hy_pos : 0 < (1 - η) * x := mul_pos h1η_pos hx_pos
    have hx_mem : x ∈ Set.Icc (ε / 2) (2 * X + 1) := ⟨by linarith, by linarith⟩
    have hy_mem : (1 - η) * x ∈ Set.Icc (ε / 2) (2 * X + 1) := by
      refine ⟨?_, ?_⟩
      · have hη_le : η ≤ 1 / 4 := min_le_left _ _
        nlinarith
      · have hη_nn : 0 ≤ η := by positivity
        nlinarith
    have hy_gt : ε / 2 < (1 - η) * x := by
      have hη_le : η ≤ 1 / 4 := min_le_left _ _
      nlinarith
    have hy_lt : (1 - η) * x < 2 * X + 1 := by
      have hη_nn : 0 ≤ η := by positivity
      nlinarith
    have hc_x_mem : limitParam x ∈ Set.Icc c₀ c₁ := by
      refine ⟨?_, ?_⟩
      · exact (limitParam_strictAntiOn (Set.mem_Ioi.mpr (by positivity))
          (Set.mem_Ioi.mpr (by positivity)) (by linarith)).le
      · exact (limitParam_strictAntiOn (Set.mem_Ioi.mpr (by positivity))
          (Set.mem_Ioi.mpr (by positivity)) (by linarith)).le
    have hc_y_mem : limitParam ((1 - η) * x) ∈ Set.Icc c₀ c₁ := by
      refine ⟨?_, ?_⟩
      · exact (limitParam_strictAntiOn (Set.mem_Ioi.mpr (by positivity))
          (Set.mem_Ioi.mpr (by positivity)) hy_lt).le
      · exact (limitParam_strictAntiOn (Set.mem_Ioi.mpr (by positivity))
          (Set.mem_Ioi.mpr (by positivity)) hy_gt).le
    have hm_dist : |limitMean (limitParam ((1 - η) * x)) - limitMean (limitParam x)| < δ_x := by
      rw [limitMean_limitParam hy_pos, limitMean_limitParam hx_pos]
      have heq : |(1 - η) * x - x| = η * x := by
        rw [show (1 - η) * x - x = -(η * x) by ring, abs_neg, abs_of_nonneg (by positivity)]
      rw [heq]
      have hη_le : η ≤ δ_x / (4 * X + 2) := min_le_right _ _
      calc
        η * x < η * (2 * X + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ ≤ (δ_x / (4 * X + 2)) * (2 * X + 1) := by gcongr
        _ = δ_x / 2 := by field_simp [show (4 * X + 2 : ℝ) ≠ 0 by positivity]; ring
        _ < δ_x := by linarith
    have hc_dist := hdx _ hc_y_mem _ hc_x_mem hm_dist
    have hconst_dist := huc_const _ hc_y_mem _ hc_x_mem (by rwa [Real.dist_eq])
    rw [Real.dist_eq, abs_sub_lt_iff] at hconst_dist
    linarith

end Papers.arxiv_2404_16016
