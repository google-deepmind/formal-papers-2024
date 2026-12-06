/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Monico, "An elementary proof of a
   universal approximation theorem", arXiv:2406.10002 (v2), https://arxiv.org/abs/2406.10002.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Papers.arxiv_2406_10002.Definitions

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three Separation Lemmas

Formalizes Section 3 of Chris Monico's *An elementary proof of a universal approximation theorem*
(`arXiv:2406.10002v2`):
- `lemma_ptpt` (Lemma 3.1, `\label{lem:ptpt}`): separating two distinct real numbers via
  `x ↦ σ(s + t x)`.
- `lemma_ptset` (Lemma 3.2, `\label{lem:ptset}`): separating a point `x₀ ∈ K \ B` from a closed
  subset `B ⊆ K` using `𝒩_2`.
- `lemma_setset_i` and `lemma_setset_ii` (Lemma 3.3, `\label{lem:setset}`): separating disjoint
  closed subsets `A, B ⊆ K` using `𝒩_3` and `𝒩_3^σ`.
-/

namespace Papers.arxiv_2406_10002

public section

/-- **Lemma 3.1** (`arXiv:2406.10002v2`, Section 3, `\label{lem:ptpt}`):
For distinct `x₀, x₁ ∈ ℝ` and `ε > 0`, there exist `s, t ∈ ℝ` with `σ(s + t x₀) < ε` and
`σ(s + t x₁) > 1 - ε`. If in addition `x₀ < x₁` and `ε < 1 / 2`, then `σ(s + t x) < ε` on
`(-∞, x₀]` and `σ(s + t x) > 1 - ε` on `[x₁, ∞)`. -/
theorem lemma_ptpt {σ : ℝ → ℝ} (hσ : IsSquashingFunction σ) {x₀ x₁ ε : ℝ}
    (hne : x₀ ≠ x₁) (hε : 0 < ε) :
    ∃ s t : ℝ,
      σ (s + t * x₀) < ε ∧
      1 - ε < σ (s + t * x₁) ∧
      (x₀ < x₁ → ε < 1 / 2 →
        (∀ x ≤ x₀, σ (s + t * x) < ε) ∧ (∀ x ≥ x₁, 1 - ε < σ (s + t * x))) := by
  let ε' := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left ε (1 / 2)
  have hε'_half : ε' ≤ 1 / 2 := min_le_right ε (1 / 2)
  obtain ⟨y₀, hy₀⟩ := hσ.exists_eq (y := ε' / 2) (by linarith) (by linarith)
  obtain ⟨y₁, hy₁⟩ := hσ.exists_eq (y := 1 - ε' / 2) (by linarith) (by linarith)
  have hdiff : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  let t : ℝ := (y₁ - y₀) / (x₁ - x₀)
  let s : ℝ := y₀ - t * x₀
  have hval0 : s + t * x₀ = y₀ := by simp [s]
  have hval1 : s + t * x₁ = y₁ := by
    simp only [s, t]
    field_simp [hdiff]
    ring
  have h0 : σ (s + t * x₀) < ε := by rw [hval0, hy₀]; linarith
  have h1 : 1 - ε < σ (s + t * x₁) := by rw [hval1, hy₁]; linarith
  refine ⟨s, t, h0, h1, ?_⟩
  intro hlt _
  have hy_lt : y₀ < y₁ := by
    by_contra hge
    push Not at hge
    have : σ y₁ ≤ σ y₀ := hσ.monotone hge
    rw [hy₀, hy₁] at this
    linarith
  have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
  constructor
  · intro x hx
    have hle : s + t * x ≤ s + t * x₀ := by nlinarith
    exact lt_of_le_of_lt (hσ.monotone hle) h0
  · intro x hx
    have hle : s + t * x₁ ≤ s + t * x := by nlinarith
    exact lt_of_lt_of_le h1 (hσ.monotone hle)

/-- Helper: separating two distinct points `x₀ ≠ b` in `ℝ^n` by an affine function `f ∈ 𝒩_1`. -/
private lemma exists_NN1_sep {n : ℕ} {x₀ b : Fin n → ℝ} (hne : b ≠ x₀) :
    ∃ f ∈ NN1 n, f x₀ = 0 ∧ f b = 1 := by
  have hex : ∃ i : Fin n, b i ≠ x₀ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hdiff : b i₀ - x₀ i₀ ≠ 0 := sub_ne_zero.mpr hi₀
  let c : ℝ := 1 / (b i₀ - x₀ i₀)
  let a : Fin n → ℝ := fun i => if i = i₀ then c else 0
  let a₀ : ℝ := -(c * x₀ i₀)
  refine ⟨fun x => a₀ + ∑ i : Fin n, a i * x i, ⟨a₀, a, rfl⟩, ?_, ?_⟩
  · simp only [a, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, a₀]
    ring
  · simp only [a, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, a₀, c]
    field_simp [hdiff]
    ring

/-- **Lemma 3.2** (`arXiv:2406.10002v2`, Section 3, `\label{lem:ptset}`):
Let `K ⊆ ℝ^n` be compact, `B ⊆ K` closed, and `x₀ ∈ K \ B`. For every `ε > 0`, there exists
`g ∈ 𝒩_2` such that `g x > 1 - ε` for all `x ∈ B` and `g x₀ < ε`. -/
theorem lemma_ptset {σ : ℝ → ℝ} (hσ : IsSquashingFunction σ) {n : ℕ}
    {K B : Set (Fin n → ℝ)} (hK : IsCompact K) (hBK : B ⊆ K) (hB : IsClosed B)
    {x₀ : Fin n → ℝ} (_hx₀K : x₀ ∈ K) (hx₀B : x₀ ∉ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ NN σ n 2, (∀ x ∈ B, 1 - ε < g x) ∧ g x₀ < ε := by
  by_cases hBempty : B = ∅
  · subst hBempty
    exact ⟨fun _ => 0, NN_const (by decide) 0, fun _ hx => False.elim hx, hε⟩
  have hBne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr hBempty
  let ε' := min ε (1 / 4)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left ε (1 / 4)
  have hε'_lt : ε' < 1 / 3 := lt_of_le_of_lt (min_le_right ε (1 / 4)) (by norm_num)
  have hchoice : ∀ b ∈ B, ∃ f ∈ NN1 n, f x₀ < ε' / 2 ∧ 1 - ε' / 2 < f b := by
    intro b hb
    have hne : b ≠ x₀ := fun h => hx₀B (h ▸ hb)
    obtain ⟨f, hf, hfx₀, hfb⟩ := exists_NN1_sep hne
    exact ⟨f, hf, by linarith, by linarith⟩
  choose f hf_mem hf_x₀ hf_b using hchoice
  let U : ∀ b : B, Set (Fin n → ℝ) := fun b => {x | 1 - ε' < f b.val b.property x}
  have hU_open : ∀ b : B, IsOpen (U b) := fun b =>
    isOpen_lt continuous_const (NN_continuous hσ.continuous (k := 1) (hf_mem b.val b.property))
  have hB_cov : B ⊆ ⋃ b : B, U b := by
    intro b hb
    rw [Set.mem_iUnion]
    refine ⟨⟨b, hb⟩, ?_⟩
    change 1 - ε' < f b hb b
    linarith [hf_b b hb]
  have hB_comp : IsCompact B := hK.of_isClosed_subset hB hBK
  obtain ⟨S, hS_cov⟩ := hB_comp.elim_finite_subcover U hU_open hB_cov
  have hS_ne : S.Nonempty := by
    obtain ⟨b, hb⟩ := hBne
    have hmem := hS_cov hb
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨i, hi, _⟩ := hmem
    exact ⟨i, hi⟩
  let N := S.card
  have hN_pos : 0 < N := Finset.card_pos.mpr hS_ne
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let δ := min (ε' / N) ε'
  have hδ_pos : 0 < δ := lt_min (div_pos hε'_pos hN_posR) hε'_pos
  have hδ_lt_half : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hε'_sep : ε' < 1 - ε' := by linarith
  obtain ⟨s, t, _, _, htail⟩ := lemma_ptpt hσ (ne_of_lt hε'_sep) hδ_pos
  obtain ⟨hlow, hhigh⟩ := htail hε'_sep hδ_lt_half
  let e : Fin N ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let F : Fin N → (Fin n → ℝ) → ℝ := fun j x =>
    σ (s + t * f (e j).val.val (e j).val.property x)
  have hF_mem : ∀ j : Fin N, F j ∈ NNSigmaLayer σ n 1 := by
    intro j
    exact ⟨fun x => s + t * f (e j).val.val (e j).val.property x,
      NN_affine_scale (k := 1) (by decide) (hf_mem (e j).val.val (e j).val.property) s t, rfl⟩
  let g : (Fin n → ℝ) → ℝ := fun x => ∑ j : Fin N, F j x
  refine ⟨g, NN_sum_NNSigmaLayer (k := 1) (by decide) F hF_mem, ?_, ?_⟩
  · intro x hx
    have hmem := hS_cov hx
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨b, hbS, hxb⟩ := hmem
    let j₀ : Fin N := e.symm ⟨b, hbS⟩
    have hj₀_val : (e j₀).val = b := by simp [j₀]
    have hfx : 1 - ε' ≤ f (e j₀).val.val (e j₀).val.property x := by
      have : 1 - ε' < f b.val b.property x := hxb
      have heq : f (e j₀).val.val (e j₀).val.property x = f b.val b.property x := by
        congr 1
        · exact congrArg Subtype.val hj₀_val
      linarith
    have hFj₀ : 1 - δ < F j₀ x := hhigh _ hfx
    have hle_sum : F j₀ x ≤ g x :=
      Finset.single_le_sum (f := fun j => F j x) (fun j _ => hσ.nonneg _) (Finset.mem_univ j₀)
    have hδ_le : δ ≤ ε := le_trans (min_le_right _ _) hε'_le
    linarith
  · have hlt_each : ∀ j : Fin N, F j x₀ < ε' / N := by
      intro j
      have hfx₀ : f (e j).val.val (e j).val.property x₀ ≤ ε' := by
        linarith [hf_x₀ (e j).val.val (e j).val.property]
      exact lt_of_lt_of_le (hlow _ hfx₀) (min_le_left _ _)
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
    have hsum_lt : ∑ j : Fin N, F j x₀ < ∑ _j : Fin N, (ε' / N) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hlt_each j)
    have hsum_eq : ∑ _j : Fin N, (ε' / (N : ℝ)) = ε' := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hN_posR]
    change ∑ j : Fin N, F j x₀ < ε
    linarith

/-- **Lemma 3.3(i)** (`arXiv:2406.10002v2`, Section 3, `\label{lem:setset}`):
Let `A, B ⊆ K` be disjoint closed subsets of a compact set `K ⊆ ℝ^n`. For every `ε > 0`, there
exists `h ∈ 𝒩_3` such that `h x < ε` on `B` and `h x > 1 - ε` on `A`. -/
theorem lemma_setset_i {σ : ℝ → ℝ} (hσ : IsSquashingFunction σ) {n : ℕ}
    {K A B : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hAK : A ⊆ K) (hBK : B ⊆ K) (hA : IsClosed A) (hB : IsClosed B)
    (hdisj : Disjoint A B) {ε : ℝ} (hε : 0 < ε) :
    ∃ h ∈ NN σ n 3, (∀ x ∈ B, h x < ε) ∧ (∀ x ∈ A, 1 - ε < h x) := by
  by_cases hAempty : A = ∅
  · subst hAempty
    exact ⟨fun _ => 0, NN_const (by decide) 0, fun _ _ => hε, fun _ hx => False.elim hx⟩
  have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hAempty
  let ε' := min ε (1 / 4)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left ε (1 / 4)
  have hε'_lt : ε' < 1 / 3 := lt_of_le_of_lt (min_le_right ε (1 / 4)) (by norm_num)
  have hchoice : ∀ a ∈ A, ∃ g ∈ NN σ n 2, (∀ x ∈ B, g x < ε' / 2) ∧ 1 - ε' / 2 < g a := by
    intro a ha
    have haB : a ∉ B := Set.disjoint_left.mp hdisj ha
    obtain ⟨g0, hg0_mem, hg0B, hg0a⟩ :=
      lemma_ptset hσ hK hBK hB (hAK ha) haB (ε := ε' / 2) (by linarith)
    refine ⟨fun x => 1 + (-1) * g0 x, NN_affine_scale (k := 2) (by decide) hg0_mem 1 (-1),
      ?_, ?_⟩
    · intro x hx; linarith [hg0B x hx]
    · linarith
  choose g hg_mem hg_B hg_a using hchoice
  let U : ∀ a : A, Set (Fin n → ℝ) := fun a => {x | 1 - ε' < g a.val a.property x}
  have hU_open : ∀ a : A, IsOpen (U a) := fun a =>
    isOpen_lt continuous_const (NN_continuous hσ.continuous (hg_mem a.val a.property))
  have hA_cov : A ⊆ ⋃ a : A, U a := by
    intro a ha
    rw [Set.mem_iUnion]
    refine ⟨⟨a, ha⟩, ?_⟩
    change 1 - ε' < g a ha a
    linarith [hg_a a ha]
  have hA_comp : IsCompact A := hK.of_isClosed_subset hA hAK
  obtain ⟨S, hS_cov⟩ := hA_comp.elim_finite_subcover U hU_open hA_cov
  have hS_ne : S.Nonempty := by
    obtain ⟨a, ha⟩ := hAne
    have hmem := hS_cov ha
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨i, hi, _⟩ := hmem
    exact ⟨i, hi⟩
  let N := S.card
  have hN_pos : 0 < N := Finset.card_pos.mpr hS_ne
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let δ := min (ε' / N) ε'
  have hδ_pos : 0 < δ := lt_min (div_pos hε'_pos hN_posR) hε'_pos
  have hδ_lt_half : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hε'_sep : ε' < 1 - ε' := by linarith
  obtain ⟨s, t, _, _, htail⟩ := lemma_ptpt hσ (ne_of_lt hε'_sep) hδ_pos
  obtain ⟨hlow, hhigh⟩ := htail hε'_sep hδ_lt_half
  let e : Fin N ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let F : Fin N → (Fin n → ℝ) → ℝ := fun j x =>
    σ (s + t * g (e j).val.val (e j).val.property x)
  have hF_mem : ∀ j : Fin N, F j ∈ NNSigmaLayer σ n 2 := by
    intro j
    exact ⟨fun x => s + t * g (e j).val.val (e j).val.property x,
      NN_affine_scale (k := 2) (by decide) (hg_mem (e j).val.val (e j).val.property) s t, rfl⟩
  let h : (Fin n → ℝ) → ℝ := fun x => ∑ j : Fin N, F j x
  refine ⟨h, NN_sum_NNSigmaLayer (k := 2) (by decide) F hF_mem, ?_, ?_⟩
  · intro x hx
    have hlt_each : ∀ j : Fin N, F j x < ε' / N := by
      intro j
      have hgx : g (e j).val.val (e j).val.property x ≤ ε' := by
        linarith [hg_B (e j).val.val (e j).val.property x hx]
      exact lt_of_lt_of_le (hlow _ hgx) (min_le_left _ _)
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
    have hsum_lt : ∑ j : Fin N, F j x < ∑ _j : Fin N, (ε' / N) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hlt_each j)
    have hsum_eq : ∑ _j : Fin N, (ε' / (N : ℝ)) = ε' := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hN_posR]
    change ∑ j : Fin N, F j x < ε
    linarith
  · intro x hx
    have hmem := hS_cov hx
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨a, haS, hxa⟩ := hmem
    let j₀ : Fin N := e.symm ⟨a, haS⟩
    have hj₀_val : (e j₀).val = a := by simp [j₀]
    have hgx : 1 - ε' ≤ g (e j₀).val.val (e j₀).val.property x := by
      have : 1 - ε' < g a.val a.property x := hxa
      have heq : g (e j₀).val.val (e j₀).val.property x = g a.val a.property x := by
        congr 1
        · exact congrArg Subtype.val hj₀_val
      linarith
    have hFj₀ : 1 - δ < F j₀ x := hhigh _ hgx
    have hle_sum : F j₀ x ≤ h x :=
      Finset.single_le_sum (f := fun j => F j x) (fun j _ => hσ.nonneg _) (Finset.mem_univ j₀)
    have hδ_le : δ ≤ ε := le_trans (min_le_right _ _) hε'_le
    linarith

/-- **Lemma 3.3(ii)** (`arXiv:2406.10002v2`, Section 3, `\label{lem:setset}`):
Let `A, B ⊆ K` be disjoint closed subsets of a compact set `K ⊆ ℝ^n`. For every `ε > 0`, there
exists `H ∈ 𝒩_3^σ` such that `0 ≤ H x ≤ 1` everywhere, `H x < ε` on `B`, and `1 - ε < H x`
on `A`. -/
theorem lemma_setset_ii {σ : ℝ → ℝ} (hσ : IsSquashingFunction σ) {n : ℕ}
    {K A B : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hAK : A ⊆ K) (hBK : B ⊆ K) (hA : IsClosed A) (hB : IsClosed B)
    (hdisj : Disjoint A B) {ε : ℝ} (hε : 0 < ε) :
    ∃ H ∈ NNSigmaLayer σ n 3,
      (∀ x, 0 ≤ H x ∧ H x ≤ 1) ∧
      (∀ x ∈ B, H x < ε) ∧
      (∀ x ∈ A, 1 - ε < H x) := by
  let ε' := min ε (1 / 4)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left ε (1 / 4)
  have hε'_lt : ε' < 1 / 2 := lt_of_le_of_lt (min_le_right ε (1 / 4)) (by norm_num)
  obtain ⟨h, hh_mem, hhB, hhA⟩ := lemma_setset_i hσ hK hAK hBK hA hB hdisj hε'_pos
  have hsep : ε' < 1 - ε' := by linarith
  obtain ⟨s, t, _, _, htail⟩ := lemma_ptpt hσ (ne_of_lt hsep) hε'_pos
  obtain ⟨hlow, hhigh⟩ := htail hsep hε'_lt
  let H : (Fin n → ℝ) → ℝ := fun x => σ (s + t * h x)
  have hH_mem : H ∈ NNSigmaLayer σ n 3 :=
    ⟨fun x => s + t * h x, NN_affine_scale (k := 3) (by decide) hh_mem s t, rfl⟩
  refine ⟨H, hH_mem, fun x => ⟨hσ.nonneg _, hσ.le_one _⟩, ?_, ?_⟩
  · intro x hx
    exact lt_of_lt_of_le (hlow _ (le_of_lt (hhB x hx))) hε'_le
  · intro x hx
    have := hhigh _ (le_of_lt (hhA x hx))
    linarith

end

end Papers.arxiv_2406_10002
