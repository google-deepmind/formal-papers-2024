module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayok Chakravarty, Dhruv Mubayi, "Combining
   the theorems of Tur\'an and de Bruijn-Erd\H os", arXiv:2411.14634,
   https://arxiv.org/abs/2411.14634. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2411_14634.Defs

import Papers.arxiv_2411_14634.PNTShortInterval
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Configuration
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Auxiliary Constructions for Tightness and Planar Realizations

This internal helper module provides the near-pencil and recursive family constructions, the
finite projective plane block embedding from `PG(2, q)`, the prime-gap parameter bounds, and
planar incidence lemmas supporting `Papers.arxiv_2411_14634.Tightness`.

## Source correspondence
* Near-pencil and recursive family $\mathcal{L}_n(s)$ (`scover.tex`,
  lines 661–666): `nearPencil`, `recursiveTightFamily`, `recursiveTightFamily_spec`.
* Projective plane block and short prime-gap parameters (`scover.tex`, lines 668–681):
  `exists_projPlane_block`, `exists_prime_quad_params`.
* Planar incidence helpers (`scover.tex`, lines 141–145): `affineSubspace_inter_card_le_one`,
  `planarGridPt`, `planarConcLine`, `planarHorizLine`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2411_14634

/-! ### 1. Near-Pencil and Recursive Tightness Family -/

section RecursiveAux

/-- The near-pencil on `Finset.range n`, consisting of `[0, n - 1)` together with the `n - 1`
pairs `{i, n - 1}` for `i < n - 1`. -/
def nearPencil (n : ℕ) : Finset (Finset ℕ) :=
  insert (Finset.range (n - 1))
    ((Finset.range (n - 1)).image fun i ↦ ({i, n - 1} : Finset ℕ))

/-- For `n ≥ 3`, `nearPencil n` has `n` lines. -/
theorem nearPencil_card {n : ℕ} (hn : 3 ≤ n) :
    (nearPencil n).card = n := by
  rw [nearPencil, Finset.card_insert_of_notMem, Finset.card_image_of_injOn]
  · simp only [Finset.card_range]
    omega
  · intro i hi j hj hij
    dsimp only at hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have hmem : i ∈ ({j, n - 1} : Finset ℕ) := by
      rw [← hij]
      exact Finset.mem_insert_self i _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · rfl
    · omega
  · simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro i hi heq
    have hmem : n - 1 ∈ Finset.range (n - 1) := by
      rw [← heq]
      simp
    simp at hmem

/-- Every line in `nearPencil n` has size at most `n - 1` when `3 ≤ n`. -/
theorem nearPencil_card_le {n : ℕ} (hn : 3 ≤ n) {A : Finset ℕ} (hA : A ∈ nearPencil n) :
    A.card ≤ n - 1 := by
  rcases Finset.mem_insert.mp hA with rfl | hA
  · simp
  · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [Finset.card_pair (by omega)]
    omega

/-- For `3 ≤ n`, `nearPencil n` is a `2`-cover of `Finset.range n`. -/
theorem nearPencil_isSCover {n : ℕ} (hn : 3 ≤ n) :
    IsSCover 2 (Finset.range n) (nearPencil n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA x hx
    rw [Finset.mem_range]
    rcases Finset.mem_insert.mp hA with rfl | hA
    · rw [Finset.mem_range] at hx
      omega
    · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
  · intro A hA B hB hAB
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_inter] at hx hy
    rcases Finset.mem_insert.mp hA with rfl | hA <;>
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact absurd rfl hAB
    · rcases Finset.mem_image.mp hB with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hx hy
      omega
    · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hx hy
      omega
    · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hi hj
      have hij : i ≠ j := fun h ↦ hAB (by subst h; rfl)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      omega
  · intro S hS hScard
    obtain ⟨x, y, hxS, hyS, hxy⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
    have hxn : x < n := Finset.mem_range.mp (hS hxS)
    have hyn : y < n := Finset.mem_range.mp (hS hyS)
    by_cases hx_last : x = n - 1
    · refine ⟨{y, n - 1}, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))), ?_⟩
      rw [two_le_card_inter_iff]
      exact ⟨x, hxS, y, hyS, hxy, by simp [hx_last], by simp⟩
    · by_cases hy_last : y = n - 1
      · refine ⟨{x, n - 1}, Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))), ?_⟩
        rw [two_le_card_inter_iff]
        exact ⟨x, hxS, y, hyS, hxy, by simp, by simp [hy_last]⟩
      · refine ⟨Finset.range (n - 1), Finset.mem_insert_self _ _, ?_⟩
        rw [two_le_card_inter_iff]
        exact ⟨x, hxS, y, hyS, hxy, Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩

/-- Recursive tight `s`-cover family on `Finset.range ((s - 1) * t + 1)` built from `nearPencil`
at `s = 2` by adjoining disjoint blocks of size `t`. -/
def recursiveTightFamily : ℕ → ℕ → Finset (Finset ℕ)
  | 0, _ => ∅
  | 1, _ => ∅
  | 2, t => nearPencil (t + 1)
  | s + 1, t => insert (Finset.Ico ((s - 1) * t + 1) (s * t + 1)) (recursiveTightFamily s t)

/-- Properties of `recursiveTightFamily s t` for `2 ≤ s` and `2 ≤ t`. -/
theorem recursiveTightFamily_spec :
    ∀ {s t : ℕ}, 2 ≤ s → 2 ≤ t →
      (recursiveTightFamily s t).card = t + s - 1 ∧
      IsSCover s (Finset.range ((s - 1) * t + 1)) (recursiveTightFamily s t) ∧
      ∀ A ∈ recursiveTightFamily s t, A.card ≤ t
  | 0, _, hs, _ => by omega
  | 1, _, hs, _ => by omega
  | 2, t, _, ht => by
    have hrec2 : recursiveTightFamily 2 t = nearPencil (t + 1) := rfl
    have hrange2 : (2 - 1) * t + 1 = t + 1 := by omega
    rw [hrec2, hrange2]
    refine ⟨?_, nearPencil_isSCover (by omega), ?_⟩
    · rw [nearPencil_card (by omega)]
      omega
    · intro A hA
      have := nearPencil_card_le (by omega : 3 ≤ t + 1) hA
      omega
  | s + 3, t, _, ht => by
    obtain ⟨hcard', hcov', hmax'⟩ := recursiveTightFamily_spec (s := s + 2) (by omega) ht
    let m := (s + 1) * t + 1
    let T := Finset.Ico m ((s + 2) * t + 1)
    have hrec : recursiveTightFamily (s + 3) t = insert T (recursiveTightFamily (s + 2) t) := rfl
    have hm_le : m ≤ (s + 2) * t + 1 := by
      have : (s + 1) * t ≤ (s + 2) * t := Nat.mul_le_mul_right t (by omega)
      omega
    have hT_card : T.card = t := by
      rw [Nat.card_Ico]
      have : (s + 2) * t = (s + 1) * t + t := by ring
      omega
    have hT_disj : ∀ A ∈ recursiveTightFamily (s + 2) t, Disjoint A T := by
      intro A hA
      rw [Finset.disjoint_left]
      intro x hxA hxT
      have hxm : x < m := Finset.mem_range.mp (hcov'.1 A hA hxA)
      have hmx : m ≤ x := (Finset.mem_Ico.mp hxT).1
      omega
    have hT_notMem : T ∉ recursiveTightFamily (s + 2) t := by
      intro hmem
      have hdisj := hT_disj T hmem
      rw [Finset.disjoint_self_iff_empty] at hdisj
      rw [hdisj, Finset.card_empty] at hT_card
      omega
    rw [hrec]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hT_notMem, hcard']
      omega
    · refine ⟨?_, ?_, ?_⟩
      · intro A hA x hx
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
        · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (hcov'.1 A hA hx)) hm_le)
      · intro A hA B hB hAB
        rcases Finset.mem_insert.mp hA with rfl | hA <;>
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact absurd rfl hAB
        · rw [Finset.disjoint_iff_inter_eq_empty.mp (hT_disj B hB).symm]
          simp
        · rw [Finset.disjoint_iff_inter_eq_empty.mp (hT_disj A hA)]
          simp
        · exact hcov'.2.1 A hA B hB hAB
      · intro S hS hScard
        by_cases hST : 2 ≤ (S ∩ T).card
        · exact ⟨T, Finset.mem_insert_self _ _, hST⟩
        · let X' := Finset.range m
          have hsub_union : S ⊆ X' ∪ T := by
            intro x hx
            have hxlt : x < (s + 2) * t + 1 := Finset.mem_range.mp (hS hx)
            rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            omega
          have hpart : S = (S ∩ X') ∪ (S ∩ T) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_inter]
            exact ⟨fun hx ↦ (Finset.mem_union.mp (hsub_union hx)).imp (fun h ↦ ⟨hx, h⟩)
              (fun h ↦ ⟨hx, h⟩), fun h ↦ h.elim And.left And.left⟩
          have hle_sum : S.card ≤ (S ∩ X').card + (S ∩ T).card := by
            calc S.card = ((S ∩ X') ∪ (S ∩ T)).card := congrArg Finset.card hpart
              _ ≤ (S ∩ X').card + (S ∩ T).card := Finset.card_union_le _ _
          have hSX_ge : s + 2 ≤ (S ∩ X').card := by omega
          obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hSX_ge
          have hS₀X' : S₀ ⊆ X' := hS₀_sub.trans Finset.inter_subset_right
          obtain ⟨A, hAL, h2⟩ := hcov'.2.2 S₀ hS₀X' hS₀_card
          refine ⟨A, Finset.mem_insert_of_mem hAL, ?_⟩
          exact h2.trans (Finset.card_le_card (Finset.inter_subset_inter_right
            (hS₀_sub.trans Finset.inter_subset_left)))
    · intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hA
      · exact hT_card.le
      · exact hmax' A hA

end RecursiveAux

/-! ### 2. Projective Plane Block and Prime-Gap Parameter Bounds -/

section AsymptoticAux

open scoped LinearAlgebra.Projectivization

/-- Realizes the finite projective plane `PG(2, q)` on the interval `[offset, offset + q^2 + q + 1)`
with `q^2 + q + 1` lines of size `q + 1` covering every pair of points. -/
theorem exists_projPlane_block (q : ℕ) (hq : q.Prime) (offset : ℕ) :
    ∃ Lpp : Finset (Finset ℕ),
      Lpp.card = q ^ 2 + q + 1 ∧
      (∀ A ∈ Lpp, A ⊆ Finset.Ico offset (offset + (q ^ 2 + q + 1)) ∧ A.card = q + 1) ∧
      (∀ A ∈ Lpp, ∀ B ∈ Lpp, A ≠ B → (A ∩ B).card ≤ 1) ∧
      (∀ S ⊆ Finset.Ico offset (offset + (q ^ 2 + q + 1)), S.card = 2 →
        ∃ A ∈ Lpp, 2 ≤ (S ∩ A).card) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  let P := ℙ (ZMod q) (Fin 3 → ZMod q)
  have instFintypeP : Fintype P := Fintype.ofFinite P
  have hcard_nat : Nat.card P = q ^ 2 + q + 1 := by
    rw [Projectivization.card_of_finrank (ZMod q) (Fin 3 → ZMod q)
      (Module.finrank_fin_fun (ZMod q)), Nat.card_eq_fintype_card, ZMod.card]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  have hcardP : Fintype.card P = q ^ 2 + q + 1 := by
    rw [← Nat.card_eq_fintype_card, hcard_nat]
  have hord_eq : Configuration.ProjectivePlane.order P P = q := by
    have hcp := Configuration.ProjectivePlane.card_points P P
    rw [hcardP] at hcp
    have hord_pos : 0 < Configuration.ProjectivePlane.order P P :=
      lt_trans zero_lt_one (Configuration.ProjectivePlane.one_lt_order P P)
    have hq_pos : 0 < q := hq.pos
    nlinarith
  have hptCount : ∀ l : P, Configuration.pointCount P l = q + 1 := by
    intro l
    rw [Configuration.ProjectivePlane.pointCount_eq P l, hord_eq]
  let eP : P ≃ Fin (q ^ 2 + q + 1) := Fintype.equivFinOfCardEq hcardP
  let embed : P → ℕ := fun p ↦ offset + (eP p).1
  have hembed_inj : Function.Injective embed := by
    intro p₁ p₂ h
    exact eP.injective (Fin.ext (Nat.add_left_cancel h))
  let linePts : P → Finset ℕ := fun l ↦ (Finset.univ.filter fun p : P ↦ p ∈ l).image embed
  have hline_card : ∀ l : P, (linePts l).card = q + 1 := by
    intro l
    dsimp only [linePts]
    rw [Finset.card_image_of_injective _ hembed_inj]
    have hfilt : (Finset.univ.filter fun p : P ↦ p ∈ l).card =
        Fintype.card { p : P // p ∈ l } := by
      rw [Fintype.card_subtype]
    rw [hfilt, ← Nat.card_eq_fintype_card]
    exact hptCount l
  have hline_inj : Function.Injective linePts := by
    intro l₁ l₂ h
    by_contra hne
    have h2 : 1 < (linePts l₁).card := by
      have hc := hline_card l₁
      have := hq.two_le
      omega
    obtain ⟨x, y, hx₁, hy₁, hxy⟩ := Finset.one_lt_card_iff.mp h2
    have hx₂ : x ∈ linePts l₂ := h ▸ hx₁
    have hy₂ : y ∈ linePts l₂ := h ▸ hy₁
    rcases Finset.mem_image.mp hx₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hy₁ with ⟨p₂, hp₂, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨p₁', hp₁', h1⟩
    rcases Finset.mem_image.mp hy₂ with ⟨p₂', hp₂', h2'⟩
    have hp₁_eq : p₁' = p₁ := hembed_inj h1
    have hp₂_eq : p₂' = p₂ := hembed_inj h2'
    rw [hp₁_eq] at hp₁'
    rw [hp₂_eq] at hp₂'
    have hp_ne : p₁ ≠ p₂ := fun hp ↦ hxy (congrArg embed hp)
    exact absurd ((Configuration.Nondegenerate.eq_or_eq (Finset.mem_filter.mp hp₁).2
      (Finset.mem_filter.mp hp₂).2 (Finset.mem_filter.mp hp₁').2
      (Finset.mem_filter.mp hp₂').2).resolve_left hp_ne) hne
  refine ⟨Finset.univ.image linePts, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hline_inj, Finset.card_univ, hcardP]
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨l, _, rfl⟩
    refine ⟨?_, hline_card l⟩
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    rw [Finset.mem_Ico]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (eP p).2 _⟩
  · intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨l₂, _, rfl⟩
    have hl_ne : l₁ ≠ l₂ := fun h ↦ hAB (congrArg linePts h)
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_inter] at hx hy
    rcases Finset.mem_image.mp hx.1 with ⟨p₁, hp₁l₁, rfl⟩
    rcases Finset.mem_image.mp hx.2 with ⟨p₁', hp₁l₂, h1⟩
    rcases Finset.mem_image.mp hy.1 with ⟨p₂, hp₂l₁, rfl⟩
    rcases Finset.mem_image.mp hy.2 with ⟨p₂', hp₂l₂, h2⟩
    have hp₁_eq : p₁' = p₁ := hembed_inj h1
    have hp₂_eq : p₂' = p₂ := hembed_inj h2
    rw [hp₁_eq] at hp₁l₂
    rw [hp₂_eq] at hp₂l₂
    by_contra hxy
    have hp_ne : p₁ ≠ p₂ := fun hp ↦ hxy (congrArg embed hp)
    exact absurd ((Configuration.Nondegenerate.eq_or_eq (Finset.mem_filter.mp hp₁l₁).2
      (Finset.mem_filter.mp hp₂l₁).2 (Finset.mem_filter.mp hp₁l₂).2
      (Finset.mem_filter.mp hp₂l₂).2).resolve_left hp_ne) hl_ne
  · intro S hS hScard
    obtain ⟨x, y, hxS, hyS, hxy⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
    have hx_ico := Finset.mem_Ico.mp (hS hxS)
    have hy_ico := Finset.mem_Ico.mp (hS hyS)
    let p₁ : P := eP.symm ⟨x - offset, by omega⟩
    let p₂ : P := eP.symm ⟨y - offset, by omega⟩
    have hp₁_eq : embed p₁ = x := by
      simp [embed, p₁]
      omega
    have hp₂_eq : embed p₂ = y := by
      simp [embed, p₂]
      omega
    have hp_ne : p₁ ≠ p₂ := fun h ↦ hxy (by rw [← hp₁_eq, ← hp₂_eq, h])
    let l : P := @Configuration.HasLines.mkLine P P _ _ p₁ p₂ hp_ne
    obtain ⟨hp₁l, hp₂l⟩ := @Configuration.HasLines.mkLine_ax P P _ _ p₁ p₂ hp_ne
    refine ⟨linePts l, Finset.mem_image_of_mem _ (Finset.mem_univ l), ?_⟩
    rw [two_le_card_inter_iff]
    exact ⟨x, hxS, y, hyS, hxy,
      hp₁_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, hp₁l⟩),
      hp₂_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p₂, hp₂l⟩)⟩

private lemma real_prime_quad_bounds {x η ε s q : ℝ}
    (hη_pos : 0 < η) (hη_le1 : η ≤ 1 / 4) (hη_le2 : η ≤ ε / 6)
    (hs3 : 3 ≤ s) (h16 : 16 / η ≤ x) (h8s : 8 * s / η ≤ x)
    (hq_lo : x < q) (hq_hi : q ≤ x * (1 + η)) :
    q ^ 2 + q + 1 ≤ 2 * x ^ 2 ∧
    q ^ 2 + q + 1 + s ≤ (1 + ε) * x ^ 2 ∧
    s < q ∧
    q + 1 ≤ x ^ 2 - 1 := by
  have hx_ge16 : 16 ≤ x := by
    have h1 : 16 / (1 / 4 : ℝ) ≤ 16 / η :=
      div_le_div_of_nonneg_left (by norm_num) hη_pos hη_le1
    linarith
  have h16_mul : 16 ≤ η * x := by
    have := mul_le_mul_of_nonneg_left h16 hη_pos.le
    rwa [mul_div_cancel₀ _ hη_pos.ne'] at this
  have h8s_mul : 8 * s ≤ η * x := by
    have := mul_le_mul_of_nonneg_left h8s hη_pos.le
    rwa [mul_div_cancel₀ _ hη_pos.ne'] at this
  have hlin : (5 / 4 : ℝ) * x + 1 ≤ (η / 8) * x ^ 2 := by nlinarith
  have hsq_s : s ≤ (η / 8) * x ^ 2 := by nlinarith
  have hq_le : q ≤ (5 / 4 : ℝ) * x := by nlinarith
  have hq_sq : q ^ 2 ≤ x ^ 2 * (1 + η) ^ 2 := by
    calc q ^ 2 ≤ (x * (1 + η)) ^ 2 := pow_le_pow_left₀ (by linarith) hq_hi 2
      _ = x ^ 2 * (1 + η) ^ 2 := by ring
  have hη_sq : (1 + η) ^ 2 + η / 4 ≤ 1 + (5 / 2) * η := by nlinarith
  have hquad : q ^ 2 + q + 1 ≤ (1 + (5 / 2) * η) * x ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- Chooses a threshold `N₀` above which a prime `q` from the classical Prime Number Theorem
(`eventually_exists_prime_Ioc_mul`) fits a projective plane block `q^2 + q + 1` alongside `s - 3`
blocks of size `(n - 1)/(s - 1)`. -/
theorem exists_prime_quad_params {s : ℕ} (hs : 3 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ q : ℕ, q.Prime ∧
        (s - 3) * ((n - 1) / (s - 1)) + (q ^ 2 + q + 1) ≤ n ∧
        n - (s - 3) * ((n - 1) / (s - 1)) - (q ^ 2 + q + 1) ≤ (n - 1) / (s - 1) ∧
        q + 1 ≤ (n - 1) / (s - 1) ∧
        ((q ^ 2 + q + s - 1 : ℕ) : ℝ) ≤ (1 + ε) * ((n : ℝ) / ((s : ℝ) - 1)) := by
  let η : ℝ := min (1 / 4) (ε / 6)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_le1 : η ≤ 1 / 4 := min_le_left _ _
  have hη_le2 : η ≤ ε / 6 := min_le_right _ _
  obtain ⟨X₁, hX₁, hprime⟩ := eventually_exists_prime_Ioc_mul hη_pos
  let B : ℝ := max X₁ (max (16 / η) (8 * (s : ℝ) / η))
  have hB_pos : 0 < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨Nat.ceil (B ^ 2 * ((s : ℝ) - 1)) + s + 2, fun n hn ↦ ?_⟩
  have hs3_r : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  let x : ℝ := Real.sqrt ((n : ℝ) / ((s : ℝ) - 1))
  have hx_sq : x ^ 2 = (n : ℝ) / ((s : ℝ) - 1) := Real.sq_sqrt (by positivity)
  have hB_sq_le : B ^ 2 ≤ x ^ 2 := by
    rw [hx_sq, le_div_iff₀ hs1_pos]
    exact (Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : Nat.ceil (B ^ 2 * ((s : ℝ) - 1)) ≤ n))
  have hB_le_x : B ≤ x := by
    have hx_nonneg : 0 ≤ x := Real.sqrt_nonneg _
    nlinarith
  have hX₁_le : X₁ ≤ x := (le_max_left _ _).trans hB_le_x
  have h16_le : 16 / η ≤ x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hB_le_x
  have h8s_le : 8 * (s : ℝ) / η ≤ x :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hB_le_x
  obtain ⟨q, hq, hxq, hq_upper⟩ := hprime x hX₁_le
  obtain ⟨hq_2x, hq_eps, hs_lt_q, hq1_x2⟩ :=
    real_prime_quad_bounds hη_pos hη_le1 hη_le2 hs3_r h16_le h8s_le hxq hq_upper
  let ℓ := (n - 1) / (s - 1)
  let m := (s - 1) * ℓ
  have hℓ_mul_le : m ≤ n - 1 := Nat.mul_div_le (n - 1) (s - 1)
  have hℓ_mul_ge : n - (s - 1) ≤ m := by
    let r := (n - 1) % (s - 1)
    have hrem : r < s - 1 := Nat.mod_lt (n - 1) (by omega)
    have hdiv : m + r = n - 1 := Nat.div_add_mod (n - 1) (s - 1)
    omega
  have hℓ_le_x2 : (ℓ : ℝ) ≤ x ^ 2 := by
    rw [hx_sq, le_div_iff₀ hs1_pos]
    have hm_r : (m : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hℓ_mul_le
    dsimp [m] at hm_r
    push_cast [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 1 ≤ n)] at hm_r
    linarith
  refine ⟨q, hq, ?_, ?_, ?_, ?_⟩
  · have h1 : (((s - 3) * ℓ : ℕ) : ℝ) ≤ ((s : ℝ) - 3) * x ^ 2 := by
      push_cast [Nat.cast_sub hs]
      exact mul_le_mul_of_nonneg_left hℓ_le_x2 (by linarith)
    have h2 : ((q ^ 2 + q + 1 : ℕ) : ℝ) ≤ 2 * x ^ 2 := by
      push_cast
      exact hq_2x
    have hxx : ((s : ℝ) - 1) * x ^ 2 = (n : ℝ) := by
      rw [hx_sq, mul_div_cancel₀ _ hs1_pos.ne']
    have hsum_r : (((s - 3) * ℓ + (q ^ 2 + q + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
      calc (((s - 3) * ℓ + (q ^ 2 + q + 1) : ℕ) : ℝ)
          = (((s - 3) * ℓ : ℕ) : ℝ) + ((q ^ 2 + q + 1 : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ((s : ℝ) - 3) * x ^ 2 + 2 * x ^ 2 := add_le_add h1 h2
        _ = ((s : ℝ) - 1) * x ^ 2 := by ring
        _ = (n : ℝ) := hxx
    exact_mod_cast hsum_r
  · let b := (s - 2) * ℓ
    let c := (s - 3) * ℓ
    have hm_eq : m = b + ℓ := by
      have : s - 1 = (s - 2) + 1 := by omega
      dsimp [m, b]
      rw [this, Nat.add_mul, one_mul]
    have hb_eq : b = c + ℓ := by
      have : s - 2 = (s - 3) + 1 := by omega
      dsimp [b, c]
      rw [this, Nat.add_mul, one_mul]
    have h2 : ℓ + (s - 1) ≤ q ^ 2 + q + 1 := by
      have hsq_gt : x ^ 2 < (q : ℝ) ^ 2 := pow_lt_pow_left₀ hxq (by linarith) (by norm_num)
      have hr : ((ℓ + (s - 1) : ℕ) : ℝ) ≤ ((q ^ 2 + q + 1 : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ s)]
        linarith
      exact_mod_cast hr
    have hstep : n ≤ c + (q ^ 2 + q + 1) + ℓ := by
      calc n ≤ (n - (s - 1)) + (s - 1) := by omega
        _ ≤ m + (s - 1) := Nat.add_le_add_right hℓ_mul_ge _
        _ = c + (ℓ + (s - 1)) + ℓ := by rw [hm_eq, hb_eq]; omega
        _ ≤ c + (q ^ 2 + q + 1) + ℓ := Nat.add_le_add_right (Nat.add_le_add_left h2 c) ℓ
    refine Nat.sub_le_iff_le_add.mpr (Nat.sub_le_iff_le_add.mpr ?_)
    calc n ≤ c + (q ^ 2 + q + 1) + ℓ := hstep
      _ = ℓ + (q ^ 2 + q + 1) + c := by ac_rfl
  · have hr : ((q + 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by
      push_cast
      have hℓ_ge : x ^ 2 - 1 ≤ (ℓ : ℝ) := by
        rw [hx_sq, sub_le_iff_le_add, div_le_iff₀ hs1_pos]
        have hm_r : ((n - (s - 1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hℓ_mul_ge
        dsimp [m] at hm_r
        push_cast [Nat.cast_sub (by omega : s - 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ s)] at hm_r
        linarith
      linarith
    exact_mod_cast hr
  · have hcast : ((q ^ 2 + q + s - 1 : ℕ) : ℝ) ≤ (q : ℝ) ^ 2 + (q : ℝ) + 1 + (s : ℝ) := by
      have hle : ((q ^ 2 + q + s - 1 : ℕ) : ℝ) ≤ ((q ^ 2 + q + s : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le _ 1
      push_cast at hle
      linarith
    rw [← hx_sq]
    linarith

end AsymptoticAux

/-! ### 3. Planar Point-Line Incidence Helpers -/

section PlanarAux

/-- Two distinct `1`-dimensional affine subspaces in $\mathbb{R}^2$ intersect in at most one
point of any finite point set `P`. -/
theorem affineSubspace_inter_card_le_one {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {ℓ₁ ℓ₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {dec₁ : DecidablePred (· ∈ ℓ₁)} {dec₂ : DecidablePred (· ∈ ℓ₂)}
    (hdim₁ : Module.finrank ℝ ℓ₁.direction = 1)
    (hdim₂ : Module.finrank ℝ ℓ₂.direction = 1)
    (hne : ℓ₁ ≠ ℓ₂) :
    ((P.filter (· ∈ ℓ₁)) ∩ (P.filter (· ∈ ℓ₂))).card ≤ 1 := by
  let _ := dec₁; let _ := dec₂
  rw [Finset.card_le_one]
  intro p hp q hq
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hp hq
  by_contra hpq
  have hv_ne : q -ᵥ p ≠ 0 := vsub_ne_zero.mpr (Ne.symm hpq)
  have hv₁ : q -ᵥ p ∈ ℓ₁.direction := AffineSubspace.vsub_mem_direction hq.1.2 hp.1.2
  have hv₂ : q -ᵥ p ∈ ℓ₂.direction := AffineSubspace.vsub_mem_direction hq.2.2 hp.2.2
  have hspan_dim :
      Module.finrank ℝ (Submodule.span ℝ ({q -ᵥ p} : Set (EuclideanSpace ℝ (Fin 2)))) = 1 :=
    finrank_span_singleton hv_ne
  have hdir₁ :
      Submodule.span ℝ ({q -ᵥ p} : Set (EuclideanSpace ℝ (Fin 2))) = ℓ₁.direction :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₁)) (hspan_dim.trans hdim₁.symm)
  have hdir₂ :
      Submodule.span ℝ ({q -ᵥ p} : Set (EuclideanSpace ℝ (Fin 2))) = ℓ₂.direction :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₂)) (hspan_dim.trans hdim₂.symm)
  exact hne (AffineSubspace.ext_of_direction_eq (hdir₁.symm.trans hdir₂) ⟨p, hp.1.2, hp.2.2⟩)

/-- Planar embedding of the grid-plus-apex vertices: `z = (0, 0)` and
`p_{j,i} = ((i + 1)/(j + 1), i + 1)`. -/
noncomputable def planarGridPt {s t : ℕ} :
    (Fin t × Fin (s - 1)) ⊕ Unit → EuclideanSpace ℝ (Fin 2)
  | Sum.inl (j, i) =>
      WithLp.toLp 2 ![((i.1 + 1 : ℕ) : ℝ) / ((j.1 + 1 : ℕ) : ℝ), ((i.1 + 1 : ℕ) : ℝ)]
  | Sum.inr () => WithLp.toLp 2 ![0, 0]

@[simp]
theorem planarGridPt_inl (s t : ℕ) (j : Fin t) (i : Fin (s - 1)) :
    planarGridPt (s := s) (t := t) (Sum.inl (j, i)) =
      WithLp.toLp 2 ![((i.1 + 1 : ℕ) : ℝ) / ((j.1 + 1 : ℕ) : ℝ), ((i.1 + 1 : ℕ) : ℝ)] :=
  rfl

@[simp]
theorem planarGridPt_inr (s t : ℕ) :
    planarGridPt (s := s) (t := t) (Sum.inr ()) = WithLp.toLp 2 ![0, 0] :=
  rfl

/-- Concurrent line `y = (j + 1) * x` through the origin. -/
noncomputable def planarConcLine {t : ℕ} (j : Fin t) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.mk' (WithLp.toLp 2 ![0, 0])
    (Submodule.span ℝ
      ({WithLp.toLp 2 ![1, ((j.1 + 1 : ℕ) : ℝ)]} : Set (EuclideanSpace ℝ (Fin 2))))

@[simp]
theorem planarConcLine_direction {t : ℕ} (j : Fin t) :
    (planarConcLine j).direction =
      Submodule.span ℝ
        ({WithLp.toLp 2 ![1, ((j.1 + 1 : ℕ) : ℝ)]} : Set (EuclideanSpace ℝ (Fin 2))) :=
  AffineSubspace.direction_mk' _ _

/-- Horizontal line `y = i + 1`. -/
noncomputable def planarHorizLine {s : ℕ} (i : Fin (s - 1)) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.mk' (WithLp.toLp 2 ![0, ((i.1 + 1 : ℕ) : ℝ)])
    (Submodule.span ℝ ({WithLp.toLp 2 ![1, 0]} : Set (EuclideanSpace ℝ (Fin 2))))

@[simp]
theorem planarHorizLine_direction {s : ℕ} (i : Fin (s - 1)) :
    (planarHorizLine i).direction =
      Submodule.span ℝ ({WithLp.toLp 2 ![1, 0]} : Set (EuclideanSpace ℝ (Fin 2))) :=
  AffineSubspace.direction_mk' _ _

/-- The planar grid-plus-apex point embedding is injective. -/
theorem planarGridPt_injective (s t : ℕ) :
    Function.Injective (planarGridPt (s := s) (t := t)) := by
  intro u v h
  rcases u with ⟨j₁, i₁⟩ | ⟨⟩ <;> rcases v with ⟨j₂, i₂⟩ | ⟨⟩
  · have hy : ((i₁.1 + 1 : ℕ) : ℝ) = ((i₂.1 + 1 : ℕ) : ℝ) := by
      simpa [planarGridPt] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
    have hi : i₁ = i₂ := Fin.ext (by exact_mod_cast Nat.succ.inj (by exact_mod_cast hy))
    subst hi
    have hx : ((i₁.1 + 1 : ℕ) : ℝ) / ((j₁.1 + 1 : ℕ) : ℝ) =
        ((i₁.1 + 1 : ℕ) : ℝ) / ((j₂.1 + 1 : ℕ) : ℝ) := by
      simpa [planarGridPt] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    have hi_ne : (((i₁.1 + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hj_ne₁ : (((j₁.1 + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hj_ne₂ : (((j₂.1 + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hj_eq : ((j₁.1 + 1 : ℕ) : ℝ) = ((j₂.1 + 1 : ℕ) : ℝ) := by
      rw [div_eq_div_iff hj_ne₁ hj_ne₂] at hx
      exact mul_left_cancel₀ hi_ne hx.symm
    have hj : j₁ = j₂ := Fin.ext (by exact_mod_cast Nat.succ.inj (by exact_mod_cast hj_eq))
    subst hj
    rfl
  · have hy : ((i₁.1 + 1 : ℕ) : ℝ) = 0 := by
      simpa [planarGridPt] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
    linarith [show (0 : ℝ) < ((i₁.1 + 1 : ℕ) : ℝ) by positivity]
  · have hy : (0 : ℝ) = ((i₂.1 + 1 : ℕ) : ℝ) := by
      simpa [planarGridPt] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
    linarith [show (0 : ℝ) < ((i₂.1 + 1 : ℕ) : ℝ) by positivity]
  · rfl

/-- Membership characterization for `planarConcLine j`. -/
theorem mem_planarConcLine_iff {t : ℕ} (j : Fin t) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ planarConcLine j ↔ p 1 = ((j.1 + 1 : ℕ) : ℝ) * p 0 := by
  rw [planarConcLine, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have hc0 : c * 1 = p 0 - 0 := by
      simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hc
    have hc1 : c * ((j.1 + 1 : ℕ) : ℝ) = p 1 - 0 := by
      simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hc
    calc p 1 = c * ((j.1 + 1 : ℕ) : ℝ) := by linarith
      _ = ((j.1 + 1 : ℕ) : ℝ) * p 0 := by
          have hc_eq : c = p 0 := by linarith
          rw [hc_eq, mul_comm]
  · intro hy
    refine ⟨p 0, ?_⟩
    ext k
    fin_cases k <;> simp [hy, mul_comm]

/-- Membership characterization for `planarHorizLine i`. -/
theorem mem_planarHorizLine_iff {s : ℕ} (i : Fin (s - 1)) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ planarHorizLine i ↔ p 1 = ((i.1 + 1 : ℕ) : ℝ) := by
  rw [planarHorizLine, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have hc1 : c * 0 = p 1 - ((i.1 + 1 : ℕ) : ℝ) := by
      simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hc
    linarith
  · intro hy
    refine ⟨p 0, ?_⟩
    ext k
    fin_cases k <;> simp [hy]

end PlanarAux

end Papers.arxiv_2411_14634
