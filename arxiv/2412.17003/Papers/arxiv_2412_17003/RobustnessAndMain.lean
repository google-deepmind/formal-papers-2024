/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Roni Con, arXiv:2412.17003v3 (CC-BY-4.0)
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roni Con, "Anonymous Shamir's
   Secret Sharing via Reed-Solomon Codes Against Permutations, Insertions, and Deletions",
   arXiv:2412.17003v3, 2024. Original paper copyright (c) 2024 Roni Con, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Papers.arxiv_2412_17003.CodingAndAnonymity
public import Papers.arxiv_2412_17003.MinimalSubpairsAndDet
public import Papers.arxiv_2412_17003.SchwartzZippelAndExistence

/-!
# From Determinant Non-Vanishing to Robustness, and Main Existence Theorem

This module proves Proposition 4.1 (`prop:determinant-implies-robustness`) and Theorem 1.1 / 4.2
(`thm:main`) of Con (arXiv:2412.17003v3).

## Main results

- `prop_determinant_implies_robustness`: If `det (V_{I,J}(α)) ≠ 0` whenever `(I, J)` has at most
  `k` minimal equal sub-pairs, then `RS_{n,k}(α)` is `(n - (2k - 1))`-robust against permutations,
  insertions, and deletions.
- `thm_main`: For `k ≥ 2`, `n ≥ 2k - 1`, and `q ≥ 200 * (C(n, 2k - 1) * (2k)!)^2`, there exists an
  evaluation vector `α : Fin n ↪ F_q` whose Reed-Solomon code `RS_{n,k}(α)` is
  `(n - (2k - 1))`-robust against permutations, insertions, and deletions.
-/

namespace Papers.arxiv_2412_17003

open Polynomial
open scoped Matrix

public section

private lemma vMatrix_mulVec_eq {F : Type*} [Field F] {n k : ℕ} (hk : 1 ≤ k)
    (α : Fin n ↪ F) (I J : DistinctSeq n (2 * k - 1))
    (f g : Polynomial F) (hf : f.natDegree < k) (hg : g.natDegree < k) (hg0 : g.coeff 0 = 0)
    (v : Fin (2 * k - 1) → F)
    (hv0 : ∀ h0 : 0 < 2 * k - 1, v ⟨0, h0⟩ = f.coeff 0)
    (hvL : ∀ j : Fin (k - 1), v ⟨j.val + 1, by omega⟩ = f.coeff (j.val + 1))
    (hvR : ∀ j : Fin (k - 1), v ⟨j.val + k, by omega⟩ = -(g.coeff (j.val + 1)))
    (r : Fin (2 * k - 1)) :
    ((vMatrix α k I J) *ᵥ v) r = f.eval (α (I r)) - g.eval (α (J r)) := by
  have hlen1 : 1 + ((k - 1) + (k - 1)) = 2 * k - 1 := by omega
  let eCast : Fin (1 + ((k - 1) + (k - 1))) ≃ Fin (2 * k - 1) :=
    (Fin.castOrderIso hlen1).toEquiv
  let eTail : Fin ((k - 1) + (k - 1)) ≃ Fin (k - 1) ⊕ Fin (k - 1) := finSumFinEquiv.symm
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp eCast, Fin.sum_univ_add, Fin.sum_univ_one]
  rw [← Equiv.sum_comp eTail.symm, Fintype.sum_sum_type]
  have hterm0 : vMatrix α k I J r (eCast (Fin.castAdd ((k - 1) + (k - 1)) 0)) *
      v (eCast (Fin.castAdd ((k - 1) + (k - 1)) 0)) = f.coeff 0 := by
    have hc0 : (eCast (Fin.castAdd ((k - 1) + (k - 1)) 0)).val = 0 := rfl
    have heq : eCast (Fin.castAdd ((k - 1) + (k - 1)) 0) = ⟨0, by omega⟩ := Fin.ext hc0
    rw [heq, hv0 (by omega)]
    simp [vMatrix]
  have htermL : ∑ j : Fin (k - 1),
      vMatrix α k I J r (eCast (Fin.natAdd 1 (eTail.symm (Sum.inl j)))) *
        v (eCast (Fin.natAdd 1 (eTail.symm (Sum.inl j)))) =
      ∑ j : Fin (k - 1), f.coeff (j.val + 1) * (α (I r)) ^ (j.val + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (eCast (Fin.natAdd 1 (eTail.symm (Sum.inl j)))).val = j.val + 1 := by
      simp [eCast, eTail, Fin.natAdd]
      omega
    have heq : eCast (Fin.natAdd 1 (eTail.symm (Sum.inl j))) = ⟨j.val + 1, by omega⟩ :=
      Fin.ext hc
    rw [heq, hvL j]
    have hlt : j.val + 1 < k := by have := j.isLt; omega
    simp [vMatrix, hlt]
    ring
  have htermR : ∑ j : Fin (k - 1),
      vMatrix α k I J r (eCast (Fin.natAdd 1 (eTail.symm (Sum.inr j)))) *
        v (eCast (Fin.natAdd 1 (eTail.symm (Sum.inr j)))) =
      -(∑ j : Fin (k - 1), g.coeff (j.val + 1) * (α (J r)) ^ (j.val + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (eCast (Fin.natAdd 1 (eTail.symm (Sum.inr j)))).val = j.val + k := by
      simp [eCast, eTail, Fin.natAdd]; omega
    have heq : eCast (Fin.natAdd 1 (eTail.symm (Sum.inr j))) = ⟨j.val + k, by omega⟩ :=
      Fin.ext hc
    rw [heq, hvR j]
    have hne0 : j.val + k ≠ 0 := by omega
    have hnlt : ¬ (j.val + k < k) := by omega
    have hpow : j.val + k - k + 1 = j.val + 1 := by omega
    have hk0 : k ≠ 0 := by omega
    simp [vMatrix, hnlt, hk0]
    ring
  rw [hterm0, htermL, htermR]
  have hf_eval : f.eval (α (I r)) =
      f.coeff 0 + ∑ j : Fin (k - 1), f.coeff (j.val + 1) * (α (I r)) ^ (j.val + 1) := by
    rw [Polynomial.eval_eq_sum_range' hf]
    have hrng : Finset.range k = Finset.range (1 + (k - 1)) := by congr 1; omega
    rw [hrng, Finset.sum_range_add, Finset.sum_range_one]
    congr 1
    · simp
    · rw [← Fin.sum_univ_eq_sum_range (fun j ↦ f.coeff (1 + j) * α (I r) ^ (1 + j))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_comm 1 j.val]
  have hg_eval : g.eval (α (J r)) =
      ∑ j : Fin (k - 1), g.coeff (j.val + 1) * (α (J r)) ^ (j.val + 1) := by
    rw [Polynomial.eval_eq_sum_range' hg]
    have hrng : Finset.range k = Finset.range (1 + (k - 1)) := by congr 1; omega
    rw [hrng, Finset.sum_range_add, Finset.sum_range_one]
    simp only [hg0, pow_zero, mul_one, zero_add]
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ g.coeff (1 + j) * α (J r) ^ (1 + j))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_comm 1 j.val]
  rw [hf_eval, hg_eval]
  ring

private lemma swap_minEqualSubpairs {n m : ℕ} (I J : DistinctSeq n m)
    {C₁ C₂ : Finset (Fin m)}
    (hC₁ : C₁ ∈ minEqualSubpairs I J) (hC₂ : C₂ ∈ minEqualSubpairs I J)
    (hne : C₁ ≠ C₂) {a b : Fin m} (ha : a ∈ C₁) (hb : b ∈ C₂) :
    let J' : DistinctSeq n m := (Equiv.swap a b).toEmbedding.trans J
    minEqualSubpairs I J' = (minEqualSubpairs I J \ {C₁, C₂}) ∪ {C₁ ∪ C₂} ∧
      (minEqualSubpairs I J').card + 1 = (minEqualSubpairs I J).card ∧
      ∀ C ∈ minEqualSubpairs I J', J' '' (C : Set (Fin m)) = J '' (C : Set (Fin m)) := by
  classical
  intro J'
  simp only [minEqualSubpairs, Finset.mem_filter, Finset.mem_univ, true_and] at hC₁ hC₂
  have hdisj : Disjoint C₁ C₂ := clm_no_intersection_eq_sub_pair I J hC₁ hC₂ hne
  have ha_not_C₂ : a ∉ C₂ := Finset.disjoint_left.mp hdisj ha
  have hb_not_C₁ : b ∉ C₁ := Finset.disjoint_right.mp hdisj hb
  have hJ'_eq : ∀ x, x ≠ a → x ≠ b → J' x = J x := by
    intro x hxa hxb
    simp [J', Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hJ'_a : J' a = J b := by simp [J']
  have hJ'_b : J' b = J a := by simp [J']
  have h_union_eq : IsEqualSubpair I J' (C₁ ∪ C₂) := by
    refine ⟨⟨a, Finset.mem_union_left C₂ ha⟩, ?_⟩
    have hJ'_img : (C₁ ∪ C₂).image J' = (C₁ ∪ C₂).image J := by
      ext y
      simp only [Finset.mem_image, Finset.mem_union]
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hxa : x = a
        · subst hxa; exact ⟨b, Or.inr hb, hJ'_a.symm⟩
        · by_cases hxb : x = b
          · subst hxb; exact ⟨a, Or.inl ha, hJ'_b.symm⟩
          · exact ⟨x, hx, (hJ'_eq x hxa hxb).symm⟩
      · rintro ⟨x, hx, rfl⟩
        by_cases hxa : x = a
        · subst hxa; exact ⟨b, Or.inr hb, hJ'_b⟩
        · by_cases hxb : x = b
          · subst hxb; exact ⟨a, Or.inl ha, hJ'_a⟩
          · exact ⟨x, hx, hJ'_eq x hxa hxb⟩
    rw [hJ'_img, Finset.image_union, Finset.image_union, hC₁.1.2, hC₂.1.2]
  have h_union_min : IsMinEqualSubpair I J' (C₁ ∪ C₂) := by
    refine ⟨h_union_eq, fun U hU hU_eq ↦ ?_⟩
    have hU_sub : U ⊆ C₁ ∪ C₂ := hU.subset
    by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
    · have hUC₁_eq : IsEqualSubpair I J (U ∩ C₁) := by
        refine ⟨⟨a, Finset.mem_inter.mpr ⟨haU, ha⟩⟩, ?_⟩
        have hsub1 : ((U ∩ C₁).image I).card = (U ∩ C₁).card :=
          Finset.card_image_of_injective _ I.injective
        have hsub2 : ((U ∩ C₁).image J).card = (U ∩ C₁).card :=
          Finset.card_image_of_injective _ J.injective
        refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by rw [hsub1, hsub2])
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hxU, hxC₁⟩ := Finset.mem_inter.mp hx
        have hyC₁ : I x ∈ C₁.image J := by
          rw [← hC₁.1.2]; exact Finset.mem_image_of_mem I hxC₁
        obtain ⟨z, hzC₁, hz_eq⟩ := Finset.mem_image.mp hyC₁
        have hyJ' : I x ∈ U.image J' := by
          rw [← hU_eq.2]; exact Finset.mem_image_of_mem I hxU
        obtain ⟨w, hwU, hw_eq⟩ := Finset.mem_image.mp hyJ'
        by_cases hwa : w = a
        · subst hwa
          have hzb : z = b := J.injective (hz_eq.trans (hw_eq.symm.trans hJ'_a))
          exact absurd (hzb ▸ hzC₁) hb_not_C₁
        · by_cases hwb : w = b
          · subst hwb
            have hza : z = a := J.injective (hz_eq.trans (hw_eq.symm.trans hJ'_b))
            exact Finset.mem_image.mpr
              ⟨z, Finset.mem_inter.mpr ⟨hza ▸ haU, hzC₁⟩, hz_eq⟩
          · have hzw : z = w := J.injective (hz_eq.trans (hw_eq.symm.trans (hJ'_eq w hwa hwb)))
            exact Finset.mem_image.mpr
              ⟨z, Finset.mem_inter.mpr ⟨hzw ▸ hwU, hzC₁⟩, hz_eq⟩
      have hUC₁_full : U ∩ C₁ = C₁ := by
        by_contra hne1
        exact hC₁.2 (U ∩ C₁) (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hne1⟩)
          hUC₁_eq
      have hUC₂_eq : IsEqualSubpair I J (U ∩ C₂) := by
        refine ⟨⟨b, Finset.mem_inter.mpr ⟨hbU, hb⟩⟩, ?_⟩
        have hsub1 : ((U ∩ C₂).image I).card = (U ∩ C₂).card :=
          Finset.card_image_of_injective _ I.injective
        have hsub2 : ((U ∩ C₂).image J).card = (U ∩ C₂).card :=
          Finset.card_image_of_injective _ J.injective
        refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by rw [hsub1, hsub2])
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hxU, hxC₂⟩ := Finset.mem_inter.mp hx
        have hyC₂ : I x ∈ C₂.image J := by
          rw [← hC₂.1.2]; exact Finset.mem_image_of_mem I hxC₂
        obtain ⟨z, hzC₂, hz_eq⟩ := Finset.mem_image.mp hyC₂
        have hyJ' : I x ∈ U.image J' := by
          rw [← hU_eq.2]; exact Finset.mem_image_of_mem I hxU
        obtain ⟨w, hwU, hw_eq⟩ := Finset.mem_image.mp hyJ'
        by_cases hwb : w = b
        · subst hwb
          have hza : z = a := J.injective (hz_eq.trans (hw_eq.symm.trans hJ'_b))
          exact absurd (hza ▸ hzC₂) ha_not_C₂
        · by_cases hwa : w = a
          · subst hwa
            have hzb : z = b := J.injective (hz_eq.trans (hw_eq.symm.trans hJ'_a))
            exact Finset.mem_image.mpr
              ⟨z, Finset.mem_inter.mpr ⟨hzb ▸ hbU, hzC₂⟩, hz_eq⟩
          · have hzw : z = w := J.injective (hz_eq.trans (hw_eq.symm.trans (hJ'_eq w hwa hwb)))
            exact Finset.mem_image.mpr
              ⟨z, Finset.mem_inter.mpr ⟨hzw ▸ hwU, hzC₂⟩, hz_eq⟩
      have hUC₂_full : U ∩ C₂ = C₂ := by
        by_contra hne2
        exact hC₂.2 (U ∩ C₂) (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hne2⟩)
          hUC₂_eq
      apply hU.ne
      ext x
      constructor
      · intro hx; exact hU_sub hx
      · intro hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · rw [← hUC₁_full] at hx1; exact (Finset.mem_inter.mp hx1).1
        · rw [← hUC₂_full] at hx2; exact (Finset.mem_inter.mp hx2).1
    · have himg_sub : insert (J' a) ((U ∩ C₂).image J) ⊆ (U ∩ C₂).image I := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy2
        · have hmem : J' a ∈ C₂.image I := by
            rw [hJ'_a, hC₂.1.2]; exact Finset.mem_image_of_mem J hb
          obtain ⟨z, hzC₂, hz_eq⟩ := Finset.mem_image.mp hmem
          have hzU : I z ∈ U.image I := by
            rw [hU_eq.2, hz_eq]; exact Finset.mem_image_of_mem J' haU
          obtain ⟨w, hwU, hw_eq⟩ := Finset.mem_image.mp hzU
          have hzw : z = w := I.injective hw_eq.symm
          exact Finset.mem_image.mpr ⟨z, Finset.mem_inter.mpr ⟨hzw ▸ hwU, hzC₂⟩, hz_eq⟩
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy2
          obtain ⟨hxU, hxC₂⟩ := Finset.mem_inter.mp hx
          have hxa : x ≠ a := fun h ↦ ha_not_C₂ (h ▸ hxC₂)
          have hxb : x ≠ b := fun h ↦ hbU (h ▸ hxU)
          have hmem : J x ∈ C₂.image I := by
            rw [hC₂.1.2]; exact Finset.mem_image_of_mem J hxC₂
          obtain ⟨z, hzC₂, hz_eq⟩ := Finset.mem_image.mp hmem
          have hzU : I z ∈ U.image I := by
            rw [hU_eq.2, hz_eq, ← hJ'_eq x hxa hxb]
            exact Finset.mem_image_of_mem J' hxU
          obtain ⟨w, hwU, hw_eq⟩ := Finset.mem_image.mp hzU
          have hzw : z = w := I.injective hw_eq.symm
          exact Finset.mem_image.mpr ⟨z, Finset.mem_inter.mpr ⟨hzw ▸ hwU, hzC₂⟩, hz_eq⟩
      have hnot_mem : J' a ∉ (U ∩ C₂).image J := by
        intro hmem
        obtain ⟨x, hx, hx_eq⟩ := Finset.mem_image.mp hmem
        have hbx : b = x := J.injective (hJ'_a.symm.trans hx_eq.symm)
        exact hbU (hbx ▸ (Finset.mem_inter.mp hx).1)
      have hcard_le := Finset.card_le_card himg_sub
      rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injective _ J.injective,
        Finset.card_image_of_injective _ I.injective] at hcard_le
      omega
    · have himg_sub : insert (J' b) ((U ∩ C₁).image J) ⊆ (U ∩ C₁).image I := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy1
        · have hmem : J' b ∈ C₁.image I := by
            rw [hJ'_b, hC₁.1.2]; exact Finset.mem_image_of_mem J ha
          obtain ⟨z, hzC₁, hz_eq⟩ := Finset.mem_image.mp hmem
          have hzU : I z ∈ U.image I := by
            rw [hU_eq.2, hz_eq]; exact Finset.mem_image_of_mem J' hbU
          obtain ⟨w, hwU, hw_eq⟩ := Finset.mem_image.mp hzU
          have hzw : z = w := I.injective hw_eq.symm
          exact Finset.mem_image.mpr ⟨z, Finset.mem_inter.mpr ⟨hzw ▸ hwU, hzC₁⟩, hz_eq⟩
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy1
          obtain ⟨hxU, hxC₁⟩ := Finset.mem_inter.mp hx
          have hxb : x ≠ b := fun h ↦ hb_not_C₁ (h ▸ hxC₁)
          have hxa : x ≠ a := fun h ↦ haU (h ▸ hxU)
          have hmem : J x ∈ C₁.image I := by
            rw [hC₁.1.2]; exact Finset.mem_image_of_mem J hxC₁
          obtain ⟨z, hzC₁, hz_eq⟩ := Finset.mem_image.mp hmem
          have hzU : I z ∈ U.image I := by
            rw [hU_eq.2, hz_eq, ← hJ'_eq x hxa hxb]
            exact Finset.mem_image_of_mem J' hxU
          obtain ⟨w, hwU, hw_eq⟩ := Finset.mem_image.mp hzU
          have hzw : z = w := I.injective hw_eq.symm
          exact Finset.mem_image.mpr ⟨z, Finset.mem_inter.mpr ⟨hzw ▸ hwU, hzC₁⟩, hz_eq⟩
      have hnot_mem : J' b ∉ (U ∩ C₁).image J := by
        intro hmem
        obtain ⟨x, hx, hx_eq⟩ := Finset.mem_image.mp hmem
        have hax : a = x := J.injective (hJ'_b.symm.trans hx_eq.symm)
        exact haU (hax ▸ (Finset.mem_inter.mp hx).1)
      have hcard_le := Finset.card_le_card himg_sub
      rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injective _ J.injective,
        Finset.card_image_of_injective _ I.injective] at hcard_le
      omega
    · have hU_eq_orig : IsEqualSubpair I J U := by
        refine ⟨hU_eq.1, ?_⟩
        have hJ'_U : U.image J' = U.image J := by
          refine Finset.image_congr fun x hx ↦ ?_
          exact hJ'_eq x (fun h ↦ haU (h ▸ hx)) (fun h ↦ hbU (h ▸ hx))
        rw [← hJ'_U, hU_eq.2]
      obtain ⟨r, hrU⟩ := hU_eq.1
      rcases Finset.mem_union.mp (hU_sub hrU) with hr1 | hr2
      · have hUC₁ : IsEqualSubpair I J (U ∩ C₁) := by
          refine ⟨⟨r, Finset.mem_inter.mpr ⟨hrU, hr1⟩⟩, ?_⟩
          have hsub1 : ((U ∩ C₁).image I).card = (U ∩ C₁).card :=
            Finset.card_image_of_injective _ I.injective
          have hsub2 : ((U ∩ C₁).image J).card = (U ∩ C₁).card :=
            Finset.card_image_of_injective _ J.injective
          refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by rw [hsub1, hsub2])
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨hxU, hxC₁⟩ := Finset.mem_inter.mp hx
          have hy1 : I x ∈ C₁.image J := by rw [← hC₁.1.2]; exact Finset.mem_image_of_mem I hxC₁
          have hy2 : I x ∈ U.image J := by
            rw [← hU_eq_orig.2]; exact Finset.mem_image_of_mem I hxU
          obtain ⟨z₁, hz₁, hz₁_eq⟩ := Finset.mem_image.mp hy1
          obtain ⟨z₂, hz₂, hz₂_eq⟩ := Finset.mem_image.mp hy2
          have hz : z₁ = z₂ := J.injective (hz₁_eq.trans hz₂_eq.symm)
          exact Finset.mem_image.mpr ⟨z₁, Finset.mem_inter.mpr ⟨hz ▸ hz₂, hz₁⟩, hz₁_eq⟩
        have hss : U ∩ C₁ ⊂ C₁ := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_right, fun h ↦ haU (Finset.mem_inter.mp (h ▸ ha)).1⟩
        exact hC₁.2 (U ∩ C₁) hss hUC₁
      · have hUC₂ : IsEqualSubpair I J (U ∩ C₂) := by
          refine ⟨⟨r, Finset.mem_inter.mpr ⟨hrU, hr2⟩⟩, ?_⟩
          have hsub1 : ((U ∩ C₂).image I).card = (U ∩ C₂).card :=
            Finset.card_image_of_injective _ I.injective
          have hsub2 : ((U ∩ C₂).image J).card = (U ∩ C₂).card :=
            Finset.card_image_of_injective _ J.injective
          refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by rw [hsub1, hsub2])
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨hxU, hxC₂⟩ := Finset.mem_inter.mp hx
          have hy1 : I x ∈ C₂.image J := by rw [← hC₂.1.2]; exact Finset.mem_image_of_mem I hxC₂
          have hy2 : I x ∈ U.image J := by
            rw [← hU_eq_orig.2]; exact Finset.mem_image_of_mem I hxU
          obtain ⟨z₁, hz₁, hz₁_eq⟩ := Finset.mem_image.mp hy1
          obtain ⟨z₂, hz₂, hz₂_eq⟩ := Finset.mem_image.mp hy2
          have hz : z₁ = z₂ := J.injective (hz₁_eq.trans hz₂_eq.symm)
          exact Finset.mem_image.mpr ⟨z₁, Finset.mem_inter.mpr ⟨hz ▸ hz₂, hz₁⟩, hz₁_eq⟩
        have hss : U ∩ C₂ ⊂ C₂ := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_right, fun h ↦ hbU (Finset.mem_inter.mp (h ▸ hb)).1⟩
        exact hC₂.2 (U ∩ C₂) hss hUC₂
  have h_set_eq : minEqualSubpairs I J' = (minEqualSubpairs I J \ {C₁, C₂}) ∪ {C₁ ∪ C₂} := by
    ext C
    simp only [minEqualSubpairs, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hC
      by_cases hCa : a ∈ C
      · right
        by_contra hneC
        have hdisjC := clm_no_intersection_eq_sub_pair I J' hC h_union_min hneC
        exact Finset.disjoint_left.mp hdisjC hCa (Finset.mem_union_left C₂ ha)
      · by_cases hCb : b ∈ C
        · right
          by_contra hneC
          have hdisjC := clm_no_intersection_eq_sub_pair I J' hC h_union_min hneC
          exact Finset.disjoint_left.mp hdisjC hCb (Finset.mem_union_right C₁ hb)
        · left
          have hCJ : IsEqualSubpair I J C := by
            refine ⟨hC.1.1, ?_⟩
            have himg : C.image J' = C.image J :=
              Finset.image_congr fun x hx ↦ hJ'_eq x (fun h ↦ hCa (h ▸ hx)) (fun h ↦ hCb (h ▸ hx))
            rw [← himg, hC.1.2]
          have hCJ_min : IsMinEqualSubpair I J C := by
            refine ⟨hCJ, fun U hU hU_eq ↦ ?_⟩
            have hUa : a ∉ U := fun h ↦ hCa (hU.subset h)
            have hUb : b ∉ U := fun h ↦ hCb (hU.subset h)
            have hUJ' : IsEqualSubpair I J' U := by
              refine ⟨hU_eq.1, ?_⟩
              have himg : U.image J' = U.image J :=
                Finset.image_congr fun x hx ↦
                  hJ'_eq x (fun h ↦ hUa (h ▸ hx)) (fun h ↦ hUb (h ▸ hx))
              rw [himg, hU_eq.2]
            exact hC.2 U hU hUJ'
          refine ⟨hCJ_min, ?_⟩
          rintro (rfl | rfl)
          · exact hCa ha
          · exact hCb hb
    · rintro (⟨hC, hne12⟩ | rfl)
      · have hne1 : C ≠ C₁ := fun h ↦ hne12 (Or.inl h)
        have hne2 : C ≠ C₂ := fun h ↦ hne12 (Or.inr h)
        have hdisj1 := clm_no_intersection_eq_sub_pair I J hC hC₁ hne1
        have hdisj2 := clm_no_intersection_eq_sub_pair I J hC hC₂ hne2
        have haC : a ∉ C := Finset.disjoint_right.mp hdisj1 ha
        have hbC : b ∉ C := Finset.disjoint_right.mp hdisj2 hb
        have hCJ' : IsEqualSubpair I J' C := by
          refine ⟨hC.1.1, ?_⟩
          have himg : C.image J' = C.image J :=
            Finset.image_congr fun x hx ↦ hJ'_eq x (fun h ↦ haC (h ▸ hx)) (fun h ↦ hbC (h ▸ hx))
          rw [himg, hC.1.2]
        refine ⟨hCJ', fun U hU hU_eq ↦ ?_⟩
        have hUa : a ∉ U := fun h ↦ haC (hU.subset h)
        have hUb : b ∉ U := fun h ↦ hbC (hU.subset h)
        have hUJ : IsEqualSubpair I J U := by
          refine ⟨hU_eq.1, ?_⟩
          have himg : U.image J' = U.image J :=
            Finset.image_congr fun x hx ↦ hJ'_eq x (fun h ↦ hUa (h ▸ hx)) (fun h ↦ hUb (h ▸ hx))
          rw [← himg, hU_eq.2]
        exact hC.2 U hU hUJ
      · exact h_union_min
  have hnot_in : C₁ ∪ C₂ ∉ minEqualSubpairs I J \ {C₁, C₂} := by
    intro hmem
    have hmem' := (Finset.mem_sdiff.mp hmem).1
    simp only [minEqualSubpairs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem'
    apply hmem'.2 C₁ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun h ↦ by
      have : b ∈ C₁ := h ▸ Finset.mem_union_right C₁ hb
      exact hb_not_C₁ this⟩) hC₁.1
  have hsub12 : {C₁, C₂} ⊆ minEqualSubpairs I J := by
    intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC₁⟩
    · rw [Finset.mem_singleton.mp hC]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC₂⟩
  have hcard12 : ({C₁, C₂} : Finset (Finset (Fin m))).card = 2 :=
    Finset.card_pair hne
  have hcard_eq : (minEqualSubpairs I J').card + 1 = (minEqualSubpairs I J).card := by
    rw [h_set_eq, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnot_in),
      Finset.card_singleton, Finset.card_sdiff_of_subset hsub12, hcard12]
    have h2le : 2 ≤ (minEqualSubpairs I J).card := by
      simpa [hcard12] using Finset.card_le_card hsub12
    omega
  refine ⟨h_set_eq, hcard_eq, fun C hC ↦ ?_⟩
  rw [h_set_eq] at hC
  rcases Finset.mem_union.mp hC with hC_old | hC_new
  · obtain ⟨hC_mem, hC_ne⟩ := Finset.mem_sdiff.mp hC_old
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC_ne
    simp only [minEqualSubpairs, Finset.mem_filter, Finset.mem_univ, true_and] at hC_mem
    have haC : a ∉ C := Finset.disjoint_right.mp
      (clm_no_intersection_eq_sub_pair I J hC_mem hC₁ (fun h ↦ hC_ne (Or.inl h))) ha
    have hbC : b ∉ C := Finset.disjoint_right.mp
      (clm_no_intersection_eq_sub_pair I J hC_mem hC₂ (fun h ↦ hC_ne (Or.inr h))) hb
    ext y
    simp only [Set.mem_image, Finset.mem_coe]
    constructor <;> rintro ⟨x, hx, rfl⟩
    · exact ⟨x, hx, (hJ'_eq x (fun h ↦ haC (h ▸ hx)) (fun h ↦ hbC (h ▸ hx))).symm⟩
    · exact ⟨x, hx, hJ'_eq x (fun h ↦ haC (h ▸ hx)) (fun h ↦ hbC (h ▸ hx))⟩
  · rw [Finset.mem_singleton.mp hC_new]
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_union]
    constructor <;> rintro ⟨x, hx, rfl⟩
    · by_cases hxa : x = a
      · subst hxa; exact ⟨b, Or.inr hb, hJ'_a.symm⟩
      · by_cases hxb : x = b
        · subst hxb; exact ⟨a, Or.inl ha, hJ'_b.symm⟩
        · exact ⟨x, hx, (hJ'_eq x hxa hxb).symm⟩
    · by_cases hxa : x = a
      · subst hxa; exact ⟨b, Or.inr hb, hJ'_b⟩
      · by_cases hxb : x = b
        · subst hxb; exact ⟨a, Or.inl ha, hJ'_a⟩
        · exact ⟨x, hx, hJ'_eq x hxa hxb⟩

/-- **Proposition 4.1** (`prop:determinant-implies-robustness`): Suppose `α : Fin n ↪ F` has the
property that `det (V_{I,J}(α)) ≠ 0` for every pair `(I, J)` of distinct `(2k - 1)`-sequences
having at most `k` minimal equal sub-pairs. Then `RS_{n,k}(α)` is `(n - (2k - 1))`-robust against
permutations, insertions, and deletions. -/
theorem prop_determinant_implies_robustness {F : Type*} [Field F]
    {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k - 1 ≤ n) (α : Fin n ↪ F)
    (hdet : ∀ I J : DistinctSeq n (2 * k - 1),
      (minEqualSubpairs I J).card ≤ k → (vMatrix α k I J).det ≠ 0) :
    SubseqRobust (rsCode α k) (n - (2 * k - 1)) := by
  classical
  rw [← prop_algebraic_condition hk hkn α]
  intro I J
  by_cases hle : (minEqualSubpairs I J).card ≤ k
  · exact Or.inl (hdet I J hle)
  · right
    intro v hv_ker
    by_contra hncan
    have hgt : k < (minEqualSubpairs I J).card := Nat.lt_of_not_le hle
    let f : Polynomial F := ∑ j ∈ Finset.range k,
      Polynomial.C (if hjk : j < k then v ⟨j, by omega⟩ else 0) * Polynomial.X ^ j
    let g : Polynomial F := ∑ j ∈ Finset.range (k - 1),
      Polynomial.C (if hjk : j < k - 1 then -(v ⟨j + k, by omega⟩) else 0) * Polynomial.X ^ (j + 1)
    have hf_deg : f.natDegree < k := by
      have hle : f.natDegree ≤ k - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
      omega
    have hg_deg : g.natDegree < k := by
      have hle : g.natDegree ≤ k - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
      omega
    have hf_coeff0 : f.coeff 0 = v ⟨0, by omega⟩ := by
      have hk0 : 0 < k := hk
      simp [f, hk0]
    have hf_coeffL : ∀ j : Fin (k - 1), f.coeff (j.val + 1) = v ⟨j.val + 1, by omega⟩ := by
      intro j
      have hltk : j.val + 1 < k := by have := j.isLt; omega
      simp [f, hltk]
    have hg_coeff0 : g.coeff 0 = 0 := by
      simp [g]
    have hg_coeffR : ∀ j : Fin (k - 1), g.coeff (j.val + 1) = -(v ⟨j.val + k, by omega⟩) := by
      intro j
      simp [g, j.isLt]
    have heval_eq : ∀ r : Fin (2 * k - 1), f.eval (α (I r)) = g.eval (α (J r)) := by
      intro r
      have hr0 := congrFun hv_ker r
      rw [Pi.zero_apply, vMatrix_mulVec_eq hk α I J f g hf_deg hg_deg hg_coeff0 v
        (fun _ ↦ hf_coeff0.symm) (fun j ↦ (hf_coeffL j).symm)
        (fun j ↦ by rw [hg_coeffR j, neg_neg])] at hr0
      exact sub_eq_zero.mp hr0
    let h : Polynomial F := f - g
    have hh_ne : h ≠ 0 := by
      intro h0
      have hfg : f = g := sub_eq_zero.mp h0
      apply hncan
      refine ⟨by omega, ?_, fun j ↦ ?_⟩
      · rw [← hf_coeff0, hfg, hg_coeff0]
      · have := congrArg (fun p : Polynomial F ↦ p.coeff (j.val + 1)) hfg
        rw [hf_coeffL j, hg_coeffR j] at this
        rw [this, neg_add_cancel]
    have hh_deg : h.natDegree < k :=
      lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hf_deg hg_deg)
    have hsum_h : ∀ J' : DistinctSeq n (2 * k - 1),
        (∀ C ∈ minEqualSubpairs I J', ∑ r ∈ C, h.eval (α (I r)) = 0) →
        (minEqualSubpairs I J').card = k → False := by
      intro J' hC_sum hcard_k
      have hdet' : (vMatrix α k I J').det ≠ 0 := hdet I J' (le_of_eq hcard_k)
      let D : (Fin k → F) →ₗ[F] (Fin (2 * k - 1) → F) :=
        { toFun := fun c r ↦
            (∑ j : Fin k, c j * (α (I r)) ^ j.val) - (∑ j : Fin k, c j * (α (J' r)) ^ j.val)
          map_add' := fun c d ↦ by
            ext r
            simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
            ring
          map_smul' := fun a c ↦ by
            ext r
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
            ring }
      let Φ : (Fin (2 * k - 1) → F) →ₗ[F] (minEqualSubpairs I J' → F) :=
        { toFun := fun z C ↦ ∑ r ∈ C.1, z r
          map_add' := fun x y ↦ by ext C; simp [Finset.sum_add_distrib]
          map_smul' := fun c x ↦ by ext C; simp [Finset.mul_sum, smul_eq_mul] }
      have hD_le_ker : LinearMap.range D ≤ LinearMap.ker Φ := by
        rintro z ⟨c, rfl⟩
        rw [LinearMap.mem_ker]
        ext ⟨C, hC⟩
        simp only [Φ, D, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        simp only [minEqualSubpairs, Finset.mem_filter, Finset.mem_univ, true_and] at hC
        rw [Finset.sum_sub_distrib, sub_eq_zero]
        have himg : C.image I = C.image J' := hC.1.2
        have hsumI : ∑ r ∈ C, (∑ j : Fin k, c j * (α (I r)) ^ j.val) =
            ∑ x ∈ C.image I, (∑ j : Fin k, c j * (α x) ^ j.val) :=
          (Finset.sum_image (f := fun x ↦ ∑ j : Fin k, c j * (α x) ^ j.val)
            (fun a _ b _ hab ↦ I.injective hab)).symm
        have hsumJ : ∑ r ∈ C, (∑ j : Fin k, c j * (α (J' r)) ^ j.val) =
            ∑ x ∈ C.image J', (∑ j : Fin k, c j * (α x) ^ j.val) :=
          (Finset.sum_image (f := fun x ↦ ∑ j : Fin k, c j * (α x) ^ j.val)
            (fun a _ b _ hab ↦ J'.injective hab)).symm
        rw [hsumI, hsumJ, himg]
      have hkerD_dim : Module.finrank F (LinearMap.ker D) = 1 := by
        let e0 : Fin k → F := Pi.single ⟨0, hk⟩ 1
        have he0_mem : e0 ∈ LinearMap.ker D := by
          rw [LinearMap.mem_ker]
          ext r
          simp [D, e0, Pi.single_apply]
        have hker_le : LinearMap.ker D ≤ Submodule.span F {e0} := by
          intro c hc
          rw [LinearMap.mem_ker] at hc
          let g0 : Polynomial F :=
            ∑ j : Fin (k - 1), Polynomial.C (c ⟨j.val + 1, by omega⟩) * Polynomial.X ^ (j.val + 1)
          have hg0_deg : g0.natDegree < k := by
            have hle : g0.natDegree ≤ k - 1 := by
              refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
              have hj : j.val + 1 ≤ k - 1 := by have := j.isLt; omega
              exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hj
            omega
          have hg0_c0 : g0.coeff 0 = 0 := by
            simp [g0]
          have hg0_cL : ∀ j : Fin (k - 1), g0.coeff (j.val + 1) = c ⟨j.val + 1, by omega⟩ := by
            intro j
            simp [g0, Fin.val_inj]
          let vp : Fin (2 * k - 1) → F := fun j ↦
            if j.val = 0 then 0
            else if hjk : j.val < k then c ⟨j.val, hjk⟩
            else -(c ⟨j.val - k + 1, by omega⟩)
          have hvp_ker : (vMatrix α k I J') *ᵥ vp = 0 := by
            ext r
            rw [Pi.zero_apply, vMatrix_mulVec_eq hk α I J' g0 g0 hg0_deg hg0_deg hg0_c0 vp
              (fun _ ↦ by simp [vp, hg0_c0])
              (fun j ↦ by
                have hlt : j.val + 1 < k := by have := j.isLt; omega
                simp [vp, hlt, hg0_cL j])
              (fun j ↦ by
                have hk0 : k ≠ 0 := by omega
                have hnlt : ¬ (j.val + k < k) := by omega
                simp [vp, hk0, hnlt, hg0_cL j])]
            have hcr := congrFun hc r
            simp only [D, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hcr
            have hg0_eval : ∀ x : F, g0.eval x =
                (∑ j : Fin k, c j * x ^ j.val) - c ⟨0, hk⟩ := by
              intro x
              have hsum_k : ∑ j : Fin k, c j * x ^ j.val =
                  c ⟨0, hk⟩ + ∑ j : Fin (k - 1), c ⟨j.val + 1, by omega⟩ * x ^ (j.val + 1) := by
                rw [← Equiv.sum_comp (Fin.castOrderIso (by omega : (k - 1) + 1 = k)).toEquiv,
                  Fin.sum_univ_succ]
                have h0 : (Fin.castOrderIso (by omega : (k - 1) + 1 = k)).toEquiv 0 = ⟨0, hk⟩ := rfl
                have hsucc : ∀ j : Fin (k - 1),
                    (Fin.castOrderIso (by omega : (k - 1) + 1 = k)).toEquiv j.succ =
                      ⟨j.val + 1, by omega⟩ := fun _ ↦ rfl
                simp only [h0, hsucc, pow_zero, mul_one]
              rw [hsum_k]
              dsimp only [g0]
              rw [← Polynomial.coe_evalRingHom, map_sum]
              simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_pow, Polynomial.eval_X]
              ring
            rw [hg0_eval (α (I r)), hg0_eval (α (J' r)), sub_eq_zero.mp hcr, sub_self]
          have hvp0 : vp = 0 :=
            Matrix.eq_zero_of_mulVec_eq_zero hdet' hvp_ker
          rw [Submodule.mem_span_singleton]
          refine ⟨c ⟨0, hk⟩, ?_⟩
          ext j
          by_cases hj0 : j.val = 0
          · have : j = ⟨0, hk⟩ := Fin.ext hj0
            subst this; simp [e0]
          · have h1 := congrFun hvp0 ⟨j.val, by omega⟩
            have hc0 : c j = 0 := by simpa [vp, hj0, j.isLt] using h1
            have hj_ne : j ≠ ⟨0, hk⟩ := fun h ↦ hj0 (congrArg Fin.val h)
            simp [e0, hj_ne, hc0]
        have hspan_le : Submodule.span F {e0} ≤ LinearMap.ker D :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he0_mem)
        have he0_ne : e0 ≠ 0 := by
          intro h0
          have := congrFun h0 ⟨0, hk⟩
          simp [e0] at this
        have hdim_span : Module.finrank F (Submodule.span F {e0}) = 1 := by
          let φ : F ≃ₗ[F] Submodule.span F {e0} :=
            { toFun := fun a ↦ ⟨a • e0, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
              invFun := fun x ↦ x.1 ⟨0, hk⟩
              map_add' := fun a b ↦ Subtype.ext (add_smul a b e0)
              map_smul' := fun a b ↦ Subtype.ext (mul_smul a b e0)
              left_inv := fun a ↦ by simp [e0]
              right_inv := fun ⟨x, hx⟩ ↦ by
                rw [Submodule.mem_span_singleton] at hx
                obtain ⟨a, rfl⟩ := hx
                ext i
                simp [e0] }
          rw [← φ.finrank_eq, Module.finrank_self]
        rw [le_antisymm hker_le hspan_le, hdim_span]
      have hD_dim : Module.finrank F (LinearMap.range D) = k - 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker D
        have hdom : Module.finrank F (Fin k → F) = k := by simp
        rw [hkerD_dim, hdom] at hrn
        omega
      have hΦ_surj : Function.Surjective Φ := by
        intro y
        have hpick : ∀ C ∈ minEqualSubpairs I J', ∃ r, r ∈ C := fun C hC ↦ by
          simp only [minEqualSubpairs, Finset.mem_filter, Finset.mem_univ, true_and] at hC
          exact hC.1.1
        choose pick hpick_mem using hpick
        let z : Fin (2 * k - 1) → F := fun r ↦
          if hC : ∃ C : minEqualSubpairs I J', pick C.1 C.2 = r then y hC.choose else 0
        refine ⟨z, ?_⟩
        ext ⟨C, hC⟩
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single (pick C hC)]
        · have hex : ∃ C' : minEqualSubpairs I J', pick C'.1 C'.2 = pick C hC :=
            ⟨⟨C, hC⟩, rfl⟩
          simp only [z, hex, ↓reduceDIte]
          congr 1
          by_contra hneC
          have hdisj := clm_no_intersection_eq_sub_pair I J'
            (Finset.mem_filter.mp hex.choose.2).2 (Finset.mem_filter.mp hC).2
            (fun h ↦ hneC (Subtype.ext h))
          have hm1 : pick hex.choose.1 hex.choose.2 ∈ hex.choose.1 :=
            hpick_mem hex.choose.1 hex.choose.2
          have hm2 : pick C hC ∈ C := hpick_mem C hC
          rw [hex.choose_spec] at hm1
          exact Finset.disjoint_left.mp hdisj hm1 hm2
        · intro r hr hne
          by_cases hex' : ∃ C' : minEqualSubpairs I J', pick C'.1 C'.2 = r
          · exfalso
            obtain ⟨C', hC'⟩ := hex'
            have hCC' : C = C'.1 := by
              by_contra hneC
              have hdisj := clm_no_intersection_eq_sub_pair I J'
                (Finset.mem_filter.mp hC).2 (Finset.mem_filter.mp C'.2).2 hneC
              exact Finset.disjoint_left.mp hdisj hr (hC' ▸ hpick_mem C'.1 C'.2)
            subst hCC'
            exact hne hC'.symm
          · simp only [z, hex', ↓reduceDIte]
        · intro hnot
          exfalso
          exact hnot (hpick_mem C hC)
      have hkerΦ_dim : Module.finrank F (LinearMap.ker Φ) = k - 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker Φ
        have htop : Module.finrank F (LinearMap.range Φ) =
            Module.finrank F (minEqualSubpairs I J' → F) :=
          LinearEquiv.finrank_eq (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hΦ_surj))
        rw [htop] at hrn
        simp only [Module.finrank_pi, Fintype.card_coe, Fintype.card_fin, hcard_k] at hrn
        omega
      have hrange_eq : LinearMap.range D = LinearMap.ker Φ :=
        Submodule.eq_of_le_of_finrank_eq hD_le_ker (by rw [hD_dim, hkerΦ_dim])
      let z0 : Fin (2 * k - 1) → F := fun r ↦ h.eval (α (J' r))
      have hz0_mem : z0 ∈ LinearMap.ker Φ := by
        rw [LinearMap.mem_ker]
        ext ⟨C, hC⟩
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, z0]
        have himg : C.image I = C.image J' :=
          ((Finset.mem_filter.mp hC).2.1.2)
        have hsumI : ∑ r ∈ C, h.eval (α (I r)) = ∑ x ∈ C.image I, h.eval (α x) :=
          (Finset.sum_image (f := fun x ↦ h.eval (α x)) (fun a _ b _ hab ↦ I.injective hab)).symm
        have hsumJ : ∑ r ∈ C, h.eval (α (J' r)) = ∑ x ∈ C.image J', h.eval (α x) :=
          (Finset.sum_image (f := fun x ↦ h.eval (α x))
            (fun a _ b _ hab ↦ J'.injective hab)).symm
        rw [hsumJ, ← himg, ← hsumI]
        exact hC_sum C hC
      rw [← hrange_eq] at hz0_mem
      obtain ⟨c, hc⟩ := hz0_mem
      let f' : Polynomial F := ∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ j.val
      let g' : Polynomial F := f' + h
      have hf'_deg : f'.natDegree < k := by
        have hle : f'.natDegree ≤ k - 1 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := j.isLt; omega)
        omega
      have hg'_deg : g'.natDegree < k :=
        lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt hf'_deg hh_deg)
      let g'' : Polynomial F := g' - Polynomial.C (g'.coeff 0)
      let f'' : Polynomial F := f' - Polynomial.C (g'.coeff 0)
      have hf''_deg : f''.natDegree < k :=
        lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
          (max_lt hf'_deg (by rw [Polynomial.natDegree_C]; exact hk))
      have hg''_deg : g''.natDegree < k :=
        lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
          (max_lt hg'_deg (by rw [Polynomial.natDegree_C]; exact hk))
      have hg''_c0 : g''.coeff 0 = 0 := by simp [g'']
      let v' : Fin (2 * k - 1) → F := fun j ↦
        if j.val = 0 then f''.coeff 0
        else if j.val < k then f''.coeff j.val
        else -(g''.coeff (j.val - k + 1))
      have hv'_ker : (vMatrix α k I J') *ᵥ v' = 0 := by
        ext r
        rw [Pi.zero_apply, vMatrix_mulVec_eq hk α I J' f'' g'' hf''_deg hg''_deg hg''_c0 v'
          (fun _ ↦ by simp [v'])
          (fun j ↦ by
            have hlt : j.val + 1 < k := by have := j.isLt; omega
            simp [v', hlt])
          (fun j ↦ by
            have hk0 : k ≠ 0 := by omega
            have hnlt : ¬ (j.val + k < k) := by omega
            simp [v', hk0, hnlt])]
        have hcr := congrFun hc r
        simp only [D, LinearMap.coe_mk, AddHom.coe_mk, z0] at hcr
        have hf'_eval : ∀ x : F, f'.eval x = ∑ j : Fin k, c j * x ^ j.val := by
          intro x
          dsimp only [f']
          rw [← Polynomial.coe_evalRingHom, map_sum]
          simp [Polynomial.coe_evalRingHom]
        simp only [f'', g'', g', Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C]
        rw [hf'_eval (α (I r)), hf'_eval (α (J' r))]
        rw [sub_eq_iff_eq_add.mp hcr]
        ring
      have hv'_eq0 : v' = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet' hv'_ker
      apply hh_ne
      have hfg'' : f'' = g'' := by
        ext d
        by_cases hd0 : d = 0
        · subst hd0
          have := congrFun hv'_eq0 ⟨0, by omega⟩
          simpa [v', hg''_c0] using this
        · by_cases hdk : d < k
          · have h1 := congrFun hv'_eq0 ⟨d, by omega⟩
            have h2 := congrFun hv'_eq0 ⟨d - 1 + k, by omega⟩
            have hf0 : f''.coeff d = 0 := by simpa [v', hd0, hdk] using h1
            have hg0 : g''.coeff d = 0 := by
              have hne0 : d - 1 + k ≠ 0 := by omega
              have hnlt : ¬ (d - 1 + k < k) := by omega
              have hsub : d - 1 + k - k + 1 = d := by omega
              simp only [v', hne0, hnlt, hsub, ↓reduceIte] at h2
              exact neg_eq_zero.mp h2
            rw [hf0, hg0]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hf''_deg (not_lt.mp hdk)),
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hg''_deg (not_lt.mp hdk))]
      have hfg' : f' = g' := by
        have := congrArg (· + Polynomial.C (g'.coeff 0)) hfg''
        simpa [f'', g''] using this
      calc h = g' - f' := by simp [g', f']
        _ = 0 := by rw [hfg', sub_self]
    have hdesc : ∀ m : ℕ, ∀ J' : DistinctSeq n (2 * k - 1),
        (minEqualSubpairs I J').card = k + m →
        (∀ C ∈ minEqualSubpairs I J', ∑ r ∈ C, h.eval (α (I r)) = 0) → False := by
      intro m
      induction m with
      | zero =>
        intro J' hcard hsum
        exact hsum_h J' hsum (by simpa using hcard)
      | succ m ihm =>
        intro J' hcard hsum
        have h2le : 2 ≤ (minEqualSubpairs I J').card := by omega
        obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (minEqualSubpairs I J').card)
        have hC₁_ne : C₁.Nonempty := (Finset.mem_filter.mp hC₁).2.1.1
        have hC₂_ne : C₂.Nonempty := (Finset.mem_filter.mp hC₂).2.1.1
        obtain ⟨a, ha⟩ := hC₁_ne
        obtain ⟨b, hb⟩ := hC₂_ne
        obtain ⟨hset, hcard_step, himg_step⟩ :=
          swap_minEqualSubpairs I J' hC₁ hC₂ hne ha hb
        let J'' : DistinctSeq n (2 * k - 1) := (Equiv.swap a b).toEmbedding.trans J'
        change (minEqualSubpairs I J'').card + 1 = (minEqualSubpairs I J').card at hcard_step
        refine ihm J'' (by omega) fun C hC ↦ ?_
        rw [hset] at hC
        rcases Finset.mem_union.mp hC with hC_old | hC_new
        · exact hsum C (Finset.mem_sdiff.mp hC_old).1
        · rw [Finset.mem_singleton.mp hC_new]
          have hdisj := clm_no_intersection_eq_sub_pair I J'
            (Finset.mem_filter.mp hC₁).2 (Finset.mem_filter.mp hC₂).2 hne
          rw [Finset.sum_union hdisj, hsum C₁ hC₁, hsum C₂ hC₂, add_zero]
    have hsum0 : ∀ C ∈ minEqualSubpairs I J, ∑ r ∈ C, h.eval (α (I r)) = 0 := by
      intro C hC
      simp only [minEqualSubpairs, Finset.mem_filter, Finset.mem_univ, true_and] at hC
      have himg : C.image I = C.image J := hC.1.2
      have hsum_fg : ∑ r ∈ C, f.eval (α (I r)) = ∑ r ∈ C, g.eval (α (J r)) :=
        Finset.sum_congr rfl fun r _ ↦ heval_eq r
      have hsum_g : ∑ r ∈ C, g.eval (α (I r)) = ∑ r ∈ C, g.eval (α (J r)) := by
        have h1 : ∑ r ∈ C, g.eval (α (I r)) = ∑ x ∈ C.image I, g.eval (α x) :=
          (Finset.sum_image (f := fun x ↦ g.eval (α x)) (fun a _ b _ hab ↦ I.injective hab)).symm
        have h2 : ∑ r ∈ C, g.eval (α (J r)) = ∑ x ∈ C.image J, g.eval (α x) :=
          (Finset.sum_image (f := fun x ↦ g.eval (α x)) (fun a _ b _ hab ↦ J.injective hab)).symm
        rw [h1, h2, himg]
      simp only [h, Polynomial.eval_sub, Finset.sum_sub_distrib, hsum_fg, ← hsum_g, sub_self]
    exact hdesc ((minEqualSubpairs I J).card - k) J (by omega) hsum0

/-- **Theorem 1.1 / 4.2** (`thm:main`): Let `k ≥ 2`, `n ≥ 2k - 1`, and `F` be a finite field of
size `q ≥ 200 * (C(n, 2k - 1) * (2k)!)^2`. Then there exists `α : Fin n ↪ F` such that the
Reed-Solomon code `RS_{n,k}(α)` is `(n - (2k - 1))`-robust against permutations, insertions,
and deletions. -/
theorem thm_main {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k - 1 ≤ n)
    (hq : 200 * (Nat.choose n (2 * k - 1) * Nat.factorial (2 * k)) ^ 2 ≤ Fintype.card F) :
    ∃ α : Fin n ↪ F, SubseqRobust (rsCode α k) (n - (2 * k - 1)) := by
  have hq' : 200 * (Nat.choose n (2 * k - 1)) ^ 2 * Nat.factorial (2 * k - 1) * k * (k - 1) ≤
      Fintype.card F := by
    have hfact : Nat.factorial (2 * k) = 2 * k * Nat.factorial (2 * k - 1) := by
      rw [show 2 * k = (2 * k - 1) + 1 by omega, Nat.factorial_succ]
      simp [show 2 * k - 1 + 1 = 2 * k by omega]
    have hmul : Nat.factorial (2 * k - 1) * k * (k - 1) ≤ (Nat.factorial (2 * k)) ^ 2 := by
      rw [hfact, sq]
      have hk1 : k - 1 ≤ 2 * k := by omega
      have hf1 : 1 ≤ Nat.factorial (2 * k - 1) := Nat.factorial_pos _
      have ha : Nat.factorial (2 * k - 1) * k ≤ 2 * k * Nat.factorial (2 * k - 1) := by
        rw [mul_comm (2 * k)]
        exact Nat.mul_le_mul_left _ (by omega)
      have hb : k - 1 ≤ 2 * k * Nat.factorial (2 * k - 1) := by
        calc k - 1 ≤ 2 * k := hk1
          _ = 2 * k * 1 := (mul_one _).symm
          _ ≤ 2 * k * Nat.factorial (2 * k - 1) := Nat.mul_le_mul_left _ hf1
      exact Nat.mul_le_mul ha hb
    have hbound : 200 * (Nat.choose n (2 * k - 1)) ^ 2 * Nat.factorial (2 * k - 1) * k * (k - 1) ≤
        200 * (Nat.choose n (2 * k - 1) * Nat.factorial (2 * k)) ^ 2 := by
      have h1 : 200 * (Nat.choose n (2 * k - 1)) ^ 2 * Nat.factorial (2 * k - 1) * k * (k - 1) =
          (200 * (Nat.choose n (2 * k - 1)) ^ 2) *
            (Nat.factorial (2 * k - 1) * k * (k - 1)) := by ring
      have h2 : (200 * (Nat.choose n (2 * k - 1)) ^ 2) * (Nat.factorial (2 * k)) ^ 2 =
          200 * (Nat.choose n (2 * k - 1) * Nat.factorial (2 * k)) ^ 2 := by ring
      rw [h1, ← h2]
      exact Nat.mul_le_mul_left _ hmul
    exact hbound.trans hq
  obtain ⟨α, hα⟩ := prop_existence_first_cond hk hkn hq'
  exact ⟨α, prop_determinant_implies_robustness (by omega) hkn α hα⟩

/-- **Corollary 1.13 / 1.18 (existential form)** (`cor:ano-sec-ramp`): For any `k ≥ 1`,
`n ≥ 2k - 1`, and any finite field `F` of size `q ≥ 200 * (C(n, 2k - 1) * (2k)!)^2`, there exists
an evaluation vector `α : Fin n ↪ F` such that Shamir's scheme `shamirShare α k` is a fully
anonymous `(k - 1, 2k - 1, n)` ramp secret-sharing scheme over `F`. -/
theorem cor_ano_sec_ramp_exists {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k - 1 ≤ n)
    (hq : 200 * (Nat.choose n (2 * k - 1) * Nat.factorial (2 * k)) ^ 2 ≤ Fintype.card F) :
    ∃ α : Fin n ↪ F,
      (∀ (s : F) {ℓ : ℕ} (_hℓ : ℓ ≤ k - 1) (I : DistinctSeq n ℓ) (v : Fin ℓ → F),
        (Finset.univ.filter fun c : Fin (k - 1) → F ↦
          (fun j ↦ shamirShare α k s c (I j)) = v).card =
            Fintype.card F ^ (k - 1 - ℓ)) ∧
      (∀ {s₁ s₂ : F} {c₁ c₂ : Fin (k - 1) → F} {A B : DistinctSeq n (2 * k - 1)},
        (fun j ↦ shamirShare α k s₁ c₁ (A j)) =
          (fun j ↦ shamirShare α k s₂ c₂ (B j)) →
        s₁ = s₂) := by
  classical
  have hn_lt_q : n < Fintype.card F := by
    by_cases heq : n = 2 * k - 1
    · have hch : 1 ≤ Nat.choose n (2 * k - 1) := Nat.choose_pos hkn
      have hfac : n < Nat.factorial (2 * k) := by
        have h2k_le : 2 * k ≤ Nat.factorial (2 * k) := Nat.self_le_factorial (2 * k)
        omega
      have hsq : Nat.factorial (2 * k) ≤
          (Nat.choose n (2 * k - 1) * Nat.factorial (2 * k)) ^ 2 := by
        have h1 : 1 ≤ Nat.choose n (2 * k - 1) * Nat.factorial (2 * k) :=
          Nat.mul_pos hch (Nat.factorial_pos _)
        calc Nat.factorial (2 * k)
            ≤ Nat.choose n (2 * k - 1) * Nat.factorial (2 * k) :=
              Nat.le_mul_of_pos_left _ hch
          _ ≤ (Nat.choose n (2 * k - 1) * Nat.factorial (2 * k)) ^ 2 := by
              rw [sq]; exact Nat.le_mul_of_pos_right _ h1
      omega
    · have hlt : 2 * k - 1 < n := lt_of_le_of_ne hkn (Ne.symm heq)
      have hn_le_prod : n ≤ Nat.choose n (2 * k - 1) * Nat.factorial (2 * k) := by
        have h1 : 1 ≤ Nat.choose (n - 1) (2 * k - 2) := Nat.choose_pos (by omega)
        have h2 : (2 * k - 1) * Nat.choose n (2 * k - 1) = n * Nat.choose (n - 1) (2 * k - 2) := by
          have := Nat.add_one_mul_choose_eq (n - 1) (2 * k - 2)
          rw [show n - 1 + 1 = n by omega, show 2 * k - 2 + 1 = 2 * k - 1 by omega] at this
          linarith
        have h3 : 2 * k - 1 ≤ Nat.factorial (2 * k) := by
          have := Nat.self_le_factorial (2 * k); omega
        calc n ≤ n * Nat.choose (n - 1) (2 * k - 2) := Nat.le_mul_of_pos_right _ h1
          _ = (2 * k - 1) * Nat.choose n (2 * k - 1) := h2.symm
          _ ≤ Nat.factorial (2 * k) * Nat.choose n (2 * k - 1) := Nat.mul_le_mul_right _ h3
          _ = Nat.choose n (2 * k - 1) * Nat.factorial (2 * k) := mul_comm _ _
      have hpos_prod : 1 ≤ Nat.choose n (2 * k - 1) * Nat.factorial (2 * k) :=
        Nat.mul_pos (Nat.choose_pos hkn) (Nat.factorial_pos _)
      have hsq : Nat.choose n (2 * k - 1) * Nat.factorial (2 * k) ≤
          (Nat.choose n (2 * k - 1) * Nat.factorial (2 * k)) ^ 2 := by
        rw [sq]; exact Nat.le_mul_of_pos_right _ hpos_prod
      omega
  by_cases hk1 : k = 1
  · subst hk1
    have hcard_er : n ≤ (Finset.univ.erase (0 : F)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard_er
    let e : Fin n ≃ S := Fintype.equivOfCardEq (by simp [Fintype.card_coe, hS_card])
    let α : Fin n ↪ F :=
      ⟨fun i ↦ (e i).1, fun a b hab ↦ e.injective (Subtype.ext hab)⟩
    have hα0 : ∀ i, α i ≠ 0 := fun i h0 ↦ by
      have hm := hS_sub (e i).2
      change (e i).1 = 0 at h0
      rw [h0] at hm
      exact (Finset.mem_erase.mp hm).1 rfl
    have hrob : SubseqRobust (rsCode α 1) (n - (2 * 1 - 1)) := by
      intro c hc c' hc' hne I J heq
      rcases hc with ⟨p, hp_deg, hp_eval⟩
      rcases hc' with ⟨q, hq_deg, hq_eval⟩
      have hp_const : p = Polynomial.C (p.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (by
          by_cases hp0 : p = 0
          · simp [hp0]
          · have hd := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp_deg
            omega)
      have hq_const : q = Polynomial.C (q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (by
          by_cases hq0 : q = 0
          · simp [hq0]
          · have hd := (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr hq_deg
            omega)
      have h0 : p.coeff 0 = q.coeff 0 := by
        have hs := congrFun heq ⟨0, by omega⟩
        rw [hp_eval, hq_eval, hp_const, hq_const] at hs
        simpa using hs
      apply hne
      ext i
      rw [hp_eval i, hq_eval i, hp_const, hq_const, h0]
    exact ⟨α, cor_ano_sec_ramp hk hkn α hα0 hrob⟩
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨α₀, hrob₀⟩ := thm_main hk2 hkn hq
    let bad : Finset F := Finset.univ.image (fun i : Fin n ↦ -α₀ i)
    have hbad_lt : bad.card < (Finset.univ : Finset F).card := by
      calc bad.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := Finset.card_fin n
        _ < Fintype.card F := hn_lt_q
        _ = (Finset.univ : Finset F).card := (Finset.card_univ).symm
    obtain ⟨s, hs⟩ : (Finset.univ \ bad).Nonempty := Finset.nonempty_of_ne_empty (by
      intro hemp
      have hsub : (Finset.univ : Finset F) ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega)
    have hs_mem : ∀ i : Fin n, α₀ i + s ≠ 0 := by
      intro i h0
      have himg : -α₀ i ∈ bad := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have heq : s = -α₀ i := eq_neg_of_add_eq_zero_right h0
      rw [← heq] at himg
      exact (Finset.mem_sdiff.mp hs).2 himg
    let α : Fin n ↪ F :=
      ⟨fun i ↦ α₀ i + s, fun a b hab ↦ α₀.injective (add_right_cancel hab)⟩
    have hrs_eq : rsCode α k = rsCode α₀ k := by
      have hshift : ∀ (c : F) (α₁ : Fin n ↪ F) (v : Fin n → F),
          v ∈ rsCode (⟨fun i ↦ α₁ i + c, fun a b h ↦ α₁.injective (add_right_cancel h)⟩) k →
          v ∈ rsCode α₁ k := by
        rintro c α₁ v ⟨p, hp_deg, hp_eval⟩
        refine ⟨p.comp (Polynomial.X + Polynomial.C c), ?_, fun i ↦ ?_⟩
        · by_cases hpc0 : p.comp (Polynomial.X + Polynomial.C c) = 0
          · simp [hpc0]
          · have hp0 : p ≠ 0 := fun h0 ↦ hpc0 (by simp [h0])
            have hle : (p.comp (Polynomial.X + Polynomial.C c)).natDegree ≤ p.natDegree := by
              calc (p.comp (Polynomial.X + Polynomial.C c)).natDegree
                  ≤ p.natDegree * (Polynomial.X + Polynomial.C c).natDegree :=
                    Polynomial.natDegree_comp_le
                _ = p.natDegree * 1 := by rw [Polynomial.natDegree_X_add_C]
                _ = p.natDegree := mul_one _
            rw [Polynomial.degree_eq_natDegree hpc0]
            exact_mod_cast hle.trans_lt ((Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp_deg)
        · rw [hp_eval, Polynomial.eval_comp]; simp; rfl
      ext v
      constructor
      · exact hshift s α₀ v
      · intro hv
        have hshift_back := hshift (-s) α v
        have hα_neg : (⟨fun i ↦ α i + (-s),
            fun a b h ↦ α.injective (add_right_cancel h)⟩ : Fin n ↪ F) = α₀ := by
          ext i; change (α₀ i + s) + -s = α₀ i; ring
        rw [hα_neg] at hshift_back
        exact hshift_back hv
    have hrob : SubseqRobust (rsCode α k) (n - (2 * k - 1)) := by
      rw [hrs_eq]
      exact hrob₀
    exact ⟨α, cor_ano_sec_ramp hk hkn α hs_mem hrob⟩

end

end Papers.arxiv_2412_17003
