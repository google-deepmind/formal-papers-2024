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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2412_17003.CodingAndAnonymity
public import Papers.arxiv_2412_17003.ExplicitGen
public import Papers.arxiv_2412_17003.ExplicitK2
public import Papers.arxiv_2412_17003.MinimalSubpairsAndDet
public import Papers.arxiv_2412_17003.RobustnessAndMain

/-!
# Non-Vacuity Witnesses

Unconditional concrete witnesses showing that the hypotheses of the main definitions and theorems
in `Papers.arxiv_2412_17003` are jointly satisfiable.
-/

namespace Papers.arxiv_2412_17003

public section

/-- Concrete evaluation vector `α : Fin 1 ↪ ZMod 7` sending `0 ↦ 1`. -/
@[expose] def witnessAlpha : Fin 1 ↪ ZMod 7 where
  toFun _ := 1
  inj' a b _ := Subsingleton.elim a b

/-- Unconditional non-vacuity witness for `prop_determinant_implies_robustness`, `SubseqRobust`,
and `cor_ano_sec_ramp` at `(n, k) = (1, 1)` over `ZMod 7`. -/
theorem nonvacuity_witness :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∀ (s : ZMod 7) {ℓ : ℕ} (_hℓ : ℓ ≤ 0) (I : DistinctSeq 1 ℓ) (v : Fin ℓ → ZMod 7),
      (Finset.univ.filter fun c : Fin 0 → ZMod 7 ↦
        (fun j ↦ shamirShare witnessAlpha 1 s c (I j)) = v).card =
          Fintype.card (ZMod 7) ^ (0 - ℓ)) ∧
    (∀ {s₁ s₂ : ZMod 7} {c₁ c₂ : Fin 0 → ZMod 7} {A B : DistinctSeq 1 1},
      (fun j ↦ shamirShare witnessAlpha 1 s₁ c₁ (A j)) =
        (fun j ↦ shamirShare witnessAlpha 1 s₂ c₂ (B j)) →
      s₁ = s₂) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hα0 : ∀ i, witnessAlpha i ≠ 0 := fun _ ↦ one_ne_zero
  have hdet : ∀ I J : DistinctSeq 1 1,
      (minEqualSubpairs I J).card ≤ 1 → (vMatrix witnessAlpha 1 I J).det ≠ 0 := by
    intro I J _
    have hdet1 : (vMatrix witnessAlpha 1 I J).det = 1 := by
      rw [Matrix.det_apply']
      have huniq : ∀ σ : Equiv.Perm (Fin (2 * 1 - 1)), σ = 1 := by
        intro σ
        ext x
        have hx : x.val = 0 := by omega
        have hσx : (σ x).val = 0 := by omega
        exact hσx.trans hx.symm
      rw [Finset.sum_eq_single 1]
      · simp [vMatrix]
      · intro σ _ hne; exact absurd (huniq σ) hne
      · intro hnot; exact absurd (Finset.mem_univ 1) hnot
    rw [hdet1]
    exact one_ne_zero
  have hrob : SubseqRobust (rsCode witnessAlpha 1) (1 - (2 * 1 - 1)) :=
    prop_determinant_implies_robustness (n := 1) (k := 1) (by decide) (by decide) witnessAlpha hdet
  exact cor_ano_sec_ramp (n := 1) (k := 1) (by decide) (by decide) witnessAlpha hα0 hrob

/-- Unconditional non-vacuity witness for `cor_cnst_k_2` at `(n, k) = (4, 2)`. -/
theorem nonvacuity_witness_k2 :
    ∃ (E : Type) (_hF : Field E) (_hFin : Fintype E) (_hDec : DecidableEq E)
      (α : Fin 4 ↪ E),
      Fintype.card E ≤ 8 * 4 ^ 3 ∧
      (∀ (s : E) {ℓ : ℕ} (_hℓ : ℓ ≤ 1) (I : DistinctSeq 4 ℓ) (v : Fin ℓ → E),
        (Finset.univ.filter fun c : Fin 1 → E ↦
          (fun j ↦ shamirShare α 2 s c (I j)) = v).card =
            Fintype.card E ^ (1 - ℓ)) ∧
      (∀ {s₁ s₂ : E} {c₁ c₂ : Fin 1 → E} {A B : DistinctSeq 4 3},
        (fun j ↦ shamirShare α 2 s₁ c₁ (A j)) =
          (fun j ↦ shamirShare α 2 s₂ c₂ (B j)) →
        s₁ = s₂) :=
  cor_cnst_k_2 (n := 4) (by decide)

/-- Unconditional non-vacuity witness for `cor_cnst_k_gen` at `(n, k) = (4, 2)`. -/
theorem nonvacuity_witness_gen_k2 :
    ∃ (E : Type) (_hF : Field E) (_hFin : Fintype E) (_hDec : DecidableEq E)
      (α : Fin 4 ↪ E),
      Fintype.card E ≤ (2 * max 4 (2 ^ 2 * cnstEll 2 + 1)) ^ (2 ^ 2 * cnstEll 2) ∧
      (∀ (s : E) {ℓ : ℕ} (_hℓ : ℓ ≤ 2 - 1) (I : DistinctSeq 4 ℓ) (v : Fin ℓ → E),
        (Finset.univ.filter fun c : Fin (2 - 1) → E ↦
          (fun j ↦ shamirShare α 2 s c (I j)) = v).card =
            Fintype.card E ^ (2 - 1 - ℓ)) ∧
      (∀ {s₁ s₂ : E} {c₁ c₂ : Fin (2 - 1) → E} {A B : DistinctSeq 4 (2 * 2 - 1)},
        (fun j ↦ shamirShare α 2 s₁ c₁ (A j)) =
          (fun j ↦ shamirShare α 2 s₂ c₂ (B j)) →
        s₁ = s₂) :=
  cor_cnst_k_gen (k := 2) (n := 4) (by decide) (by decide)

/-- Concrete evaluation vector `α : Fin 4 ↪ ZMod 7` sending `i ↦ i + 1`. -/
@[expose] def witnessAlpha4 : Fin 4 ↪ ZMod 7 :=
  ⟨fun i ↦ ((i.val + 1 : ℕ) : ZMod 7), fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> revert h <;> decide⟩

/-- Distinct sequence `![0, 1, 2] : DistinctSeq 4 3`. -/
@[expose] def witnessI0 : DistinctSeq 4 3 :=
  ⟨fun r ↦ ⟨r.val, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Distinct sequence `![1, 0, 3] : DistinctSeq 4 3` forming a `{0, 1}` equal subpair with
`witnessI0`. -/
@[expose] def witnessJeq : DistinctSeq 4 3 :=
  ⟨fun r ↦ if r.val = 0 then 1 else if r.val = 1 then 0 else 3, by
    intro a b h; fin_cases a <;> fin_cases b <;> revert h <;> decide⟩

/-- Distinct sequence `![1, 2, 3] : DistinctSeq 4 3` free of equalities with `witnessI0`. -/
@[expose] def witnessJfree : DistinctSeq 4 3 :=
  ⟨fun r ↦ ⟨r.val + 1, by omega⟩, fun a b h ↦ Fin.ext (by
    have := congrArg Fin.val h; simpa using this)⟩

/-- Unconditional non-vacuity witness for `k = 2, n = 4` exercising a nonzero canonical
kernel vector (`IsCanonicalKernelVec`), `IsMinEqualSubpair`, `IsFreeOfEqualities`, and
`IsDecomposition`. -/
theorem nonvacuity_k2_predicates :
    let v : Fin 3 → ZMod 7 := ![0, 1, -1]
    (v ≠ 0 ∧ IsCanonicalKernelVec (k := 2) v ∧
      Matrix.mulVec (vMatrix witnessAlpha4 2 witnessI0 witnessI0) v = 0) ∧
    IsMinEqualSubpair witnessI0 witnessJeq {0, 1} ∧
    IsDecomposition witnessI0 witnessJeq {({0, 1} : Finset (Fin 3))} {2} ∧
    IsFreeOfEqualities witnessI0 witnessJfree := by
  let v : Fin 3 → ZMod 7 := ![0, 1, -1]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro h0
    have := congrFun h0 1
    revert this; decide
  · refine ⟨by decide, rfl, fun j ↦ ?_⟩
    fin_cases j
    simp
  · ext r
    fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, vMatrix,
      witnessAlpha4, witnessI0]
  · refine ⟨⟨⟨0, by decide⟩, by decide⟩, fun T hT hTeq ↦ ?_⟩
    have hT_sub := hT.subset
    rcases hTeq with ⟨hT_ne, hT_img⟩
    have hcases : T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {0, 1} := by
      by_cases c0 : (0 : Fin 3) ∈ T <;> by_cases c1 : (1 : Fin 3) ∈ T
      · right; right; right
        ext x; constructor
        · exact fun hx ↦ hT_sub hx
        · intro hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact c0
          · rw [Finset.mem_singleton.mp hx]; exact c1
      · right; left
        ext x; constructor
        · intro hx
          rcases Finset.mem_insert.mp (hT_sub hx) with rfl | h'
          · exact Finset.mem_singleton_self 0
          · exact absurd (Finset.mem_singleton.mp h' ▸ hx) c1
        · intro hx; rw [Finset.mem_singleton.mp hx]; exact c0
      · right; right; left
        ext x; constructor
        · intro hx
          rcases Finset.mem_insert.mp (hT_sub hx) with rfl | h'
          · exact absurd hx c0
          · rw [Finset.mem_singleton.mp h']; exact Finset.mem_singleton_self 1
        · intro hx; rw [Finset.mem_singleton.mp hx]; exact c1
      · left
        ext x; constructor
        · intro hx
          rcases Finset.mem_insert.mp (hT_sub hx) with rfl | h'
          · exact absurd hx c0
          · exact absurd (Finset.mem_singleton.mp h' ▸ hx) c1
        · intro hx; exact False.elim (Finset.notMem_empty x hx)
    rcases hcases with rfl | rfl | rfl | rfl
    · exact absurd hT_ne (by decide)
    · revert hT_img; decide
    · revert hT_img; decide
    · exact hT.ne rfl
  · refine ⟨by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _, ?_,
      by decide, fun T hT hTeq ↦ ?_⟩
    · intro A hA
      rw [Finset.mem_singleton.mp hA]
      refine ⟨⟨by decide, by decide⟩, fun U hU hUeq ↦ ?_⟩
      exfalso
      have hU_sub := hU.subset
      rcases hUeq with ⟨hU_ne, hU_img⟩
      by_cases c0 : (0 : Fin 3) ∈ U <;> by_cases c1 : (1 : Fin 3) ∈ U
      · apply hU.ne
        ext x; constructor
        · exact fun hx ↦ hU_sub hx
        · intro hx; rcases Finset.mem_insert.mp hx with rfl | h'
          · exact c0
          · rw [Finset.mem_singleton.mp h']; exact c1
      · have : U = {0} := by
          ext x; constructor
          · intro hx; rcases Finset.mem_insert.mp (hU_sub hx) with rfl | h'
            · exact Finset.mem_singleton_self 0
            · exact absurd (Finset.mem_singleton.mp h' ▸ hx) c1
          · intro hx; rw [Finset.mem_singleton.mp hx]; exact c0
        subst this; revert hU_img; decide
      · have : U = {1} := by
          ext x; constructor
          · intro hx; rcases Finset.mem_insert.mp (hU_sub hx) with rfl | h'
            · exact absurd hx c0
            · rw [Finset.mem_singleton.mp h']; exact Finset.mem_singleton_self 1
          · intro hx; rw [Finset.mem_singleton.mp hx]; exact c1
        subst this; revert hU_img; decide
      · have : U = ∅ := by
          ext x; constructor
          · intro hx; rcases Finset.mem_insert.mp (hU_sub hx) with rfl | h'
            · exact absurd hx c0
            · exact absurd (Finset.mem_singleton.mp h' ▸ hx) c1
          · intro hx; exact False.elim (Finset.notMem_empty x hx)
        subst this; exact absurd hU_ne (by decide)
    · rcases hTeq with ⟨hT_ne, hT_img⟩
      have hT_sub : T = {2} := by
        ext x; constructor
        · exact fun hx ↦ hT hx
        · intro hx
          obtain ⟨y, hy⟩ := hT_ne
          have hy2 := Finset.mem_singleton.mp (hT hy)
          rw [Finset.mem_singleton.mp hx, ← hy2]
          exact hy
      subst hT_sub
      revert hT_img; decide
  · intro S ⟨hS_ne, hS_img⟩
    by_cases h0 : (0 : Fin 4) ∈ S.image witnessI0
    · rw [hS_img] at h0
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h0
      have hz0 := congrArg Fin.val hz
      change z.val + 1 = 0 at hz0
      omega
    · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S (fun z : Fin 3 ↦ z.val) hS_ne
      have ha_mem : witnessI0 a ∈ S.image witnessI0 := Finset.mem_image_of_mem _ ha
      rw [hS_img] at ha_mem
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp ha_mem
      have hab_val : b.val + 1 = a.val := congrArg Fin.val hab
      have hle := hmin b hb
      omega

/-- Unconditional non-vacuity witness for `thm_main` and `cor_ano_sec_ramp_exists` at
`(n, k) = (4, 2)` over `GaloisField 2 21` (`2^21 = 2097152 ≥ 200 * (C(4,3) * 4!)^2`). -/
theorem nonvacuity_thm_main_k2 :
    letI : Fact (Nat.Prime 2) := ⟨by decide⟩
    letI : Fintype (GaloisField 2 21) := Fintype.ofFinite _
    letI : DecidableEq (GaloisField 2 21) := Classical.decEq _
    (∃ α : Fin 4 ↪ GaloisField 2 21,
      SubseqRobust (rsCode α 2) (4 - (2 * 2 - 1))) ∧
    (∃ α : Fin 4 ↪ GaloisField 2 21,
      (∀ (s : GaloisField 2 21) {ℓ : ℕ} (_hℓ : ℓ ≤ 2 - 1)
          (I : DistinctSeq 4 ℓ) (v : Fin ℓ → GaloisField 2 21),
        (Finset.univ.filter fun c : Fin (2 - 1) → GaloisField 2 21 ↦
          (fun j ↦ shamirShare α 2 s c (I j)) = v).card =
            Fintype.card (GaloisField 2 21) ^ (2 - 1 - ℓ)) ∧
      (∀ {s₁ s₂ : GaloisField 2 21} {c₁ c₂ : Fin (2 - 1) → GaloisField 2 21}
          {A B : DistinctSeq 4 (2 * 2 - 1)},
        (fun j ↦ shamirShare α 2 s₁ c₁ (A j)) =
          (fun j ↦ shamirShare α 2 s₂ c₂ (B j)) →
        s₁ = s₂)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _instFin : Fintype (GaloisField 2 21) := Fintype.ofFinite _
  let _instDec : DecidableEq (GaloisField 2 21) := Classical.decEq _
  have hcard : Fintype.card (GaloisField 2 21) = 2 ^ 21 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 21 (by decide)
  have hq : 200 * (Nat.choose 4 (2 * 2 - 1) * Nat.factorial (2 * 2)) ^ 2 ≤
      Fintype.card (GaloisField 2 21) := by
    rw [hcard]
    decide
  exact ⟨thm_main (by decide) (by decide) hq,
    cor_ano_sec_ramp_exists (by decide) (by decide) hq⟩

end

end Papers.arxiv_2412_17003
