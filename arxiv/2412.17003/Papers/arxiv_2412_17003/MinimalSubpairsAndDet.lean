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

public import Papers.arxiv_2412_17003.CodingAndAnonymity
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Minimal Equal Sub-Pairs, Formal Determinant, and Schwartz–Zippel (Section 3)

This module formalizes Section 3 of Roni Con,
*"Anonymous Shamir's Secret Sharing via Reed-Solomon Codes Against Permutations, Insertions,
and Deletions"* (arXiv:2412.17003v3, CC-BY-4.0):

- `IsEqualSubpair`, `IsMinEqualSubpair`, `IsFreeOfEqualities`: equal sub-pairs and minimal equal
  sub-pairs of `(I, J)`.
- `clm_no_intersection_eq_sub_pair` (Claim 3.5): distinct minimal equal sub-pairs are disjoint.
- `clm_two_dis_ind_in_free` (Claim 3.9): in a free-of-equalities pair of length `≥ 2`, there exist
  distinct `i ≠ j` with `I i ∉ range J` and `J j ∉ range I`.
- `prop_formal_det_1` (Proposition 3.10): if `(I, J)` of length `2k - 1` has at most `k` minimal
  equal sub-pairs, then `det(V_{I,J}(X))` contains a monomial with coefficient `±1`, hence is
  nonzero over `ℤ` (and over any field).
- `sz_lemma` (Lemma 3.1): multivariate Schwartz–Zippel lemma over a finite field.
- `prop_existence_first_cond` (Proposition 3.11 / `prop:existance-first-cond`): existence of
  pairwise distinct evaluation points over a sufficiently large finite field satisfying the
  determinant condition for all `(I, J)` with at most `k` minimal equal sub-pairs.
-/

@[expose] public section

namespace Papers.arxiv_2412_17003

open Matrix MvPolynomial

/-! ### Minimal Equal Sub-Pairs (Section 3.2) -/

/-- A nonempty index subset `S ⊆ Fin m` is an *equal sub-pair* of `(I, J)` if `I(S) = J(S)`. -/
def IsEqualSubpair {n m : ℕ} (I J : DistinctSeq n m) (S : Finset (Fin m)) : Prop :=
  S.Nonempty ∧ S.image I = S.image J

/-- A nonempty index subset `S ⊆ Fin m` is a *minimal equal sub-pair* of `(I, J)` if `S` is an
equal sub-pair and no nonempty proper subset of `S` is an equal sub-pair. -/
def IsMinEqualSubpair {n m : ℕ} (I J : DistinctSeq n m) (S : Finset (Fin m)) : Prop :=
  IsEqualSubpair I J S ∧ ∀ T ⊂ S, ¬ IsEqualSubpair I J T

/-- The `Finset` of all minimal equal sub-pairs of `(I, J)`. -/
noncomputable def minEqualSubpairs {n m : ℕ} (I J : DistinctSeq n m) : Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.filter (IsMinEqualSubpair I J)

/-- A pair `(I, J)` of distinct-element sequences is *free of equalities* if it has no equal
sub-pairs. -/
def IsFreeOfEqualities {n m : ℕ} (I J : DistinctSeq n m) : Prop :=
  ∀ S : Finset (Fin m), ¬ IsEqualSubpair I J S

/-- **Definition** (`def:I-J-decomposition`): A pair `(𝒜, B)` is a *decomposition* of `(I, J)`
if the sets in `𝒜` are pairwise disjoint minimal equal sub-pairs of `(I, J)`, and
`B = univ \ ⋃ A ∈ 𝒜, A` contains no equal sub-pairs (`(I_B, J_B)` is free of equalities). -/
def IsDecomposition {n m : ℕ} (I J : DistinctSeq n m)
    (𝒜 : Finset (Finset (Fin m))) (B : Finset (Fin m)) : Prop :=
  (𝒜 : Set (Finset (Fin m))).PairwiseDisjoint id ∧
  (∀ A ∈ 𝒜, IsMinEqualSubpair I J A) ∧
  B = Finset.univ \ 𝒜.biUnion id ∧
  (∀ T ⊆ B, ¬ IsEqualSubpair I J T)

/-- **Claim 3.5** (`clm:no-intersection-eq-sub-pair`): Any two distinct minimal equal sub-pairs
of `(I, J)` are disjoint. -/
theorem clm_no_intersection_eq_sub_pair {n m : ℕ} (I J : DistinctSeq n m)
    {S₁ S₂ : Finset (Fin m)} (h₁ : IsMinEqualSubpair I J S₁) (h₂ : IsMinEqualSubpair I J S₂)
    (hne : S₁ ≠ S₂) : Disjoint S₁ S₂ := by
  classical
  rw [Finset.disjoint_left]
  intro r hr₁ hr₂
  have hinter : IsEqualSubpair I J (S₁ ∩ S₂) := by
    refine ⟨⟨r, Finset.mem_inter.mpr ⟨hr₁, hr₂⟩⟩, Finset.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ha₁, ha₂⟩ := Finset.mem_inter.mp ha
      have hx₁ : I a ∈ S₁.image J := by
        rw [← h₁.1.2]
        exact Finset.mem_image_of_mem I ha₁
      have hx₂ : I a ∈ S₂.image J := by
        rw [← h₂.1.2]
        exact Finset.mem_image_of_mem I ha₂
      obtain ⟨b₁, hb₁, hjb₁⟩ := Finset.mem_image.mp hx₁
      obtain ⟨b₂, hb₂, hjb₂⟩ := Finset.mem_image.mp hx₂
      have hb_eq : b₁ = b₂ := J.injective (hjb₁.trans hjb₂.symm)
      subst hb_eq
      exact Finset.mem_image.mpr ⟨b₁, Finset.mem_inter.mpr ⟨hb₁, hb₂⟩, hjb₁⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hb₁, hb₂⟩ := Finset.mem_inter.mp hb
      have hx₁ : J b ∈ S₁.image I := by
        rw [h₁.1.2]
        exact Finset.mem_image_of_mem J hb₁
      have hx₂ : J b ∈ S₂.image I := by
        rw [h₂.1.2]
        exact Finset.mem_image_of_mem J hb₂
      obtain ⟨a₁, ha₁, hia₁⟩ := Finset.mem_image.mp hx₁
      obtain ⟨a₂, ha₂, hia₂⟩ := Finset.mem_image.mp hx₂
      have ha_eq : a₁ = a₂ := I.injective (hia₁.trans hia₂.symm)
      subst ha_eq
      exact Finset.mem_image.mpr ⟨a₁, Finset.mem_inter.mpr ⟨ha₁, ha₂⟩, hia₁⟩
  have hsub₁ : S₁ ∩ S₂ = S₁ := by
    by_contra hne₁
    exact h₁.2 (S₁ ∩ S₂) (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne₁⟩) hinter
  have hsub₂ : S₁ ∩ S₂ = S₂ := by
    by_contra hne₂
    exact h₂.2 (S₁ ∩ S₂) (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hne₂⟩) hinter
  exact hne (hsub₁.symm.trans hsub₂)

/-- **Section 3 Claim** (existence and uniqueness of `def:I-J-decomposition`): every pair
`(I, J)` of distinct-element sequences admits a unique decomposition `(𝒜, B)` (up to reordering
of `𝒜`), namely `𝒜 = minEqualSubpairs I J` and `B = univ \ ⋃ A ∈ 𝒜, A`. -/
theorem decomposition_exists_unique {n s : ℕ} (I J : DistinctSeq n s) :
    ∃! p : Finset (Finset (Fin s)) × Finset (Fin s), IsDecomposition I J p.1 p.2 := by
  classical
  let 𝒜₀ : Finset (Finset (Fin s)) := minEqualSubpairs I J
  let B₀ : Finset (Fin s) := Finset.univ \ 𝒜₀.biUnion id
  have hdisj : (𝒜₀ : Set (Finset (Fin s))).PairwiseDisjoint id := by
    intro A₁ hA₁ A₂ hA₂ hne
    have h1 : IsMinEqualSubpair I J A₁ := (Finset.mem_filter.mp hA₁).2
    have h2 : IsMinEqualSubpair I J A₂ := (Finset.mem_filter.mp hA₂).2
    exact clm_no_intersection_eq_sub_pair I J h1 h2 hne
  have hmin : ∀ A ∈ 𝒜₀, IsMinEqualSubpair I J A := fun A hA ↦ (Finset.mem_filter.mp hA).2
  have hfree : ∀ T ⊆ B₀, ¬ IsEqualSubpair I J T := by
    intro T hTB hT
    have hnonempty : (Finset.univ.filter fun M : Finset (Fin s) ↦
        M ⊆ T ∧ IsEqualSubpair I J M).Nonempty :=
      ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hT⟩⟩
    obtain ⟨M, hM_mem, hM_min⟩ := Finset.exists_min_image
      (Finset.univ.filter fun M : Finset (Fin s) ↦ M ⊆ T ∧ IsEqualSubpair I J M)
      Finset.card hnonempty
    obtain ⟨_, hMT, hMeq⟩ := Finset.mem_filter.mp hM_mem
    have hM_min_eq : IsMinEqualSubpair I J M := by
      refine ⟨hMeq, fun U hUM hUeq ↦ ?_⟩
      have hU_mem : U ∈ Finset.univ.filter fun M : Finset (Fin s) ↦
          M ⊆ T ∧ IsEqualSubpair I J M :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUM.subset.trans hMT, hUeq⟩
      have hle := hM_min U hU_mem
      have hlt := Finset.card_lt_card hUM
      omega
    have hM_in : M ∈ 𝒜₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_min_eq⟩
    obtain ⟨r, hrM⟩ := hMeq.1
    have hrB : r ∈ B₀ := hTB (hMT hrM)
    rw [Finset.mem_sdiff] at hrB
    exact hrB.2 (Finset.mem_biUnion.mpr ⟨M, hM_in, hrM⟩)
  refine ⟨⟨𝒜₀, B₀⟩, ⟨hdisj, hmin, rfl, hfree⟩, ?_⟩
  rintro ⟨𝒜, B⟩ ⟨_, h𝒜_min, hB_eq, hB_free⟩
  have h𝒜_eq : 𝒜 = 𝒜₀ := by
    ext A
    refine ⟨fun hA ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h𝒜_min A hA⟩, fun hA ↦ ?_⟩
    have hAmin : IsMinEqualSubpair I J A := (Finset.mem_filter.mp hA).2
    have hnot_sub : ¬ A ⊆ Finset.univ \ 𝒜.biUnion id :=
      fun hsub ↦ hB_free A (hB_eq ▸ hsub) hAmin.1
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨r, hrA, hr_notB⟩ := hnot_sub
    have hr_union : r ∈ 𝒜.biUnion id := by
      by_contra hnu
      exact hr_notB (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnu⟩)
    obtain ⟨A', hA', hrA'⟩ := Finset.mem_biUnion.mp hr_union
    have hA'min := h𝒜_min A' hA'
    have hAA' : A = A' := by
      by_contra hne
      have hd := clm_no_intersection_eq_sub_pair I J hAmin hA'min hne
      exact (Finset.disjoint_left.mp hd hrA) hrA'
    exact hAA' ▸ hA'
  exact Prod.ext h𝒜_eq (hB_eq.trans (by rw [h𝒜_eq]))

/-- **Claim 3.9** (`clm:two-dis-ind-in-free`): If `(I, J)` of length `s ≥ 2` is free of equalities,
there exist distinct indices `i ≠ j` such that `I i ∉ range J` and `J j ∉ range I`. -/
theorem clm_two_dis_ind_in_free {n s : ℕ} (hs : 2 ≤ s) (I J : DistinctSeq n s)
    (hfree : IsFreeOfEqualities I J) :
    ∃ i j : Fin s, i ≠ j ∧ I i ∉ Set.range J ∧ J j ∉ Set.range I := by
  classical
  have hIJ_ne : Finset.univ.image I ≠ Finset.univ.image J := by
    intro heq
    exact hfree Finset.univ ⟨⟨⟨0, by omega⟩, Finset.mem_univ _⟩, heq⟩
  have hi : ∃ i : Fin s, I i ∉ Set.range J := by
    by_contra h
    push Not at h
    apply hIJ_ne
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj⟩ := h i
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
    · rw [Finset.card_image_of_injective _ I.injective,
        Finset.card_image_of_injective _ J.injective]
  obtain ⟨i, hi_notin⟩ := hi
  let Si : Finset (Fin s) := Finset.univ.erase i
  have hSi_ne : Si.Nonempty := by
    have : 1 < s := by omega
    let j : Fin s := ⟨if i.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hj : j ≠ i := fun h ↦ by
      have := congrArg Fin.val h
      dsimp [j] at this
      split_ifs at this <;> omega
    exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
  have hSi_eq : Si.image I ≠ Si.image J := fun heq ↦ hfree Si ⟨hSi_ne, heq⟩
  have hj : ∃ j ∈ Si, J j ∉ Set.range I := by
    by_contra h
    push Not at h
    apply hSi_eq
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨a, ha⟩ := h j hj_mem
      have ha_ne : a ≠ i := by
        intro h_ai
        subst h_ai
        exact hi_notin ⟨j, ha.symm⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ _⟩, ha⟩
    · rw [Finset.card_image_of_injective _ I.injective,
        Finset.card_image_of_injective _ J.injective]
  obtain ⟨j, hj_mem, hj_notin⟩ := hj
  exact ⟨i, j, (Finset.mem_erase.mp hj_mem).1.symm, hi_notin, hj_notin⟩

/-! ### Formal Determinant Proposition (Proposition 3.10) -/

private lemma exists_minEqualSubpair_of_isEqualSubpair {n m : ℕ} (I J : DistinctSeq n m)
    {T : Finset (Fin m)} (hT : IsEqualSubpair I J T) :
    ∃ M ⊆ T, IsMinEqualSubpair I J M := by
  have haux : ∀ k (T : Finset (Fin m)), T.card ≤ k → IsEqualSubpair I J T →
      ∃ M ⊆ T, IsMinEqualSubpair I J M := by
    intro k
    induction k with
    | zero =>
      intro T hcard hT
      exfalso
      obtain ⟨r, hr⟩ := hT.1
      have := Finset.card_pos.mpr ⟨r, hr⟩
      omega
    | succ k ih =>
      intro T hcard hT
      by_cases hmin : ∀ U ⊂ T, ¬ IsEqualSubpair I J U
      · exact ⟨T, Finset.Subset.rfl, hT, hmin⟩
      · push Not at hmin
        obtain ⟨U, hU_sub, hU⟩ := hmin
        have hU_lt : U.card < T.card := Finset.card_lt_card hU_sub
        obtain ⟨M, hMU, hM⟩ := ih U (by omega) hU
        exact ⟨M, hMU.trans hU_sub.subset, hM⟩
  exact haux T.card T le_rfl hT

private lemma minEqualSubpairs_empty_iff {n m : ℕ} (I J : DistinctSeq n m) :
    minEqualSubpairs I J = ∅ ↔ IsFreeOfEqualities I J := by
  classical
  constructor
  · intro hempty S hS
    obtain ⟨M, _, hM⟩ := exists_minEqualSubpair_of_isEqualSubpair I J hS
    have hmem : M ∈ minEqualSubpairs I J := by
      simp [minEqualSubpairs, hM]
    rw [hempty] at hmem
    simp at hmem
  · intro hfree
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    simp only [minEqualSubpairs, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact hfree S hS.1

/-- Monomial exponent vector of entry `(r, c)` in the formal matrix `V_{I,J}(X)`. -/
noncomputable def vMatrixExp {n k : ℕ} (I J : DistinctSeq n (2 * k - 1))
    (r c : Fin (2 * k - 1)) : Fin n →₀ ℕ :=
  if c.1 = 0 then 0
  else if c.1 < k then Finsupp.single (I r) c.1
  else Finsupp.single (J r) (c.1 - k + 1)

private lemma vMatrix_X_eq_monomial {n k : ℕ} (I J : DistinctSeq n (2 * k - 1))
    (r c : Fin (2 * k - 1)) :
    vMatrix (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ) k I J r c =
      monomial (vMatrixExp I J r c) 1 := by
  simp only [vMatrix, vMatrixExp]
  split_ifs with h0 hlt
  · simp [monomial_zero']
  · simp [MvPolynomial.X_pow_eq_monomial]
  · simp [MvPolynomial.X_pow_eq_monomial]

private lemma prod_monomial_one {ι : Type*} {n : ℕ} (s : Finset ι) (e : ι → Fin n →₀ ℕ) :
    (∏ c ∈ s, monomial (e c) (1 : ℤ)) = monomial (∑ c ∈ s, e c) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul_monomial,
      mul_one]

private lemma det_vMatrix_X_coeff {n k : ℕ} (I J : DistinctSeq n (2 * k - 1))
    (μ : Fin n →₀ ℕ) :
    (vMatrix (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ) k I J).det.coeff μ =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k - 1)) ↦
        (∑ c : Fin (2 * k - 1), vMatrixExp I J (σ c) c) = μ),
        (Equiv.Perm.sign σ : ℤ) := by
  classical
  rw [Matrix.det_apply']
  simp only [vMatrix_X_eq_monomial, prod_monomial_one]
  rw [MvPolynomial.coeff_sum]
  have hcoeff : ∀ σ : Equiv.Perm (Fin (2 * k - 1)),
      ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial (Fin n) ℤ) *
        monomial (∑ c : Fin (2 * k - 1), vMatrixExp I J (σ c) c) (1 : ℤ)).coeff μ =
        if (∑ c : Fin (2 * k - 1), vMatrixExp I J (σ c) c) = μ
        then (Equiv.Perm.sign σ : ℤ) else 0 := by
    intro σ
    rw [← map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ),
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    split_ifs
    · rw [mul_one]; rfl
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun σ _ ↦ hcoeff σ]
  rw [Finset.sum_filter]

private lemma vMatrixExp_apply_var {n k : ℕ} (I J : DistinctSeq n (2 * k - 1))
    (r c : Fin (2 * k - 1)) (x : Fin n) :
    vMatrixExp I J r c x =
      (if c.1 = 0 then 0
      else if c.1 < k then (if I r = x then c.1 else 0)
      else (if J r = x then c.1 - k + 1 else 0)) := by
  simp only [vMatrixExp]
  by_cases h0 : c.1 = 0
  · simp [h0]
  · by_cases hlt : c.1 < k
    · by_cases h : I r = x
      · simp [h0, hlt, h]
      · simp only [h0, hlt, ↓reduceIte, h]
        exact Finsupp.single_eq_of_ne (Ne.symm h)
    · by_cases h : J r = x
      · simp [h0, hlt, h]
      · simp only [h0, hlt, ↓reduceIte, h]
        exact Finsupp.single_eq_of_ne (Ne.symm h)

/-- **Proposition 3.10** (`prop:formal-det-1`): Let `k ≥ 1` and `I, J : DistinctSeq n (2k - 1)`
have at most `k` minimal equal sub-pairs. Then in the formal determinant `det(V_{I,J}(X))` over
`ℤ[X₀, ..., X_{n-1}]`, there exists a monomial `μ` whose coefficient is `±1` (and whose support
is contained in `range I ∪ range J`). In particular, `det(V_{I,J}(X)) ≠ 0`, and its reduction
modulo any prime (or into any field) is nonzero. -/
theorem prop_formal_det_1 {n k : ℕ} (hk : 1 ≤ k) (I J : DistinctSeq n (2 * k - 1))
    (hmin : (minEqualSubpairs I J).card ≤ k) :
    ∃ μ : Fin n →₀ ℕ,
      (∀ x, μ x ≠ 0 → x ∈ Set.range I ∪ Set.range J) ∧
      (∃! σ : Equiv.Perm (Fin (2 * k - 1)), (∑ c, vMatrixExp I J (σ c) c) = μ) ∧
      ((vMatrix (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ) k I J).det.coeff μ = 1 ∨
       (vMatrix (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ) k I J).det.coeff μ = -1) := by
  classical
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨0, fun x hx ↦ False.elim (hx rfl),
      ⟨1, by simp [vMatrixExp], fun σ _ ↦ Equiv.Perm.ext fun x ↦ Fin.ext (by omega)⟩, Or.inl ?_⟩
    rw [Matrix.det_fin_one]
    simp [vMatrix]
  | succ k hk ih =>
    have hlen_ge : 3 ≤ 2 * (k + 1) - 1 := by omega
    -- Choose `i ≠ j` in `Fin (2 * (k + 1) - 1)` with `J j ∉ range I` unless `I i = J j`
    have hchoice : ∃ i j : Fin (2 * (k + 1) - 1), i ≠ j ∧
        ((I i = J j) ∨ (J j ∉ Set.range I ∧ (I i = J i ∨ I i ∉ Set.range J))) ∧
        (∃ emb : Fin (2 * k - 1) ↪ Fin (2 * (k + 1) - 1),
          (∀ r, emb r ≠ i ∧ emb r ≠ j) ∧
          (minEqualSubpairs (emb.trans I) (emb.trans J)).card ≤ k) := by
      by_cases hempty : minEqualSubpairs I J = ∅
      · have hfree := (minEqualSubpairs_empty_iff I J).mp hempty
        obtain ⟨i, j, hij, hi_notin, hj_notin⟩ :=
          clm_two_dis_ind_in_free (by omega : 2 ≤ 2 * (k + 1) - 1) I J hfree
        let Srem : Finset (Fin (2 * (k + 1) - 1)) := (Finset.univ.erase i).erase j
        have hSrem : Srem.card = 2 * k - 1 := by
          have hj_mem : j ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
          omega
        let emb : Fin (2 * k - 1) ↪ Fin (2 * (k + 1) - 1) :=
          (Srem.orderEmbOfFin hSrem).toEmbedding
        have hemb_mem : ∀ r, emb r ≠ i ∧ emb r ≠ j := by
          intro r
          have hm := Srem.orderEmbOfFin_mem hSrem r
          simp only [Srem, Finset.mem_erase] at hm
          exact ⟨hm.2.1, hm.1⟩
        have hfree' : IsFreeOfEqualities (emb.trans I) (emb.trans J) := by
          intro T hT
          apply hfree (T.image emb)
          refine ⟨hT.1.image emb, ?_⟩
          rw [Finset.image_image, Finset.image_image]
          exact hT.2
        have hmin' : (minEqualSubpairs (emb.trans I) (emb.trans J)).card ≤ k := by
          rw [(minEqualSubpairs_empty_iff _ _).mpr hfree', Finset.card_empty]
          omega
        exact ⟨i, j, hij, Or.inr ⟨hj_notin, Or.inr hi_notin⟩, emb, hemb_mem, hmin'⟩
      · have hne : (minEqualSubpairs I J).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
        have haux_emb : ∀ (i j : Fin (2 * (k + 1) - 1)) (hij : i ≠ j)
            (S₀ : Finset (Fin (2 * (k + 1) - 1))) (hS₀ : S₀ ∈ minEqualSubpairs I J)
            (hS₀_hit : i ∈ S₀ ∨ j ∈ S₀),
            ∃ emb : Fin (2 * k - 1) ↪ Fin (2 * (k + 1) - 1),
              (∀ r, emb r ≠ i ∧ emb r ≠ j) ∧
              (minEqualSubpairs (emb.trans I) (emb.trans J)).card ≤ k := by
          intro i j hij S₀ hS₀ hS₀_hit
          let Srem : Finset (Fin (2 * (k + 1) - 1)) := (Finset.univ.erase i).erase j
          have hSrem : Srem.card = 2 * k - 1 := by
            have hj_mem : j ∈ Finset.univ.erase i :=
              Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
            rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
            omega
          let emb : Fin (2 * k - 1) ↪ Fin (2 * (k + 1) - 1) :=
            (Srem.orderEmbOfFin hSrem).toEmbedding
          have hemb_mem : ∀ r, emb r ≠ i ∧ emb r ≠ j := by
            intro r
            have hm := Srem.orderEmbOfFin_mem hSrem r
            simp only [Srem, Finset.mem_erase] at hm
            exact ⟨hm.2.1, hm.1⟩
          refine ⟨emb, hemb_mem, ?_⟩
          have hinj_map : ∀ T ∈ minEqualSubpairs (emb.trans I) (emb.trans J),
              T.image emb ∈ (minEqualSubpairs I J).erase S₀ := by
            intro T hT
            simp only [minEqualSubpairs, Finset.mem_filter, Finset.mem_univ, true_and] at hT
            have hT_min : IsMinEqualSubpair I J (T.image emb) := by
              refine ⟨⟨hT.1.1.image emb, ?_⟩, fun U hU hU_eq ↦ ?_⟩
              · rw [Finset.image_image, Finset.image_image]
                exact hT.1.2
              · let U' := T.filter fun r ↦ emb r ∈ U
                have hU'_img : U'.image emb = U := by
                  ext x
                  simp only [U', Finset.mem_image, Finset.mem_filter]
                  constructor
                  · rintro ⟨r, ⟨_, hx⟩, rfl⟩; exact hx
                  · intro hx
                    have hx' : x ∈ T.image emb := hU.subset hx
                    obtain ⟨r, hrT, rfl⟩ := Finset.mem_image.mp hx'
                    exact ⟨r, ⟨hrT, hx⟩, rfl⟩
                have hU'_ssub : U' ⊂ T := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨Finset.filter_subset _ _, fun heq ↦ hU.ne ?_⟩
                  rw [← hU'_img, heq]
                have hU'_eq : IsEqualSubpair (emb.trans I) (emb.trans J) U' := by
                  refine ⟨?_, ?_⟩
                  · obtain ⟨x, hx⟩ := hU_eq.1
                    rw [← hU'_img] at hx
                    obtain ⟨r, hr, _⟩ := Finset.mem_image.mp hx
                    exact ⟨r, hr⟩
                  · change U'.image (I ∘ emb) = U'.image (J ∘ emb)
                    rw [← Finset.image_image, ← Finset.image_image, hU'_img]
                    exact hU_eq.2
                exact hT.2 U' hU'_ssub hU'_eq
            refine Finset.mem_erase.mpr ⟨?_, ?_⟩
            · intro heq
              rcases hS₀_hit with hi₀ | hj₀
              · rw [← heq] at hi₀
                obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hi₀
                exact (hemb_mem r).1 hr
              · rw [← heq] at hj₀
                obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hj₀
                exact (hemb_mem r).2 hr
            · simp only [minEqualSubpairs, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hT_min
          have hcard_le : (minEqualSubpairs (emb.trans I) (emb.trans J)).card ≤
              ((minEqualSubpairs I J).erase S₀).card := by
            refine Finset.card_le_card_of_injOn (fun T ↦ T.image emb) hinj_map
              (fun T₁ _ T₂ _ h ↦ ?_)
            exact Finset.image_injective emb.injective h
          rw [Finset.card_erase_of_mem hS₀] at hcard_le
          omega
        by_cases hge2 : ∃ S ∈ minEqualSubpairs I J, 2 ≤ S.card
        · obtain ⟨S₀, hS₀, hS₀_card⟩ := hge2
          have hS₀_min := (Finset.mem_filter.mp hS₀).2
          obtain ⟨i, hiS₀⟩ := hS₀_min.1.1
          have hi_in_J : I i ∈ S₀.image J := by
            rw [← hS₀_min.1.2]
            exact Finset.mem_image_of_mem I hiS₀
          obtain ⟨j, hjS₀, hji⟩ := Finset.mem_image.mp hi_in_J
          have hij : i ≠ j := by
            intro heq
            subst heq
            have hssub : ({i} : Finset (Fin (2 * (k + 1) - 1))) ⊂ S₀ :=
              Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.singleton_subset_iff.mpr hiS₀, fun h ↦ by
                  rw [← h, Finset.card_singleton] at hS₀_card; omega⟩
            exact hS₀_min.2 {i} hssub ⟨⟨i, Finset.mem_singleton_self i⟩, by simp [hji]⟩
          obtain ⟨emb, hemb_mem, hmin'⟩ := haux_emb i j hij S₀ hS₀ (Or.inl hiS₀)
          exact ⟨i, j, hij, Or.inl hji.symm, emb, hemb_mem, hmin'⟩
        · push Not at hge2
          obtain ⟨S₀, hS₀⟩ := hne
          have hS₀_min := (Finset.mem_filter.mp hS₀).2
          have hS₀_card : S₀.card = 1 := by
            have := Finset.Nonempty.card_pos hS₀_min.1.1
            have := hge2 S₀ hS₀
            omega
          obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS₀_card
          have hi_eq : I i = J i := by
            have : I i ∈ ({i} : Finset _).image J := by
              rw [← hS₀_min.1.2]; simp
            simpa using this
          let A : Finset (Fin (2 * (k + 1) - 1)) := (minEqualSubpairs I J).biUnion id
          have hA_card : A.card ≤ k + 1 := by
            calc A.card ≤ ∑ S ∈ minEqualSubpairs I J, S.card := Finset.card_biUnion_le
              _ ≤ ∑ _S ∈ minEqualSubpairs I J, 1 := by
                  refine Finset.sum_le_sum fun S hS ↦ by have := hge2 S hS; omega
              _ = (minEqualSubpairs I J).card := by simp
              _ ≤ k + 1 := hmin
          let B : Finset (Fin (2 * (k + 1) - 1)) := Finset.univ \ A
          have hB_ne : B.Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin]
            omega
          have hB_not_eq : B.image I ≠ B.image J := by
            intro heq
            obtain ⟨M, hMB, hM_min⟩ := exists_minEqualSubpair_of_isEqualSubpair I J ⟨hB_ne, heq⟩
            have hM_mem : M ∈ minEqualSubpairs I J := by
              simp [minEqualSubpairs, hM_min]
            have hMA : M ⊆ A := Finset.subset_biUnion_of_mem id hM_mem
            obtain ⟨r, hrM⟩ := hM_min.1.1
            exact (Finset.mem_sdiff.mp (hMB hrM)).2 (hMA hrM)
          have hj : ∃ j ∈ B, J j ∉ B.image I := by
            by_contra h
            push Not at h
            apply hB_not_eq
            refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
            · obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hx
              exact h j hjB
            · rw [Finset.card_image_of_injective _ I.injective,
                Finset.card_image_of_injective _ J.injective]
          obtain ⟨j, hjB, hj_not_B⟩ := hj
          have hj_notin : J j ∉ Set.range I := by
            rintro ⟨a, ha⟩
            by_cases haB : a ∈ B
            · exact hj_not_B (Finset.mem_image.mpr ⟨a, haB, ha⟩)
            · have haA : a ∈ A := by
                simpa [B] using haB
              obtain ⟨S, hS_mem, haS⟩ := Finset.mem_biUnion.mp haA
              have hS_min := (Finset.mem_filter.mp hS_mem).2
              have hS_card : S.card = 1 := by
                have := Finset.Nonempty.card_pos hS_min.1.1
                have := hge2 S hS_mem
                omega
              obtain ⟨a₀, rfl⟩ := Finset.card_eq_one.mp hS_card
              rcases Finset.mem_singleton.mp haS with rfl
              have ha_eq : I a = J a := by
                have : I a ∈ ({a} : Finset _).image J := by
                  rw [← hS_min.1.2]; simp
                simpa using this
              have hj_eq_a : j = a := J.injective (ha.symm.trans ha_eq)
              subst hj_eq_a
              exact (Finset.mem_sdiff.mp hjB).2 haA
          have hij : i ≠ j := by
            intro heq
            subst heq
            have hiA : i ∈ A := Finset.mem_biUnion.mpr ⟨{i}, hS₀, Finset.mem_singleton_self i⟩
            exact (Finset.mem_sdiff.mp hjB).2 hiA
          obtain ⟨emb, hemb_mem, hmin'⟩ :=
            haux_emb i j hij {i} hS₀ (Or.inl (Finset.mem_singleton_self i))
          exact ⟨i, j, hij, Or.inr ⟨hj_notin, Or.inl hi_eq⟩, emb, hemb_mem, hmin'⟩
    obtain ⟨i, j, hij, hIJ_prop, emb, hemb_mem, hmin'⟩ := hchoice
    let I' : DistinctSeq n (2 * k - 1) := emb.trans I
    let J' : DistinctSeq n (2 * k - 1) := emb.trans J
    obtain ⟨μ', hμ'_supp, hμ'_uniq, hμ'_coeff⟩ := ih I' J' hmin'
    let μ : Fin n →₀ ℕ := μ' + Finsupp.single (I i) k + Finsupp.single (J j) k
    have hμ'_avoid : μ' (I i) = 0 ∧ μ' (J j) = 0 := by
      have h_not_mem : ∀ x, x = I i ∨ x = J j → x ∉ Set.range I' ∪ Set.range J' := by
        intro x hx hmem
        rcases hmem with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rcases hx with h | h
          · exact (hemb_mem r).1 (I.injective h)
          · rcases hIJ_prop with heq | ⟨hj_notin, _⟩
            · exact (hemb_mem r).1 (I.injective (h.trans heq.symm))
            · exact hj_notin ⟨emb r, h⟩
        · rcases hx with h | h
          · rcases hIJ_prop with heq | ⟨_, hi_eq | hi_notin⟩
            · exact (hemb_mem r).2 (J.injective (h.trans heq))
            · exact (hemb_mem r).1 (J.injective (h.trans hi_eq))
            · exact hi_notin ⟨emb r, h⟩
          · exact (hemb_mem r).2 (J.injective h)
      constructor
      · by_contra h0
        exact h_not_mem (I i) (Or.inl rfl) (hμ'_supp (I i) h0)
      · by_contra h0
        exact h_not_mem (J j) (Or.inr rfl) (hμ'_supp (J j) h0)
    refine ⟨μ, fun x hx ↦ ?_, ?_⟩
    · by_cases hx1 : x = I i
      · exact Or.inl ⟨i, hx1.symm⟩
      · by_cases hx2 : x = J j
        · exact Or.inr ⟨j, hx2.symm⟩
        · have hx' : μ' x ≠ 0 := by
            simpa [μ, Finsupp.single_apply, hx1, hx2] using hx
          rcases hμ'_supp x hx' with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · exact Or.inl ⟨emb r, rfl⟩
          · exact Or.inr ⟨emb r, rfl⟩
    · -- Show that any `σ` achieving `μ` must satisfy `σ ⟨k, _⟩ = i` and `σ ⟨2 * k, _⟩ = j`
      let colK : Fin (2 * (k + 1) - 1) := ⟨k, by omega⟩
      let col2K : Fin (2 * (k + 1) - 1) := ⟨2 * k, by omega⟩
      have hcol_ne : colK ≠ col2K := by
        intro h
        have := congrArg Fin.val h
        dsimp [colK, col2K] at this
        omega
      let Scols : Finset (Fin (2 * (k + 1) - 1)) := (Finset.univ.erase colK).erase col2K
      have hScols : Scols.card = 2 * k - 1 := by
        have h2k_mem : col2K ∈ Finset.univ.erase colK :=
          Finset.mem_erase.mpr ⟨hcol_ne.symm, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem h2k_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      let colEmb : Fin (2 * k - 1) ↪ Fin (2 * (k + 1) - 1) :=
        (Scols.orderEmbOfFin hScols).toEmbedding
      have hcolEmb_mem : ∀ c, colEmb c ≠ colK ∧ colEmb c ≠ col2K := by
        intro c
        have hm := Scols.orderEmbOfFin_mem hScols c
        simp only [Scols, Finset.mem_erase] at hm
        exact ⟨hm.2.1, hm.1⟩
      -- Characterize permutations `σ` with `∑ c, vMatrixExp I J (σ c) c = μ`
      have hforced : ∀ σ : Equiv.Perm (Fin (2 * (k + 1) - 1)),
          (∑ c, vMatrixExp I J (σ c) c) = μ → σ colK = i ∧ σ col2K = j := by
        intro σ hσ
        have h_eval : ∀ x, (∑ c, vMatrixExp I J (σ c) c x) = μ x := fun x ↦ by
          rw [← hσ]; simp
        rcases hIJ_prop with heq | ⟨hj_notin, hi_prop⟩
        · -- Case 1: `I i = J j`, `μ (I i) = 2 * k`
          have hμ_val : μ (I i) = 2 * k := by
            simp [μ, heq]
            omega
          have hsum_val := h_eval (I i)
          rw [hμ_val] at hsum_val
          have hsplit_sum : (∑ c : Fin (2 * (k + 1) - 1), vMatrixExp I J (σ c) c (I i)) =
              vMatrixExp I J (σ (σ.symm i)) (σ.symm i) (I i) +
              vMatrixExp I J (σ (σ.symm j)) (σ.symm j) (I i) := by
            have hzero : ∀ c : Fin (2 * (k + 1) - 1), c ≠ σ.symm i → c ≠ σ.symm j →
                vMatrixExp I J (σ c) c (I i) = 0 := by
              intro c hci hcj
              rw [vMatrixExp_apply_var]
              split_ifs with h0 hlt hI hJ
              · rfl
              · exfalso; exact hci (σ.symm_apply_eq.mpr (I.injective hI.symm)).symm
              · rfl
              · exfalso; exact hcj (σ.symm_apply_eq.mpr (J.injective (hJ.trans heq).symm)).symm
              · rfl
            have hne_symm : σ.symm i ≠ σ.symm j := fun h ↦ hij (σ.symm.injective h)
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (σ.symm i))]
            have hj_mem : σ.symm j ∈ Finset.univ.erase (σ.symm i) :=
              Finset.mem_erase.mpr ⟨hne_symm.symm, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ _ hj_mem]
            have hrest0 : ∑ c ∈ (Finset.univ.erase (σ.symm i)).erase (σ.symm j),
                vMatrixExp I J (σ c) c (I i) = 0 := by
              refine Finset.sum_eq_zero fun c hc ↦ ?_
              simp only [Finset.mem_erase] at hc
              exact hzero c hc.2.1 hc.1
            rw [hrest0, add_zero]
          rw [hsplit_sum] at hsum_val
          have hb1 : vMatrixExp I J (σ (σ.symm i)) (σ.symm i) (I i) ≤ k := by
            rw [vMatrixExp_apply_var, Equiv.apply_symm_apply]
            split_ifs with h0 hlt h1 h2
            · omega
            · omega
            · omega
            · exfalso; exact hij (J.injective (h2.trans heq).symm).symm
            · omega
          have hb2 : vMatrixExp I J (σ (σ.symm j)) (σ.symm j) (I i) ≤ k := by
            rw [vMatrixExp_apply_var, Equiv.apply_symm_apply]
            split_ifs with h0 hlt h1 h2
            · omega
            · exfalso; exact hij (I.injective h1).symm
            · omega
            · have : (σ.symm j).1 ≤ 2 * k := by have := (σ.symm j).isLt; omega
              omega
            · omega
          have heq1 : vMatrixExp I J (σ (σ.symm i)) (σ.symm i) (I i) = k := by omega
          have heq2 : vMatrixExp I J (σ (σ.symm j)) (σ.symm j) (I i) = k := by omega
          have hsymm_i : σ.symm i = colK := by
            rw [vMatrixExp_apply_var, Equiv.apply_symm_apply] at heq1
            split_ifs at heq1 with h0 hlt h1 h2
            · omega
            · exact Fin.ext (by dsimp [colK]; omega)
            · omega
            · exfalso; exact hij (J.injective (h2.trans heq).symm).symm
            · omega
          have hsymm_j : σ.symm j = col2K := by
            rw [vMatrixExp_apply_var, Equiv.apply_symm_apply] at heq2
            split_ifs at heq2 with h0 hlt h1 h2
            · omega
            · exfalso; exact hij (I.injective h1).symm
            · omega
            · exact Fin.ext (by dsimp [col2K]; have := (σ.symm j).isLt; omega)
            · omega
          exact ⟨(σ.symm_apply_eq.mp hsymm_i).symm, (σ.symm_apply_eq.mp hsymm_j).symm⟩
        · -- Case 2 & 3: `J j ∉ range I` (so `I i ≠ J j`)
          have hne_ij : I i ≠ J j := fun h ↦ hj_notin ⟨i, h⟩
          have hμ_j : μ (J j) = k := by
            simp [μ, hμ'_avoid.2, hne_ij]
          have hμ_i : μ (I i) = k := by
            simp [μ, hμ'_avoid.1, hne_ij.symm]
          have hsum_j := h_eval (J j)
          rw [hμ_j] at hsum_j
          have hzero_j : ∀ c, c ≠ σ.symm j → vMatrixExp I J (σ c) c (J j) = 0 := by
            intro c hcj
            rw [vMatrixExp_apply_var]
            split_ifs with h0 hlt h1 h2
            · rfl
            · exfalso; exact hj_notin ⟨σ c, h1⟩
            · rfl
            · exfalso; exact hcj (σ.symm_apply_eq.mpr (J.injective h2.symm)).symm
            · rfl
          rw [Finset.sum_eq_single (σ.symm j) (fun c _ hcj ↦ hzero_j c hcj)
            (fun h ↦ False.elim (h (Finset.mem_univ _)))] at hsum_j
          have hsymm_j : σ.symm j = col2K := by
            rw [vMatrixExp_apply_var, Equiv.apply_symm_apply] at hsum_j
            split_ifs at hsum_j with h0 hlt h1 h2
            · omega
            · exfalso; exact hj_notin ⟨j, h1⟩
            · omega
            · exact Fin.ext (by dsimp [col2K]; have := (σ.symm j).isLt; omega)
            · omega
          have hσ2K : σ col2K = j := (σ.symm_apply_eq.mp hsymm_j).symm
          have hsum_i := h_eval (I i)
          rw [hμ_i] at hsum_i
          have hzero_i : ∀ c, c ≠ σ.symm i → vMatrixExp I J (σ c) c (I i) = 0 := by
            intro c hci
            rw [vMatrixExp_apply_var]
            split_ifs with h0 hlt h1 h2
            · rfl
            · exfalso; exact hci (σ.symm_apply_eq.mpr (I.injective h1.symm)).symm
            · rfl
            · exfalso
              rcases hi_prop with hi_eq | hi_notin
              · exact hci (σ.symm_apply_eq.mpr (J.injective (h2.trans hi_eq).symm)).symm
              · exact hi_notin ⟨σ c, h2⟩
            · rfl
          rw [Finset.sum_eq_single (σ.symm i) (fun c _ hci ↦ hzero_i c hci)
            (fun h ↦ False.elim (h (Finset.mem_univ _)))] at hsum_i
          have hsymm_i_ne_2K : σ.symm i ≠ col2K := by
            intro h
            have hi_eq : i = σ col2K := σ.symm_apply_eq.mp h
            rw [hσ2K] at hi_eq
            exact hij hi_eq
          have hsymm_i : σ.symm i = colK := by
            rw [vMatrixExp_apply_var, Equiv.apply_symm_apply] at hsum_i
            split_ifs at hsum_i with h0 hlt h1 h2
            · omega
            · exact Fin.ext (by dsimp [colK]; omega)
            · omega
            · exfalso
              have hle : (σ.symm i).1 ≤ 2 * k := by have := (σ.symm i).isLt; omega
              have hne2k : (σ.symm i).1 ≠ 2 * k := fun h ↦ hsymm_i_ne_2K (Fin.ext h)
              omega
            · omega
          exact ⟨(σ.symm_apply_eq.mp hsymm_i).symm, hσ2K⟩
      -- Relate permutations `σ` with `σ colK = i ∧ σ col2K = j` to permutations of `Fin (2*k - 1)`
      have hcolEmb_val : ∀ c : Fin (2 * k - 1),
          (colEmb c).1 = if c.1 < k then c.1 else c.1 + 1 := by
        intro c
        -- `Scols = (univ.erase colK).erase col2K` has elements `0..k-1` then `k+1..2k-1`
        have hc_lt := c.isLt
        have hmem := Scols.orderEmbOfFin_mem hScols c
        have hmono : StrictMono (Scols.orderEmbOfFin hScols) :=
          (Scols.orderEmbOfFin hScols).strictMono
        have h_eq_order : ∀ x : Fin (2 * k - 1),
            ((Scols.orderEmbOfFin hScols) x).1 = if x.1 < k then x.1 else x.1 + 1 := by
          -- `f x := ⟨if x.1 < k then x.1 else x.1 + 1, _⟩` is `Fin (2*k-1) ↪o Fin (2*(k+1)-1)`
          -- with range `Scols`, so by uniqueness of `orderEmbOfFin` it equals `Scols.orderEmbOfFin`
          let f : Fin (2 * k - 1) ↪o Fin (2 * (k + 1) - 1) :=
            OrderEmbedding.ofStrictMono
              (fun x ↦ ⟨if x.1 < k then x.1 else x.1 + 1, by split_ifs <;> omega⟩)
              (fun a b hab ↦ by
                simp only [Fin.lt_def] at hab ⊢
                split_ifs <;> omega)
          have hf_val : ∀ x : Fin (2 * k - 1),
              (f x).1 = if x.1 < k then x.1 else x.1 + 1 := fun _ ↦ rfl
          have hf_range : Set.range f = (Scols : Set (Fin (2 * (k + 1) - 1))) := by
            ext y
            simp only [Set.mem_range, Finset.mem_coe, Scols, Finset.mem_erase, Finset.mem_univ,
              and_true]
            constructor
            · rintro ⟨x, rfl⟩
              refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
              · have hv : (f x).1 = 2 * k := congrArg Fin.val h
                rw [hf_val] at hv; split_ifs at hv <;> have := x.isLt <;> omega
              · have hv : (f x).1 = k := congrArg Fin.val h
                rw [hf_val] at hv; split_ifs at hv <;> omega
            · rintro ⟨hy2k, hyk⟩
              have hyk' : y.1 ≠ k := fun h ↦ hyk (Fin.ext h)
              have hy2k' : y.1 ≠ 2 * k := fun h ↦ hy2k (Fin.ext h)
              have hylt := y.isLt
              by_cases h : y.1 < k
              · refine ⟨⟨y.1, by omega⟩, Fin.ext ?_⟩
                rw [hf_val]; simp [h]
              · refine ⟨⟨y.1 - 1, by omega⟩, Fin.ext ?_⟩
                rw [hf_val]
                have hnot : ¬ (y.1 - 1 < k) := by omega
                simp [hnot]; omega
          have heq_emb : Scols.orderEmbOfFin hScols = f := by
            refine RelEmbedding.ext fun x ↦ ?_
            exact (congrFun (Finset.orderEmbOfFin_unique (f := f) hScols (fun a ↦ by
              have hmem : f a ∈ Set.range f := ⟨a, rfl⟩
              rwa [hf_range, Finset.mem_coe] at hmem) f.strictMono) x).symm
          intro x
          rw [heq_emb, hf_val]
        exact h_eq_order c
      have hvMat_sub : ∀ (r c : Fin (2 * k - 1)),
          vMatrixExp I J (emb r) (colEmb c) = vMatrixExp I' J' r c := by
        intro r c
        have hcv := hcolEmb_val c
        simp only [vMatrixExp, I', J', Function.Embedding.trans_apply]
        by_cases hc0 : c.1 = 0
        · have hcv0 : (colEmb c).1 = 0 := by rw [hcv]; split_ifs <;> omega
          simp [hc0, hcv0]
        · by_cases hck : c.1 < k
          · have hcv1 : (colEmb c).1 = c.1 := by rw [hcv]; simp [hck]
            rw [hcv1]
            simp only [hc0, hck, ↓reduceIte]
            rw [ite_eq_left_iff]
            intro h
            exfalso; omega
          · have hcv1 : (colEmb c).1 = c.1 + 1 := by rw [hcv]; simp [hck]
            have hcv0 : (colEmb c).1 ≠ 0 := by rw [hcv1]; omega
            have hcvk1 : ¬ ((colEmb c).1 < k + 1) := by rw [hcv1]; omega
            have hsub : (colEmb c).1 - (k + 1) + 1 = c.1 - k + 1 := by rw [hcv1]; omega
            simp only [hc0, hck, hcv0, hcvk1, hsub, ↓reduceIte]
      -- Construct `τ₀` mapping `colK ↦ i`, `col2K ↦ j`, `colEmb c ↦ emb c`
      let eCols : Fin (2 * k - 1) ≃ Scols := (Scols.orderIsoOfFin hScols).toEquiv
      let τ₀Fun : Fin (2 * (k + 1) - 1) → Fin (2 * (k + 1) - 1) := fun c ↦
        if hcK : c = colK then i
        else if hc2K : c = col2K then j
        else emb (eCols.symm ⟨c, by simp [Scols, hcK, hc2K]⟩)
      have hτ₀_inj : Function.Injective τ₀Fun := by
        intro a b hab
        dsimp [τ₀Fun] at hab
        split_ifs at hab <;>
          first
          | exact ‹a = colK›.trans ‹b = colK›.symm
          | exact ‹a = col2K›.trans ‹b = col2K›.symm
          | exact absurd hab hij
          | exact absurd hab hij.symm
          | exact absurd hab (hemb_mem _).1
          | exact absurd hab (hemb_mem _).2
          | exact absurd hab.symm (hemb_mem _).1
          | exact absurd hab.symm (hemb_mem _).2
          | exact congrArg Subtype.val (eCols.symm.injective (emb.injective hab))
      let τ₀ : Equiv.Perm (Fin (2 * (k + 1) - 1)) :=
        Equiv.ofBijective τ₀Fun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hτ₀_inj, rfl⟩)
      have hτ₀_K : τ₀ colK = i := by simp [τ₀, τ₀Fun]
      have hτ₀_2K : τ₀ col2K = j := by simp [τ₀, τ₀Fun, hcol_ne.symm]
      have hτ₀_emb : ∀ c : Fin (2 * k - 1), τ₀ (colEmb c) = emb c := by
        intro c
        have hmem := hcolEmb_mem c
        simp only [τ₀, Equiv.ofBijective_apply, τ₀Fun, dite_eq_right hmem.1, dite_eq_right hmem.2]
        have heq_sub : (⟨colEmb c, by simp [Scols, hmem.1, hmem.2]⟩ : Scols) = eCols c := rfl
        rw [heq_sub, Equiv.symm_apply_apply]
      let eColsSet : Fin (2 * k - 1) ≃ (Scols : Set (Fin (2 * (k + 1) - 1))) := eCols
      let liftPerm : Equiv.Perm (Fin (2 * k - 1)) →* Equiv.Perm (Fin (2 * (k + 1) - 1)) :=
        Equiv.Perm.extendDomainHom eColsSet
      have hsum_eq : ∀ σ' : Equiv.Perm (Fin (2 * k - 1)),
          (∑ c : Fin (2 * (k + 1) - 1), vMatrixExp I J ((τ₀ * liftPerm σ') c) c) =
            (∑ c' : Fin (2 * k - 1), vMatrixExp I' J' (σ' c') c') +
              Finsupp.single (I i) k + Finsupp.single (J j) k := by
        intro σ'
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ colK)]
        have h2k_mem : col2K ∈ Finset.univ.erase colK :=
          Finset.mem_erase.mpr ⟨hcol_ne.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ h2k_mem]
        have hK_term : vMatrixExp I J ((τ₀ * liftPerm σ') colK) colK =
            Finsupp.single (I i) k := by
          have hlK : (liftPerm σ') colK = colK := by
            dsimp only [liftPerm]
            rw [Equiv.Perm.extendDomainHom_apply, Equiv.Perm.extendDomain_apply_not_subtype]
            simp [Scols]
          simp [Equiv.Perm.mul_apply, hlK, hτ₀_K, vMatrixExp, colK,
            show k ≠ 0 by omega, show k < k + 1 by omega]
        have h2K_term : vMatrixExp I J ((τ₀ * liftPerm σ') col2K) col2K =
            Finsupp.single (J j) k := by
          have hl2K : (liftPerm σ') col2K = col2K := by
            dsimp only [liftPerm]
            rw [Equiv.Perm.extendDomainHom_apply, Equiv.Perm.extendDomain_apply_not_subtype]
            simp [Scols]
          simp [Equiv.Perm.mul_apply, hl2K, hτ₀_2K, vMatrixExp, col2K,
            show 2 * k ≠ 0 by omega, show ¬ (2 * k < k + 1) by omega,
            show 2 * k - (k + 1) + 1 = k by omega]
        have hrest_eq : ∑ c ∈ (Finset.univ.erase colK).erase col2K,
            vMatrixExp I J ((τ₀ * liftPerm σ') c) c =
            ∑ c' : Fin (2 * k - 1), vMatrixExp I' J' (σ' c') c' := by
          change ∑ c ∈ Scols, vMatrixExp I J ((τ₀ * liftPerm σ') c) c = _
          rw [← Finset.sum_coe_sort Scols]
          rw [← Equiv.sum_comp eCols]
          refine Finset.sum_congr rfl fun c' _ ↦ ?_
          have hmem := hcolEmb_mem c'
          have hc'_mem : colEmb c' ∈ (Scols : Set (Fin (2 * (k + 1) - 1))) := by
            simp [Scols, hmem.1, hmem.2]
          have hl : (liftPerm σ') (colEmb c') = colEmb (σ' c') := by
            change (liftPerm σ') (eColsSet c').1 = (eColsSet (σ' c')).1
            dsimp only [liftPerm]
            rw [Equiv.Perm.extendDomainHom_apply, Equiv.Perm.extendDomain_apply_image]
          rw [Equiv.Perm.mul_apply]
          change vMatrixExp I J (τ₀ ((liftPerm σ') (colEmb c'))) (colEmb c') = _
          rw [hl, hτ₀_emb, hvMat_sub]
        rw [hK_term, h2K_term, hrest_eq]
        abel
      have h_filter_bij :
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * (k + 1) - 1)) ↦
            (∑ c, vMatrixExp I J (σ c) c) = μ)) =
          (Finset.univ.filter (fun σ' : Equiv.Perm (Fin (2 * k - 1)) ↦
            (∑ c', vMatrixExp I' J' (σ' c') c') = μ')).image
              (fun σ' ↦ τ₀ * liftPerm σ') := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hσ
          obtain ⟨hσK, hσ2K⟩ := hforced σ hσ
          let π := τ₀⁻¹ * σ
          have hπK : π colK = colK := by simp [π, hσK, ← hτ₀_K]
          have hπ2K : π col2K = col2K := by simp [π, hσ2K, ← hτ₀_2K]
          have hπ_mem : ∀ c ∈ (Scols : Set (Fin (2 * (k + 1) - 1))),
              π c ∈ (Scols : Set (Fin (2 * (k + 1) - 1))) := by
            intro c hc
            simp only [SetLike.mem_coe, Scols, Finset.mem_erase, Finset.mem_univ, and_true] at hc ⊢
            exact ⟨fun h ↦ hc.1 (π.injective (h.trans hπ2K.symm)),
              fun h ↦ hc.2 (π.injective (h.trans hπK.symm))⟩
          let σ'_fun : Fin (2 * k - 1) → Fin (2 * k - 1) := fun c ↦
            (eColsSet.symm ⟨π (eColsSet c).1, hπ_mem _ (eColsSet c).2⟩)
          have hσ'_inj : Function.Injective σ'_fun := by
            intro a b hab
            have := congrArg (fun x ↦ (eColsSet x).1) hab
            dsimp [σ'_fun] at this
            simp only [Equiv.apply_symm_apply] at this
            exact eColsSet.injective (Subtype.ext (π.injective this))
          let σ' : Equiv.Perm (Fin (2 * k - 1)) :=
            Equiv.ofBijective σ'_fun
              ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσ'_inj, rfl⟩)
          have hlift : τ₀ * liftPerm σ' = σ := by
            rw [← eq_inv_mul_iff_mul_eq]
            refine Equiv.Perm.ext fun c ↦ ?_
            change (liftPerm σ') c = π c
            by_cases hcK : c = colK
            · subst hcK
              dsimp only [liftPerm]
              rw [Equiv.Perm.extendDomainHom_apply, Equiv.Perm.extendDomain_apply_not_subtype]
              · exact hπK.symm
              · simp [Scols]
            · by_cases hc2K : c = col2K
              · subst hc2K
                dsimp only [liftPerm]
                rw [Equiv.Perm.extendDomainHom_apply, Equiv.Perm.extendDomain_apply_not_subtype]
                · exact hπ2K.symm
                · simp [Scols]
              · have hc_mem : c ∈ (Scols : Set (Fin (2 * (k + 1) - 1))) := by
                  simp [Scols, hcK, hc2K]
                dsimp only [liftPerm]
                rw [Equiv.Perm.extendDomainHom_apply,
                  Equiv.Perm.extendDomain_apply_subtype _ _ hc_mem]
                change (eColsSet (σ' (eColsSet.symm ⟨c, hc_mem⟩))).1 = π c
                dsimp [σ']
                simp [σ'_fun]
          refine ⟨σ', ?_, hlift⟩
          rw [← hlift, hsum_eq σ'] at hσ
          exact add_right_cancel (add_right_cancel hσ)
        · rintro ⟨σ', hσ', rfl⟩
          rw [hsum_eq σ', hσ']
      refine ⟨?_, ?_⟩
      · obtain ⟨σ', hσ'_eq, hσ'_uniq⟩ := hμ'_uniq
        refine ⟨τ₀ * liftPerm σ', ?_, fun σ hσ ↦ ?_⟩
        · dsimp only; rw [hsum_eq σ', hσ'_eq]
        · have hmem : σ ∈ (Finset.univ.filter (fun σ' : Equiv.Perm (Fin (2 * k - 1)) ↦
              (∑ c', vMatrixExp I' J' (σ' c') c') = μ')).image (fun σ' ↦ τ₀ * liftPerm σ') := by
            rw [← h_filter_bij]
            simpa using hσ
          obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_image.mp hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ₁
          rw [hσ'_uniq σ₁ hσ₁]
      · rw [det_vMatrix_X_coeff, h_filter_bij, Finset.sum_image]
        · have hsign_eq : ∀ σ' : Equiv.Perm (Fin (2 * k - 1)),
              ((Equiv.Perm.sign (τ₀ * liftPerm σ') : ℤˣ) : ℤ) =
                ((Equiv.Perm.sign τ₀ : ℤˣ) : ℤ) * ((Equiv.Perm.sign σ' : ℤˣ) : ℤ) := by
            intro σ'
            rw [map_mul, Units.val_mul]
            dsimp only [liftPerm]
            rw [Equiv.Perm.extendDomainHom_apply, Equiv.Perm.sign_extendDomain]
          simp_rw [hsign_eq, ← Finset.mul_sum]
          rw [← det_vMatrix_X_coeff I' J' μ']
          rcases hμ'_coeff with h1 | hm1 <;>
            rcases Int.units_eq_one_or (Equiv.Perm.sign τ₀) with ht | ht
          · left; simp [h1, ht]
          · right; simp [h1, ht]
          · right; simp [hm1, ht]
          · left; simp [hm1, ht]
        · intro a _ b _ hab
          have h' := mul_left_cancel hab
          ext c
          have hc := Equiv.Perm.congr_fun h' (eColsSet c).1
          dsimp only [liftPerm] at hc
          rw [Equiv.Perm.extendDomainHom_apply, Equiv.Perm.extendDomainHom_apply,
            Equiv.Perm.extendDomain_apply_image, Equiv.Perm.extendDomain_apply_image] at hc
          exact congrArg Fin.val (eColsSet.injective (Subtype.ext hc))

end Papers.arxiv_2412_17003
