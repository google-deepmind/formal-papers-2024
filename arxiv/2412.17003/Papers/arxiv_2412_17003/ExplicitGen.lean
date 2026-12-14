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

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.NumberTheory.Bertrand
public import Papers.arxiv_2412_17003.CodingAndAnonymity
public import Papers.arxiv_2412_17003.MasonStothers
public import Papers.arxiv_2412_17003.MinimalSubpairsAndDet
public import Papers.arxiv_2412_17003.RobustnessAndMain
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic.Ring

/-!
# Explicit Construction for General Dimension `k` (Section 5.2)

This module formalizes Section 5.2 of Con (arXiv:2412.17003v3):
- `explicitAlphaGen`: Construction 5.4 (`cnst:abc-rs`, from [Con23, Construction 27]) setting
  `α_i = (γ - (i + 1))^ℓ` where `ℓ = ((2k)!)^2`, `p > k^2 * ℓ`, and `[𝔽_p(γ) : 𝔽_p] = k^2 * ℓ`.
- `prop_con23_28`: Formalization of the `[Con23, Prop. 28]` determinant non-vanishing argument
  using `prop_formal_det_1` and `thm_abc_poly` (`MasonStothers.lean`).
- `thm_cnst_k_gen`: Theorem 5.3 / Proposition 5.6 (`thm:cnst-k-gen`) constructing the field
  `E = GaloisField p (k^2 * ℓ)` of size `q = n^{O(k^2 ((2k)!)^2)}` (via Bertrand's postulate)
  and primitive generator `γ`, and proving `(n - (2k - 1))`-robustness.
- `cor_cnst_k_gen`: Corollary 2.3 (`cor:cnst-k-gen`) giving an explicit deterministic fully
  anonymous `(k - 1, 2k - 1, n)` ramp secret-sharing scheme.
-/

namespace Papers.arxiv_2412_17003

open Polynomial
open scoped Matrix

public section

/-- `ℓ(k) = ((2k)!)^2` as in Construction 5.4 (`cnst:abc-rs`). -/
@[expose] def cnstEll (k : ℕ) : ℕ := (Nat.factorial (2 * k)) ^ 2

private lemma cnstEll_pos (k : ℕ) : 0 < cnstEll k :=
  pow_pos (Nat.factorial_pos _) 2

/-- Explicit evaluation vector `α_i = (γ - (i + 1))^ℓ` from Construction 5.4 (`cnst:abc-rs`),
using `[𝔽_p(γ) : 𝔽_p] = k^2 * ℓ > ℓ` to certify injectivity on `Fin n` (`n ≤ p`). -/
@[expose] def explicitAlphaGen {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Algebra (ZMod p) E]
    {k n : ℕ} (hn_le : n ≤ p) (γ : E)
    (hγ_deg : ∀ P : Polynomial (ZMod p), P ≠ 0 → P.natDegree < cnstEll k →
      Polynomial.aeval γ P ≠ 0) : Fin n ↪ E where
  toFun i := (γ - algebraMap (ZMod p) E ((i.val + 1 : ℕ) : ZMod p)) ^ cnstEll k
  inj' i j hij := by
    by_contra hne
    let ci : ZMod p := ((i.val + 1 : ℕ) : ZMod p)
    let cj : ZMod p := ((j.val + 1 : ℕ) : ZMod p)
    have hcij : ci ≠ cj := by
      intro heq
      have hdvd : (p : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [ci, cj] using sub_eq_zero.mpr heq
      have hdiff_lt : Int.natAbs (((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) < p := by
        omega
      have h0 : ((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ) = 0 :=
        Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa using hdiff_lt)
      exact hne (Fin.ext (by omega))
    let P : Polynomial (ZMod p) := (X - C ci) ^ cnstEll k - (X - C cj) ^ cnstEll k
    have hP_eval : Polynomial.aeval γ P = 0 := by
      simp only [P, map_sub, map_pow, aeval_X, aeval_C]
      exact sub_eq_zero.mpr hij
    have hP_ne : P ≠ 0 := by
      intro h0
      have hev := congrArg (fun Q ↦ Q.eval ci) h0
      simp only [P, eval_sub, eval_pow, eval_X, eval_C, sub_self, eval_zero] at hev
      have hell : cnstEll k ≠ 0 := (cnstEll_pos k).ne'
      have hpow0 : (ci - cj) ^ cnstEll k = 0 := by
        have : 0 - (ci - cj) ^ cnstEll k = 0 := by simpa [hell] using hev
        rw [zero_sub, neg_eq_zero] at this
        exact this
      have hne0' : ci - cj ≠ 0 := sub_ne_zero.mpr hcij
      have hpow_ne : ∀ m : ℕ, (ci - cj) ^ m ≠ 0 := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ]; exact mul_ne_zero ih hne0'
      exact hpow_ne (cnstEll k) hpow0
    have hP_deg : P.natDegree < cnstEll k := by
      have hm1 : ((X - C ci) ^ cnstEll k).Monic := (monic_X_sub_C ci).pow _
      have hm2 : ((X - C cj) ^ cnstEll k).Monic := (monic_X_sub_C cj).pow _
      have hd1 : ((X - C ci) ^ cnstEll k).natDegree = cnstEll k := by
        rw [(monic_X_sub_C ci).natDegree_pow, natDegree_X_sub_C, mul_one]
      have hd2 : ((X - C cj) ^ cnstEll k).natDegree = cnstEll k := by
        rw [(monic_X_sub_C cj).natDegree_pow, natDegree_X_sub_C, mul_one]
      by_contra hge
      push Not at hge
      have hlc_nz : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP_ne
      rcases eq_or_lt_of_le hge with heq | hgt
      · have h1c : ((X - C ci) ^ cnstEll k).coeff (cnstEll k) = 1 := by
          nth_rw 2 [← hd1]
          exact hm1.leadingCoeff
        have h2c : ((X - C cj) ^ cnstEll k).coeff (cnstEll k) = 1 := by
          nth_rw 2 [← hd2]
          exact hm2.leadingCoeff
        apply hlc_nz
        rw [← heq]
        simp only [P, coeff_sub, h1c, h2c, sub_self]
      · apply hlc_nz
        simp only [P, coeff_sub]
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_eq_of_lt hd1 hgt),
          coeff_eq_zero_of_natDegree_lt (lt_of_eq_of_lt hd2 hgt), sub_self]
    exact hγ_deg P hP_ne hP_deg hP_eval

end

/-! ### Determinant Non-Vanishing (`[Con23, Prop. 28]`) -/

private lemma finsupp_finset_sum_apply {α M ι : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [hx]

private lemma vMatrix_map_eq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (α : Fin n → R) (k : ℕ) (I J : DistinctSeq n (2 * k - 1)) :
    RingHom.mapMatrix f (vMatrix α k I J) = vMatrix (fun i ↦ f (α i)) k I J := by
  ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  unfold vMatrix
  split_ifs <;> simp

private lemma gcd_finset_rootMultiplicity_dvd {β : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset β) (W : β → Polynomial (ZMod p)) (α : AlgebraicClosure (ZMod p))
    (hs_ne : s.Nonempty) (hW_ne : ∀ b ∈ s, W b ≠ 0)
    (hW_mult : ∀ b ∈ s,
      p ∣ ((W b).map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).rootMultiplicity α) :
    p ∣ ((s.gcd W).map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).rootMultiplicity α := by
  classical
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have hgcd_two : ∀ a b : Polynomial (ZMod p), a ≠ 0 → b ≠ 0 →
      p ∣ (a.map ι).rootMultiplicity α → p ∣ (b.map ι).rootMultiplicity α →
      p ∣ ((gcd a b).map ι).rootMultiplicity α := by
    intro a b ha hb hpa hpb
    have hgab_ne : (gcd a b).map ι ≠ 0 := by
      apply Polynomial.map_ne_zero
      intro h0
      exact ha (zero_dvd_iff.mp (h0 ▸ gcd_dvd_left a b))
    have ha_ne : a.map ι ≠ 0 := Polynomial.map_ne_zero ha
    have hb_ne : b.map ι ≠ 0 := Polynomial.map_ne_zero hb
    let m_min := min ((a.map ι).rootMultiplicity α) ((b.map ι).rootMultiplicity α)
    have hmin_le : m_min ≤ ((gcd a b).map ι).rootMultiplicity α := by
      have hle_gcd : m_min ≤ ((EuclideanDomain.gcd a b).map ι).rootMultiplicity α := by
        rw [le_rootMultiplicity_iff (Polynomial.map_ne_zero fun h0 ↦
          ha (EuclideanDomain.gcd_eq_zero_iff.mp h0).1)]
        rw [EuclideanDomain.gcd_eq_gcd_ab, Polynomial.map_add,
          Polynomial.map_mul, Polynomial.map_mul]
        refine dvd_add ?_ ?_
        · exact dvd_mul_of_dvd_left
            ((pow_dvd_pow _ (min_le_left _ _)).trans (pow_rootMultiplicity_dvd _ _)) _
        · exact dvd_mul_of_dvd_left
            ((pow_dvd_pow _ (min_le_right _ _)).trans (pow_rootMultiplicity_dvd _ _)) _
      have hdiv_eg : EuclideanDomain.gcd a b ∣ gcd a b :=
        dvd_gcd (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
      exact hle_gcd.trans (Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd
        hgab_ne (Polynomial.map_dvd ι hdiv_eg) α)
    have hle_a : ((gcd a b).map ι).rootMultiplicity α ≤ (a.map ι).rootMultiplicity α :=
      (Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd
        ha_ne (Polynomial.map_dvd ι (gcd_dvd_left a b))) α
    have hle_b : ((gcd a b).map ι).rootMultiplicity α ≤ (b.map ι).rootMultiplicity α :=
      (Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd
        hb_ne (Polynomial.map_dvd ι (gcd_dvd_right a b))) α
    have heq_min : ((gcd a b).map ι).rootMultiplicity α = m_min :=
      le_antisymm (le_min hle_a hle_b) hmin_le
    rw [heq_min]
    rcases le_total ((a.map ι).rootMultiplicity α) ((b.map ι).rootMultiplicity α) with h | h
    · simp [m_min, min_eq_left h, hpa]
    · simp [m_min, min_eq_right h, hpb]
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs_ne)
  | insert a s ha ih =>
    by_cases hs0 : s = ∅
    · subst hs0
      have haT : a ∈ insert a ∅ := Finset.mem_singleton_self a
      obtain ⟨u, hu⟩ := associated_normalize (W a)
      have hu_unit : IsUnit ((u : Polynomial (ZMod p)).map ι) :=
        u.isUnit.map (Polynomial.mapRingHom ι)
      have hu_mult0 : ((u : Polynomial (ZMod p)).map ι).rootMultiplicity α = 0 := by
        rw [rootMultiplicity_eq_zero_iff]
        intro hroot
        exact False.elim (hu_unit.ne_zero (by
          obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp hu_unit
          rw [← hc.2, IsRoot.def, eval_C] at hroot
          rw [← hc.2, hroot, map_zero]))
      rw [show insert a (∅ : Finset β) = {a} from rfl,
        Finset.gcd_singleton, ← hu, Polynomial.map_mul,
        rootMultiplicity_mul (mul_ne_zero (Polynomial.map_ne_zero (hW_ne a haT))
          hu_unit.ne_zero),
        hu_mult0, add_zero]
      exact hW_mult a haT
    · have hs_ne' : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
      have haT : a ∈ insert a s := Finset.mem_insert_self a s
      have ih' := ih hs_ne' (fun b hb ↦ hW_ne b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hW_mult b (Finset.mem_insert_of_mem hb))
      have hgcd_ne : s.gcd W ≠ 0 := by
        intro h0
        obtain ⟨b, hb⟩ := hs_ne'
        exact hW_ne b (Finset.mem_insert_of_mem hb) (zero_dvd_iff.mp (h0 ▸ Finset.gcd_dvd hb))
      rw [Finset.gcd_insert]
      exact hgcd_two (W a) (s.gcd W) (hW_ne a haT) hgcd_ne (hW_mult a haT) ih'

private lemma rootMultiplicity_pow_eq {K : Type*} [Field K] (α : K) (P : Polynomial K)
    (hP : P ≠ 0) (k : ℕ) :
    (P ^ k).rootMultiplicity α = k * P.rootMultiplicity α := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hP) hP), ih,
      add_mul, one_mul]

private lemma rootMultiplicity_neg_eq {K : Type*} [Field K] (α : K) (P : Polynomial K) :
    (-P).rootMultiplicity α = P.rootMultiplicity α := by
  by_cases hP : P = 0
  · simp [hP]
  · rw [neg_eq_neg_one_mul, rootMultiplicity_mul (mul_ne_zero (by norm_num) hP)]
    have h1 : (-1 : Polynomial K) = C (-1) := by simp
    rw [h1, rootMultiplicity_C, zero_add]

private lemma two_mul_sum_range (k : ℕ) : 2 * ∑ j ∈ Finset.range k, j = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases k with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring

private lemma zmod_succ_inj {p n : ℕ} (hn_le : n ≤ p) {x y : Fin n}
    (h : ((x.val + 1 : ℕ) : ZMod p) = ((y.val + 1 : ℕ) : ZMod p)) : x = y := by
  have hlt_x : x.val + 1 ≤ p := by omega
  have hlt_y : y.val + 1 ≤ p := by omega
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  rcases eq_or_lt_of_le hlt_x with hx | hx <;> rcases eq_or_lt_of_le hlt_y with hy | hy
  · exact Fin.ext (by omega)
  · rw [hx, Nat.mod_self, Nat.mod_eq_of_lt hy] at hval; omega
  · rw [hy, Nat.mod_self, Nat.mod_eq_of_lt hx] at hval; omega
  · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hval; exact Fin.ext (by omega)

private lemma prop_con23_28 {k n p : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (_hn : 2 * k - 1 ≤ n)
    (hn_le : n ≤ p) (hp_gt : k ^ 2 * cnstEll k < p)
    {E : Type*} [Field E] [Algebra (ZMod p) E] (γ : E)
    (hγ_deg_full : ∀ P : Polynomial (ZMod p), P ≠ 0 → P.natDegree < k ^ 2 * cnstEll k →
      Polynomial.aeval γ P ≠ 0)
    (hγ_deg : ∀ P : Polynomial (ZMod p), P ≠ 0 → P.natDegree < cnstEll k →
      Polynomial.aeval γ P ≠ 0)
    (I J : DistinctSeq n (2 * k - 1)) (hmin : (minEqualSubpairs I J).card ≤ k) :
    (vMatrix (explicitAlphaGen hn_le γ hγ_deg) k I J).det ≠ 0 := by
  classical
  let αPoly : Fin n → Polynomial (ZMod p) :=
    fun i ↦ (X - C ((i.val + 1 : ℕ) : ZMod p)) ^ cnstEll k
  let Q : Polynomial (ZMod p) := (vMatrix αPoly k I J).det
  have hQ_eval : Polynomial.aeval γ Q = (vMatrix (explicitAlphaGen hn_le γ hγ_deg) k I J).det := by
    have hmat : RingHom.mapMatrix (Polynomial.aeval γ).toRingHom (vMatrix αPoly k I J) =
        vMatrix (explicitAlphaGen hn_le γ hγ_deg) k I J := by
      rw [vMatrix_map_eq]
      congr 1
      ext i
      simp [αPoly, explicitAlphaGen]
    exact (RingHom.map_det (Polynomial.aeval γ).toRingHom (vMatrix αPoly k I J)).trans
      (congrArg Matrix.det hmat)
  have hcol_sum : ∑ c : Fin (2 * k - 1),
      (if c.val = 0 then 0 else if c.val < k then c.val else c.val - k + 1) = k * (k - 1) := by
    have h2 : 2 * ∑ j ∈ Finset.range k, j = k * (k - 1) := two_mul_sum_range k
    have hsplit : ∑ c : Fin (2 * k - 1),
        (if c.val = 0 then 0 else if c.val < k then c.val else c.val - k + 1) =
        ∑ c : Fin (2 * k - 1), (if c.val < k then c.val else c.val - k + 1) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases h0 : c.val = 0
      · simp [h0, show 0 < k by omega]
      · simp [h0]
    rw [hsplit]
    have hfin : ∑ c : Fin (2 * k - 1), (if c.val < k then c.val else c.val - k + 1) =
        2 * ∑ j ∈ Finset.range k, j := by
      rw [Fin.sum_univ_eq_sum_range (fun c ↦ if c < k then c else c - k + 1) (2 * k - 1)]
      have heq_range : ∑ c ∈ Finset.range (2 * k - 1), (if c < k then c else c - k + 1) =
          (∑ c ∈ Finset.range k, c) + ∑ c ∈ Finset.Ico k (2 * k - 1), (c - k + 1) := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : k ≤ 2 * k - 1)]
        congr 1
        · refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [Finset.mem_range] at hc
          simp [hc]
        · refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [Finset.mem_Ico] at hc
          have hnot : ¬ c < k := by omega
          simp [hnot]
      have hico : ∑ c ∈ Finset.Ico k (2 * k - 1), (c - k + 1) = ∑ j ∈ Finset.range k, j := by
        rw [Finset.sum_Ico_eq_sum_range]
        have heq_sub : 2 * k - 1 - k = k - 1 := by omega
        rw [heq_sub]
        have hsum_shift : ∑ x ∈ Finset.range (k - 1), (k + x - k + 1) =
            ∑ x ∈ Finset.range (k - 1), (x + 1) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          omega
        rw [hsum_shift]
        have hrange_k : ∑ j ∈ Finset.range k, j = ∑ x ∈ Finset.range (k - 1), (x + 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          rw [Finset.sum_range_succ']
          simp
        exact hrange_k.symm
      rw [heq_range, hico, two_mul]
    rw [hfin, h2]
  have hQ_deg : Q.natDegree < k ^ 2 * cnstEll k := by
    have hdeg_le : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (2 * k - 1)))),
        (((Equiv.Perm.sign σ : ℤ) : Polynomial (ZMod p)) *
          ∏ r : Fin (2 * k - 1), vMatrix αPoly k I J (σ r) r).natDegree ≤
          k * (k - 1) * cnstEll k := by
      intro σ _
      have hsmul : (((Equiv.Perm.sign σ : ℤ) : Polynomial (ZMod p)) *
            ∏ r : Fin (2 * k - 1), vMatrix αPoly k I J (σ r) r).natDegree ≤
          (∏ r : Fin (2 * k - 1), vMatrix αPoly k I J (σ r) r).natDegree := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      refine hsmul.trans ((natDegree_prod_le _ _).trans ?_)
      have hfac : ∀ r : Fin (2 * k - 1),
          (vMatrix αPoly k I J (σ r) r).natDegree ≤
            (if r.val = 0 then 0 else if r.val < k then r.val else r.val - k + 1) * cnstEll k := by
        intro r
        simp only [vMatrix]
        split_ifs with h0 hlt
        · simp
        · have hdeg1 : (αPoly (I (σ r))).natDegree = cnstEll k := by
            rw [natDegree_pow, natDegree_X_sub_C, mul_one]
          exact (natDegree_pow_le).trans (by rw [hdeg1])
        · have hdeg1 : (αPoly (J (σ r))).natDegree = cnstEll k := by
            rw [natDegree_pow, natDegree_X_sub_C, mul_one]
          exact (natDegree_pow_le).trans (by rw [hdeg1])
      refine (Finset.sum_le_sum fun r _ ↦ hfac r).trans ?_
      rw [← Finset.sum_mul, hcol_sum]
    have hQ_le : Q.natDegree ≤ k * (k - 1) * cnstEll k := by
      have hQ_eq : Q = ∑ σ : Equiv.Perm (Fin (2 * k - 1)),
          ((Equiv.Perm.sign σ : ℤ) : Polynomial (ZMod p)) *
            ∏ r : Fin (2 * k - 1), vMatrix αPoly k I J (σ r) r := by
        change (vMatrix αPoly k I J).det = _
        rw [Matrix.det_apply']
      rw [hQ_eq]
      exact natDegree_sum_le_of_forall_le _ _ hdeg_le
    have hk_lt : k * (k - 1) < k ^ 2 := by
      have h1 : k * (k - 1) = k * k - k := by rw [Nat.mul_sub_left_distrib, mul_one]
      have h2 : k ≤ k * k := Nat.le_mul_self k
      rw [sq]
      omega
    exact hQ_le.trans_lt (Nat.mul_lt_mul_of_pos_right hk_lt (cnstEll_pos k))
  rw [← hQ_eval]
  refine hγ_deg_full Q ?_ hQ_deg
  intro hQ0
  -- Formal determinant over `ZMod p`
  let P_int : MvPolynomial (Fin n) ℤ :=
    (vMatrix (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ) k I J).det
  obtain ⟨μ₀, hμ₀_supp, _, hμ₀_coeff⟩ := prop_formal_det_1 (by omega : 1 ≤ k) I J hmin
  let P : MvPolynomial (Fin n) (ZMod p) := MvPolynomial.map (Int.castRingHom (ZMod p)) P_int
  have hP_det : P =
      (vMatrix (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod p)) k I J).det := by
    have hmat : RingHom.mapMatrix (MvPolynomial.map (Int.castRingHom (ZMod p)))
        (vMatrix (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ) k I J) =
        vMatrix (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod p)) k I J := by
      rw [vMatrix_map_eq]
      congr 1
      ext i
      simp
    exact (RingHom.map_det (MvPolynomial.map (Int.castRingHom (ZMod p)))
      (vMatrix (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ) k I J)).trans
      (congrArg Matrix.det hmat)
  have hμ₀_mem : μ₀ ∈ P.support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    rcases hμ₀_coeff with h1 | h1
    · rw [h1]; simp
    · rw [h1]; simp
  -- Support properties of `P`
  let monσ : Equiv.Perm (Fin (2 * k - 1)) → (Fin n →₀ ℕ) := fun σ ↦
    ∑ c : Fin (2 * k - 1),
      if c.val = 0 then 0
      else if c.val < k then Finsupp.single (I (σ c)) c.val
      else Finsupp.single (J (σ c)) (c.val - k + 1)
  have hP_eq_sum : P = ∑ σ : Equiv.Perm (Fin (2 * k - 1)),
      MvPolynomial.monomial (monσ σ) ((Equiv.Perm.sign σ : ℤ) : ZMod p) := by
    rw [hP_det, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hprod_mon : ∏ c : Fin (2 * k - 1),
        vMatrix (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod p)) k I J (σ c) c =
        MvPolynomial.monomial (monσ σ) 1 := by
      have hfac : ∀ c : Fin (2 * k - 1),
          vMatrix (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod p)) k I J (σ c) c =
            MvPolynomial.monomial (if c.val = 0 then 0
              else if c.val < k then Finsupp.single (I (σ c)) c.val
              else Finsupp.single (J (σ c)) (c.val - k + 1)) 1 := by
        intro c
        simp only [vMatrix]
        split_ifs with h0 hlt
        · simp [MvPolynomial.monomial_zero']
        · simp [MvPolynomial.X_pow_eq_monomial]
        · simp [MvPolynomial.X_pow_eq_monomial]
      simp_rw [hfac]
      have hprod_mon_eq : ∀ s : Finset (Fin (2 * k - 1)),
          ∀ g : Fin (2 * k - 1) → (Fin n →₀ ℕ),
          ∏ c ∈ s, MvPolynomial.monomial (g c) (1 : ZMod p) =
            MvPolynomial.monomial (∑ c ∈ s, g c) 1 := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
            MvPolynomial.monomial_mul_monomial, mul_one]
      exact hprod_mon_eq Finset.univ _
    rw [hprod_mon]
    have hcast : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) (ZMod p)) =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ZMod p) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    rw [hcast, MvPolynomial.C_mul_monomial, mul_one]
  have hsupp_sub : P.support ⊆ Finset.univ.image monσ := by
    intro μ hμ
    rw [MvPolynomial.mem_support_iff, hP_eq_sum] at hμ
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hμ
    by_contra hnot
    apply hμ
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hne : monσ σ ≠ μ := fun heq ↦ hnot (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, heq⟩)
    simp [hne]
  have hsupp_card : P.support.card ≤ Nat.factorial (2 * k - 1) := by
    refine (Finset.card_le_card hsupp_sub).trans ?_
    exact (Finset.card_image_le).trans (by simp [Fintype.card_perm])
  have hsupp_range : ∀ μ ∈ P.support, ∀ x : Fin n, μ x ≠ 0 → x ∈ Set.range I ∪ Set.range J := by
    intro μ hμ x hx
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp (hsupp_sub hμ)
    simp only [monσ] at hx
    rw [finsupp_finset_sum_apply] at hx
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    split_ifs at hc with h0 hlt
    · simp at hc
    · left
      by_contra hnot
      have hne : I (σ c) ≠ x := fun heq ↦ hnot ⟨σ c, heq⟩
      simp only [Finsupp.single_apply] at hc
      split_ifs at hc <;> contradiction
    · right
      by_contra hnot
      have hne : J (σ c) ≠ x := fun heq ↦ hnot ⟨σ c, heq⟩
      simp only [Finsupp.single_apply] at hc
      split_ifs at hc <;> contradiction
  have hsupp_deg : ∀ μ ∈ P.support, ∑ x : Fin n, μ x = k * (k - 1) := by
    intro μ hμ
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp (hsupp_sub hμ)
    simp only [monσ]
    simp_rw [finsupp_finset_sum_apply]
    rw [Finset.sum_comm]
    calc ∑ c : Fin (2 * k - 1), ∑ x : Fin n,
          (if c.val = 0 then 0 else if c.val < k then Finsupp.single (I (σ c)) c.val
           else Finsupp.single (J (σ c)) (c.val - k + 1)) x
        = ∑ c : Fin (2 * k - 1),
          (if c.val = 0 then 0 else if c.val < k then c.val else c.val - k + 1) := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            split_ifs with h0 hlt
            · simp
            · simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            · simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = k * (k - 1) := hcol_sum
  have hQ_sum : ∑ μ ∈ P.support,
      C (P.coeff μ) * ∏ x : Fin n, (X - C ((x.val + 1 : ℕ) : ZMod p)) ^ (cnstEll k * μ x) = 0 := by
    have hPQ : Q = MvPolynomial.eval₂ Polynomial.C αPoly P := by
      have hmat : RingHom.mapMatrix (MvPolynomial.eval₂Hom Polynomial.C αPoly)
          (vMatrix (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod p)) k I J) =
          vMatrix αPoly k I J := by
        rw [vMatrix_map_eq]
        congr 1
        ext i
        simp
      have hd := congrArg Matrix.det hmat
      rw [← RingHom.map_det, ← hP_det] at hd
      exact hd.symm
    rw [← hQ0, hPQ, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    dsimp only [αPoly]
    rw [← pow_mul]
  let Z : (Fin n →₀ ℕ) → Polynomial (ZMod p) := fun μ ↦
    C (P.coeff μ) * ∏ x : Fin n, (X - C ((x.val + 1 : ℕ) : ZMod p)) ^ (cnstEll k * μ x)
  have hZ_ne : ∀ μ ∈ P.support, Z μ ≠ 0 := by
    intro μ hμ
    refine mul_ne_zero (C_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hμ)) ?_
    exact Finset.prod_ne_zero_iff.mpr fun x _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)
  let Pred : Finset (Fin n →₀ ℕ) → Prop := fun T ↦
    T ⊆ P.support ∧ T.Nonempty ∧
      ∃ f : (Fin n →₀ ℕ) → Polynomial (ZMod p),
        (∃ μ ∈ T, f μ ≠ 0) ∧ ∑ μ ∈ T, (f μ).comp (X ^ p) * Z μ = 0
  have hex_card : ∃ c : ℕ, ∃ T : Finset (Fin n →₀ ℕ), T.card = c ∧ Pred T :=
    ⟨P.support.card, P.support, rfl, Finset.Subset.refl _, ⟨μ₀, hμ₀_mem⟩,
      fun _ ↦ 1, ⟨μ₀, hμ₀_mem, one_ne_zero⟩, by simpa [Z] using hQ_sum⟩
  let c_min := Nat.find hex_card
  obtain ⟨T, hT_card, hT_sub, hT_ne, f, ⟨μ_f, hμf_mem, hμf_ne⟩, hTf_sum⟩ := Nat.find_spec hex_card
  have hf_ne : ∀ μ ∈ T, f μ ≠ 0 := by
    intro μ hμ h0
    have hT' : Pred (T.erase μ) := by
      refine ⟨(Finset.erase_subset _ _).trans hT_sub, ?_, f, ?_, ?_⟩
      · by_contra h_empty
        rw [Finset.not_nonempty_iff_eq_empty] at h_empty
        have hsub : T ⊆ {μ} := fun x hx ↦ Finset.mem_singleton.mpr (by
          by_contra hne
          have : x ∈ T.erase μ := Finset.mem_erase.mpr ⟨hne, hx⟩
          rw [h_empty] at this
          exact Finset.notMem_empty _ this)
        have hT1 : T = {μ} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hμ)
        rw [hT1] at hμf_mem
        rw [Finset.mem_singleton.mp hμf_mem] at hμf_ne
        exact hμf_ne h0
      · refine ⟨μ_f, Finset.mem_erase.mpr ⟨?_, hμf_mem⟩, hμf_ne⟩
        intro heq; subst heq; exact hμf_ne h0
      · rw [← Finset.add_sum_erase T _ hμ, h0, Polynomial.zero_comp, zero_mul, zero_add] at hTf_sum
        exact hTf_sum
    have hle : c_min ≤ (T.erase μ).card := Nat.find_min' hex_card ⟨T.erase μ, rfl, hT'⟩
    have hlt : (T.erase μ).card < T.card := Finset.card_erase_lt_of_mem hμ
    omega
  let W : (Fin n →₀ ℕ) → Polynomial (ZMod p) := fun μ ↦ (f μ).comp (X ^ p) * Z μ
  have hW_ne : ∀ μ ∈ T, W μ ≠ 0 := fun μ hμ ↦
    mul_ne_zero (by rw [comp_X_pow_eq_pow]; exact pow_ne_zero p (hf_ne μ hμ))
      (hZ_ne μ (hT_sub hμ))
  let G : Polynomial (ZMod p) := T.gcd W
  have hG_ne : G ≠ 0 := by
    intro h0
    obtain ⟨μ, hμ⟩ := hT_ne
    have : W μ = 0 := zero_dvd_iff.mp (h0 ▸ Finset.gcd_dvd hμ)
    exact hW_ne μ hμ this
  let U : (Fin n →₀ ℕ) → Polynomial (ZMod p) := fun μ ↦ W μ / G
  have hGU : ∀ μ ∈ T, G * U μ = W μ := fun μ hμ ↦
    EuclideanDomain.mul_div_cancel' hG_ne (Finset.gcd_dvd hμ)
  have hU_ne : ∀ μ ∈ T, U μ ≠ 0 := fun μ hμ h0 ↦
    hW_ne μ hμ (by rw [← hGU μ hμ, h0, mul_zero])
  have hU_sum : ∑ μ ∈ T, U μ = 0 := by
    apply mul_left_cancel₀ hG_ne
    rw [Finset.mul_sum, mul_zero]
    calc ∑ μ ∈ T, G * U μ = ∑ μ ∈ T, W μ := Finset.sum_congr rfl hGU
      _ = 0 := hTf_sum
  have hU_cop : ∀ d : Polynomial (ZMod p), (∀ μ ∈ T, d ∣ U μ) → IsUnit d := by
    intro d hd
    have hdG : d * G ∣ G := by
      refine Finset.dvd_gcd fun μ hμ ↦ ?_
      rw [← hGU μ hμ, mul_comm G (U μ)]
      exact mul_dvd_mul_right (hd μ hμ) G
    rcases hdG with ⟨q, hq⟩
    have hdq : d * q = 1 := by
      apply mul_left_cancel₀ hG_ne
      calc G * (d * q) = d * G * q := by ring
        _ = G := hq.symm
        _ = G * 1 := (mul_one G).symm
    exact isUnit_iff_exists_inv.mpr ⟨q, hdq⟩
  -- Key root multiplicity difference property for distinct `μ₁, μ₂ ∈ T`
  let K := AlgebraicClosure (ZMod p)
  let ι := algebraMap (ZMod p) K
  have hdiff_mult : ∀ μ₁ ∈ T, ∀ μ₂ ∈ T, μ₁ ≠ μ₂ →
      ∃ x : Fin n, x ∈ Set.range I ∪ Set.range J ∧
        cnstEll k ≤
          Int.natAbs ((((U μ₁).map ι).rootMultiplicity (ι ((x.val + 1 : ℕ) : ZMod p)) : ℤ) -
            (((U μ₂).map ι).rootMultiplicity (ι ((x.val + 1 : ℕ) : ZMod p)) : ℤ)) := by
    intro μ₁ hμ₁ μ₂ hμ₂ hne
    have hex_x : ∃ x : Fin n, μ₁ x ≠ μ₂ x := by
      by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
    obtain ⟨x, hx⟩ := hex_x
    have hx_range : x ∈ Set.range I ∪ Set.range J := by
      by_cases h1 : μ₁ x = 0
      · exact hsupp_range μ₂ (hT_sub hμ₂) x (by omega)
      · exact hsupp_range μ₁ (hT_sub hμ₁) x h1
    refine ⟨x, hx_range, ?_⟩
    let α : K := ι ((x.val + 1 : ℕ) : ZMod p)
    have hGU1 : (G.map ι) * ((U μ₁).map ι) = ((f μ₁).map ι) ^ p * ((Z μ₁).map ι) := by
      have h1 := congrArg (Polynomial.map ι) (hGU μ₁ hμ₁)
      simpa [W, comp_X_pow_eq_pow] using h1
    have hGU2 : (G.map ι) * ((U μ₂).map ι) = ((f μ₂).map ι) ^ p * ((Z μ₂).map ι) := by
      have h2 := congrArg (Polynomial.map ι) (hGU μ₂ hμ₂)
      simpa [W, comp_X_pow_eq_pow] using h2
    have hZ_mult : ∀ μ ∈ T, ((Z μ).map ι).rootMultiplicity α = cnstEll k * μ x := by
      intro μ hμ
      have hZμ_ne : (Z μ).map ι ≠ 0 := Polynomial.map_ne_zero (hZ_ne μ (hT_sub hμ))
      have hZ_map : (Z μ).map ι = C (ι (P.coeff μ)) *
          ∏ y : Fin n, (X - C (ι ((y.val + 1 : ℕ) : ZMod p))) ^ (cnstEll k * μ y) := by
        simp [Z, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow]
      rw [hZ_map, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr (by
        intro h0
        exact MvPolynomial.mem_support_iff.mp (hT_sub hμ)
          ((RingHom.injective ι).eq_iff.mp (by simpa using h0))))
        (Finset.prod_ne_zero_iff.mpr fun y _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)))]
      have hC0 : (C (ι (P.coeff μ))).rootMultiplicity α = 0 := by
        rw [rootMultiplicity_C]
      rw [hC0, zero_add]
      have hprod_mult : (∏ y : Fin n, (X - C (ι ((y.val + 1 : ℕ) : ZMod p))) ^
            (cnstEll k * μ y)).rootMultiplicity α =
          ∑ y : Fin n, ((X - C (ι ((y.val + 1 : ℕ) : ZMod p))) ^
            (cnstEll k * μ y)).rootMultiplicity α := by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
          rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
            (Finset.prod_ne_zero_iff.mpr fun y _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _))), ih]
      rw [hprod_mult, Finset.sum_eq_single x]
      · dsimp only [α]
        rw [rootMultiplicity_pow_eq _ _ (X_sub_C_ne_zero _), rootMultiplicity_X_sub_C]
        simp
      · intro y _ hyx
        have hne_α : ι ((y.val + 1 : ℕ) : ZMod p) ≠ α := by
          intro heq
          exact hyx (zmod_succ_inj hn_le ((RingHom.injective ι) heq))
        rw [rootMultiplicity_eq_zero_iff]
        intro hroot
        rw [IsRoot, eval_pow, eval_sub, eval_X, eval_C] at hroot
        have h0 := eq_zero_of_pow_eq_zero hroot
        exact False.elim (hne_α (sub_eq_zero.mp h0).symm)
      · intro hnot; exact absurd (Finset.mem_univ x) hnot
    have hGK_ne : G.map ι ≠ 0 := Polynomial.map_ne_zero hG_ne
    have hU1K_ne : (U μ₁).map ι ≠ 0 := Polynomial.map_ne_zero (hU_ne μ₁ hμ₁)
    have hU2K_ne : (U μ₂).map ι ≠ 0 := Polynomial.map_ne_zero (hU_ne μ₂ hμ₂)
    have hf1K_ne : (f μ₁).map ι ≠ 0 := Polynomial.map_ne_zero (hf_ne μ₁ hμ₁)
    have hf2K_ne : (f μ₂).map ι ≠ 0 := Polynomial.map_ne_zero (hf_ne μ₂ hμ₂)
    have hZ1K_ne : (Z μ₁).map ι ≠ 0 := Polynomial.map_ne_zero (hZ_ne μ₁ (hT_sub hμ₁))
    have hZ2K_ne : (Z μ₂).map ι ≠ 0 := Polynomial.map_ne_zero (hZ_ne μ₂ (hT_sub hμ₂))
    have hm1 : (G.map ι).rootMultiplicity α + ((U μ₁).map ι).rootMultiplicity α =
        p * ((f μ₁).map ι).rootMultiplicity α + cnstEll k * μ₁ x := by
      have := congrArg (fun Q ↦ Q.rootMultiplicity α) hGU1
      rw [rootMultiplicity_mul (mul_ne_zero hGK_ne hU1K_ne),
        rootMultiplicity_mul (mul_ne_zero (pow_ne_zero p hf1K_ne) hZ1K_ne),
        rootMultiplicity_pow_eq _ _ hf1K_ne, hZ_mult μ₁ hμ₁] at this
      exact this
    have hm2 : (G.map ι).rootMultiplicity α + ((U μ₂).map ι).rootMultiplicity α =
        p * ((f μ₂).map ι).rootMultiplicity α + cnstEll k * μ₂ x := by
      have := congrArg (fun Q ↦ Q.rootMultiplicity α) hGU2
      rw [rootMultiplicity_mul (mul_ne_zero hGK_ne hU2K_ne),
        rootMultiplicity_mul (mul_ne_zero (pow_ne_zero p hf2K_ne) hZ2K_ne),
        rootMultiplicity_pow_eq _ _ hf2K_ne, hZ_mult μ₂ hμ₂] at this
      exact this
    have hdeg1 : μ₁ x ≤ k * (k - 1) := by
      calc μ₁ x ≤ ∑ y : Fin n, μ₁ y :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
        _ = k * (k - 1) := hsupp_deg μ₁ (hT_sub hμ₁)
    have hdeg2 : μ₂ x ≤ k * (k - 1) := by
      calc μ₂ x ≤ ∑ y : Fin n, μ₂ y :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
        _ = k * (k - 1) := hsupp_deg μ₂ (hT_sub hμ₂)
    have hk_lt : k * (k - 1) < k ^ 2 := by
      have : k * (k - 1) = k * k - k := by rw [Nat.mul_sub_left_distrib, mul_one]
      rw [sq]; omega
    have hbound1 : cnstEll k * μ₁ x < k ^ 2 * cnstEll k := by
      calc cnstEll k * μ₁ x = μ₁ x * cnstEll k := mul_comm _ _
        _ ≤ k * (k - 1) * cnstEll k := Nat.mul_le_mul_right _ hdeg1
        _ < k ^ 2 * cnstEll k := Nat.mul_lt_mul_of_pos_right hk_lt (cnstEll_pos k)
    have hbound2 : cnstEll k * μ₂ x < k ^ 2 * cnstEll k := by
      calc cnstEll k * μ₂ x = μ₂ x * cnstEll k := mul_comm _ _
        _ ≤ k * (k - 1) * cnstEll k := Nat.mul_le_mul_right _ hdeg2
        _ < k ^ 2 * cnstEll k := Nat.mul_lt_mul_of_pos_right hk_lt (cnstEll_pos k)
    have hm1_z : ((G.map ι).rootMultiplicity α : ℤ) + (((U μ₁).map ι).rootMultiplicity α : ℤ) =
        (p : ℤ) * (((f μ₁).map ι).rootMultiplicity α : ℤ) + (cnstEll k : ℤ) * (μ₁ x : ℤ) := by
      exact_mod_cast hm1
    have hm2_z : ((G.map ι).rootMultiplicity α : ℤ) + (((U μ₂).map ι).rootMultiplicity α : ℤ) =
        (p : ℤ) * (((f μ₂).map ι).rootMultiplicity α : ℤ) + (cnstEll k : ℤ) * (μ₂ x : ℤ) := by
      exact_mod_cast hm2
    have hdiff_eq :
        (((U μ₁).map ι).rootMultiplicity α : ℤ) - (((U μ₂).map ι).rootMultiplicity α : ℤ) =
          (p : ℤ) * ((((f μ₁).map ι).rootMultiplicity α : ℤ) -
            (((f μ₂).map ι).rootMultiplicity α : ℤ)) +
            (cnstEll k : ℤ) * ((μ₁ x : ℤ) - (μ₂ x : ℤ)) := by
      linear_combination hm1_z - hm2_z
    dsimp only [α] at hdiff_eq
    rw [hdiff_eq]
    by_cases hf_eq : ((f μ₁).map ι).rootMultiplicity α = ((f μ₂).map ι).rootMultiplicity α
    · dsimp only [α] at hf_eq
      simp only [hf_eq, sub_self, mul_zero, zero_add, Int.natAbs_mul, Int.natAbs_natCast]
      have hne_z : (μ₁ x : ℤ) - (μ₂ x : ℤ) ≠ 0 := by omega
      have h1 : 1 ≤ Int.natAbs ((μ₁ x : ℤ) - (μ₂ x : ℤ)) := Int.natAbs_pos.mpr hne_z
      simpa using Nat.mul_le_mul_left (cnstEll k) h1
    · have hp_ge : p ≤
          Int.natAbs ((p : ℤ) * ((((f μ₁).map ι).rootMultiplicity α : ℤ) -
            (((f μ₂).map ι).rootMultiplicity α : ℤ))) := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        have h1 : 1 ≤ Int.natAbs ((((f μ₁).map ι).rootMultiplicity α : ℤ) -
            (((f μ₂).map ι).rootMultiplicity α : ℤ)) := Int.natAbs_pos.mpr (by omega)
        simpa using Nat.mul_le_mul_left p h1
      have hrem_le : Int.natAbs ((cnstEll k : ℤ) * ((μ₁ x : ℤ) - (μ₂ x : ℤ))) ≤
          k * (k - 1) * cnstEll k := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hnat_le : Int.natAbs ((μ₁ x : ℤ) - (μ₂ x : ℤ)) ≤ k * (k - 1) := by omega
        calc cnstEll k * Int.natAbs ((μ₁ x : ℤ) - (μ₂ x : ℤ))
            ≤ cnstEll k * (k * (k - 1)) := Nat.mul_le_mul_left _ hnat_le
          _ = k * (k - 1) * cnstEll k := mul_comm _ _
      have htri := Int.natAbs_sub_le
        ((p : ℤ) * ((((f μ₁).map ι).rootMultiplicity α : ℤ) -
          (((f μ₂).map ι).rootMultiplicity α : ℤ)) +
          (cnstEll k : ℤ) * ((μ₁ x : ℤ) - (μ₂ x : ℤ)))
        ((cnstEll k : ℤ) * ((μ₁ x : ℤ) - (μ₂ x : ℤ)))
      rw [add_sub_cancel_right] at htri
      dsimp only [α] at hp_ge htri
      have hkk1 : k * (k - 1) + 1 ≤ k ^ 2 := by
        have h1 : k * (k - 1) = k * k - k := by rw [Nat.mul_sub_left_distrib, mul_one]
        have h2 : k ≤ k * k := Nat.le_mul_self k
        rw [sq]
        omega
      have hle_ell : k * (k - 1) * cnstEll k + cnstEll k ≤ k ^ 2 * cnstEll k := by
        calc k * (k - 1) * cnstEll k + cnstEll k
            = (k * (k - 1) + 1) * cnstEll k := by ring
          _ ≤ k ^ 2 * cnstEll k := Nat.mul_le_mul_right _ hkk1
      omega
  -- Case split on `T.card`
  have hT_ge3 : 3 ≤ T.card := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < T.card := hT_ne.card_pos
    interval_cases hcard : T.card
    · obtain ⟨μ, hμ⟩ := Finset.card_eq_one.mp hcard
      rw [hμ, Finset.sum_singleton] at hU_sum
      exact hU_ne μ (hμ ▸ Finset.mem_singleton_self μ) hU_sum
    · obtain ⟨μ₁, μ₂, hne, hT2⟩ := Finset.card_eq_two.mp hcard
      have hμ₁ : μ₁ ∈ T := by rw [hT2]; simp
      have hμ₂ : μ₂ ∈ T := by rw [hT2]; simp
      have hsum2 : U μ₁ + U μ₂ = 0 := by
        rw [hT2, Finset.sum_pair hne] at hU_sum
        exact hU_sum
      have hUeq : U μ₁ = - U μ₂ := eq_neg_of_add_eq_zero_left hsum2
      obtain ⟨x, _, hx_ge⟩ := hdiff_mult μ₁ hμ₁ μ₂ hμ₂ hne
      have hmult_eq : ((U μ₁).map ι).rootMultiplicity (ι ((x.val + 1 : ℕ) : ZMod p)) =
          ((U μ₂).map ι).rootMultiplicity (ι ((x.val + 1 : ℕ) : ZMod p)) := by
        rw [hUeq, Polynomial.map_neg, rootMultiplicity_neg_eq]
      rw [hmult_eq, sub_self, Int.natAbs_zero] at hx_ge
      exact absurd hx_ge (by have := cnstEll_pos k; omega)
  -- `T.card ≥ 3`: apply `thm_abc_poly`!
  let m : ℕ := T.card - 1
  have hm : 2 ≤ m := by omega
  have hm_card : m + 1 = T.card := by omega
  let eT : Fin (m + 1) ≃ T := (T.equivFin.trans (Fin.castOrderIso hm_card.symm).toEquiv).symm
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1)))
    (fun j ↦ (U (eT j).val).natDegree) ⟨0, Finset.mem_univ _⟩
  let swap0 : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 j_max
  let Y : Fin (m + 1) → Polynomial (ZMod p) := fun j ↦
    if j = 0 then - U (eT (swap0 0)).val else U (eT (swap0 j)).val
  have hY0 : Y 0 = ∑ j : Fin m, Y j.succ := by
    have hsum_eT : ∑ j : Fin (m + 1), U (eT (swap0 j)).val = 0 := by
      rw [Equiv.sum_comp swap0 (fun j ↦ U (eT j).val), Equiv.sum_comp eT (fun x : T ↦ U x.val),
        Finset.sum_coe_sort T (fun μ ↦ U μ)]
      exact hU_sum
    rw [Fin.sum_univ_succ] at hsum_eT
    have hY_succ : ∀ j : Fin m, Y j.succ = U (eT (swap0 j.succ)).val := fun j ↦ by
      simp [Y, Fin.succ_ne_zero]
    simp_rw [hY_succ]
    simp only [Y, ↓reduceIte]
    exact neg_eq_iff_add_eq_zero.mpr hsum_eT
  have hY_cop : ∀ d : Polynomial (ZMod p), (∀ j, d ∣ Y j) → IsUnit d := by
    intro d hd
    refine hU_cop d fun μ hμ ↦ ?_
    let j := swap0.symm (eT.symm ⟨μ, hμ⟩)
    have hμ_eq : (eT (swap0 j)).val = μ := by simp [j]
    have hdj := hd j
    by_cases hj0 : j = 0
    · simp only [Y, hj0, ↓reduceIte] at hdj
      rw [← hj0, hμ_eq] at hdj
      exact dvd_neg.mp hdj
    · simp only [Y, hj0, ↓reduceIte] at hdj
      rw [hμ_eq] at hdj
      exact hdj
  have hY_ind : ∀ c : Fin m → Polynomial (ZMod p),
      (∑ j : Fin m, (c j).comp (X ^ p) * Y j.succ = 0) → ∀ j, c j = 0 := by
    intro c hc j
    by_contra hcj_ne
    let μ₀' := (eT (swap0 0)).val
    have hμ₀'_mem : μ₀' ∈ T := (eT (swap0 0)).2
    let T' := T.erase μ₀'
    let f' : (Fin n →₀ ℕ) → Polynomial (ZMod p) := fun μ ↦
      if h : μ ∈ T' then
        let j' : Fin m := Fin.pred (swap0.symm (eT.symm ⟨μ, (Finset.mem_erase.mp h).2⟩)) (by
          intro h0
          apply (Finset.mem_erase.mp h).1
          have h1 : swap0 0 = eT.symm ⟨μ, (Finset.mem_erase.mp h).2⟩ := by
            rw [← h0]; simp
          have h2 := congrArg (fun x ↦ (eT x).val) h1
          simpa [μ₀'] using h2.symm)
        c j' * f μ
      else 0
    have hT'_sum : ∑ μ ∈ T', (f' μ).comp (X ^ p) * Z μ = 0 := by
      have heq_sum : ∑ μ ∈ T', (f' μ).comp (X ^ p) * Z μ =
          G * ∑ j' : Fin m, (c j').comp (X ^ p) * Y j'.succ := by
        rw [Finset.mul_sum]
        have hbij : Finset.sum T' (fun μ ↦ (f' μ).comp (X ^ p) * Z μ) =
            ∑ j' : Fin m,
              (f' (eT (swap0 j'.succ)).val).comp (X ^ p) * Z (eT (swap0 j'.succ)).val := by
          refine (Finset.sum_bij (s := Finset.univ) (t := T')
            (fun j' _ ↦ (eT (swap0 j'.succ)).val) ?_ ?_ ?_ ?_).symm
          · intro j' _
            refine Finset.mem_erase.mpr ⟨?_, (eT (swap0 j'.succ)).2⟩
            intro heq
            have h1 : eT (swap0 j'.succ) = eT (swap0 0) := Subtype.ext heq
            exact Fin.succ_ne_zero j' (swap0.injective (eT.injective h1))
          · intro j₁ _ j₂ _ heq
            have h1 : eT (swap0 j₁.succ) = eT (swap0 j₂.succ) := Subtype.ext heq
            exact Fin.succ_inj.mp (swap0.injective (eT.injective h1))
          · intro μ hμ
            have hμT : μ ∈ T := (Finset.mem_erase.mp hμ).2
            have hne0 : swap0.symm (eT.symm ⟨μ, hμT⟩) ≠ 0 := by
              intro h0
              apply (Finset.mem_erase.mp hμ).1
              have h1 : swap0 0 = eT.symm ⟨μ, hμT⟩ := by rw [← h0]; simp
              have h2 := congrArg (fun x ↦ (eT x).val) h1
              simpa [μ₀'] using h2.symm
            refine ⟨Fin.pred _ hne0, Finset.mem_univ _, ?_⟩
            simp
          · intro _ _; rfl
        rw [hbij]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        have hmem' : (eT (swap0 j'.succ)).val ∈ T' := by
          refine Finset.mem_erase.mpr ⟨?_, (eT (swap0 j'.succ)).2⟩
          intro heq
          exact Fin.succ_ne_zero j' (swap0.injective (eT.injective (Subtype.ext heq)))
        have hj'_eq : ∀ hne, Fin.pred (swap0.symm (eT.symm ⟨(eT (swap0 j'.succ)).val,
            (Finset.mem_erase.mp hmem').2⟩)) hne = j' := fun hne ↦ by
          ext; simp
        simp only [f', hmem', ↓reduceDIte, hj'_eq, Polynomial.mul_comp, mul_assoc]
        have hGUj := hGU (eT (swap0 j'.succ)).val (eT (swap0 j'.succ)).2
        have hY_eq : Y j'.succ = U (eT (swap0 j'.succ)).val := by simp [Y, Fin.succ_ne_zero]
        rw [hY_eq]
        calc (c j').comp (X ^ p) *
              ((f (eT (swap0 j'.succ)).val).comp (X ^ p) * Z (eT (swap0 j'.succ)).val)
            = (c j').comp (X ^ p) * W (eT (swap0 j'.succ)).val := rfl
          _ = (c j').comp (X ^ p) * (G * U (eT (swap0 j'.succ)).val) := by rw [hGUj]
          _ = G * ((c j').comp (X ^ p) * U (eT (swap0 j'.succ)).val) := by ring
      rw [heq_sum, hc, mul_zero]
    have hμj_mem : (eT (swap0 j.succ)).val ∈ T' := by
      refine Finset.mem_erase.mpr ⟨?_, (eT (swap0 j.succ)).2⟩
      intro heq
      exact Fin.succ_ne_zero j (swap0.injective (eT.injective (Subtype.ext heq)))
    have hf'_ne : f' (eT (swap0 j.succ)).val ≠ 0 := by
      simp only [f', hμj_mem, ↓reduceDIte]
      have hj_eq : ∀ hne, Fin.pred (swap0.symm (eT.symm ⟨(eT (swap0 j.succ)).val,
          (Finset.mem_erase.mp hμj_mem).2⟩)) hne = j := fun hne ↦ by ext; simp
      rw [hj_eq]
      exact mul_ne_zero hcj_ne (hf_ne _ (eT (swap0 j.succ)).2)
    have hPred' : Pred T' :=
      ⟨(Finset.erase_subset _ _).trans hT_sub, ⟨_, hμj_mem⟩, f', ⟨_, hμj_mem, hf'_ne⟩, hT'_sum⟩
    have hle : c_min ≤ T'.card := Nat.find_min' hex_card ⟨T', rfl, hPred'⟩
    have hlt : T'.card < T.card := Finset.card_erase_lt_of_mem hμ₀'_mem
    omega
  have habc := thm_abc_poly p m hm Y hY0 hY_cop hY_ind
  -- Lower bound `(Y 0).natDegree ≥ cnstEll k`
  have hY0_deg : cnstEll k ≤ (Y 0).natDegree := by
    have hj_ne : (0 : Fin (m + 1)) ≠ 1 := by
      intro h
      have hval := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < m + 1)] at hval
    let μ₁ := (eT 0).val
    let μ₂ := (eT 1).val
    have hμ₁ : μ₁ ∈ T := (eT 0).2
    have hμ₂ : μ₂ ∈ T := (eT 1).2
    have hμ_ne : μ₁ ≠ μ₂ := fun heq ↦ hj_ne (eT.injective (Subtype.ext heq))
    obtain ⟨x, _, hx_ge⟩ := hdiff_mult μ₁ hμ₁ μ₂ hμ₂ hμ_ne
    let α : K := ι ((x.val + 1 : ℕ) : ZMod p)
    have hle1 : ((U μ₁).map ι).rootMultiplicity α ≤ (U μ₁).natDegree := by
      have hne1 : (U μ₁).map ι ≠ 0 := Polynomial.map_ne_zero (hU_ne μ₁ hμ₁)
      have hdvd1 := pow_rootMultiplicity_dvd ((U μ₁).map ι) α
      have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd1 hne1
      rw [natDegree_pow, natDegree_X_sub_C, mul_one,
        natDegree_map_eq_of_injective (RingHom.injective ι)] at hdeg_le
      exact hdeg_le
    have hle2 : ((U μ₂).map ι).rootMultiplicity α ≤ (U μ₂).natDegree := by
      have hne2 : (U μ₂).map ι ≠ 0 := Polynomial.map_ne_zero (hU_ne μ₂ hμ₂)
      have hdvd2 := pow_rootMultiplicity_dvd ((U μ₂).map ι) α
      have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd2 hne2
      rw [natDegree_pow, natDegree_X_sub_C, mul_one,
        natDegree_map_eq_of_injective (RingHom.injective ι)] at hdeg_le
      exact hdeg_le
    have hmax1 : (U μ₁).natDegree ≤ (U (eT j_max).val).natDegree := hj_max 0 (Finset.mem_univ 0)
    have hmax2 : (U μ₂).natDegree ≤ (U (eT j_max).val).natDegree := hj_max 1 (Finset.mem_univ 1)
    have hY0_eq : (Y 0).natDegree = (U (eT j_max).val).natDegree := by
      simp [Y, swap0]
    rw [hY0_eq]
    dsimp only [α] at hle1 hle2
    rcases le_total (((U μ₁).map ι).rootMultiplicity (ι ((x.val + 1 : ℕ) : ZMod p)))
        (((U μ₂).map ι).rootMultiplicity (ι ((x.val + 1 : ℕ) : ZMod p))) with h | h
    · have : Int.natAbs ((((U μ₁).map ι).rootMultiplicity (ι ((x.val + 1 : ℕ) : ZMod p)) : ℤ) -
          (((U μ₂).map ι).rootMultiplicity (ι ((x.val + 1 : ℕ) : ZMod p)) : ℤ)) ≤
          ((U μ₂).map ι).rootMultiplicity (ι ((x.val + 1 : ℕ) : ZMod p)) := by
        omega
      omega
    · have : Int.natAbs ((((U μ₁).map ι).rootMultiplicity (ι ((x.val + 1 : ℕ) : ZMod p)) : ℤ) -
          (((U μ₂).map ι).rootMultiplicity (ι ((x.val + 1 : ℕ) : ZMod p)) : ℤ)) ≤
          ((U μ₁).map ι).rootMultiplicity (ι ((x.val + 1 : ℕ) : ZMod p)) := by
        omega
      omega
  -- Upper bound `nu (Y j) ≤ 4 * k - 2`
  have hnu_le : ∀ j : Fin (m + 1), nu (Y j) ≤ 4 * k - 2 := by
    intro j
    let μ := (eT (swap0 j)).val
    have hμ : μ ∈ T := (eT (swap0 j)).2
    have hsub_roots :
        (((Y j).map ι).roots.toFinset.filter fun α ↦ ¬ p ∣ ((Y j).map ι).rootMultiplicity α) ⊆
          (Finset.univ.image (fun x : Fin n ↦ ι ((x.val + 1 : ℕ) : ZMod p))).filter
            fun α ↦ ∃ x ∈ Set.range I ∪ Set.range J, α = ι ((x.val + 1 : ℕ) : ZMod p) := by
      intro α hα
      rw [Finset.mem_filter] at hα
      rcases hα with ⟨_, hndvd⟩
      by_contra hnot
      apply hndvd
      have hnot_x : ∀ x ∈ Set.range I ∪ Set.range J, α ≠ ι ((x.val + 1 : ℕ) : ZMod p) := by
        intro x hx heq
        apply hnot
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ x, heq.symm⟩, x, hx, heq⟩
      have hW_mult : ∀ μ' ∈ T, p ∣ ((W μ').map ι).rootMultiplicity α := by
        intro μ' hμ'
        have hZ_mult0 : ((Z μ').map ι).rootMultiplicity α = 0 := by
          rw [rootMultiplicity_eq_zero_iff]
          intro hroot
          have hZ_map : (Z μ').map ι = C (ι (P.coeff μ')) *
              ∏ y : Fin n, (X - C (ι ((y.val + 1 : ℕ) : ZMod p))) ^ (cnstEll k * μ' y) := by
            dsimp only [Z]
            rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
            refine congrArg (_ * ·) (Finset.prod_congr rfl fun y _ ↦ ?_)
            rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          rw [hZ_map, IsRoot.def, eval_mul, eval_C, eval_prod, mul_eq_zero] at hroot
          rcases hroot with h0 | hprod0
          · have hcoeff0 : P.coeff μ' = 0 := (RingHom.injective ι) (by simpa using h0)
            exact False.elim (MvPolynomial.mem_support_iff.mp (hT_sub hμ') hcoeff0)
          · obtain ⟨y, _, hy0⟩ := Finset.prod_eq_zero_iff.mp hprod0
            rw [eval_pow, eval_sub, eval_X, eval_C] at hy0
            have hsub0 := eq_zero_of_pow_eq_zero hy0
            have hy_nz : μ' y ≠ 0 := by
              intro h0
              rw [h0, mul_zero, pow_zero] at hy0
              simp at hy0
            exact False.elim (hnot_x y (hsupp_range μ' (hT_sub hμ') y hy_nz) (sub_eq_zero.mp hsub0))
        have hW_map : (W μ').map ι = ((f μ').map ι) ^ p * ((Z μ').map ι) := by
          dsimp only [W]
          rw [Polynomial.map_mul, comp_X_pow_eq_pow, Polynomial.map_pow]
        rw [hW_map, rootMultiplicity_mul (mul_ne_zero
          (pow_ne_zero p (Polynomial.map_ne_zero (hf_ne μ' hμ')))
          (Polynomial.map_ne_zero (hZ_ne μ' (hT_sub hμ')))),
          rootMultiplicity_pow_eq _ _ (Polynomial.map_ne_zero (hf_ne μ' hμ')),
          hZ_mult0, add_zero]
        exact dvd_mul_right p _
      have hG_mult : p ∣ (G.map ι).rootMultiplicity α :=
        gcd_finset_rootMultiplicity_dvd T W α hT_ne hW_ne hW_mult
      have hGU_mult : (G.map ι).rootMultiplicity α + ((U μ).map ι).rootMultiplicity α =
          ((W μ).map ι).rootMultiplicity α := by
        have h1 := congrArg (fun Q ↦ Q.rootMultiplicity α) (congrArg (Polynomial.map ι) (hGU μ hμ))
        rw [Polynomial.map_mul, rootMultiplicity_mul (mul_ne_zero
          (Polynomial.map_ne_zero hG_ne) (Polynomial.map_ne_zero (hU_ne μ hμ)))] at h1
        exact h1
      have hU_mult : p ∣ ((U μ).map ι).rootMultiplicity α :=
        (Nat.dvd_add_right hG_mult).mp (hGU_mult.symm ▸ hW_mult μ hμ)
      by_cases hj0 : j = 0
      · simpa [Y, hj0, μ, Polynomial.map_neg, rootMultiplicity_neg_eq] using hU_mult
      · simpa [Y, hj0, μ] using hU_mult
    have hcard_range : ((Finset.univ.image (fun x : Fin n ↦ ι ((x.val + 1 : ℕ) : ZMod p))).filter
        fun α ↦ ∃ x ∈ Set.range I ∪ Set.range J, α = ι ((x.val + 1 : ℕ) : ZMod p)).card ≤
        4 * k - 2 := by
      have hsub2 : ((Finset.univ.image (fun x : Fin n ↦ ι ((x.val + 1 : ℕ) : ZMod p))).filter
          fun α ↦ ∃ x ∈ Set.range I ∪ Set.range J, α = ι ((x.val + 1 : ℕ) : ZMod p)) ⊆
          (Finset.univ.image I ∪ Finset.univ.image J).image
            (fun x : Fin n ↦ ι ((x.val + 1 : ℕ) : ZMod p)) := by
        intro α hα
        rw [Finset.mem_filter] at hα
        rcases hα.2 with ⟨x, hx, rfl⟩
        refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
        rcases hx with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
      refine (Finset.card_le_card hsub2).trans (Finset.card_image_le.trans ?_)
      refine (Finset.card_union_le _ _).trans ?_
      have h1 : (Finset.univ.image I).card ≤ 2 * k - 1 :=
        Finset.card_image_le.trans (by simp)
      have h2 : (Finset.univ.image J).card ≤ 2 * k - 1 :=
        Finset.card_image_le.trans (by simp)
      omega
    exact (Finset.card_le_card hsub_roots).trans hcard_range
  -- Now derive the contradiction from `habc`, `hY0_deg`, and `hnu_le`!
  have hm_lt : m + 1 ≤ Nat.factorial (2 * k - 1) := by
    rw [hm_card]
    exact hT_card ▸ (Finset.card_le_card hT_sub).trans hsupp_card
  have hsum_nu : ∑ j : Fin (m + 1), nu (Y j) ≤ (m + 1) * (4 * k - 2) := by
    calc ∑ j : Fin (m + 1), nu (Y j) ≤ ∑ _ : Fin (m + 1), (4 * k - 2) :=
          Finset.sum_le_sum fun j _ ↦ hnu_le j
      _ = (m + 1) * (4 * k - 2) := by simp
  have hbound : (m - 1) * ∑ j : Fin (m + 1), nu (Y j) < cnstEll k := by
    have h1 : (m - 1) * ∑ j : Fin (m + 1), nu (Y j) ≤
        (Nat.factorial (2 * k - 1)) * (Nat.factorial (2 * k - 1)) * (4 * k - 2) := by
      calc (m - 1) * ∑ j : Fin (m + 1), nu (Y j)
          ≤ (m - 1) * ((m + 1) * (4 * k - 2)) := Nat.mul_le_mul_left _ hsum_nu
        _ ≤ (Nat.factorial (2 * k - 1)) * ((Nat.factorial (2 * k - 1)) * (4 * k - 2)) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hm_lt)
        _ = (Nat.factorial (2 * k - 1)) * (Nat.factorial (2 * k - 1)) * (4 * k - 2) := by ring
    have hfact : Nat.factorial (2 * k) = (2 * k) * Nat.factorial (2 * k - 1) := by
      conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega]
      rw [Nat.factorial_succ]
      congr 1
      omega
    have h2 : cnstEll k =
        (Nat.factorial (2 * k - 1)) * (Nat.factorial (2 * k - 1)) * (4 * k ^ 2) := by
      dsimp only [cnstEll]
      rw [sq, hfact]
      ring
    have h3 : 4 * k - 2 < 4 * k ^ 2 := by
      have h4 : 4 * k ≤ 4 * k ^ 2 := Nat.mul_le_mul_left 4 (Nat.le_self_pow two_ne_zero k)
      omega
    have hfact_pos : 0 < Nat.factorial (2 * k - 1) * Nat.factorial (2 * k - 1) :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    rw [h2]
    exact h1.trans_lt (Nat.mul_lt_mul_of_pos_left h3 hfact_pos)
  have hle_deg : (Y 0).natDegree ≤ (m - 1) * ∑ j : Fin (m + 1), nu (Y j) :=
    le_trans (Nat.le_add_right _ _) habc
  exact lt_irrefl (cnstEll k) (Nat.lt_of_le_of_lt hY0_deg (hle_deg.trans_lt hbound))

public section

/-- **Theorem 5.3 / Proposition 5.6** (`thm:cnst-k-gen`): For `1 ≤ k` and `2k - 1 ≤ n`,
there exists a prime `p > k^2 * ℓ` (`p ≤ 2 * max n (k^2 * ℓ + 1)`), an extension field
`E = GaloisField p (k^2 * ℓ)` of cardinality `q ≤ (2 * max n (k^2 * ℓ + 1)) ^ (k^2 * ℓ)`,
and a primitive element `γ : E` such that `RS_{n,k}(explicitAlphaGen)` is
`(n - (2k - 1))`-robust against permutations, insertions, and deletions. -/
theorem thm_cnst_k_gen {k n : ℕ} (hk : 1 ≤ k) (hn : 2 * k - 1 ≤ n) :
    ∃ (p : ℕ) (_hp : Fact p.Prime) (hn_le : n ≤ p)
      (γ : GaloisField p (k ^ 2 * cnstEll k))
      (hγ_deg : ∀ P : Polynomial (ZMod p), P ≠ 0 → P.natDegree < cnstEll k →
        Polynomial.aeval γ P ≠ 0),
      let _instFin : Fintype (GaloisField p (k ^ 2 * cnstEll k)) :=
        Fintype.ofFinite (GaloisField p (k ^ 2 * cnstEll k))
      Fintype.card (GaloisField p (k ^ 2 * cnstEll k)) ≤
        (2 * max n (k ^ 2 * cnstEll k + 1)) ^ (k ^ 2 * cnstEll k) ∧
      SubseqRobust (rsCode (explicitAlphaGen hn_le γ hγ_deg) k) (n - (2 * k - 1)) := by
  classical
  let m0 : ℕ := max n (k ^ 2 * cnstEll k + 1)
  have hm0_pos : m0 ≠ 0 := by omega
  obtain ⟨p, hp_prime, hm0_lt_p, hp_le⟩ := Nat.bertrand m0 hm0_pos
  have : Fact p.Prime := ⟨hp_prime⟩
  have hn_le : n ≤ p := by omega
  have hp_gt : k ^ 2 * cnstEll k < p := by omega
  have hdeg_pos : k ^ 2 * cnstEll k ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (by omega)) (cnstEll_pos k).ne'
  have : Fintype (GaloisField p (k ^ 2 * cnstEll k)) := Fintype.ofFinite _
  obtain ⟨γ, hγ_prim⟩ :=
    Field.exists_primitive_element (ZMod p) (GaloisField p (k ^ 2 * cnstEll k))
  have hfinrank :
      Module.finrank (ZMod p) (GaloisField p (k ^ 2 * cnstEll k)) = k ^ 2 * cnstEll k :=
    GaloisField.finrank p hdeg_pos
  have hγ_int : IsIntegral (ZMod p) γ := Algebra.IsIntegral.isIntegral γ
  have hdeg_min : (minpoly (ZMod p) γ).natDegree = k ^ 2 * cnstEll k := by
    have hfr := IntermediateField.adjoin.finrank hγ_int
    have htop : Module.finrank (ZMod p)
        (⊤ : IntermediateField (ZMod p) (GaloisField p (k ^ 2 * cnstEll k))) =
        k ^ 2 * cnstEll k := by
      let e := IntermediateField.topEquiv
        (F := ZMod p) (E := GaloisField p (k ^ 2 * cnstEll k))
      rw [e.toLinearEquiv.finrank_eq]
      exact hfinrank
    rw [hγ_prim, htop] at hfr
    exact hfr.symm
  have hγ_deg_full : ∀ P : Polynomial (ZMod p), P ≠ 0 → P.natDegree < k ^ 2 * cnstEll k →
      Polynomial.aeval γ P ≠ 0 := by
    intro P hP_ne hP_lt hPeval
    have hdvd : minpoly (ZMod p) γ ∣ P := minpoly.dvd (ZMod p) γ hPeval
    have hle_deg : k ^ 2 * cnstEll k ≤ P.natDegree := by
      rw [← hdeg_min]
      exact Polynomial.natDegree_le_of_dvd hdvd hP_ne
    omega
  have hγ_deg : ∀ P : Polynomial (ZMod p), P ≠ 0 → P.natDegree < cnstEll k →
      Polynomial.aeval γ P ≠ 0 := by
    intro P hP_ne hP_lt
    have hk1 : 1 ≤ k ^ 2 := by
      have : 1 * 1 ≤ k * k := Nat.mul_le_mul hk hk
      simpa [sq] using this
    have hle_mul : cnstEll k ≤ k ^ 2 * cnstEll k := by
      calc cnstEll k = 1 * cnstEll k := (one_mul _).symm
        _ ≤ k ^ 2 * cnstEll k := Nat.mul_le_mul_right _ hk1
    exact hγ_deg_full P hP_ne (hP_lt.trans_le hle_mul)
  let _instFin : Fintype (GaloisField p (k ^ 2 * cnstEll k)) :=
    Fintype.ofFinite (GaloisField p (k ^ 2 * cnstEll k))
  have hcard_le : Fintype.card (GaloisField p (k ^ 2 * cnstEll k)) ≤
      (2 * m0) ^ (k ^ 2 * cnstEll k) := by
    have hc : Fintype.card (GaloisField p (k ^ 2 * cnstEll k)) = p ^ (k ^ 2 * cnstEll k) := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card p (k ^ 2 * cnstEll k) hdeg_pos
    rw [hc]
    exact Nat.pow_le_pow_left hp_le (k ^ 2 * cnstEll k)
  refine ⟨p, ⟨hp_prime⟩, hn_le, γ, hγ_deg, hcard_le, ?_⟩
  by_cases hk1 : k = 1
  · subst hk1
    intro c hc c' hc' hne I J heq
    rcases hc with ⟨pc, hpc_deg, hpc_eval⟩
    rcases hc' with ⟨pc', hpc'_deg, hpc'_eval⟩
    have hpc_const : pc = Polynomial.C (pc.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (by
        by_cases h0 : pc = 0
        · simp [h0]
        · have hd := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hpc_deg
          omega)
    have hpc'_const : pc' = Polynomial.C (pc'.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (by
        by_cases h0 : pc' = 0
        · simp [h0]
        · have hd := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hpc'_deg
          omega)
    have h0 : pc.coeff 0 = pc'.coeff 0 := by
      have hs := congrFun heq ⟨0, by omega⟩
      rw [hpc_eval, hpc'_eval, hpc_const, hpc'_const] at hs
      simpa using hs
    apply hne
    ext i
    rw [hpc_eval i, hpc'_eval i, hpc_const, hpc'_const, h0]
  · refine prop_determinant_implies_robustness (by omega) hn
      (explicitAlphaGen hn_le γ hγ_deg) ?_
    intro I J hmin
    exact prop_con23_28 (by omega) hn hn_le hp_gt γ hγ_deg_full hγ_deg I J hmin

/-- **Corollary 2.3** (`cor:cnst-k-gen`): Deterministic `(k - 1, 2k - 1, n)` fully anonymous
ramp secret-sharing scheme over `GaloisField p (k^2 * ℓ)` of size
`q ≤ (2 * max n (k^2 * ℓ + 1)) ^ (k^2 * ℓ)`. -/
theorem cor_cnst_k_gen {k n : ℕ} (hk : 1 ≤ k) (hn : 2 * k - 1 ≤ n) :
    ∃ (E : Type) (_hF : Field E) (_hFin : Fintype E) (_hDec : DecidableEq E)
      (α : Fin n ↪ E),
      Fintype.card E ≤ (2 * max n (k ^ 2 * cnstEll k + 1)) ^ (k ^ 2 * cnstEll k) ∧
      (∀ (s : E) {ℓ : ℕ} (_hℓ : ℓ ≤ k - 1) (I : DistinctSeq n ℓ) (v : Fin ℓ → E),
        (Finset.univ.filter fun c : Fin (k - 1) → E ↦
          (fun j ↦ shamirShare α k s c (I j)) = v).card =
            Fintype.card E ^ (k - 1 - ℓ)) ∧
      (∀ {s₁ s₂ : E} {c₁ c₂ : Fin (k - 1) → E} {A B : DistinctSeq n (2 * k - 1)},
        (fun j ↦ shamirShare α k s₁ c₁ (A j)) =
          (fun j ↦ shamirShare α k s₂ c₂ (B j)) →
        s₁ = s₂) := by
  classical
  obtain ⟨p, hp, hn_le, γ, hγ_deg, hcard_le, hrob⟩ :=
    thm_cnst_k_gen hk hn
  let _instFin : Fintype (GaloisField p (k ^ 2 * cnstEll k)) :=
    Fintype.ofFinite (GaloisField p (k ^ 2 * cnstEll k))
  let α := explicitAlphaGen hn_le γ hγ_deg
  have hα0 : ∀ i : Fin n, α i ≠ 0 := by
    intro i h0
    have hpow : γ - algebraMap (ZMod p) (GaloisField p (k ^ 2 * cnstEll k))
        ((i.val + 1 : ℕ) : ZMod p) = 0 :=
      by_contra fun hne0 ↦ pow_ne_zero (cnstEll k) hne0 h0
    let P : Polynomial (ZMod p) := X - C ((i.val + 1 : ℕ) : ZMod p)
    have h1lt : 1 < cnstEll k := by
      have hk2 : 2 ≤ 2 * k := by omega
      have hf : 2 ≤ Nat.factorial (2 * k) := by
        calc 2 = Nat.factorial 2 := by decide
          _ ≤ Nat.factorial (2 * k) := Nat.factorial_le hk2
      have hsq : 2 * 2 ≤ Nat.factorial (2 * k) * Nat.factorial (2 * k) :=
        Nat.mul_le_mul hf hf
      have heq : cnstEll k = Nat.factorial (2 * k) * Nat.factorial (2 * k) := by
        simp [cnstEll, sq]
      omega
    have hdeg : P.natDegree < cnstEll k := by
      have hp1 : P.natDegree = 1 := natDegree_X_sub_C _
      omega
    exact hγ_deg P (X_sub_C_ne_zero _) hdeg (by simpa [P] using hpow)
  refine ⟨GaloisField p (k ^ 2 * cnstEll k), inferInstance, inferInstance, inferInstance,
    α, hcard_le, ?_⟩
  exact cor_ano_sec_ramp (by omega) (by omega) α hα0 hrob

end

end Papers.arxiv_2412_17003
