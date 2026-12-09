/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengtang Tan, Shouchuan Zhang,
   "Classification of quasi-affine Generalized Dynkin Diagrams with Rank 3 and Rank 2",
   arXiv:2406.12867 (v1), https://arxiv.org/abs/2406.12867. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.NicholsAlgebra.GeneralizedDynkinDiagram

/-!
# Cyclotomic Extended Multiplicative Orders and Rank-Two Simple Chains

This module develops two general tools for generalized Dynkin diagrams of diagonal braidings:

1. **Extended multiplicative orders of cyclotomic powers and signed powers**: given a unit
   `u : Rˣ` whose underlying ring element `(u : R)` is a primitive `m`-th root of unity (`1 ≤ m`),
   we compute `NicholsAlgebra.mulOrderENat` in closed form for `u ^ k`, `u⁻¹ ^ k`, `-(u ^ k)`, and
   `-(u⁻¹ ^ k)` over integral domains with `2 ≠ 0` (`[NeZero (2 : R)]`) via
   `signedCyclotomicOrder`.
2. **Characterization of rank-two simple chains**: on `Fin 2` over any integral domain `K`, a
   generalized Dynkin diagram `D` is a labelled chain if and only if it is connected,
   `IsSimpleChain` is invariant under diagram isomorphism, and a diagram `D` satisfies
   `IsSimpleChain` if and only if `D` is isomorphic to `simpleChainGDD 2 q S` (`C_{2, q, S}`) for
   some `q ≠ 1` and `S : Finset (Fin 2)`.

## Main definitions

* `NicholsAlgebra.signedCyclotomicOrder`: exact multiplicative order of `-x` in an integral domain
  with `2 ≠ 0` when `x` is a primitive `d`-th root of unity (`1 ≤ d`).

## Main results

* `NicholsAlgebra.isPrimitiveRoot_pow_div_gcd`,
  `NicholsAlgebra.isPrimitiveRoot_neg_of_charZero`,
  `NicholsAlgebra.mulOrderENat_pow_of_isPrimitiveRoot`,
  `NicholsAlgebra.mulOrderENat_inv_pow_of_isPrimitiveRoot`,
  `NicholsAlgebra.mulOrderENat_neg_pow_of_isPrimitiveRoot`,
  `NicholsAlgebra.mulOrderENat_neg_inv_pow_of_isPrimitiveRoot`
* `NicholsAlgebra.GeneralizedDynkinDiagram.isLabelledChain_fin2_iff_isConnected`,
  `NicholsAlgebra.GeneralizedDynkinDiagram.IsIso.isSimpleChain_fin2_iff`,
  `NicholsAlgebra.GeneralizedDynkinDiagram.isSimpleChain_fin2_iff_exists_simpleChainGDD`

## References

* I. Heckenberger, *Rank 2 Nichols algebras with finite arithmetic root system*,
  Algebr. Represent. Theory **11** (2008), 115–132, Section 2 and Table 1
  (doi:10.1007/s10468-007-9064-1, MR2395367).
* I. Heckenberger, *Classification of arithmetic root systems*, Adv. Math. **220** (2009), 59–124,
  Section 2 (doi:10.1016/j.aim.2008.08.005).
* I. Heckenberger and H.-J. Schneider, *Hopf Algebras and Root Systems*, Mathematical Surveys and
  Monographs **247**, American Mathematical Society, 2020 (doi:10.1090/surv/247).
-/

public section

namespace NicholsAlgebra

/-! ### 1. Extended multiplicative order of powers and signed powers of primitive roots -/

section CyclotomicOrders

/-- Exact multiplicative order of `-x` in an integral domain with `2 ≠ 0` when `x` is a primitive
`d`-th root of unity (`d ≥ 1`):
- `2 * d` when `d` is odd (`d % 2 = 1`);
- `d / 2` when `d ≡ 2 [MOD 4]` (`d % 4 = 2`);
- `d` when `4 ∣ d` (`d % 4 = 0`). -/
@[expose]
def signedCyclotomicOrder (d : ℕ) : ℕ :=
  if d % 2 = 1 then 2 * d else if d % 4 = 2 then d / 2 else d

/-- Definitional expansion of `signedCyclotomicOrder`. -/
theorem signedCyclotomicOrder_def (d : ℕ) :
    signedCyclotomicOrder d =
      if d % 2 = 1 then 2 * d else if d % 4 = 2 then d / 2 else d := by
  rfl

/-- Positivity of `signedCyclotomicOrder d` whenever `1 ≤ d`. -/
theorem signedCyclotomicOrder_pos {d : ℕ} (hd : 1 ≤ d) : 1 ≤ signedCyclotomicOrder d := by
  rw [signedCyclotomicOrder_def]
  split_ifs <;> omega

/-- If `x` is a primitive `m`-th root of unity (`1 ≤ m`) in a commutative monoid `M`, then for
every `k : ℕ`, `x ^ k` is a primitive `(m / m.gcd k)`-th root of unity. -/
theorem isPrimitiveRoot_pow_div_gcd {M : Type*} [CommMonoid M] {x : M} {m : ℕ}
    (hm : 1 ≤ m) (hx : IsPrimitiveRoot x m) (k : ℕ) :
    IsPrimitiveRoot (x ^ k) (m / m.gcd k) :=
  hx.pow_div_gcd k (Nat.gcd_pos_of_pos_left k hm).ne'

private lemma neg_one_ne_one_of_neZero_two {R : Type*} [CommRing R] [NeZero (2 : R)] :
    (-1 : R) ≠ 1 := by
  intro h
  have h2 : (2 : R) = 0 := by
    rw [← one_add_one_eq_two]
    nth_rw 1 [← h]
    exact neg_add_cancel 1
  exact NeZero.ne (2 : R) h2

private lemma pow_two_mul_eq_one_of_neg_pow_eq_one {R : Type*} [CommRing R] {x : R} {l : ℕ}
    (hl : (-x) ^ l = 1) : x ^ (2 * l) = 1 := by
  calc
    x ^ (2 * l) = ((-x) ^ 2) ^ l := by rw [neg_sq, ← pow_mul]
    _ = ((-x) ^ l) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    _ = 1 := by rw [hl, one_pow]

private lemma pow_half_eq_neg_one {R : Type*} [CommRing R] [IsDomain R] {x : R} {d r : ℕ}
    (hx : IsPrimitiveRoot x d) (hd_eq : d = 2 * r) (hr_pos : 0 < r) (hr_lt : r < d) :
    x ^ r = -1 := by
  have hxr_sq : (x ^ r) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hd_eq, hx.pow_eq_one]
  have hxr_ne1 : x ^ r ≠ 1 := hx.pow_ne_one_of_pos_of_lt hr_pos.ne' hr_lt
  exact (sq_eq_one_iff.mp hxr_sq).resolve_left hxr_ne1

/-- Over an integral domain `R` with `2 ≠ 0` (`[NeZero (2 : R)]`), if `x : R` is a primitive
`d`-th root of unity (`1 ≤ d`), then `-x` is a primitive `(signedCyclotomicOrder d)`-th root of
unity. -/
theorem isPrimitiveRoot_neg_of_charZero {R : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)]
    {x : R} {d : ℕ} (hd : 1 ≤ d) (hx : IsPrimitiveRoot x d) :
    IsPrimitiveRoot (-x) (signedCyclotomicOrder d) := by
  have hm1_ne : (-1 : R) ≠ 1 := neg_one_ne_one_of_neZero_two
  rw [signedCyclotomicOrder_def]
  split_ifs with hodd hmod4
  · -- Case 1: `d` is odd; order of `-x` is `2 * d`.
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl ↦ ?_⟩
    · rw [pow_mul, neg_sq, ← pow_mul, mul_comm 2 d, pow_mul, hx.pow_eq_one, one_pow]
    · have hd_dvd_2l : d ∣ 2 * l :=
        hx.dvd_of_pow_eq_one (2 * l) (pow_two_mul_eq_one_of_neg_pow_eq_one hl)
      have hcop2 : Nat.Coprime d 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)
      rcases hcop2.dvd_of_dvd_mul_left hd_dvd_2l with ⟨t, rfl⟩
      by_cases ht_even : t % 2 = 0
      · obtain ⟨q, rfl⟩ : 2 ∣ t := Nat.dvd_of_mod_eq_zero ht_even
        exact ⟨q, by ring⟩
      · have hdt_odd : Odd (d * t) :=
          (Nat.odd_iff.mpr hodd).mul (Nat.odd_iff.mpr (by omega))
        rw [hdt_odd.neg_pow, pow_mul, hx.pow_eq_one, one_pow] at hl
        exact absurd hl hm1_ne
  · -- Case 2: `d ≡ 2 [MOD 4]`; `r = d / 2` is odd and order of `-x` is `r`.
    set r := d / 2
    have hd_eq : d = 2 * r := by omega
    have hr_odd : Odd r := Nat.odd_iff.mpr (by omega)
    have hxr_eq : x ^ r = -1 := pow_half_eq_neg_one hx hd_eq (by omega) (by omega)
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by rw [hr_odd.neg_pow, hxr_eq, neg_neg], fun l hl ↦ ?_⟩
    have hd_dvd : 2 * r ∣ 2 * l := by
      rw [← hd_eq]
      exact hx.dvd_of_pow_eq_one (2 * l) (pow_two_mul_eq_one_of_neg_pow_eq_one hl)
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd_dvd
  · -- Case 3: `4 ∣ d`; `r = d / 2` is even and order of `-x` is `d`.
    set r := d / 2
    have hd_eq : d = 2 * r := by omega
    have hr_even : Even r := Nat.even_iff.mpr (by omega)
    have hd_even : Even d := ⟨r, by omega⟩
    have hxr_eq : x ^ r = -1 := pow_half_eq_neg_one hx hd_eq (by omega) (by omega)
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by rw [hd_even.neg_pow, hx.pow_eq_one], fun l hl ↦ ?_⟩
    have hd_dvd : 2 * r ∣ 2 * l := by
      rw [← hd_eq]
      exact hx.dvd_of_pow_eq_one (2 * l) (pow_two_mul_eq_one_of_neg_pow_eq_one hl)
    rcases (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd_dvd with ⟨t, rfl⟩
    have hl_even : Even (r * t) := hr_even.mul_right t
    rw [hl_even.neg_pow, pow_mul, hxr_eq] at hl
    by_cases ht_even : t % 2 = 0
    · obtain ⟨q, rfl⟩ : 2 ∣ t := Nat.dvd_of_mod_eq_zero ht_even
      exact ⟨q, by rw [hd_eq]; ring⟩
    · have ht_odd : Odd t := Nat.odd_iff.mpr (by omega)
      rw [ht_odd.neg_one_pow] at hl
      exact absurd hl hm1_ne

/-- Closed-form extended multiplicative order of `u ^ k` (`k : ℕ`) when `(u : R)` is a primitive
`m`-th root of unity (`1 ≤ m`). -/
theorem mulOrderENat_pow_of_isPrimitiveRoot {R : Type*} [CommRing R] {u : Rˣ} {m : ℕ}
    (hm : 1 ≤ m) (hu : IsPrimitiveRoot (u : R) m) (k : ℕ) :
    mulOrderENat (u ^ k) = ((m / m.gcd k : ℕ) : ℕ∞) := by
  have hg_le : m.gcd k ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_left m k)
  have hd_pos : 1 ≤ m / m.gcd k := Nat.div_pos hg_le (Nat.gcd_pos_of_pos_left k hm)
  rw [mulOrderENat_units_eq_coe_iff hd_pos, Units.val_pow_eq_pow_val]
  exact isPrimitiveRoot_pow_div_gcd hm hu k

/-- Closed-form extended multiplicative order of `u⁻¹ ^ k` (`k : ℕ`) when `(u : R)` is a primitive
`m`-th root of unity (`1 ≤ m`). -/
theorem mulOrderENat_inv_pow_of_isPrimitiveRoot {R : Type*} [CommRing R] {u : Rˣ} {m : ℕ}
    (hm : 1 ≤ m) (hu : IsPrimitiveRoot (u : R) m) (k : ℕ) :
    mulOrderENat (u⁻¹ ^ k) = ((m / m.gcd k : ℕ) : ℕ∞) := by
  rw [inv_pow, mulOrderENat_inv]
  exact mulOrderENat_pow_of_isPrimitiveRoot hm hu k

/-- Closed-form extended multiplicative order of `-(u ^ k)` (`k : ℕ`) over an integral domain with
`2 ≠ 0` (`[NeZero (2 : R)]`) when `(u : R)` is a primitive `m`-th root of unity (`1 ≤ m`). -/
theorem mulOrderENat_neg_pow_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R]
    [NeZero (2 : R)] {u : Rˣ} {m : ℕ} (hm : 1 ≤ m) (hu : IsPrimitiveRoot (u : R) m) (k : ℕ) :
    mulOrderENat (-(u ^ k)) = ((signedCyclotomicOrder (m / m.gcd k) : ℕ) : ℕ∞) := by
  have hg_le : m.gcd k ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_left m k)
  have hd_pos : 1 ≤ m / m.gcd k := Nat.div_pos hg_le (Nat.gcd_pos_of_pos_left k hm)
  rw [mulOrderENat_units_eq_coe_iff (signedCyclotomicOrder_pos hd_pos)]
  change IsPrimitiveRoot (-((u : R) ^ k)) (signedCyclotomicOrder (m / m.gcd k))
  exact isPrimitiveRoot_neg_of_charZero hd_pos (isPrimitiveRoot_pow_div_gcd hm hu k)

/-- Closed-form extended multiplicative order of `-(u⁻¹ ^ k)` (`k : ℕ`) over an integral domain
with `2 ≠ 0` (`[NeZero (2 : R)]`) when `(u : R)` is a primitive `m`-th root of unity (`1 ≤ m`). -/
theorem mulOrderENat_neg_inv_pow_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R]
    [NeZero (2 : R)] {u : Rˣ} {m : ℕ} (hm : 1 ≤ m) (hu : IsPrimitiveRoot (u : R) m) (k : ℕ) :
    mulOrderENat (-(u⁻¹ ^ k)) = ((signedCyclotomicOrder (m / m.gcd k) : ℕ) : ℕ∞) := by
  have hinv : -(u⁻¹ ^ k) = (-(u ^ k))⁻¹ := by
    rw [inv_pow]
    exact Units.ext (by simp)
  rw [hinv, mulOrderENat_inv]
  exact mulOrderENat_neg_pow_of_isPrimitiveRoot hm hu k

end CyclotomicOrders

/-! ### 2. Rank-two labelled chains, isomorphism invariance, and `C_{2, q, S}` converse -/

namespace GeneralizedDynkinDiagram

section RankTwoSimpleChains

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- On `Fin 2`, a generalized Dynkin diagram is a labelled chain if and only if it is connected. -/
theorem isLabelledChain_fin2_iff_isConnected {G : Type*} [CommGroup G]
    (D : GeneralizedDynkinDiagram (Fin 2) G) :
    D.IsLabelledChain ↔ D.IsConnected := by
  rw [isLabelledChain_def, isConnected_fin2_iff]
  constructor
  · intro h
    exact (h 0 1 (by decide)).mpr (by decide)
  · intro h01 i j hij
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · exact absurd rfl hij
    · simpa using h01
    · rw [D.edgeLabel_symm 1 0]
      simpa using h01
    · exact absurd rfl hij

private lemma unit_mul_sub_one_mul_add_one_eq_zero_iff {K : Type*} [CommRing K] [IsDomain K]
    (a b : Kˣ) : ((a : K) * (b : K) - 1) * ((a : K) + 1) = 0 ↔ a * b = 1 ∨ a = -1 := by
  rw [mul_eq_zero, sub_eq_zero]
  refine or_congr ?_ ?_
  · exact ⟨fun h ↦ Units.ext (by simpa using h), fun h ↦ by simpa using congrArg Units.val h⟩
  · constructor
    · intro h
      exact Units.ext (by simpa using eq_neg_of_add_eq_zero_left h)
    · intro h
      rw [h]
      simp

/-- Rank-two `SimpleChainVertexCond` characterization at vertex `0` over an integral domain. -/
theorem simpleChainVertexCond_fin2_zero_iff {K : Type*} [CommRing K] [IsDomain K]
    (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) :
    SimpleChainVertexCond (by decide : 2 ≤ 2) D 0 ↔
      D.vertexLabel 0 * D.edgeLabel 0 1 = 1 ∨ D.vertexLabel 0 = -1 := by
  rw [simpleChainVertexCond_of_zero (by decide) D rfl]
  have h1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  rw [h1]
  exact unit_mul_sub_one_mul_add_one_eq_zero_iff (D.vertexLabel 0) (D.edgeLabel 0 1)

/-- Rank-two `SimpleChainVertexCond` characterization at vertex `1` over an integral domain. -/
theorem simpleChainVertexCond_fin2_one_iff {K : Type*} [CommRing K] [IsDomain K]
    (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) :
    SimpleChainVertexCond (by decide : 2 ≤ 2) D 1 ↔
      D.vertexLabel 1 * D.edgeLabel 0 1 = 1 ∨ D.vertexLabel 1 = -1 := by
  rw [simpleChainVertexCond_of_last (by decide) D rfl]
  have h0 : (⟨2 - 2, by omega⟩ : Fin 2) = 0 := rfl
  rw [h0, D.edgeLabel_symm 1 0]
  exact unit_mul_sub_one_mul_add_one_eq_zero_iff (D.vertexLabel 1) (D.edgeLabel 0 1)

/-- On `Fin 2` over an integral domain, `IsSimpleChain` is invariant under diagram isomorphism. -/
theorem IsIso.isSimpleChain_fin2_iff {K : Type*} [CommRing K] [IsDomain K]
    {D₁ D₂ : GeneralizedDynkinDiagram (Fin 2) Kˣ} (hiso : D₁.IsIso D₂) :
    IsSimpleChain (by decide : 2 ≤ 2) D₁ ↔ IsSimpleChain (by decide : 2 ≤ 2) D₂ := by
  have hwlog : ∀ {A B : GeneralizedDynkinDiagram (Fin 2) Kˣ}, A.IsIso B →
      IsSimpleChain (by decide : 2 ≤ 2) A → IsSimpleChain (by decide : 2 ≤ 2) B := by
    intro A B hab hsc
    rcases isSimpleChain_iff.mp hsc with ⟨hch, hv⟩
    have hconnB : B.IsConnected :=
      hab.isConnected_iff.mp ((isLabelledChain_fin2_iff_isConnected A).mp hch)
    rw [isSimpleChain_iff]
    refine ⟨(isLabelledChain_fin2_iff_isConnected B).mpr hconnB, ?_⟩
    have hab' : (mkFin2 (A.vertexLabel 0) (A.edgeLabel 0 1) (A.vertexLabel 1)).IsIso
        (mkFin2 (B.vertexLabel 0) (B.edgeLabel 0 1) (B.vertexLabel 1)) := by
      rwa [← eq_mkFin2 A, ← eq_mkFin2 B]
    have hv0 := (simpleChainVertexCond_fin2_zero_iff A).mp (hv 0)
    have hv1 := (simpleChainVertexCond_fin2_one_iff A).mp (hv 1)
    rcases isIso_mkFin2_iff.mp hab' with ⟨he, ⟨hd0, hd1⟩ | ⟨hd0, hd1⟩⟩
    · intro k
      rcases fin2_eq_zero_or_one k with rfl | rfl
      · rw [simpleChainVertexCond_fin2_zero_iff, ← he, ← hd0]
        exact hv0
      · rw [simpleChainVertexCond_fin2_one_iff, ← he, ← hd1]
        exact hv1
    · intro k
      rcases fin2_eq_zero_or_one k with rfl | rfl
      · rw [simpleChainVertexCond_fin2_zero_iff, ← he, ← hd1]
        exact hv1
      · rw [simpleChainVertexCond_fin2_one_iff, ← he, ← hd0]
        exact hv0
  exact ⟨hwlog hiso, hwlog hiso.symm⟩

private lemma unit_ne_inv_of_ne_one_of_ne_neg_one {K : Type*} [CommRing K] [IsDomain K]
    {p : Kˣ} (hp1 : p ≠ 1) (hpm1 : p ≠ -1) : p ≠ p⁻¹ := by
  intro heq
  have hsq : (p : K) ^ 2 = 1 := by
    have hm : p * p = 1 := by nth_rw 2 [heq]; exact mul_inv_cancel p
    simpa [sq] using congrArg Units.val hm
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact hp1 (Units.ext h1)
  · exact hpm1 (Units.ext hm1)

private lemma mkFin2_eq_simpleChainGDD_empty {K : Type*} [CommRing K] (p : Kˣ) :
    mkFin2 p p⁻¹ p = simpleChainGDD 2 p ∅ := by
  ext i j
  · rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp
  · rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · simp
    · simp
    · rw [(simpleChainGDD 2 p ∅).edgeLabel_symm 1 0]
      simp
    · simp

private lemma mkFin2_eq_simpleChainGDD_univ_neg_one {K : Type*} [CommRing K] :
    mkFin2 (-1 : Kˣ) (-1) (-1) = simpleChainGDD 2 (-1) Finset.univ := by
  ext i j
  · rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp
  · rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · simp
    · simp
    · rw [(simpleChainGDD 2 (-1 : Kˣ) Finset.univ).edgeLabel_symm 1 0]
      simp
    · simp

private lemma mkFin2_eq_simpleChainGDD_singleton_zero {K : Type*} [CommRing K] [IsDomain K]
    {p : Kˣ} (hp1 : p ≠ 1) (hpm1 : p ≠ -1) :
    mkFin2 (-1 : Kˣ) p⁻¹ p = simpleChainGDD 2 p ({0} : Finset (Fin 2)) := by
  have hne : p ≠ p⁻¹ := unit_ne_inv_of_ne_one_of_ne_neg_one hp1 hpm1
  ext i j
  · rcases fin2_eq_zero_or_one i with rfl | rfl
    · simp [hne]
    · simp
  · rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · simp
    · simp
    · rw [(simpleChainGDD 2 p ({0} : Finset (Fin 2))).edgeLabel_symm 1 0]
      simp
    · simp

private lemma mkFin2_eq_simpleChainGDD_singleton_one {K : Type*} [CommRing K] [IsDomain K]
    {p : Kˣ} (hp1 : p ≠ 1) (hpm1 : p ≠ -1) :
    mkFin2 (-1 : Kˣ) p (-1) = simpleChainGDD 2 p ({1} : Finset (Fin 2)) := by
  have hne : p⁻¹ ≠ p := (unit_ne_inv_of_ne_one_of_ne_neg_one hp1 hpm1).symm
  ext i j
  · rcases fin2_eq_zero_or_one i with rfl | rfl
    · simp [hne]
    · simp
  · rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · simp
    · simp
    · rw [(simpleChainGDD 2 p ({1} : Finset (Fin 2))).edgeLabel_symm 1 0]
      simp
    · simp

private lemma exists_simpleChainGDD_of_mkFin2_neg_one_inv {K : Type*} [CommRing K] [IsDomain K]
    {e : Kˣ} (he_ne1 : e ≠ 1) :
    ∃ (q : Kˣ) (S : Finset (Fin 2)),
      q ≠ 1 ∧ (mkFin2 (-1 : Kˣ) e e⁻¹).IsIso (simpleChainGDD 2 q S) := by
  by_cases hem1 : e = -1
  · have he_inv : e⁻¹ = -1 := by rw [hem1]; exact Units.ext (by norm_num)
    refine ⟨-1, Finset.univ, fun h ↦ he_ne1 (hem1.trans h), ?_⟩
    rw [he_inv, hem1, mkFin2_eq_simpleChainGDD_univ_neg_one]
    exact IsIso.refl _
  · have hp1 : e⁻¹ ≠ 1 := inv_ne_one.mpr he_ne1
    have hpm1 : e⁻¹ ≠ -1 := fun h ↦ hem1 <| by
      have := congrArg Inv.inv h
      simpa using this
    refine ⟨e⁻¹, {0}, hp1, ?_⟩
    have heq_mk : mkFin2 (-1 : Kˣ) e e⁻¹ = mkFin2 (-1 : Kˣ) (e⁻¹)⁻¹ e⁻¹ := by rw [inv_inv]
    rw [heq_mk, mkFin2_eq_simpleChainGDD_singleton_zero hp1 hpm1]
    exact IsIso.refl _

/-- **Rank-Two Simple Chain Parameterization Theorem**: over an integral domain `K`, a rank-two
generalized Dynkin diagram `D : GeneralizedDynkinDiagram (Fin 2) Kˣ` satisfies
`IsSimpleChain (by decide : 2 ≤ 2) D` if and only if `D` is isomorphic to
`simpleChainGDD 2 q S` (`C_{2, q, S}`) for some `q ≠ 1` and `S : Finset (Fin 2)`. -/
theorem isSimpleChain_fin2_iff_exists_simpleChainGDD {K : Type*} [CommRing K] [IsDomain K]
    (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) :
    IsSimpleChain (by decide : 2 ≤ 2) D ↔
      ∃ (q : Kˣ) (S : Finset (Fin 2)), q ≠ 1 ∧ D.IsIso (simpleChainGDD 2 q S) := by
  constructor
  · intro hsc
    rcases isSimpleChain_iff.mp hsc with ⟨hch, hv⟩
    have he_ne1 : D.edgeLabel 0 1 ≠ 1 :=
      (isConnected_fin2_iff D).mp ((isLabelledChain_fin2_iff_isConnected D).mp hch)
    have hv0 := (simpleChainVertexCond_fin2_zero_iff D).mp (hv 0)
    have hv1 := (simpleChainVertexCond_fin2_one_iff D).mp (hv 1)
    set d₀ := D.vertexLabel 0
    set e := D.edgeLabel 0 1
    set d₁ := D.vertexLabel 1
    have hD : D = mkFin2 d₀ e d₁ := eq_mkFin2 D
    rcases hv0 with hd0e | hd0m1 <;> rcases hv1 with hd1e | hd1m1
    · -- Case 1: `d₀ = e⁻¹` and `d₁ = e⁻¹`, realizing `C_{2, e⁻¹, ∅}`.
      have hd0 : d₀ = e⁻¹ := eq_inv_of_mul_eq_one_left hd0e
      have hd1 : d₁ = e⁻¹ := eq_inv_of_mul_eq_one_left hd1e
      refine ⟨e⁻¹, ∅, inv_ne_one.mpr he_ne1, ?_⟩
      have heq : mkFin2 d₀ e d₁ = simpleChainGDD 2 e⁻¹ ∅ := by
        rw [hd0, hd1, ← mkFin2_eq_simpleChainGDD_empty e⁻¹, inv_inv]
      rw [hD, heq]
      exact IsIso.refl _
    · -- Case 2: `d₀ = e⁻¹` and `d₁ = -1` (isomorphic to `[-1] —(e)— [e⁻¹]`).
      have hd0 : d₀ = e⁻¹ := eq_inv_of_mul_eq_one_left hd0e
      have hswap : (mkFin2 d₀ e d₁).IsIso (mkFin2 (-1 : Kˣ) e e⁻¹) := by
        rw [isIso_mkFin2_iff]
        exact ⟨rfl, Or.inr ⟨hd0, hd1m1⟩⟩
      rcases exists_simpleChainGDD_of_mkFin2_neg_one_inv he_ne1 with ⟨q, S, hq, hiso⟩
      exact ⟨q, S, hq, hD ▸ hswap.trans hiso⟩
    · -- Case 3: `d₀ = -1` and `d₁ = e⁻¹`.
      have hd1 : d₁ = e⁻¹ := eq_inv_of_mul_eq_one_left hd1e
      rcases exists_simpleChainGDD_of_mkFin2_neg_one_inv he_ne1 with ⟨q, S, hq, hiso⟩
      refine ⟨q, S, hq, ?_⟩
      rwa [hD, hd0m1, hd1]
    · -- Case 4: `d₀ = -1` and `d₁ = -1`.
      by_cases hem1 : e = -1
      · refine ⟨-1, Finset.univ, fun h ↦ he_ne1 (hem1.trans h), ?_⟩
        rw [hD, hd0m1, hem1, hd1m1, mkFin2_eq_simpleChainGDD_univ_neg_one]
        exact IsIso.refl _
      · refine ⟨e, {1}, he_ne1, ?_⟩
        rw [hD, hd0m1, hd1m1, mkFin2_eq_simpleChainGDD_singleton_one he_ne1 hem1]
        exact IsIso.refl _
  · rintro ⟨q, S, hq, hiso⟩
    exact hiso.symm.isSimpleChain_fin2_iff.mp (isSimpleChain_simpleChainGDD (by decide) hq S)

end RankTwoSimpleChains

end GeneralizedDynkinDiagram

end NicholsAlgebra
