module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Bowen, "Exponential bounds for
   monochromatic sums equal to products", arXiv:2408.11591, https://arxiv.org/abs/2408.11591.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11591.Prerequisites.Combinatorics.Ramsey.SumSetProduct
public import Papers.arxiv_2408_11591.LowerBounds
public import Papers.arxiv_2408_11591.UpperBounds

/-!
# Main Theorems and Sumset-Product Bridge for `arXiv:2408.11591`

This module combines the lower bounds (`Papers.arxiv_2408_11591.LowerBounds`) and upper bounds
(`Papers.arxiv_2408_11591.UpperBounds`) with `PaperLib.Combinatorics.Ramsey.SumSetProduct` to
establish all main results of Matt Bowen's paper *Exponential bounds for monochromatic sums equal to
products* (`arXiv:2408.11591v1`) under standard Lean axioms.

1. **Exponential bounds for monochromatic sums equal to products**:
   - `two_pow_two_pow_lt_sumEqProdRamsey` and `sumEqProdRamsey_bounds` prove
     `2 ^ (2 ^ r) < sumEqProdRamsey r < r ^ (r ^ (r ^ (3 * r)))` for all `2 ≤ r`.
   - `isSumEqProdRamsey_tower` and `isSumEqProdUnrestrictedRamsey_tower` establish that every
     `r`-coloring of `{1, ..., r ^ (r ^ (r ^ (3 * r)))}` (`2 ≤ r`) contains a monochromatic
     `{a, b, a + b, x, y, x * y}` with `a + b = x * y`.
   - `general_sum_eq_prod_ramsey` and `general_sum_eq_prod_ramsey_ge_two` package the general
     `(m, n)` Ramsey upper bound on `R(n + 1; r ^ R(m + 1; r)) ^ R(m + 1; r)`.
- `sumEqProdUnrestrictedRamsey_bounds` gives the unrestricted-factor double-exponential bounds
  for all `5 ≤ r` via color isolation.
2. **Infinitary Bergelson--Hindman theorem**:
   - `exists_mono_sumEqProd_pnat` and `exists_mono_sumEqProd_nat` derive the infinitary
     partition-regularity result on `ℕ+` and `ℕ` directly from the finitary Ramsey bound for every
     finite palette `κ`, while `exists_mono_sum_eq_prod_pnat` establishes the pairwise-distinct
     four-element version (`({a, b, x, y} : Finset ℕ+).card = 4`) via
     `Combinatorics.exists_mono_sumSetProd_pnat_gt`.
3. **Sumset-product finiteness and fixed-height tower equivalence**:
- `exists_isSumSetProdRamsey_fin` and `isLeast_sumSetProdRamsey_fin` specialize the
  Beiglböck--Bergelson--Hindman--Strauss finiteness theorem for $B(r)$
  (`Combinatorics.sumSetProdRamsey r`).
- `hasMonoSumEqProd_of_hasMonoSumSetProd`, `sumEqProdRamsey_le_sumSetProdRamsey`, and
  `two_pow_two_pow_lt_sumSetProdRamsey` deduce $H(r) \le B(r)$ and $2^{2^r} < B(r)$ (`2 ≤ r`).
- `sumSetProdTowerConjecture_iff_iterExpTwo`, `sumSetProdTowerConjecture_iff_iterPow_ge_two`, and
  `sumSetProdRamsey_iterExpTwo_bound_of_conjecture` formalize the fixed-height tower question for
  $B(r)$.
4. **Boundary cases, counterexamples, and non-vacuity checks**:
- Exact values `sumEqProdUnrestrictedRamsey_zero` and `sumEqProdUnrestrictedRamsey_one`,
  `r = 1` boundary counterexamples, `m = 0` / `n = 0` impossibility proofs for
  `HasMonoGeneralSumEqProd`, and concrete witnesses on `{1, ..., 12}`.

## Main declarations

- `Papers.arxiv_2408_11591.two_pow_two_pow_lt_sumEqProdRamsey`,
  `Papers.arxiv_2408_11591.sumEqProdRamsey_bounds`,
  `Papers.arxiv_2408_11591.isSumEqProdRamsey_tower`,
  `Papers.arxiv_2408_11591.isSumEqProdUnrestrictedRamsey_tower`,
  `Papers.arxiv_2408_11591.general_sum_eq_prod_ramsey`,
  `Papers.arxiv_2408_11591.general_sum_eq_prod_ramsey_ge_two`,
  `Papers.arxiv_2408_11591.sumEqProdUnrestrictedRamsey_bounds`.
- `Papers.arxiv_2408_11591.exists_mono_sumEqProd_pnat`,
  `Papers.arxiv_2408_11591.exists_mono_sumEqProd_nat`,
  `Papers.arxiv_2408_11591.exists_mono_sum_eq_prod_pnat`.
- `Papers.arxiv_2408_11591.exists_isSumSetProdRamsey_fin`,
  `Papers.arxiv_2408_11591.hasMonoSumEqProd_of_hasMonoSumSetProd`,
  `Papers.arxiv_2408_11591.sumEqProdRamsey_le_sumSetProdRamsey`,
  `Papers.arxiv_2408_11591.two_pow_two_pow_lt_sumSetProdRamsey`,
  `Papers.arxiv_2408_11591.sumSetProdTowerConjecture_iff_iterExpTwo`,
  `Papers.arxiv_2408_11591.sumSetProdTowerConjecture_iff_iterPow_ge_two`,
  `Papers.arxiv_2408_11591.sumSetProdRamsey_iterExpTwo_bound_of_conjecture`.
- `Papers.arxiv_2408_11591.sumEqProdUnrestrictedRamsey_one`,
  `Papers.arxiv_2408_11591.not_sumEqProdRamsey_bounds_one`,
  `Papers.arxiv_2408_11591.not_hasMonoGeneralSumEqProd_zero_right`,
  `Papers.arxiv_2408_11591.not_hasMonoGeneralSumEqProd_zero_left`,
  `Papers.arxiv_2408_11591.exists_nondegenerate_sumEqProd_two_color_witness`,
  `Papers.arxiv_2408_11591.sumEqProdRamsey_two_nonvacuous_bounds`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.11591v1`):
- `main.tex:84–86` (Abstract): `isSumEqProdRamsey_tower`, `isSumEqProdUnrestrictedRamsey_tower`.
- `main.tex:96–98` (`\label{thm1}`): `exists_mono_sumEqProd_pnat`, `exists_mono_sumEqProd_nat`,
  `exists_mono_sum_eq_prod_pnat`.
- `main.tex:108–115` (`\label{thm: m}`): `two_pow_two_pow_lt_sumEqProdRamsey`,
  `sumEqProdRamsey_bounds`, `general_sum_eq_prod_ramsey`, `general_sum_eq_prod_ramsey_ge_two`,
  `sumEqProdUnrestrictedRamsey_bounds`.
- `main.tex:121–125` (Question 1.3 and BBHS finiteness): `exists_isSumSetProdRamsey_fin`,
  `isLeast_sumSetProdRamsey_fin`, `hasMonoSumEqProd_of_hasMonoSumSetProd`,
  `sumEqProdRamsey_le_sumSetProdRamsey`, `two_pow_two_pow_lt_sumSetProdRamsey`,
  `sumSetProdTowerConjecture_iff_iterExpTwo`, `sumSetProdTowerConjecture_iff_iterPow_ge_two`,
  `sumSetProdRamsey_iterExpTwo_bound_of_conjecture`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2408_11591

/-! ### 1. Exponential Bounds for Monochromatic Sums Equal to Products -/

/-- Double-exponential lower bound `2 ^ (2 ^ r) < sumEqProdRamsey r` for all `2 ≤ r`. -/
theorem two_pow_two_pow_lt_sumEqProdRamsey {r : ℕ} (hr : 2 ≤ r) :
    2 ^ (2 ^ r) < sumEqProdRamsey r :=
  two_pow_two_pow_lt_of_isSumEqProdRamsey hr (isSumEqProdRamsey_sumEqProdRamsey r)

/-- Two-sided exponential bounds `2 ^ (2 ^ r) < sumEqProdRamsey r < r ^ (r ^ (r ^ (3 * r)))`
for every `2 ≤ r`. -/
theorem sumEqProdRamsey_bounds {r : ℕ} (hr : 2 ≤ r) :
    2 ^ (2 ^ r) < sumEqProdRamsey r ∧ sumEqProdRamsey r < r ^ (r ^ (r ^ (3 * r))) :=
  ⟨two_pow_two_pow_lt_sumEqProdRamsey hr, sumEqProdRamsey_lt_tower hr⟩

/-- Any `r`-coloring of `{1, ..., r ^ (r ^ (r ^ (3 * r)))}` (`2 ≤ r`) contains a monochromatic
`{a, b, a + b, x, y, x * y}` with `a + b = x * y` and `2 ≤ x, y`. -/
theorem isSumEqProdRamsey_tower {r : ℕ} (hr : 2 ≤ r) :
    IsSumEqProdRamsey (r ^ (r ^ (r ^ (3 * r)))) r :=
  sumEqProdRamsey_le_iff.mp (le_of_lt (sumEqProdRamsey_lt_tower hr))

/-- Any `r`-coloring of `{1, ..., r ^ (r ^ (r ^ (3 * r)))}` (`2 ≤ r`) contains a monochromatic
unrestricted `{a, b, a + b, x, y, x * y}` with `a + b = x * y`. -/
theorem isSumEqProdUnrestrictedRamsey_tower {r : ℕ} (hr : 2 ≤ r) :
    IsSumEqProdUnrestrictedRamsey (r ^ (r ^ (r ^ (3 * r)))) r :=
  (isSumEqProdRamsey_tower hr).to_unrestricted

/-- General `(m, n)` Ramsey upper bound: for `1 ≤ m` and `1 ≤ n`, every `r`-coloring of
`{1, ..., R(n + 1; r ^ R(m + 1; r)) ^ R(m + 1; r)}` admits a monochromatic configuration
`{a_i, ∑ i, a_i, x_j, ∏ j, x_j}` with `∑ i, a_i = ∏ j, x_j`. -/
theorem general_sum_eq_prod_ramsey {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (r : ℕ)
    (c : Finset.Icc 1
      (cliqueRamseySymm (n + 1) (r ^ cliqueRamseySymm (m + 1) r) ^
        cliqueRamseySymm (m + 1) r) → Fin r) :
    HasMonoGeneralSumEqProd
      (cliqueRamseySymm (n + 1) (r ^ cliqueRamseySymm (m + 1) r) ^
        cliqueRamseySymm (m + 1) r) c m n :=
  exists_mono_general_sum_eq_prod hm hn r c

/-- Non-unit (`2 ≤ a_i, x_j`) general `(m, n)` Ramsey upper bound on
`{1, ..., (2 * R(n + 1; r ^ R(m + 1; r))) ^ R(m + 1; r)}` for `1 ≤ m` and `1 ≤ n`. -/
theorem general_sum_eq_prod_ramsey_ge_two {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (r : ℕ)
    (c : Finset.Icc 1
      ((2 * cliqueRamseySymm (n + 1) (r ^ cliqueRamseySymm (m + 1) r)) ^
        cliqueRamseySymm (m + 1) r) → Fin r) :
    ∃ (col : Fin r) (a : Fin n → ℕ) (x : Fin m → ℕ),
      (∀ i : Fin n, 2 ≤ a i) ∧
      (∀ j : Fin m, 2 ≤ x j) ∧
      ∑ i, a i = ∏ j, x j ∧
      ∃ hsub : generalSumEqProdSet a x ⊆
          Finset.Icc 1
            ((2 * cliqueRamseySymm (n + 1) (r ^ cliqueRamseySymm (m + 1) r)) ^
              cliqueRamseySymm (m + 1) r),
        ∀ z (hz : z ∈ generalSumEqProdSet a x), c ⟨z, hsub hz⟩ = col :=
  exists_mono_general_sum_eq_prod_ge (by decide) hm hn r c

/-- Two-sided exponential bounds for the unrestricted threshold `sumEqProdUnrestrictedRamsey r`
when `5 ≤ r`. -/
theorem sumEqProdUnrestrictedRamsey_bounds {r : ℕ} (hr : 5 ≤ r) :
    2 ^ (2 ^ r) < sumEqProdUnrestrictedRamsey r ∧
      sumEqProdUnrestrictedRamsey r < r ^ (r ^ (r ^ (3 * r))) :=
  ⟨two_pow_two_pow_lt_of_isSumEqProdUnrestrictedRamsey hr
      (isSumEqProdUnrestrictedRamsey_sumEqProdUnrestrictedRamsey r),
   sumEqProdUnrestrictedRamsey_lt_tower (by omega)⟩

/-! ### 2. Infinitary Bergelson--Hindman Monochromatic Sum-Equals-Product Theorem -/

/-- Every finite coloring of `ℕ+` contains a monochromatic six-element configuration
`{a, b, a + b, x, y, x * y}` with `a + b = x * y` and `2 ≤ x, y`. -/
theorem exists_mono_sumEqProd_pnat {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    ∃ (col : κ) (a b x y : ℕ+),
      2 ≤ (x : ℕ) ∧ 2 ≤ (y : ℕ) ∧ a + b = x * y ∧
        c a = col ∧ c b = col ∧ c (a + b) = col ∧
        c x = col ∧ c y = col ∧ c (x * y) = col := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let N : ℕ := sumEqProdRamsey (Fintype.card κ)
  let cFin : Finset.Icc 1 N → Fin (Fintype.card κ) :=
    fun u ↦ e (c ⟨u.1, (Finset.mem_Icc.mp u.2).1⟩)
  obtain ⟨colFin, a, b, x, y, hx2, hy2, heq, hsub, hcol⟩ :=
    hasMonoSumEqProd_iff.mp (isSumEqProdRamsey_iff.mp
      (isSumEqProdRamsey_sumEqProdRamsey (Fintype.card κ)) cFin)
  have ha_pos : 0 < a := (Finset.mem_Icc.mp (hsub (by simp))).1
  have hb_pos : 0 < b := (Finset.mem_Icc.mp (hsub (by simp))).1
  have hx_pos : 0 < x := by omega
  have hy_pos : 0 < y := by omega
  let aP : ℕ+ := ⟨a, ha_pos⟩
  let bP : ℕ+ := ⟨b, hb_pos⟩
  let xP : ℕ+ := ⟨x, hx_pos⟩
  let yP : ℕ+ := ⟨y, hy_pos⟩
  have hcolor : ∀ {z : ℕ} (hz : z ∈ sumEqProdSet a b x y) (hzpos : 0 < z),
      c ⟨z, hzpos⟩ = e.symm colFin := fun {z} hz hzpos ↦ by
    have hcz : e (c ⟨z, (Finset.mem_Icc.mp (hsub hz)).1⟩) = colFin := hcol z hz
    have hsub_eq : (⟨z, hzpos⟩ : ℕ+) = ⟨z, (Finset.mem_Icc.mp (hsub hz)).1⟩ := rfl
    rw [hsub_eq, ← e.symm_apply_apply (c ⟨z, (Finset.mem_Icc.mp (hsub hz)).1⟩), hcz]
  refine ⟨e.symm colFin, aP, bP, xP, yP, hx2, hy2, Subtype.ext heq, ?_⟩
  refine ⟨hcolor (by simp) ha_pos, hcolor (by simp) hb_pos,
    hcolor (z := a + b) (by simp) (Nat.add_pos_left ha_pos b),
    hcolor (by simp) hx_pos, hcolor (by simp) hy_pos,
    hcolor (z := x * y) (by simp) (Nat.mul_pos hx_pos hy_pos)⟩

/-- Every finite coloring of `ℕ` admits a monochromatic configuration
`sumEqProdSet a b x y` with `1 ≤ a, b`, `2 ≤ x, y`, and `a + b = x * y`. -/
theorem exists_mono_sumEqProd_nat {κ : Type*} [Finite κ] (c : ℕ → κ) :
    ∃ (col : κ) (a b x y : ℕ),
      1 ≤ a ∧ 1 ≤ b ∧ 2 ≤ x ∧ 2 ≤ y ∧ a + b = x * y ∧
        ∀ z ∈ sumEqProdSet a b x y, c z = col := by
  obtain ⟨col, a, b, x, y, hx2, hy2, heq, hca, hcb, hcab, hcx, hcy, hcxy⟩ :=
    exists_mono_sumEqProd_pnat (fun n : ℕ+ ↦ c n.1)
  refine ⟨col, a.1, b.1, x.1, y.1, a.pos, b.pos, hx2, hy2, congrArg PNat.val heq, ?_⟩
  intro z hz
  rcases mem_sumEqProdSet_iff.mp hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hca
  · exact hcb
  · exact hcab
  · exact hcx
  · exact hcy
  · exact hcxy

/-- Pairwise-distinct four-element Bergelson--Hindman formulation on `ℕ+`: every finite coloring of
`ℕ+` contains four pairwise distinct positive integers `a, b, x, y : ℕ+` (`card = 4`) with
`2 ≤ (x : ℕ)`, `2 ≤ (y : ℕ)`, `a + b = x * y`, and the full six-term configuration
`{a, b, a + b, x, y, x * y}` monochromatic. -/
theorem exists_mono_sum_eq_prod_pnat {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    ∃ (col : κ) (a b x y : ℕ+),
      ({a, b, x, y} : Finset ℕ+).card = 4 ∧
        2 ≤ (x : ℕ) ∧ 2 ≤ (y : ℕ) ∧ a + b = x * y ∧
        c a = col ∧ c b = col ∧ c (a + b) = col ∧
        c x = col ∧ c y = col ∧ c (x * y) = col := by
  obtain ⟨col, x₁, x₂, y₁, y₂, h1x₁, hx₁₂, hxy₁, _, hmono⟩ :=
    Combinatorics.exists_mono_sumSetProd_pnat_gt 1 c
  let a : ℕ+ := x₁ * (y₁ + y₂)
  let b : ℕ+ := x₂ * (y₁ + y₂)
  let x : ℕ+ := x₁ + x₂
  let y : ℕ+ := y₁ + y₂
  have hx2 : 2 ≤ (x : ℕ) := by
    have : 1 < (x₁ : ℕ) := h1x₁
    have : 1 ≤ (x₂ : ℕ) := x₂.pos
    change 2 ≤ (x₁ : ℕ) + (x₂ : ℕ); omega
  have hy2 : 2 ≤ (y : ℕ) := by
    have : 1 ≤ (y₁ : ℕ) := y₁.pos
    have : 1 ≤ (y₂ : ℕ) := y₂.pos
    change 2 ≤ (y₁ : ℕ) + (y₂ : ℕ); omega
  have hxy : x < y := by
    change (x₁ : ℕ) + (x₂ : ℕ) < (y₁ : ℕ) + (y₂ : ℕ)
    have h1 : (x₁ : ℕ) + (x₂ : ℕ) < (y₁ : ℕ) := hxy₁
    have h2 : 1 ≤ (y₂ : ℕ) := y₂.pos
    omega
  have hya : y < a := by
    change (y₁ : ℕ) + (y₂ : ℕ) < (x₁ : ℕ) * ((y₁ : ℕ) + (y₂ : ℕ))
    have hypos : 0 < (y₁ : ℕ) + (y₂ : ℕ) := Nat.add_pos_left y₁.pos _
    calc (y₁ : ℕ) + (y₂ : ℕ)
        = 1 * ((y₁ : ℕ) + (y₂ : ℕ)) := (one_mul _).symm
      _ < (x₁ : ℕ) * ((y₁ : ℕ) + (y₂ : ℕ)) := Nat.mul_lt_mul_of_pos_right h1x₁ hypos
  have hab_lt : a < b := by
    change (x₁ : ℕ) * ((y₁ : ℕ) + (y₂ : ℕ)) < (x₂ : ℕ) * ((y₁ : ℕ) + (y₂ : ℕ))
    exact Nat.mul_lt_mul_of_pos_right hx₁₂ (Nat.add_pos_left y₁.pos _)
  have hcard : ({a, b, x, y} : Finset ℕ+).card = 4 := by
    have hax : a ≠ x := (hxy.trans hya).ne'
    have hay : a ≠ y := hya.ne'
    have hbx : b ≠ x := ((hxy.trans hya).trans hab_lt).ne'
    have hby : b ≠ y := (hya.trans hab_lt).ne'
    have hne_ab : a ≠ b := hab_lt.ne
    have hne_xy : x ≠ y := hxy.ne
    rw [Finset.card_insert_of_notMem (by simp [hne_ab, hax, hay]),
      Finset.card_insert_of_notMem (by simp [hbx, hby]),
      Finset.card_pair hne_xy]
  have heq : a + b = x * y := by
    apply Subtype.ext
    change (x₁ : ℕ) * ((y₁ : ℕ) + (y₂ : ℕ)) + (x₂ : ℕ) * ((y₁ : ℕ) + (y₂ : ℕ)) =
      ((x₁ : ℕ) + (x₂ : ℕ)) * ((y₁ : ℕ) + (y₂ : ℕ))
    exact (Nat.add_mul (x₁ : ℕ) (x₂ : ℕ) ((y₁ : ℕ) + (y₂ : ℕ))).symm
  have hcol : ∀ u : ℕ+,
      (u : ℕ) ∈ Combinatorics.sumSetProdSet (x₁ : ℕ) (x₂ : ℕ) (y₁ : ℕ) (y₂ : ℕ) →
      c u = col := fun u hu ↦ by
    obtain ⟨_, hcu⟩ := hmono (u : ℕ) hu
    exact hcu
  refine ⟨col, a, b, x, y, hcard, hx2, hy2, heq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcol a (Combinatorics.mul_mem_sumSetProdSet
      (Combinatorics.fst_mem_sumTriple _ _) (Combinatorics.add_mem_sumTriple _ _))
  · exact hcol b (Combinatorics.mul_mem_sumSetProdSet
      (Combinatorics.snd_mem_sumTriple _ _) (Combinatorics.add_mem_sumTriple _ _))
  · rw [heq]
    exact hcol (x * y) (Combinatorics.mul_mem_sumSetProdSet
      (Combinatorics.add_mem_sumTriple _ _) (Combinatorics.add_mem_sumTriple _ _))
  · exact hcol x (Combinatorics.subset_sumSetProdSet_left _ _ _ _
      (Combinatorics.add_mem_sumTriple _ _))
  · exact hcol y (Combinatorics.subset_sumSetProdSet_right _ _ _ _
      (Combinatorics.add_mem_sumTriple _ _))
  · exact hcol (x * y) (Combinatorics.mul_mem_sumSetProdSet
      (Combinatorics.add_mem_sumTriple _ _) (Combinatorics.add_mem_sumTriple _ _))

/-! ### 3. Sumset-Product Finiteness, Comparison $H(r) \le B(r)$, and Tower Problem -/

/-- Finiteness of $B(r)$: for every `r : ℕ`, there exists `N` satisfying
`Combinatorics.IsSumSetProdRamsey N (Fin r)`. -/
theorem exists_isSumSetProdRamsey_fin (r : ℕ) :
    ∃ N : ℕ, Combinatorics.IsSumSetProdRamsey N (Fin r) :=
  Combinatorics.exists_isSumSetProdRamsey (Fin r)

/-- Least-element characterization of `Combinatorics.sumSetProdRamsey r`. -/
theorem isLeast_sumSetProdRamsey_fin (r : ℕ) :
    IsLeast {N : ℕ | Combinatorics.IsSumSetProdRamsey N (Fin r)}
      (Combinatorics.sumSetProdRamsey r) :=
  Combinatorics.isLeast_sumSetProdRamsey r

/-- Every monochromatic sumset-product witness `{x₁, x₂, x₁ + x₂} ∪ {y₁, y₂, y₁ + y₂} ∪ (X · Y)`
contains the monochromatic sum-equals-product witness with `a = x₁ * (y₁ + y₂)`,
`b = x₂ * (y₁ + y₂)`, `x = x₁ + x₂ ≥ 2`, and `y = y₁ + y₂ ≥ 2`. -/
theorem hasMonoSumEqProd_of_hasMonoSumSetProd {κ : Type*} {N : ℕ} {c : Finset.Icc 1 N → κ}
    (h : Combinatorics.HasMonoSumSetProd N c) : HasMonoSumEqProd N c := by
  rw [Combinatorics.hasMonoSumSetProd_iff] at h
  obtain ⟨col, x₁, x₂, y₁, y₂, hx₁, hx₂, hy₁, hy₂, hsub, hcol⟩ := h
  let a := x₁ * (y₁ + y₂)
  let b := x₂ * (y₁ + y₂)
  let x := x₁ + x₂
  let y := y₁ + y₂
  have hsub_sp : sumEqProdSet a b x y ⊆ Combinatorics.sumSetProdSet x₁ x₂ y₁ y₂ := by
    intro z hz
    rw [mem_sumEqProdSet_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Combinatorics.mul_mem_sumSetProdSet
        (Combinatorics.fst_mem_sumTriple x₁ x₂) (Combinatorics.add_mem_sumTriple y₁ y₂)
    · exact Combinatorics.mul_mem_sumSetProdSet
        (Combinatorics.snd_mem_sumTriple x₁ x₂) (Combinatorics.add_mem_sumTriple y₁ y₂)
    · have hab : a + b = (x₁ + x₂) * (y₁ + y₂) := (Nat.add_mul x₁ x₂ (y₁ + y₂)).symm
      rw [hab]
      exact Combinatorics.mul_mem_sumSetProdSet
        (Combinatorics.add_mem_sumTriple x₁ x₂) (Combinatorics.add_mem_sumTriple y₁ y₂)
    · exact Combinatorics.subset_sumSetProdSet_left x₁ x₂ y₁ y₂
        (Combinatorics.add_mem_sumTriple x₁ x₂)
    · exact Combinatorics.subset_sumSetProdSet_right x₁ x₂ y₁ y₂
        (Combinatorics.add_mem_sumTriple y₁ y₂)
    · exact Combinatorics.mul_mem_sumSetProdSet
        (Combinatorics.add_mem_sumTriple x₁ x₂) (Combinatorics.add_mem_sumTriple y₁ y₂)
  rw [hasMonoSumEqProd_iff]
  exact ⟨col, a, b, x, y, by omega, by omega, (Nat.add_mul x₁ x₂ (y₁ + y₂)).symm,
    Finset.Subset.trans hsub_sp hsub, fun z hz ↦ hcol z (hsub_sp hz)⟩

/-- Every sumset-product Ramsey horizon `N` for `Fin r` also satisfies `IsSumEqProdRamsey N r`. -/
theorem isSumEqProdRamsey_of_isSumSetProdRamsey {N r : ℕ}
    (h : Combinatorics.IsSumSetProdRamsey N (Fin r)) : IsSumEqProdRamsey N r := by
  rw [isSumEqProdRamsey_iff]
  intro c
  exact hasMonoSumEqProd_of_hasMonoSumSetProd (Combinatorics.isSumSetProdRamsey_iff.mp h c)

/-- Comparison `sumEqProdRamsey r ≤ Combinatorics.sumSetProdRamsey r` (`H(r) ≤ B(r)`) for all
`r : ℕ`. -/
theorem sumEqProdRamsey_le_sumSetProdRamsey (r : ℕ) :
    sumEqProdRamsey r ≤ Combinatorics.sumSetProdRamsey r :=
  sumEqProdRamsey_le_iff.mpr
    (isSumEqProdRamsey_of_isSumSetProdRamsey (Combinatorics.isSumSetProdRamsey_sumSetProdRamsey r))

/-- Comparison `sumEqProdUnrestrictedRamsey r ≤ Combinatorics.sumSetProdRamsey r` for all
`r : ℕ`. -/
theorem sumEqProdUnrestrictedRamsey_le_sumSetProdRamsey (r : ℕ) :
    sumEqProdUnrestrictedRamsey r ≤ Combinatorics.sumSetProdRamsey r :=
  le_trans (sumEqProdUnrestrictedRamsey_le_sumEqProdRamsey r)
    (sumEqProdRamsey_le_sumSetProdRamsey r)

/-- Strict double-exponential lower bound `2 ^ (2 ^ r) < Combinatorics.sumSetProdRamsey r` for all
`2 ≤ r`. -/
theorem two_pow_two_pow_lt_sumSetProdRamsey {r : ℕ} (hr : 2 ≤ r) :
    2 ^ (2 ^ r) < Combinatorics.sumSetProdRamsey r :=
  lt_of_lt_of_le (two_pow_two_pow_lt_sumEqProdRamsey hr) (sumEqProdRamsey_le_sumSetProdRamsey r)

/-- Equivalence between a fixed-height base-`2` exponential tower upper bound for
`Combinatorics.sumSetProdRamsey` and `Combinatorics.SumSetProdTowerConjecture`. -/
theorem sumSetProdTowerConjecture_iff_iterExpTwo :
    (∃ d : ℕ, ∀ r : ℕ, Combinatorics.sumSetProdRamsey r ≤ Nat.iterExpTwo d r) ↔
      Combinatorics.SumSetProdTowerConjecture :=
  Combinatorics.sumSetProdTowerConjecture_iff.symm

/-- Equivalence between a fixed-height base-`r` exponential tower upper bound for
`Combinatorics.sumSetProdRamsey` (`2 ≤ r`) and `Combinatorics.SumSetProdTowerConjecture`. -/
theorem sumSetProdTowerConjecture_iff_iterPow_ge_two :
    (∃ d : ℕ, ∀ r : ℕ, 2 ≤ r →
        Combinatorics.sumSetProdRamsey r ≤ Combinatorics.iterPow r d) ↔
      Combinatorics.SumSetProdTowerConjecture :=
  Combinatorics.sumSetProdTowerConjecture_iff_iterPow.symm

/-- Assuming `Combinatorics.SumSetProdTowerConjecture`, `Combinatorics.sumSetProdRamsey` is bounded
by a fixed-height base-`2` exponential tower. -/
theorem sumSetProdRamsey_iterExpTwo_bound_of_conjecture
    (h : Combinatorics.SumSetProdTowerConjecture) :
    ∃ d : ℕ, ∀ r : ℕ, Combinatorics.sumSetProdRamsey r ≤ Nat.iterExpTwo d r :=
  Combinatorics.sumSetProdTowerConjecture_iff.mp h

/-! ### 4. Boundary Cases, Counterexamples, and Non-Vacuity Witnesses -/

private lemma not_isSumEqProdUnrestrictedRamsey_zero (r : ℕ) :
    ¬ IsSumEqProdUnrestrictedRamsey 0 r := by
  rw [isSumEqProdUnrestrictedRamsey_iff]
  intro h
  let c0 : Finset.Icc 1 0 → Fin r := fun u ↦
    False.elim (by have := Finset.mem_Icc.mp u.2; omega)
  obtain ⟨_, a, b, x, y, _, hsub, _⟩ := hasMonoSumEqProdUnrestricted_iff.mp (h c0)
  have := Finset.mem_Icc.mp (hsub (by simp : a ∈ sumEqProdSet a b x y))
  omega

private lemma not_isSumEqProdUnrestrictedRamsey_one_one :
    ¬ IsSumEqProdUnrestrictedRamsey 1 1 := by
  rw [isSumEqProdUnrestrictedRamsey_iff]
  intro h
  obtain ⟨_, a, b, x, y, _, hsub, _⟩ := hasMonoSumEqProdUnrestricted_iff.mp (h (fun _ ↦ 0))
  have ha := Finset.mem_Icc.mp (hsub (by simp : a ∈ sumEqProdSet a b x y))
  have hb := Finset.mem_Icc.mp (hsub (by simp : b ∈ sumEqProdSet a b x y))
  have hab := Finset.mem_Icc.mp (hsub (by simp : a + b ∈ sumEqProdSet a b x y))
  omega

private lemma isSumEqProdUnrestrictedRamsey_two_one : IsSumEqProdUnrestrictedRamsey 2 1 := by
  rw [isSumEqProdUnrestrictedRamsey_iff]; intro c
  rw [hasMonoSumEqProdUnrestricted_iff]
  have hsub : sumEqProdSet 1 1 1 2 ⊆ Finset.Icc 1 2 := by
    intro z hz; rcases mem_sumEqProdSet_iff.mp hz with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨0, 1, 1, 1, 2, rfl, hsub, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Exact value `sumEqProdUnrestrictedRamsey 0 = 1`. -/
@[simp, grind =]
theorem sumEqProdUnrestrictedRamsey_zero : sumEqProdUnrestrictedRamsey 0 = 1 := by
  rw [sumEqProdUnrestrictedRamsey_def]
  have h10 : IsSumEqProdUnrestrictedRamsey 1 0 := isSumEqProdRamsey_one_zero_unr
  · apply le_antisymm (Nat.sInf_le h10)
    refine le_csInf ⟨1, h10⟩ fun N hN ↦ ?_
    rcases eq_or_ne N 0 with rfl | hN0
    · exact (not_isSumEqProdUnrestrictedRamsey_zero 0 hN).elim
    · omega
where
  isSumEqProdRamsey_one_zero_unr : IsSumEqProdUnrestrictedRamsey 1 0 := by
    rw [isSumEqProdUnrestrictedRamsey_iff]; intro c
    exact Fin.elim0 (c ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩)

/-- Exact value `sumEqProdUnrestrictedRamsey 1 = 2`, witnessed by `{1, 1, 2, 1, 2, 2}` with
`1 + 1 = 1 * 2`. -/
@[simp, grind =]
theorem sumEqProdUnrestrictedRamsey_one : sumEqProdUnrestrictedRamsey 1 = 2 := by
  rw [sumEqProdUnrestrictedRamsey_def]
  apply le_antisymm (Nat.sInf_le isSumEqProdUnrestrictedRamsey_two_one)
  refine le_csInf ⟨2, isSumEqProdUnrestrictedRamsey_two_one⟩ fun N hN ↦ ?_
  by_contra! hlt
  have h01 : N = 0 ∨ N = 1 := by omega
  rcases h01 with rfl | rfl
  · exact not_isSumEqProdUnrestrictedRamsey_zero 1 hN
  · exact not_isSumEqProdUnrestrictedRamsey_one_one hN

/-- Boundary failure at `r = 1`: `sumEqProdRamsey 1 = 4`, so both `2 ^ (2 ^ 1) < sumEqProdRamsey 1`
and `sumEqProdRamsey 1 < 1 ^ (1 ^ (1 ^ (3 * 1)))` fail. -/
theorem not_sumEqProdRamsey_bounds_one :
    ¬ (2 ^ (2 ^ 1) < sumEqProdRamsey 1) ∧
      ¬ (sumEqProdRamsey 1 < 1 ^ (1 ^ (1 ^ (3 * 1)))) := by
  rw [sumEqProdRamsey_one]
  decide

/-- Boundary failure at `r = 1` for the unrestricted threshold: `sumEqProdUnrestrictedRamsey 1 = 2`,
so both `2 ^ (2 ^ 1) < sumEqProdUnrestrictedRamsey 1` and
`sumEqProdUnrestrictedRamsey 1 < 1 ^ (1 ^ (1 ^ (3 * 1)))` fail. -/
theorem not_sumEqProdUnrestrictedRamsey_bounds_one :
    ¬ (2 ^ (2 ^ 1) < sumEqProdUnrestrictedRamsey 1) ∧
      ¬ (sumEqProdUnrestrictedRamsey 1 < 1 ^ (1 ^ (1 ^ (3 * 1)))) := by
  rw [sumEqProdUnrestrictedRamsey_one]
  decide

/-- No coloring satisfies `HasMonoGeneralSumEqProd N c m 0`, because the empty sum `0` lies
outside `{1, ..., N}`. -/
theorem not_hasMonoGeneralSumEqProd_zero_right {κ : Type*} {N : ℕ}
    (c : Finset.Icc 1 N → κ) (m : ℕ) : ¬ HasMonoGeneralSumEqProd N c m 0 := by
  rw [hasMonoGeneralSumEqProd_iff]
  rintro ⟨_, a, x, -, hsub, -⟩
  have hmem : (∑ i : Fin 0, a i) ∈ generalSumEqProdSet a x := by simp
  have hzero := Finset.mem_Icc.mp (hsub hmem)
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hzero
  omega

/-- No coloring satisfies `HasMonoGeneralSumEqProd N c 0 n` when `2 ≤ n`, because every entry
`a i` is at least `1`, forcing `∑ i, a i ≥ n ≥ 2 > 1 = ∏ j : Fin 0, x j`. -/
theorem not_hasMonoGeneralSumEqProd_zero_left {κ : Type*} {N : ℕ}
    (c : Finset.Icc 1 N → κ) {n : ℕ} (hn : 2 ≤ n) : ¬ HasMonoGeneralSumEqProd N c 0 n := by
  rw [hasMonoGeneralSumEqProd_iff]
  rintro ⟨_, a, x, heq, hsub, -⟩
  have ha1 : ∀ i : Fin n, 1 ≤ a i := fun i ↦
    (Finset.mem_Icc.mp (hsub (by simp))).1
  have hsum_ge : n ≤ ∑ i : Fin n, a i := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, a i := Finset.sum_le_sum fun i _ ↦ ha1 i
  simp only [Finset.univ_eq_empty, Finset.prod_empty] at heq
  omega

/-- Non-vacuous intended-domain witness: coloring `{2, 3, 4, 10, 12}` with `0` and all remaining
elements of `{1, ..., 12}` with `1` admits the pairwise distinct non-unit configuration
`a = 2, b = 10, a + b = 12, x = 3, y = 4` (`2 + 10 = 3 * 4`) in color `0`. -/
theorem exists_nondegenerate_sumEqProd_two_color_witness :
    let c : Finset.Icc 1 12 → Fin 2 := fun u ↦
      if u.1 = 2 ∨ u.1 = 3 ∨ u.1 = 4 ∨ u.1 = 10 ∨ u.1 = 12 then 0 else 1
    HasMonoSumEqProd 12 c ∧ (2 : ℕ) ≠ 10 ∧ (2 : ℕ) ≠ 12 ∧ (2 : ℕ) ≠ 3 ∧ (2 : ℕ) ≠ 4 ∧
      (10 : ℕ) ≠ 12 ∧ (10 : ℕ) ≠ 3 ∧ (10 : ℕ) ≠ 4 ∧ (12 : ℕ) ≠ 3 ∧ (12 : ℕ) ≠ 4 ∧ (3 : ℕ) ≠ 4 := by
  refine ⟨?_, by decide⟩
  rw [hasMonoSumEqProd_iff]
  have hsub : sumEqProdSet 2 10 3 4 ⊆ Finset.Icc 1 12 := by
    intro z hz
    rcases mem_sumEqProdSet_iff.mp hz with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨0, 2, 10, 3, 4, by decide, by decide, by decide, hsub, fun z hz ↦ ?_⟩
  rcases mem_sumEqProdSet_iff.mp hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Non-vacuity check at `r = 2`: `sumEqProdRamsey 2` jointly satisfies the two-sided bounds
`16 < sumEqProdRamsey 2 < 2 ^ (2 ^ 64)`. -/
theorem sumEqProdRamsey_two_nonvacuous_bounds :
    16 < sumEqProdRamsey 2 ∧ sumEqProdRamsey 2 < 2 ^ (2 ^ 64) := by
  have h := sumEqProdRamsey_bounds (r := 2) (by decide)
  rw [show (2 ^ (2 ^ 2) : ℕ) = 16 by decide, show 3 * 2 = 6 by decide,
    show (2 ^ 6 : ℕ) = 64 by decide] at h
  exact h

end Papers.arxiv_2408_11591
