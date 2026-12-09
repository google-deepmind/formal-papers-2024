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

public import Papers.arxiv_2406_12867.Prerequisites.RepresentationTheory.NicholsAlgebra.ClassicalSubdiagrams
public import Papers.arxiv_2406_12867.Prelims

/-!
# Section 2: Properties about Arithmetic GDD (`arXiv:2406.12867`)

Formalizes 100% of Section 2 (`Properties about arithmetic GDD`, `main.tex` L191–433) of Zhengtang
Tan and Shouchuan Zhang, *"Classification of quasi-affine Generalized Dynkin Diagrams with Rank 3
and Rank 2"* (`arXiv:2406.12867v1`):

* **Lemma 2.1 (`main.tex` L195–413)**: a generalized Dynkin diagram `D` of
  rank `n` is a classical GDD (`IsClassicalGDD D`, defined directly from connected induced
  sub-diagrams of Rows 1–10 of Heckenberger's Table C) if and only if `D` belongs to one of
  Classical Types 1–7 (`IsClassicalType1To7GDD D`), proved under standard Lean axioms alone (`0`
  megatheorems).
* **Individual Table C embeddings (`main.tex` L418–432)**: explicit sufficiency theorems
  `IsClassicalType1GDD.isClassicalGDD` through `IsClassicalType7GDD.isClassicalGDD` matching each
  case in the proof of Lemma 2.1.
* **Structural & arithmetic corollaries**: connectedness (`IsClassicalType1To7GDD.isConnected`),
  closure of `IsClassicalGDD` and `IsClassicalType1To7GDD` under connected induced sub-diagrams and
  connected single-vertex deletion (`main.tex` L164–165, L414), characterization of exceptional
  GDDs (`isExceptionalGDD_iff_not_isClassicalType1To7GDD`), arithmeticity of Classical Types 1–7
  in characteristic zero (`IsClassicalType1To7GDD.isArithmeticGDD`), sharpness of the primitive
  cube-root condition `q ≠ 1` in Type 4 (`not_isClassicalGDD_type4_at_one`), and an explicit
  unconditional witness over `ℚ` (`section1_nonvacuity_witness`).
-/

public section

open scoped Matrix
open NicholsAlgebra
open NicholsAlgebra.GeneralizedDynkinDiagram
open PaperLib.NicholsAlgebra
open PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram

namespace Papers.arxiv_2406_12867

/-! ### 1. Individual Table C sufficiency theorems for Classical Types 1–7 (`main.tex` L418–432) -/

/-- **Lemma 2.1 Sufficiency — Type 1 (`main.tex` L202–227, L418–419)**: every rank-`n` GDD (`n ≥ 2`)
of Classical Type 1 (`C_{n-1, q, S} —(q⁻²)— [q^2]`, `q^2 ≠ 1`) is a classical GDD via Row 7,
Row 9(1, 2), and Row 10(1) of Heckenberger's Table C. -/
theorem IsClassicalType1GDD.isClassicalGDD {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    {D : GDD n K} (h : IsClassicalType1GDD D) : IsClassicalGDD D := by
  rw [isClassicalType1GDD_iff] at h
  rw [isClassicalGDD_iff]
  exact (isClassicalType1To7_iff.mpr (Or.inl h)).isHeckenbergerClassical

/-- **Lemma 2.1 Sufficiency — Type 2 (`main.tex` L233–257, L421)**: every rank-`n` GDD (`n ≥ 2`) of
Classical Type 2 (`C_{n-1, q^2, S} —(q⁻²)— [q]`, `q^2 ≠ 1`) is a classical GDD via Row 3 and
Row 4(1) of Heckenberger's Table C. -/
theorem IsClassicalType2GDD.isClassicalGDD {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    {D : GDD n K} (h : IsClassicalType2GDD D) : IsClassicalGDD D := by
  rw [isClassicalType2GDD_iff] at h
  rw [isClassicalGDD_iff]
  exact (isClassicalType1To7_iff.mpr (Or.inr (Or.inl h))).isHeckenbergerClassical

/-- **Lemma 2.1 Sufficiency — Type 3 (`main.tex` L265–290, L423)**: every rank-`n` GDD (`n ≥ 2`) of
Classical Type 3 (`C_{n-1, q⁻², S} —(q^2)— [-q⁻¹]`, `q^2 ≠ 1`) is a classical GDD via Row 4(2)
(when `q^4 ≠ 1`) and Row 3 (when `q^4 = 1`) of Heckenberger's Table C. -/
theorem IsClassicalType3GDD.isClassicalGDD {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    {D : GDD n K} (h : IsClassicalType3GDD D) : IsClassicalGDD D := by
  rw [isClassicalType3GDD_iff] at h
  rw [isClassicalGDD_iff]
  exact (isClassicalType1To7_iff.mpr (Or.inr (Or.inr (Or.inl h)))).isHeckenbergerClassical

/-- **Lemma 2.1 Sufficiency — Type 4 (`main.tex` L297–323, L426)**: every rank-`n` GDD (`n ≥ 2`) of
Classical Type 4 (`C_{n-1, -q⁻¹, S} —(-q)— [q]`, `q ∈ R_3`) is a classical GDD via Rows 5–6 of
Heckenberger's Table C. -/
theorem IsClassicalType4GDD.isClassicalGDD {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    {D : GDD n K} (h : IsClassicalType4GDD D) : IsClassicalGDD D := by
  rw [isClassicalType4GDD_iff] at h
  rw [isClassicalGDD_iff]
  exact (isClassicalType1To7_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inl h))))).isHeckenbergerClassical

/-- **Lemma 2.1 Sufficiency — Type 5 (`main.tex` L331–355, L430)**: every rank-`n` GDD (`n ≥ 3`) of
Classical Type 5 (`C_{n-2, q, S}` with fork `(q⁻¹, q⁻¹, [q], [q], 1)`, `q ≠ 1`) is a classical GDD
via Row 8(1) and Row 10(3) of Heckenberger's Table C. -/
theorem IsClassicalType5GDD.isClassicalGDD {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    {D : GDD n K} (h : IsClassicalType5GDD D) : IsClassicalGDD D := by
  rw [isClassicalType5GDD_iff] at h
  rw [isClassicalGDD_iff]
  exact (isClassicalType1To7_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))).isHeckenbergerClassical

/-- **Lemma 2.1 Sufficiency — Type 6 (`main.tex` L363–397, L432)**: every rank-`n` GDD (`n ≥ 3`) of
Classical Type 6 (`C_{n-2, q, S}` with fork `(q⁻¹, q⁻¹, [-1], [-1], q^2)`, `q^2 ≠ 1`) is a
classical GDD via Row 9(3) and Row 10(2) of Heckenberger's Table C. -/
theorem IsClassicalType6GDD.isClassicalGDD {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    {D : GDD n K} (h : IsClassicalType6GDD D) : IsClassicalGDD D := by
  rw [isClassicalType6GDD_iff] at h
  rw [isClassicalGDD_iff]
  exact (isClassicalType1To7_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))).isHeckenbergerClassical

/-- **Lemma 2.1 Sufficiency — Type 7 (`main.tex` L405–407)**: every rank-`n` GDD (`n ≥ 1`) of
Classical Type 7 (`C_{n, q⁻¹, S}`, `q ≠ 1`) is a classical GDD via Rows 1–2 of Heckenberger's
Table C. -/
theorem IsClassicalType7GDD.isClassicalGDD {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    {D : GDD n K} (h : IsClassicalType7GDD D) : IsClassicalGDD D := by
  rw [isClassicalType7GDD_iff] at h
  rw [isClassicalGDD_iff]
  exact (isClassicalType1To7_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))).isHeckenbergerClassical

/-! ### 2. Lemma 2.1 (`main.tex` L195–433) and Section 2 consequences -/

/-- **Lemma 2.1 (`main.tex` L195–413)**: over an integral domain `K` (in
particular any field `K`), a generalized Dynkin diagram `D : GDD n K` is a classical GDD
(`IsClassicalGDD D`, i.e., connected and isomorphic to an induced sub-GDD of Rows 1–10 of
Heckenberger's Table C) if and only if `D` belongs to one of Classical Types 1–7
(`IsClassicalType1To7GDD D`). Proved under standard Lean axioms alone (`0` megatheorems). -/
theorem isClassicalGDD_iff_isClassicalType1To7GDD {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (D : GDD n K) :
    IsClassicalGDD D ↔ IsClassicalType1To7GDD D := by
  rw [isClassicalGDD_iff, isClassicalType1To7GDD_iff]
  exact isHeckenbergerClassical_iff_isClassicalType1To7 D

/-- Every GDD in Classical Types 1–7 is connected (`main.tex` L164–165, L195–407). -/
theorem IsClassicalType1To7GDD.isConnected {K : Type*} [CommRing K] {n : ℕ} {D : GDD n K}
    (h : IsClassicalType1To7GDD D) : D.IsConnected := by
  rw [isClassicalType1To7GDD_iff] at h
  exact h.isConnected

/-- **Sub-GDD Hereditariness of Classical GDDs (`main.tex` L164–165, L414)**: every connected
induced sub-GDD of a classical GDD is classical. -/
theorem IsClassicalGDD.induce_of_isConnected {K : Type*} [CommRing K] {n r : ℕ} {D : GDD n K}
    (hcl : IsClassicalGDD D) (f : Fin r ↪ Fin n) (hconn : (D.induce f).IsConnected) :
    IsClassicalGDD (D.induce f) := by
  rw [isClassicalGDD_iff] at hcl ⊢
  exact hcl.induce f hconn

/-- Omitting one vertex `k : Fin (n + 1)` from a classical GDD yields a classical GDD whenever the
resulting rank-`n` sub-GDD is connected. -/
theorem IsClassicalGDD.omitVertex_of_isConnected {K : Type*} [CommRing K] {n : ℕ}
    {D : GDD (n + 1) K} (hcl : IsClassicalGDD D) (k : Fin (n + 1))
    (hconn : (D.omitVertex k).IsConnected) :
    IsClassicalGDD (D.omitVertex k) := by
  rw [isClassicalGDD_iff] at hcl ⊢
  exact hcl.omitVertex k hconn

/-- Omitting one vertex `k : Fin (n + 1)` from a GDD in Classical Types 1–7 yields a GDD in
Classical Types 1–7 whenever the omitted sub-GDD remains connected. -/
theorem IsClassicalType1To7GDD.omitVertex {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    {D : GDD (n + 1) K} (h : IsClassicalType1To7GDD D) (k : Fin (n + 1))
    (hconn : (D.omitVertex k).IsConnected) :
    IsClassicalType1To7GDD (D.omitVertex k) := by
  rw [← isClassicalGDD_iff_isClassicalType1To7GDD] at h ⊢
  exact h.omitVertex_of_isConnected k hconn

/-- **Characterization of Exceptional GDDs via Types 1–7 (`main.tex` L165, L195)**: a GDD `D` is
exceptional (`IsExceptionalGDD D`) if and only if `D` is connected and does not belong to Classical
Types 1–7. -/
theorem isExceptionalGDD_iff_not_isClassicalType1To7GDD {K : Type*} [CommRing K] [IsDomain K]
    {n : ℕ} (D : GDD n K) :
    IsExceptionalGDD D ↔ D.IsConnected ∧ ¬ IsClassicalType1To7GDD D := by
  rw [isExceptionalGDD_iff, isClassicalGDD_iff_isClassicalType1To7GDD]

/-- **Arithmeticity of Classical Types 1–7 (`main.tex` Section 2)**: over a field `K` of
characteristic zero, every GDD belonging to Classical Types 1–7 is an arithmetic GDD. -/
theorem IsClassicalType1To7GDD.isArithmeticGDD {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {D : GDD n K} (h : IsClassicalType1To7GDD D) : IsArithmeticGDD D :=
  ((isClassicalGDD_iff_isClassicalType1To7GDD D).mpr h).isArithmeticGDD

/-- Every vertex of a classical GDD over a field of characteristic zero carries a scalar distinct
from `1`. -/
theorem IsClassicalGDD.vertexLabel_ne_one {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {D : GDD n K} (hcl : IsClassicalGDD D) (i : Fin n) : D.vertexLabel i ≠ 1 := by
  rw [isClassicalGDD_iff] at hcl
  exact hcl.vertexLabel_ne_one i

/-! ### 3. Sharpness of `q ∈ R_3` (`q ≠ 1`) in Classical Type 4 & Section 2 witness -/

/-- **Sharpness of `q ≠ 1` (`q ∈ R_3`, `main.tex` L183) in Classical Type 4 (`main.tex` L320)**:
over any field `K` of characteristic zero and any `n ≥ 2`, specializing the Type 4 formula
`C_{n-1, -q⁻¹, S} —(-q)— [q]` to the trivial cube root `q = 1` yields a connected GDD
`chainAttachRightGDD n (-1) S (-1) 1` whose right-endpoint vertex carries `1`, so it is neither a
classical GDD nor an arithmetic GDD. -/
theorem not_isClassicalGDD_type4_at_one {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (Fin (n - 1))) :
    (chainAttachRightGDD n (-1 : Kˣ) S (-1) 1).IsConnected ∧
      ¬ IsClassicalGDD (chainAttachRightGDD n (-1 : Kˣ) S (-1) 1) ∧
      ¬ IsArithmeticGDD (chainAttachRightGDD n (-1 : Kˣ) S (-1) 1) := by
  have hm1 : (-1 : Kˣ) ≠ 1 := by
    intro h; have hv : (-1 : K) = 1 := congrArg Units.val h; norm_num at hv
  have hv_last :
      (chainAttachRightGDD n (-1 : Kˣ) S (-1) 1).vertexLabel ⟨n - 1, by omega⟩ = 1 := by
    rw [chainAttachRightGDD_eq]
    exact chainAttachRight_vertexLabel_of_not_lt (-1) S (-1) 1 (by dsimp; omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [chainAttachRightGDD_eq]
    exact isConnected_chainAttachRight hn hm1 S hm1 1
  · intro hcl
    exact hcl.vertexLabel_ne_one ⟨n - 1, by omega⟩ hv_last
  · rw [isArithmeticGDD_iff]
    exact not_isArithmetic_of_vertexLabel_eq_one hv_last

/-- **Unconditional Section 2 Non-Vacuity Witness** (proved under standard Lean axioms alone, `0`
megatheorems): over `ℚ` with `u = 2`, concrete diagrams in Classical Types 1, 2, 3, 5, 6, and 7 are
simultaneously connected and classical GDDs (`IsClassicalGDD`), while `mkGDD2 2 2 2` is connected
and exceptional (`IsExceptionalGDD`). -/
theorem section1_nonvacuity_witness :
    let u : ℚˣ := Units.mk0 2 (by decide)
    IsClassicalGDD (chainAttachRightGDD 3 u ∅ (u⁻¹ ^ 2) (u ^ 2)) ∧
      IsClassicalGDD (chainAttachRightGDD 3 (u ^ 2) ∅ (u⁻¹ ^ 2) u) ∧
      IsClassicalGDD (chainAttachRightGDD 3 (u⁻¹ ^ 2) ∅ (u ^ 2) (-u⁻¹)) ∧
      IsClassicalGDD (chainAttachForkGDD 4 u ∅ u⁻¹ u⁻¹ u u 1) ∧
      IsClassicalGDD (chainAttachForkGDD 4 u ∅ u⁻¹ u⁻¹ (-1) (-1) (u ^ 2)) ∧
      IsClassicalGDD (simpleChainC 3 u⁻¹ ∅) ∧
      IsExceptionalGDD (mkGDD2 u u u) := by
  intro u
  have hu1 : u ≠ 1 := by
    intro h; have hv := congrArg Units.val h; norm_num [u] at hv
  have hu2 : (u : ℚ) ^ 2 ≠ 1 := by norm_num [u]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact IsClassicalType1GDD.isClassicalGDD
      (by rw [isClassicalType1GDD_iff, isClassicalType1_def]; exact ⟨by decide, u, ∅, hu2,
        IsIso.refl _⟩)
  · exact IsClassicalType2GDD.isClassicalGDD
      (by rw [isClassicalType2GDD_iff, isClassicalType2_def]; exact ⟨by decide, u, ∅, hu2,
        IsIso.refl _⟩)
  · exact IsClassicalType3GDD.isClassicalGDD
      (by rw [isClassicalType3GDD_iff, isClassicalType3_def]; exact ⟨by decide, u, ∅, hu2,
        IsIso.refl _⟩)
  · exact IsClassicalType5GDD.isClassicalGDD
      (by rw [isClassicalType5GDD_iff, isClassicalType5_def]; exact ⟨by decide, u, ∅, hu1,
        IsIso.refl _⟩)
  · exact IsClassicalType6GDD.isClassicalGDD
      (by rw [isClassicalType6GDD_iff, isClassicalType6_def]; exact ⟨by decide, u, ∅, hu2,
        IsIso.refl _⟩)
  · exact IsClassicalType7GDD.isClassicalGDD
      (by rw [isClassicalType7GDD_iff, isClassicalType7_def]; exact ⟨by decide, u, ∅, hu1,
        IsIso.refl _⟩)
  · rw [isExceptionalGDD_iff_not_isClassicalType1To7GDD, mkGDD2_eq]
    refine ⟨(isConnected_mkFin2_iff u u u).mpr hu1, ?_⟩
    have hmk_v : ∀ x : Fin 2, (mkFin2 u u u).vertexLabel x = u := by
      intro x; fin_cases x <;> simp
    have hmk_e : ∀ {x y : Fin 2}, x ≠ y → (mkFin2 u u u).edgeLabel x y = u := by
      intro x y hne; fin_cases x <;> fin_cases y <;> simp at hne ⊢
    have hiso_extract : ∀ {E₀ : GeneralizedDynkinDiagram (Fin 2) ℚˣ},
        (mkFin2 u u u).IsIso E₀ → E₀.vertexLabel 1 = u ∧ E₀.edgeLabel 0 1 = u := by
      intro E₀ hiso
      obtain ⟨e⟩ := isIso_iff.mp hiso.symm
      have hv1 : E₀.vertexLabel 1 = u := by rw [← e.vertexLabel_eq 1]; exact hmk_v (e.equiv 1)
      have hne01 : e.equiv 0 ≠ e.equiv 1 := fun h ↦ by
        have h01 : (0 : Fin 2) = 1 := e.equiv.injective h
        exact absurd h01 (by decide)
      have he01 : E₀.edgeLabel 0 1 = u := by
        rw [← e.edgeLabel_eq 0 1]; exact hmk_e hne01
      exact ⟨hv1, he01⟩
    rw [isClassicalType1To7GDD_iff, isClassicalType1To7_iff]
    rintro (h1 | h2 | h3 | h4 | h5 | h6 | h7)
    · rw [isClassicalType1_def] at h1
      rcases h1 with ⟨_, q, S, _, hiso⟩
      obtain ⟨hv1, he01⟩ := hiso_extract hiso
      rw [chainAttachRight_vertexLabel_of_not_lt _ _ _ _ (by decide)] at hv1
      have he_eq := chainAttachRight_edgeLabel_attach (n := 2) (by decide) q S (q⁻¹ ^ 2) (q ^ 2)
      change (chainAttachRight 2 q S (q⁻¹ ^ 2) (q ^ 2)).edgeLabel 0 1 = q⁻¹ ^ 2 at he_eq
      rw [he_eq] at he01
      have hprod : u * u = 1 := by
        calc u * u = (q ^ 2) * (q⁻¹ ^ 2) := congrArg₂ (· * ·) hv1.symm he01.symm
          _ = 1 := by rw [inv_pow, mul_inv_cancel]
      have hv := congrArg Units.val hprod; norm_num [u] at hv
    · rw [isClassicalType2_def] at h2
      rcases h2 with ⟨_, q, S, _, hiso⟩
      obtain ⟨hv1, he01⟩ := hiso_extract hiso
      rw [chainAttachRight_vertexLabel_of_not_lt _ _ _ _ (by decide)] at hv1
      have he_eq := chainAttachRight_edgeLabel_attach (n := 2) (by decide) (q ^ 2) S (q⁻¹ ^ 2) q
      change (chainAttachRight 2 (q ^ 2) S (q⁻¹ ^ 2) q).edgeLabel 0 1 = q⁻¹ ^ 2 at he_eq
      rw [he_eq, hv1] at he01
      have hv := congrArg Units.val he01; norm_num [u] at hv
    · rw [isClassicalType3_def] at h3
      rcases h3 with ⟨_, q, S, _, hiso⟩
      obtain ⟨hv1, he01⟩ := hiso_extract hiso
      rw [chainAttachRight_vertexLabel_of_not_lt _ _ _ _ (by decide)] at hv1
      have he_eq :=
        chainAttachRight_edgeLabel_attach (n := 2) (by decide) (q⁻¹ ^ 2) S (q ^ 2) (-q⁻¹)
      change (chainAttachRight 2 (q⁻¹ ^ 2) S (q ^ 2) (-q⁻¹)).edgeLabel 0 1 = q ^ 2 at he_eq
      rw [he_eq] at he01
      have hprod : u * (u ^ 2) = 1 := by
        calc u * (u ^ 2) = (q ^ 2) * ((-q⁻¹) ^ 2) :=
              congrArg₂ (· * ·) he01.symm (congrArg (· ^ 2) hv1.symm)
          _ = (q ^ 2) * (q⁻¹ ^ 2) := by simp [sq]
          _ = 1 := by rw [inv_pow, mul_inv_cancel]
      have hv := congrArg Units.val hprod; norm_num [u] at hv
    · rw [isClassicalType4_def] at h4
      rcases h4 with ⟨_, q, _, hq3, hiso⟩
      obtain ⟨hv1, _⟩ := hiso_extract hiso
      rw [chainAttachRight_vertexLabel_of_not_lt _ _ _ _ (by decide)] at hv1
      have hpow := hq3.pow_eq_one
      rw [hv1] at hpow
      norm_num [u] at hpow
    · rw [isClassicalType5_def] at h5; omega
    · rw [isClassicalType6_def] at h6; omega
    · rw [isClassicalType7_def] at h7
      rcases h7 with ⟨_, q, S, _, hiso⟩
      obtain ⟨hv1, he01⟩ := hiso_extract hiso
      rw [simpleChainGDD_vertexLabel_of_not_lt q⁻¹ S (by decide)] at hv1
      rw [simpleChainGDD_edgeLabel_succ q⁻¹ S rfl] at he01
      by_cases h1S : (1 : Fin 2) ∈ S
      · simp only [h1S, ↓reduceIte] at hv1
        have hv := congrArg Units.val hv1; norm_num [u] at hv
      · simp only [h1S, ↓reduceIte, inv_inv] at hv1 he01
        rw [he01] at hv1
        have hv := congrArg Units.val hv1; norm_num [u] at hv

end Papers.arxiv_2406_12867
