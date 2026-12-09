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

public import Papers.arxiv_2406_12867.Prelims
public import Papers.arxiv_2406_12867.Prerequisites.RepresentationTheory.NicholsAlgebra.RankThreeGluing
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Section 3: Quasi-Affine Nichols (Braided Lie) Algebras with Rank 3

Formalizes Section 3 (`Quasi-affine Nichols (Lie braided) Algebras with Rank 3`, `main.tex`
L435–166838, `Theorem 3.1`) of Zhengtang Tan and Shouchuan Zhang,
*"Classification of quasi-affine Generalized Dynkin Diagrams with Rank 3 and Rank 2"*
(`arXiv:2406.12867v1`).

## Mathematical structure and source discrepancy analysis

Section 3 classifies connected rank-3 quasi-affine generalized Dynkin diagrams (and hence rank-3
quasi-affine Nichols algebras `𝔅(V)` and braided Lie algebras `𝔏(V)` of diagonal type) by gluing
two-edge chains and three-edge cycles out of **39 canonical rank-2 arithmetic seed shapes** (`6.1`,
`8.1`–`8.5`, `9.1`–`9.3`, `10.1`–`10.3`, `11.1`, `12.1`–`12.3`, `13.1`–`13.4`, `14.1`–`14.2`,
`15.1`–`15.4`, `16.1`–`16.4`, `17.1`–`17.2`, `T2.1`, `T2.2`, `T4.1`, `T4.2`, `T7.1`, `T7.2`,
`T7.3`) and excluding rank-3 arithmetic diagrams.

1. **Completeness of the 39 Section-3 rank-2 seeds (`isRankTwoTableA1GDD_iff_isSection2Rank2Seed`,
   proved under standard Lean axioms alone)**: we prove that a rank-2 GDD belongs to Heckenberger's
   Table 1 (`IsRankTwoTableA1GDD`) if and only if it belongs to one of the 39 canonical Section-3
   seed families, verifying in particular that rank-2 Classical Types 1 and 3 reduce to `T2.1`,
   `T2.2`, `T7.1`, and `T7.2`.
2. **Exact rank-3 gluing, Table-A2 exclusion & Nichols / braided Lie algebra equivalences
   (`mainrank3_gluing_iff_not_isArithmetic`, `mainrank3_repaired_iff`,
   `mainrank3_nichols_and_braidedLie_gluing_iff`,
   `mainrank3_nichols_and_braidedLie_repaired_iff`)**: characterizes `IsQuasiAffineGDD D` on
   `GDD 3 K`, as well as quasi-affineness of `𝔅(V)` and `𝔏(V)` for connected finite-order rank-3
   braidings, in terms of chains/cycles glued from the 39 Section-3 rank-2 seeds with Heckenberger's
   rank-3 Table 2 (`IsRankThreeTableA2GDD`) excluded.
3. **Unconditional disproofs of literal printed items in `Theorem 3.1` and sharp local repairs
   (proved under standard Lean axioms alone)**:
   - `section2_standing_hypotheses_nonvacuous`: joint witness over `ℂ` (`[Field ℂ]`,
     `[CharZero ℂ]`, `[IsAlgClosed ℂ]`) of a connected finite-order rank-3 diagonal braiding
     realizing family `6.1.1`.
   - `t7_2_3_always_arithmetic`, `printed_T7_2_3_never_quasiAffine`, `disproof_printed_T7_2_3`:
     in printed item `T7.2.3` (`[q] —(q⁻¹)— [-1] —(μ⁻¹)— [μ]`, `μ ≠ 1, q^2 ≠ 1`, `except μ ≠ q`,
     `main.tex` L78053–78079), **every** parameter pair `(q, μ)` with `μ ≠ 1` and `q^2 ≠ 1` yields
     an arithmetic GDD ($D(2, 1; \alpha)$ when `q * μ ≠ 1` and a rank-3 simple chain when
     `q * μ = 1`), so zero instances are quasi-affine.
   - `disproof_printed_T7_3_3`, `IsRepairedT7_3_3`, `repaired_T7_3_3_isSection2GluedChain`,
     `repaired_T7_3_3_isQuasiAffineGDD_iff`, `repaired_T7_3_3_nonvacuous_quasiAffine`: printed item
     `T7.3.3` (`main.tex` L78780–78809) dropped Cases 4 (`μ⁻¹ = q`) and 5 (`q^2 = μ⁻¹`) from its
     own proof (`main.tex` L166443); at `q = exp(2πi/5) ∈ R_5, μ = q⁻¹`, the GDD is a rank-3 simple
     chain (arithmetic, not quasi-affine), while the repaired family glues from Section-3 seeds and
     admits an explicit quasi-affine witness over `ℚ`.
   - `disproof_printed_T7_3_11`, `repaired_T7_3_11_subset_T7_3_12`,
     `repaired_T7_3_11_isSection2GluedCycle`, `repaired_T7_3_11_isQuasiAffineGDD_iff`,
     `repaired_T7_3_11_nonvacuous_quasiAffine`: printed item `T7.3.11` (`main.tex` L79065–79096)
     omitted `λ * μ * q ≠ 1` (present on `T7.3.12`); at `q = exp(2πi/5) ∈ R_5, μ = -1, λ = -q⁻¹`,
     the GDD is the $D(2, 1; \alpha)$ triangle (arithmetic, not quasi-affine), while the repaired
     family embeds into `T7.3.12`, glues as a Section-3 cycle, and admits an explicit quasi-affine
     witness over `ℚ`.
   - `disproof_printed_T2_2_1` (`q = -1` disconnected witness) and `printed_T7_1_6_empty`
     (self-contradictory `-1 = q ∧ -1 ≠ q`).
   - `disproof_literal_mainrank3_sufficiency`: headline standard-Lean-axioms disproof of the literal
     sufficiency direction of `Theorem 3.1` over `ℂ` with finite-order connected braidings.
-/

public section

open scoped Matrix
open NicholsAlgebra
open NicholsAlgebra.GeneralizedDynkinDiagram
open PaperLib.NicholsAlgebra
open PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram

namespace Papers.arxiv_2406_12867

/-! ### 1. The 39 canonical Section-3 rank-2 seed families and Table 1 equivalence -/

/-- Section-3 seed `T2.1` (`Type 2 without -1`, `main.tex` L74680): `[q^2] —(q⁻²)— [q]` with
`q^2 ≠ 1`. -/
def IsSeedT2_1 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧ D.IsIso (mkGDD2 (q ^ 2) (q⁻¹ ^ 2) q)

@[simp]
theorem isSeedT2_1_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsSeedT2_1 D ↔ ∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧ D.IsIso (mkGDD2 (q ^ 2) (q⁻¹ ^ 2) q) := by rfl

/-- Section-3 seed `T2.2` (`Type 2 with -1`, `main.tex` L76146): `[-1] —(q⁻²)— [q]` with
`q^2 ≠ 1`. -/
def IsSeedT2_2 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧ D.IsIso (mkGDD2 (-1) (q⁻¹ ^ 2) q)

@[simp]
theorem isSeedT2_2_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsSeedT2_2 D ↔ ∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧ D.IsIso (mkGDD2 (-1) (q⁻¹ ^ 2) q) := by rfl

/-- Section-3 seed `T4.1` (`Type 4 without -1`, `main.tex` L76670): `[-q⁻¹] —(-q)— [q]` with
`q ∈ R_3`. -/
def IsSeedT4_1 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 3 q ∧ D.IsIso (mkGDD2 (-q⁻¹) (-q) q)

@[simp]
theorem isSeedT4_1_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsSeedT4_1 D ↔ ∃ q : Kˣ, IsPrimRoot 3 q ∧ D.IsIso (mkGDD2 (-q⁻¹) (-q) q) := by rfl

/-- Section-3 seed `T4.2` (`Type 4 with -1`, `main.tex` L76950): `[-1] —(-q)— [q]` with
`q ∈ R_3`. -/
def IsSeedT4_2 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 3 q ∧ D.IsIso (mkGDD2 (-1) (-q) q)

@[simp]
theorem isSeedT4_2_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsSeedT4_2 D ↔ ∃ q : Kˣ, IsPrimRoot 3 q ∧ D.IsIso (mkGDD2 (-1) (-q) q) := by rfl

/-- Section-3 seed `T7.1` (`Type 7 without -1`, `main.tex` L77130): `[q] —(q⁻¹)— [q]` with
`q ≠ 1`. -/
def IsSeedT7_1 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, q ≠ 1 ∧ D.IsIso (mkGDD2 q q⁻¹ q)

@[simp]
theorem isSeedT7_1_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsSeedT7_1 D ↔ ∃ q : Kˣ, q ≠ 1 ∧ D.IsIso (mkGDD2 q q⁻¹ q) := by rfl

/-- Section-3 seed `T7.2` (`Type 7 with one -1`, `main.tex` L78020): `[q] —(q⁻¹)— [-1]` with
`q^2 ≠ 1`. -/
def IsSeedT7_2 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧ D.IsIso (mkGDD2 q q⁻¹ (-1))

@[simp]
theorem isSeedT7_2_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsSeedT7_2 D ↔ ∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧ D.IsIso (mkGDD2 q q⁻¹ (-1)) := by rfl

/-- Section-3 seed `T7.3` (`Type 7 with two -1s`, `main.tex` L78740): `[-1] —(q⁻¹)— [-1]` with
`q^2 ≠ 1`. -/
def IsSeedT7_3 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧ D.IsIso (mkGDD2 (-1) q⁻¹ (-1))

@[simp]
theorem isSeedT7_3_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsSeedT7_3 D ↔ ∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧ D.IsIso (mkGDD2 (-1) q⁻¹ (-1)) := by rfl

/-- Union of the 30 sporadic cyclotomic rank-2 seeds (`8.1`–`8.5`, `9.1`–`9.3`, `10.1`–`10.3`,
`12.1`–`12.3`, `13.1`–`13.4`, `14.1`–`14.2`, `15.1`–`15.4`, `16.1`–`16.4`, `17.1`–`17.2`) used in
Section 3. -/
def IsSection2SporadicSeed {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  IsRow8GDD1 D ∨ IsRow8GDD2 D ∨ IsRow8GDD3 D ∨ IsRow8GDD4 D ∨ IsRow8GDD5 D ∨
    IsRow9GDD1 D ∨ IsRow9GDD2 D ∨ IsRow9GDD3 D ∨
    IsRow10GDD1 D ∨ IsRow10GDD2 D ∨ IsRow10GDD3 D ∨
    IsRow12GDD1 D ∨ IsRow12GDD2 D ∨ IsRow12GDD3 D ∨
    IsRow13GDD1 D ∨ IsRow13GDD2 D ∨ IsRow13GDD3 D ∨ IsRow13GDD4 D ∨
    IsRow14GDD1 D ∨ IsRow14GDD2 D ∨
    IsRow15GDD1 D ∨ IsRow15GDD2 D ∨ IsRow15GDD3 D ∨ IsRow15GDD4 D ∨
    IsRow16GDD1 D ∨ IsRow16GDD2 D ∨ IsRow16GDD3 D ∨ IsRow16GDD4 D ∨
    IsRow17GDD1 D ∨ IsRow17GDD2 D

@[simp]
theorem isSection2SporadicSeed_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsSection2SporadicSeed D ↔
      IsRow8GDD1 D ∨ IsRow8GDD2 D ∨ IsRow8GDD3 D ∨ IsRow8GDD4 D ∨ IsRow8GDD5 D ∨
        IsRow9GDD1 D ∨ IsRow9GDD2 D ∨ IsRow9GDD3 D ∨
        IsRow10GDD1 D ∨ IsRow10GDD2 D ∨ IsRow10GDD3 D ∨
        IsRow12GDD1 D ∨ IsRow12GDD2 D ∨ IsRow12GDD3 D ∨
        IsRow13GDD1 D ∨ IsRow13GDD2 D ∨ IsRow13GDD3 D ∨ IsRow13GDD4 D ∨
        IsRow14GDD1 D ∨ IsRow14GDD2 D ∨
        IsRow15GDD1 D ∨ IsRow15GDD2 D ∨ IsRow15GDD3 D ∨ IsRow15GDD4 D ∨
        IsRow16GDD1 D ∨ IsRow16GDD2 D ∨ IsRow16GDD3 D ∨ IsRow16GDD4 D ∨
        IsRow17GDD1 D ∨ IsRow17GDD2 D := by rfl

/-- Union of all 39 canonical rank-2 arithmetic seed shapes over which Section 3 (`main.tex`
L452–79133) constructs rank-3 chains and cycles. -/
def IsSection2Rank2Seed {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  IsRow6GDD1 D ∨ IsRow11GDD1 D ∨ IsSection2SporadicSeed D ∨
    IsSeedT2_1 D ∨ IsSeedT2_2 D ∨ IsSeedT4_1 D ∨ IsSeedT4_2 D ∨
    IsSeedT7_1 D ∨ IsSeedT7_2 D ∨ IsSeedT7_3 D

@[simp]
theorem isSection2Rank2Seed_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsSection2Rank2Seed D ↔
      IsRow6GDD1 D ∨ IsRow11GDD1 D ∨ IsSection2SporadicSeed D ∨
        IsSeedT2_1 D ∨ IsSeedT2_2 D ∨ IsSeedT4_1 D ∨ IsSeedT4_2 D ∨
        IsSeedT7_1 D ∨ IsSeedT7_2 D ∨ IsSeedT7_3 D := by rfl

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma mkFin2_swap_isIso {K : Type*} [CommRing K] (a e b : Kˣ) :
    (mkFin2 a e b).IsIso (mkFin2 b e a) := by
  rw [isIso_mkFin2_iff]
  exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

private lemma chainAttachRight_two_eq {K : Type*} [CommRing K] (q : Kˣ) (S : Finset (Fin 1))
    (eR dR : Kˣ) :
    chainAttachRight 2 q S eR dR = mkFin2 (if (0 : Fin 1) ∈ S then -1 else q) eR dR := by
  ext i j
  · rcases fin2_cases i with rfl | rfl
    · rw [chainAttachRight_vertexLabel_of_lt q S eR dR (by decide : (0 : Fin 2).1 < 2 - 1)]
      have h0 : (⟨(0 : Fin 2).1, by decide⟩ : Fin 1) = 0 := rfl
      rw [h0, simpleChainGDD_vertexLabel_of_not_lt q S (by decide)]
      simp
    · rw [chainAttachRight_vertexLabel_of_not_lt q S eR dR (by decide : ¬ (1 : Fin 2).1 < 2 - 1)]
      simp
  · rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · simp
    · rw [mkFin2_edgeLabel_zero_one]
      exact congrArg Units.val (chainAttachRight_edgeLabel_attach (by decide : 2 ≤ 2) q S eR dR)
    · rw [(chainAttachRight 2 q S eR dR).edgeLabel_symm, mkFin2_edgeLabel_one_zero]
      exact congrArg Units.val (chainAttachRight_edgeLabel_attach (by decide : 2 ≤ 2) q S eR dR)
    · simp

private lemma simpleChainGDD_two_eq {K : Type*} [CommRing K] (r : Kˣ) (S : Finset (Fin 2)) :
    simpleChainGDD 2 r S =
      let e0 := if (0 : Fin 2) ∈ S then r else r⁻¹
      let e1 := if (1 : Fin 2) ∈ S then r else r⁻¹
      mkFin2 (by classical exact if e0 = e1 then e1⁻¹ else -1) e1
        (if (1 : Fin 2) ∈ S then -1 else r) := by
  ext i j
  · rcases fin2_cases i with rfl | rfl
    · rw [simpleChainGDD_vertexLabel_of_lt r S (by decide : (0 : Fin 2).1 + 1 < 2),
        mkFin2_vertexLabel_zero]
      rfl
    · rw [simpleChainGDD_vertexLabel_of_not_lt r S (by decide : ¬ (1 : Fin 2).1 + 1 < 2)]
      simp
  · rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · simp
    · rw [simpleChainGDD_edgeLabel_succ r S (i := 0) (j := 1) rfl, mkFin2_edgeLabel_zero_one]
    · rw [(simpleChainGDD 2 r S).edgeLabel_symm,
        simpleChainGDD_edgeLabel_succ r S (i := 0) (j := 1) rfl, mkFin2_edgeLabel_one_zero]
    · simp

/-- In rank 2 over any field of characteristic zero, Classical Type 1 reduces to the Section-3
seeds `T2.1`, `T7.1`, and `T7.2` (explaining why Section 3 of `main.tex` needs no separate `T1`
subsection). -/
theorem classicalType1_rank2_to_seeds {K : Type*} [Field K] {D : GDD 2 K}
    (h : IsClassicalType1GDD D) :
    IsSeedT2_1 D ∨ IsSeedT7_1 D ∨ IsSeedT7_2 D := by
  rw [isClassicalType1GDD_iff, isClassicalType1_def] at h
  rcases h with ⟨_, q, S, hq2, hiso⟩
  rw [chainAttachRight_two_eq] at hiso
  by_cases h0 : (0 : Fin 1) ∈ S
  · simp only [h0, ↓reduceIte] at hiso
    have hu1 : q ^ 2 ≠ 1 := fun h1 ↦ hq2 (by simpa using congrArg Units.val h1)
    by_cases hum1 : (q ^ 2 : Kˣ) = -1
    · right; left
      refine ⟨-1, fun hm1 ↦ hu1 (hum1.trans hm1), hiso.trans ?_⟩
      have hinv : q⁻¹ ^ 2 = (-1 : Kˣ)⁻¹ := by rw [inv_pow, hum1]
      rw [mkGDD2_eq, hum1, hinv]
      exact IsIso.refl _
    · right; right
      have hsq : ((q ^ 2 : Kˣ) : K) ^ 2 ≠ 1 := by
        intro hsq1
        rcases sq_eq_one_iff.mp hsq1 with hpos | hneg
        · exact hu1 (Units.ext (by simpa using hpos))
        · exact hum1 (Units.ext (by simpa using hneg))
      refine ⟨q ^ 2, hsq, hiso.trans ?_⟩
      rw [mkGDD2_eq, inv_pow]
      exact mkFin2_swap_isIso (-1) ((q ^ 2)⁻¹) (q ^ 2)
  · left
    simp only [h0, ↓reduceIte] at hiso
    exact ⟨q, hq2, hiso.trans (mkFin2_swap_isIso q (q⁻¹ ^ 2) (q ^ 2))⟩

/-- In rank 2 over any field, Classical Type 3 reduces via `u = -q⁻¹` to the Section-3 seeds `T2.1`
and `T2.2` (explaining why Section 3 of `main.tex` needs no separate `T3` subsection). -/
theorem classicalType3_rank2_to_seeds {K : Type*} [Field K] {D : GDD 2 K}
    (h : IsClassicalType3GDD D) :
    IsSeedT2_1 D ∨ IsSeedT2_2 D := by
  rw [isClassicalType3GDD_iff, isClassicalType3_def] at h
  rcases h with ⟨_, q, S, hq2, hiso⟩
  rw [chainAttachRight_two_eq] at hiso
  let u : Kˣ := -q⁻¹
  have hu2 : (u : K) ^ 2 ≠ 1 := by
    dsimp [u]
    intro h1
    apply hq2
    have hinv : ((q : K) ^ 2)⁻¹ = 1 := by
      calc ((q : K) ^ 2)⁻¹ = ((q : K)⁻¹) ^ 2 := (inv_pow (q : K) 2).symm
        _ = (-(q : K)⁻¹) ^ 2 := by ring
        _ = 1 := by simpa using h1
    exact inv_eq_one.mp hinv
  have husq : u ^ 2 = q⁻¹ ^ 2 := by dsimp [u]; rw [neg_sq]
  have huinvsq : u⁻¹ ^ 2 = q ^ 2 := by dsimp [u]; simp
  by_cases h0 : (0 : Fin 1) ∈ S
  · right
    simp only [h0, ↓reduceIte] at hiso
    refine ⟨u, hu2, ?_⟩
    rw [mkGDD2_eq, huinvsq]
    exact hiso
  · left
    simp only [h0, ↓reduceIte] at hiso
    refine ⟨u, hu2, ?_⟩
    rw [mkGDD2_eq, husq, huinvsq]
    exact hiso

private lemma sporadicRow_iff_section2SporadicSeed {K : Type*} [CommRing K] (D : GDD 2 K) :
    IsTableA1SporadicRow D ↔ IsSection2SporadicSeed D := by
  have r8 : IsTableA1Row8 D ↔
      IsRow8GDD1 D ∨ IsRow8GDD2 D ∨ IsRow8GDD3 D ∨ IsRow8GDD4 D ∨ IsRow8GDD5 D := by
    simp only [isTableA1Row8_def, isRow8GDD1_iff, isRow8GDD2_iff, isRow8GDD3_iff, isRow8GDD4_iff,
      isRow8GDD5_iff, isPrimRoot_iff, and_or_left, exists_or]
  have r9 : IsTableA1Row9 D ↔ IsRow9GDD1 D ∨ IsRow9GDD2 D ∨ IsRow9GDD3 D := by
    simp only [isTableA1Row9_def, isRow9GDD1_iff, isRow9GDD2_iff, isRow9GDD3_iff,
      isPrimRoot_iff, and_or_left, exists_or]
  have r10 : IsTableA1Row10 D ↔ IsRow10GDD1 D ∨ IsRow10GDD2 D ∨ IsRow10GDD3 D := by
    simp only [isTableA1Row10_def, isRow10GDD1_iff, isRow10GDD2_iff, isRow10GDD3_iff,
      isPrimRoot_iff, and_or_left, exists_or]
  have r12 : IsTableA1Row12 D ↔ IsRow12GDD1 D ∨ IsRow12GDD2 D ∨ IsRow12GDD3 D := by
    simp only [isTableA1Row12_def, isRow12GDD1_iff, isRow12GDD2_iff, isRow12GDD3_iff,
      isPrimRoot_iff, and_or_left, exists_or]
  have r13 : IsTableA1Row13 D ↔
      IsRow13GDD1 D ∨ IsRow13GDD2 D ∨ IsRow13GDD3 D ∨ IsRow13GDD4 D := by
    simp only [isTableA1Row13_def, isRow13GDD1_iff, isRow13GDD2_iff, isRow13GDD3_iff,
      isRow13GDD4_iff, isPrimRoot_iff, and_or_left, exists_or]
  have r14 : IsTableA1Row14 D ↔ IsRow14GDD1 D ∨ IsRow14GDD2 D := by
    simp only [isTableA1Row14_def, isRow14GDD1_iff, isRow14GDD2_iff,
      isPrimRoot_iff, and_or_left, exists_or]
  have r15 : IsTableA1Row15 D ↔
      IsRow15GDD1 D ∨ IsRow15GDD2 D ∨ IsRow15GDD3 D ∨ IsRow15GDD4 D := by
    simp only [isTableA1Row15_def, isRow15GDD1_iff, isRow15GDD2_iff, isRow15GDD3_iff,
      isRow15GDD4_iff, isPrimRoot_iff, and_or_left, exists_or]
  have r16 : IsTableA1Row16 D ↔
      IsRow16GDD1 D ∨ IsRow16GDD2 D ∨ IsRow16GDD3 D ∨ IsRow16GDD4 D := by
    simp only [isTableA1Row16_def, isRow16GDD1_iff, isRow16GDD2_iff, isRow16GDD3_iff,
      isRow16GDD4_iff, isPrimRoot_iff, and_or_left, exists_or]
  have r17 : IsTableA1Row17 D ↔ IsRow17GDD1 D ∨ IsRow17GDD2 D := by
    simp only [isTableA1Row17_def, isRow17GDD1_iff, isRow17GDD2_iff,
      isPrimRoot_iff, and_or_left, exists_or]
  rw [isTableA1SporadicRow_iff, isSection2SporadicSeed_iff,
    r8, r9, r10, r12, r13, r14, r15, r16, r17]
  simp only [or_assoc]

/-- **Completeness of the 39 Section-3 Rank-2 Seeds (standard Lean axioms alone)**: over any field
`K` of characteristic zero, a rank-2 GDD `D` belongs to Heckenberger's Table 1
(`IsRankTwoTableA1GDD`) if and only if `D` belongs to one of the 39 canonical Section-3 seed
families (`IsSection2Rank2Seed`). -/
theorem isRankTwoTableA1GDD_iff_isSection2Rank2Seed {K : Type*} [Field K] [CharZero K]
    (D : GDD 2 K) :
    IsRankTwoTableA1GDD D ↔ IsSection2Rank2Seed D := by
  have hneg1 : (-1 : Kˣ) ≠ 1 := by
    intro h; have hv := congrArg Units.val h; norm_num at hv
  rw [isRankTwoTableA1GDD_iff, isHeckenbergerRankTwoGDD_iff, sporadicRow_iff_section2SporadicSeed]
  constructor
  · rintro (hcl | h6 | h11 | hspor)
    · rw [isClassicalType1To7_iff] at hcl
      rcases hcl with h1 | h2 | h3 | h4 | h5 | h6c | h7
      · rcases classicalType1_rank2_to_seeds (isClassicalType1GDD_iff.mpr h1) with ht | ht | ht
        · exact Or.inr (Or.inr (Or.inr (Or.inl ht)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht))))))))
      · rw [isClassicalType2_def] at h2
        rcases h2 with ⟨_, q, S, hq2, hiso⟩
        rw [chainAttachRight_two_eq] at hiso
        by_cases h0 : (0 : Fin 1) ∈ S <;> simp only [h0, ↓reduceIte] at hiso
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq2, hiso⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq2, hiso⟩)))
      · rcases classicalType3_rank2_to_seeds (isClassicalType3GDD_iff.mpr h3) with ht | ht
        · exact Or.inr (Or.inr (Or.inr (Or.inl ht)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht))))
      · rw [isClassicalType4_def] at h4
        rcases h4 with ⟨_, q, S, hq3, hiso⟩
        rw [chainAttachRight_two_eq] at hiso
        by_cases h0 : (0 : Fin 1) ∈ S <;> simp only [h0, ↓reduceIte] at hiso
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨q, isPrimRoot_iff.mpr hq3, hiso⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨q, isPrimRoot_iff.mpr hq3, hiso⟩)))))
      · rw [isClassicalType5_def] at h5; omega
      · rw [isClassicalType6_def] at h6c; omega
      · rw [isClassicalType7_def] at h7
        rcases h7 with ⟨_, q, S, hq1, hiso⟩
        by_cases hs0 : (0 : Fin 2) ∈ S <;> by_cases hs1 : (1 : Fin 2) ∈ S
        · have heq : simpleChainGDD 2 q⁻¹ S = mkFin2 q q⁻¹ (-1) := by
            rw [simpleChainGDD_two_eq]; dsimp only; simp [hs0, hs1]
          rw [heq] at hiso
          by_cases hqm1 : q = -1
          · subst hqm1
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨-1, hneg1, ?_⟩)))))))
            rwa [mkGDD2_eq]
          · have hsq : (q : K) ^ 2 ≠ 1 := by
              intro h1
              rcases sq_eq_one_iff.mp h1 with hp | hn
              · exact hq1 (Units.ext (by simpa using hp))
              · exact hqm1 (Units.ext (by simpa using hn))
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl ⟨q, hsq, ?_⟩))))))))
            rwa [mkGDD2_eq]
        · by_cases hqm1 : q = -1
          · subst hqm1
            have heq : simpleChainGDD 2 (-1 : Kˣ)⁻¹ S = mkGDD2 (-1) (-1)⁻¹ (-1) := by
              rw [simpleChainGDD_two_eq, mkGDD2_eq]; dsimp only; simp [hs0, hs1]
            rw [heq] at hiso
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨-1, hneg1, hiso⟩)))))))
          · have hsq : (q : K) ^ 2 ≠ 1 := by
              intro h1
              rcases sq_eq_one_iff.mp h1 with hp | hn
              · exact hq1 (Units.ext (by simpa using hp))
              · exact hqm1 (Units.ext (by simpa using hn))
            have hqq : q ≠ q⁻¹ := fun h ↦ hsq <| by
              rw [sq]; exact by simpa using congrArg Units.val (mul_eq_one_iff_eq_inv.mpr h)
            have hinv_sq : ((q⁻¹ : Kˣ) : K) ^ 2 ≠ 1 := by
              intro h1
              apply hsq
              have hinv1 : ((q : K) ^ 2)⁻¹ = 1 := by
                rw [← inv_pow]; simpa using h1
              exact inv_eq_one.mp hinv1
            have heq : simpleChainGDD 2 q⁻¹ S = mkFin2 (-1) q q⁻¹ := by
              rw [simpleChainGDD_two_eq]; dsimp only; simp [hs0, hs1, hqq.symm]
            rw [heq] at hiso
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl ⟨q⁻¹, hinv_sq, ?_⟩))))))))
            rw [mkGDD2_eq, inv_inv]
            exact hiso.trans (mkFin2_swap_isIso (-1) q q⁻¹)
        · by_cases hqm1 : q = -1
          · subst hqm1
            have heq : simpleChainGDD 2 (-1 : Kˣ)⁻¹ S = mkGDD2 (-1) (-1)⁻¹ (-1) := by
              rw [simpleChainGDD_two_eq, mkGDD2_eq]; dsimp only; simp [hs0, hs1]
            rw [heq] at hiso
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨-1, hneg1, hiso⟩)))))))
          · have hsq : (q : K) ^ 2 ≠ 1 := by
              intro h1
              rcases sq_eq_one_iff.mp h1 with hp | hn
              · exact hq1 (Units.ext (by simpa using hp))
              · exact hqm1 (Units.ext (by simpa using hn))
            have hqq : q ≠ q⁻¹ := fun h ↦ hsq <| by
              rw [sq]; exact by simpa using congrArg Units.val (mul_eq_one_iff_eq_inv.mpr h)
            have heq : simpleChainGDD 2 q⁻¹ S = mkGDD2 (-1) q⁻¹ (-1) := by
              rw [simpleChainGDD_two_eq, mkGDD2_eq]; dsimp only; simp [hs0, hs1, hqq]
            rw [heq] at hiso
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr ⟨q, hsq, hiso⟩))))))))
        · have heq : simpleChainGDD 2 q⁻¹ S = mkGDD2 q⁻¹ (q⁻¹)⁻¹ q⁻¹ := by
            rw [simpleChainGDD_two_eq, mkGDD2_eq]; dsimp only; simp [hs0, hs1]
          rw [heq] at hiso
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨q⁻¹, inv_ne_one.mpr hq1, hiso⟩)))))))
    · exact Or.inl (isRow6GDD1_iff.mpr h6)
    · exact Or.inr (Or.inl (isRow11GDD1_iff.mpr h11))
    · exact Or.inr (Or.inr (Or.inl hspor))
  · rintro (h6 | h11 | hspor | ht21 | ht22 | ht41 | ht42 | ht71 | ht72 | ht73)
    · exact Or.inr (Or.inl (isRow6GDD1_iff.mp h6))
    · exact Or.inr (Or.inr (Or.inl (isRow11GDD1_iff.mp h11)))
    · exact Or.inr (Or.inr (Or.inr hspor))
    · rcases ht21 with ⟨q, hq2, hiso⟩
      refine Or.inl (isClassicalType1To7_iff.mpr (Or.inr (Or.inl ?_)))
      rw [isClassicalType2_def]
      refine ⟨by decide, q, ∅, hq2, ?_⟩
      rwa [chainAttachRight_two_eq]
    · rcases ht22 with ⟨q, hq2, hiso⟩
      refine Or.inl (isClassicalType1To7_iff.mpr (Or.inr (Or.inl ?_)))
      rw [isClassicalType2_def]
      refine ⟨by decide, q, {0}, hq2, ?_⟩
      simpa [chainAttachRight_two_eq] using hiso
    · rcases ht41 with ⟨q, hq3, hiso⟩
      refine Or.inl (isClassicalType1To7_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
      rw [isClassicalType4_def]
      refine ⟨by decide, q, ∅, isPrimRoot_iff.mp hq3, ?_⟩
      rwa [chainAttachRight_two_eq]
    · rcases ht42 with ⟨q, hq3, hiso⟩
      refine Or.inl (isClassicalType1To7_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
      rw [isClassicalType4_def]
      refine ⟨by decide, q, {0}, isPrimRoot_iff.mp hq3, ?_⟩
      simpa [chainAttachRight_two_eq] using hiso
    · rcases ht71 with ⟨q, hq1, hiso⟩
      refine Or.inl (isClassicalType1To7_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))))
      rw [isClassicalType7_def]
      refine ⟨by decide, q⁻¹, ∅, inv_ne_one.mpr hq1, ?_⟩
      simpa [simpleChainGDD_two_eq] using hiso
    · rcases ht72 with ⟨q, hq2, hiso⟩
      have hq1 : q ≠ 1 := fun h ↦ hq2 (by rw [h]; simp)
      refine Or.inl (isClassicalType1To7_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))))
      rw [isClassicalType7_def]
      refine ⟨by decide, q, Finset.univ, hq1, ?_⟩
      simpa [simpleChainGDD_two_eq] using hiso
    · rcases ht73 with ⟨q, hq2, hiso⟩
      have hq1 : q ≠ 1 := fun h ↦ hq2 (by rw [h]; simp)
      have hqq : q ≠ q⁻¹ := fun h ↦ hq2 <| by
        rw [sq]; exact by simpa using congrArg Units.val (mul_eq_one_iff_eq_inv.mpr h)
      refine Or.inl (isClassicalType1To7_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))))
      rw [isClassicalType7_def]
      refine ⟨by decide, q, {1}, hq1, ?_⟩
      have hs0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
      have hs1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
      rw [simpleChainGDD_two_eq]
      dsimp only
      simpa [hs0, hs1, hqq] using hiso

/-! ### 2. Glued rank-3 chains/cycles and Nichols / braided Lie algebra equivalences -/

/-- A rank-3 GDD `D` is a *Section-3 glued chain* when `D` is isomorphic to a connected two-edge
chain `[d₀] —(e₀₁)— [d₁] —(e₁₂)— [d₂]` whose left and right rank-2 sub-diagrams belong to the 39
Section-3 seed families (`IsSection2Rank2Seed`). -/
def IsSection2GluedChain {K : Type*} [CommRing K] (D : GDD 3 K) : Prop :=
  ∃ d₀ e₀₁ d₁ e₁₂ d₂ : Kˣ,
    e₀₁ ≠ 1 ∧ e₁₂ ≠ 1 ∧
      IsSection2Rank2Seed (mkGDD2 d₀ e₀₁ d₁) ∧
      IsSection2Rank2Seed (mkGDD2 d₁ e₁₂ d₂) ∧
      D.IsIso (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂)

@[simp]
theorem isSection2GluedChain_iff {K : Type*} [CommRing K] {D : GDD 3 K} :
    IsSection2GluedChain D ↔
      ∃ d₀ e₀₁ d₁ e₁₂ d₂ : Kˣ,
        e₀₁ ≠ 1 ∧ e₁₂ ≠ 1 ∧
          IsSection2Rank2Seed (mkGDD2 d₀ e₀₁ d₁) ∧
          IsSection2Rank2Seed (mkGDD2 d₁ e₁₂ d₂) ∧
          D.IsIso (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂) := by rfl

/-- A rank-3 GDD `D` is a *Section-3 glued cycle* when `D` is isomorphic to a three-edge triangle
`mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂` (`e₀₁, e₁₂, e₀₂ ≠ 1`) whose three edge rank-2 sub-diagrams belong
to the 39 Section-3 seed families (`IsSection2Rank2Seed`). -/
def IsSection2GluedCycle {K : Type*} [CommRing K] (D : GDD 3 K) : Prop :=
  ∃ d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : Kˣ,
    e₀₁ ≠ 1 ∧ e₁₂ ≠ 1 ∧ e₀₂ ≠ 1 ∧
      IsSection2Rank2Seed (mkGDD2 d₀ e₀₁ d₁) ∧
      IsSection2Rank2Seed (mkGDD2 d₁ e₁₂ d₂) ∧
      IsSection2Rank2Seed (mkGDD2 d₀ e₀₂ d₂) ∧
      D.IsIso (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂)

@[simp]
theorem isSection2GluedCycle_iff {K : Type*} [CommRing K] {D : GDD 3 K} :
    IsSection2GluedCycle D ↔
      ∃ d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : Kˣ,
        e₀₁ ≠ 1 ∧ e₁₂ ≠ 1 ∧ e₀₂ ≠ 1 ∧
          IsSection2Rank2Seed (mkGDD2 d₀ e₀₁ d₁) ∧
          IsSection2Rank2Seed (mkGDD2 d₁ e₁₂ d₂) ∧
          IsSection2Rank2Seed (mkGDD2 d₀ e₀₂ d₂) ∧
          D.IsIso (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂) := by rfl

/-- Section-3 glued chains and Section-3 glued cycles are mutually exclusive up to GDD
isomorphism. -/
theorem not_isSection2GluedChain_and_cycle {K : Type*} [CommRing K] (D : GDD 3 K) :
    ¬ (IsSection2GluedChain D ∧ IsSection2GluedCycle D) := by
  rintro ⟨⟨d₀, e₀₁, d₁, e₁₂, d₂, _, _, _, _, hiso1⟩,
    ⟨c₀, c₁, c₂, f₀₁, f₁₂, f₀₂, hf01, hf12, hf02, _, _, _, hiso2⟩⟩
  exact not_isIso_mkChain3_mkCycle3 hf01 hf12 hf02 (hiso1.symm.trans hiso2)

/-- **Section 3 Gluing Characterization of Rank-3 Quasi-Affine GDDs**: over a field `K` of
characteristic zero, a rank-3 GDD `D` is quasi-affine if and only if `D` is glued as a chain or
cycle from the 39 Section-3 rank-2 seeds and `D` itself is not arithmetic. -/
theorem mainrank3_gluing_iff_not_isArithmetic {K : Type*} [Field K] [CharZero K] (D : GDD 3 K) :
    IsQuasiAffineGDD D ↔
      (IsSection2GluedChain D ∨ IsSection2GluedCycle D) ∧ ¬ IsArithmeticGDD D := by
  rw [isQuasiAffineGDD_iff, isArithmeticGDD_iff, isQuasiAffine_fin3_gluing_iff_not_isArithmetic,
    and_comm]
  refine and_congr ?_ Iff.rfl
  simp only [isTableA1GluedChain_iff, isTableA1GluedCycle_iff,
    isSection2GluedChain_iff, isSection2GluedCycle_iff,
    ← isRankTwoTableA1GDD_iff_isSection2Rank2Seed, isRankTwoTableA1GDD_iff, mkGDD2_eq]

/-- Quasi-affine Nichols algebra property (`main.tex` L168–173, L438): `NicholsAlgebra` of
`valMatrix q` is infinite-dimensional over `K`, whereas every proper principal submatrix
`q.submatrix f f` (`¬ Function.Surjective f`) has finite-dimensional Nichols algebra. -/
def IsQuasiAffineNicholsAlgebra {K : Type*} [Field K] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) Kˣ) : Prop :=
  ¬ Module.Finite K (NicholsAlgebra (valMatrix q)) ∧
    ∀ {m : ℕ} (f : Fin m ↪ Fin n), ¬ Function.Surjective f →
      Module.Finite K (NicholsAlgebra (valMatrix (q.submatrix f f)))

@[simp]
theorem isQuasiAffineNicholsAlgebra_iff {K : Type*} [Field K] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) Kˣ} :
    IsQuasiAffineNicholsAlgebra q ↔
      ¬ Module.Finite K (NicholsAlgebra (valMatrix q)) ∧
        ∀ {m : ℕ} (f : Fin m ↪ Fin n), ¬ Function.Surjective f →
          Module.Finite K (NicholsAlgebra (valMatrix (q.submatrix f f))) := by rfl

/-- Quasi-affine braided Lie algebra property (`main.tex` L168–173, L438):
`nicholsBraidedLieAlgebra (valMatrix q)` (`𝔏(V)`) is infinite-dimensional over `K`, whereas every
proper principal submatrix `q.submatrix f f` (`¬ Function.Surjective f`) has finite-dimensional
braided Lie algebra. -/
def IsQuasiAffineBraidedLieAlgebra {K : Type*} [Field K] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) Kˣ) : Prop :=
  ¬ Module.Finite K (nicholsBraidedLieAlgebra (valMatrix q)) ∧
    ∀ {m : ℕ} (f : Fin m ↪ Fin n), ¬ Function.Surjective f →
      Module.Finite K (nicholsBraidedLieAlgebra (valMatrix (q.submatrix f f)))

@[simp]
theorem isQuasiAffineBraidedLieAlgebra_iff {K : Type*} [Field K] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) Kˣ} :
    IsQuasiAffineBraidedLieAlgebra q ↔
      ¬ Module.Finite K (nicholsBraidedLieAlgebra (valMatrix q)) ∧
        ∀ {m : ℕ} (f : Fin m ↪ Fin n), ¬ Function.Surjective f →
          Module.Finite K (nicholsBraidedLieAlgebra (valMatrix (q.submatrix f f))) := by rfl

private lemma fin2_to_fin3_not_surjective (f : Fin 2 ↪ Fin 3) : ¬ Function.Surjective f := by
  intro hsurj
  have hle := Fintype.card_le_of_surjective f hsurj
  norm_num at hle

/-- **Section 3 Rank-3 Quasi-Affine Nichols & Braided Lie Algebra Equivalences (`main.tex`
L438–442)**: for any connected diagonal braiding `q : Matrix (Fin 3) (Fin 3) Kˣ` over a field `K`
of characteristic zero whose entries have finite multiplicative order:
1. `IsQuasiAffineBraiding q ↔ IsQuasiAffineNicholsAlgebra q`;
2. `IsQuasiAffineBraiding q ↔ IsQuasiAffineBraidedLieAlgebra q`;
3. `IsQuasiAffineBraiding q ↔ (IsSection2GluedChain (gddOfBraiding q) ∨
     IsSection2GluedCycle (gddOfBraiding q)) ∧ ¬ IsArithmeticGDD (gddOfBraiding q)`. -/
theorem mainrank3_nichols_and_braidedLie_gluing_iff {K : Type*} [Field K] [CharZero K]
    (q : Matrix (Fin 3) (Fin 3) Kˣ)
    (hconn : (gddOfBraiding q).IsConnected)
    (hord : ∀ i j : Fin 3, IsOfFinOrder (q i j)) :
    (IsQuasiAffineBraiding q ↔ IsQuasiAffineNicholsAlgebra q) ∧
      (IsQuasiAffineBraiding q ↔ IsQuasiAffineBraidedLieAlgebra q) ∧
      (IsQuasiAffineBraiding q ↔
        (IsSection2GluedChain (gddOfBraiding q) ∨ IsSection2GluedCycle (gddOfBraiding q)) ∧
          ¬ IsArithmeticGDD (gddOfBraiding q)) := by
  have h12 : IsQuasiAffineBraiding q ↔ IsQuasiAffineNicholsAlgebra q := by
    constructor
    · intro hqa
      have hsub := quasiAffineBraiding_infinite_and_proper_sub_finite hqa hord
      exact ⟨hsub.1, fun f hns ↦ (hsub.2.2 f hns).1⟩
    · rintro ⟨hinf, hproper⟩
      rw [isQuasiAffineBraiding_iff, isQuasiAffine_fin_succ_iff (by decide : 1 ≤ 2)]
      refine ⟨hconn, fun harith ↦ hinf ?_, fun k ↦ ?_⟩
      · rw [isArithmetic_ofBraiding_iff] at harith
        exact heckenberger_finite_nicholsAlgebra_of_isArithmetic q harith
          (fun w i ↦ isOfFinOrder_reflMatrixWord hord w i i)
      · have hfin := hproper (Fin.succAboveEmb k) (fin2_to_fin3_not_surjective _)
        have harith_sub := isArithmeticBraiding_of_finite_nicholsAlgebra _ hfin
        rw [omitVertex_def, ← ofBraiding_submatrix, isArithmetic_ofBraiding_iff]
        exact harith_sub
  have h13 : IsQuasiAffineBraiding q ↔ IsQuasiAffineBraidedLieAlgebra q := by
    constructor
    · intro hqa
      have hsub := quasiAffineBraiding_infinite_and_proper_sub_finite hqa hord
      exact ⟨hsub.2.1, fun f hns ↦ (hsub.2.2 f hns).2⟩
    · rintro ⟨hinfL, hproperL⟩
      rw [isQuasiAffineBraiding_iff, isQuasiAffine_fin_succ_iff (by decide : 1 ≤ 2)]
      refine ⟨hconn, fun harith ↦ hinfL ?_, fun k ↦ ?_⟩
      · rw [isArithmetic_ofBraiding_iff] at harith
        exact finite_nicholsBraidedLieAlgebra_of_finite _
          (heckenberger_finite_nicholsAlgebra_of_isArithmetic q harith
            (fun w i ↦ isOfFinOrder_reflMatrixWord hord w i i))
      · -- First check whether `omitVertex k` is connected or disconnected.
        let fk : Fin 2 ↪ Fin 3 := Fin.succAboveEmb k
        have hfin_k := hproperL fk (fin2_to_fin3_not_surjective fk)
        have hsub_ord : ∀ a b : Fin 2, IsOfFinOrder (q.submatrix fk fk a b) :=
          fun a b ↦ hord (fk a) (fk b)
        by_cases hc_sub : (ofBraiding (q.submatrix fk fk)).IsConnected
        · have harith_k := (nicholsBraidedLie_finite_iff_isArithmeticGDD (by decide : 2 ≤ 2)
            (q.submatrix fk fk) hc_sub hsub_ord).mp hfin_k
          rw [omitVertex_def, ← ofBraiding_submatrix]
          exact isArithmeticGDD_iff.mp harith_k
        · -- `omitVertex k` is disconnected (`edgeLabel = 1`), so we prove `q u u ≠ 1` for every
          -- vertex `u : Fin 3` by picking a neighbor `v` of `u` in the connected graph of `q`.
          have hdiag_ne : ∀ u : Fin 3, q u u ≠ 1 := by
            intro u
            have hex_adj : ∃ v : Fin 3, u ≠ v ∧ (ofBraiding q).edgeLabel u v ≠ 1 := by
              by_contra hnone
              push Not at hnone
              have hu_ne : ∃ w : Fin 3, u ≠ w :=
                if h0 : u = 0 then ⟨1, h0.symm ▸ by decide⟩ else ⟨0, h0⟩
              rcases hu_ne with ⟨w, huw⟩
              rw [gddOfBraiding_eq, isConnected_iff] at hconn
              obtain ⟨p⟩ := hconn.preconnected u w
              cases p with
              | nil => exact huw rfl
              | @cons _ v _ hadj _ =>
                rw [graph_adj] at hadj
                by_cases huv : u = v
                · subst huv; exact hadj ((ofBraiding q).edgeLabel_self u)
                · exact hadj (hnone v huv)
            rcases hex_adj with ⟨v, huv, hedge⟩
            let fuv : Fin 2 ↪ Fin 3 :=
              ⟨![u, v], fun a b hab ↦ by
                rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
                · rfl
                · exact absurd (by simpa using hab) huv
                · exact absurd (by simpa using hab.symm) huv
                · rfl⟩
            have hf0 : fuv 0 = u := rfl
            have hf1 : fuv 1 = v := rfl
            have hc_uv : (ofBraiding (q.submatrix fuv fuv)).IsConnected := by
              rw [ofBraiding_submatrix, isConnected_fin2_iff, induce_edgeLabel, hf0, hf1]
              exact hedge
            have hfin_uv := hproperL fuv (fin2_to_fin3_not_surjective fuv)
            have har_uv := (nicholsBraidedLie_finite_iff_isArithmeticGDD (by decide : 2 ≤ 2)
              (q.submatrix fuv fuv) hc_uv (fun a b ↦ hord (fuv a) (fuv b))).mp hfin_uv
            have hv0 := (isArithmeticGDD_iff.mp har_uv).vertexLabel_ne_one 0
            rw [ofBraiding_vertexLabel, Matrix.submatrix_apply, hf0] at hv0
            exact hv0
          rw [omitVertex_def, ← ofBraiding_submatrix]
          have he01 : (ofBraiding (q.submatrix fk fk)).edgeLabel 0 1 = 1 := by
            by_contra hne
            exact hc_sub ((isConnected_fin2_iff _).mpr hne)
          rw [eq_mkFin2 (ofBraiding (q.submatrix fk fk)), he01]
          exact (isArithmetic_mkFin2_one_iff _ _).mpr
            ⟨by simpa using hdiag_ne (fk 0), by simpa using hdiag_ne (fk 1)⟩
  refine ⟨h12, h13, ?_⟩
  rw [isQuasiAffineBraiding_iff, ← gddOfBraiding_eq, ← isQuasiAffineGDD_iff]
  exact mainrank3_gluing_iff_not_isArithmetic (gddOfBraiding q)

/-- Every rank-3 GDD glued as a Section-3 chain or cycle is connected. -/
theorem isConnected_of_section2Glued {K : Type*} [CommRing K] {D : GDD 3 K}
    (h : IsSection2GluedChain D ∨ IsSection2GluedCycle D) : D.IsConnected := by
  rw [isConnected_fin3_iff_chain_or_cycle]
  rcases h with ⟨d₀, e₀₁, d₁, e₁₂, d₂, he01, he12, _, _, hiso⟩ |
    ⟨d₀, d₁, d₂, e₀₁, e₁₂, e₀₂, he01, he12, he02, _, _, _, hiso⟩
  · exact Or.inl ⟨d₀, e₀₁, d₁, e₁₂, d₂, he01, he12, hiso⟩
  · exact Or.inr ⟨d₀, d₁, d₂, e₀₁, e₁₂, e₀₂, he01, he12, he02, hiso⟩

/-- **Repaired Theorem 3.1 via Heckenberger's Table 2**: over any field `K`
of characteristic zero, a rank-3 GDD `D` is quasi-affine if and only if `D` is glued as a chain or
cycle from the 39 Section-3 rank-2 seeds (`IsSection2GluedChain D ∨ IsSection2GluedCycle D`) and
does not belong to Heckenberger's rank-3 Table 2 (`¬ IsRankThreeTableA2GDD D`). -/
theorem mainrank3_repaired_iff {K : Type*} [Field K] [CharZero K] (D : GDD 3 K) :
    IsQuasiAffineGDD D ↔
      (IsSection2GluedChain D ∨ IsSection2GluedCycle D) ∧ ¬ IsRankThreeTableA2GDD D := by
  rw [mainrank3_gluing_iff_not_isArithmetic]
  refine and_congr_right fun hglued ↦ not_congr ?_
  rw [isArithmeticGDD_iff, isRankThreeTableA2GDD_iff]
  exact heckenberger_rankThree_isArithmetic_iff D (isConnected_of_section2Glued hglued)

/-- **Repaired Section 3 Rank-3 Nichols & Braided Lie Algebra Classification
(Theorem 3.1)**: for any connected diagonal braiding `q : Matrix (Fin 3) (Fin 3) Kˣ` over a
field `K` of characteristic zero whose entries have finite multiplicative order, `𝔅(V)`
(equivalently `𝔏(V)`) is quasi-affine if and only if `gddOfBraiding q` is glued as a chain or cycle
from the 39 Section-3 rank-2 seeds and does not belong to Heckenberger's rank-3 Table 2
(`¬ IsRankThreeTableA2GDD`). -/
theorem mainrank3_nichols_and_braidedLie_repaired_iff {K : Type*} [Field K] [CharZero K]
    (q : Matrix (Fin 3) (Fin 3) Kˣ)
    (hconn : (gddOfBraiding q).IsConnected)
    (hord : ∀ i j : Fin 3, IsOfFinOrder (q i j)) :
    (IsQuasiAffineNicholsAlgebra q ↔
      (IsSection2GluedChain (gddOfBraiding q) ∨ IsSection2GluedCycle (gddOfBraiding q)) ∧
        ¬ IsRankThreeTableA2GDD (gddOfBraiding q)) ∧
    (IsQuasiAffineBraidedLieAlgebra q ↔
      (IsSection2GluedChain (gddOfBraiding q) ∨ IsSection2GluedCycle (gddOfBraiding q)) ∧
        ¬ IsRankThreeTableA2GDD (gddOfBraiding q)) := by
  obtain ⟨h12, h13, _⟩ := mainrank3_nichols_and_braidedLie_gluing_iff q hconn hord
  have hqa : IsQuasiAffineBraiding q ↔ IsQuasiAffineGDD (gddOfBraiding q) := by
    rw [isQuasiAffineBraiding_iff, gddOfBraiding_eq, isQuasiAffineGDD_iff]
  exact ⟨h12.symm.trans (hqa.trans (mainrank3_repaired_iff (gddOfBraiding q))),
    h13.symm.trans (hqa.trans (mainrank3_repaired_iff (gddOfBraiding q)))⟩

/-! ### 3. Unconditional disproofs of literal items in Theorem 3.1 and local repairs -/

/-- Canonical primitive `n`-th root of unity `exp(2πi / n)` in `ℂˣ` (`n ≠ 0`). -/
noncomputable def complexPrimUnit (n : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / n)) (Complex.exp_ne_zero _)

theorem isPrimRoot_complexPrimUnit {n : ℕ} (hn : n ≠ 0) :
    IsPrimRoot n (complexPrimUnit n) := by
  rw [isPrimRoot_iff]
  simpa [complexPrimUnit] using Complex.isPrimitiveRoot_exp n hn

theorem isOfFinOrder_complexPrimUnit {n : ℕ} (hn : n ≠ 0) :
    IsOfFinOrder (complexPrimUnit n) := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, ?_⟩
  exact Units.ext (by simpa [complexPrimUnit] using (Complex.isPrimitiveRoot_exp n hn).pow_eq_one)

private lemma isOfFinOrder_toUpperBraiding {I G : Type*} [LinearOrder I] [CommGroup G]
    {D : GeneralizedDynkinDiagram I G}
    (hv : ∀ i : I, IsOfFinOrder (D.vertexLabel i))
    (he : ∀ i j : I, IsOfFinOrder (D.edgeLabel i j)) (i j : I) :
    IsOfFinOrder (D.toUpperBraiding i j) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [toUpperBraiding_apply_of_lt D hlt]; exact IsOfFinOrder.one
  · rw [toUpperBraiding_apply_self D i]; exact hv i
  · rw [toUpperBraiding_apply_of_gt D hgt]; exact he i j

private lemma complexPrimUnit_five_props :
    let q := complexPrimUnit 5
    IsPrimRoot 5 q ∧ elemOrder q = 5 ∧ q ≠ 1 ∧ (q : ℂ) ^ 2 ≠ 1 ∧ (q : ℂ) ^ 3 ≠ 1 := by
  intro q
  have hprim : IsPrimRoot 5 q := isPrimRoot_complexPrimUnit (by decide)
  have hord : elemOrder q = 5 := hprim.elemOrder_eq (by decide)
  have hgt3 : (3 : ℕ∞) < elemOrder q := by rw [hord]; decide
  have h23 := three_lt_elemOrder_iff.mp hgt3
  have hne1 : q ≠ 1 := one_lt_elemOrder_iff.mp (by rw [hord]; decide)
  exact ⟨hprim, hord, hne1, h23.1, h23.2⟩

/-- **Standing-Hypothesis Non-Vacuity Witness (`main.tex` L183, L452–478, standard Lean axioms
alone)**: over the algebraically closed characteristic-zero field `ℂ`, the canonical braiding of
family `6.1.1` (`[ξ] —(-1)— [-1] —(-1)— [ξ]` with `ξ = exp(2πi/3) ∈ R_3` and `q = -1 ∈ R_2`) has
all entries of finite multiplicative order, connected GDD, and belongs to `IsSection2GluedChain`. -/
theorem section2_standing_hypotheses_nonvacuous :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : IsAlgClosed F)
      (Q : Matrix (Fin 3) (Fin 3) Fˣ),
      (∀ i j : Fin 3, IsOfFinOrder (Q i j)) ∧
      (gddOfBraiding Q).IsConnected ∧
      IsSection2GluedChain (gddOfBraiding Q) := by
  let ξ : ℂˣ := complexPrimUnit 3
  have hξ3 : IsPrimRoot 3 ξ := isPrimRoot_complexPrimUnit (by decide)
  have hξ_fin : IsOfFinOrder ξ := isOfFinOrder_complexPrimUnit (by decide)
  have hm1_fin : IsOfFinOrder (-1 : ℂˣ) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by ext; norm_num⟩
  have hm1_ne1 : (-1 : ℂˣ) ≠ 1 := by
    intro h; have hv := congrArg Units.val h; norm_num at hv
  have hm1_cube : ((-1 : ℂˣ) : ℂ) ^ 3 ≠ 1 := by norm_num
  let D : GDD 3 ℂ := mkChain3 ξ (-1) (-1) (-1) ξ
  let Q : Matrix (Fin 3) (Fin 3) ℂˣ := D.toUpperBraiding
  refine ⟨ℂ, inferInstance, inferInstance, Complex.isAlgClosed, Q, ?_, ?_, ?_⟩
  · refine isOfFinOrder_toUpperBraiding (fun i ↦ ?_) (fun i j ↦ ?_)
    · rcases fin3_cases i with rfl | rfl | rfl <;> simp [D, hξ_fin, hm1_fin]
    · rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [D, hm1_fin, IsOfFinOrder.one]
  · rw [gddOfBraiding_eq, ofBraiding_toUpperBraiding]
    exact (isConnected_mkChain3_iff _ _ _ _ _).mpr ⟨hm1_ne1, hm1_ne1⟩
  · rw [gddOfBraiding_eq, ofBraiding_toUpperBraiding]
    have h6_left : IsRow6GDD1 (mkGDD2 ξ (-1) (-1)) := by
      rw [isRow6GDD1_iff, isTableA1Row6_def]
      exact ⟨ξ, -1, isPrimRoot_iff.mp hξ3, hm1_ne1, hm1_cube,
        by rw [mkGDD2_eq]; exact IsIso.refl _⟩
    have h6_right : IsRow6GDD1 (mkGDD2 (-1) (-1) ξ) := by
      rw [isRow6GDD1_iff, isTableA1Row6_def]
      exact ⟨ξ, -1, isPrimRoot_iff.mp hξ3, hm1_ne1, hm1_cube,
        by rw [mkGDD2_eq]; exact mkFin2_swap_isIso (-1) (-1) ξ⟩
    exact ⟨ξ, -1, -1, -1, ξ, hm1_ne1, hm1_ne1, Or.inl h6_left, Or.inl h6_right, IsIso.refl D⟩

/-- Literal printed predicate for item `T7.2.3` in `Theorem 3.1` (`main.tex` L78053–78079):
`[q] —(q⁻¹)— [-1] —(μ⁻¹)— [μ]` with `μ ≠ 1`, `q^2 ≠ 1`, `except case: μ ≠ q` (note the printed
double negation `except case: μ ≠ q`; we also prove below in `t7_2_3_always_arithmetic` that
**every** `(q, μ)` with `μ ≠ 1` and `q^2 ≠ 1`—whether `μ = q` or `μ ≠ q`—is arithmetic). -/
def IsPrintedT7_2_3 {K : Type*} [Field K] (D : GDD 3 K) : Prop :=
  ∃ q μ : Kˣ, μ ≠ 1 ∧ (q : K) ^ 2 ≠ 1 ∧ ¬ (μ ≠ q) ∧
    D.IsIso (mkChain3 q q⁻¹ (-1) μ⁻¹ μ)

/-- Broader `T7.2.3` family `[q] —(q⁻¹)— [-1] —(μ⁻¹)— [μ]` (`μ ≠ 1, q^2 ≠ 1`) under the intended
reading `μ ≠ q` as well as `μ = q`. -/
def IsAnyT7_2_3 {K : Type*} [Field K] (D : GDD 3 K) : Prop :=
  ∃ q μ : Kˣ, μ ≠ 1 ∧ (q : K) ^ 2 ≠ 1 ∧ D.IsIso (mkChain3 q q⁻¹ (-1) μ⁻¹ μ)

/-- **Complete Elimination of `T7.2.3` (standard Lean axioms alone)**: over any
field `K` of characteristic zero, **every** diagram `[q] —(q⁻¹)— [-1] —(μ⁻¹)— [μ]` with `μ ≠ 1` and
`(q : K)^2 ≠ 1` (both when `q * μ ≠ 1`, which includes `μ = q`, and when `q * μ = 1`, i.e.,
`μ = q⁻¹`) is unconditionally arithmetic:
- when `q * μ ≠ 1`, it belongs to the 14-root $D(2, 1; \alpha)$ Lie superalgebra root system
  (`isArithmetic_d21AlphaChain`);
- when `q * μ = 1`, it is a rank-3 simple chain (`isArithmetic_of_isSimpleChain_three`, 12 real
  roots). -/
theorem t7_2_3_always_arithmetic {K : Type*} [Field K] [CharZero K] {q μ : Kˣ}
    (hμ : μ ≠ 1) (hq2 : (q : K) ^ 2 ≠ 1) :
    IsArithmeticGDD (mkChain3 q q⁻¹ (-1) μ⁻¹ μ) := by
  rw [isArithmeticGDD_iff]
  have hq1 : q ≠ 1 := fun h ↦ hq2 (by rw [h]; simp)
  by_cases hqμ : q * μ = 1
  · have hμ_eq : μ = q⁻¹ := eq_inv_of_mul_eq_one_right hqμ
    subst hμ_eq
    have hneg1 : (-1 : Kˣ) ≠ 1 := by
      intro h; have hv := congrArg Units.val h; norm_num at hv
    have hqinv : q⁻¹ ≠ 1 := inv_ne_one.mpr hq1
    refine isArithmetic_of_isSimpleChain_three (isSimpleChain_iff.mpr ⟨?_, fun k ↦ ?_⟩) fun k ↦ ?_
    · rw [isLabelledChain_def]
      intro a b hab
      rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
        first | exact absurd rfl hab | simp [hq1, hqinv]
    · rcases fin3_cases k with rfl | rfl | rfl
      · rw [simpleChainVertexCond_of_zero (by decide) _ rfl]; simp
      · rw [simpleChainVertexCond_of_interior (by decide) _ (by decide) (by decide)]
        exact Or.inl ⟨by simp, by simp⟩
      · rw [simpleChainVertexCond_of_last (by decide) _ rfl]; simp
    · rcases fin3_cases k with rfl | rfl | rfl <;> simp [hq1, hneg1, hqinv]
  · exact isArithmetic_d21AlphaChain hq1 hμ hqμ

/-- No diagram in `IsAnyT7_2_3` (and in particular no diagram in `IsPrintedT7_2_3`, under either
reading of `except case: μ ≠ q`) is quasi-affine. -/
theorem printed_T7_2_3_never_quasiAffine {K : Type*} [Field K] [CharZero K] (D : GDD 3 K)
    (h : IsAnyT7_2_3 D) : ¬ IsQuasiAffineGDD D := by
  rcases h with ⟨q, μ, hμ, hq2, hiso⟩
  intro hqa
  have harith : D.IsArithmetic :=
    hiso.isArithmetic_iff.mpr (isArithmeticGDD_iff.mp (t7_2_3_always_arithmetic hμ hq2))
  exact (isQuasiAffine_iff.mp (isQuasiAffineGDD_iff.mp hqa)).2.2.1 harith

/-- **Disproof of `T7.2.3` over `ℂ` with Finite-Order Connected Braidings (standard Lean
axioms alone)**: both for `μ = q` and for `μ ≠ q`, `IsAnyT7_2_3` admits connected finite-order
realizations over `ℂ` that fail `IsQuasiAffineGDD`. -/
theorem disproof_printed_T7_2_3 :
    ¬ ∀ Q : Matrix (Fin 3) (Fin 3) ℂˣ,
      (∀ i j : Fin 3, IsOfFinOrder (Q i j)) →
      (gddOfBraiding Q).IsConnected →
      IsPrintedT7_2_3 (gddOfBraiding Q) →
      IsQuasiAffineGDD (gddOfBraiding Q) := by
  intro hall
  obtain ⟨_, _, hq1, hq2, _⟩ := complexPrimUnit_five_props
  let q := complexPrimUnit 5
  have hq_fin : IsOfFinOrder q := isOfFinOrder_complexPrimUnit (by decide)
  have hm1_fin : IsOfFinOrder (-1 : ℂˣ) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by ext; norm_num⟩
  let D : GDD 3 ℂ := mkChain3 q q⁻¹ (-1) q⁻¹ q
  let Q : Matrix (Fin 3) (Fin 3) ℂˣ := D.toUpperBraiding
  have hQ_ord : ∀ i j : Fin 3, IsOfFinOrder (Q i j) := by
    refine isOfFinOrder_toUpperBraiding (fun i ↦ ?_) (fun i j ↦ ?_)
    · rcases fin3_cases i with rfl | rfl | rfl <;> simp [D, hq_fin, hm1_fin]
    · rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [D, hq_fin, IsOfFinOrder.one]
  have hQ_conn : (gddOfBraiding Q).IsConnected := by
    rw [gddOfBraiding_eq, ofBraiding_toUpperBraiding]
    exact (isConnected_mkChain3_iff _ _ _ _ _).mpr ⟨inv_ne_one.mpr hq1, inv_ne_one.mpr hq1⟩
  have hQ_printed : IsPrintedT7_2_3 (gddOfBraiding Q) := by
    rw [gddOfBraiding_eq, ofBraiding_toUpperBraiding]
    exact ⟨q, q, hq1, hq2, not_not.mpr rfl, IsIso.refl D⟩
  have hqa := hall Q hQ_ord hQ_conn hQ_printed
  refine printed_T7_2_3_never_quasiAffine (gddOfBraiding Q) ?_ hqa
  rw [gddOfBraiding_eq, ofBraiding_toUpperBraiding]
  exact ⟨q, q, hq1, hq2, IsIso.refl D⟩

/-- Literal printed predicate for item `T7.3.3` in `Theorem 3.1` (`main.tex` L78780–78809):
`[-1] —(q⁻¹)— [-1] —(μ⁻¹)— [μ]` with `μ ≠ 1` and `q^2 ≠ 1`, excluding only Cases 1–3 (dropping
Cases 4 `μ⁻¹ = q` and 5 `q^2 = μ⁻¹` from the proof of Theorem 3.1). -/
def IsPrintedT7_3_3 {K : Type*} [Field K] (D : GDD 3 K) : Prop :=
  ∃ q μ : Kˣ,
    μ ≠ 1 ∧ (q : K) ^ 2 ≠ 1 ∧
      ¬ (μ = q⁻¹ ^ 3 ∧ (3 : ℕ∞) < elemOrder q) ∧
      ¬ (μ = -q⁻¹ ∧ elemOrder q = 3) ∧
      ¬ (μ = -1 ∧ elemOrder q = 3) ∧
      D.IsIso (mkChain3 (-1) q⁻¹ (-1) μ⁻¹ μ)

/-- Sharp repaired predicate for item `T7.3.3`, restoring Cases 4 (`μ⁻¹ = q`, Type 7) and 5
(`q^2 = μ⁻¹`, Type 2) from `main.tex` L166443–166444. -/
def IsRepairedT7_3_3 {K : Type*} [Field K] (D : GDD 3 K) : Prop :=
  ∃ q μ : Kˣ,
    μ ≠ 1 ∧ (q : K) ^ 2 ≠ 1 ∧
      ¬ (μ = q⁻¹ ^ 3 ∧ (3 : ℕ∞) < elemOrder q) ∧
      ¬ (μ = -q⁻¹ ∧ elemOrder q = 3) ∧
      ¬ (μ = -1 ∧ elemOrder q = 3) ∧
      μ⁻¹ ≠ q ∧
      q ^ 2 ≠ μ⁻¹ ∧
      D.IsIso (mkChain3 (-1) q⁻¹ (-1) μ⁻¹ μ)

private lemma braidedCartanInt_eq_neg_one_of_diag_neg_one {I K : Type*} [Field K]
    (q : Matrix I I Kˣ) {i j : I} (hij : i ≠ j)
    (hii : q i i = -1) (hmut : mutualBraiding (valMatrix q) i j ≠ 1) :
    braidedCartanInt (valMatrix q) i j = -1 := by
  have hz : serreFactor (valMatrix q) i j 1 = 0 := by
    rw [serreFactor_def, valMatrix_apply, hii]
    have hq2 : QAnalogue.qInt ((-1 : Kˣ) : K) 2 = 0 := by
      simp [QAnalogue.qInt, Finset.sum_range_succ]
    rw [hq2, zero_mul]
  have hmin : ∀ s < 1, serreFactor (valMatrix q) i j s ≠ 0 := by
    intro s hs
    have hs0 : s = 0 := by omega
    subst hs0
    rw [serreFactor_zero]
    exact sub_ne_zero.mpr hmut.symm
  simpa using braidedCartanInt_eq_neg_of_serreFactor_eq_zero hij hz hmin

private lemma not_isAdmissibleAt_rat_of_pos_lt_one {I : Type*} (q : Matrix I I ℚ) {i j : I}
    (hij : i ≠ j) (h0 : 0 < q i i) (h1 : q i i ≤ 1) (hmut : mutualBraiding q i j < 1) :
    ¬ IsAdmissibleAt q i j := by
  rw [isAdmissibleAt_of_ne_iff hij]
  rintro ⟨m, hm⟩
  rw [serreFactor_def, mul_eq_zero] at hm
  rcases hm with hqint | hfac
  · have hpos : 0 < QAnalogue.qInt (q i i) (m + 1) := by
      rw [QAnalogue.qInt]
      exact Finset.sum_pos (fun k _ ↦ pow_pos h0 k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
    exact ne_of_gt hpos hqint
  · have hle : q i i ^ m * mutualBraiding q i j < 1 := by
      by_cases hmpos : 0 ≤ mutualBraiding q i j
      · calc q i i ^ m * mutualBraiding q i j ≤ 1 * mutualBraiding q i j :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ h0.le h1) hmpos
          _ < 1 := by linarith
      · have hneg : q i i ^ m * mutualBraiding q i j < 0 :=
          mul_neg_of_pos_of_neg (pow_pos h0 m) (not_le.mp hmpos)
        linarith
    exact ne_of_gt (sub_pos.mpr hle) hfac

/-- Every diagram in `IsRepairedT7_3_3` satisfies the weaker printed predicate `IsPrintedT7_3_3`. -/
theorem repaired_T7_3_3_isPrinted {K : Type*} [Field K] {D : GDD 3 K}
    (h : IsRepairedT7_3_3 D) : IsPrintedT7_3_3 D := by
  rcases h with ⟨q, μ, hμ, hq2, hc1, hc2, hc3, _, _, hiso⟩
  exact ⟨q, μ, hμ, hq2, hc1, hc2, hc3, hiso⟩

/-- Every diagram in `IsRepairedT7_3_3` glues as a Section-3 chain from the 39 canonical rank-2
seeds (`T7.3` on the left edge, `T7.1` or `T7.2` on the right edge; standard Lean axioms alone). -/
theorem repaired_T7_3_3_isSection2GluedChain {K : Type*} [Field K] {D : GDD 3 K}
    (h : IsRepairedT7_3_3 D) : IsSection2GluedChain D := by
  rcases h with ⟨q, μ, hμ, hq2, _, _, _, _, _, hiso⟩
  have hq1 : q ≠ 1 := fun hq ↦ hq2 (by rw [hq]; simp)
  have hleft : IsSection2Rank2Seed (mkGDD2 (-1) q⁻¹ (-1)) := by
    rw [isSection2Rank2Seed_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨q, hq2, IsIso.refl _⟩))))))))
  have hright : IsSection2Rank2Seed (mkGDD2 (-1) μ⁻¹ μ) := by
    rw [isSection2Rank2Seed_iff]
    by_cases hμm1 : μ = -1
    · subst hμm1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨-1, hμ, IsIso.refl _⟩)))))))
    · have hμ2 : (μ : K) ^ 2 ≠ 1 := by
        intro hsq
        rcases sq_eq_one_iff.mp hsq with h1 | hm1
        · exact hμ (Units.ext h1)
        · exact hμm1 (Units.ext hm1)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨μ, hμ2, by rw [mkGDD2_eq, mkGDD2_eq]; exact mkFin2_swap_isIso (-1) μ⁻¹ μ⟩))))))))
  exact ⟨-1, q⁻¹, -1, μ⁻¹, μ, inv_ne_one.mpr hq1, inv_ne_one.mpr hμ, hleft, hright, hiso⟩

/-- For any diagram in `IsRepairedT7_3_3`, quasi-affineness is equivalent to non-arithmeticity
(standard Lean axioms alone, 0 megatheorems). -/
theorem repaired_T7_3_3_isQuasiAffineGDD_iff_not_isArithmetic {K : Type*} [Field K] [CharZero K]
    {D : GDD 3 K} (h : IsRepairedT7_3_3 D) :
    IsQuasiAffineGDD D ↔ ¬ IsArithmeticGDD D := by
  rw [mainrank3_gluing_iff_not_isArithmetic]
  exact ⟨fun h' ↦ h'.2, fun hna ↦ ⟨Or.inl (repaired_T7_3_3_isSection2GluedChain h), hna⟩⟩

/-- For any diagram in `IsRepairedT7_3_3`, quasi-affineness is equivalent to exclusion from
Heckenberger's rank-3 Table 2 (`¬ IsRankThreeTableA2GDD D`). -/
theorem repaired_T7_3_3_isQuasiAffineGDD_iff {K : Type*} [Field K] [CharZero K]
    {D : GDD 3 K} (h : IsRepairedT7_3_3 D) :
    IsQuasiAffineGDD D ↔ ¬ IsRankThreeTableA2GDD D := by
  rw [mainrank3_repaired_iff]
  exact ⟨fun h' ↦ h'.2, fun hnt ↦ ⟨Or.inl (repaired_T7_3_3_isSection2GluedChain h), hnt⟩⟩

/-- **Unconditional Non-Vacuity Quasi-Affine Witness for `IsRepairedT7_3_3` (standard Lean axioms
alone, 0 megatheorems)**: over `ℚ`, the chain `[-1] —(2⁻¹)— [-1] —(3⁻¹)— [3]` belongs to
`IsRepairedT7_3_3` and is genuinely quasi-affine (reflecting at vertex `1` yields `q'₀₀ = 2⁻¹` and
`m_{0,2}(q') = 6⁻¹`, which fails admissibility at `(0, 2)`). -/
theorem repaired_T7_3_3_nonvacuous_quasiAffine :
    ∃ D : GDD 3 ℚ, IsRepairedT7_3_3 D ∧ IsQuasiAffineGDD D := by
  let q : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  let μ : ℚˣ := Units.mk0 (3 : ℚ) (by norm_num)
  let D : GDD 3 ℚ := mkChain3 (-1) q⁻¹ (-1) μ⁻¹ μ
  have hrep : IsRepairedT7_3_3 D := by
    refine ⟨q, μ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, IsIso.refl D⟩
    · intro h; have hv := congrArg Units.val h; norm_num [μ] at hv
    · norm_num [q]
    · rintro ⟨h, _⟩; have hv := congrArg Units.val h; norm_num [q, μ] at hv
    · rintro ⟨h, _⟩; have hv := congrArg Units.val h; norm_num [q, μ] at hv
    · rintro ⟨h, _⟩; have hv := congrArg Units.val h; norm_num [μ] at hv
    · intro h; have hv := congrArg Units.val h; norm_num [q, μ] at hv
    · intro h; have hv := congrArg Units.val h; norm_num [q, μ] at hv
  refine ⟨D, hrep, (repaired_T7_3_3_isQuasiAffineGDD_iff_not_isArithmetic hrep).mpr ?_⟩
  intro harith
  rw [isArithmeticGDD_iff, isArithmetic_iff_toUpperBraiding, isArithmeticBraiding_iff] at harith
  let Q : Matrix (Fin 3) (Fin 3) ℚˣ := D.toUpperBraiding
  have hadm := harith.1 [1] 0 2
  rw [reflMatrixWord_cons, reflMatrixWord_nil] at hadm
  have hQ11 : Q 1 1 = -1 := by simp [Q, D]
  have hmut10 : mutualBraiding (valMatrix Q) 1 0 = (2⁻¹ : ℚ) := by
    rw [mutualBraiding_valMatrix]
    simpa [Q, D, q] using
      congrArg Units.val (D.mutualBraiding_toUpperBraiding_of_ne (by decide : (1 : Fin 3) ≠ 0))
  have hmut12 : mutualBraiding (valMatrix Q) 1 2 = (3⁻¹ : ℚ) := by
    rw [mutualBraiding_valMatrix]
    simpa [Q, D, μ] using
      congrArg Units.val (D.mutualBraiding_toUpperBraiding_of_ne (by decide : (1 : Fin 3) ≠ 2))
  have hc10 : braidedCartanInt (valMatrix Q) 1 0 = -1 :=
    braidedCartanInt_eq_neg_one_of_diag_neg_one Q (by decide) hQ11 (by rw [hmut10]; norm_num)
  have hc12 : braidedCartanInt (valMatrix Q) 1 2 = -1 :=
    braidedCartanInt_eq_neg_one_of_diag_neg_one Q (by decide) hQ11 (by rw [hmut12]; norm_num)
  have hR00 : (valMatrix (reflMatrix Q 1)) 0 0 = (2⁻¹ : ℚ) := by
    rw [valMatrix_apply, reflMatrix, reflectBraiding_diag, hc10]
    have hm10 : mutualBraiding Q 1 0 = q⁻¹ := by
      simpa [Q, D] using D.mutualBraiding_toUpperBraiding_of_ne (by decide : (1 : Fin 3) ≠ 0)
    have hQ00 : Q 0 0 = -1 := by simp [Q, D]
    rw [hQ00, hQ11, hm10]
    norm_num [q]
  have hRmut02 : mutualBraiding (valMatrix (reflMatrix Q 1)) 0 2 = (6⁻¹ : ℚ) := by
    rw [mutualBraiding_valMatrix, reflMatrix, mutualBraiding_reflectBraiding, hc10, hc12]
    have hm02 : mutualBraiding Q 0 2 = 1 := by
      simpa [Q, D] using D.mutualBraiding_toUpperBraiding_of_ne (by decide : (0 : Fin 3) ≠ 2)
    have hm10 : mutualBraiding Q 1 0 = q⁻¹ := by
      simpa [Q, D] using D.mutualBraiding_toUpperBraiding_of_ne (by decide : (1 : Fin 3) ≠ 0)
    have hm12 : mutualBraiding Q 1 2 = μ⁻¹ := by
      simpa [Q, D] using D.mutualBraiding_toUpperBraiding_of_ne (by decide : (1 : Fin 3) ≠ 2)
    rw [hm02, hQ11, hm12, hm10]
    norm_num [q, μ]
  exact not_isAdmissibleAt_rat_of_pos_lt_one (valMatrix (reflMatrix Q 1)) (by decide)
    (by rw [hR00]; norm_num) (by rw [hR00]; norm_num) (by rw [hRmut02]; norm_num) hadm

/-- **Disproof of Literal `T7.3.3` over `ℂ` with Finite-Order Connected Braidings (standard
Lean axioms alone)**: at `q = exp(2πi/5) ∈ R_5` and `μ = q⁻¹` (omitted Case 4), `D` satisfies all
printed conditions of `T7.3.3` yet is a rank-3 simple chain (12 real roots), hence arithmetic and
not quasi-affine. -/
theorem disproof_printed_T7_3_3 :
    ¬ ∀ Q : Matrix (Fin 3) (Fin 3) ℂˣ,
      (∀ i j : Fin 3, IsOfFinOrder (Q i j)) →
      (gddOfBraiding Q).IsConnected →
      IsPrintedT7_3_3 (gddOfBraiding Q) →
      IsQuasiAffineGDD (gddOfBraiding Q) := by
  intro hall
  obtain ⟨_, hord, hq1, hq2, _⟩ := complexPrimUnit_five_props
  let q := complexPrimUnit 5
  have hq_fin : IsOfFinOrder q := isOfFinOrder_complexPrimUnit (by decide)
  have hm1_fin : IsOfFinOrder (-1 : ℂˣ) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by ext; norm_num⟩
  have hneg1 : (-1 : ℂˣ) ≠ 1 := by
    intro h; have hv := congrArg Units.val h; norm_num at hv
  let D : GDD 3 ℂ := mkChain3 (-1) q⁻¹ (-1) (q⁻¹)⁻¹ q⁻¹
  let Q : Matrix (Fin 3) (Fin 3) ℂˣ := D.toUpperBraiding
  have hQ_ord : ∀ i j : Fin 3, IsOfFinOrder (Q i j) := by
    refine isOfFinOrder_toUpperBraiding (fun i ↦ ?_) (fun i j ↦ ?_)
    · rcases fin3_cases i with rfl | rfl | rfl <;> simp [D, hq_fin, hm1_fin]
    · rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [D, hq_fin, IsOfFinOrder.one]
  have hQ_conn : (gddOfBraiding Q).IsConnected := by
    rw [gddOfBraiding_eq, ofBraiding_toUpperBraiding]
    exact (isConnected_mkChain3_iff _ _ _ _ _).mpr ⟨inv_ne_one.mpr hq1, by simpa using hq1⟩
  have hnot_c1 : ¬ (q⁻¹ = q⁻¹ ^ 3 ∧ (3 : ℕ∞) < elemOrder q) := by
    rintro ⟨heq, _⟩
    have hsq1 : q ^ 2 = 1 := by
      have hmul : q ^ 3 * q⁻¹ = 1 := by
        calc q ^ 3 * q⁻¹ = q ^ 3 * q⁻¹ ^ 3 := by nth_rw 1 [heq]
          _ = (q * q⁻¹) ^ 3 := (mul_pow q q⁻¹ 3).symm
          _ = 1 := by simp
      calc q ^ 2 = q ^ 2 * (q * q⁻¹) := by simp
        _ = q ^ 3 * q⁻¹ := by rw [← mul_assoc, ← pow_succ]
        _ = 1 := hmul
    exact hq2 (by simpa using congrArg Units.val hsq1)
  have hnot_ord3 : elemOrder q ≠ 3 := by rw [hord]; decide
  have hQ_printed : IsPrintedT7_3_3 (gddOfBraiding Q) := by
    rw [gddOfBraiding_eq, ofBraiding_toUpperBraiding]
    exact ⟨q, q⁻¹, inv_ne_one.mpr hq1, hq2, hnot_c1, fun h ↦ hnot_ord3 h.2,
      fun h ↦ hnot_ord3 h.2, IsIso.refl D⟩
  have hqa := hall Q hQ_ord hQ_conn hQ_printed
  rw [gddOfBraiding_eq, ofBraiding_toUpperBraiding, isQuasiAffineGDD_iff] at hqa
  have harith : D.IsArithmetic := by
    refine isArithmetic_of_isSimpleChain_three (isSimpleChain_iff.mpr ⟨?_, fun k ↦ ?_⟩) fun k ↦ ?_
    · rw [isLabelledChain_def]
      intro a b hab
      rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
        first | exact absurd rfl hab | simp [D, q, hq1]
    · rcases fin3_cases k with rfl | rfl | rfl
      · rw [simpleChainVertexCond_of_zero (by decide) _ rfl]; simp [D]
      · rw [simpleChainVertexCond_of_interior (by decide) _ (by decide) (by decide)]
        exact Or.inl ⟨by simp [D], by simp [D]⟩
      · rw [simpleChainVertexCond_of_last (by decide) _ rfl]; simp [D]
    · rcases fin3_cases k with rfl | rfl | rfl <;> simp [D, q, hneg1, hq1]
  exact (isQuasiAffine_iff.mp hqa).2.2.1 harith

/-- Literal printed predicate for triangle item `T7.3.11` in `Theorem 3.1` (`main.tex`
L79065–79096): vertices `(-1, -1, μ)` and edges `(q⁻¹, μ⁻¹, λ⁻¹)` with `μ = -1`, `q^2 ≠ 1`,
`λ ≠ 1`, `μ ∈ R_2` (omitting `except λ * μ * q = 1`). -/
def IsPrintedT7_3_11 {K : Type*} [Field K] (D : GDD 3 K) : Prop :=
  ∃ q μ lam : Kˣ,
    μ = -1 ∧ (q : K) ^ 2 ≠ 1 ∧ lam ≠ 1 ∧ IsPrimRoot 2 μ ∧
      D.IsIso (mkCycle3 (-1) (-1) μ q⁻¹ μ⁻¹ lam⁻¹)

/-- Printed predicate for triangle item `T7.3.12` in `Theorem 3.1` (`main.tex` L79099–79131):
vertices `(-1, -1, -1)` and edges `(q⁻¹, μ⁻¹, λ⁻¹)` with `q^2 ≠ 1`, `λ ≠ 1`, `μ ≠ 1`, excluding
Case 1 (`λ * μ * q = 1`) and Case 2 (`q⁻¹ = μ^2 ∧ λ⁻¹ = μ⁻¹`). -/
def IsPrintedT7_3_12 {K : Type*} [Field K] (D : GDD 3 K) : Prop :=
  ∃ q μ lam : Kˣ,
    (q : K) ^ 2 ≠ 1 ∧ lam ≠ 1 ∧ μ ≠ 1 ∧
      lam * μ * q ≠ 1 ∧
      ¬ (q⁻¹ = μ ^ 2 ∧ lam⁻¹ = μ⁻¹) ∧
      D.IsIso (mkCycle3 (-1) (-1) (-1) q⁻¹ μ⁻¹ lam⁻¹)

/-- Sharp repaired predicate for `T7.3.11`, restoring the missing exclusion `λ * μ * q ≠ 1`. -/
def IsRepairedT7_3_11 {K : Type*} [Field K] (D : GDD 3 K) : Prop :=
  ∃ q μ lam : Kˣ,
    μ = -1 ∧ (q : K) ^ 2 ≠ 1 ∧ lam ≠ 1 ∧ IsPrimRoot 2 μ ∧
      lam * μ * q ≠ 1 ∧
      D.IsIso (mkCycle3 (-1) (-1) μ q⁻¹ μ⁻¹ lam⁻¹)

/-- Once the missing exclusion `λ * μ * q ≠ 1` is restored, every diagram in `IsRepairedT7_3_11`
already belongs to `IsPrintedT7_3_12` (since `μ = -1` implies `μ^2 = 1 ≠ q⁻¹` from `q^2 ≠ 1`). -/
theorem repaired_T7_3_11_subset_T7_3_12 {K : Type*} [Field K] [CharZero K] {D : GDD 3 K}
    (h : IsRepairedT7_3_11 D) : IsPrintedT7_3_12 D := by
  have hneg1 : (-1 : Kˣ) ≠ 1 := by
    intro heq; have hv := congrArg Units.val heq; norm_num at hv
  rcases h with ⟨q, μ, lam, rfl, hq2, hlam, _, hprod, hiso⟩
  refine ⟨q, -1, lam, hq2, hlam, hneg1, hprod, ?_, hiso⟩
  rintro ⟨hqinv, _⟩
  apply hq2
  have hq1 : q = 1 := inv_eq_one.mp (by simpa using hqinv)
  rw [hq1]; simp

/-- Every diagram in `IsRepairedT7_3_11` satisfies the weaker printed predicate
`IsPrintedT7_3_11`. -/
theorem repaired_T7_3_11_isPrinted {K : Type*} [Field K] {D : GDD 3 K}
    (h : IsRepairedT7_3_11 D) : IsPrintedT7_3_11 D := by
  rcases h with ⟨q, μ, lam, hμ, hq2, hlam, hprim, _, hiso⟩
  exact ⟨q, μ, lam, hμ, hq2, hlam, hprim, hiso⟩

/-- Every diagram in `IsRepairedT7_3_11` glues as a Section-3 cycle from the 39 canonical rank-2
seeds (`T7.3` on edge `(0, 1)`, `T7.1` on edge `(1, 2)`, and `T7.1` or `T7.3` on edge `(0, 2)`;
standard Lean axioms alone). -/
theorem repaired_T7_3_11_isSection2GluedCycle {K : Type*} [Field K] [CharZero K] {D : GDD 3 K}
    (h : IsRepairedT7_3_11 D) : IsSection2GluedCycle D := by
  have hneg1 : (-1 : Kˣ) ≠ 1 := by
    intro heq; have hv := congrArg Units.val heq; norm_num at hv
  rcases h with ⟨q, μ, lam, rfl, hq2, hlam, _, _, hiso⟩
  have hq1 : q ≠ 1 := fun hq ↦ hq2 (by rw [hq]; simp)
  have he01 : IsSection2Rank2Seed (mkGDD2 (-1) q⁻¹ (-1)) := by
    rw [isSection2Rank2Seed_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨q, hq2, IsIso.refl _⟩))))))))
  have he12 : IsSection2Rank2Seed (mkGDD2 (-1) (-1 : Kˣ)⁻¹ (-1)) := by
    rw [isSection2Rank2Seed_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨-1, hneg1, IsIso.refl _⟩)))))))
  have he02 : IsSection2Rank2Seed (mkGDD2 (-1) lam⁻¹ (-1)) := by
    rw [isSection2Rank2Seed_iff]
    by_cases hlm1 : lam = -1
    · subst hlm1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨-1, hneg1, IsIso.refl _⟩)))))))
    · have hlam2 : (lam : K) ^ 2 ≠ 1 := by
        intro hsq
        rcases sq_eq_one_iff.mp hsq with h1 | hm1
        · exact hlam (Units.ext h1)
        · exact hlm1 (Units.ext hm1)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨lam, hlam2, IsIso.refl _⟩))))))))
  exact ⟨-1, -1, -1, q⁻¹, (-1 : Kˣ)⁻¹, lam⁻¹,
    inv_ne_one.mpr hq1, inv_ne_one.mpr hneg1, inv_ne_one.mpr hlam,
    he01, he12, he02, hiso⟩

/-- For any diagram in `IsRepairedT7_3_11`, quasi-affineness is equivalent to non-arithmeticity
(standard Lean axioms alone, 0 megatheorems). -/
theorem repaired_T7_3_11_isQuasiAffineGDD_iff_not_isArithmetic {K : Type*} [Field K] [CharZero K]
    {D : GDD 3 K} (h : IsRepairedT7_3_11 D) :
    IsQuasiAffineGDD D ↔ ¬ IsArithmeticGDD D := by
  rw [mainrank3_gluing_iff_not_isArithmetic]
  exact ⟨fun h' ↦ h'.2, fun hna ↦ ⟨Or.inr (repaired_T7_3_11_isSection2GluedCycle h), hna⟩⟩

/-- For any diagram in `IsRepairedT7_3_11`, quasi-affineness is equivalent to exclusion from
Heckenberger's rank-3 Table 2 (`¬ IsRankThreeTableA2GDD D`). -/
theorem repaired_T7_3_11_isQuasiAffineGDD_iff {K : Type*} [Field K] [CharZero K]
    {D : GDD 3 K} (h : IsRepairedT7_3_11 D) :
    IsQuasiAffineGDD D ↔ ¬ IsRankThreeTableA2GDD D := by
  rw [mainrank3_repaired_iff]
  exact ⟨fun h' ↦ h'.2, fun hnt ↦ ⟨Or.inr (repaired_T7_3_11_isSection2GluedCycle h), hnt⟩⟩

/-- **Unconditional Non-Vacuity Quasi-Affine Witness for `IsRepairedT7_3_11` (standard Lean axioms
alone, 0 megatheorems)**: over `ℚ`, the triangle `mkCycle3 (-1) (-1) (-1) 2⁻¹ (-1)⁻¹ 3⁻¹` belongs
to `IsRepairedT7_3_11` and is genuinely quasi-affine (reflecting at vertex `0` yields `q'₁₁ = 2⁻¹`
and `m_{1,2}(q') = -6⁻¹`, which fails admissibility at `(1, 2)`). -/
theorem repaired_T7_3_11_nonvacuous_quasiAffine :
    ∃ D : GDD 3 ℚ, IsRepairedT7_3_11 D ∧ IsQuasiAffineGDD D := by
  let q : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  let lam : ℚˣ := Units.mk0 (3 : ℚ) (by norm_num)
  let D : GDD 3 ℚ := mkCycle3 (-1) (-1) (-1) q⁻¹ (-1 : ℚˣ)⁻¹ lam⁻¹
  have hm1_prim2 : IsPrimRoot 2 (-1 : ℚˣ) := by
    rw [isPrimRoot_iff, IsPrimitiveRoot.iff_def]
    refine ⟨by norm_num, fun l hl ↦ ?_⟩
    by_contra hndvd
    have hodd : Odd l := Nat.not_even_iff_odd.mp (fun hev ↦ hndvd (even_iff_two_dvd.mp hev))
    simp only [Units.val_neg, Units.val_one] at hl
    rw [Odd.neg_one_pow hodd] at hl
    norm_num at hl
  have hrep : IsRepairedT7_3_11 D := by
    refine ⟨q, -1, lam, rfl, ?_, ?_, hm1_prim2, ?_, IsIso.refl D⟩
    · norm_num [q]
    · intro h; have hv := congrArg Units.val h; norm_num [lam] at hv
    · intro h; have hv := congrArg Units.val h; norm_num [q, lam] at hv
  refine ⟨D, hrep, (repaired_T7_3_11_isQuasiAffineGDD_iff_not_isArithmetic hrep).mpr ?_⟩
  intro harith
  rw [isArithmeticGDD_iff, isArithmetic_iff_toUpperBraiding, isArithmeticBraiding_iff] at harith
  let Q : Matrix (Fin 3) (Fin 3) ℚˣ := D.toUpperBraiding
  have hadm := harith.1 [0] 1 2
  rw [reflMatrixWord_cons, reflMatrixWord_nil] at hadm
  have hQ00 : Q 0 0 = -1 := by simp [Q, D]
  have hmut01 : mutualBraiding (valMatrix Q) 0 1 = (2⁻¹ : ℚ) := by
    rw [mutualBraiding_valMatrix]
    simpa [Q, D, q] using
      congrArg Units.val (D.mutualBraiding_toUpperBraiding_of_ne (by decide : (0 : Fin 3) ≠ 1))
  have hmut02 : mutualBraiding (valMatrix Q) 0 2 = (3⁻¹ : ℚ) := by
    rw [mutualBraiding_valMatrix]
    simpa [Q, D, lam] using
      congrArg Units.val (D.mutualBraiding_toUpperBraiding_of_ne (by decide : (0 : Fin 3) ≠ 2))
  have hc01 : braidedCartanInt (valMatrix Q) 0 1 = -1 :=
    braidedCartanInt_eq_neg_one_of_diag_neg_one Q (by decide) hQ00 (by rw [hmut01]; norm_num)
  have hc02 : braidedCartanInt (valMatrix Q) 0 2 = -1 :=
    braidedCartanInt_eq_neg_one_of_diag_neg_one Q (by decide) hQ00 (by rw [hmut02]; norm_num)
  have hR11 : (valMatrix (reflMatrix Q 0)) 1 1 = (2⁻¹ : ℚ) := by
    rw [valMatrix_apply, reflMatrix, reflectBraiding_diag, hc01]
    have hm01 : mutualBraiding Q 0 1 = q⁻¹ := by
      simpa [Q, D] using D.mutualBraiding_toUpperBraiding_of_ne (by decide : (0 : Fin 3) ≠ 1)
    have hQ11 : Q 1 1 = -1 := by simp [Q, D]
    rw [hQ11, hQ00, hm01]
    norm_num [q]
  have hRmut12 : mutualBraiding (valMatrix (reflMatrix Q 0)) 1 2 = -(6⁻¹ : ℚ) := by
    rw [mutualBraiding_valMatrix, reflMatrix, mutualBraiding_reflectBraiding, hc01, hc02]
    have hm12 : mutualBraiding Q 1 2 = (-1 : ℚˣ)⁻¹ := by
      simpa [Q, D] using D.mutualBraiding_toUpperBraiding_of_ne (by decide : (1 : Fin 3) ≠ 2)
    have hm01 : mutualBraiding Q 0 1 = q⁻¹ := by
      simpa [Q, D] using D.mutualBraiding_toUpperBraiding_of_ne (by decide : (0 : Fin 3) ≠ 1)
    have hm02 : mutualBraiding Q 0 2 = lam⁻¹ := by
      simpa [Q, D] using D.mutualBraiding_toUpperBraiding_of_ne (by decide : (0 : Fin 3) ≠ 2)
    rw [hm12, hQ00, hm02, hm01]
    norm_num [q, lam]
  exact not_isAdmissibleAt_rat_of_pos_lt_one (valMatrix (reflMatrix Q 0)) (by decide)
    (by rw [hR11]; norm_num) (by rw [hR11]; norm_num) (by rw [hRmut12]; norm_num) hadm

/-- **Disproof of Literal `T7.3.11` over `ℂ` with Finite-Order Connected Braidings (standard
Lean axioms alone)**: at `q = exp(2πi/5) ∈ R_5`, `μ = -1`, and `λ = -q⁻¹`, `λ * μ * q = 1` holds
and `D` is the 14-root $D(2, 1; \alpha)$ triangle (`isArithmetic_d21AlphaCycle`), hence arithmetic
and not quasi-affine. -/
theorem disproof_printed_T7_3_11 :
    ¬ ∀ Q : Matrix (Fin 3) (Fin 3) ℂˣ,
      (∀ i j : Fin 3, IsOfFinOrder (Q i j)) →
      (gddOfBraiding Q).IsConnected →
      IsPrintedT7_3_11 (gddOfBraiding Q) →
      IsQuasiAffineGDD (gddOfBraiding Q) := by
  intro hall
  let q := complexPrimUnit 5
  have h5 := complexPrimUnit_five_props
  dsimp only at h5
  rcases h5 with ⟨_, _, hq1, hq2, _⟩
  have hq_fin : IsOfFinOrder q := isOfFinOrder_complexPrimUnit (by decide)
  have hm1_fin : IsOfFinOrder (-1 : ℂˣ) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by ext; norm_num⟩
  have hneg1 : (-1 : ℂˣ) ≠ 1 := by
    intro h; have hv := congrArg Units.val h; norm_num at hv
  have hm1_prim2 : IsPrimRoot 2 (-1 : ℂˣ) := by
    rw [isPrimRoot_iff, IsPrimitiveRoot.iff_def]
    refine ⟨by norm_num, fun l hl ↦ ?_⟩
    by_contra hndvd
    have hodd : Odd l := Nat.not_even_iff_odd.mp (fun hev ↦ hndvd (even_iff_two_dvd.mp hev))
    simp only [Units.val_neg, Units.val_one] at hl
    rw [Odd.neg_one_pow hodd] at hl
    norm_num at hl
  let lam : ℂˣ := -q⁻¹
  have hlam_ne1 : lam ≠ 1 := by
    intro h
    apply hq2
    have h1 : -((q : ℂ)⁻¹) = 1 := by simpa [lam] using congrArg Units.val h
    calc (q : ℂ) ^ 2 = ((q : ℂ) * (-((q : ℂ)⁻¹))) ^ 2 := by rw [h1, mul_one]
      _ = 1 := by field_simp
  have hlam_fin : IsOfFinOrder lam := by
    rw [show lam = (-1) * q⁻¹ by simp [lam]]
    exact hm1_fin.mul hq_fin.inv
  let D : GDD 3 ℂ := mkCycle3 (-1) (-1) (-1) q⁻¹ (-1)⁻¹ lam⁻¹
  let Q : Matrix (Fin 3) (Fin 3) ℂˣ := D.toUpperBraiding
  have hQ_ord : ∀ i j : Fin 3, IsOfFinOrder (Q i j) := by
    refine isOfFinOrder_toUpperBraiding (fun i ↦ ?_) (fun i j ↦ ?_)
    · rcases fin3_cases i with rfl | rfl | rfl <;> simp [D, hm1_fin]
    · rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [D, hq_fin, hm1_fin, hlam_fin, IsOfFinOrder.one]
  have hQ_conn : (gddOfBraiding Q).IsConnected := by
    rw [gddOfBraiding_eq, ofBraiding_toUpperBraiding]
    exact isConnected_mkCycle3_of_ne_one (inv_ne_one.mpr hq1) (by simp [hneg1])
  have hQ_printed : IsPrintedT7_3_11 (gddOfBraiding Q) := by
    rw [gddOfBraiding_eq, ofBraiding_toUpperBraiding]
    exact ⟨q, -1, lam, rfl, hq2, hlam_ne1, hm1_prim2, IsIso.refl D⟩
  have hqa := hall Q hQ_ord hQ_conn hQ_printed
  rw [gddOfBraiding_eq, ofBraiding_toUpperBraiding, isQuasiAffineGDD_iff] at hqa
  have hqr_ne1 : q⁻¹ * (-1 : ℂˣ) ≠ 1 := by
    intro h
    apply hq2
    have h1 : (q : ℂ)⁻¹ * (-1 : ℂ) = 1 := by simpa using congrArg Units.val h
    calc (q : ℂ) ^ 2 = ((q : ℂ) * ((q : ℂ)⁻¹ * (-1 : ℂ))) ^ 2 := by rw [h1, mul_one]
      _ = 1 := by field_simp
  have hD_eq : D = mkCycle3 (-1) (-1) (-1) q⁻¹ (-1) (q⁻¹ * -1)⁻¹ := by
    dsimp [D, lam]
    simp
  have harith : D.IsArithmetic := by
    rw [hD_eq]
    exact isArithmetic_d21AlphaCycle (inv_ne_one.mpr hq1) hneg1 hqr_ne1
  exact (isQuasiAffine_iff.mp hqa).2.2.1 harith

/-- Literal printed predicate for item `T2.2.1` (`main.tex` L76152–76178):
`[q] —(q⁻²)— [-1] —(μ⁻²)— [μ]` with only `μ^2 ≠ 1` printed (omitting `q^2 ≠ 1`). -/
def IsPrintedT2_2_1 {K : Type*} [Field K] (D : GDD 3 K) : Prop :=
  ∃ q μ : Kˣ, (μ : K) ^ 2 ≠ 1 ∧ D.IsIso (mkChain3 q (q⁻¹ ^ 2) (-1) (μ⁻¹ ^ 2) μ)

/-- **Disproof of Literal `T2.2.1` (standard Lean axioms alone)**: at `q = -1` and
`μ = exp(2πi/5)` over `ℂ`, `q⁻¹ ^ 2 = 1` disconnects vertex `0`, so the diagram is neither
connected nor quasi-affine. -/
theorem disproof_printed_T2_2_1 :
    ∃ D : GDD 3 ℂ, IsPrintedT2_2_1 D ∧ ¬ D.IsConnected ∧ ¬ IsQuasiAffineGDD D := by
  obtain ⟨_, _, _, hμ2, _⟩ := complexPrimUnit_five_props
  let μ := complexPrimUnit 5
  let D : GDD 3 ℂ := mkChain3 (-1) ((-1 : ℂˣ)⁻¹ ^ 2) (-1) (μ⁻¹ ^ 2) μ
  have hnc : ¬ D.IsConnected := by
    rw [isConnected_mkChain3_iff]
    intro h
    exact h.1 (by simp)
  exact ⟨D, ⟨-1, μ, hμ2, IsIso.refl D⟩, hnc,
    fun hqa ↦ hnc (isQuasiAffine_iff.mp (isQuasiAffineGDD_iff.mp hqa)).2.1⟩

/-- Literal printed predicate for item `T7.1.6` (`main.tex` L77212–77236), which prints the
contradictory conjunction `-1 = q`, `μ ∈ R_3`, `-1 ≠ q`. -/
def IsPrintedT7_1_6 {K : Type*} [CommRing K] (D : GDD 3 K) : Prop :=
  ∃ q μ : Kˣ, -1 = q ∧ IsPrimRoot 3 μ ∧ -1 ≠ q ∧ D.IsIso (mkChain3 q q⁻¹ q (-μ) μ)

/-- Item `T7.1.6` is identically empty over every commutative ring `K`. -/
theorem printed_T7_1_6_empty {K : Type*} [CommRing K] (D : GDD 3 K) :
    ¬ IsPrintedT7_1_6 D := by
  rintro ⟨_, _, h1, _, h2, _⟩
  exact h2 h1

/-- **Headline Disproof of Literal Sufficiency in Theorem 3.1 (standard
Lean axioms alone)**: over the algebraically closed characteristic-zero field
`ℂ`, there exist finite-order connected rank-3 diagonal braidings `Q₁, Q₂, Q₃` whose GDDs satisfy
the literal printed parameter conditions of `T7.2.3`, `T7.3.3`, and `T7.3.11` in `Theorem 3.1`, yet
have finite-dimensional/arithmetic Weyl root systems and therefore fail `IsQuasiAffineGDD`. -/
theorem disproof_literal_mainrank3_sufficiency :
    (∃ Q : Matrix (Fin 3) (Fin 3) ℂˣ,
      (∀ i j : Fin 3, IsOfFinOrder (Q i j)) ∧
      (gddOfBraiding Q).IsConnected ∧
      IsPrintedT7_2_3 (gddOfBraiding Q) ∧
      ¬ IsQuasiAffineGDD (gddOfBraiding Q)) ∧
    (∃ Q : Matrix (Fin 3) (Fin 3) ℂˣ,
      (∀ i j : Fin 3, IsOfFinOrder (Q i j)) ∧
      (gddOfBraiding Q).IsConnected ∧
      IsPrintedT7_3_3 (gddOfBraiding Q) ∧
      ¬ IsQuasiAffineGDD (gddOfBraiding Q)) ∧
    (∃ Q : Matrix (Fin 3) (Fin 3) ℂˣ,
      (∀ i j : Fin 3, IsOfFinOrder (Q i j)) ∧
      (gddOfBraiding Q).IsConnected ∧
      IsPrintedT7_3_11 (gddOfBraiding Q) ∧
      ¬ IsQuasiAffineGDD (gddOfBraiding Q)) := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    exact disproof_printed_T7_2_3 h
  · by_contra h
    push Not at h
    exact disproof_printed_T7_3_3 h
  · by_contra h
    push Not at h
    exact disproof_printed_T7_3_11 h

end Papers.arxiv_2406_12867
