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

public import Papers.arxiv_2406_12867.Prerequisites.RepresentationTheory.NicholsAlgebra.SimpleChainOrder
public import Papers.arxiv_2406_12867.Prelims

import Mathlib.Tactic.Group

/-!
# Rank-2 Classical Reductions, Sporadic Order Triples, and Simple-Chain Counts (`arXiv:2406.12867`)

Establishes the rank-2 structural equivalences for Classical Types 1–7, Row 6, Row 11, and the 30
sporadic cyclotomic generalized Dynkin diagrams in Rows 8–10 and 12–17 of Heckenberger's Table 1
supporting Section 4 (`Quasi-affine Nichols (Lie braided) Algebras with Rank 2`, `main.tex`
L166841–167786) of Tan and Zhang (`arXiv:2406.12867v1`).
-/

public section

open scoped Matrix
open NicholsAlgebra
open NicholsAlgebra.GeneralizedDynkinDiagram
open PaperLib.NicholsAlgebra
open PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram

namespace Papers.arxiv_2406_12867

attribute [local simp] signedCyclotomicOrder_def

/-! ### 1. Isomorphism invariance of rank-2 orders, vertex non-unity, and simple-chain failures -/

/-- Explicit evaluation of `gddOrder2 D` in terms of `D`'s labels. -/
theorem gddOrder2_apply {K : Type*} [CommRing K] (D : GDD 2 K) :
    gddOrder2 D =
      (mulOrderENat (D.vertexLabel 0),
        mulOrderENat (D.edgeLabel 0 1),
        mulOrderENat (D.vertexLabel 1)) := by
  conv_lhs => rw [eq_mkFin2 D]
  rw [gddOrder2_eq, gddOrderTriple_mkFin2]

private lemma isIso_fin2_labels {K : Type*} [CommRing K] {D₁ D₂ : GDD 2 K}
    (hiso : D₁.IsIso D₂) :
    D₁.edgeLabel 0 1 = D₂.edgeLabel 0 1 ∧
      ((D₁.vertexLabel 0 = D₂.vertexLabel 0 ∧ D₁.vertexLabel 1 = D₂.vertexLabel 1) ∨
        (D₁.vertexLabel 0 = D₂.vertexLabel 1 ∧ D₁.vertexLabel 1 = D₂.vertexLabel 0)) := by
  have h1 := eq_mkFin2 D₁
  have h2 := eq_mkFin2 D₂
  have hiso' : (mkFin2 (D₁.vertexLabel 0) (D₁.edgeLabel 0 1) (D₁.vertexLabel 1)).IsIso
      (mkFin2 (D₂.vertexLabel 0) (D₂.edgeLabel 0 1) (D₂.vertexLabel 1)) := by
    rwa [← h1, ← h2]
  exact isIso_mkFin2_iff.mp hiso'

/-- On `Fin 2`, non-unity of both vertex labels is preserved by diagram isomorphism. -/
theorem vertexLabel_ne_one_fin2_iff_of_isIso {K : Type*} [CommRing K] {D₁ D₂ : GDD 2 K}
    (hiso : D₁.IsIso D₂) :
    (D₁.vertexLabel 0 ≠ 1 ∧ D₁.vertexLabel 1 ≠ 1) ↔
      (D₂.vertexLabel 0 ≠ 1 ∧ D₂.vertexLabel 1 ≠ 1) := by
  rcases isIso_fin2_labels hiso with ⟨_, ⟨hd0, hd1⟩ | ⟨hd0, hd1⟩⟩
  · rw [hd0, hd1]
  · rw [hd0, hd1, and_comm]

/-- Diagram isomorphism on `Fin 2` either preserves `gddOrder2` or swaps its outer entries. -/
theorem gddOrder2_eq_or_swap_of_isIso {K : Type*} [CommRing K] {D₁ D₂ : GDD 2 K}
    (hiso : D₁.IsIso D₂) {a b c : ℕ∞} (h₂ : gddOrder2 D₂ = (a, b, c)) :
    gddOrder2 D₁ = (a, b, c) ∨ gddOrder2 D₁ = (c, b, a) := by
  rw [gddOrder2_apply] at h₂ ⊢
  rcases Prod.mk.inj h₂ with ⟨ha, hbc⟩
  rcases Prod.mk.inj hbc with ⟨hb, hc⟩
  rcases isIso_fin2_labels hiso with ⟨he, ⟨hd0, hd1⟩ | ⟨hd0, hd1⟩⟩
  · left; rw [hd0, he, hd1, ha, hb, hc]
  · right; rw [hd0, he, hd1, ha, hb, hc]

/-- `SporadicOrderOmega` is symmetric under swapping the two outer vertex orders. -/
theorem swap_mem_sporadicOrderOmega_iff {a b c : ℕ∞} :
    (c, b, a) ∈ SporadicOrderOmega ↔ (a, b, c) ∈ SporadicOrderOmega := by
  have hwlog : ∀ x y z : ℕ∞, (x, y, z) ∈ SporadicOrderOmega →
      (z, y, x) ∈ SporadicOrderOmega := by
    intro x y z h
    rw [mem_sporadicOrderOmega_iff, mem_heckenbergerSporadicOrderTriples_iff] at h ⊢
    dsimp only at h ⊢
    have sym_swap : ∀ p q r : ℕ,
        ((x, y, z) = ((p : ℕ∞), (q : ℕ∞), (r : ℕ∞)) ∨
          (x, y, z) = ((r : ℕ∞), (q : ℕ∞), (p : ℕ∞))) →
        ((z, y, x) = ((p : ℕ∞), (q : ℕ∞), (r : ℕ∞)) ∨
          (z, y, x) = ((r : ℕ∞), (q : ℕ∞), (p : ℕ∞))) := by
      rintro p q r (h1 | h1)
      · rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact Or.inr rfl
      · rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact Or.inl rfl
    exact h.imp (sym_swap 3 4 3) fun h ↦ h.imp (sym_swap 3 12 2) fun h ↦
      h.imp (sym_swap 4 12 2) fun h ↦ h.imp (sym_swap 3 12 3) fun h ↦
      h.imp (sym_swap 3 4 2) fun h ↦ h.imp (sym_swap 12 4 2) fun h ↦
      h.imp (sym_swap 18 9 3) fun h ↦ h.imp (sym_swap 3 9 2) fun h ↦
      h.imp (sym_swap 18 9 2) fun h ↦ h.imp (sym_swap 4 8 8) fun h ↦
      h.imp (sym_swap 4 8 2) fun h ↦ h.imp (sym_swap 8 8 2) fun h ↦
      h.imp (sym_swap 4 24 3) fun h ↦ h.imp (sym_swap 4 24 24) fun h ↦
      h.imp (sym_swap 3 24 2) fun h ↦ h.imp (sym_swap 24 24 2) fun h ↦
      h.imp (sym_swap 5 5 2) fun h ↦ h.imp (sym_swap 10 5 2) fun h ↦
      h.imp (sym_swap 20 20 2) fun h ↦ h.imp (sym_swap 5 20 2) fun h ↦
      h.imp (sym_swap 30 10 3) fun h ↦ h.imp (sym_swap 5 30 30) fun h ↦
      h.imp (sym_swap 3 30 2) fun h ↦ h.imp (sym_swap 5 30 2) (sym_swap 14 14 2)
  exact ⟨hwlog c b a, hwlog a b c⟩

/-- Membership of `gddOrder2 D` in `SporadicOrderOmega` is invariant under diagram isomorphism. -/
theorem mem_sporadicOrderOmega_iff_of_isIso {K : Type*} [CommRing K] {D₁ D₂ : GDD 2 K}
    (hiso : D₁.IsIso D₂) :
    gddOrder2 D₁ ∈ SporadicOrderOmega ↔ gddOrder2 D₂ ∈ SporadicOrderOmega := by
  have hwlog : ∀ {A B : GDD 2 K}, A.IsIso B →
      gddOrder2 B ∈ SporadicOrderOmega → gddOrder2 A ∈ SporadicOrderOmega := by
    intro A B hab hB
    have hB_eta : gddOrder2 B = ((gddOrder2 B).1, (gddOrder2 B).2.1, (gddOrder2 B).2.2) := rfl
    rcases gddOrder2_eq_or_swap_of_isIso hab hB_eta with hA | hA
    · rw [hA]; exact hB
    · rw [hA, swap_mem_sporadicOrderOmega_iff]; exact hB
  exact ⟨hwlog hiso.symm, hwlog hiso⟩

/-- Every diagram whose order triple belongs to `SporadicOrderOmega` is connected and has both
vertex labels distinct from `1`. -/
theorem connected_and_vertexLabel_ne_one_of_mem_sporadicOrderOmega {K : Type*} [CommRing K]
    {D : GDD 2 K} (h : gddOrder2 D ∈ SporadicOrderOmega) :
    D.IsConnected ∧ D.vertexLabel 0 ≠ 1 ∧ D.vertexLabel 1 ≠ 1 := by
  rw [mem_sporadicOrderOmega_iff, mem_heckenbergerSporadicOrderTriples_iff, gddOrder2_apply] at h
  dsimp only at h
  have hnot1 : mulOrderENat (D.vertexLabel 0) ≠ 1 ∧
      mulOrderENat (D.edgeLabel 0 1) ≠ 1 ∧
      mulOrderENat (D.vertexLabel 1) ≠ 1 := by
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h <;>
      rcases h with h | h <;>
      rcases Prod.mk.inj h with ⟨h0, h12⟩ <;>
      rcases Prod.mk.inj h12 with ⟨he, h1⟩ <;>
      rw [h0, he, h1] <;>
      decide
  rw [isConnected_fin2_iff]
  exact ⟨fun he ↦ hnot1.2.1 (by rw [he, mulOrderENat_one]),
    fun hv0 ↦ hnot1.1 (by rw [hv0, mulOrderENat_one]),
    fun hv1 ↦ hnot1.2.2 (by rw [hv1, mulOrderENat_one])⟩

/-- Explicit characterization of `SimpleChainFailsAt0` on arbitrary `D : GDD 2 K`. -/
theorem simpleChainFailsAt0_iff {K : Type*} [Field K] (D : GDD 2 K) :
    SimpleChainFailsAt0 D ↔ D.vertexLabel 0 * D.edgeLabel 0 1 ≠ 1 ∧ D.vertexLabel 0 ≠ -1 := by
  conv_lhs => rw [eq_mkFin2 D]
  exact simpleChainFailsAt0_mkGDD2_iff _ _ _

/-- Explicit characterization of `SimpleChainFailsAt1` on arbitrary `D : GDD 2 K`. -/
theorem simpleChainFailsAt1_iff {K : Type*} [Field K] (D : GDD 2 K) :
    SimpleChainFailsAt1 D ↔ D.vertexLabel 1 * D.edgeLabel 0 1 ≠ 1 ∧ D.vertexLabel 1 ≠ -1 := by
  conv_lhs => rw [eq_mkFin2 D]
  exact simpleChainFailsAt1_mkGDD2_iff _ _ _

/-- `HasTwoSimpleChainFailures` is invariant under diagram isomorphism on `Fin 2`. -/
theorem hasTwoSimpleChainFailures_iff_of_isIso {K : Type*} [Field K] {D₁ D₂ : GDD 2 K}
    (hiso : D₁.IsIso D₂) :
    HasTwoSimpleChainFailures D₁ ↔ HasTwoSimpleChainFailures D₂ := by
  simp only [hasTwoSimpleChainFailures_iff, simpleChainFailsAt0_iff, simpleChainFailsAt1_iff]
  rcases isIso_fin2_labels hiso with ⟨he, ⟨hd0, hd1⟩ | ⟨hd0, hd1⟩⟩
  · rw [hd0, hd1, he]
  · rw [hd0, hd1, he, and_comm]

/-- `HasOneSimpleChainFailure` is invariant under diagram isomorphism on `Fin 2`. -/
theorem hasOneSimpleChainFailure_iff_of_isIso {K : Type*} [Field K] {D₁ D₂ : GDD 2 K}
    (hiso : D₁.IsIso D₂) :
    HasOneSimpleChainFailure D₁ ↔ HasOneSimpleChainFailure D₂ := by
  simp only [hasOneSimpleChainFailure_iff, simpleChainFailsAt0_iff, simpleChainFailsAt1_iff]
  rcases isIso_fin2_labels hiso with ⟨he, ⟨hd0, hd1⟩ | ⟨hd0, hd1⟩⟩
  · rw [hd0, hd1, he]
  · rw [hd0, hd1, he]
    tauto

/-- Every connected rank-2 GDD satisfies exactly one of `IsSimpleChainGDD`,
`HasOneSimpleChainFailure`, or `HasTwoSimpleChainFailures`. -/
theorem simpleChain_failure_trichotomy {K : Type*} [Field K] {D : GDD 2 K}
    (hconn : D.IsConnected) :
    (IsSimpleChainGDD (by decide : 2 ≤ 2) D ∨
        HasOneSimpleChainFailure D ∨
        HasTwoSimpleChainFailures D) ∧
      ¬ (IsSimpleChainGDD (by decide : 2 ≤ 2) D ∧ HasOneSimpleChainFailure D) ∧
      ¬ (IsSimpleChainGDD (by decide : 2 ≤ 2) D ∧ HasTwoSimpleChainFailures D) ∧
      ¬ (HasOneSimpleChainFailure D ∧ HasTwoSimpleChainFailures D) := by
  have hch : D.IsLabelledChain := (isLabelledChain_fin2_iff_isConnected D).mpr hconn
  have hsc_iff : IsSimpleChainGDD (by decide : 2 ≤ 2) D ↔
      ¬ SimpleChainFailsAt0 D ∧ ¬ SimpleChainFailsAt1 D := by
    rw [isSimpleChainGDD_iff, isSimpleChain_iff, simpleChainFailsAt0_def,
      simpleChainFailsAt1_def, simpleChainCondAt_iff, simpleChainCondAt_iff, not_not, not_not]
    refine ⟨fun ⟨_, hv⟩ ↦ ⟨hv 0, hv 1⟩, fun ⟨h0, h1⟩ ↦ ⟨hch, fun k ↦ ?_⟩⟩
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl <;> assumption
  rw [hsc_iff, hasOneSimpleChainFailure_iff, hasTwoSimpleChainFailures_iff]
  by_cases f0 : SimpleChainFailsAt0 D <;> by_cases f1 : SimpleChainFailsAt1 D <;> simp [f0, f1]

/-! ### 2. Rank-2 characterizations of Classical Types 1–7, Row 6, and Row 11 -/

/-- Explicit evaluation of `chainAttachRight 2 p S eR dR` on `Fin 2`. -/
theorem chainAttachRight_fin2_eq_mkFin2 {K : Type*} [CommRing K] (p : Kˣ)
    (S : Finset (Fin 1)) (eR dR : Kˣ) :
    chainAttachRight 2 p S eR dR = mkFin2 (if (0 : Fin 1) ∈ S then -1 else p) eR dR := by
  refine GeneralizedDynkinDiagram.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
  · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have hlt : (0 : Fin 2).1 < 2 - 1 := by decide
      rw [chainAttachRight_vertexLabel_of_lt (n := 2) p S eR dR hlt]
      have h0 : (⟨(0 : Fin 2).1, hlt⟩ : Fin (2 - 1)) = 0 := rfl
      rw [h0, simpleChainGDD_vertexLabel_of_not_lt p S (by decide)]
      simp
    · rw [chainAttachRight_vertexLabel_of_not_lt (n := 2) p S eR dR (by decide)]
      simp
  · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp
    · simpa using chainAttachRight_edgeLabel_attach (by decide : 2 ≤ 2) p S eR dR
    · rw [(chainAttachRight 2 p S eR dR).edgeLabel_symm 1 0]
      simpa using chainAttachRight_edgeLabel_attach (by decide : 2 ≤ 2) p S eR dR
    · simp

/-- On `Fin 2` over any field, `IsClassicalType7GDD D` coincides with `IsSimpleChainGDD`. -/
theorem isClassicalType7GDD_fin2_iff_isSimpleChainGDD {K : Type*} [Field K] (D : GDD 2 K) :
    IsClassicalType7GDD D ↔ IsSimpleChainGDD (by decide : 2 ≤ 2) D := by
  rw [isClassicalType7GDD_iff, isClassicalType7_def, isSimpleChainGDD_iff,
    isSimpleChain_fin2_iff_exists_simpleChainGDD]
  constructor
  · rintro ⟨_, q, S, hq, hiso⟩
    exact ⟨q⁻¹, S, inv_ne_one.mpr hq, hiso⟩
  · rintro ⟨q, S, hq, hiso⟩
    refine ⟨by decide, q⁻¹, S, inv_ne_one.mpr hq, ?_⟩
    simpa using hiso

/-- Explicit rank-2 form of `IsClassicalType2GDD`: `[q^2] —(q⁻²)— [q]` or `[-1] —(q⁻²)— [q]`
with `(q : K) ^ 2 ≠ 1`. -/
theorem isClassicalType2GDD_fin2_iff {K : Type*} [CommRing K] (D : GDD 2 K) :
    IsClassicalType2GDD D ↔
      ∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧
        (D.IsIso (mkFin2 (q ^ 2) (q⁻¹ ^ 2) q) ∨ D.IsIso (mkFin2 (-1) (q⁻¹ ^ 2) q)) := by
  rw [isClassicalType2GDD_iff, isClassicalType2_def]
  constructor
  · rintro ⟨_, q, S, hq2, hiso⟩
    rw [chainAttachRight_fin2_eq_mkFin2] at hiso
    by_cases h0 : (0 : Fin 1) ∈ S
    · simp only [h0, ↓reduceIte] at hiso
      exact ⟨q, hq2, Or.inr hiso⟩
    · simp only [h0, ↓reduceIte] at hiso
      exact ⟨q, hq2, Or.inl hiso⟩
  · rintro ⟨q, hq2, hiso | hiso⟩
    · refine ⟨by decide, q, ∅, hq2, ?_⟩
      simpa [chainAttachRight_fin2_eq_mkFin2] using hiso
    · refine ⟨by decide, q, {0}, hq2, ?_⟩
      simpa [chainAttachRight_fin2_eq_mkFin2] using hiso

/-- Explicit rank-2 form of `IsClassicalType4GDD`: `[-q⁻¹] —(-q)— [q]` or `[-1] —(-q)— [q]`
with `IsPrimRoot 3 q`. -/
theorem isClassicalType4GDD_fin2_iff {K : Type*} [CommRing K] (D : GDD 2 K) :
    IsClassicalType4GDD D ↔
      ∃ q : Kˣ, IsPrimRoot 3 q ∧
        (D.IsIso (mkFin2 (-q⁻¹) (-q) q) ∨ D.IsIso (mkFin2 (-1) (-q) q)) := by
  rw [isClassicalType4GDD_iff, isClassicalType4_def]
  constructor
  · rintro ⟨_, q, S, hq3, hiso⟩
    rw [chainAttachRight_fin2_eq_mkFin2] at hiso
    by_cases h0 : (0 : Fin 1) ∈ S
    · simp only [h0, ↓reduceIte] at hiso
      exact ⟨q, isPrimRoot_iff.mpr hq3, Or.inr hiso⟩
    · simp only [h0, ↓reduceIte] at hiso
      exact ⟨q, isPrimRoot_iff.mpr hq3, Or.inl hiso⟩
  · rintro ⟨q, hq3, hiso | hiso⟩
    · refine ⟨by decide, q, ∅, isPrimRoot_iff.mp hq3, ?_⟩
      simpa [chainAttachRight_fin2_eq_mkFin2] using hiso
    · refine ⟨by decide, q, {0}, isPrimRoot_iff.mp hq3, ?_⟩
      simpa [chainAttachRight_fin2_eq_mkFin2] using hiso

/-- In rank 2 over any field, `IsClassicalType3GDD` and `IsClassicalType2GDD` define the exact
same class of generalized Dynkin diagrams (via the involution `q ↦ -q⁻¹`). -/
theorem isClassicalType3GDD_fin2_iff_isClassicalType2GDD {K : Type*} [Field K] (D : GDD 2 K) :
    IsClassicalType3GDD D ↔ IsClassicalType2GDD D := by
  rw [isClassicalType3GDD_iff, isClassicalType3_def, isClassicalType2GDD_fin2_iff]
  have hsq_neg_inv : ∀ q : Kˣ, ((-q⁻¹ : Kˣ) : K) ^ 2 ≠ 1 ↔ (q : K) ^ 2 ≠ 1 := by
    intro q
    constructor <;> intro h h1 <;> apply h
    · have hu : q ^ 2 = 1 := Units.ext (by simpa using h1)
      have hi : (-q⁻¹ : Kˣ) ^ 2 = 1 := by rw [neg_sq, inv_pow, hu, inv_one]
      simpa using congrArg Units.val hi
    · have hi : (-q⁻¹ : Kˣ) ^ 2 = 1 := Units.ext (by simpa using h1)
      rw [neg_sq, inv_pow, inv_eq_one] at hi
      simpa using congrArg Units.val hi
  constructor
  · rintro ⟨_, q, S, hq2, hiso⟩
    rw [chainAttachRight_fin2_eq_mkFin2] at hiso
    refine ⟨-q⁻¹, (hsq_neg_inv q).mpr hq2, ?_⟩
    have hp1 : (-q⁻¹ : Kˣ) ^ 2 = q⁻¹ ^ 2 := by rw [neg_sq]
    have hp2 : (-q⁻¹ : Kˣ)⁻¹ ^ 2 = q ^ 2 := by
      have hneg_inv : (-q⁻¹ : Kˣ)⁻¹ = -q := Units.ext (by simp)
      rw [hneg_inv, neg_sq]
    rw [hp1, hp2]
    by_cases h0 : (0 : Fin 1) ∈ S
    · simp only [h0, ↓reduceIte] at hiso
      exact Or.inr hiso
    · simp only [h0, ↓reduceIte] at hiso
      exact Or.inl hiso
  · rintro ⟨q, hq2, hiso | hiso⟩
    · refine ⟨by decide, -q⁻¹, ∅, (hsq_neg_inv q).mpr hq2, ?_⟩
      have hp1 : (-q⁻¹ : Kˣ)⁻¹ ^ 2 = q ^ 2 := by
        have hneg_inv : (-q⁻¹ : Kˣ)⁻¹ = -q := Units.ext (by simp)
        rw [hneg_inv, neg_sq]
      have hp2 : (-q⁻¹ : Kˣ) ^ 2 = q⁻¹ ^ 2 := by rw [neg_sq]
      have hp3 : -(-q⁻¹ : Kˣ)⁻¹ = q := Units.ext (by simp)
      simpa [chainAttachRight_fin2_eq_mkFin2, hp1, hp2, hp3] using hiso
    · refine ⟨by decide, -q⁻¹, {0}, (hsq_neg_inv q).mpr hq2, ?_⟩
      have hp2 : (-q⁻¹ : Kˣ) ^ 2 = q⁻¹ ^ 2 := by rw [neg_sq]
      have hp3 : -(-q⁻¹ : Kˣ)⁻¹ = q := Units.ext (by simp)
      simpa [chainAttachRight_fin2_eq_mkFin2, hp2, hp3] using hiso

/-- In rank 2 over any field, every `IsClassicalType1GDD` diagram belongs to either
`IsClassicalType2GDD` (`S = ∅`) or `IsClassicalType7GDD` (`S = {0}`). -/
theorem isClassicalType1GDD_fin2_subset {K : Type*} [Field K] {D : GDD 2 K}
    (h1 : IsClassicalType1GDD D) :
    IsClassicalType2GDD D ∨ IsClassicalType7GDD D := by
  rw [isClassicalType1GDD_iff, isClassicalType1_def] at h1
  rcases h1 with ⟨_, q, S, hq2, hiso⟩
  rw [chainAttachRight_fin2_eq_mkFin2] at hiso
  by_cases h0 : (0 : Fin 1) ∈ S
  · simp only [h0, ↓reduceIte] at hiso
    right
    rw [isClassicalType7GDD_fin2_iff_isSimpleChainGDD, isSimpleChainGDD_iff]
    refine hiso.symm.isSimpleChain_fin2_iff.mp ?_
    have he_ne1 : q⁻¹ ^ 2 ≠ 1 := by
      intro he1
      rw [inv_pow, inv_eq_one] at he1
      exact hq2 (by simpa using congrArg Units.val he1)
    have hconn_mk : (mkFin2 (-1) (q⁻¹ ^ 2) (q ^ 2)).IsConnected :=
      (isConnected_mkFin2_iff _ _ _).mpr he_ne1
    rw [isSimpleChain_iff]
    refine ⟨(isLabelledChain_fin2_iff_isConnected _).mpr hconn_mk, fun k ↦ ?_⟩
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · rw [simpleChainVertexCond_fin2_zero_iff]
      exact Or.inr (mkFin2_vertexLabel_zero _ _ _)
    · rw [simpleChainVertexCond_fin2_one_iff]
      left
      rw [mkFin2_vertexLabel_one, mkFin2_edgeLabel_zero_one]
      group
  · simp only [h0, ↓reduceIte] at hiso
    left
    rw [isClassicalType2GDD_fin2_iff]
    refine ⟨q, hq2, Or.inl (hiso.trans ?_)⟩
    rw [isIso_mkFin2_iff]
    exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- Classical Type 5 requires `n ≥ 3` and therefore is empty in rank 2. -/
theorem not_isClassicalType5GDD_fin2 {K : Type*} [CommRing K] (D : GDD 2 K) :
    ¬ IsClassicalType5GDD D := by
  rw [isClassicalType5GDD_iff, isClassicalType5_def]
  rintro ⟨h3, _⟩
  omega

/-- Classical Type 6 requires `n ≥ 3` and therefore is empty in rank 2. -/
theorem not_isClassicalType6GDD_fin2 {K : Type*} [CommRing K] (D : GDD 2 K) :
    ¬ IsClassicalType6GDD D := by
  rw [isClassicalType6GDD_iff, isClassicalType6_def]
  rintro ⟨h3, _⟩
  omega

/-- Complete rank-2 reduction of `IsClassicalType1To7GDD` to Types 2, 4, and 7. -/
theorem isClassicalType1To7GDD_fin2_iff {K : Type*} [Field K] (D : GDD 2 K) :
    IsClassicalType1To7GDD D ↔
      IsClassicalType2GDD D ∨ IsClassicalType4GDD D ∨ IsClassicalType7GDD D := by
  rw [isClassicalType1To7GDD_iff, isClassicalType1To7_iff,
    ← isClassicalType1GDD_iff, ← isClassicalType2GDD_iff, ← isClassicalType3GDD_iff,
    ← isClassicalType4GDD_iff, ← isClassicalType5GDD_iff, ← isClassicalType6GDD_iff,
    ← isClassicalType7GDD_iff]
  constructor
  · rintro (h1 | h2 | h3 | h4 | h5 | h6 | h7)
    · rcases isClassicalType1GDD_fin2_subset h1 with h2 | h7
      · exact Or.inl h2
      · exact Or.inr (Or.inr h7)
    · exact Or.inl h2
    · exact Or.inl ((isClassicalType3GDD_fin2_iff_isClassicalType2GDD D).mp h3)
    · exact Or.inr (Or.inl h4)
    · exact absurd h5 (not_isClassicalType5GDD_fin2 D)
    · exact absurd h6 (not_isClassicalType6GDD_fin2 D)
    · exact Or.inr (Or.inr h7)
  · rintro (h2 | h4 | h7)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))

/-- Helper: any `mkFin2 d₀ e d₁` satisfying `(d₀ * e = 1 ∨ d₀ = -1) ∨ (d₁ * e = 1 ∨ d₁ = -1)`
cannot have two simple-chain failures. -/
theorem not_hasTwoSimpleChainFailures_mkFin2_of_hold {K : Type*} [Field K]
    {d₀ e d₁ : Kˣ} (h : (d₀ * e = 1 ∨ d₀ = -1) ∨ (d₁ * e = 1 ∨ d₁ = -1)) :
    ¬ HasTwoSimpleChainFailures (mkFin2 d₀ e d₁) := by
  rw [hasTwoSimpleChainFailures_iff, ← mkGDD2_eq, simpleChainFailsAt0_mkGDD2_iff,
    simpleChainFailsAt1_mkGDD2_iff]
  rcases h with (h0 | h0) | (h1 | h1)
  · exact fun ⟨⟨hne, _⟩, _⟩ ↦ hne h0
  · exact fun ⟨⟨_, hne⟩, _⟩ ↦ hne h0
  · exact fun ⟨_, ⟨hne, _⟩⟩ ↦ hne h1
  · exact fun ⟨_, ⟨_, hne⟩⟩ ↦ hne h1

/-- No classical rank-2 diagram (`Types 1–7`) has two simple-chain failures. -/
theorem not_hasTwoSimpleChainFailures_of_isClassicalType1To7GDD {K : Type*} [Field K]
    {D : GDD 2 K} (hcl : IsClassicalType1To7GDD D) :
    ¬ HasTwoSimpleChainFailures D := by
  rcases (isClassicalType1To7GDD_fin2_iff D).mp hcl with h2 | h4 | h7
  · rcases (isClassicalType2GDD_fin2_iff D).mp h2 with ⟨q, _, hiso | hiso⟩
    · intro htwo
      exact not_hasTwoSimpleChainFailures_mkFin2_of_hold
        (Or.inl (Or.inl (by group))) ((hasTwoSimpleChainFailures_iff_of_isIso hiso).mp htwo)
    · intro htwo
      exact not_hasTwoSimpleChainFailures_mkFin2_of_hold
        (Or.inl (Or.inr rfl)) ((hasTwoSimpleChainFailures_iff_of_isIso hiso).mp htwo)
  · rcases (isClassicalType4GDD_fin2_iff D).mp h4 with ⟨q, _, hiso | hiso⟩
    · intro htwo
      have hmul : (-q⁻¹) * (-q) = 1 := Units.ext (by simp)
      exact not_hasTwoSimpleChainFailures_mkFin2_of_hold
        (Or.inl (Or.inl hmul)) ((hasTwoSimpleChainFailures_iff_of_isIso hiso).mp htwo)
    · intro htwo
      exact not_hasTwoSimpleChainFailures_mkFin2_of_hold
        (Or.inl (Or.inr rfl)) ((hasTwoSimpleChainFailures_iff_of_isIso hiso).mp htwo)
  · rw [isClassicalType7GDD_fin2_iff_isSimpleChainGDD] at h7
    have hsc : IsSimpleChain (by decide : 2 ≤ 2) D := isSimpleChainGDD_iff.mp h7
    have hconn : D.IsConnected :=
      (isLabelledChain_fin2_iff_isConnected D).mp (isSimpleChain_iff.mp hsc).1
    exact fun htwo ↦ (simpleChain_failure_trichotomy hconn).2.2.1 ⟨h7, htwo⟩

/-- No `IsRow6GDD1` diagram has two simple-chain failures. -/
theorem not_hasTwoSimpleChainFailures_of_isRow6GDD1 {K : Type*} [Field K] {D : GDD 2 K}
    (h6 : IsRow6GDD1 D) : ¬ HasTwoSimpleChainFailures D := by
  rw [isRow6GDD1_iff, isTableA1Row6_def] at h6
  rcases h6 with ⟨_, q, _, _, _, hiso⟩
  intro htwo
  exact not_hasTwoSimpleChainFailures_mkFin2_of_hold
    (Or.inr (Or.inl (mul_inv_cancel q))) ((hasTwoSimpleChainFailures_iff_of_isIso hiso).mp htwo)

/-- No `IsRow11GDD1` diagram has two simple-chain failures. -/
theorem not_hasTwoSimpleChainFailures_of_isRow11GDD1 {K : Type*} [Field K] {D : GDD 2 K}
    (h11 : IsRow11GDD1 D) : ¬ HasTwoSimpleChainFailures D := by
  rw [isRow11GDD1_iff, isTableA1Row11_def] at h11
  rcases h11 with ⟨_, _, _, hiso⟩
  intro htwo
  exact not_hasTwoSimpleChainFailures_mkFin2_of_hold
    (Or.inr (Or.inl (by group))) ((hasTwoSimpleChainFailures_iff_of_isIso hiso).mp htwo)

/-! ### 3. Disjointness of Row 6, Row 11, and Classical Type 4 from `SporadicOrderOmega` -/

/-- No `IsRow6GDD1` diagram has order triple in `SporadicOrderOmega`. -/
theorem not_mem_sporadicOrderOmega_of_isRow6GDD1 {K : Type*} [CommRing K] {D : GDD 2 K}
    (h6 : IsRow6GDD1 D) : gddOrder2 D ∉ SporadicOrderOmega := by
  rw [isRow6GDD1_iff, isTableA1Row6_def] at h6
  rcases h6 with ⟨ξ, _, hξ, _, _, hiso⟩
  rw [mem_sporadicOrderOmega_iff_of_isIso hiso, mem_sporadicOrderOmega_iff,
    mem_heckenbergerSporadicOrderTriples_iff, gddOrder2_eq, gddOrderTriple_mkFin2]
  have hξ_ord : mulOrderENat ξ = 3 :=
    (mulOrderENat_units_eq_coe_iff (by decide : 1 ≤ 3)).mpr hξ
  rw [hξ_ord, mulOrderENat_inv]
  dsimp only
  rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h) <;>
    rcases h with h | h <;>
    rcases Prod.mk.inj h with ⟨h0, h12⟩ <;>
    rcases Prod.mk.inj h12 with ⟨he, h1⟩ <;>
    first
    | (exact absurd h0 (by decide))
    | (rw [he] at h1; exact absurd h1 (by decide))

/-- No `IsRow11GDD1` diagram has order triple in `SporadicOrderOmega`. -/
theorem not_mem_sporadicOrderOmega_of_isRow11GDD1 {K : Type*} [CommRing K] {D : GDD 2 K}
    (h11 : IsRow11GDD1 D) : gddOrder2 D ∉ SporadicOrderOmega := by
  rw [isRow11GDD1_iff, isTableA1Row11_def] at h11
  rcases h11 with ⟨q, _, _, hiso⟩
  rw [mem_sporadicOrderOmega_iff_of_isIso hiso, mem_sporadicOrderOmega_iff,
    mem_heckenbergerSporadicOrderTriples_iff, gddOrder2_eq, gddOrderTriple_mkFin2,
    inv_pow, mulOrderENat_inv]
  dsimp only
  intro hmem
  have hlt : ∃ m₀ m₃ : ℕ, 1 ≤ m₀ ∧ m₀ < m₃ ∧
      mulOrderENat q = (m₀ : ℕ∞) ∧ mulOrderENat (q ^ 3) = (m₃ : ℕ∞) := by
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h <;>
      rcases h with h | h <;>
      rcases Prod.mk.inj h with ⟨h0, h12⟩ <;>
      rcases Prod.mk.inj h12 with ⟨he, h1⟩
    all_goals
      try (rw [he] at h1; exact absurd h1 (by decide))
    · exact ⟨4, 8, by decide, by decide, h0, he⟩
    · exact ⟨2, 8, by decide, by decide, h0, he⟩
    · exact ⟨4, 24, by decide, by decide, h0, he⟩
    · exact ⟨2, 24, by decide, by decide, h0, he⟩
    · exact ⟨2, 5, by decide, by decide, h0, he⟩
    · exact ⟨2, 20, by decide, by decide, h0, he⟩
    · exact ⟨5, 30, by decide, by decide, h0, he⟩
    · exact ⟨2, 14, by decide, by decide, h0, he⟩
  rcases hlt with ⟨m₀, m₃, hm₀_pos, hlt_m, hq_ord, hq3_ord⟩
  have hprim : IsPrimitiveRoot (q : K) m₀ :=
    (mulOrderENat_units_eq_coe_iff hm₀_pos).mp hq_ord
  have hq3_calc := mulOrderENat_pow_of_isPrimitiveRoot hm₀_pos hprim 3
  rw [hq3_ord, Nat.cast_inj] at hq3_calc
  have hle : m₀ / m₀.gcd 3 ≤ m₀ := Nat.div_le_self m₀ _
  omega

/-- No `IsClassicalType4GDD` diagram has order triple in `SporadicOrderOmega`. -/
theorem not_mem_sporadicOrderOmega_of_isClassicalType4GDD {K : Type*} [Field K] [CharZero K]
    {D : GDD 2 K} (h4 : IsClassicalType4GDD D) : gddOrder2 D ∉ SporadicOrderOmega := by
  have no_mid6 : ∀ a c : ℕ∞, (a, (6 : ℕ∞), c) ∉ SporadicOrderOmega := by
    intro a c
    rw [mem_sporadicOrderOmega_iff, mem_heckenbergerSporadicOrderTriples_iff]
    dsimp only
    rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h) <;>
      rcases h with h | h <;>
      rcases Prod.mk.inj h with ⟨_, h12⟩ <;>
      rcases Prod.mk.inj h12 with ⟨he, _⟩ <;>
      exact absurd he (by decide)
  rcases (isClassicalType4GDD_fin2_iff D).mp h4 with ⟨q, hq3, hiso | hiso⟩
  · rw [mem_sporadicOrderOmega_iff_of_isIso hiso, gddOrder2_eq, gddOrderTriple_mkFin2]
    have h2 : mulOrderENat (-q) = 6 := by
      simpa using mulOrderENat_neg_pow_of_isPrimitiveRoot (by decide : 1 ≤ 3)
        (isPrimRoot_iff.mp hq3) 1
    rw [h2]
    exact no_mid6 _ _
  · rw [mem_sporadicOrderOmega_iff_of_isIso hiso, gddOrder2_eq, gddOrderTriple_mkFin2]
    have h2 : mulOrderENat (-q) = 6 := by
      simpa using mulOrderENat_neg_pow_of_isPrimitiveRoot (by decide : 1 ≤ 3)
        (isPrimRoot_iff.mp hq3) 1
    rw [h2]
    exact no_mid6 _ _

/-! ### 4. Decomposition, exact order triples, and simple-chain counts for the 30 sporadic GDDs -/

/-- Disjunction of the five sporadic GDDs in Table 1 having two simple-chain failures
(`Lemma 4.2`). -/
def IsTwoFailureSporadicGDD {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  IsRow8GDD1 D ∨ IsRow9GDD1 D ∨ IsRow10GDD1 D ∨ IsRow13GDD1 D ∨ IsRow16GDD1 D

@[simp]
theorem isTwoFailureSporadicGDD_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsTwoFailureSporadicGDD D ↔
      IsRow8GDD1 D ∨ IsRow9GDD1 D ∨ IsRow10GDD1 D ∨ IsRow13GDD1 D ∨ IsRow16GDD1 D := by
  rfl

/-- Disjunction of the 25 sporadic GDDs in Table 1 having one simple-chain failure. -/
def IsOneFailureSporadicGDD {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  IsRow8GDD2 D ∨ IsRow8GDD3 D ∨ IsRow8GDD4 D ∨ IsRow8GDD5 D ∨
    IsRow9GDD2 D ∨ IsRow9GDD3 D ∨
    IsRow10GDD2 D ∨ IsRow10GDD3 D ∨
    IsRow12GDD1 D ∨ IsRow12GDD2 D ∨ IsRow12GDD3 D ∨
    IsRow13GDD2 D ∨ IsRow13GDD3 D ∨ IsRow13GDD4 D ∨
    IsRow14GDD1 D ∨ IsRow14GDD2 D ∨
    IsRow15GDD1 D ∨ IsRow15GDD2 D ∨ IsRow15GDD3 D ∨ IsRow15GDD4 D ∨
    IsRow16GDD2 D ∨ IsRow16GDD3 D ∨ IsRow16GDD4 D ∨
    IsRow17GDD1 D ∨ IsRow17GDD2 D

@[simp]
theorem isOneFailureSporadicGDD_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsOneFailureSporadicGDD D ↔
      IsRow8GDD2 D ∨ IsRow8GDD3 D ∨ IsRow8GDD4 D ∨ IsRow8GDD5 D ∨
        IsRow9GDD2 D ∨ IsRow9GDD3 D ∨
        IsRow10GDD2 D ∨ IsRow10GDD3 D ∨
        IsRow12GDD1 D ∨ IsRow12GDD2 D ∨ IsRow12GDD3 D ∨
        IsRow13GDD2 D ∨ IsRow13GDD3 D ∨ IsRow13GDD4 D ∨
        IsRow14GDD1 D ∨ IsRow14GDD2 D ∨
        IsRow15GDD1 D ∨ IsRow15GDD2 D ∨ IsRow15GDD3 D ∨ IsRow15GDD4 D ∨
        IsRow16GDD2 D ∨ IsRow16GDD3 D ∨ IsRow16GDD4 D ∨
        IsRow17GDD1 D ∨ IsRow17GDD2 D := by
  rfl

private lemma isTableA1Row8_iff_parts {K : Type*} [CommRing K] (D : GDD 2 K) :
    IsTableA1Row8 D ↔
      IsRow8GDD1 D ∨ IsRow8GDD2 D ∨ IsRow8GDD3 D ∨ IsRow8GDD4 D ∨ IsRow8GDD5 D := by
  simp only [isTableA1Row8_def, isRow8GDD1_iff, isRow8GDD2_iff, isRow8GDD3_iff,
    isRow8GDD4_iff, isRow8GDD5_iff, isPrimRoot_iff]
  aesop

private lemma isTableA1Row9_iff_parts {K : Type*} [CommRing K] (D : GDD 2 K) :
    IsTableA1Row9 D ↔ IsRow9GDD1 D ∨ IsRow9GDD2 D ∨ IsRow9GDD3 D := by
  simp only [isTableA1Row9_def, isRow9GDD1_iff, isRow9GDD2_iff, isRow9GDD3_iff, isPrimRoot_iff]
  aesop

private lemma isTableA1Row10_iff_parts {K : Type*} [CommRing K] (D : GDD 2 K) :
    IsTableA1Row10 D ↔ IsRow10GDD1 D ∨ IsRow10GDD2 D ∨ IsRow10GDD3 D := by
  simp only [isTableA1Row10_def, isRow10GDD1_iff, isRow10GDD2_iff, isRow10GDD3_iff, isPrimRoot_iff]
  aesop

private lemma isTableA1Row12_iff_parts {K : Type*} [CommRing K] (D : GDD 2 K) :
    IsTableA1Row12 D ↔ IsRow12GDD1 D ∨ IsRow12GDD2 D ∨ IsRow12GDD3 D := by
  simp only [isTableA1Row12_def, isRow12GDD1_iff, isRow12GDD2_iff, isRow12GDD3_iff, isPrimRoot_iff]
  aesop

private lemma isTableA1Row13_iff_parts {K : Type*} [CommRing K] (D : GDD 2 K) :
    IsTableA1Row13 D ↔ IsRow13GDD1 D ∨ IsRow13GDD2 D ∨ IsRow13GDD3 D ∨ IsRow13GDD4 D := by
  simp only [isTableA1Row13_def, isRow13GDD1_iff, isRow13GDD2_iff, isRow13GDD3_iff,
    isRow13GDD4_iff, isPrimRoot_iff]
  aesop

private lemma isTableA1Row14_iff_parts {K : Type*} [CommRing K] (D : GDD 2 K) :
    IsTableA1Row14 D ↔ IsRow14GDD1 D ∨ IsRow14GDD2 D := by
  simp only [isTableA1Row14_def, isRow14GDD1_iff, isRow14GDD2_iff, isPrimRoot_iff]
  aesop

private lemma isTableA1Row15_iff_parts {K : Type*} [CommRing K] (D : GDD 2 K) :
    IsTableA1Row15 D ↔ IsRow15GDD1 D ∨ IsRow15GDD2 D ∨ IsRow15GDD3 D ∨ IsRow15GDD4 D := by
  simp only [isTableA1Row15_def, isRow15GDD1_iff, isRow15GDD2_iff, isRow15GDD3_iff,
    isRow15GDD4_iff, isPrimRoot_iff]
  aesop

private lemma isTableA1Row16_iff_parts {K : Type*} [CommRing K] (D : GDD 2 K) :
    IsTableA1Row16 D ↔ IsRow16GDD1 D ∨ IsRow16GDD2 D ∨ IsRow16GDD3 D ∨ IsRow16GDD4 D := by
  simp only [isTableA1Row16_def, isRow16GDD1_iff, isRow16GDD2_iff, isRow16GDD3_iff,
    isRow16GDD4_iff, isPrimRoot_iff]
  aesop

private lemma isTableA1Row17_iff_parts {K : Type*} [CommRing K] (D : GDD 2 K) :
    IsTableA1Row17 D ↔ IsRow17GDD1 D ∨ IsRow17GDD2 D := by
  simp only [isTableA1Row17_def, isRow17GDD1_iff, isRow17GDD2_iff, isPrimRoot_iff]
  aesop

/-- `IsTableA1SporadicRow D` is equivalent to `IsTwoFailureSporadicGDD D ∨
IsOneFailureSporadicGDD D`. -/
theorem isTableA1SporadicRow_iff_two_or_one {K : Type*} [CommRing K] (D : GDD 2 K) :
    IsTableA1SporadicRow D ↔ IsTwoFailureSporadicGDD D ∨ IsOneFailureSporadicGDD D := by
  rw [isTableA1SporadicRow_iff, isTableA1Row8_iff_parts, isTableA1Row9_iff_parts,
    isTableA1Row10_iff_parts, isTableA1Row12_iff_parts, isTableA1Row13_iff_parts,
    isTableA1Row14_iff_parts, isTableA1Row15_iff_parts, isTableA1Row16_iff_parts,
    isTableA1Row17_iff_parts, isTwoFailureSporadicGDD_iff, isOneFailureSporadicGDD_iff]
  constructor
  · rintro ((a1 | b1 | b2 | b3 | b4) | (a2 | b5 | b6) | (a3 | b7 | b8) |
        (b9 | b10 | b11) | (a4 | b12 | b13 | b14) | (b15 | b16) |
        (b17 | b18 | b19 | b20) | (a5 | b21 | b22 | b23) | (b24 | b25))
    · exact Or.inl (Or.inl a1)
    · exact Or.inr (Or.inl b1)
    · exact Or.inr (Or.inr (Or.inl b2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl b3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b4))))
    · exact Or.inl (Or.inr (Or.inl a2))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b5)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b6))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inl a3)))
    · refine Or.inr ?_; (iterate 6 right); exact Or.inl b7
    · refine Or.inr ?_; (iterate 7 right); exact Or.inl b8
    · refine Or.inr ?_; (iterate 8 right); exact Or.inl b9
    · refine Or.inr ?_; (iterate 9 right); exact Or.inl b10
    · refine Or.inr ?_; (iterate 10 right); exact Or.inl b11
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl a4))))
    · refine Or.inr ?_; (iterate 11 right); exact Or.inl b12
    · refine Or.inr ?_; (iterate 12 right); exact Or.inl b13
    · refine Or.inr ?_; (iterate 13 right); exact Or.inl b14
    · refine Or.inr ?_; (iterate 14 right); exact Or.inl b15
    · refine Or.inr ?_; (iterate 15 right); exact Or.inl b16
    · refine Or.inr ?_; (iterate 16 right); exact Or.inl b17
    · refine Or.inr ?_; (iterate 17 right); exact Or.inl b18
    · refine Or.inr ?_; (iterate 18 right); exact Or.inl b19
    · refine Or.inr ?_; (iterate 19 right); exact Or.inl b20
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr a5))))
    · refine Or.inr ?_; (iterate 20 right); exact Or.inl b21
    · refine Or.inr ?_; (iterate 21 right); exact Or.inl b22
    · refine Or.inr ?_; (iterate 22 right); exact Or.inl b23
    · refine Or.inr ?_; (iterate 23 right); exact Or.inl b24
    · refine Or.inr ?_; (iterate 23 right); exact Or.inr b25
  · rintro ((a1 | a2 | a3 | a4 | a5) |
        (b1 | b2 | b3 | b4 | b5 | b6 | b7 | b8 | b9 | b10 | b11 | b12 |
         b13 | b14 | b15 | b16 | b17 | b18 | b19 | b20 | b21 | b22 | b23 | b24 | b25))
    · exact Or.inl (Or.inl a1)
    · exact Or.inr (Or.inl (Or.inl a2))
    · exact Or.inr (Or.inr (Or.inl (Or.inl a3)))
    · (iterate 4 right); exact Or.inl (Or.inl a4)
    · (iterate 7 right); exact Or.inl (Or.inl a5)
    · exact Or.inl (Or.inr (Or.inl b1))
    · exact Or.inl (Or.inr (Or.inr (Or.inl b2)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl b3))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr b4))))
    · exact Or.inr (Or.inl (Or.inr (Or.inl b5)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr b6)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl b7))))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr b8))))
    · (iterate 3 right); exact Or.inl (Or.inl b9)
    · (iterate 3 right); exact Or.inl (Or.inr (Or.inl b10))
    · (iterate 3 right); exact Or.inl (Or.inr (Or.inr b11))
    · (iterate 4 right); exact Or.inl (Or.inr (Or.inl b12))
    · (iterate 4 right); exact Or.inl (Or.inr (Or.inr (Or.inl b13)))
    · (iterate 4 right); exact Or.inl (Or.inr (Or.inr (Or.inr b14)))
    · (iterate 5 right); exact Or.inl (Or.inl b15)
    · (iterate 5 right); exact Or.inl (Or.inr b16)
    · (iterate 6 right); exact Or.inl (Or.inl b17)
    · (iterate 6 right); exact Or.inl (Or.inr (Or.inl b18))
    · (iterate 6 right); exact Or.inl (Or.inr (Or.inr (Or.inl b19)))
    · (iterate 6 right); exact Or.inl (Or.inr (Or.inr (Or.inr b20)))
    · (iterate 7 right); exact Or.inl (Or.inr (Or.inl b21))
    · (iterate 7 right); exact Or.inl (Or.inr (Or.inr (Or.inl b22)))
    · (iterate 7 right); exact Or.inl (Or.inr (Or.inr (Or.inr b23)))
    · (iterate 8 right); exact Or.inl b24
    · (iterate 8 right); exact Or.inr b25

/-- None of the 24 `IsOneFailureSporadicGDD` diagrams has two simple-chain failures (21 have right
vertex `-1` and the remaining 3 satisfy `d₁ * e = 1` identically in `Kˣ`). -/
theorem not_hasTwoSimpleChainFailures_of_isOneFailureSporadicGDD {K : Type*} [Field K]
    {D : GDD 2 K} (h1 : IsOneFailureSporadicGDD D) :
    ¬ HasTwoSimpleChainFailures D := by
  have hm1 : ∀ {d₀ e : Kˣ} {A : GDD 2 K}, A.IsIso (mkFin2 d₀ e (-1)) →
      ¬ HasTwoSimpleChainFailures A := fun hiso htwo ↦
    not_hasTwoSimpleChainFailures_mkFin2_of_hold (Or.inr (Or.inr rfl))
      ((hasTwoSimpleChainFailures_iff_of_isIso hiso).mp htwo)
  rw [isOneFailureSporadicGDD_iff] at h1
  rcases h1 with h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases isRow8GDD2_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow8GDD3_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow8GDD4_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow8GDD5_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow9GDD2_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow9GDD3_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow10GDD2_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow10GDD3_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow12GDD1_iff.mp h with ⟨q, _, hiso⟩
    exact fun htwo ↦ not_hasTwoSimpleChainFailures_mkFin2_of_hold
      (Or.inr (Or.inl (inv_mul_cancel q))) ((hasTwoSimpleChainFailures_iff_of_isIso hiso).mp htwo)
  · rcases isRow12GDD2_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow12GDD3_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow13GDD2_iff.mp h with ⟨q, _, hiso⟩
    exact fun htwo ↦ not_hasTwoSimpleChainFailures_mkFin2_of_hold
      (Or.inr (Or.inl (inv_mul_cancel q))) ((hasTwoSimpleChainFailures_iff_of_isIso hiso).mp htwo)
  · rcases isRow13GDD3_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow13GDD4_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow14GDD1_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow14GDD2_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow15GDD1_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow15GDD2_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow15GDD3_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow15GDD4_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow16GDD2_iff.mp h with ⟨q, _, hiso⟩
    have hmul : (-q⁻¹ ^ 4) * (-q ^ 4) = 1 := by
      rw [neg_mul_neg]
      group
    exact fun htwo ↦ not_hasTwoSimpleChainFailures_mkFin2_of_hold
      (Or.inr (Or.inl hmul)) ((hasTwoSimpleChainFailures_iff_of_isIso hiso).mp htwo)
  · rcases isRow16GDD3_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow16GDD4_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow17GDD1_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso
  · rcases isRow17GDD2_iff.mp h with ⟨_, _, hiso⟩; exact hm1 hiso

private lemma ord_pow {K : Type*} [CommRing K] {q : Kˣ} {m : ℕ}
    (hm : 1 ≤ m) (hq : IsPrimRoot m q) (k : ℕ) :
    mulOrderENat (q ^ k) = ((m / m.gcd k : ℕ) : ℕ∞) :=
  mulOrderENat_pow_of_isPrimitiveRoot hm (isPrimRoot_iff.mp hq) k

private lemma ord_inv_pow {K : Type*} [CommRing K] {q : Kˣ} {m : ℕ}
    (hm : 1 ≤ m) (hq : IsPrimRoot m q) (k : ℕ) :
    mulOrderENat (q⁻¹ ^ k) = ((m / m.gcd k : ℕ) : ℕ∞) :=
  mulOrderENat_inv_pow_of_isPrimitiveRoot hm (isPrimRoot_iff.mp hq) k

private lemma ord_neg_pow {K : Type*} [Field K] [CharZero K] {q : Kˣ} {m : ℕ}
    (hm : 1 ≤ m) (hq : IsPrimRoot m q) (k : ℕ) :
    mulOrderENat (-(q ^ k)) = ((signedCyclotomicOrder (m / m.gcd k) : ℕ) : ℕ∞) :=
  mulOrderENat_neg_pow_of_isPrimitiveRoot hm (isPrimRoot_iff.mp hq) k

private lemma ord_neg_inv_pow {K : Type*} [Field K] [CharZero K] {q : Kˣ} {m : ℕ}
    (hm : 1 ≤ m) (hq : IsPrimRoot m q) (k : ℕ) :
    mulOrderENat (-(q⁻¹ ^ k)) = ((signedCyclotomicOrder (m / m.gcd k) : ℕ) : ℕ∞) :=
  mulOrderENat_neg_inv_pow_of_isPrimitiveRoot hm (isPrimRoot_iff.mp hq) k

/-- Symmetric order-triple predicate matching Heckenberger's 25 sporadic `(a, b, c)` triples. -/
def HasSymOrder {K : Type*} [CommRing K] (D : GDD 2 K) (a b c : ℕ) : Prop :=
  gddOrder2 D = ((a : ℕ∞), (b : ℕ∞), (c : ℕ∞)) ∨
    gddOrder2 D = ((c : ℕ∞), (b : ℕ∞), (a : ℕ∞))

@[simp]
theorem hasSymOrder_iff {K : Type*} [CommRing K] {D : GDD 2 K} {a b c : ℕ} :
    HasSymOrder D a b c ↔
      gddOrder2 D = ((a : ℕ∞), (b : ℕ∞), (c : ℕ∞)) ∨
        gddOrder2 D = ((c : ℕ∞), (b : ℕ∞), (a : ℕ∞)) := by
  rfl

private lemma hasSymOrder_of_mkFin2 {K : Type*} [CommRing K] {D : GDD 2 K} {d₀ e d₁ : Kˣ}
    (hiso : D.IsIso (mkFin2 d₀ e d₁)) {a b c : ℕ}
    (ha : mulOrderENat d₀ = (a : ℕ∞)) (hb : mulOrderENat e = (b : ℕ∞))
    (hc : mulOrderENat d₁ = (c : ℕ∞)) :
    HasSymOrder D a b c := by
  rw [hasSymOrder_iff]
  apply gddOrder2_eq_or_swap_of_isIso hiso
  rw [gddOrder2_eq, gddOrderTriple_mkFin2, ha, hb, hc]

/-- Exact order triples (`HasSymOrder`) of all 30 sporadic diagrams in Table 1 (`main.tex`
L166904–167760). -/
theorem hasSymOrder_of_isRow8GDD1 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow8GDD1 D) : HasSymOrder D 3 4 3 := by
  rcases isRow8GDD1_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_neg_inv_pow (by decide) hq 2)
    (by simpa using ord_neg_pow (by decide) hq 3)
    (by simpa using ord_neg_pow (by decide) hq 2)

theorem hasSymOrder_of_isRow8GDD2 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow8GDD2 D) : HasSymOrder D 3 12 2 := by
  rcases isRow8GDD2_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_neg_inv_pow (by decide) hq 2)
    (by simpa using ord_inv_pow (by decide) hq 1)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow8GDD3 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow8GDD3 D) : HasSymOrder D 3 12 2 := by
  rcases isRow8GDD3_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_neg_pow (by decide) hq 2)
    (by simpa using ord_neg_pow (by decide) hq 1)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow8GDD4 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow8GDD4 D) : HasSymOrder D 4 12 2 := by
  rcases isRow8GDD4_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_neg_pow (by decide) hq 3)
    (by simpa using ord_pow (by decide) hq 1)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow8GDD5 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow8GDD5 D) : HasSymOrder D 4 12 2 := by
  rcases isRow8GDD5_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_neg_pow (by decide) hq 3)
    (by simpa using ord_neg_inv_pow (by decide) hq 1)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow9GDD1 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow9GDD1 D) : HasSymOrder D 3 12 3 := by
  rcases isRow9GDD1_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_neg_pow (by decide) hq 2)
    (by simpa using ord_pow (by decide) hq 1)
    (by simpa using ord_neg_pow (by decide) hq 2)

theorem hasSymOrder_of_isRow9GDD2 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow9GDD2 D) : HasSymOrder D 3 4 2 := by
  rcases isRow9GDD2_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_neg_pow (by decide) hq 2)
    (by simpa using ord_pow (by decide) hq 3)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow9GDD3 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow9GDD3 D) : HasSymOrder D 12 4 2 := by
  rcases isRow9GDD3_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_neg_inv_pow (by decide) hq 1)
    (by simpa using ord_neg_pow (by decide) hq 3)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow10GDD1 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow10GDD1 D) : HasSymOrder D 18 9 3 := by
  rcases isRow10GDD1_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_neg_pow (by decide) hq 1)
    (by simpa using ord_inv_pow (by decide) hq 2)
    (by simpa using ord_pow (by decide) hq 3)

theorem hasSymOrder_of_isRow10GDD2 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow10GDD2 D) : HasSymOrder D 3 9 2 := by
  rcases isRow10GDD2_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_pow (by decide) hq 3)
    (by simpa using ord_inv_pow (by decide) hq 1)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow10GDD3 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow10GDD3 D) : HasSymOrder D 18 9 2 := by
  rcases isRow10GDD3_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_neg_pow (by decide) hq 2)
    (by simpa using ord_pow (by decide) hq 1)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow12GDD1 {K : Type*} [CommRing K] {D : GDD 2 K}
    (h : IsRow12GDD1 D) : HasSymOrder D 4 8 8 := by
  rcases isRow12GDD1_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_pow (by decide) hq 2)
    (by simpa using ord_pow (by decide) hq 1)
    (by simpa using ord_inv_pow (by decide) hq 1)

theorem hasSymOrder_of_isRow12GDD2 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow12GDD2 D) : HasSymOrder D 4 8 2 := by
  rcases isRow12GDD2_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_pow (by decide) hq 2)
    (by simpa using ord_neg_inv_pow (by decide) hq 1)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow12GDD3 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow12GDD3 D) : HasSymOrder D 8 8 2 := by
  rcases isRow12GDD3_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_pow (by decide) hq 1)
    (by simpa using ord_neg_pow (by decide) hq 1)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow13GDD1 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow13GDD1 D) : HasSymOrder D 4 24 3 := by
  rcases isRow13GDD1_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_pow (by decide) hq 6)
    (by simpa using ord_neg_inv_pow (by decide) hq 1)
    (by simpa using ord_neg_inv_pow (by decide) hq 4)

theorem hasSymOrder_of_isRow13GDD2 {K : Type*} [CommRing K] {D : GDD 2 K}
    (h : IsRow13GDD2 D) : HasSymOrder D 4 24 24 := by
  rcases isRow13GDD2_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_pow (by decide) hq 6)
    (by simpa using ord_pow (by decide) hq 1)
    (by simpa using ord_inv_pow (by decide) hq 1)

theorem hasSymOrder_of_isRow13GDD3 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow13GDD3 D) : HasSymOrder D 3 24 2 := by
  rcases isRow13GDD3_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_neg_inv_pow (by decide) hq 4)
    (by simpa using ord_pow (by decide) hq 5)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow13GDD4 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow13GDD4 D) : HasSymOrder D 24 24 2 := by
  rcases isRow13GDD4_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_pow (by decide) hq 1)
    (by simpa using ord_inv_pow (by decide) hq 5)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow14GDD1 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow14GDD1 D) : HasSymOrder D 5 5 2 := by
  rcases isRow14GDD1_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_pow (by decide) hq 1)
    (by simpa using ord_pow (by decide) hq 2)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow14GDD2 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow14GDD2 D) : HasSymOrder D 10 5 2 := by
  rcases isRow14GDD2_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_neg_inv_pow (by decide) hq 2)
    (by simpa using ord_inv_pow (by decide) hq 2)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow15GDD1 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow15GDD1 D) : HasSymOrder D 20 20 2 := by
  rcases isRow15GDD1_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_pow (by decide) hq 1)
    (by simpa using ord_inv_pow (by decide) hq 3)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow15GDD2 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow15GDD2 D) : HasSymOrder D 20 20 2 := by
  rcases isRow15GDD2_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_neg_pow (by decide) hq 1)
    (by simpa using ord_neg_inv_pow (by decide) hq 3)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow15GDD3 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow15GDD3 D) : HasSymOrder D 5 20 2 := by
  rcases isRow15GDD3_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_neg_inv_pow (by decide) hq 2)
    (by simpa using ord_pow (by decide) hq 3)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow15GDD4 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow15GDD4 D) : HasSymOrder D 5 20 2 := by
  rcases isRow15GDD4_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_neg_inv_pow (by decide) hq 2)
    (by simpa using ord_neg_pow (by decide) hq 3)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow16GDD1 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow16GDD1 D) : HasSymOrder D 30 10 3 := by
  rcases isRow16GDD1_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_neg_pow (by decide) hq 1)
    (by simpa using ord_neg_inv_pow (by decide) hq 3)
    (by simpa using ord_pow (by decide) hq 5)

theorem hasSymOrder_of_isRow16GDD2 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow16GDD2 D) : HasSymOrder D 5 30 30 := by
  rcases isRow16GDD2_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_pow (by decide) hq 3)
    (by simpa using ord_neg_pow (by decide) hq 4)
    (by simpa using ord_neg_inv_pow (by decide) hq 4)

theorem hasSymOrder_of_isRow16GDD3 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow16GDD3 D) : HasSymOrder D 3 30 2 := by
  rcases isRow16GDD3_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_pow (by decide) hq 5)
    (by simpa using ord_neg_inv_pow (by decide) hq 2)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow16GDD4 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow16GDD4 D) : HasSymOrder D 5 30 2 := by
  rcases isRow16GDD4_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_pow (by decide) hq 3)
    (by simpa using ord_neg_pow (by decide) hq 2)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow17GDD1 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow17GDD1 D) : HasSymOrder D 14 14 2 := by
  rcases isRow17GDD1_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_neg_pow (by decide) hq 1)
    (by simpa using ord_neg_inv_pow (by decide) hq 3)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

theorem hasSymOrder_of_isRow17GDD2 {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsRow17GDD2 D) : HasSymOrder D 14 14 2 := by
  rcases isRow17GDD2_iff.mp h with ⟨q, hq, hiso⟩
  exact hasSymOrder_of_mkFin2 hiso
    (by simpa using ord_neg_inv_pow (by decide) hq 2)
    (by simpa using ord_neg_pow (by decide) hq 3)
    (mulOrderENat_units_eq_two_iff.mpr (by simp))

/-- Every sporadic Table 1 diagram (`Rows 8–10, 12–17`) has `gddOrder2 D ∈ SporadicOrderOmega`. -/
theorem mem_sporadicOrderOmega_of_isTableA1SporadicRow {K : Type*} [Field K] [CharZero K]
    {D : GDD 2 K} (h : IsTableA1SporadicRow D) :
    gddOrder2 D ∈ SporadicOrderOmega := by
  rw [mem_sporadicOrderOmega_iff, mem_heckenbergerSporadicOrderTriples_iff]
  dsimp only
  rcases (isTableA1SporadicRow_iff_two_or_one D).mp h with h2 | h1
  · rw [isTwoFailureSporadicGDD_iff] at h2
    rcases h2 with h0 | h0 | h0 | h0 | h0
    · exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow8GDD1 h0))
    · (iterate 3 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow9GDD1 h0))
    · (iterate 6 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow10GDD1 h0))
    · (iterate 12 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow13GDD1 h0))
    · (iterate 20 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow16GDD1 h0))
  · rw [isOneFailureSporadicGDD_iff] at h1
    rcases h1 with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 |
        h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
    · exact Or.inr (Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow8GDD2 h0)))
    · exact Or.inr (Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow8GDD3 h0)))
    · (iterate 2 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow8GDD4 h0))
    · (iterate 2 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow8GDD5 h0))
    · (iterate 4 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow9GDD2 h0))
    · (iterate 5 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow9GDD3 h0))
    · (iterate 7 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow10GDD2 h0))
    · (iterate 8 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow10GDD3 h0))
    · (iterate 9 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow12GDD1 h0))
    · (iterate 10 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow12GDD2 h0))
    · (iterate 11 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow12GDD3 h0))
    · (iterate 13 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow13GDD2 h0))
    · (iterate 14 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow13GDD3 h0))
    · (iterate 15 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow13GDD4 h0))
    · (iterate 16 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow14GDD1 h0))
    · (iterate 17 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow14GDD2 h0))
    · (iterate 18 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow15GDD1 h0))
    · (iterate 18 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow15GDD2 h0))
    · (iterate 19 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow15GDD3 h0))
    · (iterate 19 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow15GDD4 h0))
    · (iterate 21 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow16GDD2 h0))
    · (iterate 22 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow16GDD3 h0))
    · (iterate 23 right); exact Or.inl (hasSymOrder_iff.mp (hasSymOrder_of_isRow16GDD4 h0))
    · (iterate 24 right); exact hasSymOrder_iff.mp (hasSymOrder_of_isRow17GDD1 h0)
    · (iterate 24 right); exact hasSymOrder_iff.mp (hasSymOrder_of_isRow17GDD2 h0)

/-- Every diagram in `IsTwoFailureSporadicGDD` (`Row8_1`, `Row9_1`, `Row10_1`, `Row13_1`,
`Row16_1`) is connected, has non-`1` vertex labels, and genuinely satisfies
`HasTwoSimpleChainFailures` (confirming non-redundancy of all five exclusions in `Lemma 4.2`). -/
theorem twoFailureSporadicGDD_valid {K : Type*} [Field K] [CharZero K] {D : GDD 2 K}
    (h : IsTwoFailureSporadicGDD D) :
    D.IsConnected ∧ D.vertexLabel 0 ≠ 1 ∧ D.vertexLabel 1 ≠ 1 ∧ HasTwoSimpleChainFailures D := by
  have hmem : gddOrder2 D ∈ SporadicOrderOmega :=
    mem_sporadicOrderOmega_of_isTableA1SporadicRow
      ((isTableA1SporadicRow_iff_two_or_one D).mpr (Or.inl h))
  rcases connected_and_vertexLabel_ne_one_of_mem_sporadicOrderOmega hmem with ⟨hc, hv0, hv1⟩
  refine ⟨hc, hv0, hv1, ?_⟩
  have ne1_of_ord : ∀ {x : Kˣ} {k : ℕ}, 2 ≤ k → mulOrderENat x = (k : ℕ∞) → x ≠ 1 := by
    intro x k hk hord hx
    rw [hx, mulOrderENat_one] at hord
    have : 1 = k := Nat.cast_inj.mp hord
    omega
  have nem1_of_ord : ∀ {x : Kˣ} {k : ℕ}, k ≠ 2 → mulOrderENat x = (k : ℕ∞) → x ≠ -1 := by
    intro x k hk hord hx
    have h2 : mulOrderENat x = 2 := by rw [hx]; exact mulOrderENat_units_eq_two_iff.mpr (by simp)
    rw [hord] at h2
    exact hk (Nat.cast_inj.mp h2)
  rw [isTwoFailureSporadicGDD_iff] at h
  rcases h with h0 | h0 | h0 | h0 | h0
  · rcases isRow8GDD1_iff.mp h0 with ⟨q, hq, hiso⟩
    rw [hasTwoSimpleChainFailures_iff_of_isIso hiso, hasTwoSimpleChainFailures_iff, ← mkGDD2_eq,
      simpleChainFailsAt0_mkGDD2_iff, simpleChainFailsAt1_mkGDD2_iff]
    have hp0 : (-q⁻¹ ^ 2) * (-q ^ 3) = q ^ 1 := by rw [neg_mul_neg]; group
    have hp1 : (-q ^ 2) * (-q ^ 3) = q ^ 5 := by rw [neg_mul_neg]; group
    refine ⟨⟨?_, nem1_of_ord (by decide : 3 ≠ 2)
        (by simpa using ord_neg_inv_pow (by decide) hq 2)⟩,
      ⟨?_, nem1_of_ord (by decide : 3 ≠ 2) (by simpa using ord_neg_pow (by decide) hq 2)⟩⟩
    · rw [hp0]; exact ne1_of_ord (by decide : 2 ≤ 12) (by simpa using ord_pow (by decide) hq 1)
    · rw [hp1]; exact ne1_of_ord (by decide : 2 ≤ 12) (by simpa using ord_pow (by decide) hq 5)
  · rcases isRow9GDD1_iff.mp h0 with ⟨q, hq, hiso⟩
    rw [hasTwoSimpleChainFailures_iff_of_isIso hiso, hasTwoSimpleChainFailures_iff, ← mkGDD2_eq,
      simpleChainFailsAt0_mkGDD2_iff, simpleChainFailsAt1_mkGDD2_iff]
    have hp : (-q ^ 2) * q = -(q ^ 3) := by rw [neg_mul]; congr 1; group
    have hprod : (-q ^ 2) * q ≠ 1 := by
      rw [hp]; exact ne1_of_ord (by decide : 2 ≤ 4) (by simpa using ord_neg_pow (by decide) hq 3)
    have hnem1 : -q ^ 2 ≠ -1 :=
      nem1_of_ord (by decide : 3 ≠ 2) (by simpa using ord_neg_pow (by decide) hq 2)
    exact ⟨⟨hprod, hnem1⟩, ⟨hprod, hnem1⟩⟩
  · rcases isRow10GDD1_iff.mp h0 with ⟨q, hq, hiso⟩
    rw [hasTwoSimpleChainFailures_iff_of_isIso hiso, hasTwoSimpleChainFailures_iff, ← mkGDD2_eq,
      simpleChainFailsAt0_mkGDD2_iff, simpleChainFailsAt1_mkGDD2_iff]
    have hp0 : (-q) * (q⁻¹ ^ 2) = -(q⁻¹ ^ 1) := by rw [neg_mul]; congr 1; group
    have hp1 : (q ^ 3) * (q⁻¹ ^ 2) = q ^ 1 := by group
    refine ⟨⟨?_, nem1_of_ord (by decide : 18 ≠ 2) (by simpa using ord_neg_pow (by decide) hq 1)⟩,
      ⟨?_, nem1_of_ord (by decide : 3 ≠ 2) (by simpa using ord_pow (by decide) hq 3)⟩⟩
    · rw [hp0]
      exact ne1_of_ord (by decide : 2 ≤ 18) (by simpa using ord_neg_inv_pow (by decide) hq 1)
    · rw [hp1]; exact ne1_of_ord (by decide : 2 ≤ 9) (by simpa using ord_pow (by decide) hq 1)
  · rcases isRow13GDD1_iff.mp h0 with ⟨q, hq, hiso⟩
    rw [hasTwoSimpleChainFailures_iff_of_isIso hiso, hasTwoSimpleChainFailures_iff, ← mkGDD2_eq,
      simpleChainFailsAt0_mkGDD2_iff, simpleChainFailsAt1_mkGDD2_iff]
    have hp0 : (q ^ 6) * (-q⁻¹) = -(q ^ 5) := by rw [mul_neg]; congr 1; group
    have hp1 : (-q⁻¹ ^ 4) * (-q⁻¹) = q⁻¹ ^ 5 := by rw [neg_mul_neg]; group
    refine ⟨⟨?_, nem1_of_ord (by decide : 4 ≠ 2) (by simpa using ord_pow (by decide) hq 6)⟩,
      ⟨?_, nem1_of_ord (by decide : 3 ≠ 2) (by simpa using ord_neg_inv_pow (by decide) hq 4)⟩⟩
    · rw [hp0]; exact ne1_of_ord (by decide : 2 ≤ 24) (by simpa using ord_neg_pow (by decide) hq 5)
    · rw [hp1]; exact ne1_of_ord (by decide : 2 ≤ 24) (by simpa using ord_inv_pow (by decide) hq 5)
  · rcases isRow16GDD1_iff.mp h0 with ⟨q, hq, hiso⟩
    rw [hasTwoSimpleChainFailures_iff_of_isIso hiso, hasTwoSimpleChainFailures_iff, ← mkGDD2_eq,
      simpleChainFailsAt0_mkGDD2_iff, simpleChainFailsAt1_mkGDD2_iff]
    have hp0 : (-q) * (-q⁻¹ ^ 3) = q⁻¹ ^ 2 := by rw [neg_mul_neg]; group
    have hp1 : (q ^ 5) * (-q⁻¹ ^ 3) = -(q ^ 2) := by rw [mul_neg]; congr 1; group
    refine ⟨⟨?_, nem1_of_ord (by decide : 30 ≠ 2) (by simpa using ord_neg_pow (by decide) hq 1)⟩,
      ⟨?_, nem1_of_ord (by decide : 3 ≠ 2) (by simpa using ord_pow (by decide) hq 5)⟩⟩
    · rw [hp0]; exact ne1_of_ord (by decide : 2 ≤ 15) (by simpa using ord_inv_pow (by decide) hq 2)
    · rw [hp1]; exact ne1_of_ord (by decide : 2 ≤ 30) (by simpa using ord_neg_pow (by decide) hq 2)

end Papers.arxiv_2406_12867
