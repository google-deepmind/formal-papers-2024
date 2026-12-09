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

public import PaperLib.RepresentationTheory.NicholsAlgebra.HeckenbergerClassification
import all PaperLib.RepresentationTheory.NicholsAlgebra.GeneralizedDynkinDiagram
import all PaperLib.RepresentationTheory.NicholsAlgebra.HeckenbergerClassification
import Mathlib.Data.Finset.Sort

/-!
# Extended Simple Chains, Connectedness, and Contiguous Sub-Diagram Reductions

Develops the edge-labelling, connectedness, and contiguous interval sub-diagram structure for
Heckenberger's simple chains `simpleChainGDD`, right-attached chains `chainAttachRight`, and
fork-attached chains `chainAttachFork`, and proves that every generalized Dynkin diagram in
Classical Types 1–7 (`IsClassicalType1To7`) embeds as a connected induced sub-diagram into Rows
1–10 of Heckenberger's Table C (`IsHeckenbergerClassical`).

## Main declarations

* `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.chainAttachRight_edgeLabel_def`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.chainAttachRight_edgeLabel_of_not_adj`
* `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.chainAttachFork_edgeLabel_def`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.chainAttachFork_edgeLabel_lt`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.chainAttachFork_edgeLabel_attach_first`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.chainAttachFork_edgeLabel_attach_second`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.chainAttachFork_edgeLabel_leaves`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.chainAttachFork_edgeLabel_eq_one_of_lt_stem`
* `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.simpleChainGDD_neg_one_vertexLabel`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.simpleChainGDD_neg_one_eq_empty`
* `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.isConnected_simpleChainGDD`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.isConnected_chainAttachRight`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.isConnected_chainAttachFork`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.IsClassicalType1To7.isConnected`
* `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.subDiagramEmb`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.IsClassicalType1To7.isHeckenbergerClassical`
* `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.exists_orderEmb_induce_iso`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.not_isConnected_induce_of_cut`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.isClassicalType7_induce_simpleChainGDD`,
  `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.chainAttachRight_induce_dichotomy`

## References

* I. Heckenberger, *Classification of arithmetic root systems*,
  Adv. Math. **220** (2009), 59–124, Section 2 and Table C.
-/

public section

namespace PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram

open _root_.NicholsAlgebra _root_.NicholsAlgebra.GeneralizedDynkinDiagram

/-! ### 1. Edge-label equations for `chainAttachRight`, `chainAttachFork`, and `q = -1` chains -/

section EdgeAPI

/-- Definitional formula for `(chainAttachRight n q S eR dR).edgeLabel i j`. -/
theorem chainAttachRight_edgeLabel_def {K : Type*} [CommRing K] {n : ℕ} (q : Kˣ)
    (S : Finset (Fin (n - 1))) (eR dR : Kˣ) (i j : Fin n) :
    (chainAttachRight n q S eR dR).edgeLabel i j =
      if hi : i.1 < n - 1 then
        if hj : j.1 < n - 1 then
          (simpleChainGDD (n - 1) q S).edgeLabel ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else if i.1 = n - 2 ∧ j.1 = n - 1 then eR else 1
      else
        if _ : j.1 < n - 1 then
          if j.1 = n - 2 ∧ i.1 = n - 1 then eR else 1
        else 1 := by
  rfl

/-- Non-consecutive vertices in `chainAttachRight` carry edge label `1`. -/
theorem chainAttachRight_edgeLabel_of_not_adj {K : Type*} [CommRing K] {n : ℕ} (q : Kˣ)
    (S : Finset (Fin (n - 1))) (eR dR : Kˣ) {i j : Fin n}
    (h1 : j.1 ≠ i.1 + 1) (h2 : i.1 ≠ j.1 + 1) :
    (chainAttachRight n q S eR dR).edgeLabel i j = 1 := by
  rw [chainAttachRight_edgeLabel_def]
  split_ifs with hi hj hattach1 hj2 hattach2
  · exact simpleChainGDD_edgeLabel_of_not_adj q S h1 h2
  · omega
  · rfl
  · omega
  · rfl
  · rfl

/-- Definitional formula for `(chainAttachFork n q S eF₁ eF₂ dF₁ dF₂ eL).edgeLabel i j`. -/
theorem chainAttachFork_edgeLabel_def {K : Type*} [CommRing K] {n : ℕ} (q : Kˣ)
    (S : Finset (Fin (n - 2))) (eF₁ eF₂ dF₁ dF₂ eL : Kˣ) (i j : Fin n) :
    (chainAttachFork n q S eF₁ eF₂ dF₁ dF₂ eL).edgeLabel i j =
      if i = j then 1
      else if hi : i.1 < n - 2 then
        if hj : j.1 < n - 2 then
          (simpleChainGDD (n - 2) q S).edgeLabel ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else if i.1 = n - 3 ∧ j.1 = n - 2 then eF₁
        else if i.1 = n - 3 ∧ j.1 = n - 1 then eF₂
        else 1
      else if _ : j.1 < n - 2 then
        if j.1 = n - 3 ∧ i.1 = n - 2 then eF₁
        else if j.1 = n - 3 ∧ i.1 = n - 1 then eF₂
        else 1
      else eL := by
  rfl

/-- On the chain stem `{0, …, n - 3}`, `chainAttachFork` agrees on edges with
`simpleChainGDD (n - 2) q S`. -/
@[simp]
theorem chainAttachFork_edgeLabel_lt {K : Type*} [CommRing K] {n : ℕ} (q : Kˣ)
    (S : Finset (Fin (n - 2))) (eF₁ eF₂ dF₁ dF₂ eL : Kˣ) {i j : Fin n}
    (hi : i.1 < n - 2) (hj : j.1 < n - 2) :
    (chainAttachFork n q S eF₁ eF₂ dF₁ dF₂ eL).edgeLabel i j =
      (simpleChainGDD (n - 2) q S).edgeLabel ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
  rw [chainAttachFork_edgeLabel_def]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, hi, hj]

/-- Edge label between stem endpoint `n - 3` and second fork leaf `n - 1` (`n ≥ 3`). -/
@[simp]
theorem chainAttachFork_edgeLabel_attach_second {K : Type*} [CommRing K] {n : ℕ} (hn : 3 ≤ n)
    (q : Kˣ) (S : Finset (Fin (n - 2))) (eF₁ eF₂ dF₁ dF₂ eL : Kˣ) :
    (chainAttachFork n q S eF₁ eF₂ dF₁ dF₂ eL).edgeLabel
      ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩ = eF₂ := by
  rw [chainAttachFork_edgeLabel_def]
  have hne : (⟨n - 3, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  have hi : n - 3 < n - 2 := by omega
  have hj : ¬ n - 1 < n - 2 := by omega
  have hj2 : n - 1 ≠ n - 2 := by omega
  simp [hne, hi, hj, hj2]

/-- Every stem vertex strictly left of `n - 3` has edge label `1` to both fork leaves. -/
theorem chainAttachFork_edgeLabel_eq_one_of_lt_stem {K : Type*} [CommRing K] {n : ℕ}
    (hn : 3 ≤ n) (q : Kˣ) (S : Finset (Fin (n - 2))) (eF₁ eF₂ dF₁ dF₂ eL : Kˣ)
    {i j : Fin n} (hi : i.1 < n - 3) (hj : n - 2 ≤ j.1) :
    (chainAttachFork n q S eF₁ eF₂ dF₁ dF₂ eL).edgeLabel i j = 1 := by
  rw [chainAttachFork_edgeLabel_def]
  have hne : i ≠ j := by
    intro h; subst h; omega
  have hi2 : i.1 < n - 2 := by omega
  have hj2 : ¬ j.1 < n - 2 := by omega
  have hi3 : i.1 ≠ n - 3 := by omega
  simp [hne, hi2, hj2, hi3]

/-- In the unit group of a commutative ring, `(-1)⁻¹ = -1`. -/
theorem units_neg_one_inv {K : Type*} [CommRing K] : (-1 : Kˣ)⁻¹ = (-1 : Kˣ) := by
  apply inv_eq_of_mul_eq_one_right
  ext
  simp

/-- At parameter `q = -1`, every vertex of `simpleChainGDD n (-1) S` carries `-1`. -/
@[simp]
theorem simpleChainGDD_neg_one_vertexLabel {K : Type*} [CommRing K] {n : ℕ}
    (S : Finset (Fin n)) (k : Fin n) :
    (simpleChainGDD n (-1 : Kˣ) S).vertexLabel k = -1 := by
  by_cases hk : k.1 + 1 < n
  · rw [simpleChainGDD_vertexLabel_of_lt (-1) S hk]
    simp
  · rw [simpleChainGDD_vertexLabel_of_not_lt (-1) S hk]
    split_ifs <;> rfl

/-- At parameter `q = -1`, `simpleChainGDD n (-1) S` is independent of the sign-flip subset `S`. -/
theorem simpleChainGDD_neg_one_eq_empty {K : Type*} [CommRing K] (n : ℕ) (S : Finset (Fin n)) :
    simpleChainGDD n (-1 : Kˣ) S = simpleChainGDD n (-1 : Kˣ) ∅ := by
  refine GeneralizedDynkinDiagram.ext (funext fun i ↦ by simp) (funext fun i ↦ funext fun j ↦ ?_)
  by_cases h1 : j.1 = i.1 + 1
  · rw [simpleChainGDD_edgeLabel_succ (-1) S h1, simpleChainGDD_edgeLabel_succ (-1) ∅ h1]
    simp
  · by_cases h2 : i.1 = j.1 + 1
    · rw [(simpleChainGDD n (-1) S).edgeLabel_symm,
        (simpleChainGDD n (-1) ∅).edgeLabel_symm,
        simpleChainGDD_edgeLabel_succ (-1) S h2,
        simpleChainGDD_edgeLabel_succ (-1) ∅ h2]
      simp
    · rw [simpleChainGDD_edgeLabel_of_not_adj (-1) S h1 h2,
        simpleChainGDD_edgeLabel_of_not_adj (-1) ∅ h1 h2]

end EdgeAPI

/-! ### 2. Connectedness of simple chains, right extensions, fork extensions, and Types 1–7 -/

section Connectedness

private lemma reachable_of_succ_adj {G : Type*} [CommGroup G] {n : ℕ}
    (D : GeneralizedDynkinDiagram (Fin n) G)
    (hstep : ∀ i : Fin n, (hi : i.1 + 1 < n) → D.edgeLabel i ⟨i.1 + 1, hi⟩ ≠ 1) :
    ∀ (d : ℕ) (a b : Fin n), b.1 = a.1 + d → D.graph.Reachable a b
  | 0, a, b, hab => by
    have heq : a = b := Fin.ext (by omega)
    subst heq
    exact SimpleGraph.Reachable.refl _
  | d + 1, a, b, hab => by
    have hc_lt : a.1 + d < n := by omega
    let c : Fin n := ⟨a.1 + d, hc_lt⟩
    have hreach_ac : D.graph.Reachable a c := reachable_of_succ_adj D hstep d a c rfl
    have hc_succ : c.1 + 1 < n := by dsimp [c]; omega
    have hb_eq : (⟨c.1 + 1, hc_succ⟩ : Fin n) = b := Fin.ext (by dsimp [c]; omega)
    have hadj : D.graph.Adj c b := by
      rw [graph_adj, ← hb_eq]
      exact hstep c hc_succ
    exact hreach_ac.trans hadj.reachable

private lemma isConnected_of_succ_edgeLabel_ne_one {G : Type*} [CommGroup G] {n : ℕ}
    (hn : 1 ≤ n) (D : GeneralizedDynkinDiagram (Fin n) G)
    (hstep : ∀ i : Fin n, (hi : i.1 + 1 < n) → D.edgeLabel i ⟨i.1 + 1, hi⟩ ≠ 1) :
    D.IsConnected := by
  rw [isConnected_iff]
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun i j ↦ ?_⟩
  by_cases hij : i.1 ≤ j.1
  · exact reachable_of_succ_adj D hstep (j.1 - i.1) i j (by omega)
  · exact (reachable_of_succ_adj D hstep (i.1 - j.1) j i (by omega)).symm

/-- Every `simpleChainGDD n q S` with `1 ≤ n` and `q ≠ 1` is connected. -/
theorem isConnected_simpleChainGDD {K : Type*} [CommRing K] {n : ℕ} (hn : 1 ≤ n)
    {q : Kˣ} (hq : q ≠ 1) (S : Finset (Fin n)) :
    (simpleChainGDD n q S).IsConnected := by
  refine isConnected_of_succ_edgeLabel_ne_one hn _ fun i hi ↦ ?_
  rw [simpleChainGDD_edgeLabel_succ q S rfl]
  split_ifs
  · exact hq
  · exact inv_ne_one.mpr hq

/-- Every `chainAttachRight n q S eR dR` with `2 ≤ n`, `q ≠ 1`, and `eR ≠ 1` is connected. -/
theorem isConnected_chainAttachRight {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    {q : Kˣ} (hq : q ≠ 1) (S : Finset (Fin (n - 1))) {eR : Kˣ} (heR : eR ≠ 1) (dR : Kˣ) :
    (chainAttachRight n q S eR dR).IsConnected := by
  refine isConnected_of_succ_edgeLabel_ne_one (by omega) _ fun i hi ↦ ?_
  set j : Fin n := ⟨i.1 + 1, hi⟩
  by_cases hi2 : i.1 + 1 < n - 1
  · have hi1 : i.1 < n - 1 := by omega
    rw [chainAttachRight_edgeLabel_lt q S eR dR hi1 hi2,
      simpleChainGDD_edgeLabel_succ q S rfl]
    split_ifs
    · exact hq
    · exact inv_ne_one.mpr hq
  · have hi_eq : i = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hi_eq, hj_eq, chainAttachRight_edgeLabel_attach hn]
    exact heR

/-- Every `chainAttachFork n q S eF₁ eF₂ dF₁ dF₂ eL` with `3 ≤ n`, `q ≠ 1`, `eF₁ ≠ 1`, and
`eF₂ ≠ 1` is connected. -/
theorem isConnected_chainAttachFork {K : Type*} [CommRing K] {n : ℕ} (hn : 3 ≤ n)
    {q : Kˣ} (hq : q ≠ 1) (S : Finset (Fin (n - 2)))
    {eF₁ eF₂ : Kˣ} (heF₁ : eF₁ ≠ 1) (heF₂ : eF₂ ≠ 1) (dF₁ dF₂ eL : Kˣ) :
    (chainAttachFork n q S eF₁ eF₂ dF₁ dF₂ eL).IsConnected := by
  set D := chainAttachFork n q S eF₁ eF₂ dF₁ dF₂ eL
  let hub : Fin n := ⟨n - 3, by omega⟩
  have hstem : ∀ (d : ℕ) (a : Fin n), a.1 + d = n - 3 → D.graph.Reachable a hub := by
    intro d
    induction d with
    | zero =>
      intro a ha
      have heq : a = hub := Fin.ext (by dsimp [hub]; omega)
      subst heq
      exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro a ha
      let b : Fin n := ⟨a.1 + 1, by omega⟩
      have hadj : D.graph.Adj a b := by
        rw [graph_adj]
        have ha_lt : a.1 < n - 2 := by omega
        have hb_lt : b.1 < n - 2 := by dsimp [b]; omega
        rw [chainAttachFork_edgeLabel_lt q S eF₁ eF₂ dF₁ dF₂ eL ha_lt hb_lt,
          simpleChainGDD_edgeLabel_succ q S rfl]
        split_ifs
        · exact hq
        · exact inv_ne_one.mpr hq
      exact hadj.reachable.trans (ih b (by dsimp [b]; omega))
  have hhub : ∀ i : Fin n, D.graph.Reachable hub i := by
    intro i
    by_cases hi : i.1 ≤ n - 3
    · exact (hstem (n - 3 - i.1) i (by omega)).symm
    · by_cases hi2 : i.1 = n - 2
      · have hieq : i = ⟨n - 2, by omega⟩ := Fin.ext hi2
        rw [hieq]
        exact SimpleGraph.Adj.reachable (by
          rw [graph_adj]
          exact chainAttachFork_edgeLabel_first hn q S eF₁ eF₂ dF₁ dF₂ eL ▸ heF₁)
      · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hieq]
        exact SimpleGraph.Adj.reachable (by
          rw [graph_adj]
          exact chainAttachFork_edgeLabel_attach_second hn q S eF₁ eF₂ dF₁ dF₂ eL ▸ heF₂)
  rw [isConnected_iff]
  have _ : Nonempty (Fin n) := ⟨hub⟩
  exact ⟨fun i j ↦ (hhub i).symm.trans (hhub j)⟩

/-- If `(q : K) ^ 2 ≠ 1`, then `q ≠ 1`, `q ^ 2 ≠ 1`, and `q⁻¹ ^ 2 ≠ 1` in `Kˣ`. -/
theorem units_ne_one_of_val_sq_ne_one {K : Type*} [CommRing K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) :
    q ≠ 1 ∧ q ^ 2 ≠ 1 ∧ q⁻¹ ^ 2 ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; apply hq2; rw [h, Units.val_one, one_pow]
  · intro h; apply hq2; simpa using congrArg Units.val h
  · intro h; apply hq2
    rw [inv_pow] at h
    have hpow : q ^ 2 = 1 := inv_eq_one.mp h
    simpa using congrArg Units.val hpow

/-- For a primitive cube root of unity `q : Kˣ`, both `-q ≠ 1` and `-q⁻¹ ≠ 1` hold in `Kˣ`. -/
theorem units_neg_ne_one_of_primRoot_three {K : Type*} [CommRing K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 3) :
    -q ≠ 1 ∧ -q⁻¹ ≠ 1 := by
  have hneg : -q ≠ 1 := by
    intro h
    have hv : -(q : K) = 1 := by simpa using congrArg Units.val h
    have hq_m1 : (q : K) = -1 := by
      calc
        (q : K) = -(-(q : K)) := (neg_neg _).symm
        _ = -1 := by rw [hv]
    have h3 : (q : K) ^ 3 = 1 := hq.pow_eq_one
    rw [hq_m1] at h3
    have hm1_cube : (-1 : K) ^ 3 = -1 := by ring
    rw [hm1_cube] at h3
    exact hq.ne_one (by decide) (hq_m1.trans h3)
  refine ⟨hneg, fun hinv ↦ hneg ?_⟩
  have h1 : (-q⁻¹)⁻¹ = 1 := by rw [hinv, inv_one]
  have h2 : (-q⁻¹)⁻¹ = -q := by
    apply inv_eq_of_mul_eq_one_right
    ext
    simp
  rwa [← h2]

/-- Every generalized Dynkin diagram belonging to Classical Types 1–7 (`IsClassicalType1To7`) is
connected. -/
theorem IsClassicalType1To7.isConnected {K : Type*} [CommRing K] {n : ℕ}
    {D : GeneralizedDynkinDiagram (Fin n) Kˣ} (hcl : IsClassicalType1To7 D) :
    D.IsConnected := by
  rw [isClassicalType1To7_iff] at hcl
  rcases hcl with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · rw [isClassicalType1_def] at h1
    rcases h1 with ⟨hn, q, S, hq2, hiso⟩
    have ⟨hq1, _, hqi2⟩ := units_ne_one_of_val_sq_ne_one hq2
    exact hiso.isConnected_iff.mpr (isConnected_chainAttachRight hn hq1 S hqi2 (q ^ 2))
  · rw [isClassicalType2_def] at h2
    rcases h2 with ⟨hn, q, S, hq2, hiso⟩
    have ⟨_, hqp2, hqi2⟩ := units_ne_one_of_val_sq_ne_one hq2
    exact hiso.isConnected_iff.mpr (isConnected_chainAttachRight hn hqp2 S hqi2 q)
  · rw [isClassicalType3_def] at h3
    rcases h3 with ⟨hn, q, S, hq2, hiso⟩
    have ⟨_, hqp2, hqi2⟩ := units_ne_one_of_val_sq_ne_one hq2
    exact hiso.isConnected_iff.mpr (isConnected_chainAttachRight hn hqi2 S hqp2 (-q⁻¹))
  · rw [isClassicalType4_def] at h4
    rcases h4 with ⟨hn, q, S, hq3, hiso⟩
    have ⟨hmq, hmqi⟩ := units_neg_ne_one_of_primRoot_three hq3
    exact hiso.isConnected_iff.mpr (isConnected_chainAttachRight hn hmqi S hmq q)
  · rw [isClassicalType5_def] at h5
    rcases h5 with ⟨hn, q, S, hq1, hiso⟩
    have hqi : q⁻¹ ≠ 1 := inv_ne_one.mpr hq1
    exact hiso.isConnected_iff.mpr (isConnected_chainAttachFork hn hq1 S hqi hqi q q 1)
  · rw [isClassicalType6_def] at h6
    rcases h6 with ⟨hn, q, S, hq2, hiso⟩
    have ⟨hq1, _, _⟩ := units_ne_one_of_val_sq_ne_one hq2
    have hqi : q⁻¹ ≠ 1 := inv_ne_one.mpr hq1
    exact hiso.isConnected_iff.mpr
      (isConnected_chainAttachFork hn hq1 S hqi hqi (-1) (-1) (q ^ 2))
  · rw [isClassicalType7_def] at h7
    rcases h7 with ⟨hn, q, S, hq1, hiso⟩
    exact hiso.isConnected_iff.mpr (isConnected_simpleChainGDD hn (inv_ne_one.mpr hq1) S)

end Connectedness

/-! ### 3. Contiguous interval embeddings and Table C sufficiency (`Types 1–7 → Classical`) -/

section SubEmbeddings

/-- Contiguous interval embedding `i ↦ a + i` from `Fin n` into `Fin m` (`a + n ≤ m`). -/
def subDiagramEmb (a n m : ℕ) (h : a + n ≤ m) : Fin n ↪ Fin m where
  toFun i := ⟨a + i.1, by omega⟩
  inj' i j hij := Fin.ext (by have hv := congrArg Fin.val hij; dsimp at hv; omega)

@[simp]
theorem subDiagramEmb_val (a n m : ℕ) (h : a + n ≤ m) (i : Fin n) :
    (subDiagramEmb a n m h i).1 = a + i.1 := by
  rfl

private lemma simpleChainGDD_induce_suffix {K : Type*} [CommRing K] (k n : ℕ) (q : Kˣ)
    (S : Finset (Fin n)) :
    (simpleChainGDD (k + n) q (S.map (subDiagramEmb k n (k + n) (le_refl _)))).induce
      (subDiagramEmb k n (k + n) (le_refl _)) =
      simpleChainGDD n q S := by
  set emb := subDiagramEmb k n (k + n) (le_refl _)
  refine GeneralizedDynkinDiagram.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
  · rw [induce_vertexLabel]
    by_cases hi : i.1 + 1 < n
    · have hik : (emb i).1 + 1 < k + n := by simp [emb]; omega
      rw [simpleChainGDD_vertexLabel_of_lt q _ hik, simpleChainGDD_vertexLabel_of_lt q S hi]
      dsimp only
      have hnext_eq : (⟨(emb i).1 + 1, hik⟩ : Fin (k + n)) = emb ⟨i.1 + 1, hi⟩ :=
        Fin.ext (by simp [emb]; omega)
      rw [hnext_eq]
      classical simp only [Finset.mem_map']
    · have hik : ¬ (emb i).1 + 1 < k + n := by simp [emb]; omega
      rw [simpleChainGDD_vertexLabel_of_not_lt q _ hik,
        simpleChainGDD_vertexLabel_of_not_lt q S hi]
      simp only [Finset.mem_map']
  · rw [induce_edgeLabel]
    by_cases h1 : j.1 = i.1 + 1
    · have h1k : (emb j).1 = (emb i).1 + 1 := by simp [emb]; omega
      rw [simpleChainGDD_edgeLabel_succ q _ h1k, simpleChainGDD_edgeLabel_succ q S h1]
      simp only [Finset.mem_map']
    · by_cases h2 : i.1 = j.1 + 1
      · have h2k : (emb i).1 = (emb j).1 + 1 := by simp [emb]; omega
        rw [(simpleChainGDD (k + n) q _).edgeLabel_symm, (simpleChainGDD n q S).edgeLabel_symm,
          simpleChainGDD_edgeLabel_succ q _ h2k, simpleChainGDD_edgeLabel_succ q S h2]
        simp only [Finset.mem_map']
      · have h1k : (emb j).1 ≠ (emb i).1 + 1 := by simp [emb]; omega
        have h2k : (emb i).1 ≠ (emb j).1 + 1 := by simp [emb]; omega
        rw [simpleChainGDD_edgeLabel_of_not_adj q _ h1k h2k,
          simpleChainGDD_edgeLabel_of_not_adj q S h1 h2]

private lemma chainAttachRight_induce_suffix {K : Type*} [CommRing K] (k : ℕ) {n : ℕ}
    (hn : 2 ≤ n) (q : Kˣ) (S : Finset (Fin (n - 1))) (eR dR : Kˣ) :
    let emb1 := subDiagramEmb k (n - 1) (k + n - 1) (by omega)
    (chainAttachRight (k + n) q (S.map emb1) eR dR).induce
      (subDiagramEmb k n (k + n) (le_refl _)) =
      chainAttachRight n q S eR dR := by
  intro emb1
  set emb := subDiagramEmb k n (k + n) (le_refl _)
  refine GeneralizedDynkinDiagram.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
  · rw [induce_vertexLabel]
    by_cases hi : i.1 < n - 1
    · have hik : (emb i).1 < k + n - 1 := by simp [emb]; omega
      rw [chainAttachRight_vertexLabel_of_lt q _ eR dR hik,
        chainAttachRight_vertexLabel_of_lt q S eR dR hi]
      have hi_eq : (⟨(emb i).1, hik⟩ : Fin (k + n - 1)) = emb1 ⟨i.1, hi⟩ :=
        Fin.ext (by simp [emb, emb1])
      rw [hi_eq]
      by_cases hr : i.1 + 1 < n - 1
      · have hr' : (⟨i.1, hi⟩ : Fin (n - 1)).1 + 1 < n - 1 := hr
        have hrk : (emb1 ⟨i.1, hi⟩).1 + 1 < k + n - 1 := by simp [emb1]; omega
        rw [simpleChainGDD_vertexLabel_of_lt q _ hrk, simpleChainGDD_vertexLabel_of_lt q S hr']
        dsimp only
        have hnext : (⟨(emb1 ⟨i.1, hi⟩).1 + 1, hrk⟩ : Fin (k + n - 1)) = emb1 ⟨i.1 + 1, hr⟩ :=
          Fin.ext (by simp [emb1]; omega)
        rw [hnext]
        classical simp only [Finset.mem_map']
      · have hr' : ¬ (⟨i.1, hi⟩ : Fin (n - 1)).1 + 1 < n - 1 := hr
        have hrk : ¬ (emb1 ⟨i.1, hi⟩).1 + 1 < k + n - 1 := by simp [emb1]; omega
        rw [simpleChainGDD_vertexLabel_of_not_lt q _ hrk,
          simpleChainGDD_vertexLabel_of_not_lt q S hr']
        simp only [Finset.mem_map']
    · have hik : ¬ (emb i).1 < k + n - 1 := by simp [emb]; omega
      rw [chainAttachRight_vertexLabel_of_not_lt q _ eR dR hik,
        chainAttachRight_vertexLabel_of_not_lt q S eR dR hi]
  · rw [induce_edgeLabel, chainAttachRight_edgeLabel_def, chainAttachRight_edgeLabel_def]
    by_cases hi : i.1 < n - 1 <;> by_cases hj : j.1 < n - 1
    · have hik : (emb i).1 < k + n - 1 := by simp [emb]; omega
      have hjk : (emb j).1 < k + n - 1 := by simp [emb]; omega
      simp only [hik, hjk, hi, hj, ↓reduceDIte]
      have hi_eq : (⟨(emb i).1, hik⟩ : Fin (k + n - 1)) = emb1 ⟨i.1, hi⟩ :=
        Fin.ext (by simp [emb, emb1])
      have hj_eq : (⟨(emb j).1, hjk⟩ : Fin (k + n - 1)) = emb1 ⟨j.1, hj⟩ :=
        Fin.ext (by simp [emb, emb1])
      rw [hi_eq, hj_eq]
      by_cases h1 : j.1 = i.1 + 1
      · have h1' : (⟨j.1, hj⟩ : Fin (n - 1)).1 = (⟨i.1, hi⟩ : Fin (n - 1)).1 + 1 := h1
        have h1k : (emb1 ⟨j.1, hj⟩).1 = (emb1 ⟨i.1, hi⟩).1 + 1 := by simp [emb1]; omega
        rw [simpleChainGDD_edgeLabel_succ q _ h1k, simpleChainGDD_edgeLabel_succ q S h1']
        simp only [Finset.mem_map']
      · by_cases h2 : i.1 = j.1 + 1
        · have h2' : (⟨i.1, hi⟩ : Fin (n - 1)).1 = (⟨j.1, hj⟩ : Fin (n - 1)).1 + 1 := h2
          have h2k : (emb1 ⟨i.1, hi⟩).1 = (emb1 ⟨j.1, hj⟩).1 + 1 := by simp [emb1]; omega
          rw [(simpleChainGDD (k + n - 1) q _).edgeLabel_symm,
            (simpleChainGDD (n - 1) q S).edgeLabel_symm,
            simpleChainGDD_edgeLabel_succ q _ h2k, simpleChainGDD_edgeLabel_succ q S h2']
          simp only [Finset.mem_map']
        · have h1' : (⟨j.1, hj⟩ : Fin (n - 1)).1 ≠ (⟨i.1, hi⟩ : Fin (n - 1)).1 + 1 := h1
          have h2' : (⟨i.1, hi⟩ : Fin (n - 1)).1 ≠ (⟨j.1, hj⟩ : Fin (n - 1)).1 + 1 := h2
          have h1k : (emb1 ⟨j.1, hj⟩).1 ≠ (emb1 ⟨i.1, hi⟩).1 + 1 := by simp [emb1]; omega
          have h2k : (emb1 ⟨i.1, hi⟩).1 ≠ (emb1 ⟨j.1, hj⟩).1 + 1 := by simp [emb1]; omega
          rw [simpleChainGDD_edgeLabel_of_not_adj q _ h1k h2k,
            simpleChainGDD_edgeLabel_of_not_adj q S h1' h2']
    · have hik : (emb i).1 < k + n - 1 := by simp [emb]; omega
      have hjk : ¬ (emb j).1 < k + n - 1 := by simp [emb]; omega
      have hiff : ((emb i).1 = k + n - 2 ∧ (emb j).1 = k + n - 1) ↔
          (i.1 = n - 2 ∧ j.1 = n - 1) := by simp [emb]; omega
      simp only [hik, hjk, hi, hj, ↓reduceDIte, hiff]
    · have hik : ¬ (emb i).1 < k + n - 1 := by simp [emb]; omega
      have hjk : (emb j).1 < k + n - 1 := by simp [emb]; omega
      have hiff : ((emb j).1 = k + n - 2 ∧ (emb i).1 = k + n - 1) ↔
          (j.1 = n - 2 ∧ i.1 = n - 1) := by simp [emb]; omega
      simp only [hik, hjk, hi, hj, ↓reduceDIte, hiff]
    · have hik : ¬ (emb i).1 < k + n - 1 := by simp [emb]; omega
      have hjk : ¬ (emb j).1 < k + n - 1 := by simp [emb]; omega
      simp only [hik, hjk, hi, hj, ↓reduceDIte]

private lemma chainAttachFork_induce_suffix {K : Type*} [CommRing K] (k : ℕ) {n : ℕ}
    (hn : 3 ≤ n) (q : Kˣ) (S : Finset (Fin (n - 2))) (eF₁ eF₂ dF₁ dF₂ eL : Kˣ) :
    let emb2 := subDiagramEmb k (n - 2) (k + n - 2) (by omega)
    (chainAttachFork (k + n) q (S.map emb2) eF₁ eF₂ dF₁ dF₂ eL).induce
      (subDiagramEmb k n (k + n) (le_refl _)) =
      chainAttachFork n q S eF₁ eF₂ dF₁ dF₂ eL := by
  intro emb2
  set emb := subDiagramEmb k n (k + n) (le_refl _)
  refine GeneralizedDynkinDiagram.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
  · rw [induce_vertexLabel]
    by_cases hi : i.1 < n - 2
    · have hik : (emb i).1 < k + n - 2 := by simp [emb]; omega
      rw [chainAttachFork_vertexLabel_of_lt q _ eF₁ eF₂ dF₁ dF₂ eL hik,
        chainAttachFork_vertexLabel_of_lt q S eF₁ eF₂ dF₁ dF₂ eL hi]
      have hi_eq : (⟨(emb i).1, hik⟩ : Fin (k + n - 2)) = emb2 ⟨i.1, hi⟩ :=
        Fin.ext (by simp [emb, emb2])
      rw [hi_eq]
      by_cases hr : i.1 + 1 < n - 2
      · have hr' : (⟨i.1, hi⟩ : Fin (n - 2)).1 + 1 < n - 2 := hr
        have hrk : (emb2 ⟨i.1, hi⟩).1 + 1 < k + n - 2 := by simp [emb2]; omega
        rw [simpleChainGDD_vertexLabel_of_lt q _ hrk, simpleChainGDD_vertexLabel_of_lt q S hr']
        dsimp only
        have hnext : (⟨(emb2 ⟨i.1, hi⟩).1 + 1, hrk⟩ : Fin (k + n - 2)) = emb2 ⟨i.1 + 1, hr⟩ :=
          Fin.ext (by simp [emb2]; omega)
        rw [hnext]
        classical simp only [Finset.mem_map']
      · have hr' : ¬ (⟨i.1, hi⟩ : Fin (n - 2)).1 + 1 < n - 2 := hr
        have hrk : ¬ (emb2 ⟨i.1, hi⟩).1 + 1 < k + n - 2 := by simp [emb2]; omega
        rw [simpleChainGDD_vertexLabel_of_not_lt q _ hrk,
          simpleChainGDD_vertexLabel_of_not_lt q S hr']
        simp only [Finset.mem_map']
    · by_cases hi1 : i.1 = n - 2
      · have hieq : i = ⟨n - 2, by omega⟩ := Fin.ext hi1
        have hemb_eq : emb i = ⟨k + n - 2, by omega⟩ :=
          Fin.ext (by rw [subDiagramEmb_val]; dsimp; omega)
        have hLHS :
            (chainAttachFork (k + n) q (S.map emb2) eF₁ eF₂ dF₁ dF₂ eL).vertexLabel (emb i) =
              dF₁ := by
          rw [hemb_eq]
          exact chainAttachFork_vertexLabel_first (n := k + n) (by omega) q _ eF₁ eF₂ dF₁ dF₂ eL
        have hRHS :
            (chainAttachFork n q S eF₁ eF₂ dF₁ dF₂ eL).vertexLabel i = dF₁ := by
          rw [hieq]
          exact chainAttachFork_vertexLabel_first (n := n) (by omega) q S eF₁ eF₂ dF₁ dF₂ eL
        exact hLHS.trans hRHS.symm
      · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hemb_eq : emb i = ⟨k + n - 1, by omega⟩ :=
          Fin.ext (by rw [subDiagramEmb_val]; dsimp; omega)
        have hLHS :
            (chainAttachFork (k + n) q (S.map emb2) eF₁ eF₂ dF₁ dF₂ eL).vertexLabel (emb i) =
              dF₂ := by
          rw [hemb_eq]
          exact chainAttachFork_vertexLabel_second (n := k + n) (by omega) q _ eF₁ eF₂ dF₁ dF₂ eL
        have hRHS :
            (chainAttachFork n q S eF₁ eF₂ dF₁ dF₂ eL).vertexLabel i = dF₂ := by
          rw [hieq]
          exact chainAttachFork_vertexLabel_second (n := n) (by omega) q S eF₁ eF₂ dF₁ dF₂ eL
        exact hLHS.trans hRHS.symm
  · rw [induce_edgeLabel, chainAttachFork_edgeLabel_def, chainAttachFork_edgeLabel_def]
    by_cases hij : i = j
    · subst hij; simp
    · have hemb_ne : emb i ≠ emb j := fun h ↦ hij (emb.injective h)
      simp only [hij, hemb_ne, ↓reduceIte]
      by_cases hi : i.1 < n - 2 <;> by_cases hj : j.1 < n - 2
      · have hik : (emb i).1 < k + n - 2 := by simp [emb]; omega
        have hjk : (emb j).1 < k + n - 2 := by simp [emb]; omega
        simp only [hik, hjk, hi, hj, ↓reduceDIte]
        have hi_eq : (⟨(emb i).1, hik⟩ : Fin (k + n - 2)) = emb2 ⟨i.1, hi⟩ :=
          Fin.ext (by simp [emb, emb2])
        have hj_eq : (⟨(emb j).1, hjk⟩ : Fin (k + n - 2)) = emb2 ⟨j.1, hj⟩ :=
          Fin.ext (by simp [emb, emb2])
        rw [hi_eq, hj_eq]
        by_cases h1 : j.1 = i.1 + 1
        · have h1' : (⟨j.1, hj⟩ : Fin (n - 2)).1 = (⟨i.1, hi⟩ : Fin (n - 2)).1 + 1 := h1
          have h1k : (emb2 ⟨j.1, hj⟩).1 = (emb2 ⟨i.1, hi⟩).1 + 1 := by simp [emb2]; omega
          rw [simpleChainGDD_edgeLabel_succ q _ h1k, simpleChainGDD_edgeLabel_succ q S h1']
          simp only [Finset.mem_map']
        · by_cases h2 : i.1 = j.1 + 1
          · have h2' : (⟨i.1, hi⟩ : Fin (n - 2)).1 = (⟨j.1, hj⟩ : Fin (n - 2)).1 + 1 := h2
            have h2k : (emb2 ⟨i.1, hi⟩).1 = (emb2 ⟨j.1, hj⟩).1 + 1 := by simp [emb2]; omega
            rw [(simpleChainGDD (k + n - 2) q _).edgeLabel_symm,
              (simpleChainGDD (n - 2) q S).edgeLabel_symm,
              simpleChainGDD_edgeLabel_succ q _ h2k, simpleChainGDD_edgeLabel_succ q S h2']
            simp only [Finset.mem_map']
          · have h1' : (⟨j.1, hj⟩ : Fin (n - 2)).1 ≠ (⟨i.1, hi⟩ : Fin (n - 2)).1 + 1 := h1
            have h2' : (⟨i.1, hi⟩ : Fin (n - 2)).1 ≠ (⟨j.1, hj⟩ : Fin (n - 2)).1 + 1 := h2
            have h1k : (emb2 ⟨j.1, hj⟩).1 ≠ (emb2 ⟨i.1, hi⟩).1 + 1 := by simp [emb2]; omega
            have h2k : (emb2 ⟨i.1, hi⟩).1 ≠ (emb2 ⟨j.1, hj⟩).1 + 1 := by simp [emb2]; omega
            rw [simpleChainGDD_edgeLabel_of_not_adj q _ h1k h2k,
              simpleChainGDD_edgeLabel_of_not_adj q S h1' h2']
      · have hik : (emb i).1 < k + n - 2 := by simp [emb]; omega
        have hjk : ¬ (emb j).1 < k + n - 2 := by simp [emb]; omega
        have hiff1 : ((emb i).1 = k + n - 3 ∧ (emb j).1 = k + n - 2) ↔
            (i.1 = n - 3 ∧ j.1 = n - 2) := by simp [emb]; omega
        have hiff2 : ((emb i).1 = k + n - 3 ∧ (emb j).1 = k + n - 1) ↔
            (i.1 = n - 3 ∧ j.1 = n - 1) := by simp [emb]; omega
        simp only [hik, hjk, hi, hj, ↓reduceDIte, hiff1, hiff2]
      · have hik : ¬ (emb i).1 < k + n - 2 := by simp [emb]; omega
        have hjk : (emb j).1 < k + n - 2 := by simp [emb]; omega
        have hiff1 : ((emb j).1 = k + n - 3 ∧ (emb i).1 = k + n - 2) ↔
            (j.1 = n - 3 ∧ i.1 = n - 2) := by simp [emb]; omega
        have hiff2 : ((emb j).1 = k + n - 3 ∧ (emb i).1 = k + n - 1) ↔
            (j.1 = n - 3 ∧ i.1 = n - 1) := by simp [emb]; omega
        simp only [hik, hjk, hi, hj, ↓reduceDIte, hiff1, hiff2]
      · have hik : ¬ (emb i).1 < k + n - 2 := by simp [emb]; omega
        have hjk : ¬ (emb j).1 < k + n - 2 := by simp [emb]; omega
        simp only [hik, hjk, hi, hj, ↓reduceDIte]

private lemma chainAttachRight_congr_chain {K : Type*} [CommRing K] {n : ℕ}
    {q₁ q₂ : Kˣ} {S₁ S₂ : Finset (Fin (n - 1))}
    (hchain : simpleChainGDD (n - 1) q₁ S₁ = simpleChainGDD (n - 1) q₂ S₂)
    {eR₁ eR₂ dR₁ dR₂ : Kˣ} (he : eR₁ = eR₂) (hd : dR₁ = dR₂) :
    chainAttachRight n q₁ S₁ eR₁ dR₁ = chainAttachRight n q₂ S₂ eR₂ dR₂ := by
  subst he; subst hd
  refine GeneralizedDynkinDiagram.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
  · by_cases hi : i.1 < n - 1
    · rw [chainAttachRight_vertexLabel_of_lt _ _ _ _ hi,
        chainAttachRight_vertexLabel_of_lt _ _ _ _ hi, hchain]
    · rw [chainAttachRight_vertexLabel_of_not_lt _ _ _ _ hi,
        chainAttachRight_vertexLabel_of_not_lt _ _ _ _ hi]
  · rw [chainAttachRight_edgeLabel_def, chainAttachRight_edgeLabel_def]
    by_cases hi : i.1 < n - 1 <;> by_cases hj : j.1 < n - 1 <;> simp [hi, hj, hchain]

/-- **Sufficiency**: over an integral domain `K`, every diagram belonging to Classical Types 1–7
(`IsClassicalType1To7`) is classical in Heckenberger's Table C sense (`IsHeckenbergerClassical`). -/
theorem IsClassicalType1To7.isHeckenbergerClassical {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    {D : GeneralizedDynkinDiagram (Fin n) Kˣ} (hcl : IsClassicalType1To7 D) :
    IsHeckenbergerClassical D := by
  rw [isHeckenbergerClassical_def]
  refine ⟨hcl.isConnected, ?_⟩
  rw [isClassicalType1To7_iff] at hcl
  rcases hcl with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · rw [isClassicalType1_def] at h1
    rcases h1 with ⟨hn, q, S, hq2, hiso⟩
    let emb1 := subDiagramEmb 5 (n - 1) (5 + n - 1) (by omega)
    refine ⟨5 + n, chainAttachRight (5 + n) q (S.map emb1) (q⁻¹ ^ 2) (q ^ 2),
      subDiagramEmb 5 n (5 + n) (le_refl _), ?_, ?_⟩
    · rw [isTableCDiagram_def]
      exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, S.map emb1, hq2,
        IsIso.refl _⟩))))⟩
    · rw [chainAttachRight_induce_suffix 5 hn]
      exact hiso
  · rw [isClassicalType2_def] at h2
    rcases h2 with ⟨hn, q, S, hq2, hiso⟩
    by_cases hq4 : (q : K) ^ 4 = 1
    · have hsq_m1 : (q : K) ^ 2 = -1 := by
        have hsq_sq : ((q : K) ^ 2) ^ 2 = 1 := by
          calc ((q : K) ^ 2) ^ 2 = (q : K) ^ 4 := by ring
            _ = 1 := hq4
        rcases sq_eq_one_iff.mp hsq_sq with h1 | hm1
        · exact absurd h1 hq2
        · exact hm1
      have hq2_u : q ^ 2 = -1 := Units.ext (by simpa using hsq_m1)
      have heq_empty : chainAttachRight n (q ^ 2) S (q⁻¹ ^ 2) q =
          chainAttachRight n (q ^ 2) ∅ (q⁻¹ ^ 2) q := by
        refine chainAttachRight_congr_chain ?_ rfl rfl
        rw [hq2_u, simpleChainGDD_neg_one_eq_empty]
      let emb1 := subDiagramEmb 5 (n - 1) (5 + n - 1) (by omega)
      refine ⟨5 + n, chainAttachRight (5 + n) (q ^ 2) ∅ (q⁻¹ ^ 2) q,
        subDiagramEmb 5 n (5 + n) (le_refl _), ?_, ?_⟩
      · rw [isTableCDiagram_def]
        exact ⟨by omega, Or.inr (Or.inl ⟨q, hq2, IsIso.refl _⟩)⟩
      · have hmap_emp : (∅ : Finset (Fin (n - 1))).map emb1 = ∅ := Finset.map_empty emb1
        rw [← hmap_emp, chainAttachRight_induce_suffix 5 hn, ← heq_empty]
        exact hiso
    · by_cases hS : S.Nonempty
      · let emb1 := subDiagramEmb 5 (n - 1) (5 + n - 1) (by omega)
        refine ⟨5 + n, chainAttachRight (5 + n) (q ^ 2) (S.map emb1) (q⁻¹ ^ 2) q,
          subDiagramEmb 5 n (5 + n) (le_refl _), ?_, ?_⟩
        · rw [isTableCDiagram_def]
          exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨q, S.map emb1, hq4,
            Or.inl ⟨hS.map, IsIso.refl _⟩⟩))⟩
        · rw [chainAttachRight_induce_suffix 5 hn]
          exact hiso
      · have hS_emp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        subst hS_emp
        let emb1 := subDiagramEmb 5 (n - 1) (5 + n - 1) (by omega)
        refine ⟨5 + n, chainAttachRight (5 + n) (q ^ 2) ∅ (q⁻¹ ^ 2) q,
          subDiagramEmb 5 n (5 + n) (le_refl _), ?_, ?_⟩
        · rw [isTableCDiagram_def]
          exact ⟨by omega, Or.inr (Or.inl ⟨q, hq2, IsIso.refl _⟩)⟩
        · have hmap_emp : (∅ : Finset (Fin (n - 1))).map emb1 = ∅ := Finset.map_empty emb1
          rw [← hmap_emp, chainAttachRight_induce_suffix 5 hn]
          exact hiso
  · rw [isClassicalType3_def] at h3
    rcases h3 with ⟨hn, q, S, hq2, hiso⟩
    by_cases hq4 : (q : K) ^ 4 = 1
    · have hsq_m1 : (q : K) ^ 2 = -1 := by
        have hsq_sq : ((q : K) ^ 2) ^ 2 = 1 := by
          calc ((q : K) ^ 2) ^ 2 = (q : K) ^ 4 := by ring
            _ = 1 := hq4
        rcases sq_eq_one_iff.mp hsq_sq with h1 | hm1
        · exact absurd h1 hq2
        · exact hm1
      have hq2_u : q ^ 2 = -1 := Units.ext (by simpa using hsq_m1)
      have hqi2_u : q⁻¹ ^ 2 = -1 := by
        rw [inv_pow, hq2_u, units_neg_one_inv]
      have hneg_qinv : -q⁻¹ = q := by
        apply mul_left_cancel (a := q)
        have hmul1 : q * (-q⁻¹) = -1 := by ext; simp
        have hmul2 : q * q = -1 := by rw [← sq, hq2_u]
        exact hmul1.trans hmul2.symm
      have heq_row3 : chainAttachRight n (q⁻¹ ^ 2) S (q ^ 2) (-q⁻¹) =
          chainAttachRight n (q ^ 2) ∅ (q⁻¹ ^ 2) q := by
        refine chainAttachRight_congr_chain ?_ (hq2_u.trans hqi2_u.symm) hneg_qinv
        rw [hqi2_u, hq2_u, simpleChainGDD_neg_one_eq_empty]
      let emb1 := subDiagramEmb 5 (n - 1) (5 + n - 1) (by omega)
      refine ⟨5 + n, chainAttachRight (5 + n) (q ^ 2) ∅ (q⁻¹ ^ 2) q,
        subDiagramEmb 5 n (5 + n) (le_refl _), ?_, ?_⟩
      · rw [isTableCDiagram_def]
        exact ⟨by omega, Or.inr (Or.inl ⟨q, hq2, IsIso.refl _⟩)⟩
      · have hmap_emp : (∅ : Finset (Fin (n - 1))).map emb1 = ∅ := Finset.map_empty emb1
        rw [← hmap_emp, chainAttachRight_induce_suffix 5 hn, ← heq_row3]
        exact hiso
    · let emb1 := subDiagramEmb 5 (n - 1) (5 + n - 1) (by omega)
      refine ⟨5 + n, chainAttachRight (5 + n) (q⁻¹ ^ 2) (S.map emb1) (q ^ 2) (-q⁻¹),
        subDiagramEmb 5 n (5 + n) (le_refl _), ?_, ?_⟩
      · rw [isTableCDiagram_def]
        exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨q, S.map emb1, hq4,
          Or.inr (IsIso.refl _)⟩))⟩
      · rw [chainAttachRight_induce_suffix 5 hn]
        exact hiso
  · rw [isClassicalType4_def] at h4
    rcases h4 with ⟨hn, q, S, hq3, hiso⟩
    let emb1 := subDiagramEmb 5 (n - 1) (5 + n - 1) (by omega)
    refine ⟨5 + n, chainAttachRight (5 + n) (-q⁻¹) (S.map emb1) (-q) q,
      subDiagramEmb 5 n (5 + n) (le_refl _), ?_, ?_⟩
    · rw [isTableCDiagram_def]
      exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨q, S.map emb1, hq3, IsIso.refl _⟩)))⟩
    · rw [chainAttachRight_induce_suffix 5 hn]
      exact hiso
  · rw [isClassicalType5_def] at h5
    rcases h5 with ⟨hn, q, S, hq1, hiso⟩
    let emb2 := subDiagramEmb 5 (n - 2) (5 + n - 2) (by omega)
    refine ⟨5 + n, chainAttachFork (5 + n) q (S.map emb2) q⁻¹ q⁻¹ q q 1,
      subDiagramEmb 5 n (5 + n) (le_refl _), ?_, ?_⟩
    · rw [isTableCDiagram_def]
      exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨q, S.map emb2, hq1, IsIso.refl _⟩)))))⟩
    · rw [chainAttachFork_induce_suffix 5 hn]
      exact hiso
  · rw [isClassicalType6_def] at h6
    rcases h6 with ⟨hn, q, S, hq2, hiso⟩
    let emb2 := subDiagramEmb 5 (n - 2) (5 + n - 2) (by omega)
    refine ⟨5 + n, chainAttachFork (5 + n) q (S.map emb2) q⁻¹ q⁻¹ (-1) (-1) (q ^ 2),
      subDiagramEmb 5 n (5 + n) (le_refl _), ?_, ?_⟩
    · rw [isTableCDiagram_def]
      exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨q, S.map emb2, hq2, IsIso.refl _⟩)))))⟩
    · rw [chainAttachFork_induce_suffix 5 hn]
      exact hiso
  · rw [isClassicalType7_def] at h7
    rcases h7 with ⟨_, q, S, hq1, hiso⟩
    let emb := subDiagramEmb 5 n (5 + n) (le_refl _)
    refine ⟨5 + n, simpleChainGDD (5 + n) q⁻¹ (S.map emb), emb, ?_, ?_⟩
    · rw [isTableCDiagram_def]
      exact ⟨by omega, Or.inl ⟨q, S.map emb, hq1, IsIso.refl _⟩⟩
    · rw [simpleChainGDD_induce_suffix 5 n]
      exact hiso

/-! ### 4. Connected induced sub-diagrams of simple chains and right-attached chains -/

private lemma isIso_induce_of_same_range {G : Type*} [CommGroup G] {n m : ℕ}
    (E : GeneralizedDynkinDiagram (Fin m) G) (f g : Fin n ↪ Fin m)
    (hrange : Set.range f = Set.range g) :
    (E.induce f).IsIso (E.induce g) := by
  let ef : Fin n ≃ Set.range f := Equiv.ofInjective f f.injective
  let eg : Fin n ≃ Set.range g := Equiv.ofInjective g g.injective
  let e_rng : Set.range f ≃ Set.range g :=
    { toFun := fun x ↦ ⟨x.1, hrange ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, hrange.symm ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let σ : Fin n ≃ Fin n := (ef.trans e_rng).trans eg.symm
  have hσ : ∀ i : Fin n, g (σ i) = f i := fun i ↦
    congrArg Subtype.val (eg.apply_symm_apply (e_rng (ef i)))
  exact ⟨{ equiv := σ
           vertexLabel_eq := fun i ↦ by simp [hσ i]
           edgeLabel_eq := fun i₁ i₂ ↦ by simp [hσ i₁, hσ i₂] }⟩

/-- Any induced sub-diagram `E.induce f` on `Fin n` is isomorphic to `E.induce g.toEmbedding` for a
strictly order-preserving embedding `g : Fin n ↪o Fin m` with the same range. -/
theorem exists_orderEmb_induce_iso {G : Type*} [CommGroup G] {n m : ℕ}
    (E : GeneralizedDynkinDiagram (Fin m) G) (f : Fin n ↪ Fin m) :
    ∃ g : Fin n ↪o Fin m, Set.range g = Set.range f ∧
      (E.induce f).IsIso (E.induce g.toEmbedding) := by
  let s : Finset (Fin m) := Finset.univ.map f
  have hs : s.card = n := by simp [s]
  let g : Fin n ↪o Fin m := s.orderEmbOfFin hs
  have hrg : Set.range g = (s : Set (Fin m)) := Finset.range_orderEmbOfFin s hs
  have hrf : (s : Set (Fin m)) = Set.range f := by
    ext x
    simp [s]
  have hrange : Set.range f = Set.range g.toEmbedding := hrf.symm.trans hrg.symm
  exact ⟨g, hrange.symm, isIso_induce_of_same_range E f g.toEmbedding hrange⟩

private lemma walk_le_of_cut {n : ℕ} {H : SimpleGraph (Fin n)} {k : Fin n}
    (hcut : ∀ i j : Fin n, i ≤ k → k < j → ¬ H.Adj i j) :
    ∀ {u v : Fin n}, H.Walk u v → u ≤ k → v ≤ k
  | _, _, .nil, hu => hu
  | _, _, .cons hadj w, hu => by
    apply walk_le_of_cut hcut w
    by_contra hnv
    exact hcut _ _ hu (not_le.mp hnv) hadj

/-- Cut obstruction for induced sub-diagrams along an order embedding `g : Fin n ↪o Fin m`: if no
edge crosses from `{0, …, k}` to `{k + 1, …, n - 1}`, then `E.induce g.toEmbedding` is not
connected. -/
theorem not_isConnected_induce_of_cut {G : Type*} [CommGroup G] {n m : ℕ}
    (E : GeneralizedDynkinDiagram (Fin m) G) (g : Fin n ↪o Fin m)
    (k : Fin n) (hk : k.1 + 1 < n)
    (hcut : ∀ i j : Fin n, i ≤ k → k < j → E.edgeLabel (g i) (g j) = 1) :
    ¬ (E.induce g.toEmbedding).IsConnected := by
  intro hconn
  rw [isConnected_iff] at hconn
  obtain ⟨w⟩ := hconn.preconnected ⟨0, by omega⟩ ⟨k.1 + 1, hk⟩
  have h0_le : (⟨0, by omega⟩ : Fin n) ≤ k := Fin.le_def.mpr (Nat.zero_le k.1)
  have hle : (⟨k.1 + 1, hk⟩ : Fin n) ≤ k := by
    refine walk_le_of_cut (fun i j hi hj hadj ↦ ?_) w h0_le
    rw [graph_adj, induce_edgeLabel] at hadj
    exact hadj (hcut i j hi hj)
  exact absurd (Fin.le_def.mp hle) (by dsimp; omega)

private lemma orderEmb_eq_subEmb_of_linear_edges {G : Type*} [CommGroup G] {n m : ℕ}
    (hn : 1 ≤ n) (E : GeneralizedDynkinDiagram (Fin m) G) (g : Fin n ↪o Fin m)
    (hconn : (E.induce g.toEmbedding).IsConnected)
    (hlin : ∀ u v : Fin m, u < v → E.edgeLabel u v ≠ 1 → v.1 = u.1 + 1) :
    ∃ (a : ℕ) (ha : a + n ≤ m), g.toEmbedding = subDiagramEmb a n m ha := by
  have hstep : ∀ (k : Fin n) (hk : k.1 + 1 < n),
      (g ⟨k.1 + 1, hk⟩).1 = (g k).1 + 1 := by
    intro k hk
    have hlt_k : k < ⟨k.1 + 1, hk⟩ := Fin.lt_def.mpr (by dsimp; omega)
    have hg_lt : (g k).1 < (g ⟨k.1 + 1, hk⟩).1 := Fin.lt_def.mp (g.strictMono hlt_k)
    by_contra hne
    have hgap : (g k).1 + 1 < (g ⟨k.1 + 1, hk⟩).1 := by omega
    refine not_isConnected_induce_of_cut E g k hk (fun i j hi hj ↦ ?_) hconn
    have hj_ge : ⟨k.1 + 1, hk⟩ ≤ j := Fin.le_def.mpr (by
      have hjk : k.1 < j.1 := Fin.lt_def.mp hj
      dsimp; omega)
    have hgi : (g i).1 ≤ (g k).1 := Fin.le_def.mp (g.monotone hi)
    have hgj : (g ⟨k.1 + 1, hk⟩).1 ≤ (g j).1 := Fin.le_def.mp (g.monotone hj_ge)
    have hij_lt : g i < g j := Fin.lt_def.mpr (by omega)
    by_contra hedge
    have h1 := hlin (g i) (g j) hij_lt hedge
    omega
  let a := (g ⟨0, hn⟩).1
  have hval : ∀ (d : ℕ) (hd : d < n), (g ⟨d, hd⟩).1 = a + d := by
    intro d
    induction d with
    | zero => intro _; dsimp [a]
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hs : (g ⟨d + 1, hd⟩).1 = (g ⟨d, by omega⟩).1 + 1 := hstep ⟨d, by omega⟩ hd
      omega
  have ha : a + n ≤ m := by
    have hlast := hval (n - 1) (by omega)
    have hbound := (g ⟨n - 1, by omega⟩).2
    omega
  refine ⟨a, ha, ?_⟩
  ext i : 1
  exact Fin.ext (hval i.1 i.2)

/-- Isomorphism invariance of `IsClassicalType7`. -/
theorem isClassicalType7_of_isIso {K : Type*} [CommRing K] {n : ℕ}
    {D₁ D₂ : GeneralizedDynkinDiagram (Fin n) Kˣ} (hiso : D₁.IsIso D₂)
    (h : IsClassicalType7 D₂) : IsClassicalType7 D₁ := by
  rw [isClassicalType7_def] at h ⊢
  rcases h with ⟨hn, q, S, hq, hiso2⟩
  exact ⟨hn, q, S, hq, hiso.trans hiso2⟩

/-- Isomorphism invariance of `IsClassicalType1To7`. -/
theorem isClassicalType1To7_of_isIso {K : Type*} [CommRing K] {n : ℕ}
    {D₁ D₂ : GeneralizedDynkinDiagram (Fin n) Kˣ} (hiso : D₁.IsIso D₂)
    (h : IsClassicalType1To7 D₂) : IsClassicalType1To7 D₁ := by
  rw [isClassicalType1To7_iff] at h ⊢
  rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · left; rw [isClassicalType1_def] at h1 ⊢
    rcases h1 with ⟨hn, q, S, hq, hi⟩; exact ⟨hn, q, S, hq, hiso.trans hi⟩
  · right; left; rw [isClassicalType2_def] at h2 ⊢
    rcases h2 with ⟨hn, q, S, hq, hi⟩; exact ⟨hn, q, S, hq, hiso.trans hi⟩
  · right; right; left; rw [isClassicalType3_def] at h3 ⊢
    rcases h3 with ⟨hn, q, S, hq, hi⟩; exact ⟨hn, q, S, hq, hiso.trans hi⟩
  · right; right; right; left; rw [isClassicalType4_def] at h4 ⊢
    rcases h4 with ⟨hn, q, S, hq, hi⟩; exact ⟨hn, q, S, hq, hiso.trans hi⟩
  · right; right; right; right; left; rw [isClassicalType5_def] at h5 ⊢
    rcases h5 with ⟨hn, q, S, hq, hi⟩; exact ⟨hn, q, S, hq, hiso.trans hi⟩
  · right; right; right; right; right; left; rw [isClassicalType6_def] at h6 ⊢
    rcases h6 with ⟨hn, q, S, hq, hi⟩; exact ⟨hn, q, S, hq, hiso.trans hi⟩
  · right; right; right; right; right; right
    exact isClassicalType7_of_isIso hiso h7

private lemma mkFin1_isClassicalType7 {K : Type*} [CommRing K] {d q₀ : Kˣ}
    (hq₀ : q₀ ≠ 1) (hd : d ≠ 1 ∨ d = -1) :
    IsClassicalType7 (mkFin1 d) := by
  rw [isClassicalType7_def]
  rcases hd with hd_ne | rfl
  · refine ⟨by decide, d⁻¹, ∅, inv_ne_one.mpr hd_ne, ?_⟩
    have heq : mkFin1 d = simpleChainGDD 1 (d⁻¹)⁻¹ ∅ :=
      GeneralizedDynkinDiagram.ext (funext fun i ↦ by fin_cases i; simp)
        (funext fun i ↦ funext fun j ↦ by fin_cases i; fin_cases j; simp)
    rw [heq]
    exact IsIso.refl _
  · refine ⟨by decide, q₀, Finset.univ, hq₀, ?_⟩
    have heq : mkFin1 (-1 : Kˣ) = simpleChainGDD 1 q₀⁻¹ Finset.univ :=
      GeneralizedDynkinDiagram.ext (funext fun i ↦ by fin_cases i; simp)
        (funext fun i ↦ funext fun j ↦ by fin_cases i; fin_cases j; simp)
    rw [heq]
    exact IsIso.refl _

private lemma simpleChainGDD_induce_subEmb_isClassicalType7 {K : Type*} [CommRing K] [IsDomain K]
    {a n m : ℕ} (hn : 1 ≤ n) (ha : a + n ≤ m) {p : Kˣ} (hp : p ≠ 1)
    (S : Finset (Fin m)) :
    IsClassicalType7 ((simpleChainGDD m p S).induce (subDiagramEmb a n m ha)) := by
  by_cases hpm1 : p = -1
  · subst hpm1
    set emb := subDiagramEmb a n m ha
    rw [isClassicalType7_def]
    refine ⟨hn, -1, ∅, hp, ?_⟩
    have heq : (simpleChainGDD m (-1 : Kˣ) S).induce emb =
        simpleChainGDD n (-1 : Kˣ)⁻¹ ∅ := by
      rw [units_neg_one_inv]
      refine GeneralizedDynkinDiagram.ext
        (funext fun i ↦ by simp) (funext fun i ↦ funext fun j ↦ ?_)
      rw [induce_edgeLabel]
      by_cases h1 : j.1 = i.1 + 1
      · have h1m : (emb j).1 = (emb i).1 + 1 := by simp [emb]; omega
        rw [simpleChainGDD_edgeLabel_succ (-1) S h1m,
          simpleChainGDD_edgeLabel_succ (-1) ∅ h1]
        simp
      · by_cases h2 : i.1 = j.1 + 1
        · have h2m : (emb i).1 = (emb j).1 + 1 := by simp [emb]; omega
          rw [(simpleChainGDD m (-1) S).edgeLabel_symm,
            (simpleChainGDD n (-1) ∅).edgeLabel_symm,
            simpleChainGDD_edgeLabel_succ (-1) S h2m,
            simpleChainGDD_edgeLabel_succ (-1) ∅ h2]
          simp
        · have h1m : (emb j).1 ≠ (emb i).1 + 1 := by simp [emb]; omega
          have h2m : (emb i).1 ≠ (emb j).1 + 1 := by simp [emb]; omega
          rw [simpleChainGDD_edgeLabel_of_not_adj (-1) S h1m h2m,
            simpleChainGDD_edgeLabel_of_not_adj (-1) ∅ h1 h2]
    rw [heq]
    exact IsIso.refl _
  · have hp_sq : (p : K) ^ 2 ≠ 1 := by
      intro hsq
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exact hp (Units.ext h1)
      · exact hpm1 (Units.ext (by simpa using hm1))
    have hp_ne_inv : p ≠ p⁻¹ := by
      intro heq
      apply hp_sq
      have hmul : p * p = 1 := by
        calc p * p = p * p⁻¹ := by nth_rw 2 [heq]
          _ = 1 := mul_inv_cancel p
      simpa [sq] using congrArg Units.val hmul
    by_cases hn1 : n = 1
    · subst hn1
      set emb := subDiagramEmb a 1 m ha
      set d := (simpleChainGDD m p S).vertexLabel (emb 0)
      have hd_cases : d = p ∨ d = p⁻¹ ∨ d = -1 := by
        dsimp [d]
        by_cases hlt : (emb 0).1 + 1 < m
        · rw [simpleChainGDD_vertexLabel_of_lt p S hlt]
          by_cases h0 : emb 0 ∈ S <;> by_cases h1 : (⟨(emb 0).1 + 1, hlt⟩ : Fin m) ∈ S
          · right; left; simp [h0, h1]
          · right; right; simp [h0, h1, hp_ne_inv]
          · right; right; simp [h0, h1, hp_ne_inv.symm]
          · left; simp [h0, h1]
        · rw [simpleChainGDD_vertexLabel_of_not_lt p S hlt]
          by_cases h0 : emb 0 ∈ S
          · right; right; simp [h0]
          · left; simp [h0]
      have heq_mk1 : (simpleChainGDD m p S).induce emb = mkFin1 d :=
        GeneralizedDynkinDiagram.ext (funext fun i ↦ by fin_cases i; rfl)
          (funext fun i ↦ funext fun j ↦ by fin_cases i; fin_cases j; simp)
      rw [heq_mk1]
      refine mkFin1_isClassicalType7 (q₀ := p⁻¹) (inv_ne_one.mpr hp) ?_
      rcases hd_cases with hd1 | hd2 | hd3
      · rw [hd1]; exact Or.inl hp
      · rw [hd2]; exact Or.inl (inv_ne_one.mpr hp)
      · rw [hd3]; exact Or.inr rfl
    · set emb := subDiagramEmb a n m ha
      by_cases hend : a + n = m
      · rw [isClassicalType7_def]
        let S' : Finset (Fin n) := Finset.univ.filter fun i ↦ emb i ∈ S
        refine ⟨hn, p⁻¹, S', inv_ne_one.mpr hp, ?_⟩
        have heq : (simpleChainGDD m p S).induce emb = simpleChainGDD n (p⁻¹)⁻¹ S' := by
          rw [inv_inv]
          refine GeneralizedDynkinDiagram.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
          · rw [induce_vertexLabel]
            by_cases hi : i.1 + 1 < n
            · have him : (emb i).1 + 1 < m := by simp [emb]; omega
              rw [simpleChainGDD_vertexLabel_of_lt p S him,
                simpleChainGDD_vertexLabel_of_lt p S' hi]
              dsimp only
              have hnext : (⟨(emb i).1 + 1, him⟩ : Fin m) = emb ⟨i.1 + 1, hi⟩ :=
                Fin.ext (by simp [emb]; omega)
              rw [hnext]
              classical simp [S']
            · have him : ¬ (emb i).1 + 1 < m := by simp [emb]; omega
              rw [simpleChainGDD_vertexLabel_of_not_lt p S him,
                simpleChainGDD_vertexLabel_of_not_lt p S' hi]
              simp [S']
          · rw [induce_edgeLabel]
            by_cases h1 : j.1 = i.1 + 1
            · have h1m : (emb j).1 = (emb i).1 + 1 := by simp [emb]; omega
              rw [simpleChainGDD_edgeLabel_succ p S h1m, simpleChainGDD_edgeLabel_succ p S' h1]
              simp [S']
            · by_cases h2 : i.1 = j.1 + 1
              · have h2m : (emb i).1 = (emb j).1 + 1 := by simp [emb]; omega
                rw [(simpleChainGDD m p S).edgeLabel_symm,
                  (simpleChainGDD n p S').edgeLabel_symm,
                  simpleChainGDD_edgeLabel_succ p S h2m,
                  simpleChainGDD_edgeLabel_succ p S' h2]
                simp [S']
              · have h1m : (emb j).1 ≠ (emb i).1 + 1 := by simp [emb]; omega
                have h2m : (emb i).1 ≠ (emb j).1 + 1 := by simp [emb]; omega
                rw [simpleChainGDD_edgeLabel_of_not_adj p S h1m h2m,
                  simpleChainGDD_edgeLabel_of_not_adj p S' h1 h2]
        rw [heq]
        exact IsIso.refl _
      · have hlt_m : a + n < m := by omega
        let ε : Fin m → Kˣ := fun r ↦ by classical exact if r ∈ S then p else p⁻¹
        let b : Fin m := ⟨a + n - 1, by omega⟩
        let b_next : Fin m := ⟨a + n, hlt_m⟩
        let p' : Kˣ := by classical exact if ε b = ε b_next then (ε b)⁻¹ else ε b
        have hε_cases : ∀ r : Fin m, ε r = p ∨ ε r = p⁻¹ := by
          intro r; dsimp [ε]; split_ifs <;> simp
        have hp'_cases : p' = p ∨ p' = p⁻¹ := by
          dsimp [p']
          rcases hε_cases b with hb | hb <;> split_ifs <;> simp [hb]
        have hp'_ne1 : p' ≠ 1 := by
          rcases hp'_cases with hp1 | hp2
          · rw [hp1]; exact hp
          · rw [hp2]; exact inv_ne_one.mpr hp
        have hp'_ne_inv : p' ≠ p'⁻¹ := by
          rcases hp'_cases with hp1 | hp2
          · rw [hp1]; exact hp_ne_inv
          · rw [hp2]; intro h; exact hp_ne_inv (by simpa using h.symm)
        let S' : Finset (Fin n) := by classical exact Finset.univ.filter fun i ↦ ε (emb i) = p'
        have hε_match : ∀ i : Fin n, (by classical exact if i ∈ S' then p' else p'⁻¹) =
            ε (emb i) := by
          intro i
          classical
          by_cases hiS : ε (emb i) = p'
          · simp [S', hiS]
          · have hmem : i ∉ S' := by simp [S', hiS]
            simp only [hmem, ↓reduceIte]
            rcases hp'_cases with hp1 | hp2 <;> rcases hε_cases (emb i) with he | he
            · exact absurd (he.trans hp1.symm) hiS
            · rw [hp1, he]
            · rw [hp2, he, inv_inv]
            · exact absurd (he.trans hp2.symm) hiS
        rw [isClassicalType7_def]
        refine ⟨hn, p'⁻¹, S', inv_ne_one.mpr hp'_ne1, ?_⟩
        have heq : (simpleChainGDD m p S).induce emb = simpleChainGDD n (p'⁻¹)⁻¹ S' := by
          rw [inv_inv]
          refine GeneralizedDynkinDiagram.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
          · rw [induce_vertexLabel]
            by_cases hi : i.1 + 1 < n
            · have him : (emb i).1 + 1 < m := by simp [emb]; omega
              rw [simpleChainGDD_vertexLabel_of_lt p S him,
                simpleChainGDD_vertexLabel_of_lt p' S' hi]
              dsimp only
              have hnext : (⟨(emb i).1 + 1, him⟩ : Fin m) = emb ⟨i.1 + 1, hi⟩ :=
                Fin.ext (by simp [emb]; omega)
              rw [hnext]
              have hm1 := hε_match i
              have hm2 := hε_match ⟨i.1 + 1, hi⟩
              dsimp [ε] at hm1 hm2
              rw [hm1, hm2]
            · have him : (emb i).1 + 1 < m := by simp [emb]; omega
              rw [simpleChainGDD_vertexLabel_of_lt p S him,
                simpleChainGDD_vertexLabel_of_not_lt p' S' hi]
              dsimp only
              change (by
                classical
                exact if ε (emb i) = ε ⟨(emb i).1 + 1, him⟩ then
                  (ε ⟨(emb i).1 + 1, him⟩)⁻¹ else -1) =
                if i ∈ S' then -1 else p'
              have hb_eq : emb i = b := Fin.ext (by simp [emb, b]; omega)
              have hbn_eq : (⟨(emb i).1 + 1, him⟩ : Fin m) = b_next :=
                Fin.ext (by simp [emb, b_next]; omega)
              rw [hbn_eq, hb_eq]
              by_cases hbb : ε b = ε b_next
              · have hp'_def : p' = (ε b)⁻¹ := by classical simp [p', hbb]
                have hnotS : i ∉ S' := by
                  classical
                  simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, hb_eq, hp'_def]
                  intro heq
                  exact hp'_ne_inv (by rw [hp'_def, inv_inv]; exact heq.symm)
                classical
                simp [hbb, hnotS, hp'_def]
              · have hp'_def : p' = ε b := by classical simp [p', hbb]
                have hinS : i ∈ S' := by
                  classical
                  simp [S', hb_eq, hp'_def]
                classical
                simp [hbb, hinS]
          · rw [induce_edgeLabel]
            by_cases h1 : j.1 = i.1 + 1
            · have h1m : (emb j).1 = (emb i).1 + 1 := by simp [emb]; omega
              rw [simpleChainGDD_edgeLabel_succ p S h1m, simpleChainGDD_edgeLabel_succ p' S' h1]
              classical simpa [ε] using (hε_match j).symm
            · by_cases h2 : i.1 = j.1 + 1
              · have h2m : (emb i).1 = (emb j).1 + 1 := by simp [emb]; omega
                rw [(simpleChainGDD m p S).edgeLabel_symm,
                  (simpleChainGDD n p' S').edgeLabel_symm,
                  simpleChainGDD_edgeLabel_succ p S h2m,
                  simpleChainGDD_edgeLabel_succ p' S' h2]
                classical simpa [ε] using (hε_match i).symm
              · have h1m : (emb j).1 ≠ (emb i).1 + 1 := by simp [emb]; omega
                have h2m : (emb i).1 ≠ (emb j).1 + 1 := by simp [emb]; omega
                rw [simpleChainGDD_edgeLabel_of_not_adj p S h1m h2m,
                  simpleChainGDD_edgeLabel_of_not_adj p' S' h1 h2]
        rw [heq]
        exact IsIso.refl _

/-- Over an integral domain `K`, every connected induced sub-diagram of `simpleChainGDD m p S`
(`p ≠ 1`) belongs to Classical Type 7 (`IsClassicalType7`). -/
theorem isClassicalType7_induce_simpleChainGDD {K : Type*} [CommRing K] [IsDomain K]
    {n m : ℕ} {p : Kˣ} (hp : p ≠ 1) (S : Finset (Fin m)) (f : Fin n ↪ Fin m)
    (hconn : ((simpleChainGDD m p S).induce f).IsConnected) :
    IsClassicalType7 ((simpleChainGDD m p S).induce f) := by
  have ⟨i₀⟩ := hconn.nonempty
  have hn : 1 ≤ n := by have := i₀.2; omega
  obtain ⟨g, _, hiso⟩ := exists_orderEmb_induce_iso (simpleChainGDD m p S) f
  have hconn_g : ((simpleChainGDD m p S).induce g.toEmbedding).IsConnected :=
    hiso.isConnected_iff.mp hconn
  obtain ⟨a, ha, hgeq⟩ := orderEmb_eq_subEmb_of_linear_edges hn (simpleChainGDD m p S) g hconn_g
    (fun u v huv hedge ↦ by
      by_contra hne
      have h2 : u.1 ≠ v.1 + 1 := by
        have hlt : u.1 < v.1 := Fin.lt_def.mp huv
        omega
      exact hedge (simpleChainGDD_edgeLabel_of_not_adj p S hne h2))
  rw [hgeq] at hiso
  exact isClassicalType7_of_isIso hiso (simpleChainGDD_induce_subEmb_isClassicalType7 hn ha hp S)

private lemma chainAttachRight_induce_subEmb_prefix {K : Type*} [CommRing K]
    {a n m : ℕ} (ha : a + n ≤ m - 1) (p : Kˣ) (S : Finset (Fin (m - 1))) (eR dR : Kˣ) :
    (chainAttachRight m p S eR dR).induce (subDiagramEmb a n m (by omega)) =
      (simpleChainGDD (m - 1) p S).induce (subDiagramEmb a n (m - 1) ha) := by
  refine GeneralizedDynkinDiagram.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
  · rw [induce_vertexLabel, induce_vertexLabel]
    have hi : (subDiagramEmb a n m (by omega) i).1 < m - 1 := by simp; omega
    exact chainAttachRight_vertexLabel_of_lt p S eR dR hi
  · rw [induce_edgeLabel, induce_edgeLabel]
    have hi : (subDiagramEmb a n m (by omega) i).1 < m - 1 := by simp; omega
    have hj : (subDiagramEmb a n m (by omega) j).1 < m - 1 := by simp; omega
    exact chainAttachRight_edgeLabel_lt p S eR dR hi hj

private lemma chainAttachRight_induce_subEmb_end {K : Type*} [CommRing K]
    {a n m : ℕ} (hn : 2 ≤ n) (ha_eq : a + n = m) (p : Kˣ) (S : Finset (Fin (m - 1)))
    (eR dR : Kˣ) :
    ∃ S_sub : Finset (Fin (n - 1)),
      (chainAttachRight m p S eR dR).induce (subDiagramEmb a n m (by omega)) =
        chainAttachRight n p S_sub eR dR := by
  let emb1 : Fin (n - 1) ↪ Fin (m - 1) := subDiagramEmb a (n - 1) (m - 1) (by omega)
  let S_sub : Finset (Fin (n - 1)) := Finset.univ.filter fun i ↦ emb1 i ∈ S
  refine ⟨S_sub, ?_⟩
  set emb := subDiagramEmb a n m (by omega)
  refine GeneralizedDynkinDiagram.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
  · rw [induce_vertexLabel]
    by_cases hi : i.1 < n - 1
    · have him : (emb i).1 < m - 1 := by simp [emb]; omega
      rw [chainAttachRight_vertexLabel_of_lt p S eR dR him,
        chainAttachRight_vertexLabel_of_lt p S_sub eR dR hi]
      have hi_eq : (⟨(emb i).1, him⟩ : Fin (m - 1)) = emb1 ⟨i.1, hi⟩ :=
        Fin.ext (by simp [emb, emb1])
      rw [hi_eq]
      by_cases hr : i.1 + 1 < n - 1
      · have hr' : (⟨i.1, hi⟩ : Fin (n - 1)).1 + 1 < n - 1 := hr
        have hrm : (emb1 ⟨i.1, hi⟩).1 + 1 < m - 1 := by simp [emb1]; omega
        rw [simpleChainGDD_vertexLabel_of_lt p S hrm,
          simpleChainGDD_vertexLabel_of_lt p S_sub hr']
        dsimp only
        have hnext : (⟨(emb1 ⟨i.1, hi⟩).1 + 1, hrm⟩ : Fin (m - 1)) = emb1 ⟨i.1 + 1, hr⟩ :=
          Fin.ext (by simp [emb1]; omega)
        rw [hnext]
        classical simp [S_sub]
      · have hr' : ¬ (⟨i.1, hi⟩ : Fin (n - 1)).1 + 1 < n - 1 := hr
        have hrm : ¬ (emb1 ⟨i.1, hi⟩).1 + 1 < m - 1 := by simp [emb1]; omega
        rw [simpleChainGDD_vertexLabel_of_not_lt p S hrm,
          simpleChainGDD_vertexLabel_of_not_lt p S_sub hr']
        simp [S_sub]
    · have him : ¬ (emb i).1 < m - 1 := by simp [emb]; omega
      rw [chainAttachRight_vertexLabel_of_not_lt p S eR dR him,
        chainAttachRight_vertexLabel_of_not_lt p S_sub eR dR hi]
  · rw [induce_edgeLabel, chainAttachRight_edgeLabel_def, chainAttachRight_edgeLabel_def]
    by_cases hi : i.1 < n - 1 <;> by_cases hj : j.1 < n - 1
    · have him : (emb i).1 < m - 1 := by simp [emb]; omega
      have hjm : (emb j).1 < m - 1 := by simp [emb]; omega
      simp only [him, hjm, hi, hj, ↓reduceDIte]
      have hi_eq : (⟨(emb i).1, him⟩ : Fin (m - 1)) = emb1 ⟨i.1, hi⟩ :=
        Fin.ext (by simp [emb, emb1])
      have hj_eq : (⟨(emb j).1, hjm⟩ : Fin (m - 1)) = emb1 ⟨j.1, hj⟩ :=
        Fin.ext (by simp [emb, emb1])
      rw [hi_eq, hj_eq]
      by_cases h1 : j.1 = i.1 + 1
      · have h1' : (⟨j.1, hj⟩ : Fin (n - 1)).1 = (⟨i.1, hi⟩ : Fin (n - 1)).1 + 1 := h1
        have h1m : (emb1 ⟨j.1, hj⟩).1 = (emb1 ⟨i.1, hi⟩).1 + 1 := by simp [emb1]; omega
        rw [simpleChainGDD_edgeLabel_succ p S h1m, simpleChainGDD_edgeLabel_succ p S_sub h1']
        simp [S_sub]
      · by_cases h2 : i.1 = j.1 + 1
        · have h2' : (⟨i.1, hi⟩ : Fin (n - 1)).1 = (⟨j.1, hj⟩ : Fin (n - 1)).1 + 1 := h2
          have h2m : (emb1 ⟨i.1, hi⟩).1 = (emb1 ⟨j.1, hj⟩).1 + 1 := by simp [emb1]; omega
          rw [(simpleChainGDD (m - 1) p S).edgeLabel_symm,
            (simpleChainGDD (n - 1) p S_sub).edgeLabel_symm,
            simpleChainGDD_edgeLabel_succ p S h2m,
            simpleChainGDD_edgeLabel_succ p S_sub h2']
          simp [S_sub]
        · have h1' : (⟨j.1, hj⟩ : Fin (n - 1)).1 ≠ (⟨i.1, hi⟩ : Fin (n - 1)).1 + 1 := h1
          have h2' : (⟨i.1, hi⟩ : Fin (n - 1)).1 ≠ (⟨j.1, hj⟩ : Fin (n - 1)).1 + 1 := h2
          have h1m : (emb1 ⟨j.1, hj⟩).1 ≠ (emb1 ⟨i.1, hi⟩).1 + 1 := by simp [emb1]; omega
          have h2m : (emb1 ⟨i.1, hi⟩).1 ≠ (emb1 ⟨j.1, hj⟩).1 + 1 := by simp [emb1]; omega
          rw [simpleChainGDD_edgeLabel_of_not_adj p S h1m h2m,
            simpleChainGDD_edgeLabel_of_not_adj p S_sub h1' h2']
    · have him : (emb i).1 < m - 1 := by simp [emb]; omega
      have hjm : ¬ (emb j).1 < m - 1 := by simp [emb]; omega
      have hiff : ((emb i).1 = m - 2 ∧ (emb j).1 = m - 1) ↔
          (i.1 = n - 2 ∧ j.1 = n - 1) := by simp [emb]; omega
      simp only [him, hjm, hi, hj, ↓reduceDIte, hiff]
    · have him : ¬ (emb i).1 < m - 1 := by simp [emb]; omega
      have hjm : (emb j).1 < m - 1 := by simp [emb]; omega
      have hiff : ((emb j).1 = m - 2 ∧ (emb i).1 = m - 1) ↔
          (j.1 = n - 2 ∧ i.1 = n - 1) := by simp [emb]; omega
      simp only [him, hjm, hi, hj, ↓reduceDIte, hiff]
    · have him : ¬ (emb i).1 < m - 1 := by simp [emb]; omega
      have hjm : ¬ (emb j).1 < m - 1 := by simp [emb]; omega
      simp only [him, hjm, hi, hj, ↓reduceDIte]

/-- Connected induced sub-diagrams of `chainAttachRight m p S eR dR` (`p ≠ 1`, `dR ≠ 1`) either
belong to Classical Type 7 or are right-attached chains `chainAttachRight n p S_sub eR dR` with
`2 ≤ n`. -/
theorem chainAttachRight_induce_dichotomy {K : Type*} [CommRing K] [IsDomain K]
    {n m : ℕ} (hm : 2 ≤ m) {p eR dR : Kˣ} (hp : p ≠ 1) (hdR : dR ≠ 1)
    (S : Finset (Fin (m - 1))) (f : Fin n ↪ Fin m)
    (hconn : ((chainAttachRight m p S eR dR).induce f).IsConnected) :
    IsClassicalType7 ((chainAttachRight m p S eR dR).induce f) ∨
      (2 ≤ n ∧ ∃ S_sub : Finset (Fin (n - 1)),
        ((chainAttachRight m p S eR dR).induce f).IsIso
          (chainAttachRight n p S_sub eR dR)) := by
  have ⟨i₀⟩ := hconn.nonempty
  have hn : 1 ≤ n := by have := i₀.2; omega
  obtain ⟨g, _, hiso⟩ := exists_orderEmb_induce_iso (chainAttachRight m p S eR dR) f
  have hconn_g : ((chainAttachRight m p S eR dR).induce g.toEmbedding).IsConnected :=
    hiso.isConnected_iff.mp hconn
  obtain ⟨a, ha, hgeq⟩ := orderEmb_eq_subEmb_of_linear_edges hn
    (chainAttachRight m p S eR dR) g hconn_g (fun u v huv hedge ↦ by
      by_contra hne
      have h2 : u.1 ≠ v.1 + 1 := by
        have hlt : u.1 < v.1 := Fin.lt_def.mp huv
        omega
      exact hedge (chainAttachRight_edgeLabel_of_not_adj p S eR dR hne h2))
  rw [hgeq] at hiso
  by_cases ha_lt : a + n ≤ m - 1
  · left
    refine isClassicalType7_of_isIso hiso ?_
    rw [chainAttachRight_induce_subEmb_prefix ha_lt p S eR dR]
    exact simpleChainGDD_induce_subEmb_isClassicalType7 hn ha_lt hp S
  · have ha_eq : a + n = m := by omega
    by_cases hn1 : n = 1
    · subst hn1
      left
      refine isClassicalType7_of_isIso hiso ?_
      have heq_mk1 : (chainAttachRight m p S eR dR).induce (subDiagramEmb a 1 m ha) =
          mkFin1 dR :=
        GeneralizedDynkinDiagram.ext
          (funext fun i ↦ by
            fin_cases i
            rw [induce_vertexLabel, mkFin1_vertexLabel]
            have hnlt : ¬ (subDiagramEmb a 1 m ha 0).1 < m - 1 := by simp; omega
            exact chainAttachRight_vertexLabel_of_not_lt p S eR dR hnlt)
          (funext fun i ↦ funext fun j ↦ by fin_cases i; fin_cases j; simp)
      rw [heq_mk1]
      exact mkFin1_isClassicalType7 hp (Or.inl hdR)
    · right
      have hn2 : 2 ≤ n := by omega
      obtain ⟨S_sub, heq_end⟩ := chainAttachRight_induce_subEmb_end hn2 ha_eq p S eR dR
      exact ⟨hn2, S_sub, heq_end ▸ hiso⟩

end SubEmbeddings

end PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram

end
