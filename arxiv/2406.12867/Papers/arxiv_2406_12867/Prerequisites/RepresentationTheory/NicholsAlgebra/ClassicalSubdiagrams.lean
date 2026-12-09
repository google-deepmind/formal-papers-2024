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

public import Papers.arxiv_2406_12867.Prerequisites.RepresentationTheory.NicholsAlgebra.ChainExtensions

/-!
# Classical Generalized Dynkin Diagrams and Induced Sub-Diagrams of Heckenberger's Table C

Completes the classification of connected induced sub-diagrams across all ten infinite families in
Heckenberger's Table C (*Adv. Math.* **220**, 2009, Table C), establishing fork-leaf transposition
symmetry and prefix simple-chain identifications for `chainAttachFork`, proving that every classical
generalized Dynkin diagram (`IsHeckenbergerClassical`) belongs to Classical Types 1–7
(`IsClassicalType1To7`), and recording induced-subdiagram closure, vertex-omission closure, and
non-unit vertex labels in characteristic zero.

## Main declarations

* `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.IsHeckenbergerClassical.isClassicalType1To7`
* `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.isHeckenbergerClassical_iff_isClassicalType1To7`
* `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.IsHeckenbergerClassical.induce`
* `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.IsHeckenbergerClassical.omitVertex`
* `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.IsTableCDiagram.vertexLabel_ne_one`
* `PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram.IsHeckenbergerClassical.vertexLabel_ne_one`

## References

* I. Heckenberger, *Classification of arithmetic root systems*,
  Adv. Math. **220** (2009), 59–124, Section 2 and Table C.
-/

public section

namespace PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram

open _root_.NicholsAlgebra _root_.NicholsAlgebra.GeneralizedDynkinDiagram

section ForkAndNecessity

private def chainAttachForkSwapIso {K : Type*} [CommRing K] {m : ℕ} (hm : 3 ≤ m)
    (q : Kˣ) (S : Finset (Fin (m - 2))) (eF dF eL : Kˣ) :
    Iso (chainAttachFork m q S eF eF dF dF eL)
      (chainAttachFork m q S eF eF dF dF eL) := by
  let u₁ : Fin m := ⟨m - 2, by omega⟩
  let u₂ : Fin m := ⟨m - 1, by omega⟩
  let σ : Fin m ≃ Fin m := Equiv.swap u₁ u₂
  have hσ_lt : ∀ x : Fin m, (σ x).1 < m - 2 ↔ x.1 < m - 2 := by
    intro x
    by_cases hx1 : x = u₁
    · subst hx1; simp [σ, u₁, u₂]; omega
    · by_cases hx2 : x = u₂
      · subst hx2; simp [σ, u₁, u₂]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  have hσ_id_lt : ∀ {x : Fin m}, x.1 < m - 2 → σ x = x := by
    intro x hx
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; subst h; dsimp [u₁] at hx; omega
    · intro h; subst h; dsimp [u₂] at hx; omega
  refine
    { equiv := σ
      vertexLabel_eq := fun i ↦ ?_
      edgeLabel_eq := fun i j ↦ ?_ }
  · by_cases hi : i.1 < m - 2
    · rw [hσ_id_lt hi]
    · by_cases hi1 : i = u₁
      · subst hi1
        simp only [σ, Equiv.swap_apply_left]
        rw [chainAttachFork_vertexLabel_second (n := m) (by omega),
          chainAttachFork_vertexLabel_first (n := m) (by omega)]
      · have hi2 : i = u₂ := Fin.ext (by
          have hne1 : i.1 ≠ m - 2 := fun h ↦ hi1 (Fin.ext h)
          dsimp [u₂]
          omega)
        subst hi2
        simp only [σ, Equiv.swap_apply_right]
        rw [chainAttachFork_vertexLabel_first (n := m) (by omega),
          chainAttachFork_vertexLabel_second (n := m) (by omega)]
  · rw [chainAttachFork_edgeLabel_def, chainAttachFork_edgeLabel_def]
    by_cases hij : i = j
    · subst hij; simp
    · have hσ_ne : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
      simp only [hij, hσ_ne, ↓reduceIte]
      by_cases hi : i.1 < m - 2 <;> by_cases hj : j.1 < m - 2
      · rw [hσ_id_lt hi, hσ_id_lt hj]
      · rw [hσ_id_lt hi]
        have hσj : ¬ (σ j).1 < m - 2 := mt (hσ_lt j).mp hj
        have hleaf_or : ∀ {x : Fin m}, ¬ x.1 < m - 2 → x.1 = m - 2 ∨ x.1 = m - 1 :=
          fun hx ↦ by omega
        simp only [hi, hj, hσj, ↓reduceDIte]
        by_cases hi3 : i.1 = m - 3
        · rcases hleaf_or hj with hj1 | hj2 <;> rcases hleaf_or hσj with hs1 | hs2
          · simp [hi3, hj1, hs1]
          · simp [hi3, hj1, hs2]
          · simp [hi3, hj2, hs1]
          · simp [hi3, hj2, hs2]
        · simp [hi3]
      · rw [hσ_id_lt hj]
        have hσi : ¬ (σ i).1 < m - 2 := mt (hσ_lt i).mp hi
        have hleaf_or : ∀ {x : Fin m}, ¬ x.1 < m - 2 → x.1 = m - 2 ∨ x.1 = m - 1 :=
          fun hx ↦ by omega
        simp only [hi, hj, hσi, ↓reduceDIte]
        by_cases hj3 : j.1 = m - 3
        · rcases hleaf_or hi with hi1 | hi2 <;> rcases hleaf_or hσi with hs1 | hs2
          · simp [hj3, hi1, hs1]
          · simp [hj3, hi1, hs2]
          · simp [hj3, hi2, hs1]
          · simp [hj3, hi2, hs2]
        · simp [hj3]
      · have hσi : ¬ (σ i).1 < m - 2 := mt (hσ_lt i).mp hi
        have hσj : ¬ (σ j).1 < m - 2 := mt (hσ_lt j).mp hj
        simp [hi, hj, hσi, hσj]

private lemma chainAttachFork_type5_prefix_eq {K : Type*} [CommRing K] [IsDomain K]
    {m : ℕ} (hm : 3 ≤ m) {q : Kˣ} (hq : q ≠ 1) (S : Finset (Fin (m - 2))) :
    let emb_s := subDiagramEmb 0 (m - 2) (m - 1) (by omega)
    (chainAttachFork m q S q⁻¹ q⁻¹ q q 1).induce (subDiagramEmb 0 (m - 1) m (by omega)) =
      simpleChainGDD (m - 1) q (S.map emb_s) := by
  intro emb_s
  set emb := subDiagramEmb 0 (m - 1) m (by omega)
  have hmem : ∀ {r : Fin (m - 2)} {hrm : r.1 < m - 1},
      (⟨r.1, hrm⟩ : Fin (m - 1)) ∈ S.map emb_s ↔ r ∈ S := by
    intro r hrm
    have heq : (⟨r.1, hrm⟩ : Fin (m - 1)) = emb_s r := Fin.ext (by simp [emb_s])
    rw [heq, Finset.mem_map']
  have hlast_not_mem : (⟨m - 2, by omega⟩ : Fin (m - 1)) ∉ S.map emb_s := by
    simp only [Finset.mem_map, not_exists, not_and]
    intro r _ hr
    have hv := congrArg Fin.val hr
    simp [emb_s] at hv
    omega
  refine GeneralizedDynkinDiagram.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
  · rw [induce_vertexLabel]
    by_cases hi : i.1 < m - 2
    · have him : (emb i).1 < m - 2 := by simp [emb]; omega
      rw [chainAttachFork_vertexLabel_of_lt q S q⁻¹ q⁻¹ q q 1 him]
      have hcast_i : (⟨(emb i).1, him⟩ : Fin (m - 2)) = ⟨i.1, hi⟩ :=
        Fin.ext (by simp [emb])
      rw [hcast_i]
      have hm_i : i ∈ S.map emb_s ↔ (⟨i.1, hi⟩ : Fin (m - 2)) ∈ S :=
        hmem (r := ⟨i.1, hi⟩) (hrm := i.2)
      by_cases hi3 : i.1 + 1 < m - 2
      · have hi_m1 : i.1 + 1 < m - 1 := by omega
        rw [simpleChainGDD_vertexLabel_of_lt q S hi3,
          simpleChainGDD_vertexLabel_of_lt q (S.map emb_s) hi_m1]
        dsimp only
        have hm_next : (⟨i.1 + 1, hi_m1⟩ : Fin (m - 1)) ∈ S.map emb_s ↔
            (⟨i.1 + 1, hi3⟩ : Fin (m - 2)) ∈ S :=
          hmem (r := ⟨i.1 + 1, hi3⟩) (hrm := hi_m1)
        classical simp only [hm_i, hm_next]
      · have hi_m1 : i.1 + 1 < m - 1 := by omega
        have hi_eq : i.1 + 1 = m - 2 := by omega
        rw [simpleChainGDD_vertexLabel_of_not_lt q S hi3,
          simpleChainGDD_vertexLabel_of_lt q (S.map emb_s) hi_m1]
        dsimp only
        have hnext_eq : (⟨i.1 + 1, hi_m1⟩ : Fin (m - 1)) = ⟨m - 2, by omega⟩ := Fin.ext hi_eq
        rw [hnext_eq]
        classical simp only [hm_i, hlast_not_mem, ↓reduceIte, inv_inv]
        by_cases hinS : (⟨i.1, hi⟩ : Fin (m - 2)) ∈ S
        · by_cases hqq : q = q⁻¹
          · have hq_sq : (q : K) ^ 2 = 1 := by
              have hmul : q * q = 1 := by
                calc q * q = q * q⁻¹ := by nth_rw 2 [hqq]
                  _ = 1 := mul_inv_cancel q
              simpa [sq] using congrArg Units.val hmul
            rcases sq_eq_one_iff.mp hq_sq with h1 | hm1
            · exact absurd (Units.ext h1) hq
            · have hqm1 : q = -1 := Units.ext (by simpa using hm1)
              classical simp [hinS, hqm1]
          · classical simp [hinS, hqq]
        · classical simp [hinS]
    · have hieq : i = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hemb_eq : emb i = ⟨m - 2, by omega⟩ :=
        Fin.ext (by rw [subDiagramEmb_val]; dsimp; omega)
      have hnlt : ¬ (⟨m - 2, by omega⟩ : Fin (m - 1)).1 + 1 < m - 1 := by dsimp; omega
      have hLHS : (chainAttachFork m q S q⁻¹ q⁻¹ q q 1).vertexLabel (emb i) = q := by
        rw [hemb_eq]
        exact chainAttachFork_vertexLabel_first (n := m) (by omega) q S q⁻¹ q⁻¹ q q 1
      have hRHS : (simpleChainGDD (m - 1) q (S.map emb_s)).vertexLabel i = q := by
        rw [hieq, simpleChainGDD_vertexLabel_of_not_lt q (S.map emb_s) hnlt]
        simp [hlast_not_mem]
      exact hLHS.trans hRHS.symm
  · rw [induce_edgeLabel]
    by_cases h1 : j.1 = i.1 + 1
    · rw [simpleChainGDD_edgeLabel_succ q (S.map emb_s) h1]
      by_cases hj : j.1 < m - 2
      · have him : (emb i).1 < m - 2 := by simp [emb]; omega
        have hjm : (emb j).1 < m - 2 := by simp [emb]; omega
        rw [chainAttachFork_edgeLabel_lt q S q⁻¹ q⁻¹ q q 1 him hjm,
          simpleChainGDD_edgeLabel_succ q S (by simp [emb]; omega)]
        have hj_eq : (⟨(emb j).1, hjm⟩ : Fin (m - 2)) = ⟨j.1, hj⟩ := Fin.ext (by simp [emb])
        have hm_j : j ∈ S.map emb_s ↔ (⟨j.1, hj⟩ : Fin (m - 2)) ∈ S := hmem (r := ⟨j.1, hj⟩)
        rw [hj_eq]
        exact (if_congr hm_j rfl rfl).symm
      · have hjeq : j = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hieq : emb i = ⟨m - 3, by omega⟩ :=
          Fin.ext (by rw [subDiagramEmb_val]; dsimp; omega)
        have hjeq_m : emb j = ⟨m - 2, by omega⟩ :=
          Fin.ext (by rw [subDiagramEmb_val]; dsimp; omega)
        have hLHS : (chainAttachFork m q S q⁻¹ q⁻¹ q q 1).edgeLabel (emb i) (emb j) = q⁻¹ := by
          rw [hieq, hjeq_m]
          exact chainAttachFork_edgeLabel_first hm q S q⁻¹ q⁻¹ q q 1
        have hRHS : (if j ∈ S.map emb_s then q else q⁻¹) = q⁻¹ := by
          rw [hjeq]; simp [hlast_not_mem]
        exact hLHS.trans hRHS.symm
    · by_cases h2 : i.1 = j.1 + 1
      · rw [(chainAttachFork m q S q⁻¹ q⁻¹ q q 1).edgeLabel_symm,
          (simpleChainGDD (m - 1) q (S.map emb_s)).edgeLabel_symm,
          simpleChainGDD_edgeLabel_succ q (S.map emb_s) h2]
        by_cases hi : i.1 < m - 2
        · have him : (emb i).1 < m - 2 := by simp [emb]; omega
          have hjm : (emb j).1 < m - 2 := by simp [emb]; omega
          rw [chainAttachFork_edgeLabel_lt q S q⁻¹ q⁻¹ q q 1 hjm him,
            simpleChainGDD_edgeLabel_succ q S (by simp [emb]; omega)]
          have hi_eq : (⟨(emb i).1, him⟩ : Fin (m - 2)) = ⟨i.1, hi⟩ := Fin.ext (by simp [emb])
          have hm_i : i ∈ S.map emb_s ↔ (⟨i.1, hi⟩ : Fin (m - 2)) ∈ S := hmem (r := ⟨i.1, hi⟩)
          rw [hi_eq]
          exact (if_congr hm_i rfl rfl).symm
        · have hieq : i = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          have hjeq_m : emb j = ⟨m - 3, by omega⟩ :=
            Fin.ext (by rw [subDiagramEmb_val]; dsimp; omega)
          have hieq_m : emb i = ⟨m - 2, by omega⟩ :=
            Fin.ext (by rw [subDiagramEmb_val]; dsimp; omega)
          have hLHS : (chainAttachFork m q S q⁻¹ q⁻¹ q q 1).edgeLabel (emb j) (emb i) = q⁻¹ := by
            rw [hjeq_m, hieq_m]
            exact chainAttachFork_edgeLabel_first hm q S q⁻¹ q⁻¹ q q 1
          have hRHS : (if i ∈ S.map emb_s then q else q⁻¹) = q⁻¹ := by
            rw [hieq]; simp [hlast_not_mem]
          exact hLHS.trans hRHS.symm
      · rw [simpleChainGDD_edgeLabel_of_not_adj q (S.map emb_s) h1 h2]
        by_cases hij : i = j
        · subst hij; simp
        · by_cases hi : i.1 < m - 2 <;> by_cases hj : j.1 < m - 2
          · have him : (emb i).1 < m - 2 := by simp [emb]; omega
            have hjm : (emb j).1 < m - 2 := by simp [emb]; omega
            rw [chainAttachFork_edgeLabel_lt q S q⁻¹ q⁻¹ q q 1 him hjm,
              simpleChainGDD_edgeLabel_of_not_adj q S
                (by simp [emb]; omega) (by simp [emb]; omega)]
          · have hi_lt3 : (emb i).1 < m - 3 := by simp [emb]; omega
            have hj_ge2 : m - 2 ≤ (emb j).1 := by simp [emb]; omega
            exact chainAttachFork_edgeLabel_eq_one_of_lt_stem hm q S q⁻¹ q⁻¹ q q 1 hi_lt3 hj_ge2
          · rw [(chainAttachFork m q S q⁻¹ q⁻¹ q q 1).edgeLabel_symm]
            have hj_lt3 : (emb j).1 < m - 3 := by simp [emb]; omega
            have hi_ge2 : m - 2 ≤ (emb i).1 := by simp [emb]; omega
            exact chainAttachFork_edgeLabel_eq_one_of_lt_stem hm q S q⁻¹ q⁻¹ q q 1 hj_lt3 hi_ge2
          · exfalso; apply hij; exact Fin.ext (by omega)

private lemma chainAttachFork_type6_prefix_eq {K : Type*} [CommRing K]
    {m : ℕ} (hm : 3 ≤ m) {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) (S : Finset (Fin (m - 2))) :
    ∃ S₂ : Finset (Fin (m - 1)),
      (chainAttachFork m q S q⁻¹ q⁻¹ (-1) (-1) (q ^ 2)).induce
        (subDiagramEmb 0 (m - 1) m (by omega)) =
        simpleChainGDD (m - 1) q⁻¹ S₂ := by
  classical
  let S₂ : Finset (Fin (m - 1)) :=
    Finset.univ.filter fun i ↦ if hi : i.1 < m - 2 then ⟨i.1, hi⟩ ∉ S else True
  refine ⟨S₂, ?_⟩
  set emb := subDiagramEmb 0 (m - 1) m (by omega)
  have hq_ne_inv : q ≠ q⁻¹ := by
    intro heq; apply hq2
    have hmul : q * q = 1 := by
      calc q * q = q * q⁻¹ := by nth_rw 2 [heq]
        _ = 1 := mul_inv_cancel q
    simpa [sq] using congrArg Units.val hmul
  have hε_eq : ∀ {r : Fin (m - 1)} (hr : r.1 < m - 2),
      (if r ∈ S₂ then q⁻¹ else (q⁻¹)⁻¹) = if (⟨r.1, hr⟩ : Fin (m - 2)) ∈ S then q else q⁻¹ := by
    intro r hr
    by_cases hm : (⟨r.1, hr⟩ : Fin (m - 2)) ∈ S <;> simp [S₂, hr, hm]
  have hlast_mem : (⟨m - 2, by omega⟩ : Fin (m - 1)) ∈ S₂ := by simp [S₂]
  refine GeneralizedDynkinDiagram.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
  · rw [induce_vertexLabel]
    by_cases hi : i.1 < m - 2
    · have him : (emb i).1 < m - 2 := by simp [emb]; omega
      rw [chainAttachFork_vertexLabel_of_lt q S q⁻¹ q⁻¹ (-1) (-1) (q ^ 2) him]
      have hcast_i : (⟨(emb i).1, him⟩ : Fin (m - 2)) = ⟨i.1, hi⟩ :=
        Fin.ext (by simp [emb])
      rw [hcast_i]
      by_cases hi3 : i.1 + 1 < m - 2
      · have hi_m1 : i.1 + 1 < m - 1 := by omega
        rw [simpleChainGDD_vertexLabel_of_lt q S hi3,
          simpleChainGDD_vertexLabel_of_lt q⁻¹ S₂ hi_m1]
        dsimp only
        have he1 := hε_eq hi
        have he2 := hε_eq (r := ⟨i.1 + 1, hi_m1⟩) hi3
        rw [he1, he2]
      · have hi_m1 : i.1 + 1 < m - 1 := by omega
        have hi_eq : i.1 + 1 = m - 2 := by omega
        rw [simpleChainGDD_vertexLabel_of_not_lt q S hi3,
          simpleChainGDD_vertexLabel_of_lt q⁻¹ S₂ hi_m1]
        dsimp only
        have hnext_eq : (⟨i.1 + 1, hi_m1⟩ : Fin (m - 1)) = ⟨m - 2, by omega⟩ := Fin.ext hi_eq
        have he1 := hε_eq hi
        rw [hnext_eq, he1]
        simp only [hlast_mem, ↓reduceIte, inv_inv]
        by_cases hm_i : (⟨i.1, hi⟩ : Fin (m - 2)) ∈ S
        · simp [hm_i, hq_ne_inv]
        · simp [hm_i]
    · have hieq : i = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hemb_eq : emb i = ⟨m - 2, by omega⟩ :=
        Fin.ext (by rw [subDiagramEmb_val]; dsimp; omega)
      have hnlt : ¬ (⟨m - 2, by omega⟩ : Fin (m - 1)).1 + 1 < m - 1 := by dsimp; omega
      have hLHS :
          (chainAttachFork m q S q⁻¹ q⁻¹ (-1) (-1) (q ^ 2)).vertexLabel (emb i) = -1 := by
        rw [hemb_eq]
        exact chainAttachFork_vertexLabel_first (n := m) (by omega) q S q⁻¹ q⁻¹ (-1) (-1) (q ^ 2)
      have hRHS : (simpleChainGDD (m - 1) q⁻¹ S₂).vertexLabel i = -1 := by
        rw [hieq, simpleChainGDD_vertexLabel_of_not_lt q⁻¹ S₂ hnlt]
        simp [hlast_mem]
      exact hLHS.trans hRHS.symm
  · rw [induce_edgeLabel]
    by_cases h1 : j.1 = i.1 + 1
    · rw [simpleChainGDD_edgeLabel_succ q⁻¹ S₂ h1]
      by_cases hj : j.1 < m - 2
      · have him : (emb i).1 < m - 2 := by simp [emb]; omega
        have hjm : (emb j).1 < m - 2 := by simp [emb]; omega
        rw [chainAttachFork_edgeLabel_lt q S q⁻¹ q⁻¹ (-1) (-1) (q ^ 2) him hjm,
          simpleChainGDD_edgeLabel_succ q S (by simp [emb]; omega)]
        have hj_eq : (⟨(emb j).1, hjm⟩ : Fin (m - 2)) = ⟨j.1, hj⟩ := Fin.ext (by simp [emb])
        rw [hj_eq]
        exact (hε_eq hj).symm
      · have hjeq : j = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hieq : emb i = ⟨m - 3, by omega⟩ :=
          Fin.ext (by rw [subDiagramEmb_val]; dsimp; omega)
        have hjeq_m : emb j = ⟨m - 2, by omega⟩ :=
          Fin.ext (by rw [subDiagramEmb_val]; dsimp; omega)
        have hLHS :
            (chainAttachFork m q S q⁻¹ q⁻¹ (-1) (-1) (q ^ 2)).edgeLabel (emb i) (emb j) =
              q⁻¹ := by
          rw [hieq, hjeq_m]
          exact chainAttachFork_edgeLabel_first hm q S q⁻¹ q⁻¹ (-1) (-1) (q ^ 2)
        have hRHS : (if j ∈ S₂ then q⁻¹ else (q⁻¹)⁻¹) = q⁻¹ := by
          rw [hjeq]; simp [hlast_mem]
        exact hLHS.trans hRHS.symm
    · by_cases h2 : i.1 = j.1 + 1
      · rw [(chainAttachFork m q S q⁻¹ q⁻¹ (-1) (-1) (q ^ 2)).edgeLabel_symm,
          (simpleChainGDD (m - 1) q⁻¹ S₂).edgeLabel_symm,
          simpleChainGDD_edgeLabel_succ q⁻¹ S₂ h2]
        by_cases hi : i.1 < m - 2
        · have him : (emb i).1 < m - 2 := by simp [emb]; omega
          have hjm : (emb j).1 < m - 2 := by simp [emb]; omega
          rw [chainAttachFork_edgeLabel_lt q S q⁻¹ q⁻¹ (-1) (-1) (q ^ 2) hjm him,
            simpleChainGDD_edgeLabel_succ q S (by simp [emb]; omega)]
          have hi_eq : (⟨(emb i).1, him⟩ : Fin (m - 2)) = ⟨i.1, hi⟩ := Fin.ext (by simp [emb])
          rw [hi_eq]
          exact (hε_eq hi).symm
        · have hieq : i = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          have hjeq_m : emb j = ⟨m - 3, by omega⟩ :=
            Fin.ext (by rw [subDiagramEmb_val]; dsimp; omega)
          have hieq_m : emb i = ⟨m - 2, by omega⟩ :=
            Fin.ext (by rw [subDiagramEmb_val]; dsimp; omega)
          have hLHS :
              (chainAttachFork m q S q⁻¹ q⁻¹ (-1) (-1) (q ^ 2)).edgeLabel (emb j) (emb i) =
                q⁻¹ := by
            rw [hjeq_m, hieq_m]
            exact chainAttachFork_edgeLabel_first hm q S q⁻¹ q⁻¹ (-1) (-1) (q ^ 2)
          have hRHS : (if i ∈ S₂ then q⁻¹ else (q⁻¹)⁻¹) = q⁻¹ := by
            rw [hieq]; simp [hlast_mem]
          exact hLHS.trans hRHS.symm
      · rw [simpleChainGDD_edgeLabel_of_not_adj q⁻¹ S₂ h1 h2]
        by_cases hij : i = j
        · subst hij; simp
        · by_cases hi : i.1 < m - 2 <;> by_cases hj : j.1 < m - 2
          · have him : (emb i).1 < m - 2 := by simp [emb]; omega
            have hjm : (emb j).1 < m - 2 := by simp [emb]; omega
            rw [chainAttachFork_edgeLabel_lt q S q⁻¹ q⁻¹ (-1) (-1) (q ^ 2) him hjm,
              simpleChainGDD_edgeLabel_of_not_adj q S
                (by simp [emb]; omega) (by simp [emb]; omega)]
          · have hi_lt3 : (emb i).1 < m - 3 := by simp [emb]; omega
            have hj_ge2 : m - 2 ≤ (emb j).1 := by simp [emb]; omega
            exact chainAttachFork_edgeLabel_eq_one_of_lt_stem hm q S q⁻¹ q⁻¹ (-1) (-1) (q ^ 2)
              hi_lt3 hj_ge2
          · rw [(chainAttachFork m q S q⁻¹ q⁻¹ (-1) (-1) (q ^ 2)).edgeLabel_symm]
            have hj_lt3 : (emb j).1 < m - 3 := by simp [emb]; omega
            have hi_ge2 : m - 2 ≤ (emb i).1 := by simp [emb]; omega
            exact chainAttachFork_edgeLabel_eq_one_of_lt_stem hm q S q⁻¹ q⁻¹ (-1) (-1) (q ^ 2)
              hj_lt3 hi_ge2
          · exfalso; apply hij; exact Fin.ext (by omega)

private lemma chainAttachFork_orderEmb_eq_subEmb_of_both_leaves {K : Type*} [CommRing K]
    {n m : ℕ} (hn3 : 3 ≤ n) (hm : 3 ≤ m) (q : Kˣ) (S : Finset (Fin (m - 2)))
    (eF dF eL : Kˣ) (g : Fin n ↪o Fin m)
    (hconn : ((chainAttachFork m q S eF eF dF dF eL).induce g.toEmbedding).IsConnected)
    (hleaf1 : (⟨m - 2, by omega⟩ : Fin m) ∈ Set.range g)
    (hleaf2 : (⟨m - 1, by omega⟩ : Fin m) ∈ Set.range g) :
    ∃ (a : ℕ) (_ : a + n = m), g.toEmbedding = subDiagramEmb a n m (by omega) := by
  set E₀ := chainAttachFork m q S eF eF dF dF eL
  rcases hleaf2 with ⟨i₂, hi₂⟩
  have hi₂_eq : i₂ = ⟨n - 1, by omega⟩ := by
    by_contra hne
    have hlt : i₂ < ⟨n - 1, by omega⟩ := Fin.lt_def.mpr (by
      have hne_v : i₂.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h)
      dsimp; omega)
    have hgt := Fin.lt_def.mp (g.strictMono hlt)
    rw [hi₂] at hgt
    dsimp at hgt
    have hb := (g ⟨n - 1, by omega⟩).2
    omega
  rw [hi₂_eq] at hi₂
  rcases hleaf1 with ⟨i₁, hi₁⟩
  have hi₁_eq : i₁ = ⟨n - 2, by omega⟩ := by
    have hne_last : i₁ ≠ ⟨n - 1, by omega⟩ := by
      intro h; rw [h, hi₂] at hi₁
      have hv := congrArg Fin.val hi₁; dsimp at hv; omega
    by_contra hne2
    have hlt : i₁ < ⟨n - 2, by omega⟩ := Fin.lt_def.mpr (by
      have hne_v1 : i₁.1 ≠ n - 1 := fun h ↦ hne_last (Fin.ext h)
      have hne_v2 : i₁.1 ≠ n - 2 := fun h ↦ hne2 (Fin.ext h)
      dsimp; omega)
    have hlt_last : (⟨n - 2, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ :=
      Fin.lt_def.mpr (by dsimp; omega)
    have hg1 := Fin.lt_def.mp (g.strictMono hlt)
    have hg2 := Fin.lt_def.mp (g.strictMono hlt_last)
    rw [hi₁] at hg1
    rw [hi₂] at hg2
    dsimp at hg1 hg2
    omega
  rw [hi₁_eq] at hi₁
  have hg_stem_lt : ∀ i : Fin n, i.1 ≤ n - 3 → (g i).1 < m - 2 := by
    intro i hi
    have hlt : i < ⟨n - 2, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
    have hg_lt := Fin.lt_def.mp (g.strictMono hlt)
    rw [hi₁] at hg_lt
    exact hg_lt
  have hg_n3 : (g ⟨n - 3, by omega⟩).1 = m - 3 := by
    have hlt2 := hg_stem_lt ⟨n - 3, by omega⟩ (le_refl _)
    by_contra hne
    have hlt3 : (g ⟨n - 3, by omega⟩).1 < m - 3 := by omega
    refine not_isConnected_induce_of_cut E₀ g ⟨n - 3, by omega⟩ (by dsimp; omega)
      (fun i j hi hj ↦ ?_) hconn
    have hgi : (g i).1 ≤ (g ⟨n - 3, by omega⟩).1 := Fin.le_def.mp (g.monotone hi)
    have hgi3 : (g i).1 < m - 3 := by omega
    have hj_ge : n - 2 ≤ j.1 := by
      have hlt_j : n - 3 < j.1 := Fin.lt_def.mp hj
      omega
    have hgj_ge : m - 2 ≤ (g j).1 := by
      have hj_le : (⟨n - 2, by omega⟩ : Fin n) ≤ j := Fin.le_def.mpr hj_ge
      have hgm := Fin.le_def.mp (g.monotone hj_le)
      rw [hi₁] at hgm
      exact hgm
    exact chainAttachFork_edgeLabel_eq_one_of_lt_stem hm q S eF eF dF dF eL hgi3 hgj_ge
  have hstep : ∀ (k : Fin n) (hk : k.1 + 1 < n),
      (g ⟨k.1 + 1, hk⟩).1 = (g k).1 + 1 := by
    intro k hk
    by_cases hk3 : k.1 < n - 3
    · have hlt_k : k < ⟨k.1 + 1, hk⟩ := Fin.lt_def.mpr (by dsimp; omega)
      have hg_lt : (g k).1 < (g ⟨k.1 + 1, hk⟩).1 := Fin.lt_def.mp (g.strictMono hlt_k)
      by_contra hne
      have hgap : (g k).1 + 1 < (g ⟨k.1 + 1, hk⟩).1 := by omega
      refine not_isConnected_induce_of_cut E₀ g k hk (fun i j hi hj ↦ ?_) hconn
      have hgi_le : (g i).1 ≤ (g k).1 := Fin.le_def.mp (g.monotone hi)
      have hk_lt_n3 : k < ⟨n - 3, by omega⟩ := Fin.lt_def.mpr hk3
      have hgk_lt : (g k).1 < m - 3 := by
        have h := Fin.lt_def.mp (g.strictMono hk_lt_n3)
        rwa [hg_n3] at h
      have hgi_lt3 : (g i).1 < m - 3 := by omega
      by_cases hj_stem : j.1 ≤ n - 3
      · have hj_ge : ⟨k.1 + 1, hk⟩ ≤ j := Fin.le_def.mpr (by
          have hlt_j : k.1 < j.1 := Fin.lt_def.mp hj
          dsimp; omega)
        have hgj_ge : (g ⟨k.1 + 1, hk⟩).1 ≤ (g j).1 := Fin.le_def.mp (g.monotone hj_ge)
        have hgi2 : (g i).1 < m - 2 := by omega
        have hgj2 : (g j).1 < m - 2 := hg_stem_lt j hj_stem
        rw [chainAttachFork_edgeLabel_lt q S eF eF dF dF eL hgi2 hgj2]
        exact simpleChainGDD_edgeLabel_of_not_adj q S (by dsimp; omega) (by dsimp; omega)
      · have hj_ge2 : (⟨n - 2, by omega⟩ : Fin n) ≤ j := Fin.le_def.mpr (by
          have hlt_j : k.1 < j.1 := Fin.lt_def.mp hj
          dsimp; omega)
        have hgj_ge2 : m - 2 ≤ (g j).1 := by
          have hgm := Fin.le_def.mp (g.monotone hj_ge2)
          rwa [hi₁] at hgm
        exact chainAttachFork_edgeLabel_eq_one_of_lt_stem hm q S eF eF dF dF eL hgi_lt3 hgj_ge2
    · by_cases hk_eq3 : k.1 = n - 3
      · have hk_fin : k = ⟨n - 3, by omega⟩ := Fin.ext hk_eq3
        have hk1_fin : (⟨k.1 + 1, hk⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hLHS : (g ⟨k.1 + 1, hk⟩).1 = m - 2 := by rw [hk1_fin, hi₁]
        have hRHS : (g k).1 = m - 3 := by rw [hk_fin, hg_n3]
        omega
      · have hk_fin : k = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hk1_fin : (⟨k.1 + 1, hk⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hLHS : (g ⟨k.1 + 1, hk⟩).1 = m - 1 := by rw [hk1_fin, hi₂]
        have hRHS : (g k).1 = m - 2 := by rw [hk_fin, hi₁]
        omega
  let a := (g ⟨0, by omega⟩).1
  have hval : ∀ (d : ℕ) (hd : d < n), (g ⟨d, hd⟩).1 = a + d := by
    intro d
    induction d with
    | zero => intro _; dsimp [a]
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hs : (g ⟨d + 1, hd⟩).1 = (g ⟨d, by omega⟩).1 + 1 := hstep ⟨d, by omega⟩ hd
      omega
  have ha_eq : a + n = m := by
    have hlast := hval (n - 1) (by omega)
    rw [hi₂] at hlast
    dsimp at hlast
    omega
  refine ⟨a, ha_eq, ?_⟩
  ext i : 1
  exact Fin.ext (by simp [hval i.1 i.2])

private lemma chainAttachFork_induce_subEmb_end {K : Type*} [CommRing K]
    {a n m : ℕ} (hn : 3 ≤ n) (ha_eq : a + n = m) (q : Kˣ) (S : Finset (Fin (m - 2)))
    (eF₁ eF₂ dF₁ dF₂ eL : Kˣ) :
    ∃ S_sub : Finset (Fin (n - 2)),
      (chainAttachFork m q S eF₁ eF₂ dF₁ dF₂ eL).induce (subDiagramEmb a n m (by omega)) =
        chainAttachFork n q S_sub eF₁ eF₂ dF₁ dF₂ eL := by
  let emb2 : Fin (n - 2) ↪ Fin (m - 2) := subDiagramEmb a (n - 2) (m - 2) (by omega)
  let S_sub : Finset (Fin (n - 2)) := Finset.univ.filter fun i ↦ emb2 i ∈ S
  refine ⟨S_sub, ?_⟩
  set emb := subDiagramEmb a n m (by omega)
  refine GeneralizedDynkinDiagram.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
  · rw [induce_vertexLabel]
    by_cases hi : i.1 < n - 2
    · have him : (emb i).1 < m - 2 := by simp [emb]; omega
      rw [chainAttachFork_vertexLabel_of_lt q S eF₁ eF₂ dF₁ dF₂ eL him,
        chainAttachFork_vertexLabel_of_lt q S_sub eF₁ eF₂ dF₁ dF₂ eL hi]
      have hi_eq : (⟨(emb i).1, him⟩ : Fin (m - 2)) = emb2 ⟨i.1, hi⟩ :=
        Fin.ext (by simp [emb, emb2])
      rw [hi_eq]
      by_cases hr : i.1 + 1 < n - 2
      · have hr' : (⟨i.1, hi⟩ : Fin (n - 2)).1 + 1 < n - 2 := hr
        have hrm : (emb2 ⟨i.1, hi⟩).1 + 1 < m - 2 := by simp [emb2]; omega
        rw [simpleChainGDD_vertexLabel_of_lt q S hrm,
          simpleChainGDD_vertexLabel_of_lt q S_sub hr']
        dsimp only
        have hnext : (⟨(emb2 ⟨i.1, hi⟩).1 + 1, hrm⟩ : Fin (m - 2)) = emb2 ⟨i.1 + 1, hr⟩ :=
          Fin.ext (by simp [emb2]; omega)
        rw [hnext]
        classical simp [S_sub]
      · have hr' : ¬ (⟨i.1, hi⟩ : Fin (n - 2)).1 + 1 < n - 2 := hr
        have hrm : ¬ (emb2 ⟨i.1, hi⟩).1 + 1 < m - 2 := by simp [emb2]; omega
        rw [simpleChainGDD_vertexLabel_of_not_lt q S hrm,
          simpleChainGDD_vertexLabel_of_not_lt q S_sub hr']
        simp [S_sub]
    · by_cases hi1 : i.1 = n - 2
      · have hieq : i = ⟨n - 2, by omega⟩ := Fin.ext hi1
        have hemb_eq : emb i = ⟨m - 2, by omega⟩ :=
          Fin.ext (by rw [subDiagramEmb_val]; dsimp; omega)
        have hLHS : (chainAttachFork m q S eF₁ eF₂ dF₁ dF₂ eL).vertexLabel (emb i) = dF₁ := by
          rw [hemb_eq]
          exact chainAttachFork_vertexLabel_first (n := m) (by omega) q S eF₁ eF₂ dF₁ dF₂ eL
        have hRHS : (chainAttachFork n q S_sub eF₁ eF₂ dF₁ dF₂ eL).vertexLabel i = dF₁ := by
          rw [hieq]
          exact chainAttachFork_vertexLabel_first (n := n) (by omega) q S_sub eF₁ eF₂ dF₁ dF₂ eL
        exact hLHS.trans hRHS.symm
      · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hemb_eq : emb i = ⟨m - 1, by omega⟩ :=
          Fin.ext (by rw [subDiagramEmb_val]; dsimp; omega)
        have hLHS : (chainAttachFork m q S eF₁ eF₂ dF₁ dF₂ eL).vertexLabel (emb i) = dF₂ := by
          rw [hemb_eq]
          exact chainAttachFork_vertexLabel_second (n := m) (by omega) q S eF₁ eF₂ dF₁ dF₂ eL
        have hRHS : (chainAttachFork n q S_sub eF₁ eF₂ dF₁ dF₂ eL).vertexLabel i = dF₂ := by
          rw [hieq]
          exact chainAttachFork_vertexLabel_second (n := n) (by omega) q S_sub eF₁ eF₂ dF₁ dF₂ eL
        exact hLHS.trans hRHS.symm
  · rw [induce_edgeLabel, chainAttachFork_edgeLabel_def, chainAttachFork_edgeLabel_def]
    by_cases hij : i = j
    · subst hij; simp
    · have hemb_ne : emb i ≠ emb j := fun h ↦ hij (emb.injective h)
      simp only [hij, hemb_ne, ↓reduceIte]
      by_cases hi : i.1 < n - 2 <;> by_cases hj : j.1 < n - 2
      · have him : (emb i).1 < m - 2 := by simp [emb]; omega
        have hjm : (emb j).1 < m - 2 := by simp [emb]; omega
        simp only [him, hjm, hi, hj, ↓reduceDIte]
        have hi_eq : (⟨(emb i).1, him⟩ : Fin (m - 2)) = emb2 ⟨i.1, hi⟩ :=
          Fin.ext (by simp [emb, emb2])
        have hj_eq : (⟨(emb j).1, hjm⟩ : Fin (m - 2)) = emb2 ⟨j.1, hj⟩ :=
          Fin.ext (by simp [emb, emb2])
        rw [hi_eq, hj_eq]
        by_cases h1 : j.1 = i.1 + 1
        · have h1' : (⟨j.1, hj⟩ : Fin (n - 2)).1 = (⟨i.1, hi⟩ : Fin (n - 2)).1 + 1 := h1
          have h1m : (emb2 ⟨j.1, hj⟩).1 = (emb2 ⟨i.1, hi⟩).1 + 1 := by simp [emb2]; omega
          rw [simpleChainGDD_edgeLabel_succ q S h1m, simpleChainGDD_edgeLabel_succ q S_sub h1']
          simp [S_sub]
        · by_cases h2 : i.1 = j.1 + 1
          · have h2' : (⟨i.1, hi⟩ : Fin (n - 2)).1 = (⟨j.1, hj⟩ : Fin (n - 2)).1 + 1 := h2
            have h2m : (emb2 ⟨i.1, hi⟩).1 = (emb2 ⟨j.1, hj⟩).1 + 1 := by simp [emb2]; omega
            rw [(simpleChainGDD (m - 2) q S).edgeLabel_symm,
              (simpleChainGDD (n - 2) q S_sub).edgeLabel_symm,
              simpleChainGDD_edgeLabel_succ q S h2m,
              simpleChainGDD_edgeLabel_succ q S_sub h2']
            simp [S_sub]
          · have h1' : (⟨j.1, hj⟩ : Fin (n - 2)).1 ≠ (⟨i.1, hi⟩ : Fin (n - 2)).1 + 1 := h1
            have h2' : (⟨i.1, hi⟩ : Fin (n - 2)).1 ≠ (⟨j.1, hj⟩ : Fin (n - 2)).1 + 1 := h2
            have h1m : (emb2 ⟨j.1, hj⟩).1 ≠ (emb2 ⟨i.1, hi⟩).1 + 1 := by simp [emb2]; omega
            have h2m : (emb2 ⟨i.1, hi⟩).1 ≠ (emb2 ⟨j.1, hj⟩).1 + 1 := by simp [emb2]; omega
            rw [simpleChainGDD_edgeLabel_of_not_adj q S h1m h2m,
              simpleChainGDD_edgeLabel_of_not_adj q S_sub h1' h2']
      · have him : (emb i).1 < m - 2 := by simp [emb]; omega
        have hjm : ¬ (emb j).1 < m - 2 := by simp [emb]; omega
        have hiff1 : ((emb i).1 = m - 3 ∧ (emb j).1 = m - 2) ↔
            (i.1 = n - 3 ∧ j.1 = n - 2) := by simp [emb]; omega
        have hiff2 : ((emb i).1 = m - 3 ∧ (emb j).1 = m - 1) ↔
            (i.1 = n - 3 ∧ j.1 = n - 1) := by simp [emb]; omega
        simp only [him, hjm, hi, hj, ↓reduceDIte, hiff1, hiff2]
      · have him : ¬ (emb i).1 < m - 2 := by simp [emb]; omega
        have hjm : (emb j).1 < m - 2 := by simp [emb]; omega
        have hiff1 : ((emb j).1 = m - 3 ∧ (emb i).1 = m - 2) ↔
            (j.1 = n - 3 ∧ i.1 = n - 2) := by simp [emb]; omega
        have hiff2 : ((emb j).1 = m - 3 ∧ (emb i).1 = m - 1) ↔
            (j.1 = n - 3 ∧ i.1 = n - 1) := by simp [emb]; omega
        simp only [him, hjm, hi, hj, ↓reduceDIte, hiff1, hiff2]
      · have him : ¬ (emb i).1 < m - 2 := by simp [emb]; omega
        have hjm : ¬ (emb j).1 < m - 2 := by simp [emb]; omega
        simp only [him, hjm, hi, hj, ↓reduceDIte]

private lemma mkFin2_neg_one_sq_isClassicalType7 {K : Type*} [CommRing K] [IsDomain K]
    {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) :
    IsClassicalType7 (mkFin2 (-1 : Kˣ) (q ^ 2) (-1)) := by
  have ⟨_, hqp2, hqi2⟩ := units_ne_one_of_val_sq_ne_one hq2
  by_cases hq4 : (q : K) ^ 4 = 1
  · have hsq_m1 : (q : K) ^ 2 = -1 := by
      have hsq_sq : ((q : K) ^ 2) ^ 2 = 1 := by
        calc ((q : K) ^ 2) ^ 2 = (q : K) ^ 4 := by ring
          _ = 1 := hq4
      rcases sq_eq_one_iff.mp hsq_sq with h1 | hm1
      · exact absurd h1 hq2
      · exact hm1
    have hq2_u : q ^ 2 = -1 := Units.ext (by simpa using hsq_m1)
    have hm1_ne1 : (-1 : Kˣ) ≠ 1 := hq2_u ▸ hqp2
    rw [isClassicalType7_def]
    refine ⟨by decide, -1, ∅, hm1_ne1, ?_⟩
    have heq : mkFin2 (-1 : Kˣ) (q ^ 2) (-1) = simpleChainGDD 2 (-1 : Kˣ)⁻¹ ∅ := by
      rw [hq2_u, units_neg_one_inv]
      refine GeneralizedDynkinDiagram.ext
        (funext fun i ↦ by fin_cases i <;> simp)
        (funext fun i ↦ funext fun j ↦ by
          fin_cases i <;> fin_cases j
          · simp
          · simp
          · rw [(simpleChainGDD 2 (-1) ∅).edgeLabel_symm]; simp
          · simp)
    rw [heq]
    exact IsIso.refl _
  · have hq2_ne_inv : (q ^ 2)⁻¹ ≠ q ^ 2 := by
      intro heq; apply hq4
      have hmul : q ^ 2 * q ^ 2 = 1 := by
        calc q ^ 2 * q ^ 2 = (q ^ 2)⁻¹ * q ^ 2 := by nth_rw 1 [← heq]
          _ = 1 := inv_mul_cancel _
      have hv := congrArg Units.val hmul
      push_cast at hv
      calc (q : K) ^ 4 = (q : K) ^ 2 * (q : K) ^ 2 := by ring
        _ = 1 := hv
    rw [isClassicalType7_def]
    refine ⟨by decide, q⁻¹ ^ 2, {1}, hqi2, ?_⟩
    have hinv_inv : (q⁻¹ ^ 2)⁻¹ = q ^ 2 := by rw [inv_pow, inv_inv]
    have heq : mkFin2 (-1 : Kˣ) (q ^ 2) (-1) = simpleChainGDD 2 (q⁻¹ ^ 2)⁻¹ {1} := by
      rw [hinv_inv]
      refine GeneralizedDynkinDiagram.ext
        (funext fun i ↦ by
          fin_cases i
          · simp [hq2_ne_inv]
          · simp)
        (funext fun i ↦ funext fun j ↦ by
          fin_cases i <;> fin_cases j
          · simp
          · simp
          · rw [(simpleChainGDD 2 (q ^ 2) {1}).edgeLabel_symm]; simp
          · simp)
    rw [heq]
    exact IsIso.refl _

private lemma factor_through_prefix_of_not_mem {n m : ℕ} (hm : 1 ≤ m) (f : Fin n ↪ Fin m)
    (hnot : (⟨m - 1, by omega⟩ : Fin m) ∉ Set.range f) :
    ∃ f' : Fin n ↪ Fin (m - 1), f = f'.trans (subDiagramEmb 0 (m - 1) m (by omega)) := by
  have hlt : ∀ i : Fin n, (f i).1 < m - 1 := by
    intro i
    have hne : f i ≠ ⟨m - 1, by omega⟩ := fun h ↦ hnot ⟨i, h⟩
    have hne_v : (f i).1 ≠ m - 1 := fun h ↦ hne (Fin.ext h)
    have hb := (f i).2
    omega
  refine ⟨⟨fun i ↦ ⟨(f i).1, hlt i⟩,
    fun i j hij ↦ f.injective (Fin.ext (by simpa using congrArg Fin.val hij))⟩, ?_⟩
  ext i : 1
  exact Fin.ext (by simp; rfl)

private lemma chainAttachFork_induce_isClassicalType1To7 {K : Type*} [CommRing K] [IsDomain K]
    {n m : ℕ} (hm : 3 ≤ m) {q : Kˣ} (hq : q ≠ 1) (S : Finset (Fin (m - 2)))
    (isType6 : Bool)
    (hq2_opt : isType6 = true → (q : K) ^ 2 ≠ 1)
    (f : Fin n ↪ Fin m)
    (hconn :
      ((if isType6 then chainAttachFork m q S q⁻¹ q⁻¹ (-1) (-1) (q ^ 2)
        else chainAttachFork m q S q⁻¹ q⁻¹ q q 1).induce f).IsConnected) :
    IsClassicalType1To7 ((if isType6 then chainAttachFork m q S q⁻¹ q⁻¹ (-1) (-1) (q ^ 2)
      else chainAttachFork m q S q⁻¹ q⁻¹ q q 1).induce f) := by
  set dF : Kˣ := if isType6 then -1 else q
  set eL : Kˣ := if isType6 then q ^ 2 else 1
  have hE_eq : (if isType6 then chainAttachFork m q S q⁻¹ q⁻¹ (-1) (-1) (q ^ 2)
      else chainAttachFork m q S q⁻¹ q⁻¹ q q 1) =
      chainAttachFork m q S q⁻¹ q⁻¹ dF dF eL := by
    cases isType6 <;> rfl
  rw [hE_eq] at hconn ⊢
  set E₀ := chainAttachFork m q S q⁻¹ q⁻¹ dF dF eL
  have hprefix_type7 : ∀ g' : Fin n ↪ Fin (m - 1),
      ((E₀.induce (subDiagramEmb 0 (m - 1) m (by omega))).induce g').IsConnected →
        IsClassicalType7 ((E₀.induce (subDiagramEmb 0 (m - 1) m (by omega))).induce g') := by
    intro g' hcg
    cases hb : isType6
    · have hE5 : E₀ = chainAttachFork m q S q⁻¹ q⁻¹ q q 1 := by simp [E₀, dF, eL, hb]
      rw [hE5, chainAttachFork_type5_prefix_eq hm hq S] at hcg ⊢
      exact isClassicalType7_induce_simpleChainGDD hq _ g' hcg
    · have hE6 : E₀ = chainAttachFork m q S q⁻¹ q⁻¹ (-1) (-1) (q ^ 2) := by simp [E₀, dF, eL, hb]
      obtain ⟨S₂, hpre6⟩ := chainAttachFork_type6_prefix_eq hm (hq2_opt hb) S
      rw [hE6, hpre6] at hcg ⊢
      exact isClassicalType7_induce_simpleChainGDD (inv_ne_one.mpr hq) S₂ g' hcg
  by_cases hnot_u2 : (⟨m - 1, by omega⟩ : Fin m) ∉ Set.range f
  · obtain ⟨f', hf'⟩ := factor_through_prefix_of_not_mem (by omega) f hnot_u2
    have hind_eq : E₀.induce f = (E₀.induce (subDiagramEmb 0 (m - 1) m (by omega))).induce f' := by
      rw [hf']
      exact GeneralizedDynkinDiagram.ext (funext fun _ ↦ by simp)
        (funext fun _ ↦ funext fun _ ↦ by simp)
    rw [hind_eq] at hconn ⊢
    rw [isClassicalType1To7_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hprefix_type7 f' hconn))))))
  · by_cases hnot_u1 : (⟨m - 2, by omega⟩ : Fin m) ∉ Set.range f
    · let swIso := chainAttachForkSwapIso hm q S q⁻¹ dF eL
      let f_sw : Fin n ↪ Fin m := f.trans swIso.equiv.toEmbedding
      have hiso_sw : (E₀.induce f).IsIso (E₀.induce f_sw) :=
        isIso_iff.mpr
          ⟨{ equiv := Equiv.refl (Fin n)
             vertexLabel_eq := fun i ↦ by simpa [f_sw, E₀] using swIso.vertexLabel_eq (f i)
             edgeLabel_eq := fun i j ↦ by simpa [f_sw, E₀] using swIso.edgeLabel_eq (f i) (f j) }⟩
      have hnot_sw_u2 : (⟨m - 1, by omega⟩ : Fin m) ∉ Set.range f_sw := by
        rintro ⟨i, hi⟩
        apply hnot_u1
        refine ⟨i, ?_⟩
        have hswap : Equiv.swap (⟨m - 2, by omega⟩ : Fin m) ⟨m - 1, by omega⟩ (f i) =
            ⟨m - 1, by omega⟩ := hi
        have hinv := congrArg (Equiv.swap (⟨m - 2, by omega⟩ : Fin m) ⟨m - 1, by omega⟩) hswap
        simpa using hinv
      obtain ⟨f', hf'⟩ := factor_through_prefix_of_not_mem (by omega) f_sw hnot_sw_u2
      have hind_eq :
          E₀.induce f_sw = (E₀.induce (subDiagramEmb 0 (m - 1) m (by omega))).induce f' := by
        rw [hf']
        exact GeneralizedDynkinDiagram.ext (funext fun _ ↦ by simp)
          (funext fun _ ↦ funext fun _ ↦ by simp)
      have hconn_sw :
          ((E₀.induce (subDiagramEmb 0 (m - 1) m (by omega))).induce f').IsConnected := by
        rw [← hind_eq]
        exact hiso_sw.isConnected_iff.mp hconn
      refine isClassicalType1To7_of_isIso hiso_sw ?_
      rw [hind_eq, isClassicalType1To7_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hprefix_type7 f' hconn_sw))))))
    · rw [Classical.not_not] at hnot_u1 hnot_u2
      obtain ⟨g, hrg, hiso_g⟩ := exists_orderEmb_induce_iso E₀ f
      have hconn_g : (E₀.induce g.toEmbedding).IsConnected := hiso_g.isConnected_iff.mp hconn
      have hg_u1 : (⟨m - 2, by omega⟩ : Fin m) ∈ Set.range g := hrg ▸ hnot_u1
      have hg_u2 : (⟨m - 1, by omega⟩ : Fin m) ∈ Set.range g := hrg ▸ hnot_u2
      refine isClassicalType1To7_of_isIso hiso_g ?_
      have hn2 : 2 ≤ n := by
        rcases hg_u1 with ⟨i₁, hi₁⟩
        rcases hg_u2 with ⟨i₂, hi₂⟩
        have hne : i₁ ≠ i₂ := by
          intro h; rw [h, hi₂] at hi₁
          have hv := congrArg Fin.val hi₁; dsimp at hv; omega
        have hb1 := i₁.2; have hb2 := i₂.2; have hv_ne : i₁.1 ≠ i₂.1 := fun h ↦ hne (Fin.ext h)
        omega
      by_cases hn_eq2 : n = 2
      · subst hn_eq2
        rcases hg_u1 with ⟨i₁, hi₁⟩
        rcases hg_u2 with ⟨i₂, hi₂⟩
        have hlt_leaves : (⟨m - 2, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ :=
          Fin.lt_def.mpr (by dsimp; omega)
        rw [← hi₁, ← hi₂] at hlt_leaves
        have hi_lt : i₁.1 < i₂.1 := Fin.lt_def.mp (by
          by_contra hnot
          exact not_le_of_gt hlt_leaves (g.monotone (le_of_not_gt hnot)))
        have hb2 := i₂.2
        have hi₁0 : i₁ = 0 := Fin.ext (by omega)
        have hi₂1 : i₂ = 1 := Fin.ext (by omega)
        rw [hi₁0] at hi₁; rw [hi₂1] at hi₂
        have hind_mk2 : E₀.induce g.toEmbedding = mkFin2 dF eL dF := by
          rw [eq_mkFin2 (E₀.induce g.toEmbedding)]
          congr 1
          · rw [induce_vertexLabel]; change E₀.vertexLabel (g 0) = dF
            rw [hi₁]
            exact chainAttachFork_vertexLabel_first (n := m) (by omega) q S q⁻¹ q⁻¹ dF dF eL
          · rw [induce_edgeLabel]; change E₀.edgeLabel (g 0) (g 1) = eL
            rw [hi₁, hi₂]
            exact chainAttachFork_edgeLabel_leaves (n := m) (by omega) q S q⁻¹ q⁻¹ dF dF eL
          · rw [induce_vertexLabel]; change E₀.vertexLabel (g 1) = dF
            rw [hi₂]
            exact chainAttachFork_vertexLabel_second (n := m) (by omega) q S q⁻¹ q⁻¹ dF dF eL
        cases hb : isType6
        · exfalso
          have heL1 : eL = 1 := by simp [eL, hb]
          rw [hind_mk2, heL1, isConnected_mkFin2_iff] at hconn_g
          exact hconn_g rfl
        · rw [hind_mk2]
          have hdF : dF = -1 := by simp [dF, hb]
          have heL : eL = q ^ 2 := by simp [eL, hb]
          rw [hdF, heL, isClassicalType1To7_iff]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (mkFin2_neg_one_sq_isClassicalType7 (hq2_opt hb)))))))
      · have hn3 : 3 ≤ n := by omega
        obtain ⟨a, ha_eq, hgeq⟩ := chainAttachFork_orderEmb_eq_subEmb_of_both_leaves
          hn3 hm q S q⁻¹ dF eL g hconn_g hg_u1 hg_u2
        rw [hgeq]
        obtain ⟨S_sub, hend⟩ := chainAttachFork_induce_subEmb_end hn3 ha_eq q S q⁻¹ q⁻¹ dF dF eL
        rw [hend, isClassicalType1To7_iff]
        cases hb : isType6
        · right; right; right; right; left
          rw [isClassicalType5_def]
          have hdF : dF = q := by simp [dF, hb]
          have heL : eL = 1 := by simp [eL, hb]
          rw [hdF, heL]
          exact ⟨hn3, q, S_sub, hq, IsIso.refl _⟩
        · right; right; right; right; right; left
          rw [isClassicalType6_def]
          have hdF : dF = -1 := by simp [dF, hb]
          have heL : eL = q ^ 2 := by simp [eL, hb]
          rw [hdF, heL]
          exact ⟨hn3, q, S_sub, hq2_opt hb, IsIso.refl _⟩

/-- **Necessity**: over an integral domain `K`, every classical generalized Dynkin diagram
(`IsHeckenbergerClassical`, i.e., every connected induced sub-diagram of Rows 1–10 of Heckenberger's
Table C) belongs to Classical Types 1–7 (`IsClassicalType1To7`). -/
theorem IsHeckenbergerClassical.isClassicalType1To7 {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    {D : GeneralizedDynkinDiagram (Fin n) Kˣ} (hcl : IsHeckenbergerClassical D) :
    IsClassicalType1To7 D := by
  rw [isHeckenbergerClassical_def] at hcl
  rcases hcl with ⟨hconn, m, E, f, htab, hiso_D⟩
  rw [isTableCDiagram_def] at htab
  rcases htab with ⟨hm, hrow⟩
  have lift_iso : ∀ {E₀ : GeneralizedDynkinDiagram (Fin m) Kˣ},
      E.IsIso E₀ →
        ∃ f' : Fin n ↪ Fin m, D.IsIso (E₀.induce f') ∧ (E₀.induce f').IsConnected := by
    intro E₀ he
    obtain ⟨e⟩ := isIso_iff.mp he
    let f' : Fin n ↪ Fin m := f.trans e.equiv.toEmbedding
    have heq_ind : E.induce f = E₀.induce f' :=
      GeneralizedDynkinDiagram.ext
        (funext fun i ↦ by simpa [f'] using (e.vertexLabel_eq (f i)).symm)
        (funext fun i ↦ funext fun j ↦ by simpa [f'] using (e.edgeLabel_eq (f i) (f j)).symm)
    have hiso' : D.IsIso (E₀.induce f') := heq_ind ▸ hiso_D
    exact ⟨f', hiso', hiso'.isConnected_iff.mp hconn⟩
  rcases hrow with ⟨q, S, hq1, he⟩ | ⟨q, hq2, he⟩ | ⟨q, S, hq4, h4a | he⟩ |
      ⟨q, S, hq3, he⟩ | ⟨q, S, hq2, he⟩ | ⟨q, S, hq1, he⟩ | ⟨q, S, hq2, he⟩
  · obtain ⟨f', hiso', hc'⟩ := lift_iso he
    refine isClassicalType1To7_of_isIso hiso' ?_
    rw [isClassicalType1To7_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (isClassicalType7_induce_simpleChainGDD (inv_ne_one.mpr hq1) S f' hc'))))))
  · obtain ⟨f', hiso', hc'⟩ := lift_iso he
    have ⟨hq1, hqp2, _⟩ := units_ne_one_of_val_sq_ne_one hq2
    refine isClassicalType1To7_of_isIso hiso' ?_
    rcases chainAttachRight_induce_dichotomy (by omega) hqp2 hq1 ∅ f' hc' with h7 | ⟨hn2, S', hi⟩
    · rw [isClassicalType1To7_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))
    · rw [isClassicalType1To7_iff]
      exact Or.inr (Or.inl (by rw [isClassicalType2_def]; exact ⟨hn2, q, S', hq2, hi⟩))
  · rcases h4a with ⟨_, he⟩
    obtain ⟨f', hiso', hc'⟩ := lift_iso he
    have hq2 : (q : K) ^ 2 ≠ 1 := fun h2 ↦ hq4 (by
      calc (q : K) ^ 4 = ((q : K) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h2]; ring)
    have ⟨hq1, hqp2, _⟩ := units_ne_one_of_val_sq_ne_one hq2
    refine isClassicalType1To7_of_isIso hiso' ?_
    rcases chainAttachRight_induce_dichotomy (by omega) hqp2 hq1 S f' hc' with h7 | ⟨hn2, S', hi⟩
    · rw [isClassicalType1To7_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))
    · rw [isClassicalType1To7_iff]
      exact Or.inr (Or.inl (by rw [isClassicalType2_def]; exact ⟨hn2, q, S', hq2, hi⟩))
  · obtain ⟨f', hiso', hc'⟩ := lift_iso he
    have hq2 : (q : K) ^ 2 ≠ 1 := fun h2 ↦ hq4 (by
      calc (q : K) ^ 4 = ((q : K) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h2]; ring)
    have ⟨_, _, hqi2⟩ := units_ne_one_of_val_sq_ne_one hq2
    have hdR : -q⁻¹ ≠ 1 := by
      intro h1; apply hq4
      have hinv : (-q⁻¹)⁻¹ = 1 := by rw [h1, inv_one]
      have heq_mq : (-q⁻¹)⁻¹ = -q := by apply inv_eq_of_mul_eq_one_right; ext; simp
      have hmq : -q = 1 := heq_mq ▸ hinv
      have hv : -(q : K) = 1 := by simpa using congrArg Units.val hmq
      have hqm1 : (q : K) = -1 := by
        calc (q : K) = -(-(q : K)) := (neg_neg _).symm
          _ = -1 := by rw [hv]
      rw [hqm1]; norm_num
    refine isClassicalType1To7_of_isIso hiso' ?_
    rcases chainAttachRight_induce_dichotomy (by omega) hqi2 hdR S f' hc' with h7 | ⟨hn2, S', hi⟩
    · rw [isClassicalType1To7_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))
    · rw [isClassicalType1To7_iff]
      exact Or.inr (Or.inr (Or.inl (by rw [isClassicalType3_def]; exact ⟨hn2, q, S', hq2, hi⟩)))
  · obtain ⟨f', hiso', hc'⟩ := lift_iso he
    have ⟨_, hmqi⟩ := units_neg_ne_one_of_primRoot_three hq3
    have hq1 : q ≠ 1 := fun h1 ↦ hq3.ne_one (by decide) (by simpa using congrArg Units.val h1)
    refine isClassicalType1To7_of_isIso hiso' ?_
    rcases chainAttachRight_induce_dichotomy (by omega) hmqi hq1 S f' hc' with h7 | ⟨hn2, S', hi⟩
    · rw [isClassicalType1To7_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))
    · rw [isClassicalType1To7_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inl
        (by rw [isClassicalType4_def]; exact ⟨hn2, q, S', hq3, hi⟩))))
  · obtain ⟨f', hiso', hc'⟩ := lift_iso he
    have ⟨hq1, hqp2, _⟩ := units_ne_one_of_val_sq_ne_one hq2
    refine isClassicalType1To7_of_isIso hiso' ?_
    rcases chainAttachRight_induce_dichotomy (by omega) hq1 hqp2 S f' hc' with h7 | ⟨hn2, S', hi⟩
    · rw [isClassicalType1To7_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))
    · rw [isClassicalType1To7_iff]
      exact Or.inl (by rw [isClassicalType1_def]; exact ⟨hn2, q, S', hq2, hi⟩)
  · obtain ⟨f', hiso', hc'⟩ := lift_iso he
    refine isClassicalType1To7_of_isIso hiso' ?_
    exact chainAttachFork_induce_isClassicalType1To7 (by omega) hq1 S false
      (fun h ↦ Bool.noConfusion h) f' hc'
  · obtain ⟨f', hiso', hc'⟩ := lift_iso he
    have ⟨hq1, _, _⟩ := units_ne_one_of_val_sq_ne_one hq2
    refine isClassicalType1To7_of_isIso hiso' ?_
    exact chainAttachFork_induce_isClassicalType1To7 (by omega) hq1 S true
      (fun _ ↦ hq2) f' hc'

/-- **Equivalence between Heckenberger's Table C Classical Diagrams and Classical Types 1–7**:
over an integral domain `K`, a generalized Dynkin diagram `D` on `Fin n` is classical
(`IsHeckenbergerClassical`) if and only if `D` belongs to one of Classical Types 1–7
(`IsClassicalType1To7`). -/
theorem isHeckenbergerClassical_iff_isClassicalType1To7 {K : Type*} [CommRing K] [IsDomain K]
    {n : ℕ} (D : GeneralizedDynkinDiagram (Fin n) Kˣ) :
    IsHeckenbergerClassical D ↔ IsClassicalType1To7 D :=
  ⟨IsHeckenbergerClassical.isClassicalType1To7, IsClassicalType1To7.isHeckenbergerClassical⟩

/-- Every connected induced sub-diagram of a classical generalized Dynkin diagram is classical. -/
theorem IsHeckenbergerClassical.induce {K : Type*} [CommRing K] {n r : ℕ}
    {D : GeneralizedDynkinDiagram (Fin n) Kˣ} (hcl : IsHeckenbergerClassical D)
    (f : Fin r ↪ Fin n) (hconn : (D.induce f).IsConnected) :
    IsHeckenbergerClassical (D.induce f) := by
  rw [isHeckenbergerClassical_def] at hcl ⊢
  rcases hcl with ⟨_, m, E, g, htab, hiso⟩
  obtain ⟨e⟩ := isIso_iff.mp hiso
  refine ⟨hconn, m, E, f.trans (e.equiv.toEmbedding.trans g), htab, ?_⟩
  exact isIso_iff.mpr
    ⟨{ equiv := Equiv.refl (Fin r)
       vertexLabel_eq := fun i ↦ by simpa using e.vertexLabel_eq (f i)
       edgeLabel_eq := fun i₁ i₂ ↦ by simpa using e.edgeLabel_eq (f i₁) (f i₂) }⟩

/-- Omitting a vertex `k : Fin (n + 1)` from a classical generalized Dynkin diagram yields a
classical diagram whenever the omitted sub-diagram remains connected. -/
theorem IsHeckenbergerClassical.omitVertex {K : Type*} [CommRing K] {n : ℕ}
    {D : GeneralizedDynkinDiagram (Fin (n + 1)) Kˣ} (hcl : IsHeckenbergerClassical D)
    (k : Fin (n + 1)) (hconn : (D.omitVertex k).IsConnected) :
    IsHeckenbergerClassical (D.omitVertex k) := by
  rw [omitVertex_def] at hconn ⊢
  exact hcl.induce (Fin.succAboveEmb k) hconn

private lemma simpleChainGDD_vertexLabel_ne_one {K : Type*} [CommRing K] [CharZero K]
    {m : ℕ} {p : Kˣ} (hp : p ≠ 1) (S : Finset (Fin m)) (i : Fin m) :
    (simpleChainGDD m p S).vertexLabel i ≠ 1 := by
  have hm1_ne : (-1 : Kˣ) ≠ 1 := by
    intro h; have hv : (-1 : K) = 1 := congrArg Units.val h; norm_num at hv
  by_cases hi : i.1 + 1 < m
  · rw [simpleChainGDD_vertexLabel_of_lt p S hi]
    dsimp only
    classical
    have hpinv : p⁻¹ ≠ 1 := inv_ne_one.mpr hp
    have hpinv2 : p⁻¹⁻¹ ≠ 1 := inv_ne_one.mpr hpinv
    split_ifs <;> first | exact hpinv | exact hpinv2 | exact hm1_ne
  · rw [simpleChainGDD_vertexLabel_of_not_lt p S hi]
    split_ifs <;> first | exact hm1_ne | exact hp

/-- Over a commutative ring of characteristic zero, every vertex of a diagram in Rows 1–10 of
Heckenberger's Table C carries a scalar distinct from `1`. -/
theorem IsTableCDiagram.vertexLabel_ne_one {K : Type*} [CommRing K] [CharZero K]
    {m : ℕ} {E : GeneralizedDynkinDiagram (Fin m) Kˣ} (htab : IsTableCDiagram E) (i : Fin m) :
    E.vertexLabel i ≠ 1 := by
  have hm1_ne : (-1 : Kˣ) ≠ 1 := by
    intro h; have hv : (-1 : K) = 1 := congrArg Units.val h; norm_num at hv
  rw [isTableCDiagram_def] at htab
  rcases htab with ⟨_, hrow⟩
  have transfer : ∀ {E₀ : GeneralizedDynkinDiagram (Fin m) Kˣ},
      E.IsIso E₀ → (∀ j : Fin m, E₀.vertexLabel j ≠ 1) → E.vertexLabel i ≠ 1 := by
    intro E₀ hiso hall
    obtain ⟨e⟩ := isIso_iff.mp hiso
    rw [← e.vertexLabel_eq i]
    exact hall (e.equiv i)
  rcases hrow with ⟨q, S, hq1, he⟩ | ⟨q, hq2, he⟩ | ⟨q, S, hq4, ⟨_, he⟩ | he⟩ |
      ⟨q, S, hq3, he⟩ | ⟨q, S, hq2, he⟩ | ⟨q, S, hq1, he⟩ | ⟨q, S, hq2, he⟩
  · exact transfer he (simpleChainGDD_vertexLabel_ne_one (inv_ne_one.mpr hq1) S)
  · have ⟨hq1, hqp2, _⟩ := units_ne_one_of_val_sq_ne_one hq2
    refine transfer he fun j ↦ ?_
    by_cases hj : j.1 < m - 1
    · rw [chainAttachRight_vertexLabel_of_lt _ _ _ _ hj]
      exact simpleChainGDD_vertexLabel_ne_one hqp2 ∅ _
    · rw [chainAttachRight_vertexLabel_of_not_lt _ _ _ _ hj]; exact hq1
  · have hq2 : (q : K) ^ 2 ≠ 1 := fun h2 ↦ hq4 (by
      calc (q : K) ^ 4 = ((q : K) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h2]; ring)
    have ⟨hq1, hqp2, _⟩ := units_ne_one_of_val_sq_ne_one hq2
    refine transfer he fun j ↦ ?_
    by_cases hj : j.1 < m - 1
    · rw [chainAttachRight_vertexLabel_of_lt _ _ _ _ hj]
      exact simpleChainGDD_vertexLabel_ne_one hqp2 S _
    · rw [chainAttachRight_vertexLabel_of_not_lt _ _ _ _ hj]; exact hq1
  · have hq2 : (q : K) ^ 2 ≠ 1 := fun h2 ↦ hq4 (by
      calc (q : K) ^ 4 = ((q : K) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h2]; ring)
    have ⟨_, _, hqi2⟩ := units_ne_one_of_val_sq_ne_one hq2
    have hdR : -q⁻¹ ≠ 1 := by
      intro h1; apply hq4
      have hinv : (-q⁻¹)⁻¹ = 1 := by rw [h1, inv_one]
      have heq_mq : (-q⁻¹)⁻¹ = -q := by apply inv_eq_of_mul_eq_one_right; ext; simp
      have hmq : -q = 1 := heq_mq ▸ hinv
      have hv : -(q : K) = 1 := by simpa using congrArg Units.val hmq
      have hqm1 : (q : K) = -1 := by
        calc (q : K) = -(-(q : K)) := (neg_neg _).symm
          _ = -1 := by rw [hv]
      rw [hqm1]; norm_num
    refine transfer he fun j ↦ ?_
    by_cases hj : j.1 < m - 1
    · rw [chainAttachRight_vertexLabel_of_lt _ _ _ _ hj]
      exact simpleChainGDD_vertexLabel_ne_one hqi2 S _
    · rw [chainAttachRight_vertexLabel_of_not_lt _ _ _ _ hj]; exact hdR
  · have ⟨_, hmqi⟩ := units_neg_ne_one_of_primRoot_three hq3
    have hq1 : q ≠ 1 := fun h1 ↦ hq3.ne_one (by decide) (by simpa using congrArg Units.val h1)
    refine transfer he fun j ↦ ?_
    by_cases hj : j.1 < m - 1
    · rw [chainAttachRight_vertexLabel_of_lt _ _ _ _ hj]
      exact simpleChainGDD_vertexLabel_ne_one hmqi S _
    · rw [chainAttachRight_vertexLabel_of_not_lt _ _ _ _ hj]; exact hq1
  · have ⟨hq1, hqp2, _⟩ := units_ne_one_of_val_sq_ne_one hq2
    refine transfer he fun j ↦ ?_
    by_cases hj : j.1 < m - 1
    · rw [chainAttachRight_vertexLabel_of_lt _ _ _ _ hj]
      exact simpleChainGDD_vertexLabel_ne_one hq1 S _
    · rw [chainAttachRight_vertexLabel_of_not_lt _ _ _ _ hj]; exact hqp2
  · refine transfer he fun j ↦ ?_
    by_cases hj : j.1 < m - 2
    · rw [chainAttachFork_vertexLabel_of_lt _ _ _ _ _ _ _ hj]
      exact simpleChainGDD_vertexLabel_ne_one hq1 S _
    · by_cases hj1 : j.1 = m - 2
      · have hjeq : j = ⟨m - 2, by omega⟩ := Fin.ext hj1
        rw [hjeq, chainAttachFork_vertexLabel_first (n := m) (by omega)]; exact hq1
      · have hjeq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq, chainAttachFork_vertexLabel_second (n := m) (by omega)]; exact hq1
  · have ⟨hq1, _, _⟩ := units_ne_one_of_val_sq_ne_one hq2
    refine transfer he fun j ↦ ?_
    by_cases hj : j.1 < m - 2
    · rw [chainAttachFork_vertexLabel_of_lt _ _ _ _ _ _ _ hj]
      exact simpleChainGDD_vertexLabel_ne_one hq1 S _
    · by_cases hj1 : j.1 = m - 2
      · have hjeq : j = ⟨m - 2, by omega⟩ := Fin.ext hj1
        rw [hjeq, chainAttachFork_vertexLabel_first (n := m) (by omega)]; exact hm1_ne
      · have hjeq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq, chainAttachFork_vertexLabel_second (n := m) (by omega)]; exact hm1_ne

/-- Over a commutative ring of characteristic zero, every vertex of a classical generalized Dynkin
diagram (`IsHeckenbergerClassical`) carries a scalar distinct from `1`. -/
theorem IsHeckenbergerClassical.vertexLabel_ne_one {K : Type*} [CommRing K] [CharZero K]
    {n : ℕ} {D : GeneralizedDynkinDiagram (Fin n) Kˣ}
    (hcl : IsHeckenbergerClassical D) (i : Fin n) :
    D.vertexLabel i ≠ 1 := by
  rw [isHeckenbergerClassical_def] at hcl
  rcases hcl with ⟨_, _, E, f, htab, hiso⟩
  obtain ⟨e⟩ := isIso_iff.mp hiso
  rw [← e.vertexLabel_eq i, induce_vertexLabel]
  exact htab.vertexLabel_ne_one (f (e.equiv i))

/-- Non-vacuity and sharpness witness over `ℚ`: `chainAttachFork 3 2 ∅ 2⁻¹ 2⁻¹ (-1) (-1) 4` is
classical (via Type 6) and its leaf pair `mkFin2 (-1) 4 (-1)` is classical (via Type 7), whereas
`chainAttachRight 2 (-1) ∅ (-1) 1` is connected yet not classical. -/
private theorem classicalSubdiagrams_rat_witness :
    let u : ℚˣ := Units.mk0 2 (by decide)
    IsHeckenbergerClassical (chainAttachFork 3 u ∅ u⁻¹ u⁻¹ (-1) (-1) (u ^ 2)) ∧
      IsHeckenbergerClassical (mkFin2 (-1 : ℚˣ) (u ^ 2) (-1)) ∧
      (chainAttachRight 2 (-1 : ℚˣ) ∅ (-1) 1).IsConnected ∧
      ¬ IsHeckenbergerClassical (chainAttachRight 2 (-1 : ℚˣ) ∅ (-1) 1) := by
  intro u
  have hu2 : (u : ℚ) ^ 2 ≠ 1 := by norm_num [u]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isHeckenbergerClassical_iff_isClassicalType1To7, isClassicalType1To7_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by rw [isClassicalType6_def]; exact ⟨by decide, u, ∅, hu2, IsIso.refl _⟩))))))
  · rw [isHeckenbergerClassical_iff_isClassicalType1To7, isClassicalType1To7_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (mkFin2_neg_one_sq_isClassicalType7 hu2))))))
  · have hm1 : (-1 : ℚˣ) ≠ 1 := by
      intro h; have hv := congrArg Units.val h; norm_num at hv
    exact isConnected_chainAttachRight (by decide) hm1 ∅ hm1 1
  · intro hcl
    have hne := hcl.vertexLabel_ne_one 1
    have hv1 : (chainAttachRight 2 (-1 : ℚˣ) ∅ (-1) 1).vertexLabel 1 = 1 :=
      chainAttachRight_vertexLabel_of_not_lt (-1) ∅ (-1) 1 (by decide)
    exact hne hv1

end ForkAndNecessity

end PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram

end
